import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s42989 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3162395) (lf 155653) (lf 155653)) (node (lf 14966841503) (lf 117658213859356) (lf 14966841503) (lf 14966841503)) (node (lf 1613893) (lf 8855464076158700388406) (lf 1613893) (lf 1613893)) (node (lf 8265145767599913156766) (lf 936823494652772360) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 385055) (lf 3211591) (lf 385055) (lf 385055)) (node (lf 7046832169) (lf 126455112319016) (lf 7046832169) (lf 7046832169)) (node (lf 114912724082885) (lf 126458199326806) (lf 114912724082885) (lf 114912724082885)) (node (lf 108203214782563847118798918) (lf 5903651740395191353366) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 117108257235077) (lf 3408241) (lf 117108257235077) (lf 117108257235077)) (node (lf 16040583343) (lf 9150539918246993887276) (lf 16040583343) (lf 16040583343)) (node (lf 8043744303020015894674) (lf 128658296356966) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7449960551) (lf 1071961172301299748) (lf 7449960551) (lf 7449960551))) (node (node (lf 972865490711117960) (lf 116558433779736) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 3691421737) (lf 8412670159695316156468) (lf 3691421737) (lf 3691421737)) (node (lf 136903762043093) (lf 8486529212276024311894) (lf 136903762043093) (lf 136903762043093)) (lf 7986798647))) (node (node (node (lf 2483101701) (lf 3178789) (lf 2483101701) (lf 2483101701)) (node (lf 123705863905425) (lf 131951865233436) (lf 123705863905425) (lf 123705863905425)) (node (lf 1026932878448541828) (lf 117660227125306) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 12986944727638820388896) (lf 7010429357724455305228) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 2214731785) (lf 3342673) (lf 2214731785) (lf 2214731785)) (node (lf 96218878664867) (lf 7896161319033439420456) (lf 96218878664867) (lf 96218878664867)) (node (lf 7449731147) (lf 128658162139236) (lf 7449731147) (lf 7449731147)) (node (lf 62129454243941) (lf 7453340372176197894166) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10256777031044749778962) (lf 3187075) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 797232803100295312) (lf 9150620983040286703660) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 119311307415701) (lf 8634058123372137234508) (lf 119311307415701) (lf 119311307415701)) (node (lf 1974385) (lf 8781505956480817807402) (lf 1974385) (lf 1974385))) (node (node (lf 120409073901723) (lf 136349643374616) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638576050203) (lf 8486511179185817124916) (lf 34638576050203) (lf 34638576050203)) (node (lf 52233044189211) (lf 9150639022727563657306) (lf 52233044189211) (lf 52233044189211)) (lf 136905775456473))) (node (node (node (lf 1188972292932182020) (lf 3457325) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 55528357437477) (lf 8486484144393913319452) (lf 55528357437477) (lf 55528357437477)) (node (lf 1035945575865442498) (lf 8855464078357723643962) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7181492323) (lf 720652908743622668) (lf 7181492323) (lf 7181492323))) (node (node (lf 7674638256168252833928) (lf 3244383) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 33538393350187) (lf 8043600165833586163756) (lf 33538393350187) (lf 33538393350187)) (node (lf 62128917192783) (lf 131955086458956) (lf 62128917192783) (lf 62128917192783)) (node (lf 132506789404841) (lf 8781442897289941483546) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 963870386419851410) (lf 6198808653873847435288) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12550824099) (lf 8412553066105004310580) (lf 12550824099) (lf 12550824099)) (node (lf 119311441748119) (lf 8855401042256591503444) (lf 119311441748119) (lf 119311441748119)) (node (lf 16174948529) (lf 8781560010671462629438) (lf 16174948529) (lf 16174948529))) (node (node (lf 85837127663781805736280084) (lf 8264898035527627112476) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4094124077) (lf 112162400469046) (lf 4094124077) (lf 4094124077)) (node (lf 122060489179290) (lf 9150639029324633423974) (lf 122060489179290) (lf 122060489179290)) (lf 3162371))) (node (node (node (lf 112709673787525) (lf 3359035) (lf 112709673787525) (lf 112709673787525)) (node (lf 26940786663461) (lf 94569274638376) (lf 26940786663461) (lf 26940786663461)) (node (lf 129207314800843) (lf 125358016593996) (lf 129207314800843) (lf 129207314800843)) (node (lf 13134604255219359170596) (lf 720657306790133780) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 1220629) (lf 3408231) (lf 1220629) (lf 1220629)) (node (lf 1433647) (lf 119858310889516) (lf 1433647) (lf 1433647)) (node (lf 1080987069898653840) (lf 136353804124246) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 13355938164155175485482) (lf 8781505950983259668512) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 5972893705) (lf 8264916047727113371672) (lf 5972893705) (lf 5972893705)) (node (lf 1499191) (lf 116560312827956) (lf 1499191) (lf 1499191)) (node (lf 9076770979996205891734) (lf 8634112170965712289876) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1859763) (lf 8781650092559614853200) (lf 1859763) (lf 1859763))) (node (node (lf 6375612447) (lf 8633886960198017777692) (lf 6375612447) (lf 6375612447)) (node (lf 860289795624386718) (lf 126456051843126) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 53332690034719) (lf 7010438362724686807048) (lf 53332690034719) (lf 53332690034719)) (lf 3293453)))) (node (node (node (node (lf 548883) (lf 3293467) (lf 548883) (lf 548883)) (node (lf 18143888220177) (lf 126454307012636) (lf 18143888220177) (lf 18143888220177)) (node (lf 11953868503918561476612) (lf 112162668904506) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1004422578034032798) (lf 7969849198544423469064) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 1302673) (lf 3342663) (lf 1302673) (lf 1302673)) (node (lf 11812544648) (lf 112161460944936) (lf 11812544648) (lf 11812544648)) (node (lf 114362968260804) (lf 123159932829786) (lf 114362968260804) (lf 114362968260804)) (node (lf 135805726957799) (lf 8191075027137100775446) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 117110136348821) (lf 3359091) (lf 117110136348821) (lf 117110136348821)) (node (lf 11215841098488869093392) (lf 9150548925446248644652) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 46734814781461) (lf 136355146301546) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507192090855) (lf 999917870841004068) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 50031738724379) (lf 126454038577176) (lf 50031738724379) (lf 50031738724379)) (node (lf 8120623145) (lf 9150539922645040398388) (lf 8120623145) (lf 8120623145)) (node (lf 136904298930389) (lf 9150639020528540401750) (lf 136904298930389) (lf 136904298930389)) (lf 16712130743))) (node (node (node (lf 2483200005) (lf 3162407) (lf 2483200005) (lf 2483200005)) (node (lf 1008894837821505680) (lf 8265060165114212745244) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1468220762757849154) (lf 128655343566906) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 15101321425) (lf 7674512144379207122956) (lf 15101321425) (lf 15101321425))) (node (node (lf 5436088337) (lf 3473749) (lf 5436088337) (lf 5436088337)) (node (lf 129204227498147) (lf 8486457129393218813992) (lf 129204227498147) (lf 129204227498147)) (node (lf 14027448523) (lf 131956831289446) (lf 14027448523) (lf 14027448523)) (node (lf 66527500754985) (lf 8781505945485701529622) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 87421443301523) (lf 3416479) (lf 87421443301523) (lf 87421443301523)) (node (lf 1080961228892078224) (lf 100067638165556) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 117112082825364) (lf 8634085144969901506636) (lf 117112082825364) (lf 117112082825364)) (node (lf 62129454063665) (lf 7969849220534656024624) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 981886983952629915) (lf 8043744270026546003992) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 11584825526706189451290) (lf 8855464075059188760628) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 50033349713947) (lf 8855464099248444571744) (lf 50033349713947) (lf 50033349713947)) (lf 958525))) (node (node (node (lf 92919001391241) (lf 3244337) (lf 92919001391241) (lf 92919001391241)) (node (lf 55528894275589) (lf 8634085118581622439964) (lf 55528894275589) (lf 55528894275589)) (node (lf 12175256455500821782594) (lf 1753174) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 15369789603) (lf 7010555458514021908492) (lf 15369789603) (lf 15369789603))) (node (node (lf 1812127763) (lf 3375457) (lf 1812127763) (lf 1812127763)) (node (lf 33538393350181) (lf 116559775957036) (lf 33538393350181) (lf 33538393350181)) (node (lf 101553901350691461298487312) (lf 123159530176596) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 136904835899561) (lf 8781559990880253329434) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 18143619768329) (lf 85772107743256) (lf 18143619768329) (lf 18143619768329)) (node (lf 3557187621) (lf 1474612) (lf 3557187621) (lf 3557187621)) (node (lf 135804250415303) (lf 8634058127770183745620) (lf 135804250415303) (lf 135804250415303)) (node (lf 958515) (lf 8191327250706466537534) (lf 958515) (lf 958515))) (node (node (lf 88521223397517) (lf 7527046286976412385308) (lf 88521223397517) (lf 88521223397517)) (node (lf 4094009373) (lf 123157516910646) (lf 4094009373) (lf 4094009373)) (node (lf 6241869909) (lf 855777395541000234) (lf 6241869909) (lf 6241869909)) (lf 3318163))) (node (node (node (lf 95118293049477) (lf 3506491) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288670247) (lf 8043591156435308150824) (lf 3288670247) (lf 3288670247)) (node (lf 1053962173398221003) (lf 136353133035596) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 127558718603460) (lf 8191075026037589147668) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 46732801155093) (lf 3342697) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449485359) (lf 128654404042796) (lf 7449485359) (lf 7449485359)) (node (lf 6107619411) (lf 128657491050586) (lf 6107619411) (lf 6107619411)) (node (lf 129207851638955) (lf 7969930276531855818784) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 88520954929289) (lf 98966247473176) (lf 88520954929289) (lf 88520954929289)) (node (lf 3691307031) (lf 126455917625396) (lf 3691307031) (lf 3691307031)) (node (lf 53332287348821) (lf 9150639019429028773972) (lf 53332287348821) (lf 53332287348821)) (lf 958565)) (node (node (lf 4228112407) (lf 100066027552796) (lf 4228112407) (lf 4228112407)) (node (lf 5033746499) (lf 7822338321638029361206) (lf 5033746499) (lf 5033746499)) (node (lf 6376087639) (lf 5903651732698609958920) (lf 6376087639) (lf 6376087639)) (lf 3260687)))) (node (node (node (node (lf 1335429) (lf 3473693) (lf 1335429) (lf 1335429)) (node (lf 87046200935750735069642768) (lf 112160655638556) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125907840311491) (lf 123157785346106) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332690018385) (lf 8781695088973470040072) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1695903) (lf 3342667) (lf 1695903) (lf 1695903)) (node (lf 127555161366664) (lf 125355600674856) (lf 127555161366664) (lf 127555161366664)) (node (lf 114362968211596) (lf 131956025983066) (lf 114362968211596) (lf 114362968211596)) (node (lf 135805726941383) (lf 972859988789985302) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 7822230220957885309074) (lf 3539315) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11216124826914795094032) (lf 8486511174787770613804) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 102762974726248130400632900) (lf 8486457149184428113996) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 131407411994831) (lf 1071984262045827108) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10404369013426501148690) (lf 112160387203096) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 8120606745) (lf 8855401024664405458996) (lf 8120606745) (lf 8120606745)) (node (lf 1117015867454570708) (lf 8855446081551400173658) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 1117028512710705334))) (node (node (node (lf 13221568645) (lf 3309863) (lf 13221568645) (lf 13221568645)) (node (lf 2617548835) (lf 8412670146501176623132) (lf 2617548835) (lf 2617548835)) (node (lf 12027736550504854511682) (lf 8265096210403906191418) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 123709622460577) (lf 8781316788803793485836) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 11879456909) (lf 3424599) (lf 11879456909) (lf 11879456909)) (node (lf 129205167022243) (lf 8486511172588747358248) (lf 129205167022243) (lf 129205167022243)) (node (lf 13893198023) (lf 136355548954736) (lf 13893198023) (lf 13893198023)) (node (lf 66528037642281) (lf 8781695096670051434518) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 118208171548823) (lf 3539325) (lf 118208171548823) (lf 118208171548823)) (node (lf 3959873587) (lf 8264961099116549947444) (lf 3959873587) (lf 3959873587)) (node (lf 52232775720983) (lf 8634112166567665778764) (lf 52232775720983) (lf 52232775720983)) (node (lf 16175194345) (lf 8781623053369664536624) (lf 16175194345) (lf 16175194345))) (node (node (lf 18143888236565) (lf 8855419023669752184856) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911211163) (lf 9150620987438333214772) (lf 105015911211163) (lf 105015911211163)) (node (lf 12765561280206010400794) (lf 9150621011627589025888) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 210014640652382))) (node (node (node (lf 92369178402948) (lf 3391797) (lf 92369178402948) (lf 92369178402948)) (node (lf 56628003282983) (lf 8855464061865049227292) (lf 56628003282983) (lf 56628003282983)) (node (lf 113813212455107) (lf 1884262) (lf 113813212455107) (lf 113813212455107)) (node (lf 15772442819) (lf 8191237151226128269324) (lf 15772442819) (lf 15772442819))) (node (node (lf 12013707411) (lf 3514795) (lf 12013707411) (lf 12013707411)) (node (lf 11068316684945203691532) (lf 125355869110316) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 132506252353741) (lf 131955623329876) (lf 132506252353741) (lf 132506252353741)) (node (lf 1117024664621449384) (lf 999887084515000352) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 48929945346057) (lf 9150287705672744402968) (lf 48929945346057) (lf 48929945346057)) (node (lf 4094074901) (lf 119858847760436) (lf 4094074901) (lf 4094074901)) (node (lf 118211661586583) (lf 8486511196778003169364) (lf 118211661586583) (lf 118211661586583)) (node (lf 811091) (lf 7969930296323065118788) (lf 811091) (lf 811091))) (node (node (lf 87971467575444) (lf 98966515908636) (lf 87971467575444) (lf 87971467575444)) (node (lf 11732412989545260630046) (lf 131953610063926) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6510321741) (lf 5460866824533992112136) (lf 6510321741) (lf 6510321741)) (lf 3178761))) (node (node (node (lf 774704907479523460) (lf 3277119) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 7046766631) (lf 7822257249148155150376) (lf 7046766631) (lf 7046766631)) (node (lf 44535388921925) (lf 125358553464916) (lf 44535388921925) (lf 44535388921925)) (node (lf 15571132612) (lf 8191237155624174780436) (lf 15571132612) (lf 15571132612))) (node (node (lf 99516071190675) (lf 3457387) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228243495) (lf 8043699245025388494892) (lf 4228243495) (lf 4228243495)) (node (lf 14698586323) (lf 126458870415456) (lf 14698586323) (lf 14698586323)) (node (lf 129207784521898) (lf 114354578309156) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 119307817394325) (lf 100065759117336) (lf 119307817394325) (lf 119307817394325)) (node (lf 105015642841239) (lf 7822338320538517733428) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287348761) (lf 8634058128869695373398) (lf 53332287348761) (lf 53332287348761)) (lf 991351)) (node (node (lf 10805829783) (lf 7822257242551085383708) (lf 10805829783) (lf 10805829783)) (node (lf 14161584323) (lf 8043735279319965663286) (lf 14161584323) (lf 14161584323)) (node (lf 123710025195735) (lf 7969714090555602108424) (lf 123710025195735) (lf 123710025195735)) (lf 3195157)))) (node (node (node (node (lf 1597603) (lf 3244321) (lf 1597603) (lf 1597603)) (node (lf 123705863954585) (lf 123155772080156) (lf 123705863954585) (lf 123705863954585)) (node (lf 125907840311429) (lf 131953878499386) (lf 125907840311429) (lf 125907840311429)) (node (lf 53332287299617) (lf 666609713080860684) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1140957193) (lf 3178833) (lf 1140957193) (lf 1140957193)) (node (lf 58827831877675) (lf 7896125290236420390952) (lf 58827831877675) (lf 58827831877675)) (node (lf 6376005711) (lf 128657893703776) (lf 6376005711) (lf 6376005711)) (node (lf 1108013067185963206) (lf 999881586956877846) (lf 1108013067185963206) (lf 1108013067185963206))) (node (node (lf 1237015) (lf 3424633) (lf 1237015) (lf 1237015)) (node (lf 97318390276241) (lf 8855464070661142249516) (lf 97318390276241) (lf 97318390276241)) (node (lf 102762974726248130400518164) (lf 8265105227498765598796) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8855513644349823500462) (lf 999903577189629990) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 102814874558611) (lf 125354526933016) (lf 102814874558611) (lf 102814874558611)) (node (lf 1405189058061467672) (lf 8634058110177997701172) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 1117015867454554264) (lf 8634112174264247173210) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 8121032793))) (node (node (node (lf 882786900221427845) (lf 3244331) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 15235113123) (lf 9150539909450900865052) (lf 15235113123) (lf 15235113123)) (node (lf 117661570228418) (lf 9150539925943575281722) (lf 117661570228418) (lf 117661570228418)) (node (lf 1859683) (lf 693631310845132812) (lf 1859683) (lf 1859683))) (node (node (lf 14026940553) (lf 3391835) (lf 14026940553) (lf 14026940553)) (node (lf 1053944578930204834) (lf 9150395803058917769260) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 16040714439) (lf 123158993305676) (lf 16040714439) (lf 16040714439)) (node (lf 132506789404901) (lf 7231844337501482516506) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 819742003801809042) (lf 3441023) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12148170899) (lf 102266661453876) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151174) (lf 9150666036628746534988) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507191877809) (lf 8781532989073698357310) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 33537051025429) (lf 9150638986443679940632) (lf 33537051025429) (lf 33537051025429)) (node (lf 104466155389082) (lf 102266795671606) (lf 104466155389082) (lf 104466155389082)) (node (lf 122610245001371) (lf 8855473108646722584676) (lf 122610245001371) (lf 122610245001371)) (lf 2040049))) (node (node (node (lf 42334217805837) (lf 3408183) (lf 42334217805837) (lf 42334217805837)) (node (lf 10847144912192706764834) (lf 8855491083462813499420) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 129206375243971) (lf 116561923440716) (lf 129206375243971) (lf 129206375243971)) (node (lf 57731139264581) (lf 693635708891643924) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 14161207443) (lf 3457381) (lf 14161207443) (lf 14161207443)) (node (lf 11812577450) (lf 136350985551916) (lf 11812577450) (lf 11812577450)) (node (lf 1080987069898670284) (lf 125358687682646) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1630363545429098570) (lf 8781442900588476366880) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 5972893717) (lf 6862963498122637312024) (lf 5972893717) (lf 5972893717)) (node (lf 1482930) (lf 128654940913716) (lf 1482930) (lf 1482930)) (node (lf 135804116066455) (lf 8486529211176512684116) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023651) (lf 8781695123058330501190) (lf 2023651) (lf 2023651))) (node (node (lf 1302559) (lf 8043591149838238384156) (lf 1302559) (lf 1302559)) (node (lf 105015844192430) (lf 117659958689846) (lf 105015844192430) (lf 105015844192430)) (node (lf 6241755165) (lf 5682263782215928414216) (lf 6241755165) (lf 6241755165)) (lf 3293449))) (node (node (node (lf 918828892453707908) (lf 3178821) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 57727649128485) (lf 117659019165736) (lf 57727649128485) (lf 57727649128485)) (node (lf 51132458639373) (lf 136353669906516) (lf 51132458639373) (lf 51132458639373)) (node (lf 57731273252903) (lf 8191327227616722354196) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 86321931657349) (lf 3285391) (lf 86321931657349) (lf 86321931657349)) (node (lf 12819243183) (lf 7896161321232462676012) (lf 12819243183) (lf 12819243183)) (node (lf 14430134467) (lf 126459138850916) (lf 14430134467) (lf 14430134467)) (node (lf 7584211051) (lf 855780690384781348) (lf 7584211051) (lf 7584211051))) (node (node (lf 7969714099905612644488) (lf 102264782405656) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1107989974220161174) (lf 9150503893848021368884) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 66526426865689) (lf 8486511197877514797142) (lf 66526426865689) (lf 66526426865689)) (lf 974951)) (node (node (lf 12819095707) (lf 8855274910680699322396) (lf 12819095707) (lf 12819095707)) (node (lf 15235342531) (lf 8634031089679745056822) (lf 15235342531) (lf 15235342531)) (node (lf 123710025162911) (lf 792708304429416456) (lf 123710025162911) (lf 123710025162911)) (lf 3227927))))) (node (node (node (node (node (lf 286725) (lf 3195163) (lf 286725) (lf 286725)) (node (lf 8191210140627843104918) (lf 119857237147676) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 55531042021443) (lf 8855491097756464660534) (lf 55531042021443) (lf 55531042021443)) (node (lf 1008928926708973726) (lf 972852292208607240) (lf 1008928926708973726) (lf 1008928926708973726))) (node (node (lf 647199) (lf 3227975) (lf 647199) (lf 647199)) (node (lf 57727649128457) (lf 128654135607336) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912724082829) (lf 128657222615126) (lf 114912724082829) (lf 114912724082829)) (node (lf 108203214782563847118798886) (lf 7010456384819777716246) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 117110136316053) (lf 3441009) (lf 117110136316053) (lf 117110136316053)) (node (lf 1450033) (lf 8043744281021662281772) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 131956831289446) (lf 1744981) (lf 1744981)) (node (lf 7449960527) (lf 972888576092618788) (lf 7449960527) (lf 7449960527))) (node (node (lf 1269787) (lf 119856968712216) (lf 1269787) (lf 1269787)) (node (lf 3691421721) (lf 8486457135990288580660) (lf 3691421721) (lf 3691421721)) (node (lf 119311441764505) (lf 8855473100950141190230) (lf 119311441764505) (lf 119311441764505)) (lf 7986667575))) (node (node (node (lf 4630585349) (lf 3195173) (lf 4630585349) (lf 4630585349)) (node (lf 725166411895472272) (lf 136349911810076) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 1026937276495052932) (lf 119859250413626) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 123710025179345) (lf 7231790286609372577804) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 3288473609) (lf 3375445) (lf 3288473609) (lf 3288473609)) (node (lf 102816082665643) (lf 8043735271623384268840) (lf 102816082665643) (lf 102816082665643)) (node (lf 6375989319) (lf 131956697071716) (lf 6375989319) (lf 6375989319)) (node (lf 66527500755045) (lf 7674701301061115166742) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10256777044238889312274) (lf 3219847) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 1080961229026328744) (lf 8855491092258906521644) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 118761551708356) (lf 8855419052257054507084) (lf 118761551708356) (lf 118761551708356)) (node (lf 62129856913489) (lf 7674728333653995716650) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 120409073868947) (lf 8043735262827291246616) (lf 120409073868947) (lf 120409073868947)) (node (lf 32439015923739) (lf 8634085131775761973300) (lf 32439015923739) (lf 32439015923739)) (node (lf 51133398278219) (lf 9150666044325327929434) (lf 51133398278219) (lf 51133398278219)) (lf 16712016089))) (node (node (node (lf 1188972293469052932) (lf 3522861) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 55528894308389) (lf 8855419025868775440412) (lf 55528894308389) (lf 55528894308389)) (node (lf 1663051) (lf 9150639005135377612858) (lf 1663051) (lf 1663051)) (node (lf 15504023779) (lf 7231844329804901122060) (lf 15504023779) (lf 15504023779))) (node (node (lf 1204243) (lf 3277151) (lf 1204243) (lf 1204243)) (node (lf 26941055131661) (lf 102266124582956) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192781) (lf 136353133035596) (lf 62128917192781) (lf 62128917192781)) (node (lf 136904835915945) (lf 7969849208440028119066) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1253401) (lf 6346382606463792283672) (lf 1253401) (lf 1253401)) (node (lf 12550824083) (lf 8633913994989921583156) (lf 12550824083) (lf 12550824083)) (node (lf 122610110881991) (lf 8265123246295321624660) (lf 122610110881991) (lf 122610110881991)) (node (lf 1085498367650955440) (lf 7969930293024530235454) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 85837127663781805736280076) (lf 8412471988117571960860) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4094124061) (lf 116560447045686) (lf 4094124061) (lf 4094124061)) (node (lf 120410617757850) (lf 9150666050922397696102) (lf 120410617757850) (lf 120410617757850)) (lf 3187075))) (node (node (node (lf 95118293082253) (lf 3391803) (lf 95118293082253) (lf 95118293082253)) (node (lf 2751782949) (lf 8043555127638289121320) (lf 2751782949) (lf 2751782949)) (node (lf 129207314768067) (lf 126457528238156) (lf 129207314768067) (lf 129207314768067)) (node (lf 13134604253569890156580) (lf 7231844334202947633172) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 46732801122323) (lf 3424615) (lf 46732801122323) (lf 46732801122323)) (node (lf 3288719403) (lf 123156845821996) (lf 3288719403) (lf 3288719403)) (node (lf 1728595) (lf 123159932829786) (lf 1728595) (lf 1728595)) (node (lf 131407411962059) (lf 7674728328156437577760) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 88520954929301) (lf 8633850929201975492632) (lf 88520954929301) (lf 88520954929301)) (node (lf 3691405335) (lf 117659824472116) (lf 3691405335) (lf 3691405335)) (node (lf 9076798002144061472918) (lf 8855473099850629562452) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1728691) (lf 8781695128555888640080) (lf 1728691) (lf 1728691))) (node (node (lf 2080595991) (lf 8855247889082935050268) (lf 2080595991) (lf 2080595991)) (node (lf 1597507) (lf 128655075131446) (lf 1597507) (lf 1597507)) (node (lf 6510338135) (lf 7969669054559328321544) (lf 6510338135) (lf 6510338135)) (lf 3162383)))) (node (node (node (node (lf 548899) (lf 3326235) (lf 548899) (lf 548899)) (node (lf 53328528777241) (lf 128653330300956) (lf 53328528777241) (lf 53328528777241)) (node (lf 11953940561512599404548) (lf 116560715481146) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1843297) (lf 8191210127429340741640) (lf 1843297) (lf 1843297))) (node (node (lf 1433745) (lf 3162443) (lf 1433745) (lf 1433745)) (node (lf 15570698409) (lf 116559507521576) (lf 15570698409) (lf 15570698409)) (node (lf 936861435992506508) (lf 125358956118106) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 131407277777095) (lf 8560009908611962896406) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 117110136283269) (lf 3391859) (lf 117110136283269) (lf 117110136283269)) (node (lf 11216124826914795126824) (lf 8265123224305089069100) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 51133264076869) (lf 136355548954736) (lf 51133264076869) (lf 51133264076869)) (node (lf 132507192090831) (lf 1071975465952673828) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 50031738740763) (lf 128653061865496) (lf 50031738740763) (lf 50031738740763)) (node (lf 8120623129) (lf 8043744285419708792884) (lf 8120623129) (lf 8120623129)) (node (lf 123709622493337) (lf 8412724223781565628506) (lf 123709622493337) (lf 123709622493337)) (lf 16577781975))) (node (node (node (lf 4630814725) (lf 3211559) (lf 4630814725) (lf 4630814725)) (node (lf 1008894837821472912) (lf 9150503880653881835548) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1468229558850871362) (lf 131953878499386) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 123710025113761) (lf 7969660049559096819724) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 5436219409) (lf 3490133) (lf 5436219409) (lf 5436219409)) (node (lf 129205167038635) (lf 8043744278822639026216) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027448519) (lf 136354877866086) (lf 14027448519) (lf 14027448519)) (node (lf 66528037642341) (lf 7674728322658879438870) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 100615582834835) (lf 3441021) (lf 100615582834835) (lf 100615582834835)) (node (lf 1466419) (lf 100067638165556) (lf 1466419) (lf 1466419)) (node (lf 118761551593620) (lf 8855446073854818779212) (lf 118761551593620) (lf 118761551593620)) (node (lf 1657386792662138960) (lf 8781505959779352690736) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 981886983818403986) (lf 8265105198911463276568) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 11584834533905444192282) (lf 9150611980239078457396) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 12765570287955625001034) (lf 9150612004428334268512) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 761917))) (node (node (node (lf 756688309946753156) (lf 3260721) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 88253503491431971867082756) (lf 8855446047466539712540) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12175328513094859710530) (lf 1785946) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 15772475619) (lf 8781442889593360089100) (lf 15772475619) (lf 15772475619))) (node (node (lf 82814444134824463330082835) (lf 3408225) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 26941055082509) (lf 117659287601196) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396716473473078771728) (lf 125358553464916) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1117024664621465828) (lf 8191327230915257237530) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 2214797335) (lf 8043483061248158040088) (lf 2214797335) (lf 2214797335)) (node (lf 3557187605) (lf 112162266251316) (lf 3557187605) (lf 3557187605)) (node (lf 119311441649815) (lf 8855419056655101018196) (lf 119311441649815) (lf 119311441649815)) (node (lf 974947) (lf 8781623061066245931070) (lf 974947) (lf 974947))) (node (node (lf 86322065875085) (lf 7822194192156302082076) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564735) (lf 125356540198966) (lf 1564735) (lf 1564735)) (node (lf 6241869901) (lf 972881980969123902) (lf 6241869901) (lf 6241869901)) (lf 3350935))) (node (node (node (lf 112710479093893) (lf 3522875) (lf 112710479093893) (lf 112710479093893)) (node (lf 26940786663433) (lf 100066832859176) (lf 26940786663433) (lf 26940786663433)) (node (lf 1053962173263995074) (lf 117661971955796) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 15571132642) (lf 999880487445233684) (lf 15571132642) (lf 15571132642))) (node (node (lf 46732801187861) (lf 3359083) (lf 46732801187861) (lf 46732801187861)) (node (lf 3154468903) (lf 131952938975276) (lf 3154468903) (lf 3154468903)) (node (lf 5839151171) (lf 131956025983066) (lf 5839151171) (lf 5839151171)) (node (lf 130857656139978) (lf 8781650066171335786528) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 119307817394327) (lf 8043591147639215128600) (lf 119307817394327) (lf 119307817394327)) (node (lf 7986405399) (lf 128654940913716) (lf 7986405399) (lf 7986405399)) (node (lf 66526426882133) (lf 9150666041026793046100) (lf 66526426882133) (lf 66526426882133)) (lf 958549)) (node (node (lf 6375596055) (lf 8855256896282189807644) (lf 6375596055) (lf 6375596055)) (node (lf 6644359235) (lf 8043699250522946633782) (lf 6644359235) (lf 6644359235)) (node (lf 6376087631) (lf 720650709586149384) (lf 6376087631) (lf 6376087631)) (lf 3293455)))) (node (node (node (node (lf 1597573) (lf 3490077) (lf 1597573) (lf 1597573)) (node (lf 10625756950164884619280) (lf 116558702215196) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 125908377182403) (lf 125356808634426) (lf 125908377182403) (lf 125908377182403)) (node (lf 53332690018337) (lf 5534689831825006821388) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1695919) (lf 3375437) (lf 1695919) (lf 1695919)) (node (lf 127555161366664) (lf 126455112319016) (lf 127555161366664) (lf 127555161366664)) (node (lf 1695823) (lf 136354072559706) (lf 1695823) (lf 1695823)) (node (lf 9076870068535266394310) (lf 999881586956861462) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 7822230218758660702340) (lf 3252619) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 97318524526761) (lf 8634085127377715462188) (lf 97318524526761) (lf 97318524526761)) (node (lf 102762974726248130400632852) (lf 8634031101774372962380) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 131407411994799) (lf 972874282441244710) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 87421711769747) (lf 116558433779736) (lf 87421711769747) (lf 87421711769747)) (node (lf 8120508441) (lf 9150548929844295155764) (lf 8120508441) (lf 8120508441)) (node (lf 1008925627905638552) (lf 9150593986731289870426) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 2039929))) (node (node (node (lf 10000375941) (lf 3326247) (lf 10000375941) (lf 10000375941)) (node (lf 2885984291) (lf 8486457122796149047324) (lf 2885984291) (lf 2885984291)) (node (lf 118211393151171) (lf 8412670162993851039802) (lf 118211393151171) (lf 118211393151171)) (node (lf 15101272225) (lf 675616912335618060) (lf 15101272225) (lf 15101272225))) (node (node (lf 14026940557) (lf 3490135) (lf 14026940557) (lf 14026940557)) (node (lf 837765199746654370) (lf 8855473075661373751336) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 14966972619) (lf 116561923440716) (lf 14966972619) (lf 14966972619)) (node (lf 13282160193960349040680) (lf 720660605190799386) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 118209782161559) (lf 3359103) (lf 118209782161559) (lf 118209782161559)) (node (lf 12282405043) (lf 8412535051706494795828) (lf 12282405043) (lf 12282405043)) (node (lf 48934106488855) (lf 8855473095452583051340) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507192074449) (lf 7674728344649111994430) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 18143888236557) (lf 8634112137980363456536) (lf 18143888236557) (lf 18143888236557)) (node (lf 102816351084699) (lf 8855491096656953032756) (lf 102816351084699) (lf 102816351084699)) (node (lf 12765570287405265141786) (lf 8855491120846208843872) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 210014640652350))) (node (node (node (lf 92369178460297) (lf 3424565) (lf 92369178460297) (lf 92369178460297)) (node (lf 56628540203047) (lf 9150611967044938924060) (lf 56628540203047) (lf 56628540203047)) (node (lf 120410416455883) (lf 1917034) (lf 120410416455883) (lf 120410416455883)) (node (lf 15772442787) (lf 8191327223218675843084) (lf 15772442787) (lf 15772442787))) (node (node (lf 14161191059) (lf 3375461) (lf 14161191059) (lf 14161191059)) (node (lf 11068316686594672459788) (lf 126455380754476) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 123709085556881) (lf 136353669906516) (lf 123709085556881) (lf 123709085556881)) (node (lf 1925227) (lf 1071944679626670112) (lf 1925227) (lf 1925227))) (node (node (lf 5972893719) (lf 92369177608216) (lf 5972893719) (lf 5972893719)) (node (lf 3557072917) (lf 123157382692916) (lf 3557072917) (lf 3557072917)) (node (lf 135804653068487) (lf 8634085149367948017748) (lf 135804653068487) (lf 135804653068487)) (node (lf 811059) (lf 8191291225207982391364) (lf 811059) (lf 811059))) (node (node (lf 87971467575436) (lf 98966515908636) (lf 87971467575436) (lf 87971467575436)) (node (lf 105015911309487) (lf 136351656640566) (lf 105015911309487) (lf 105015911309487)) (node (lf 6510321693) (lf 5682227753418909384712) (lf 6510321693) (lf 6510321693)) (lf 3211529))) (node (node (node (lf 918820095555379332) (lf 3309887) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 57727112241161) (lf 1376296) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535388921869) (lf 126458065109076) (lf 44535388921869) (lf 44535388921869)) (node (lf 1892455) (lf 7674755343157132083220) (lf 1892455) (lf 1892455))) (node (node (lf 117108257235091) (lf 3506539) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449468967) (lf 8265060173910305767468) (lf 7449468967) (lf 7449468967)) (node (lf 14295916739) (lf 128657893703776) (lf 14295916739) (lf 14295916739)) (node (lf 1071985919098699946) (lf 118753161691172) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 119307280490633) (lf 8264961083723387158552) (lf 119307280490633) (lf 119307280490633)) (node (lf 135802505322647) (lf 8043699249423435006004) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426882073) (lf 8855419057754612645974) (lf 66526426882073) (lf 66526426882073)) (lf 8121147495)) (node (node (lf 12819112095) (lf 8264979100320919928860) (lf 12819112095) (lf 12819112095)) (node (lf 15235326147) (lf 8265096208204882935862) (lf 15235326147) (lf 15235326147)) (node (lf 123710025195727) (lf 8191075019440519381000) (lf 123710025195727) (lf 123710025195727)) (lf 3293461)))) (node (node (node (node (lf 106663500726404) (lf 3277089) (lf 106663500726404) (lf 106663500726404)) (node (lf 88521223381137) (lf 125354795368476) (lf 88521223381137) (lf 88521223381137)) (node (lf 125908377182341) (lf 136351925076026) (lf 125908377182341) (lf 125908377182341)) (node (lf 12986944728738600517712) (lf 666609713215078412) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 2214731789) (lf 3211601) (lf 2214731789) (lf 2214731789)) (node (lf 10994520702001000833058) (lf 8265060171711282511912) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 7449747535) (lf 131956428636256) (lf 7449747535) (lf 7449747535)) (node (lf 1108016365787996358) (lf 6494019608349008805910) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 30238650343447) (lf 3449251) (lf 30238650343447) (lf 30238650343447)) (node (lf 132503030833321) (lf 9150611975841031946284) (lf 132503030833321) (lf 132503030833321)) (node (lf 119311307530437) (lf 9150548943038434689100) (lf 119311307530437) (lf 119311307530437)) (node (lf 1080995317913600174) (lf 1071961172301299750) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 120407060603027) (lf 126454038577176) (lf 120407060603027) (lf 120407060603027)) (node (lf 1531963) (lf 8855419039062914973748) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 8855473103149164445786) (lf 1794139) (lf 1794139)) (lf 13872496543863466164312))) (node (node (node (lf 1122313) (lf 3260715) (lf 1122313) (lf 1122313)) (node (lf 124256760709283) (lf 8634040082585348653084) (lf 124256760709283) (lf 124256760709283)) (node (lf 126457663250626) (lf 8486511182484352008250) (lf 126457663250626) (lf 126457663250626)) (node (lf 6913040483) (lf 693631310979350540) (lf 6913040483) (lf 6913040483))) (node (node (lf 11879587985) (lf 3440987) (lf 11879587985) (lf 11879587985)) (node (lf 1053944579064422562) (lf 100067101294636) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16040845519) (lf 125358016593996) (lf 16040845519) (lf 16040845519)) (node (lf 136904835916005) (lf 972862187813240858) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 963857191877664914) (lf 3473791) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12550856883) (lf 102266661453876) (lf 12550856883) (lf 12550856883)) (node (lf 103367511432038939215151126) (lf 8043744303011894837332) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16175145169) (lf 7969885257028256448574) (lf 16175145169) (lf 16175145169))) (node (node (lf 18143888187405) (lf 92369446043676) (lf 18143888187405) (lf 18143888187405)) (node (lf 102816283967642) (lf 102266795671606) (lf 102816283967642) (lf 102816283967642)) (node (lf 120410684874907) (lf 9150621013826612281444) (lf 120410684874907) (lf 120410684874907)) (lf 2040033))) (node (node (node (lf 9887652997286160605188) (lf 3211577) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 10847144912193109426215) (lf 9150638988642703196188) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 129207314784459) (lf 117661435084876) (lf 129207314784459) (lf 129207314784459)) (node (lf 55531981545509) (lf 693635709025861652) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 12013756563) (lf 3506533) (lf 12013756563) (lf 12013756563)) (node (lf 96768634470540) (lf 112161729380396) (lf 96768634470540) (lf 96768634470540)) (node (lf 1008921229322190992) (lf 126458199326806) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1630363545429098538) (lf 7674701306558673305632) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 2214797321) (lf 94568200896536) (lf 2214797321) (lf 2214797321)) (node (lf 12148162708) (lf 131953475846196) (lf 12148162708) (lf 12148162708)) (node (lf 9076798002144061571270) (lf 8634103163766457532500) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023635) (lf 8781650089261079969866) (lf 2023635) (lf 2023635))) (node (node (lf 2214846491) (lf 8264952078723155656732) (lf 2214846491) (lf 2214846491)) (node (lf 105015844192414) (lf 119858981978166) (lf 105015844192414) (lf 105015844192414)) (node (lf 1826911) (lf 5903624711100845686792) (lf 1826911) (lf 1826911)) (lf 3326217))) (node (node (node (lf 253969) (lf 3195205) (lf 253969) (lf 253969)) (node (lf 2751766537) (lf 119858042454056) (lf 2751766537) (lf 2751766537)) (node (lf 12249052440094493458500) (lf 119861129461846) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 56631493189671) (lf 8560289130689348747284) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 99516339658901) (lf 3309935) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040468655) (lf 8265096202707324796972) (lf 16040468655) (lf 16040468655)) (node (lf 14430134419) (lf 128658162139236) (lf 14430134419) (lf 14430134419)) (node (lf 7584211047) (lf 972874282441244708) (lf 7584211047) (lf 7584211047))) (node (node (lf 972865490711134356) (lf 9150422813661565763608) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 135252212596886) (lf 7896161325630509187124) (lf 135252212596886) (lf 135252212596886)) (node (lf 66526963769369) (lf 8634085150467459645526) (lf 66526963769369) (lf 66526963769369)) (lf 974935)) (node (node (lf 14966579355) (lf 1277980) (lf 14966579355) (lf 14966579355)) (node (lf 14161633475) (lf 8486484158687564480566) (lf 14161633475) (lf 14161633475)) (node (lf 122610245099727) (lf 936823494652755976) (lf 122610245099727) (lf 122610245099727)) (lf 3277079))))) (node (node (node (node (node (lf 548869) (lf 3244315) (lf 548869) (lf 548869)) (node (lf 1318945) (lf 123155772080156) (lf 1318945) (lf 1318945)) (node (lf 55531042086981) (lf 9150639002936354357302) (lf 55531042086981) (lf 55531042086981)) (node (lf 1008928926708908190) (lf 999873890375483400) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 647215) (lf 3260743) (lf 647215) (lf 647215)) (node (lf 7046766601) (lf 131952670539816) (lf 7046766601) (lf 7046766601)) (node (lf 112713566560397) (lf 131955757547606) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407277777123) (lf 7010483406417541988374) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 99516339626117) (lf 3457393) (lf 99516339626117) (lf 99516339626117)) (node (lf 62125695672361) (lf 8265105209906579554348) (lf 62125695672361) (lf 62125695672361)) (node (lf 48933972369477) (lf 136354877866086) (lf 48933972369477) (lf 48933972369477)) (node (lf 7449960495) (lf 972891874627551268) (lf 7449960495) (lf 7449960495))) (node (node (lf 32437673631771) (lf 123155503644696) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120623157) (lf 8634031088580233429044) (lf 8120623157) (lf 8120623157)) (node (lf 123709622509721) (lf 9150621006130030886998) (lf 123709622509721) (lf 123709622509721)) (lf 16712130791))) (node (node (node (lf 1409392645) (lf 3227941) (lf 1409392645) (lf 1409392645)) (node (lf 8264866511433774596240) (lf 7822338307344378200092) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1026937276964839556) (lf 123157785346106) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15101321433) (lf 7305577262904345001996) (lf 15101321433) (lf 15101321433))) (node (node (lf 5435957257) (lf 3391829) (lf 5435957257) (lf 5435957257)) (node (lf 129204361732267) (lf 8265096200508301541416) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449731143) (lf 136354743648356) (lf 7449731143) (lf 7449731143)) (node (lf 66528037642343) (lf 7969849206241004863510) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10256777044239291973655) (lf 3375485) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 1080961229026328720) (lf 9150638997438796218412) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 118761551708308) (lf 9150566957436944203852) (lf 118761551708308) (lf 118761551708308)) (node (lf 62129856913457) (lf 8191327239711350259754) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 837756402579759250) (lf 8634031073187070640152) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11584834534455804051498) (lf 8855446060660679245876) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 51133398212635) (lf 8486529217773582450784) (lf 51133398212635) (lf 51133398212635)) (lf 136905708339416))) (node (node (node (lf 1188972293469110281) (lf 3178801) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 55528894341157) (lf 9150566931048665137180) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829979623499) (lf 1671244) (lf 58829979623499) (lf 58829979623499)) (node (lf 15772459235) (lf 855760899175383052) (lf 15772459235) (lf 15772459235))) (node (node (lf 1543675923) (lf 3318163) (lf 1543675923) (lf 1543675923)) (node (lf 33538124898341) (lf 1409068) (lf 33538124898341) (lf 33538124898341)) (node (lf 12396644407632502292496) (lf 117661971955796) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 136905372803301) (lf 8191210137324945391642) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 18143619768341) (lf 6715317487938654404632) (lf 18143619768341) (lf 18143619768341)) (node (lf 6863008549520194945170) (lf 8855274923874838855732) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135804653084887) (lf 8412697198885266473044) (lf 135804653084887) (lf 135804653084887)) (node (lf 958563) (lf 8191291221909447508030) (lf 958563) (lf 958563))) (node (node (lf 85837127663780156267462668) (lf 8855193845887406506012) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4094074925) (lf 117659958689846) (lf 4094074925) (lf 4094074925)) (node (lf 999919527894007962) (lf 9150666053121420951658) (lf 999919527894007962) (lf 999919527894007962)) (lf 3195139))) (node (node (node (lf 112710479126669) (lf 3440955) (lf 112710479126669) (lf 112710479126669)) (node (lf 22542605918217) (lf 98967321215016) (lf 22542605918217) (lf 22542605918217)) (node (lf 981897982156300482) (lf 128656551526476) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 13134604255219358924836) (lf 7674566191972782178324) (lf 13134604255219358924836) (lf 13134604255219358924836))) (node (node (lf 29139004497941) (lf 3457383) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288719399) (lf 125355869110316) (lf 3288719399) (lf 3288719399)) (node (lf 5839167571) (lf 125358956118106) (lf 5839167571) (lf 5839167571)) (node (lf 131407411962027) (lf 7969876233336327274528) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 84122774184073) (lf 9150359763266782461976) (lf 84122774184073) (lf 84122774184073)) (node (lf 4228309031) (lf 123157382692916) (lf 4228309031) (lf 4228309031)) (node (lf 9076798001593970114710) (lf 9150621005030519259220) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135255098540210) (lf 8781650096957661364312) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 4228112411) (lf 9150395794262824747036) (lf 4228112411) (lf 4228112411)) (node (lf 4765294659) (lf 131953610063926) (lf 4765294659) (lf 4765294659)) (node (lf 6510338127) (lf 8191029983444245594120) (lf 6510338127) (lf 6510338127)) (lf 3211535)))) (node (node (node (node (lf 1161964990027153412) (lf 3375389) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 53328528744465) (lf 131951865233436) (lf 53328528744465) (lf 53328528744465)) (node (lf 11953940565910645915652) (lf 117660227125306) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 53332690051161) (lf 8781505937789120135176) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 1695889) (lf 3195211) (lf 1695889) (lf 1695889)) (node (lf 127555161366664) (lf 117659019165736) (lf 127555161366664) (lf 127555161366664)) (node (lf 114362968260748) (lf 126458467762266) (lf 114362968260748) (lf 114362968260748)) (node (lf 135805324288199) (lf 765694402843934742) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 6641530511650192507012) (lf 3424627) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 91882494582086001678942224) (lf 8486484153190006341676) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 48933972254741) (lf 8043735291414593568844) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507192090799) (lf 1044957166320730148) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10404224882845128286226) (lf 131951596797976) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3557105689) (lf 8412679166894570913844) (lf 3557105689) (lf 3557105689)) (node (lf 136903762026649) (lf 8486511200076538052698) (lf 136903762026649) (lf 136903762026649)) (lf 16577781943))) (node (node (node (lf 9463472261) (lf 3227943) (lf 9463472261) (lf 9463472261)) (node (lf 1008894837687255184) (lf 8043735265026314502172) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1468229559387742274) (lf 136351925076026) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 15101321377) (lf 8191020978444014092300) (lf 15101321377) (lf 15101321377))) (node (node (lf 9731940489) (lf 3359063) (lf 9731940489) (lf 9731940489)) (node (lf 102816082649251) (lf 8634058103580927934504) (lf 102816082649251) (lf 102816082649251)) (node (lf 14966989007) (lf 131957099724906) (lf 14966989007) (lf 14966989007)) (node (lf 62129454227497) (lf 8191237156723686408214) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 118207768879251) (lf 3473789) (lf 118207768879251) (lf 118207768879251)) (node (lf 3691421747) (lf 7822239241346715402292) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 9150593979034708475980) (lf 1761367) (lf 1761367)) (node (lf 1657386792662138928) (lf 8781532981377116962864) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 981886983952621714) (lf 8265123213309972791320) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 105015911276715) (lf 8634112153373526245428) (lf 105015911276715) (lf 105015911276715)) (node (lf 12765570287955625000986) (lf 8634112177562782056544) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 208914994659388))) (node (node (node (lf 83572548509828) (lf 3309873) (lf 83572548509828) (lf 83572548509828)) (node (lf 88255274378863047984037892) (lf 9150593952646429409308) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12175328519692063703115) (lf 1835104) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 15504007363) (lf 8191210129628363997196) (lf 15504007363) (lf 15504007363))) (node (node (lf 10134659219) (lf 3473761) (lf 10134659219) (lf 10134659219)) (node (lf 11068316686594672508964) (lf 119858310889516) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 123709085573325) (lf 126458065109076) (lf 123709085573325) (lf 123709085573325)) (node (lf 1080992019110461608) (lf 8781650062872800903194) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 48930482233367) (lf 8633778871607937433624) (lf 48930482233367) (lf 48930482233367)) (node (lf 33538661834789) (lf 116560312827956) (lf 33538661834789) (lf 33538661834789)) (node (lf 122609976631495) (lf 9150566961834990714964) (lf 122609976631495) (lf 122609976631495)) (node (lf 974931) (lf 8781650082664010203198) (lf 974931) (lf 974931))) (node (node (lf 88521223348365) (lf 8043555121041219354652) (lf 88521223348365) (lf 88521223348365)) (node (lf 4228341815) (lf 126456051843126) (lf 4228341815) (lf 4228341815)) (node (lf 6241869853) (lf 999903578733396030) (lf 6241869853) (lf 6241869853)) (lf 3482023))) (node (node (node (lf 112711552835717) (lf 3162431) (lf 112711552835717) (lf 112711552835717)) (node (lf 57727649128487) (lf 100066832859176) (lf 57727649128487) (lf 57727649128487)) (node (lf 1053962173398212802) (lf 119860995244116) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 127558718603460) (lf 1071938082556919828) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 83418980840616371656237060) (lf 3391851) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 4228243499) (lf 136350985551916) (lf 4228243499) (lf 4228243499)) (node (lf 5839151123) (lf 136354072559706) (lf 5839151123) (lf 5839151123)) (node (lf 130857656139946) (lf 8781695102167609573408) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 119307280507017) (lf 8855247886883911794712) (lf 119307280507017) (lf 119307280507017)) (node (lf 34638307581975) (lf 131953475846196) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106603545) (lf 8412697199984778100822) (lf 48934106603545) (lf 48934106603545)) (lf 958517)) (node (node (lf 6375858207) (lf 102265050841116) (lf 6375858207) (lf 6375858207)) (node (lf 13356277955) (lf 8412634131997808754742) (lf 13356277955) (lf 13356277955)) (node (lf 6376087583) (lf 720650709720367112) (lf 6376087583) (lf 6376087583)) (lf 3326223)))) (node (node (node (node (lf 1335443) (lf 3522845) (lf 1335443) (lf 1335443)) (node (lf 88521357631641) (lf 117658213859356) (lf 88521357631641) (lf 88521357631641)) (node (lf 125908377247941) (lf 126456320278586) (lf 125908377247941) (lf 125908377247941)) (node (lf 53332689952801) (lf 5682263784414951669772) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 113261375897744) (lf 3457357) (lf 113261375897744) (lf 113261375897744)) (node (lf 1400875) (lf 131952670539816) (lf 1400875) (lf 1400875)) (node (lf 5436465227) (lf 125359358771296) (lf 5436465227) (lf 5436465227)) (node (lf 1108016365787996386) (lf 909809593067290646) (lf 1108016365787996386) (lf 1108016365787996386))) (node (node (lf 7822230220957683957892) (lf 3375481) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132503030849709) (lf 8855446056262632734764) (lf 132503030849709) (lf 132503030849709)) (node (lf 102762974708232082422267924) (lf 9150539935839179931724) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1080995317913796814) (lf 909831583300042790) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 102815008792731) (lf 117657945423896) (lf 102815008792731) (lf 102815008792731)) (node (lf 1405152774043533336) (lf 8265123228703135580212) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 9150593986187843240088) (lf 8855464095949909688410) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 8121147497))) (node (node (node (lf 13221601413) (lf 3162411) (lf 13221601413) (lf 13221601413)) (node (lf 2886000675) (lf 8634031075386093895708) (lf 2886000675) (lf 2886000675)) (node (lf 127008023044291) (lf 8634031091878768312378) (lf 127008023044291) (lf 127008023044291)) (node (lf 15101206689) (lf 6272568601973985820684) (lf 15101206689) (lf 15101206689))) (node (node (lf 10805715081) (lf 3277145) (lf 10805715081) (lf 10805715081)) (node (lf 1053937981860438178) (lf 98967589650476) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 16040714443) (lf 117661435084876) (lf 16040714443) (lf 16040714443)) (node (lf 13282196222757368004648) (lf 720660605325017114) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 118209782145171) (lf 3383707) (lf 118209782145171) (lf 118209782145171)) (node (lf 12550840499) (lf 8633895980591412068404) (lf 12550840499) (lf 12550840499)) (node (lf 52232641470535) (lf 9150621000632472748108) (lf 52232641470535) (lf 52232641470535)) (node (lf 132507192074417) (lf 7969876249829001691198) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 33537319477275) (lf 9150620972045170425880) (lf 33537319477275) (lf 33537319477275)) (node (lf 104466155454634) (lf 9150639001836842729524) (lf 104466155454634) (lf 104466155454634)) (node (lf 122610245066955) (lf 9150639026026098540640) (lf 122610245066955) (lf 122610245066955)) (lf 210014640521278))) (node (node (node (lf 1155085) (lf 3473717) (lf 1155085) (lf 1155085)) (node (lf 10846928735012546469922) (lf 8634112140179386712092) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 129206509478091) (lf 1966192) (lf 129206509478091) (lf 129206509478091)) (node (lf 8634112179769926238370) (lf 8781623033578455236620) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 10403111059) (lf 3391845) (lf 10403111059) (lf 10403111059)) (node (lf 97318390292621) (lf 128654404042796) (lf 97318390292621) (lf 97318390292621)) (node (lf 132505178579089) (lf 119861129461846) (lf 132505178579089) (lf 132505178579089)) (node (lf 61030076801099) (lf 8781415878990712094752) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 2214797333) (lf 92369177608216) (lf 2214797333) (lf 2214797333)) (node (lf 33538661720085) (lf 125356405981236) (lf 33538661720085) (lf 33538661720085)) (node (lf 122609976533143) (lf 8855446078252865290324) (lf 122609976533143) (lf 122609976533143)) (node (lf 679987) (lf 8560226106682844512324) (lf 679987) (lf 679987))) (node (node (lf 86321998758028) (lf 7527082315773431414812) (lf 86321998758028) (lf 86321998758028)) (node (lf 105015911309471) (lf 112162400469046) (lf 105015911309471) (lf 105015911309471)) (node (lf 6241820749) (lf 5903588682303826657288) (lf 6241820749) (lf 6241820749)) (lf 3227913))) (node (node (node (lf 918828891648401540) (lf 3350935) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3288670245) (lf 112161460944936) (lf 3288670245) (lf 3288670245)) (node (lf 42336231399437) (lf 128657088397396) (lf 42336231399437) (lf 42336231399437)) (node (lf 61029942616135) (lf 7969930269934786052116) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 117108525670547) (lf 3539307) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449600047) (lf 8633995055385167888428) (lf 7449600047) (lf 7449600047)) (node (lf 14295916691) (lf 131956428636256) (lf 14295916691) (lf 14295916691)) (node (lf 1957999) (lf 122052099227684) (lf 1957999) (lf 1957999))) (node (node (lf 119307817394313) (lf 9150404799263056248856) (lf 119307817394313) (lf 119307817394313)) (node (lf 104465887019158) (lf 8265060178308352278580) (lf 104465887019158) (lf 104465887019158)) (node (lf 66526963769429) (lf 9150566962934502342742) (lf 66526963769429) (lf 66526963769429)) (lf 8121147479)) (node (node (lf 14966595743) (lf 8412553052910864777244) (lf 14966595743) (lf 14966595743)) (node (lf 13624729795) (lf 8412670160794827784246) (lf 13624729795) (lf 13624729795)) (node (lf 123710025195679) (lf 8560009900915381501960) (lf 123710025195679) (lf 123710025195679)) (lf 3162391)))) (node (node (node (node (lf 1089541) (lf 3293473) (lf 1089541) (lf 1089541)) (node (lf 123705863938201) (lf 126454307012636) (lf 123705863938201) (lf 123705863938201)) (node (lf 1026937276964839618) (lf 112162668904506) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 12986944728738600517664) (lf 6272559594774731063308) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 3288473613) (lf 3244369) (lf 3288473613) (lf 3288473613)) (node (lf 10994736874783114616866) (lf 8412634124301227360296) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 5302214727) (lf 136354475212896) (lf 5302214727) (lf 5302214727)) (node (lf 1108016365720846534) (lf 7010555464011580047382) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 47832447000599) (lf 3473785) (lf 47832447000599) (lf 47832447000599)) (node (lf 132503030833297) (lf 8634112148975479734316) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311307530389) (lf 8265123241897275113548) (lf 119311307530389) (lf 119311307530389)) (node (lf 1080995317645164718) (lf 936856480001851430) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 120409073885339) (lf 128653061865496) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638710399019) (lf 9150566944242804670516) (lf 34638710399019) (lf 34638710399019)) (node (lf 52233044189267) (lf 9150621008329054142554) (lf 52233044189267) (lf 52233044189267)) (lf 16712130793))) (node (node (node (lf 9740061028098951421956) (lf 3309867) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 55528894275619) (lf 8855401011470265925660) (lf 55528894275619) (lf 55528894275619)) (node (lf 126458200121538) (lf 8634085135074296856634) (lf 126458200121538) (lf 126458200121538)) (node (lf 7181475939) (lf 7231817308207136849932) (lf 7181475939) (lf 7181475939))) (node (node (lf 14027071633) (lf 3473755) (lf 14027071633) (lf 14027071633)) (node (lf 1417261) (lf 7527091331768779194412) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125297862) (lf 126457528238156) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 128108608659625) (lf 999883785980117018) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 963870386017198226) (lf 3506559) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12282388643) (lf 7822257255745224917044) (lf 12282388643) (lf 12282388643)) (node (lf 122610110882003) (lf 8265105231896812109908) (lf 122610110882003) (lf 122610110882003)) (node (lf 16175145137) (lf 8191246185913173721150) (lf 16175145137) (lf 16175145137))) (node (node (lf 33537319477269) (lf 7527028272577902870556) (lf 33537319477269) (lf 33537319477269)) (node (lf 855786745484361882) (lf 8633913996089433210934) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122060489244874) (lf 8855491123045232099428) (lf 122060489244874) (lf 122060489244874)) (lf 1974497))) (node (node (node (lf 9887797112474236461060) (lf 3277113) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 10847144912193109418018) (lf 9150666010240467468316) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 120410416439491) (lf 119860458373196) (lf 120410416439491) (lf 120410416439491)) (node (lf 57731139018789) (lf 7231817312605183361044) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 14161240211) (lf 3539301) (lf 14161240211) (lf 14161240211)) (node (lf 11611226252) (lf 116559775957036) (lf 11611226252) (lf 11611226252)) (node (lf 1080978823360118928) (lf 128657222615126) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1630363545428901930) (lf 7969849211738563002400) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 48930482233353) (lf 94568200896536) (lf 48930482233353) (lf 48930482233353)) (node (lf 12148162708) (lf 136351522422836) (lf 12148162708) (lf 12148162708)) (node (lf 8191327264458147414166) (lf 8855464092651374805076) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023603) (lf 8191327260602071187536) (lf 2023603) (lf 2023603))) (node (node (lf 2214846487) (lf 8412526031313100505116) (lf 2214846487) (lf 2214846487)) (node (lf 105015844126878) (lf 123157516910646) (lf 105015844126878) (lf 105015844126878)) (node (lf 53332690034775) (lf 7969660047360073564168) (lf 53332690034775) (lf 53332690034775)) (lf 3178765))) (node (node (node (lf 385041) (lf 3227973) (lf 385041) (lf 385041)) (node (lf 7046766629) (lf 123156577386536) (lf 7046766629) (lf 7046766629)) (node (lf 12249052440094493458444) (lf 123159664394326) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 61029808136231) (lf 8781650059574266019860) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 117108525703317) (lf 3342703) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819226795) (lf 8412670155297269645356) (lf 12819226795) (lf 12819226795)) (node (lf 14698569923) (lf 131956697071716) (lf 14698569923) (lf 14698569923)) (node (lf 7584211023) (lf 999895880608120868) (lf 7584211023) (lf 7584211023))) (node (node (lf 972861642219094152) (lf 1245208) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 135252682399894) (lf 8043735278220454035508) (lf 135252682399894) (lf 135252682399894)) (node (lf 12691900407449987498008) (lf 8855446079352376918102) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 974903)) (node (node (lf 12819095703) (lf 112160655638556) (lf 12819095703) (lf 12819095703)) (node (lf 15235375299) (lf 8855419040162426601526) (lf 15235375299) (lf 15235375299)) (node (lf 122610245099679) (lf 999873890375467016) (lf 122610245099679) (lf 122610245099679)) (lf 3293463))))) (node (node (node (node (node (lf 286739) (lf 3277083) (lf 286739) (lf 286739)) (node (lf 53328528793625) (lf 125354795368476) (lf 53328528793625) (lf 53328528793625)) (node (lf 55531042021381) (lf 1523770) (lf 55531042021381) (lf 55531042021381)) (node (lf 1008928926440472734) (lf 7969786148149640167432) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 1216014783430770704) (lf 3293511) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 128104984289417) (lf 136350717116456) (lf 128104984289417) (lf 128104984289417)) (node (lf 114912724033677) (lf 136353804124246) (lf 114912724033677) (lf 114912724033677)) (node (lf 128108608643271) (lf 7969714098252183502870) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 117108525670533) (lf 3482023) (lf 117108525670533) (lf 117108525670533)) (node (lf 62125695672337) (lf 8634040091381441675308) (lf 62125695672337) (lf 62125695672337)) (node (lf 51132995625029) (lf 131957099724906) (lf 51132995625029) (lf 51132995625029)) (node (lf 110620845065368920025317422) (lf 999913472794427428) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 32437539397651) (lf 125354526933016) (lf 32437539397651) (lf 32437539397651)) (node (lf 3691323417) (lf 8855392017465150701620) (lf 3691323417) (lf 3691323417)) (node (lf 136903762043033) (lf 8855491115348650704982) (lf 136903762043033) (lf 136903762043033)) (lf 16712130775))) (node (node (node (lf 2483134469) (lf 3309861) (lf 2483134469) (lf 2483134469)) (node (lf 1008894837821505688) (lf 8043699236229295472668) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1630279) (lf 125356808634426) (lf 1630279) (lf 1630279)) (node (lf 123710025179297) (lf 7453151215494289850380) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 3288604689) (lf 3424597) (lf 3288604689) (lf 3288604689)) (node (lf 102815948431523) (lf 8412670153098246389800) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449862223) (lf 128658296356966) (lf 7449862223) (lf 7449862223)) (node (lf 62129454243881) (lf 8191210135125922136086) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 10256777044239291965458) (lf 3391869) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1080961229026295952) (lf 9150666019036560490540) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 972894631594852500) (lf 8486511192379956658252) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 62129856716849) (lf 8781695107665167712298) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 981871590655615122) (lf 8855392002071987912728) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11584834534455804051482) (lf 9150593965840568942644) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 52232909840411) (lf 8634103170363527299168) (lf 52232909840411) (lf 52232909840411)) (lf 958557))) (node (node (node (lf 92919001325701) (lf 3211569) (lf 92919001325701) (lf 92919001325701)) (node (lf 55528357404677) (lf 8486511165991677591580) (lf 55528357404677) (lf 55528357404677)) (node (lf 58829979639883) (lf 1736788) (lf 58829979639883) (lf 58829979639883)) (node (lf 15369789635) (lf 972854491231846412) (lf 15369789635) (lf 15369789635))) (node (node (lf 1812111379) (lf 3342687) (lf 1812111379) (lf 1812111379)) (node (lf 24741897609229) (lf 112161729380396) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396716465226540220432) (lf 119860995244116) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 132506789388457) (lf 7674728324857902694426) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1677910037) (lf 85772107743256) (lf 1677910037) (lf 1677910037)) (node (lf 1482805) (lf 9150422829054728552500) (lf 1482805) (lf 1482805)) (node (lf 122610110881943) (lf 8486484175180238897236) (lf 122610110881943) (lf 122610110881943)) (node (lf 958547) (lf 8781587032269226901566) (lf 958547) (lf 958547))) (node (node (lf 88521223397525) (lf 94568469331996) (lf 88521223397525) (lf 88521223397525)) (node (lf 4094074909) (lf 119858981978166) (lf 4094074909) (lf 4094074909)) (node (lf 6510321755) (lf 666609718516678668) (lf 6510321755) (lf 6510321755)) (lf 3227907))) (node (node (node (lf 112711552868493) (lf 3473723) (lf 112711552868493) (lf 112711552868493)) (node (lf 57727112241189) (lf 7822230227550390878248) (lf 57727112241189) (lf 57727112241189)) (node (lf 1053955576194228418) (lf 131955086458956) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 128108474425541) (lf 7969714097152671875092) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 46731190542357) (lf 3309929) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228259887) (lf 126455380754476) (lf 4228259887) (lf 4228259887)) (node (lf 6107603027) (lf 126458467762266) (lf 6107603027) (lf 6107603027)) (node (lf 131407411765419) (lf 8191237162221244547104) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 119307280507029) (lf 98966247473176) (lf 119307280507029) (lf 119307280507029)) (node (lf 4228309015) (lf 125356405981236) (lf 4228309015) (lf 4228309015)) (node (lf 1777753) (lf 8855491114249139077204) (lf 1777753) (lf 1777753)) (node (lf 991349) (lf 8781695132953935151192) (lf 991349) (lf 991349))) (node (node (lf 6375596059) (lf 100066027552796) (lf 6375596059) (lf 6375596059)) (node (lf 5033730115) (lf 136351656640566) (lf 5033730115) (lf 5033730115)) (node (lf 6510338079) (lf 8559964864919107715080) (lf 6510338079) (lf 6510338079)) (lf 3244303)))) (node (node (node (node (lf 1204357) (lf 3440925) (lf 1204357) (lf 1204357)) (node (lf 10625473221738958618640) (lf 136349911810076) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 117111747289283) (lf 119859250413626) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332690051153) (lf 8781623031379431981064) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 1433759) (lf 3244363) (lf 1433759) (lf 1433759)) (node (lf 15570641032) (lf 123156577386536) (lf 15570641032) (lf 15570641032)) (node (lf 112713499443340) (lf 128657491050586) (lf 112713499443340) (lf 112713499443340)) (node (lf 131407143526599) (lf 792716001010810902) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7822122132367603810436) (lf 3473779) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11216124826914795126800) (lf 9150566939844758159404) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 51132995510293) (lf 8265096220299510841420) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507192058031) (lf 1071978764487606308) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10404368998033204142098) (lf 136349643374616) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 8120606761) (lf 8634040095779488186420) (lf 8120606761) (lf 8120606761)) (node (lf 136904298930329) (lf 8634085152666482901082) (lf 136904298930329) (lf 136904298930329)) (lf 16577650871))) (node (node (node (lf 10000343173) (lf 3260711) (lf 10000343173) (lf 10000343173)) (node (lf 1335331) (lf 8265096193911231774748) (lf 1335331) (lf 1335331)) (node (lf 1468229559387799623) (lf 7896161328929044070458) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 15101272273) (lf 8559955859918876213260) (lf 15101272273) (lf 15101272273))) (node (node (lf 10805715085) (lf 3408215) (lf 10805715085) (lf 10805715085)) (node (lf 129204361715875) (lf 8855419032465845207080) (lf 129204361715875) (lf 129204361715875)) (node (lf 16040730831) (lf 136355146301546) (lf 16040730831) (lf 16040730831)) (node (lf 66527500738601) (lf 8781650060673777647638) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 100615985504407) (lf 3506557) (lf 100615985504407) (lf 100615985504407)) (node (lf 3959857203) (lf 7896026217641687826484) (lf 3959857203) (lf 3959857203)) (node (lf 52232775721031) (lf 9150611993433217990732) (lf 52232775721031) (lf 52232775721031)) (node (lf 1657386792661942320) (lf 8191327243009885143088) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1286173) (lf 8486484142194890063896) (lf 1286173) (lf 1286173)) (node (lf 105015911276699) (lf 8855473082258443518004) (lf 105015911276699) (lf 105015911276699)) (node (lf 12765570287955624935450) (lf 8855473106447699329120) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 7449862207))) (node (node (node (lf 92368641532036) (lf 3326257) (lf 92368641532036) (lf 92368641532036)) (node (lf 88255274414891845003001860) (lf 8486529180390187106332) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12175328519692063694914) (lf 1867876) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 15504007331) (lf 8781505939988143390732) (lf 15504007331) (lf 15504007331))) (node (node (lf 10403094675) (lf 3490145) (lf 10403094675) (lf 10403094675)) (node (lf 11068316686594672508940) (lf 123156845821996) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 132505178595533) (lf 128657088397396) (lf 132505178595533) (lf 132505178595533)) (node (lf 1117024664621465768) (lf 87963480653856) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 1677910025) (lf 8855139800492854706200) (lf 1677910025) (lf 1677910025)) (node (lf 4094074917) (lf 117659824472116) (lf 4094074917) (lf 4094074917)) (node (lf 122609976631447) (lf 8412724220483030745172) (lf 122609976631447) (lf 122609976631447)) (node (lf 974899) (lf 8781695118660283990078) (lf 974899) (lf 974899))) (node (node (lf 720662262378037388) (lf 8486276978811053899804) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4228341791) (lf 128655075131446) (lf 4228341791) (lf 4228341791)) (node (lf 6510321749) (lf 1071961172771455038) (lf 6510321749) (lf 6510321749)) (lf 3514795))) (node (node (node (lf 112711552966797) (lf 3244351) (lf 112711552966797) (lf 112711552966797)) (node (lf 2751782921) (lf 102265856147496) (lf 2751782921) (lf 2751782921)) (node (lf 1679437) (lf 123159530176596) (lf 1679437) (lf 1679437)) (node (lf 15369781444) (lf 8191147083631627206676) (lf 15369781444) (lf 15369781444))) (node (node (lf 86321931657363) (lf 3441003) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449468971) (lf 7822338316140471222316) (lf 7449468971) (lf 7449468971)) (node (lf 14430150867) (lf 125359358771296) (lf 14430150867) (lf 14430150867)) (node (lf 130857655943338) (lf 96760244781092) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 88520954912905) (lf 100065759117336) (lf 88520954912905) (lf 88520954912905)) (node (lf 93696104730988573316399126) (lf 136351522422836) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 66526963769431) (lf 8486484176279750525014) (lf 66526963769431) (lf 66526963769431)) (lf 2023543)) (node (node (lf 10805829787) (lf 102265050841116) (lf 10805829787) (lf 10805829787)) (node (lf 13624713411) (lf 9150503894947532996662) (lf 13624713411) (lf 13624713411)) (node (lf 105784551419033653416149022) (lf 7010483398720960593928) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3522835)))) (node (node (node (node (lf 1597587) (lf 3178785) (lf 1597587) (lf 1597587)) (node (lf 123705863954589) (lf 119857237147676) (lf 123705863954589) (lf 123705863954589)) (node (lf 117111747289221) (lf 128655343566906) (lf 117111747289221) (lf 117111747289221)) (node (lf 53332555735073) (lf 5903624713299868942348) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 1187857) (lf 3490125) (lf 1187857) (lf 1187857)) (node (lf 58827026571307) (lf 7822338313941447966760) (lf 58827026571307) (lf 58827026571307)) (node (lf 5436465223) (lf 126458870415456) (lf 5436465223) (lf 5436465223)) (node (lf 1071984270166999238) (lf 972859988790001686) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 7822230220957885309060) (lf 3408249) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 132503030849705) (lf 9150593961442522431532) (lf 132503030849705) (lf 132503030849705)) (node (lf 102762974726246480931749908) (lf 8043744298613848326220) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1080995317913796782) (lf 972881979022753830) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 120407194837147) (lf 123155503644696) (lf 120407194837147) (lf 120407194837147)) (node (lf 11511308763640348606488) (lf 8412697181293080428596) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 1117015867454570648) (lf 9150612001129799385178) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 8121147481))) (node (node (node (lf 13221666949) (lf 3195179) (lf 13221666949) (lf 13221666949)) (node (lf 12013887651) (lf 8855392004271011168284) (lf 12013887651) (lf 12013887651)) (node (lf 127008023109831) (lf 8855392020763685584954) (lf 127008023109831) (lf 127008023109831)) (node (lf 1013431976446263456) (lf 6493929530858903093260) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 11879456905) (lf 3359067) (lf 11879456905) (lf 11879456905)) (node (lf 1053944579064430763) (lf 7822230229749414133804) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 14966972615) (lf 119860458373196) (lf 14966972615) (lf 14966972615)) (node (lf 13282196226605860044840) (lf 7010483408616565243930) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 118209782210711) (lf 3408255) (lf 118209782210711) (lf 118209782210711)) (node (lf 12148170915) (lf 9150404814656219037748) (lf 12148170915) (lf 12148170915)) (node (lf 52232641372183) (lf 9150639015030982262860) (lf 52232641372183) (lf 52232641372183)) (node (lf 16175194289) (lf 8191237178713918963774) (lf 16175194289) (lf 16175194289))) (node (node (lf 15944730714125) (lf 8855491081263790243864) (lf 15944730714125) (lf 15944730714125)) (node (lf 104466155454618) (lf 9150666023434607001652) (lf 104466155454618) (lf 104466155454618)) (node (lf 122610245066907) (lf 9150666047623862812768) (lf 122610245066907) (lf 122610245066907)) (lf 210014103650366))) (node (node (node (lf 42333143932933) (lf 3522869) (lf 42333143932933) (lf 42333143932933)) (node (lf 10847144907794660253730) (lf 8855473069064303984668) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 120410282221763) (lf 2031736) (lf 120410282221763) (lf 120410282221763)) (node (lf 1876069) (lf 5903633724897170210836) (lf 1876069) (lf 1876069))) (node (node (lf 12013723795) (lf 3424613) (lf 12013723795) (lf 12013723795)) (node (lf 96768634470540) (lf 131952938975276) (lf 96768634470540) (lf 96768634470540)) (node (lf 132506252353681) (lf 123159664394326) (lf 132506252353681) (lf 132506252353681)) (node (lf 61030076604459) (lf 7010555469509138186272) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1677893641) (lf 6715389545532692463640) (lf 1677893641) (lf 1677893641)) (node (lf 93091568025196665124454420) (lf 126455917625396) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804653068439) (lf 9150593983432754987092) (lf 135804653068439) (lf 135804653068439)) (node (lf 13651122103079349665842) (lf 8191327254005001420868) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 87971467526284) (lf 7822230220953321111580) (lf 87971467526284) (lf 87971467526284)) (node (lf 860289795624386718) (lf 116560447045686) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6241820701) (lf 5534689829625983565832) (lf 6241820701) (lf 6241820701)) (lf 3260681))) (node (node (node (lf 918828892453732493) (lf 3547567) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 26940786647049) (lf 116559507521576) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535388872717) (lf 131955623329876) (lf 44535388872717) (lf 44535388872717)) (node (lf 61029942616103) (lf 8191291198819703324692) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 117110136283283) (lf 3162479) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702699) (lf 9150503889449974857772) (lf 11879702699) (lf 11879702699)) (node (lf 14698602707) (lf 136354475212896) (lf 14698602707) (lf 14698602707)) (node (lf 62129856929895) (lf 972870983906312228) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 720660063086346376) (lf 102264782405656) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 135252682399922) (lf 8633995059783214399540) (lf 135252682399922) (lf 135252682399922)) (node (lf 53332287332377) (lf 8412724221582542372950) (lf 53332287332377) (lf 53332287332377)) (lf 8121147447)) (node (node (lf 10671579287) (lf 8633913981795782049820) (lf 10671579287) (lf 10671579287)) (node (lf 14161600707) (lf 8486457137089800208438) (lf 14161600707) (lf 14161600707)) (node (lf 123710025162959) (lf 74769341120520) (lf 123710025162959) (lf 123710025162959)) (lf 3211543)))) (node (node (node (node (lf 872488965) (lf 3326241) (lf 872488965) (lf 872488965)) (node (lf 123705863938193) (lf 128653330300956) (lf 123705863938193) (lf 123705863938193)) (node (lf 954875284410613892) (lf 116560715481146) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 12986944728738600452128) (lf 6493920523659648335884) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 5435957261) (lf 3293521) (lf 5435957261) (lf 5435957261)) (node (lf 10994736881380318601250) (lf 8486421100596199784488) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 6375989323) (lf 126459138850916) (lf 6375989323) (lf 6375989323)) (node (lf 1908841) (lf 7305766419586253045782) (lf 1908841) (lf 1908841))) (node (node (lf 10256632915856673923090) (lf 3506553) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 132503030800529) (lf 8855473077860397006892) (lf 132503030800529) (lf 132503030800529)) (node (lf 117112149942421) (lf 8486484170782192386124) (lf 117112149942421) (lf 117112149942421)) (node (lf 1076488969238724782) (lf 8191210146121038413866) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 120407194820755) (lf 131951596797976) (lf 120407194820755) (lf 120407194820755)) (node (lf 33539064422427) (lf 8412724202890844700724) (lf 33539064422427) (lf 33539064422427)) (node (lf 52233044189259) (lf 8855491117547673960538) (lf 52233044189259) (lf 52233044189259)) (lf 16712130777))) (node (node (node (lf 1188963496839159812) (lf 3391789) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 29140078370853) (lf 8265123215508996046876) (lf 29140078370853) (lf 29140078370853)) (node (lf 126458200178887) (lf 8486529196882861523002) (lf 126458200178887) (lf 126458200178887)) (node (lf 6778806307) (lf 720652908609404940) (lf 6778806307) (lf 6778806307))) (node (node (lf 14027202705) (lf 3490139) (lf 14027202705) (lf 14027202705)) (node (lf 26941055131685) (lf 7822239236948668891180) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712209) (lf 128656551526476) (lf 1712209) (lf 1712209)) (node (lf 136905372803303) (lf 855768595756793882) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 963870386419859607) (lf 3539327) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12282388627) (lf 8264979113515059462196) (lf 12282388627) (lf 12282388627)) (node (lf 119311441748167) (lf 8412679184486756958292) (lf 119311441748167) (lf 119311441748167)) (node (lf 132506789224625) (lf 8781541996272953114686) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 33537050976269) (lf 7822176177757792567324) (lf 33537050976269) (lf 33537050976269)) (node (lf 4094124085) (lf 1490998) (lf 4094124085) (lf 4094124085)) (node (lf 122060489244826) (lf 9150639028225121796196) (lf 122060489244826) (lf 122060489244826)) (lf 16644964576))) (node (node (node (lf 95117487743109) (lf 3309881) (lf 95117487743109) (lf 95117487743109)) (node (lf 1384489) (lf 94569274638376) (lf 1384489) (lf 1384489)) (node (lf 129206509461699) (lf 123158993305676) (lf 129206509461699) (lf 129206509461699)) (node (lf 13134604255219359170628) (lf 720657306655916052) (lf 13134604255219359170628) (lf 13134604255219359170628))) (node (node (lf 7748434236364146507923) (lf 3359079) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11812577420) (lf 117659287601196) (lf 11812577420) (lf 11812577420)) (node (lf 1080987069898670224) (lf 131955757547606) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1630361895557480490) (lf 8191210140623480274976) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 5972959257) (lf 8043555118842196099096) (lf 5972959257) (lf 5972959257)) (node (lf 1482900) (lf 112162266251316) (lf 1482900) (lf 1482900)) (node (lf 9076798002144061571222) (lf 9150611997831264501844) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1859795) (lf 8781623070961850581072) (lf 1859795) (lf 1859795))) (node (node (lf 4228128799) (lf 8486313007608072929308) (lf 4228128799) (lf 4228128799)) (node (lf 105015575691422) (lf 125356540198966) (lf 105015575691422) (lf 105015575691422)) (node (lf 6510338139) (lf 5903633718300100444168) (lf 6510338139) (lf 6510338139)) (lf 3244301))) (node (node (node (lf 647185) (lf 3162439) (lf 647185) (lf 647185)) (node (lf 3288670217) (lf 125355600674856) (lf 3288670217) (lf 3288670217)) (node (lf 12249052438445024641036) (lf 125358687682646) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 65427854647335) (lf 8781695095570539806740) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 99516071190661) (lf 3375473) (lf 99516071190661) (lf 99516071190661)) (node (lf 16040452267) (lf 8634031084182186917932) (lf 16040452267) (lf 16040452267)) (node (lf 14698569875) (lf 136354743648356) (lf 14698569875) (lf 14698569875)) (node (lf 7584210991) (lf 999903577189629988) (lf 7584210991) (lf 7584210991))) (node (node (lf 972865490711134344) (lf 112160387203096) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1107989974220161174) (lf 8265096207105371308084) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 123709622509781) (lf 9150593984532266614870) (lf 123709622509781) (lf 123709622509781)) (lf 7986798679)) (node (node (lf 14966579351) (lf 116558702215196) (lf 14966579351) (lf 14966579351)) (node (lf 8338874188302428700867) (lf 8486511180285328752694) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1008928926708973774) (lf 792708304429432840) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3326231))))))
set_option maxRecDepth 524288 in
private def p42989 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x433a4efc9df010d43d61759032a1e717647c450f1817e43b2877c881111b248c44650ed85ee0252875c26f0fc7021c3f189210fa2010400190c8a0c30c7404a4883810e418409047e7810e1f8c3f3892112261f4444190e9807e439e0028428a1cb15fc20f50e183ca4382871c36d2089438606490df86da423286ec08d064d436e24a90d987d210aa86ad0d5010d435e44c84c6a07b40f404350d58fce434e3ea80408fdb1fb404350d182920482867c6d7089d3ea630a8fa8a19b1f5444e50cb8fc6021a864d03704ad431e0a79044921724a448587568fc31f8441850c58e7e0c9a861c265004200f2860c3a107a142fe1f68438a0d30524050826b05ca4112827c6150995411682788c51062095400380032089413e3ec87fd20d1277e4ef825a90e323e4438502b810e40ac10947c5801a021c82787c4907b231441e50bd83fe151c09d487d922621f2444c875111142ee39a8326a173231440447e58fca021a7d4c08709963ea43f147df8132016c01f87d50fbd42de064811ea16b0e8414d50b38b8e13a42ee85aca1630be41ee50af83f20dfa856c93710c724a443150ab8ff220624d2c8f910751f8646287e08f931f24450494d929a03940748a34929b2694075894ca1531eb448b8929124d1f3e3e788aaa14f24dc45cc929117142963fc88389233246c48c47eb8fd6021a459c8b311a224f2452c9291149428e3bd85e30f6942860fc83e0a13f0cc41e683a6a0b302bc82c4933926a24cc80d509d82d2014284dc4af0129426625d8604939f02b44e75097811240a241bc087209e20da41ac921106942563118560a12708d433e825ca123244c416508f90321f5648987d4a11b021c8308126a11721141884861926a2182844c0bd0c6208aa843c3ef0921419e41b906706194216816830c9f131d5c3d68f891211420e83e87b4a1031d9c83fd01b20fb1eb47c48932a0f73dcc46950798cc240fe3ab903f11a5417e11a906d053a20ac82dc923106d277e82f882c939f00b40384829939e277c1228a4e8f9722243e4c0870f961fb23e1c82910621f0c3e487d1110e416a83bc7e7010d416e82d8040a0eb0f94043842b0fce41ce4898882a0e318142ad506f90622314443506d846a095a835c3e90a6e10c27eac02f1fa941a601e8001023d0c3e1878086a0cf248c423506589520252831d061010d417682e80868ff3244c3fc50618ff2417e48987e6a0bb1fa47e8811e861f1fac187884d8f92213282dc005085541660e690288feb24843fa505791f2201a820d041105141560f1811ea0a7248441448039246200a43fc92110fd41460438803209f248c3f2503da07a1faa826c26904aa083c4148921102d412e1079049810e40ae8158816a08f033409c47fb8ff623e44175045823e00f4821c7f5208324843e847f192461fc281fc935121100a61a98029049540f612a903b8f9220c281cc93711db24a447650379062021c3e487eaa06b0bf415b5033846a0952818c0d5035940be184902d810e2114815c9210fc540a60198070920b24ec39687cd8f9a2412813c7710f663dd67ba879aa04b177c30d4f9d80623e72811c4bf09110f6e25b860887b30f6c04783d88f9f1f3c48f502182660dea80fc065092140760c481c0a0371dc43da48519252214280cc0fb202f0ccc1ad500b84020f7404986068c3f1eb430f900b124d4036806861ca02313bc2c09010a02b1df43da501381f6403a808c1090a49403e19a835aa01b2294805c9291195402610d900781fa0742802c4ef0b063f1e07e852490a71eb47e38852921b24343ab480f901e229e48d88a6916f22dc49a880ca007036c3b25001917e23444344fff91463ff649a88b69ff722dc49a89149ff302ec1904ff78eae22ec48d890c915b24d44564ff5876e0ee41a082b49fe7246c4294ff180ca087c0e94fef84720bfc15a4fed8f0615c408e853a9fd70bf41594fe9882a122243cc409001a21e449087c09fcf116c24444e18f621cac499893511fd136626c808d09c13f960078017083d3f8e2aa854d01bd3e961fa8fa49fc312c41fa846c9fbf03340864fdd861a3f6e414892110893f66044808d0c0921b6490886c9faf10ec3c584389fab02d40b7804c9fa722147e8c8f90ff53f3e21d86878d0e1a343b24fcd866a0d627e5c7690cca3f263d688d71f8f246c495455d8f161574258843a9f8b12c421c4fc3896611b27e0c7870bfd3efe25d80949f7b034c2804fbb8eb21d7c2af4fb983ea18027dbc7850f49132624a84c8845b02d40ba804c844f08b404482269f6b18ac7d9c4ad09bd3ec61938faf811e08a27d6c0bb06493eae43f8fa9924222627d3c2fb0e393e9625884648ac7158c3ad855c9f4712b426f80890c093e561f78f949f4312ac301c3ed087517fe30180910bfd3e7e25584de9f3b02e40274f9b83ea18ac25686049f3312ac21d4f97817201327cac481095211927c9c4ab08713e463b183589f1f153c29e817a9f1b172c22285ab1f171eb445b8f89926a24927c3c2ff056d3e1622286dc9f07245c46ac92911a93e061668f7f8f5a2104483892c9efb1d8c3ad837a9ef701ac269821f092200dc0eb4f798b9611142d84f778b8e16b27bac9151ee724d44994f7181ba069a7b7c4f309ea006a7b6c5c70bba13a42d54f6b989215bc6264f698ade2f223cdc7670f35) (q (ReplayFast.packedGroup 6 0xeea90dc6f90db9486632286eaa42f116c2de52158036192433452138802148a908c78f0266160c2af520f833a16fa906c6490035482e2ef85aea413477c2739207917648164538512a4070bf41ee5201820e14a28ffc6490c8e006a8fec8eb122147ee2ba85130a22038420091f983ae124410284bf0c4147de27885bca0c30c5483051df8b92477a8fac21f042e02528f9c10906b947c607581c4a3df0ea4430880ca3db0aac37651eb8c8a19aa8f4c911065e21841d451e7a1521e6a8f2c2ab0769478e19783a89e2b04241af4ea1923223ba74acea11d2a0da478a51e18c7a1b7a8efc4e70b61428617e83b1214147760578094a3b71a0c47287eea3b300d4039508788d2421c23651d788563f4e87d80408fbb07d405e9100828b14dc48d8fd3024d016e012809b00b605143fa87dc80b706ec02d51d58046028c1418040a3a7192c37551d185ce473e3f5887307a1473687d803ea39700b40394ea19d2a3a828e4c0d52241471e2fd91c589ee16f28e1c1f701aa06928e0c7230cea1c1a8dfc367023d46f619083250e6a0a3a8ddc0db066a06928dcc0b7006243fa8dbc4f70be216f28dac1390282151c0c051b38f321ada0d4c1a5035203742de51b185e2079481e483985d608d41d0836d107146be25c83fea24f14c409346918ca6449a347c68f0d221d928d6c36d226546ae17c8324a3530fe41fb8764a34f2224214483785da0e8441b51a5a0b60a7a8d1c36d216e1fec12a51a184de43d28cfd0cb083d46762778522a33707cc1ee483990720a7a8ccc2312186410412a5197897210ea8b0d16104b146561998358a18b02fc862485390a60d5a8c9c1fd012946468299188a31f1f6c45084caa31b07fc09c518b86d2047a8c4c36521e9461e3de8326a30b024c26d51838b3606428c0c3dd22ff0f7c19d83baa2fb0be410091029f7f08047df517b821e045c0688358a2f302dc026517787ca10a28bac70b012945ce0668140a25f07f489751718ce610ea8b7c13b002e10e28b6d0cb084545ae007804ca2d3095c005842aa2cf12ec8a5516586c2096a8b1c2e50cee1c943834fbf86023efa847c4b7211d4586837842ea2bf1fec12d50cda19a13128aec4ad0c0d423e2aa843e8423423c108515b86d241528acc7210d99455e2aa8438a2ab12ac26d515390c224428a8c3ed0a8610e28a7c0190841439e46887ed0fa2222487380409fbb0b9433b87251fba095a206c257105620cc43d888911d21034216856b0d69453629b8126a1af234486b514b86021c728a4c3ed088124d625c8602907324d441c51478e4e0c428a2c3e50855450e180914189720252833c2e320ce0a7289fc30107b944f6848889ca2772264262513986d244de87a87fb20a944d6056804ea1c30fb421050d187da108a865c3f307e21d92835c03d20864152834c30107bd209612588251071417e2e588f6a09f249c467861aa09b02f426d4fb184d2095249ad09121e9201e0a4905486fb40ec3ec8040818f031c403437586ea1d741be493184b624be837842a925b1e641cc492b814e4132494c02f009915762ae855e900f0bb440349258932413a491c2e70621248617890e09237127c835491381763ec2486cf6b18ad05160ee8144920f077486848fd83ba41a247dc2eb20bd198e3b4866286af1db41ab45158ed6145228cc76b0a31145e3b585168a271dac28945118ed61442332c7690cc9197e3b4865e8cc31da433048f992362432471c91b11c522c648d88b091af246c46b48f79252249241fc929107d0036489800c904b244c41248d19242432a3e0c9210f81222e49088f690ef248444540cb90ee032a435c87710d5215e43b8856908721dc421481590ee2052467c8d1119d22fe46888be91572344455489791a2225a409c8d1102523c648388f091cb241c4724895920e225246cc90711b11f1e49a87c691d724d447548df926a237a43ac87511f923a643a88e8918f21d446348a190ea2282462c8c511f5239e46288e690bf231442f4827918a209a461c8f9118522d647c88b490bb23e442e481b91f2206a43dc92310f5208e49188228f5b24c43d64927925e1eb2492c9270f59244649287ac921f24b43d6490992561eb23abc9110ead1fbe48787568f8f24243ab40cb8fde032a006c7c700191f063e0800ca2670e840f282ed07a1415606490549f3f02e47cf4fb5817a3ed27e2c3f51f8944c6018822ca25f0c0484d512d805a02b4026512b8fa20102894c1f102c6411a893c6510035449610e87be9083241c4204831906223143ec8044a2471914378512183e205a409c511f85ce44760538308a2370d94416480783ca0e84403818ca18f05a43f450aba156083a85bc1e506da42da860c017087540ce1359032900f201c14f49a58c0a181c27b85c2900f26944034873918a21ca819c0a3218d20b617881e5218220b481950b9a17220c2822c369208920b6416891310dd3a561b283671d2944662f18b02912321d44484801924220020a2c0c5028a047a88bc1fb22054456067801aa22707c404a51118256037a41bc837053d443e0188f96a21b0bfc38f45a98b5216947c4510b896e1a723f4c0b50099021e3f48086a21316140265107817e12ac04a510589ca3e22881c0bf220312b404a50ff850e013a87ec727098d43ee43f87d0a1f342ac10950f787d2) (ReplayFast.packedGroup 6 0xc40265393816e4e4a9f0c01308714e0e33e9382a77b17242738510a53f08c49de4621a53e18829efc6230b3618029eec5b9034d4f6e0ee80a711054f662808764a7af07ac9eac53702414f4e2408f95248a107a9e8c2e5010d4f3e33493cd8ebe14a29e5c4ef0a514f261b688fc84230524108803ca78f190c33453c58df61a029e1c75d0ac94f0611a90c8a0db0bac836519984ca466296fc78f25bd4efe0048430a77b09849c65387833a4e1a97fc5c925fd4eee3e38914a773190c33553b78ebe1d642b053b58da21b3c321866ea767223441553b18c76197a34dc2f121c51a5e34d87590d2d4ebe70b93ad83ba384a91ec4ef24794eae3b887b0a593116c375506386da0bc48314de980de12426ecc3e9089137560f192c89ba7374c6ed8dd1036637626e9cdd31baa06dc6f44dd3837606c46e953a9848a19929d3c5cf0c39475e005800323ad4e962e39082a7471f4443f8428a7431394288539f87960dfa6efc1531bbd4e760a58dd69caf377c0a38dda82af056c0ab814f1cad4e6e3dc84dea73306740e85397a4920d629cac2311102221c411903b11ce093c12c83850d694e4e1438052a1d31f5c44290e8a7231b9c3748692a71f09a4188538d85ca4322822c14f20891f0e3e18256a7171d7c3b1823aa7130aec9c3c33b076d4e16118938385e6095a9c0c52302254dfe26290d3a1a62272293c01300323dbc2934409892a11c4224840926fb21f4447537b812202340b5822aa6f30234045871ea6ef12149bac3ef08c9412e0ef904a8b6f16dc0d6537385020c429b8c5a703214dbe0f180c9024d4db60f587eaa6d713e49b4c3fd0ec94d9e1f7803700354d960b1813aa6c70bac12e5361806e10829afc1e9024d4d7622991c6a6b7106c3375359896a1b8c1fe8466a6af060c9aac4430b814d4e48788f10db14d4647888bca69f04ec1bf534d8ee61e6a9a5c4ef26931e3c3b2534789e610829a2c63d0cbd4d0e099878f268313dc2de92570ac94cfe0f9929ca67b177c99c87510e9a1b6499dd0390f614ce62ef9283265d14263a885090cc549a62e79268a66f116c24753358f1e156a999c4910c5e148a92ac6f90c7a495436c5331867203dc1ae532f8b8e177c2d5532d8dee190436c532b80de0b6a994c58b24894c9e20085268f031e043208f88a5e3173c3b592f0a64b090433253238c761da47c453219d4e0da478c531f8986413a98ed29f0c394c6e9239300a6333dcc3d9531791561442978c331079a4bc298ac10306bd4c4e2108528a62323dc48b930f8ee21e6a986c76106b1215646c8854a61703840ea53098afe489a983ce5f0366386277cc7ad102a0712724c2c7057e3922722ce4505863be2982c63d0cc14c0e34f866aa60315dc97fc4e70a251a163428764a5fb243c3e6872aa5f723c443352f9921e236432f52f791e21b6a97ad1fd0db54bce83e87b2a5e30f0496d52ef89ce177c7c651538312454c1d352ed8bbe16b2975c7cf0a254ba647c8938a5cf1f3448752e5a40a2422971d2470a21479e3b391e6a5c300d403a52df826613bc291855f0ac212dc30152dd8e0223dc49b92bea5b70a64488886107494b6611b82390ec94b5e1a092d58eca08e41dd52d39eda15bc2ee88b911961872968c49d07d210c4877844ea59f189c30347c184621f02966c4a107d219f421852cb8cfa10ba964c0c911054b1e932846ca58b127c46852c385e207b483b424b84ca08c41254f5781fe0d7a0a8c15102493b9677286110c323b9a772cf570c2a3b92960c1f90762069295fc7790f654af605d81f301294aee05d81f501294ae625c843ea56f1cfc25584dca56b1aac68152b38d4a1a8c67e493392662452958c4f7241d4abe31e866288e711cc2388e22a55b1cb4955c7cd12394aa645388eea39b473421452a79c56054470952a5a14e16b2951c0bd015e38a27e9c4971fa610ba736c2e505d239b2950c08b045506360f180c903194a7e4678926a53b0bf404a40c5818a032470a529b81b606b294cc233058e0a6a94bc64d0f1a1d9294ac08d01161c6a949c2e304660afc14e5291894a19d4215528f83ee03540a0528d8a864a2e25b843ea4af12c492b506383ba418c092528987623faa943c6db250b0f2c14a83b4a50722fc49e88bd11e21be436c83298e961ec2191c32901160c8a940c33b076917ae2f587030f6149fe03781d6a4fb1eac93a85e3114649ee7b987b0a4f31d741ac4e9786ce3a5a93bc63b0cc149d627285690a2549ce34188df11a549a62729268a4e324dc31d88d50cc141e631d9078a4df1eac2b485e3214649b630e926b919e24f2934c5692146144c4538938a4cf03ec1ad526589ee16fa08bc0cf0349044608b800f0221498e37c87b2a4c31d7c334525f91e2486a92ec2fd07bd496e2f98466a4b313c4291525787ea10ea92ac65f24a7235c47752518606493e03782de884b491c28c441d883a004c212524d816601d2925c035090a0fbc20f52498ec219ba923c8ab124d49162788524a487229446a865f0ea21442920c4f10a5147e603791f8a47f01bc0ce81d4a47b1054294523b922223ac36e5239826648de3c78564a46b1e3c1bc523389de149a918c8a70a3148be4538510a45b243c915c8f10dbd48a63af866aa44f13bc2925225833a488e22d85c2a4431054337521f8f1e04cc1bc521d8556))) (q (ReplayFast.packedGroup 6 0x27ce0458089057600540d249419cf235a41c28bf89023033c08a480d8aea15a467047818ad226520e1d22f11dd067e0c1845308ae0a542218055090a120c03680671cea067ca3991c30f0219bc31c87610eb2190c1bf8941038620444068c6e90231db44f9480d878e47c4408880d11e2218437091e30e0230ea0e1c1c31aa5250659f89db17462e8459883c30e02427c97d86e08f0325043b687810eda51bc4f9d47b13e5250659f8b9f13b625045d1478193e247a461841c3949230f41e391ee833f39d402a85bb03060a54221819f0f02470ca3f86710cde1d843ac864327ea023c08b837f165a27c463a82291cf227c4363804f02ee307c19783a910d2204c4ff81c304162602596c9d7167a2e145c18b2d07861de438083cd213e42b43d9547f852a110c4a2876d13e251f663a9475a8f231c24f8c3bf078e27c273cc76d122247a4475921b186d39d617e895183f202524a2cb8113ae2cf45c289418ed218f41e1922c8f03068c153801a833f01542dd8183052a110c3b587810ce219bc3b087590c86067ca3f91c327ea023c17e811706fe08a4a3b8b3328ea25043df87a31cce03aca3e49418d8a1b1c02793410b2205dc0a38e6701d625444a083891289399e7338e750c2a39e2a3ad477030651d2a3fc66f0472068c00d419f8c8608e43ac82950886006c0d180d5033e08a4067876b16662d6477186c50d8e013c9a081770b22051c4b354718e022eba59acb43213e2cd23c0c05528e21e02a3ed1e9122227e4475921aa8f70efc8f454798c7a48b2a38c76b03060a54221947328ee51c4a3a5477877e0f1c4f654759416305c8f7c0eb065e47bc0e254738546068404a5471922251bc43088eb0dbe1d4c31e83a913e951be3b583c701d63be2a35ccaf1ea70e145e74b8d85fe1c6a3c0c76b05aa16ec14a84430f0200540d182bb05fe2e34772cb591dc7274459c8b5b07863992599c5671666184430c8ee50a1a39a2599cb331ea6184c7714b2b8dbe1d4c31e83a916811e0616a8b2b28d6006c96c82a70f7e1e1c3c487850f0151b65a083c313b951ae14a8443171b1ee48828b8ca8d315d42b48b9296772d745aa8b3b278b1aac5ad51fd96ba2cec3578a64a20b15d45b74e7796860f0c4f049e593ca0f0c5a34e65a3fa486a5c6c7430d3e2cee5ae8b5916aa4c3c31e8ea10dbd1e063b58b5913a22ce45a78b5716520f0c19884e50f012cce2868e770c263992595c2ff25822cac38d871f0f72006c96c878b0b212cae17f876b00364b64153876f0e3e1e2c3c68b331656274c59d8b6b16c60cc41e1863d22092cce5a08b33171a0f342f185691e9108460508210a6ff02949bf51b583fe46d241bc1e5106d49ce3509272a71f1de49e250e9814a43a29b9c2e7271d411613790449c930b9c9b9440987ce1022722ce491c894dc60559146a4fb1dec93e4fd3814a3f4a96fc58325bd05160f58144a38312948e051a385e2468a7eec26d1fb940ce1729032a03b0f0c80e53018b924c0299ec6f926794b3e0f39370a24f07ac893424b8042092a965c4a525954ad635192b4a56f02fc95b52bd85f24af2905c1f5259d46fe0f491bea1ef171c90550b585da42d2492c0a91249248e0538922a127127487b47df85de424a00fc01f0fbd4ff624a93fca8cf05d49f953ed83f64fb29eec1fb27b94d960f89364a8cb1a8493b5069840241a293ac5cf24e943fe05b90fe81bb07ec06e5135805a44d27f7c6e51fdd513e0398035289d5136a26945d00e9518e234846709e251861f78528a8bf11a4233801907f6483c15c545d8022004ca2dc2b50126119aa2cc67d0f85515e3a885b0a8ab06742e05453833a51462df87630775513e0098033248211aaa26c08b011a0ad400c8466a89712eca24c2ff0129454625b9150a88f130c30d54458eba0ed2a21c24505a151060ce9408a87f3ff42d8543d86760ddaa1dc77b0f6150e6066800f002e489c211543786d250a28ebd1d704b150d63b086988d37052434d543381461f0a820c25b208200f2a18c335076d50be1f2842ca85b04fc8b98180a23f0afc88f542b896a0bfc37387188f87475c3e154298462098c12a5363846a4d8aa13cc0b078627faa12c3c3140150862e49420a847101495754218bae17545134ddd878e0f2455c414782ae378c0a38ddc9baf055c0a981591bad507e05f80bb0c6d5076a0e878f0f1a4a2aa0ec4b72352504421c541b8df61be468054198f1a190c3495417816e0c9aa0acb49072225f2a09c0eb24d150463c7855506f54ace35086ab1a0916de67f92b319f10f6e2a683da81bb03742db540f810a020c12a940d8ff60492855c67904b220bc4198fd111120494041842e8137052c06481b3013642aaa05c23105e209528e5c0ad2395502627885bea80f07ec08b501d8b9a4072a02c7652196500e327801a9eeb1dc47ba87b0a8030fb47c953ff8b9e15d48f353fd87ce11c422453fb87760f829fcc68b232d4fde178836513bd4fd696c87650dd20aea9f9c0b500a54fc60ad80a100794fbe015865d081542ae0ee90ab237d4fb625985b90c094fae32884590dd5461e05d918704554e0600983ef26d60ccc9c053e9a7d231bc2b58c9ca7d315a42b78c788e2f07f41ef47158e2a024c38b53e785560b62939c63b24ee1bec939424f84620954127882310554f9601a8070a7c7) (q (ReplayFast.packedGroup 6 0x532c5ac8941290e30de5a88b5523be2cee31e922b117925069d38b58833f115c229819f00de2cec61b94bf0306066c2dd819728ea50b4037829508863dec16f82f727ea43b415d91f509a6507c008823924fe12442b3811301c2100496c816707ba1dbc21183750cd61a7c4a08c0b2936306a7bdc06f052a110c3dd82df05ee43b48fa83dd09a6507c7bd927f0922159c08980e10802059c1ba8c1712830efc8f19231128150b6037942d05bd30fea3c923b18821bdc61f542d88a601bc61b94bf032e16ec0cd8b3b285948c69188864a9f315d428c547588ae114c0378c37297e065c2dd819b28ea01bc16f82f727ea43b415d91f509a6507c008823924fe12442b380e108024b643b784230cd61a7ca7c8519169953e6455891f0f362d72a5fc1d503a616fc27f82df05ee02ec15d90ed002208540895475967630dc229819b0b76065c03782df285b1efc9fac2f721da0aec05d80b700224b6493f81130f3e1e243c3942d02fd3b8e1df91e298871db462183bf27e930de0378453033a074c2df8763076e4af416f4b3b80de114c59d89f100de07540e985bf01a61ef461b8011297e03e415d808f045530de089821514752cee0cb8a3ba0c20b7a4f8c06f033a074c2df876329a24cfc1db419f852a110c0cf85bf24ca138c3ad875f167628eca3a8ee313e231d43b68453171a115c14a844308721a747328c371a82358c197877b0c8253d6a6686e09dc73b8c5c25475852a110ca138b4d18ea527c3b69474a9bf1ef46a94a3b833e2cec2df875f24ca0a542218a3b29be53d4a3b876b1cca3152370c6410e021b82a7bc6f90d563dd2a7ad49f28ee1dac14a84430f7a51e4a3b876b18fe281c64a80eb29df491c93a54df852a110ca6f8ee2a9b351e4a6c923aa9bf522c14a844329be527e3378485293d537e3b593a7a8f22d52935d0a324d64e9a51dc19f167616fc3b1875f0eb6138c9328b5913ee53bc3b594df0f76282c6418caf01d628ec2b5866b0a261a7ca79c8ab123e4c3aa77c7bd29bd539ea0d8d06a9c310e434e54df982e32645058c8329c215a42f180eb0ef60f2c1e68513179e228c1bf88ad023214ea59dc5bf09fe1d8c3af926508ae0a5422182a7076e0f2c59d876d29ce1ef43dd94ef290e537c63a54ef88ae110ca77801b129a534c1e38a07141e283450086ab0ad653c637c9026a9df006ca50894d0eda320c51dccad194232bc2b58a3aa9cf0a9c14a94e6a9bf537ca5b54ed8ad23372a75c38513cd53a6a6f8d5ea9cf0f2ca739487078e2814500835124d1539e22b876d0796110c00d894d29c651e46388c95140e03aca72d26918fd538e63a8c9929c3282c0759269190553761bd83de967716fc3b183b707960a9c27f875f24ca0a542218b3b29ba1eec5ac8b5b24361be4478893b0f661dc43bd8b92a9bb115c1e5844329ba521ca4194df929a006aa6ec76b037a110c00d894d16a624447b988eb171e51e4a6dc6dd29b31be45d44b8fa1462e3aa6bc8f1292b24ec3d94b3b8b7e1d8c1db83cb054e13fc3af9265052a1ef43dc8b591676521c0decb5313a22d3c93481bd24dd2ceea658457088651e400d8b55129b1064337419f88a60a54221819f0f7a1eec4a691c313e639d459d876d28ee52547328453238627cc73a8cb1070a0dd45e854d58d7a0c9aa4accaf290b0e141ba8bce96631db45984b3b88860a547718b58929b1eec3de845308ae110c59d894d078e282c5068a0f28e6134c03394950922281c2009484929b2cec3b684530f7a1eec22b8295088651cc2698067292a124420082df283e528c2b3876d1a0e249c455894d1ab635a451dc6ab262125362b385190a22253407584e50b0a28ea59dc7bb0f7a114c22b8295088651cc033949505be507c2b38b3aa9a71db4a5151e98eda47a461a54d180ce52faa67c32d299b23e447754cb8ece1dac5c44ee3969a1dac77154c98df64afaa63c1ef012953163b68e64a92b0a9c0d194950036530e20c8490a983527492f54bf863a0b7a92fd479121e497c6d451efa3de52761e38a04a3df32543b69478833f067c8f743a990d60ea28f7d49d08a627cc8f784df0e820b7a4fbc3bf078e27da5a2c9e307862d12595c7ad121e21ac4788b2aa97b3a849a654bb954e0e3c6af54b9a90e52dea3c890f24be3572a5ad2530cc152768f78453293a523c26f54b394461aac51054b1878e52be50794ad871e26eaa55ca7f071e3292a54c57518ad529e65794a5871e2a0aa51d4791cca328aa50c3c71415527622984d528e55256a39948f817e0b7a8f7d1ef092216ec22b948f292a1d64a4f949d0f7d527e16f873d0cd552763ac879d0cd5526ea4b9499922e1e6a4f5c38913d5525e45288ed0a221d4436f5495a5b2524e15d949185ee0b7aa47cb2d084552361058986a9172ce41e189d0a90b1aac92a53f5a3d2310a59ac7ad121e21ac478837516562cd28f7c49108ae068c15391ef27ea0a5422194850e8a5226a43947ca90b0a542219485290f2d341e389fea90b520c3b6922d199d520e5c08b8529031da4a3c547f878e51e28f7c2a70346124422b91ef27eb106400d51ef888647bc97dcb49245f0f1c4fd51ef8ed60a546299479189d42b60758e669cf3329461ec385179530ee2b48c48977315a45b14b3fa3d2306c1c28bb8966347a460b4b2d8022003c15d808f0349) (ReplayFast.packedGroup 6 0x1bec28b88a31ee63ff495f91df079629660c183b694ab296464785df1666139c45d88bf114e24f428b94bf01d629527aecfe10f760b54242866f195a19c43af87590f46156c64c8c8f29da177c7ae8f2e9fff1aec321925e94871eec15382a31fc20a542218fff09220154036801b29fa52ac3b694c12972525c5218ca2a9fb2d6463a94a10eda0d0ca818a491b1e139c488946f1ffa060c2d583b70bd20f7c9d38d7a9fff1eec221840129fa52ac3b694c12972525c5218a511b2a03ac7ff54fd96b231d4a50876d0802540c52494fd1b1d540ea509502aa0b18ec35092f8aa07323c3b694fa94b3367c52c8fff9666139c7ff8516a9d33994a748d54aa031b2433854ff8d764f1aa60c76d298153f607584e7248f491c28b54fb9f162ccaa74c76d26764cf473283c714594cee9048d631a961de437085df2675539619583b6a9c723b4a4dc9010e55429e320922c9ccf2d94a4d8b9b1cce2eba5d6cba317662e145cc8bad0bbe2ccc85394bf8ef21bec3d854b196fa51fe5c3933d16fd399e59993510dc1290e3b6863d28f21b7c1e388f31cce290a6dcd47f1acd06e60cf81b505463f8414a844308da2e3400b801307fa0fbc08a87bb0372120c629866f296252ac3b694bf24be36e2a5fc76d0d8636e2a58c2df1cfb02fc19341b98f7611b400b8013022a0fbc1fe83fb171a3f8414a844309220b5433781b924be39f462954af87aa0de20dcc7bb052a1e8c3ce855b0eca0eb40dc869d1cfb39f4a55cb5316b6526e99e8b50837333cc6838ccf19ba53b42f181b91ebb3d743938f64a4bf1e14349522f878e280c99e8a0c9cfb1db46dcd22f24be1db4a3c94b71cca36546dc8a510bbe1c040758e7ca92f4cf473283c71405520e1e38a0ca8ff1bec6b04a5994b203ac6b35471950a0e045e8546b8df21c04681542d85e24112915c6f90e0236ba904c6f90e02358a69dc5df0bc634ea3c0c5770f0147f637c947083733cbc79887af1e5106d60cf81b903693fee2b78cc49cd31db4a5894789ccf22fc599c4e7265d2a9e5a88b4d16a62d74273932f0aea3fec98748b780360d0c408c4fb0ec906e625a8451099e024404687bd116e0c6c3dc82a31fc20a5422182290372003c5a48aa71666013c39e866b0ebe1d644084bf58aca156c09685989023003c40883cb07be4e9c4fd8c4d1892504c6234b338eda52248f7834317ea0edc06a8b330ace4fa42ba8563190d2fd61e583df274e51aa599c18324552a9e18d87b9294d25065cc8ba3176a139c2ba932f1ffe14420dcc2d50922100418d87b9054e3f8414a84430036069c20c803716921db439e8941037252241e5876d23de52a47349479292e0f1c49b8a03141e177c80d41b98eda0a9c151829508860edc9c4875d0ec21a4c0dc948728f253a4553838917e906e68f794ab295206e4a4b8a0f1376282448b86af269922de3dc82a705463f8422187430d3e1ef41149209092201b400d88b70cde1ae4363875f0eb244d459994a7068620441e583df274e16444869475215a399c63c91fd18e5399e0758e66a15b32748fe8c969ccf399c066837a90230d0c1db881101aa15948564b3396b22d445a68b5316ba2d5c2ef91050e023dd245bc34300aa1a7c151829516661b0445b83b707960f7c9d38b4929c61db48f7890d285a51d650791fd14114e9e27d8135246d47f63809026916f0a540c188b716912cce1a182a3052a4e9c1db83cb07be2ccc8fe80d3019a48dca71946b8eda47bca57942d878e51aca3e51fd92821db41e591ef295e0f1ca3e942d28d613ec8fe546b8eda0f1c075947929c950b63af80df025604d42c88e6701d603a44a351fd81be0dcc3b24b339ef62ccc06980cd246e2d4ca3491fca74f015414a8183102222dc599cb331ef5482624282de836b067c9d381b49283250463a4e69940e322c90480eb0bbe39a40d98e2ca74f11b41f793a6836b067c23683ef07fa19bc0da44d189a20a8c04a933f03e24f0c1db4c378eba0eda268c4d5092106d6153819f08da1ee426883fb05463f8414a844305be019c04a87bd036a081499f81f1076e4e243ae8565186e51ac9fa91ee986f2d4c5a88b5d25a62d3a0dac443033e11b400b8013022a13443dc82df0546019c04a87bd052a50b41ea81b528d61db461b832d179651fc4f341b5852a06d2a16c2a705460a541db9389065606d4a358c378eda47bca44876d0372280c5078a0709ce1dc431e8ff7265d06e63b683c728f239e20dad4cb16b22d444e88b5516a630dc2ef9479036a06e473453f58eda4fd4a3c83c71406283c9698a00a7eb322c65292d318fd47f68fe8b5496672d545a98b3323f94e9e16a8741092148ae90494ae9283282c64c8ca1191e2a0c2ef80eb048639aa268c19f08da060c1f783fd128248ac62993a709a142b60bb90ac9ccf2ccc73344d18f721db42688295088647bc9fa8c71290e51e29fad4a913f648263b683c701d651e49048c8aa15b165c48681471302251c8568984a74f19a4918c73b092148ae236818307de0ff414a844316b2124461b91f18e7619a27bdd487290530de61b8b4c89a313448434941833e11b40c183ef07fa0a5422180550cde25043de88b79ef622dc1e391ef1406281c59d90f6916f1db4a3c8c95140e31c445b8c8a9ef752845058c9918ea323c45bd0f7116e47c24a0c2950f72)))) (q (q (ReplayFast.packedGroup 6 0x1afc0da8295088621945a68d8f0eda302c1df947c90cb067c0da806f0d7e1ef47f0829508861dac43289f916762ea44f086c70d7247ec273886918222e0464b51fb871e29ea5d4c76b00de0a542218ba910d2294e64a8a531821363e4f0806f0e7a0b7a59dc7bd10ca1dac4fc8b9f09ce0a542218b3b13c21ee435c8c1b19562e06197900096770a5422187b918363294529c3bf28f127e603787bd088624ec4e1c9f916a124ee3dc8b5c90cb01bc2218b3d1702323a35fc1b5033e0a5422182a3054e219449d8c531386363c59d8a530d7e26061c88980967731dc59d8c70a3d30e145e14d8f9386314c43282a705460a542218d8f14a61afc8f48a5d243647e61c8898ca3d30e444c14d8f8886363c6488b3b1915478e1c28bc69cef478464549c398a6110c4e18c7718f231b43dd933d18dd270e62982a3052a110c73b89c31926297490d8cb09cef314c15182950886312c6c7ca5d243647846514d638722262a35fc06f043a49fc35f80f901de18bc00d83ef1bd11afe0e986bf0c6d294e3df89c3854e0a8c03787bb138637a4254846d002e004c1fd83fd14a619a41d9879d0ec930d627c801a9737146428883530a1124ee0cf81b510ca0a9c1518fe1052a110c4eb8b9b186a358c6c78c7100de0a5431e86df11e623c445f893b1cee1ef46374e778bbe4cbc87b8f6d2756406c271818318d61c041e581d503a631cc9c4878b225215926c7c06f0886297443491e10f7a32526b1c7b918f2110c52e91e10f72110c6b187bd1b55358e27385df166622ec45c88a7119652a45954c35854e275c5cf8c6d1fc21ef45d4c29508862ea46448c8b0aea18f436f88ef240a138c2728385072231ec5e3923913052ea63b68295088651e46454b9f8f72324a5cdc19f036a323c63a87bd00de110c59e8b8190d2326259ec7b9195d2cae30e8513040a038493f4865854e0a8c14a886513ae2d645a88b4d0886297452bd21b16b51afe25484d30d7d21961518295088621945ac8b2b167a2e5c4768a5d12022e045c38b890d56295a5cbc6df0c7a536a59ecb97173a2e6c59dc6ab2436295c47588fe9657110c3dd947f16a2297436f863d173e363c5d44a5d89ce01bc22188ef11e6229c45f91df030607540708517080237a4254846d002e004c5294a578df249543958401097e37a2529c1d503a6044c05e8a51842a0252432c29510ca2d343de87b900de110c5a889f713f321a45a949f797562cec5d34865973221945c249f58436044a4f5c18303a9275e03787bd138627160378de9246212a433483fd08d9270e208841908da006c0468091033207540e980ef0455250626f80bd03a521a62738b33117622e445388cb23f5219e45f893d0f61219622187b90f7a2ed45d189410aea2ccc73384011172038446591f88d7f065404a41b5836a1afc3a2d47729151b864fb8e768d7f067c0da87471fc20a5422187450eda1afc4e189f513ae27843708e650eda28dc4fc84e7065e400452b86431ffe1af434e8a5d138a1e344f546e18eda399434f8a51183206248f1886510ce21a448c88f1117e477c2d88d6b09c613a498786e11a82159c6b1878b0ab529467ff8c2b0312478c433886911e222fc8ef86e11ac5275e3b694791cca357452889d7188127d614a8443298a32424e1c1b50e8a270c5058295088627d2527c7870ab527d6614818923c621a445f91df23d1270e0cf8c8e8d7f1db43a38fe1052a110c5958b3d28f2322c4e18c33146206248f1886711e21b846ac86970d821afca5d49c396562cf422182950eda51e464587471fc2139c61a89f5065e400452786970d821afc4e1838f14a54006320877929e930d622182950eda51e44eb8c12982f098c3414b3d852a110c6478b3d186a28d40c491e310d222fc87b94de967b323c14a8a0b0886305c4ebc18923be40048f149459156236a3a3c4b505fe54423a2c1b5033e0a542218945167a2df44eb8b850312515c3a287470dbe4d442d85457922248b47fe9456928b067c0da894516560a54221876b1dc92cae595809308da527e1fe8b4387de19ba595c2bb0472527a4f0c9dd0576024c23683fd07de19a24eec2390cd5251614a8443128a1dac4888ffd13c251e45958b41172e06244ee49e196862e644f0818923bd544615d801908d906d697d81b4a8ff2df4a3f8b84aa1f139c2ba8b33240a22eaa86d36b16b9520ea418b5a837316142ad41b583721db40da8295088631547328c52aa1703ac50555098aea33caa83c6a52699540e2ba8cf4a9fb146434f84010ce152563bc87010dc253f447883cb292953f627386410ef21b8447788f311f222fc1958a5923bd06e62218295036a06e4a658b591cca2d6aa76c6fb0d4a409aa74c1f701aa069aa5cc7550a2552c61c28bd0a92f145c200866ea6d70f1c50752a98d561cb27aed22d1eba2422903c4b50e35481645383510a253d763a892049ccf2ccc2738575240d363e99e8b9696772cec5994bad8eda51e45034a55a552144a521d36b08d906e60da819f1fc20a5422181b90122114425484b50f76290c7ff8a55175a1db46c7948729d1363e3b68fff1b1e52747328cf49b1f1db4a4b8c91166622f447886e119512eb673394b094ab3f847ff87bb08862eb46678fe11ffe1eec15384431eba1244200841900360d0c52a8a491b1e36cc6d680eb09ce) (q (ReplayFast.packedGroup 6 0x2d5431e8b5d16a21dc42738ff716654fd60cf93f507720eec19d83df062a0b629fac7b9033e40047f08183034e005c1a1846d076a024c1e583df274e4fd4a438b4d28c2350c6ab8d3d0bd24202a30c76d20ff31b463c85df20fd4fd63b5933927ea5274a2bcc891b1e31f2a1cc77b21054fd6221819f26724cec9a9c3c7141e543c501533b8ed60b7402a892728de22fc8ef8a02a6732d4c3b58b51169e177c3bd81bd21054cb60fc81a6a5a7120c3a082daa45f18f4909cfc90cc140060cf845328a20684621d06105b1303e31e935293af0a9c4eb4b3181122cc251dc4810952148c27984f108d90ea60cf83a918860ecc6079001244228ec0cf520181160234a88500184720ff400d4ee586ea2d160b6828894af1e2c34e4a3b8766110c14a886514ae314a1d9c3a918860a9c3d4806f13e627946f484a908da0ff433783a90f52310c153806f13e627946f484a908da0ff47b7852901fa4ccc51d8b450766165a5c0c39113090ece3cf84df0eca02f41d981d2968b1ee42cb4a3b87521ea462182a700de27cc4f28f6f2666160426887be93e73dbc291852507de279e07a801a89a301bc1538c431ede0a8c7f08b4513ca37a425484d5012a065426881d293cb0fbc290801b033207523d4c2a70752310c7b78295088627943d484150a46159c51d89f30f7a162c5c092210ce20d0c31c86430d3e0edc1e58ee520021d9c88a89e7245944568fe9026a00354345b7876d24593b9668494e7204d27ce1d487a9147627944f987be9cf34cb4750950696831d9c91689090c721d2c48c86690d3e1e6a51dc2a718863dbc20a85230f4619c24f9c2a718863dbc20a85290a460a8c3dc8a3b0b2e03cc4f947a9852a110c62987a90f7a1eec5a04e758bd216aa3d4c2a70752310c7b787a918a60a5422194ab0eda530491794a29b1f1dec2f490829adb23dc49b90a29887004c20b806d172f11b425484909703006c0869460968b148c2b1841707de50e400d47a993ca0a9c15183a9052a1ee45b38c53168a28ec62187a90b2d279e1e394748f530a8c1538295168a28ec5cb87a905460a5422183fd07de1144294817102ce05cc5c0820307aa0eb43b2876f16920f1c5038a0113ce280c31e91e109d2533a621c3a905460a9c4f28b67052a1ee46298b451476310c00b834308da0edc04883df0b2e35ae07991109887110c14a948116aa0a9c151801b0b2e0fbc228852902e2059c0b98b8104060f5473c4b458886148c292840109020fbc236801b096a03cc5a28c4323c223bc46b9345255e1a7c3a1831b1692090c5394c4396aa32549fa8c3fa91a281a5cbc46d003602441a180f3076e037c09583de97030254830806709aa030251dcfe10b062d1451d4b678026105c036846d099e124251dc10d14752d167f0801706864e9c23683b701220f7a51dc52907de006c1a180df274e1c5c1db49e5854e0ea44f28f6f14752d0697d94d317012cb6291852507de445251dc3a913ca0a5451d92fb16592cd6a508b589663069c046801708d92cb6629844314af52046274a538bc635b251dc2a7082a14a406789f380360ff433749e5801e004c3a4c1a7012211b23a3c6ab1a110ea614a844309e2115c22985bf03061d1c1d4806f0336065c370801b04720a8496c8a3b05be025405d80bf24fe37a4290941f0f7e1e1443292210e91219652b8b488e931d2452988648e932daca408b668dc3105c90043a989e216fc3a38457165a0ea420a8529019e006c11c866e87530ea427885bf0e8e51dc370876d08a62cfc8e189f31cea060c14a84432946521462146e1875213c42df8747165a2cfc5a0841528ee13c42df8183052a110c3b694a316610ea659f845309e216fc3a389f31cea115c1d48749165a0a5422186e113ca2d1459a801b019e14a4200841528da2e5c3558c2f91de235c9a24b35968a1b8414a82390ee24884a368b970d5623bc48c88d70f364d142b392128e932cb48e18183052a110c617801b019e14a420a8749166930be14a823924422dac5c0d4d929021d9c5d543a989e216fc596829508861eec5a0848507521ea47724b418a4614a42c680cf02191d263b3876917550ea627885bf08a627cc0c182950886137c248841516d653645cb94810e9223d41d48b40967f13c42df87472386114c4f98e7503060a543dc8b4928ee1db41ba8b3e94af0efc6034a538eda51ec61f48658eda51ec614474788a6115c35fc1a3054e51cc00d8067082e523c24841b5812204e20cfc19f1fc20a5422181b500de1afc3a388651702303c0d681d503a608146c7821d02e2058c2b18a5318ea295c3b68c6d1ad6400499c8c2e9ad74b4c3b68d6b18164ce61df8e649ad735ac6aa8fff26754b4e3b68a5d296d30be61892d3185d40066a092d31aa929761df8c0a94af110ca3f4a5380de2e0460781ad03aa074c6c7821d14ae314c4f0876b0e8e3f8414a844314a6297427390011cca4ce41df8c10a003139c3b58c2b065e40046858fff1a0529763b58c9114ba39929c4c76b121248b44538639292d294e3b58c4b09ce4e2499c8a52a7134e2460cc3bf18314e263b594a29b1f044c16f801105ee0aea607c015002e0aec5d4c09308d92e0604780912a212cee0fc83dc94bb0efc6074a57852a110c5ac8b5114ae01bca488a5c93f3005c009811293c31e4c3df4865833e) (ReplayFast.packedGroup 6 0x1dac9e141c3837a110c14a935313e2070ca2d945f16c2272c23c8a3493974d4ca2e944d24a511e63d589cb144a28c412291e111de23d446b8843255e11e4168545f8bb232caa2dc1bd03865134a2e9353291a494ea2f819d2562074c049809108ba006c2df81d51fea08dc3ad936529b9070e0de935313e2070c5b08c75052a110c63894811ebb0f145644853865a214a6bdc78d2879070e3b581bd26a627c4a26829527ea110c3dc8f5d038632bc9298b5c83873d740de87b90ed64d4c4f8945d289a0a549fa84430386516c56a8c65141632841e2819d03aa10144938d7b01c251f2a2dc76b24a7494c1e28ac715a2516c4e35253a8f248b491d8a070c72190437a819d24a6327a0e1c9d1033a4ac40ea81d3038651ce10e8112a8b710148f0819d03aa23bc2df80e1114e138c28b52538d3a1d6c2df4f5d837a1ee49a989f1052a110c7ae8c69195e2d746528ad90c7a10148f0824524a6198a7aec1bd26a627c414a84430ed64f0c1e38f5d15aa3194650824500b23dfc1684f5d81d60f1c3b5844328f22b4463080591eba51fc6bd53c3956a2d645aa83c928f135ee3b5844324ca1ef46bd5353802a005ca2d49f1a8ba527c00d82390547107c33741bd837a0a8ca28819d0f7a27c46a7cd4f18dd27c62e785d7290d0a8e9a98453037a27c4a5382a31a9f174c4ff42a3a94e0a8c3dc948e8547529c9a981bd29a21e9c3de82a705460a542298457069a110c5bf8d530ee2025400d9473278616fc1ea84e30ebe2fcc4a6832d1a9e18f4a6691e0a94f06f42eb85cf26a6114c4f89486a947528ca538a250ba228baa53c5d30bb2343aa51c5d50b9e175c5145353a6a606f4a50d48d2921525e51c85d91a29524662c85d913fd52362ea85d713f906f63dc81bca47348e41ef51e998f206fe8f48b4c837b06f40df8b4d291a31e2a47c7bd1aad52361c7947714ed522e12182d906362a1aa44c6a32699521e3de8a04a6774cd499d41bd8f7a06f40df8b53193a51dca22c38f14f94cee99d855b07be51120dec1bf037a51dc800d4a716b106f60df900126a6182ca3b81bd141e52b44e852398116024c18a846705b6004c03941bd837e40049fa935318ae51dc3b58575037a03ac1e38927071e0e441c288ab14d6254c93a851314f2138c91c41bda8ee29940de8389165106f62ba833b290e0eec49c85bb123206f498786a916ad521e3b8833b07760ed42dd83cb037a1ecca42c70116ad51fe0c1946ea827197c7c1930e9ef751441e380eb0b7615d43b5833b076a0f2c7bd941318fe316c2028424a8fb22ac28c547786360b620dec33b076a0f2c7bd8b4f037a178c84050a786361d0a7bdc78d0ab651dc2b24a8387fa2a0c2338011011a01cc16e4a8387fa19520dfd001037e1ee4541829526a611ec63a948708863dec3b68443214e31ca7bdd4cb214e2e0a541cf7b150632baa3bc1330b312a0e80081bf1ef62d64541831b294d2a0e9a9838f15061b1c92353898636491e14991cb05bd3dee0df900116920a549a9844313f6369e3b583c701d648b43a8938894b7060c9324a4996ae11ee32186b90cd50d3627f81a30b7d06fe14a900126a6110c0df876d291206fc14a900126a6110c1a68b35078e281c4fe91e1080a23bc47988d7112e508c23f824300aa0b7c18d89ba869b0d3427b81bf0eda0a8c14a900127ea4d4c2218da729023dec2b3855b0ac64cd43ae87870e2e0edc0c187bd248e10143d68927102a225c23d947714b615d4524547781d6070430c8c98a48f34dc2ba8d289ef7520463284052a161db42124da7869a13dc0df829520024fd49a98443175a159c2ad87870f161ef47bd8dbf0aea369a7bdc76d214e327a5d6cca10eda48b449387511156144c0758bac869b06fc3b6829520024d4c2219489037e1db414a900126a6110c7bd8b35078e281c50089fd0ef618f48f084e511de23e446b834d28453dee3dc81bf0eda0a54800935308863deca40947728f6296c69b8d8901d610142729246a8f715ac66e5477a9021db46418a0b09ca03ac9724f7b837e40049a984430f7a32843b68295175a03ac63f94ef192906fe3dc87bd088640049a9829516ba3dec3b58b4b16aa2d4c4e88b59080a47842ba947911de23cc45388970a3206fc23f546d8f161a4a9f4c33b252d070e5a58b55169e2d6420291e109ca4fa40e154578bc64c729fac3f50962119a9e1c5bf0ec60eda6bdc5750ad635eca3c8d76a6a706742df945109fe0fec15384670f7a0234048801b00d207540e980f9045534f669e819f22ff0b74242907fa0fe0b62553c69f154d41fe39e86709fef069c8bf4d3d8f7a1ee40cf90011fc2110c9fa809108da0fec99c8ff7290e2d343b68c75267641fc6a18d4f1aae2fcc69e863d0ee20cb42748f88a0ff1db483f533ba67607e40fe93c307754cee1da83b90eba07dc2b2507f98da41fc2ef83cb124e0ee445f81830b5d3fde0cf93f52002024423683fb0f723f84221876b1fee4d4ca36933b079607e40fe83bb0eba1594a2b547583de07cc1dc546d8f7251b299dd3530772060c99d546da6a64cec0c183b907760f2c0fe875d0aca1dac4938911117e3dcc5999461a14631ea9a9d35329394ce619d83d507693fde80093f5012211b41fd819f1fc23fdc1e581f903fa0eec3ae856526713fde3dc8443076a0cac5ac8b530ed6))) (q (ReplayFast.packedGroup 6 0x29a45d58b79173a2e9c27389f7299a0a542b3933b28d1533e2e485d50b9e3472534cb650aea2d5431e8a6909ce53345a54a6996e61014a09869f0d5e1d0c18d8a68a99b101428888a9112a23c423f91e100aa51fe14a82dc975b015c5d687b908861ef45ac8d09193203ac2eb8e67191d4ce600c82b49b4f060c1dc4bad8bae2d241e3876b00ae110c6d38bad0f7211ec3de89111ffa23ac4f88db1166636725d6cda70bae06bc5d68d3d1692015c3de8443078e03ac2eb876b0f724ce4a3c890912220a547f98ffd28fe09141ab832b0776060c8ef8c92a8ff2c3c5998b16a6731dac6d594fb1b2d4bbe122922e9b4f015c2eb8b4901d60f1c5d681af1a7a47bc3b584431b4e11ec3de891128fe23ac2ba929993e233c28f7c76b2531369e2218da69cef0cec1dd9339034d369e1e385d70ed61ef461e833b12223ff46d382950776060c8ef8c8a9b4f175c3b583c7122223ac07581af23de399c73b4bad80ae11ac00b84690122024c5a481af1fee0a545d685d708861ef43dc8da7078e175ca4081af0ed634bc6cb92ef23dd2eb60d7846908d6005c04880931fee1ef45d654cb871e29fa5d6c2950bae110c6d383c70bae0a54a4081af175a15d48f754c586560eea7fbc1a71fee0ee2a60c5371c5952ee47788d724ed52e64738886a8fb51f446d54b787aa4a72a55c5e30f6152a61c28aba927719c433584192419015e02b8c4688f30e145f940578f7a015a0dec8ed13e1015ea5481bd00ae24eca5384790ed6110c5028a0b138e173c1e2890f11e227c423d8a08a95324ec23c805713a2529e1a68453033a514c2df875f0ec60edc33784850832074c4fa933e88f31ef423c548f8676516e3c6837a88f306f449d945b08f2175c22187b9291d52461b3853aa91f1dac657890f11e227c423d8caaa4d7178c935545b9276175ca2d83c701d631342ba947f8ed6249c98888ab29f9516e0de893b0bae1dac2218b59104a292648788f113e229229b4c4f7266916ee2dd876492771ef449d52e38ed64b8a49dd45b127606f459e93690ed6110c4fd94530f720a5464e8ad916ba173c1e29478a8bb2e9c8518b92a8b724ec0de8b4928ba1ef4505819d256216fc3b18ad51906516c64c545d8f7a2d2449d8057069a114c0de844328ba27ec0ce92b128a616fc14a84e30ec647841db88ef05fa229c15a801113ea4cfc0e981d100aa0384a3f87ab078a144ca43c56b159551fe8f088f5108652042e79443159d51be1e289c6a8bf173c502545d940e067495885bf0ec62b4464a8c7f28b70edc1e285cf0bc60f2c84053c381621d0a4fac06503a627d40ea493b837a2d2449d93c31679214e4298c04a787328407583c70bae1dac3de8c9915aa15d412289091fe6229ca5c8356a4a71e3c099855e927706f402b8b4924a64f0c9b483c70ed6175c4848ff301d61ee449d824506ae0cb45f353c3878e175c3b5845308864da4a3c8295078e1dac2eb890911ae0ceca28893b26720ed40c1824507a651bc95780550802124426a8094a6d31ee46525253837a2d2407583c70bae1dac9298c3d12123fcc45383851bba2aea929c7bd01d60f1c2eb876b0676494c94cc9091fe6229c6ee8ac4a4a703ac1e385d70ed632544848391114e261c93a847d18fd357e1e583b496d71c045d84ab7863e0c5c04a48978e022e8223ec13303871e3c1bd405780ae070c23e9453292111f6a29948c80af070ca29805713fe015c63a8057037a110c23e847b0f72225c3b683c7121e23c44f88c72912f2adc5c194cb07924d4a23ec057037a110c92992990eda0f1c2219369124e225c3d688431abe0914607922f0dea1a7c9e1805908fa0b4c25f8b6aa7871ee468a4d5f8f72357a9b4c7b916014a663dc8b88a4a72d849298ac897d30e145f452538ece0f1c49388970f5a210c62c805908fa12fc6388245181e48bc16986f524a52afe1c28abea4a71a7c5b5c3030e85015e0e1945300ae282c0de81c328a6015c4e88b6b08f61dac22189c7078a243c47889f114112dae0de81c328a6015c4e8844328a62dac1e289fd102a281a5b5d453138d2056202876b124e2424a3c889711ae11fc163942280af070c0de805716d62b54a28925318c914361fd936880af070c9fa81bd00ae2054a4f84670f7211ec1e3876b088614349e1890f11e24a64a0cc9f116414f0e69a9353921e23c44f8450d88f60f1c3b5850d121e23c494c844313e2318a286c3c70ed6110c48788f113e20e1425a83c70f7a143434f8abb28322b4a55ec3851579205602b81c3037a4fd440a893b0f7251440c1946f00b231a249dc7b915b1205649d8814a5335144929c05928fd3dee2b585751aed37763b58245245e0d5c3aa87990a2524ee3b583c7070a1e4c48788f108861ef4a28818328de01644f88c6318be3dec5e048158ed60f1c48488d7124e22ac07587bd0a1a2b1c5688acf28461974a7c450d8ed64c442ba8ace80af070c0de805712761dac55a83c90f5a249c40a889707921dac221945103062d2c02c847f038a10042868a35a62228c634f867093e3190438086d880af015c0de84790ed6110c49388970f722eac5bc8ab9080a016423f44798f72377202bc1bd088611e41cd8b551696015c412c3c91569015e202863d0ed6249c4848c0f112e235c177847f2846197c02c805704664a64357882488f3) (q (ReplayFast.packedGroup 6 0x2614524c6c70202485251ac05728821ef454148138c9219aa0e2c19f00ae07144099441169251bc20a84f10a46159c3b38a349027015c27894410b7e114c0d08b3f18850b4e32186b90cd107160cf81c500ae510427887bd140a27449fa844308f62824a6f85e31402546c99a94ea838b015c2789441069a16fc3b3819f0306110c52483c72712527c23384a9096a249c488847b102623ac169924501c207144f88c6300b22b4a169c3c70ece243c420891111d6249c409856713e24c446318ad30d3e01643a181c506060d4c1695389878e1d9c278844308f6249c40993890a46491420d83ef01c2071400d805516594e263b3891111d6159c4f893110d3e0e3c9c48a80965b0a9c16e4a4980ae13c4a2085bf0f7a4fd43b3819f08862d4c524882508f62d5ca6f95130bc60f2c5a7951b0ab6148c3ae841b076a0a9c596551b8b065052524c443149154663de8e68833f315c02b944113f61ef40cf85d31899536e1c88986838351040e0419f833e015c5a48c4f288251bc3b384f11212235ca4e852308024abca5ec245158952763b3890911ae2b141228869255e1a7c357840114e614a4a0a948b82e60a3a9b0c523248a0fbc9b054898ece242448c856729124c4434f947f8d2e3142a27c38b1651508e20080e10a5148e691c85d3141d48e63de8c9c833f067c229845700ae13c42df86bf83421afc62141c18f7a27442e98b52833f015c3de84f12882110c5a4876d038239a46528a0f0c7a0f1c9168909181e0a547f988d70e02522c65592af033e10045e98529065a508a734ce69145617445264e698bb2174c696419f89e2067a0e0cb4900ae1ef4a2081c11506015ca208c3d09e216fc0d094eb08861db49fa83c7181e520437a8701052a48e41da875d0ec21a74a6d41c18f7a51040e08a839506317c2ec8a04950717442e989fc8383110ca20876d0f7a13c4a3f81c1293a303ca408701052a067c64b41c1a882110c9fa947f09e2070454194bd14124fa4233808d289e0b7c16e831b052a39a2541c5670ade4cd450041c1a88251fc19d876d27ea13c42df818308860f1c4938911181e52044098f730dea1c0414a83b50796420485181c126221a7c34b8a83269632020e0c5670c26491407081c0a8ff0cec3b684f10886281c1e3891111d627c464f878d27d21d942338639011a48b4a27947eaa2f1e34a0249d593aa2dd42ec89da93ab17442e989d4833f4fa4233808d289e0b7202bc19f00ae31d2a8acd470b963442a89c70113e240e495f40578f72015aa88c33b0f121d92a85d4d1056953d62ef94dea9df53bc2e385cd145d53be6a185d31459015e0cf805729de1ef46368c6f0bbe110c23d94df18e547c62548f9508da0ff48f854ef8f7a067ca778057088653d431e8c6d18f231bc2ef94df18e6543c37a950aaa1f1b6481c93aaaa17067c02b8fe1071e29dca7ec6c10d2d53ee049809108a2006c1ef8343076953e618d82dea9eb067c63854bd93e21a8ca5e54ef833e2d32a6fc9f1207206f298bd31711b55376122824314bd209641289d0a8df0f1ca3749d78bae275a1b1c3630a75536e1c28bcc97d70e145f554d9a7d20f7c1da875d0d39067e3dc819ea9a7101465f419f8f7a067aa68c6490cdd196632c8f88a92b10147e5419f80ae067c2218c8f19322d645958caea90b1014971542381c20d5a0cfc7b9033d275e2e485cf147d17ae49b81bc833f1ef402b85eb033e11ec4eb8bad8b92173c64449d788862eb464989d719392eb62218bad0ed64bbc56783c52533243c4789298a677060c14a83baa5df1dac59591ef959a0f1448788f123dd4a061e59280975b2d445a98b330bbe2eb445f8bb1127a06f25d6cb330bbe22fc49e948527552a9e4938f8911560d2c289419f8bd62a9c0cf8c9d00ae110c23d8ced13af2ccc2ef88bf127a32ac0dec7010ef21ec20cfcbad00ae4bbc0cf85c9299e28fc4eb9468833f4bbc3b580571fc2110c0cf846908d6024c1fd83fd08f619ac34f8c89037a159c2b58cf119ae525414a933a837b4c3c48b81bd192d4bbe02b84430b9e15d4595819f08d60ff423d866b0d3e4c3c48b88ed23df27c46464aa78bd6015c2218a69033e11ac1fe8aa70cd5412e27392e295830e145604d3d880a490a4fbc3cb284623e2434c3c525dd17ae4348bad0ed6015c22185eb13ee172469e8ad9193a0f14a7d4d3d89ce17243b587711a7a18f45958acf078a47bc733c34b1f112cae2e4876b165534f62e4876b165632524fbc76b159a324c6448c8b078a09143b885cf0c7a47bc48488d7069614247c445eb94d22d4455a8b5516ba2d4c3b88b330bbe15d473388bd117e22e4478893d119647842f5901b0c3a186c14b8155138702a4825486980ae270c4fb8869193a173c0cfcd3d033e51a603782dc90d3015c4349469299b1724644546990d234f40cf932b06365112a11c32b076921a602b84430b9e34f40cf806f265621a418d91fa93ef110c23484a9096a27dc64e8ca519262ccc45d88bd11ae23c48f0829518d2522ca1149f7a99e31343b5857513ee2caea8794fa93ef322c31e8c5d080a504c34f86af0e860c6c53d49c380ae110c4fb8a691a7a270c5ce8ba709ce2ccc2ef88bb1172229c4659105165529a62e485cf1729270e02b84431a7a01bc4e149f79fc2110c234846b012612a425a83fb299e) (ReplayFast.packedGroup 6 0x364c2e88d2493cb3274a7a8caa91e7067c1d984690eda11ac00b80910126070422194611fee0a549b588f32902324c6978dab2712177c7c648f3833e0ecc3d4d49f08d5183e7f985b38ea60d5a1d9c1c116ba015c0e0819f1fc2110c2d98b6707661d8c2798f6f08da0a9c25a83b527860f2c268d5131a090ece1d985b300de015c0cf8b6709a237a459689e489a3015c3078f9514764b4c29484d10e9303f42cb45b38766015c3b681c1033e110c73b87a909c61d8c27984ef08da024c0488749140a0f7c7fa83b503060a548f088f3117e324ca4485b2940b13cc23684b50ec61d6c2718fe108864f0ca1e83cb1b76281499d94808e931d8c27181c10e9211ec652474980ae067c0e0874908862cfc20a8b41076a0eec1e58183140b2444a1f8d968e93110c3a4841508f62d046af8dba8f5339dc3b684430f52329431e8a49121224447fe8c93193a281435f824515b1292664985c719391ea68f887a90682292273bc3c515b136ee6cb85c72a2636c26cbd5131b392cfe6cb8dab29ea36ea598c78d0c9e1d92524c415168214a424881cb07751d266cb85c71b550ece02b81c1033e110ca308a490e920ecc9b594610eda24447fe8c93193a177c99790f70e9a060c83f90828e935184221946f29020a543a4844328c251bca4082950eda243c478890911ae23dc4658e771662100420b83ef255e11b412280930122506459f94fa9663518429185291926327481284910066425c038808b166252761ef8ff4a04b159c25f90249cef110ca30946f29020a543b68c0f0dea243c478890911ae18f47f08e770802197c957869f048a1a5ca0c4e779cee14a28bfc033016201c2524c19f0382518402b8a49076645fc65254898bd2177c6bf5461a8c2364c2e68a4ca8c3171c2e98a449493015c0e0819f149232925cacb750b962e529e7c69d0f16165a9e1c75f0eb61a7273bc33b1cee033c1dd50a780d6105c24849f78dc2006c1f78491039614a24c3c3bb076e0bf415a47a9882a47c4a4f8b410f521244236833b00d653ea3d4c41523e2527c5a08491077601ac0cc801a838307045a443a9870a0e444b741c18f7a067c1d4846b07de0ff41fd8013003211a425a84a90122024c3d48fe100ae110c4c389f713e614a42b380fd26c252241e28c3703820e3c9e18917261e0e4434f90a712a54f0e47691e1052a53646284c378722256a4fbc017034e27140e08a0927d20f7c61b869c930f067c1d4846b07de0ff41fd87a900ae27dc29480fd071e0e444c389530d8e19a29b0d32d18be172c644532d8b8e4a062e88c5c940b1d5499749f7888628145038a0308f6177ca6f8a0887530ea402b819f0f5227dc940932d00de0ecc16e532d8f7a4a0431e84431fc231340e08c4b0bbe543c37a838f18a24cb4a7e8a5ea65b1d9c434869f0d2d4a063de9239989a47be2e38c4a97533e0c3cd49f78c7a015c3de844313ee27141d992d3140a280c0e085df071e2824a8789bb0dea1b0485347498ec613d43a4932d077527de31e80570f7a1d9c221946f138a52044848911052a3dcc7fe8a051406271c91c932f048a16763aa86be87531ef402b87a9033e16741d489f70766183c995831b299527de3b3844313ee322c64a8ad10bbe0f1448890811ffa0f2c87b932f03061d449b083b893ef1d9c221841508f62d048f78385071e0e444fb85df25020f145d45281882a297c4ad86c71ebf03f49e74ba9a9be42049408bcc93ef2b3c64b8bc9078a4a0496e43a98b3a015c5038a49075251dca56459d80ae16744e2860f1916171c64a49c59406171c502460f882a27122cec4430b3a171c64591f1293e11ec2368c8d096a1c04a6f85e30c1e183463d951b1ebd16763b38443192a322420a847b16821dc464b864113e2537ca8988ef0b3a27da5a0d49f1752542a4f2c9e513e52cfe00a8341280a0ed43c683de8f531d9c0cf8443035e0f1c3d4863d168211a4235809301222cfc00b93899fee4d8614a922c96831ef402b87a9033e18f41e387670886310c9168927052a22fc5a082d906360e3c53e8a7b0bbe43dc840818320ff0f2c1dc4b41878e110c3b38c43181e1bd447b8937124e22fc48488d70c7a48b414a81af189a2d0491c907f080252f4331507fa0fe124291cc44309c613bc3a4932f0796518283fc7670a4614a42b38033262201c434f93c296830f1c2548a3b08da0feca4e47498ec613cc27a874907791ea60cf80570f5211a423587bd035e024404980171fee0a5459f83ef07f60f1c3b38443168232546458c610bbe48b47c6c7511f192d0614a8b3f078e110c291856716812cfe2e685d90ba61ef468e47a9835e015c59f87bd18861ea483f9239072230f44c38e7709ea03cc29453538bd235da91cc48505b948563b083b4a0ff105483f4c438b9a174c6444b3f80ae06bc6278a49882a47c4a4f849108da024c04680912a1601c40078ff6946b242435fcff311ae0d5ca11866283831d9c38081c1069e303a1a6c4f126c1070635194bb13e1067e02b9441033e07041a6951916ba283c23d876d08860f1c51a434d83822d7402b84f10b7e114c22b81c1033e1afc1a68443082a5104a37876d05a628d69a98caa869b510491c41c58d8e19c20e0c19f00ae13c41a69441038a28d422b84150a5207043de838f07222cfc2e98947149226ea59fc41514fa))))) (q (q (q (ReplayFast.packedGroup 6 0x33a43b8876d0bbe2ba41e28911124e420c98e8f73119e0e141c881df2756186c17a80a907a2083c436881694a7314c5298c4a9ae319043809287257d294e5298d23878a2b12529c76d17fa111462249e78ade15ec65a9005132126de2bd8a53200a2672466c8cd247a23347ad85a50eda2e7c4db89e71a461be469c85e30ef61ec449b928111ed34e66498d6f18f5348e6d08b671ade24446b88f730bc652fca7f8d9893cf1db46918d9f1b4617446b789111ae63dcc2f181bd29fe366a4dbc1c1091e01ac4f39220919b3d6c2d281c10b8e177c59e89b3078a2d044668aeb267a111456348cd9fd24a6425f88cb119a232447687cd1ee62b5c37c87b10f6e1cac3a583cb0d3e1b6c3348295242926ce59e85df0b8e1db44878911124e23c47b98ffd119e4a644d98bfd037a11144db86f90f621edc3a58d338e9a0f2c36d8f7718070a546d349b79a7253fc69949b38b8e1db449388cf12223ff47b989091162177c4db94bf1806130c30f861b0ace057c291852b0eb603f44dc89b31a631aec3d24c039a6e53fc69849b78bbe37146b78d8709d242cc8518183079635841db8c030ec63fb4291858d136d4a667f484bf0c36159c29192618ebe488259ec5df0b8e1db416987b9160a39dc4888f73167a2ff40de84451a6948363c686430d7a1a527adc1c10b4a278468ccb0505a634647ad932d241a48f61e28acca41b1db44888f730722260c6469005037a3e162f18c7a9eb7177c7ad83c5158e2b4c22294de9eb7177c2e3876d17fa24442228f731d9306f46314d19838a529258ac78d06ed16962d28c8893cf1d7c324864713ce14a22d2c9f30b4a105464c907f17d61db464d86f91d92243c48888f11ee63ff473a8d2d162a3462764c41526c12c5620d841309de160491380f5241a1e1c2d5c01b06821d922d2cc9920fe2fac0e085a51afe1eac1e28b15162e2bcc6b784450b5535fe3b68d7f0df24d84487891111e23dcc7fe8e751a5a35bc68ccd190bd250ea73ac6f9088a3e14a5d86d9052a0f2c3a883b903063de26dbc7890b1a1e926bfcd2b1b6e11142e58d6f122235f47fe8e748b4b1db44f98fe9091e02cc76684bf25321be42d281cb247a4984764877b1afd16962d2890f0f9a28c43954ecd895e137a764c529247a1d7ca4486690d3e13822d2c5a51eb6168476445a58b3e169476652999b6e35bca7f8d7d0e2a48ac6d785e929be06f449b88f70b4a3b340e592618a5614a43d192609ccb11142e58e65121e244414a88f11ee653641da507f97d627827ffc6f9122e24544768f732436167c9d54dab8bd24eaa6b7c4ef0b02148a5fdc6fb0d4a1caa5f5cc8903822fac64c8acf17f6111462f4bc9993a0e145e44bfb878a1db423d8bfa9a431a6434a8d17897210e25fdd36125312fae20a8b059fd22c0e39d86708383070425993ed0c0a27de04782011fe907061a381c08b630f2c6b043b3857e1cb20e0cc53149e110ca208fe10b622c1469083b313ee11a425a8fff163e2c0c0e08b0c963f177c99e94df163d2c162d894411fc2314c3b68a4f08860f145828beb076627dc23484b51ffe2ff468b85d1121e24444788f7313e2366c5fd8d6f0df21df4a554d179a2e070468f49f7882a27dc33487a31b2e148a5fec5c720fd2fae5278c530b622c14a2083c50eda110c5f5890f0f5a23c43e6885720fe2ff437c8e651b561b6423586390ea60fec1f7852901c20d5c15f866d21ef1a7c396507f92223ff448788f10bbe43dc99781830ea21d3436f9083052a41fa5f5c5d10b8e36ac5f58a049b5710546d54bfd97fa0e146d14b05878a51047f0876d08861efc1d98d6107960f4c9038fff160a243c488928391e23dcca8990a32976360a582c5c71fc23ffc2219513191916c66298a4f0b6116ae58284e90bd24a0c2d549f78ebe27da2d8cacf28821db422183c52996243c48888f11ee63ff464d8c890df2486ca5d86d9052a0f2c3a883b9030616c273ac4e91ce953661e594baa99751047f084430f7e0ecc644936118fa10542f494ff29be325aa5ec415167f163459f54bb8df21b643a587b2a89b07540e8944d08a64772a56c4b127ea52064fa8094a6171db4484890f1fe621041ab82d100aa4c2aa1fc5871f6f1b0c7db541981c208140e853cf8f0e4e2634f87a4a6d71e140ce92b128a6115c22985bf171a1d7ca70533b8d921e92969d453294e272a6ddc3c520f935863c4943c9a9335246dd8d60a4f7173c2e38d48a3e3006c1a09404a12f09147e5502587de11aa7c6c9111edb1de437d85e324f536ee2ef94be876713bc1d94dab9b2e27dc9104d978ebe19ba6afc7a30cd134be68386ab19f527de20a85290ec219241fe898708da033c04884a913ee069a690ca4f0f7d2eae09c856496cf17442e38d2096830f1456a4b3f81fa14aa596c3b106ed294e2b78cdc949f067c6294a49862e0a2251dc3d306e9067e3dc819e946b0f1456949f3878a2b3a4f2c3c5048a28d2479c5df14a522f6027817e8767160452741c18bc6537a0cfc7bd033e0ecc23583ef07fa0fec23484b503823f8422188f3173a2e9c2ef94df17620b4c9f4869d17562cdc3ae878b17263db445e88bf11e224f48f09285202923ce0cf81c1076611ac1f783fd07f6004c00c8469096a3f8402b844311e627cc29480fd19264f3c4f24a05940a172c2e38d2c940b) (q (ReplayFast.packedGroup 6 0x31342ba9310a4631d349714f8f8eda051c0e08f5d18de31d46368da318b1376e65985d11991375e19d81471bb628c46eb91051f1e15d4a67876d2621375e1c794cf05a60714a528a7b14fa375c53a5105878a27cc5a08ac7159a42b62228b2aa0ff139c9764ddb8eda07047ae8ddb0382071494c4f8f8eda326464d8c5f1cca32226edcc7718ea31b47328c589baf11149774d67882219ba6a4c6bd0cd52e8e73b8b5c94af295c4d04b938ece1dcc32093bb2a0d2e2603594c29607004c03584191199295e2bb8cf6923f35246b348978c92191c5f54159886e295a0a3c14702b21e46335873b8ec219244c341598f221efc44b84110832051c2a2866702b24ac427b85fd0e761d743c7925d077515161db834117d505663df86c70d721a7c0a38791112e10040e085450eba1e3c1dd82fd07be1c5c048820103e6180c2b181d10ace03840ac8b4d14d2247c28c45458f7e1b1c3c888970cce1a7c0a38419082210040e0873b09c61d8c27d854f204205642a28b4d14d2144448fc8ab123e4c3c5ae473b963e1d922a7c1131b35051e3df8897082210640a3854f20fe1d64335454f828e48a22a2cb65220a2d8229ed41518ad05660ac8bd307022a1a0acc38f070a29aa0a3c7910f7e225c20c84110382199c39d86c702b24fb424681cb039244d458f853d0eca15143c78557030228ec6eb81468a7b153c29e8f8f1712375c5814b89828e259c4c78541871e254a0acc7bf0d8e1cec0e08057091a44d40e481cb0a82159c0c08b0302b205840af8dda96072e244c74a3b9366259a2a0c7bf0d8e1e4444b873b0382015c24691350392072c03287310cce065420c84110a822c0c83f875d0f1e0ed45f582ad147615242ac8181028e2e8a2a0d1350392072c3b1854117d62e4c2a8814703021d8c3ad837b17474a044b345418b3215040bb4b9380ca065425e9058971331342ba8992960706541d787650f1e0f7c049905917d5225e44b867124621cec0358489293e48f492483ba912f07040ce8195160618149f684ad09111e460e08791201a06744fb860708a6474420c85c309fe104400d8763077627743df86c701263fd434f875b096e12ec3af869d101a0f2c20085db17460384856889712662e249348b92a15b2034856931f0b9e1464455891f18ae0e3c9a68a80a3a312b42298488a01b529ca2a4ba3838220343c8819d03a2075410291d10802492ca2a85c30bb607d4271875b0ebe1d8c4d283bb130e0edc25b84bb13ba0f2c34e869f0f7e1b1c806889712662e249358b92926724cc987489797462e9c44b8f74a01b2034856931f0b9e4034288531f99a64a661c78a76a15b42b464c51d18f2206740e88791033a1efc94c821523a2515424484cf134947465278ffb8966181a51dc0652496121c25e8094901b28ec4068ffb19a5416611d82ad012928ee6648cf70ad6335a3c8ca3b03821efc8e8841908221e427dec41112751e4658f8beb002a1924280876508f61e4251dcfbd0bfe07043df805723a210642088beb002a044c3df833b1b36065400a813b082210642809517087a17fc51d893b0e761cc425e848d00ca02527dec5ff03821efc02b91d10b2210449978fbd082203bc49d833b0832104439d86c70cce12343b2913520b2072c98f817ea65f0cec20c841117d6005432485010eca1924335873b0d8e123489a818102fa072498fc3731a714a6694c822b011e542ca3a5299817a407a940c1470752263a8e8c5ff23a21efa91ed50b055a2faa8e8c1c11607015c5818488a0ff0c1c5f541c19eb60702804c0fd20124b840ea41c183822d227f4cb6f0ade2d8a7e0c6410dee1b6a7d1c7770eea2cba3a4c5230e9214a27adc33523e525a64b4857116c53d162f185df1715369e0a5853a9b4711145fe4d9fa1462e426cdc9e7076e36660f981d09b2f1be47ba4d7f9b2e14a25b9c5d10b8e2dca69ccb1f076d34662bd856f13292fae58f801b173f06644c34573932e15cc66b4b97961e42cc5844b6796ce3d1430c8ede96cf184c3088eda967b3b747a186151e912c7e1a0834300352c16324823a95c32b841c1838d14d52b864b7838112a5294e5e78383131506d67f08469036a15924d9c3a913662f4a4f3c1d103aa02bc11549b38706263a466cb97091d16ae4888ffd1ef107060e084f1033a170ca2084b30b5627dc30385230a8a0c1c46649b18ba24c7a466d249130d16ae20a85a587de119a17ac6f9275507060e085a5119a294c2d282f50b5641fc67b45ab8836104c2ff84ef1f82160429280f500360c1e1a086490ec90bd60e085a5119a17fc277852d073635bc29185430a8a0bd44d889e70b560c1c69c45ab8b5626cc1e28af7164e1c16222933c8b5714a408380f50e0a0f1456d8445163e190c1ff85aa93cf26c40e08d19167a2e7a4d8c2f50b4a17fc6b781c1119a32245f5907f1afe0f1458b42f58b4a17fc6b781c1119a0e6c64c82f51b422c941e289b2919b10547f48b051f4521b62618cea8bcb130c68345a5919a105452985a4860f32dc91e85d10eda24447b9830727561be467543078bc6179c2f2876d0ba224447b9890f0f9a1dc41c2839110da1be4261872f0f662b8418391d090db26c48028d728e0b177c2e387710eda06bc5fe8911124e420c22284471ee6233c4f393ab0c3618741c8870513850bd60d78b67136e) (ReplayFast.packedGroup 6 0x153e0ce91df0ec6261c00884ff09e23f342a749cb833a272c2e05287833a483c2e189f71ff535b66b68d3e9f933f249a2526b878a09149d482d124bb210c46e524981f201ac0ea521b970a544c5c151df833a170c907845313ee181a6a5c5cf0b8e352a6a2c5cf0b8e35125e3c5cf178d43de370840f163d42b6487863d25ed408e10d80c0912f139c44b4aa995523dda44bcf771176229c3c084e7112d1e463c89248a01b2d8c1228ade9f1f31c45a68ac90ed221a27bcc9870776005400c850125b13cc63b4922e9d93157c2b084b70c0939d60e881d30066044a6d7ccc50ae2264a6c8ccd70ada265a695c08d0c0d343e04884da97ff0e244b74b898886408a554caa911752cce1828a7a88d312cc2344b0b860a1cb2581c4f90ec92af655e907e9583177c27385cf066a15d455488bb127241fc80d8abd83060f2ca184aa9914e225e44b851293e723b47b98d708bcb179465f491f9f9a2d220a3cfcd028e2d22482cffd0b59225e070835a828f0d1c0a347919176229c9de473b8bc652fa285c4c318a908fe94081c1806a07520a3c23f028e06743c84147847e142c0a381c1078a2d0456691df158e111499e85458f722b5a0e0c23f27721514285873b0eda070436a88f7126e312c5fe85df088a3b2239dc545047e142c0e08b030f22060c44b890508221cec58f876d122223ac56049058eda171c47b8927126e22fc2e385df20fe06f463948979606225c334473b83821b162e78c6c8a8b08fc285814727721ee43b687910306070493d88f7124e24dc45f8905123d08fe69181c1047e15140ce8b3316161cec4fb85b50ec6170c2598b4308cd15160a386c5047e314c364869f0a16070436a85450eda23dc48094710df21cac4f8c4c3188915160e0823f0daa314c0a386bb0a161db419d8545030627ca2a2cd0f157908fe62981470d8a142c0e08545033a403439d89f713e219bc2088b1f047e16d24f8c06b17123ed40e945b5877649741db423f833a27dc2ed873b0d8a1aec36481c1067654441dd83b709c613dc2da8295079619bc3038401095a123402a876d047e173c97190830ad220fe3bc8cda847f2b7490487b7126e20fc47682d10db608fc3208aa88a8b051c62986bb0a16070458189f10a8a060c5ff87610cde104458f45459606051c3d186c903821cec33784110a8a2c7c1dd898705fa00541ef871713ea153c45ec1f3117927c658181470f3a314c35d850b03820cec5ff81830e7627c25ffcbff0eda343e2e7891111d6249c45f907f15812ffe3b68bc7157b24444758abd18e52f1e2e38c6c961706744f9c1c106762f1a4f8c33b130e544400a801906f6153c0998500920b41fc674450b8a1627cc687876d028e32643dc8791028e070434f86c90d76241447b89271222240449b88bf11d627c459985db037a325a4f8d22b13e21cb490d8af31cea2c2a4f8cd911a5636bc22289f0920b07040a386c90d7648ac664869f0daa2ccc2ed85d515e634ac693921b120a06f2285c9f3028e1db4687850b19321ee447b893703823cc480685db215a06f43c890f70d761ec43be8bfe9e63343c3c88b03028e343c3b689f30a1632643dc88f7126e1cec35d922b0cde10442a283cb257e325a796c6fb0e59142e0a38d0f038232647c794cd201a176c3c894cd21ee1ee485686c928e2142c90d8ace8a171ee435d87150d920c8c7bc8f310ec6142c2e18f2d08ae106458f521b860a29f287bc7b924561aec3c850ad86760eec1db8791052a0f2c35d922b0f6e24dc47686db0c8233c27bcc6f90f22375c87b4d0f833a060c3b681c113e642b436a88f7124e244449b88bf11d6326468789f319121db449388bf09ce3de462f510585ee0ed2687cd431a1e111473a89f11aaa11ec6a850ad833a051c3dc90ad1f1e326464d86f9220a06748efcb03112e19aa882c9f30eda249c45f8909114e23dc48081831912139c8ef84430d3e1b243d1872b097e122424684010396072489a8517030203a44c250ad833a53347c74f318d921aec3d183230e2a3cc27c7c1c118dd375e48088ff11da3dcc3d887b70e964a1a6a6c90111fe23b47b9921b250a52ea5b8c5d10b9e2dc25f7c6f90efa1ec223cc8f7126e1ec20a3c14703822fbc23c4bf991ee24dc3db4bef833a2ccc5e387630b86527c5f4c4b308cd2f1e97683ba9667067496985c085eb176c17a4b2b97f64aaca834b018e0a2d2a574c0e926012b0655e8c8c957f0a54a624abda5ba1c0432092868dab533c7c744799692375c0a381c108f2533c5e486d5078a2bb41e28ac1157a0f14595844515d12af61e28abc8dab2afc676876d12223dcc49388bf20fe1b545998d088dab1db469b8bef17fa1df42ef832d0b521b543d84abf870a2f1c1c28bd5215a2f8a23cc479157e2fc41c28d4c957f2fa41e28abf16012fa63b68be91ad2368c68a4be98eda2fa41c28da317f111e623c8d569baf375c5a44b33888a2cca6ebc1471bae4412924c4e71eed44160e09105140a1db419d8e7719ee492493592ed930e004400c82ad083e542a940c1d103aa02bc03a526b924e22fc91e52498eda249c45f833b077648f60c1907f19d944163b68d4d1aae35a45808d15078a368a825c0110032107a7c7cf8f0ba2171c6864f8f9a1e172c6a14dd78eda051c6eb84011f1e533c882923d0f32412c625523da99e))) (q (ReplayFast.packedGroup 6 0x8341e28b0085a3130c310428d958e1c1456a40c7818e051c62742078bbe1dac47b85b1126e0ca2063c7b9040e153c0638c911f9a0a3480285c70ed21ee45ad8cad15ae31dc1e282450c7a16c43d6890f17fa1b5c42188d908860b4495780550802123a146cfcd0a9e1ee410380c71922171c3b4898d16b632b456b83c5048a243c48488d9114e4abc2008d6f15d231da106c5c70ed223dc48889371ffa23ac2ef863d0df21edc69987b0818f081c3c3854f041a404c2c3900510ce2b142ef85c70b0e404c3b48787035e0a3444b8b59078a09143d68911121e215c7fe88d920fe060c9c486610e961d4c31f908306ae031c6a548978bbe1da431e86f90b620f149c482c911fe375c7b9833b17de2ca2433c769159a323c5a88c6d078a09142e79389245d0836562820d0ed2081c2a78c4b0b8e0a344338b5913160f14074931a90cf153c103820d1896171c14687690c7a1be42d883c5169116c62ef85c711ee244449b8ffd11d61edc83f86db0796300a146cc530ed21e1c62384ef0b0235bc91380f5020e103c8f88b4918a21a84434420d958a314c10390110a9e312c2ef8c470b8e1da437c820d11ee244449b8ffd157a1eda106c54f1896177c19a86f91bae083414682c98c7a1cb416082c9296a486a146d3cf040d083637c854f040e404462585df188e139c2e383350f0e159c1068183155108363cf83bb1152038414a84e314aa486a103c7b9028e081c6518207028e153c3dc828d0306083480988f315a2322c5aa88670eda2afa106c8f318fe08346454207851a060c3dc854f040e404c3b485b116b6321456b8c91078a294a2d8cf85112e2b2c56685b115a9225e7c287691176173c2e38c6d191e225c5a88b3f126e091420088d5255d22ee7c2829710ce24447fe90b31eee41fc271896918d5219e1e28b4f16b216c63bd90b30df2219a14bc8971b762d42103c28d03061ee42a78207165e2b2c56b820d1599081e14681830a9e47bc3dc85b11f0a1da410388f7122224dc7fe8897041a3ddc641874d052d225e63d8c8f0ef60a5e37c87b0840f1ee42d88f85078a081c14b820d169d16c67c28c851922263427490b3117622fc458893d1fda428c2d88bd0852f0cd47c28207041a225c1ad810918d508363bd84e9216622ec45f88b1127a428c3d883cb0df235845e78fed1315081e7c28c7b191e260c3bd85710c7a1be43d88937127a235447688cf24361b6430e861b058a0a5c103820d09824abc3f2888d27f9294e2e38f8b21650a360a3854f0f72294c146901316aa1db447a8abf91e6328463f8ca319161dec37c85c708f1294e146854f14a62afc19d878907763de414a80fd167e16340ea84010f4a015434f926b15892afe2a785ff051a294c3dc8abf07960edc1dc876306560d0414a82b505fe25a45704d4b848a4c2a570c7691f0a352c55d8acb15ae2b3456a877d15c1352e1e2824526163c3c93d86f91a952afe2a7828d14a61ee455f4d9f8b9e420a597c5df22312afe3b48f8525422afc5a08c8f179e171c3be9082957f3e143b4863d0df21edc49b893911da486c14a83bb0ec60cac55f8abb15962b343be84e911f12afe3b483c5048a23dc35f8bc694a7404c3dc8f4514a60cec3c48d611ef20f2c59f858d16b210043d2869f268a234c7b98d9f0df21eda529d0131e8a1ee452983cb076e0cac55f876916a22d645948b5b169e2b8631e8bef09d24ba2529d0131e8a1ee45298b58957f1dec3be8b2e94a718f43b48b5116522d6c5a7877d202a1be4274893711da242c55f921a92d303f43cec58d0a490a360a389690a9e0a3419d833516aa294c3ce4969851a0cec92e896914a70f2c1dc8ff505ee022c047822b23a2074a4b4d25d0ed2153c146875d06760d0c09e85ff0f7225a47c292a115c2294c3d286f90d861c547b28eaf02a625f24b4d25d051a1d8c19d87b90b261b84941808f01120c9402689689353177c2f189a8a5433e146428ad719221dec1e293a4a5075274045804d25060ee417b8968a5070be44b44f858bbe3e1292ec28d23bf0cd45a451d1a25a25a61448ae08f3f07444f3808f03e63fd23cecb550eda23d464588f30b8e4742146c987077608e43dc91df2a2216d44548785055a022419280110a9e17fc3cf8fcd009a25a43ce828d15c147f6a6b921a8f3f1ee48ef879f1151477e2a783b71b36261c00c80150a021d6c28f91fd07aa477a8fec9870032153c2da80890122137c236848892d31c544b48f4516b247f47b2521b8c7a1b6a8efc13b06f54746a1c8c7e91eb0f1456848ef848a0b4492e93048a9f06742a788ef0f0e4ac427b85fd0bf6170c45493f508ce0cd419d834300260fbca4e92811ade022c08980750b0e074c0b1c1630ac123be0ce92870eb61d8c27f89870776004494089cb13ee181c2da808d00ea0dec9b281d28a9f06742a78787256213dc2fe85c308ae22a419d8b1f00d6527492492a103a522a696a89868a9f06740a391df0ec613c427e89870022108c2a789f723a2181a2a7c19d23be1d8c4c3801109e213fc2a7901313ea0edc1e583bb052a138c0a385c10886015c9b58453267e07440e980e100aa314c47788a9255615a466c48ef833a1704070844323c223bc45388f50b9e30ec28948f5a3c223d4421921b1eba510c56e48a9a556173c28988a92506228a955d5131ab1) (q (ReplayFast.packedGroup 6 0x13a44938d8f117e0f2c52c85ac80af015c626491f915a3dcc27485e90a761ed408c939e90af13c40ce8857102b22a43c78814903f1724566428d881e14a2103c8b30a75015e14680570b8e247c103856f0af615d440f85df15d22c1c4b1900515fd2ba63b88769048a0f148418909124e0f2c46b88bf076e060c2d687510f32198240fc28d040e15d42bd891f00ae171c1b1881f12ba4014564481f8ade2b7a30dc7550b590d8e3b483628b53038459b4207923e015c14680c70b52186c2ef85c716820e141039081179e0f2c90f461b8ed22d042ef85c72102249c64183cb117e296485945a9923e015c14680c70b522ba40a1844708fa52a2223c5c70bbe53dc3b481af078a23dc5fe8da321024c74465844703be186c054820f098e228440f4ae98b8e177c5748207a10226cc1e582068b532b1431e85df0b8e1da41e2838510d22ff484086a30b520f2c6408b1517892ba61e28c36959b1be45f749f5852a23b490d46c584822ba22ced44f12cd0d8e3cc8868841b24dc49c890b11620d8a02bc59d00ae1e3c10684ef11520674625420d80ae16741468fcd041a2d443c783912042260a106c93d033a13dc95883b7130e170c2fe85fb07a6004400c948108cd015e02b88571895015e1468771041a167402b8acd0d8a0f143b489091fe6249c4558c6d191e31ec6ee863d09ca399a02bc28d1f9a24f40ce9287076e261c1dd84e30eb61d7c1e583d307aa004414a805715f22b242e789f495f315bc2ba8af893eb2b2456585e321464204902893880af015c433c5cf188d015e1e28245033a1dc43b48d4b121223dc841875311ae24dc2ed85e30cc21ecc2e086a30d561bd402b94ad0d3a360a106cfcd041a215c5a84329a52e2cc45f5420d8b3a3f345a8828d1f9a067494383b70eb61d7c1e983d5033a0eec14a898700220edc1e5893d0652219c2e78b71170a2dec4fa85e3012a083422986f50e0217048858b8290cf1da447b890f210224dc47885db171e4d548f04329969e0ca45a6459d851a3f34596828d1f9a16744334b2d859220560ce88152561219e1468fcd0592031c0ce85b513ee170402b87be8b3b215c164428d82b2167427788670b8e031c7e68769172e1e3c4548b5d1cee249c45f8b2d05192e5e0ac859d200a031c7e68b6b93662d723a7c5db2639167643385c70b3605640638fcd0ed22d7473b890912223ff42ef828d052a1d3c0c18b971eee091427187510b391d3e3b488f7126e0edc1e58d8f0f6a2c243a78d4a966f1004295498d818e2d72433c159018e263459b84ef0f1e219c4544b3782b2031c42b8c92931b031c4338159018e16d44fb94411925219e0ce8c92902b17f42da46db8276321c9cf898c8b6340146c442078f1e50f20cfc3cb287905660a380c7194a05640638c9c82b3031c56c819f018e30bc7e6815906560cec65785cf19261da45d189111ffa41fc0c184e70c7a3e245fe82070efa1b5c6a58b3682b3031c65780c7185e173c7e6819f0b62031c6178fcd033e2e8c3b485cf12223ff491e80c7185e3f340cf893d02b2261a2d8cba3192616c463441598c7a1da42e78ba3122223ac1dd82950db61bd447b8937076e0f2c8518239002235c44fa881507aa41640ac85df21061dbc3a78d4b28ba219c5b541599b3a05646ba4867886e1a7240ac3bb052a0edc3b485cf17461eb442185b5192607cc27385df03a6205402a9443166d067e0638c2f0b9e3f343b4819d02c60edc1dd819f07960a5455c8b251cee51e447b8443126e170c85184f71611058e0ce87630eba0cec1a19287241e170c2fd85fd293a022c433889708ce4fd4009928100ea074c0b88162833f031c657819d0776261c11c8011052a0edc17e83cb018e1da461785cf1f9a2e8c48488a7033e272c94085db13ee0384106949d24d21bd43808c61080a420c3a6851698c31da45bc8d1b1a6a21a43c7869f0d29067e0638fcd127a06741db83bb052a261c008823907961da44fa819f07aa4164229935d0b8651542ed8fbf096e08349e1870116d636141e29438833f067406385b513ee17040cf87be985f031c63c4c03a9522ad25f7c6ab05890b268f18b50858b1da416288f7122248bc48088eb0e5a0afc90d42c58592240446a88ed260a0b1490d4b9f985e486a580c0ab0e4e0ba48424ae98d5e2afa570d3bb0f352b569b38490957f1e6c7c19304957b0c9405880bb03a52aa62028cc094ab101465c4a53a63223fa4c6c77b09d217a495287b4818f031c626493d802a2e7a45dc06b03ad225e0ce845724922c7a433c22b1ce9215e2789286902b23dc49b877d202a3e241e594e48e0b1bec785461f8b02489a2f2d26d0f69153e37c86ad0f62151683d9304865349bca0c9268841b486c81c87b6818f051c10680c70f72328a063c20d018e153c0a38ca118c21c1464542978b0e1e92106c0c7041a0a5c3b485450652368c6294545841a3f342f283c50a8917963dc8b5a8b53171c4888ffd11ee24dc3bd90a3216616a41e5818329c916c6222881486531ee463342978a9e08343dc8c90841b031c2a78fcd04190a362ef85c7076a0eec1e5818321061d347bb420da65a0a5c625828d0bbe1e1c3908769041a31945ac85e5078a091447b861f1196186c2b3815f131640149c4949518e90a5e99687691f0a0a5c146820d18a50a5e14b8acc841b) (ReplayFast.packedGroup 6 0x14a2268c0570b1616245b5415986520d540ac805704720d542c5857f127a0edc0ca813b06ea2cb2194c35500ae16244c6858b06520cec5b5432980ae0d542c48239076e15fc07a858b032a04ec4c6837516d508e64c6823906aa015c2c4833b165108e61e5835500ae16244c68ba30afe1da431786250c66510459683d50472060c28e81d70a8a2dec5ae8b97171e14a42008035255e0ca446c8c930b5613442d1890e972f015c0eb8545288215fc49e83d50472060c2c4858b170b1d6c36d45ab8ed2324c2d58cc28a8b015c1e983d50afe429c03280950a8a0ca42948715081e121421e84bc8a8b0f4c02b858928820f2c28d848908863f8490393c309a2342228ec18300ae0d542c48625288226345d1857f0ed2041c28e8b85065215145bdcda11b122dec69b4545927a0d5402b8589131a2e8c2c5857f16ba2e3c36d876f19624acc2a29262971f1da4553824516122c3c5bdc5cb018d08e61e580570b12261c1dd81d104720a5428e876516621dbc5bd8d08970b147429081cb26652dee8fe86f90e02370a596c35500ae16244c68b298b162daa57fc0fd16d52b8677b8f030dae3c2a555c03525c210840459338954f2bdc1228b7893970fb421e41598ec605624c6cf5b06a9247e3bd891e8db731a464985cb0db5225e27384e51ae521a61228771157d215e2728aaa86ab23d41aa833506761b4402b87bd10ae0d5419d833506561d8c47a879310d2483c2ed88ef131a225a477d4f716b521a660187690592172427388ef10d21aaca5848ef8c7a1da45ad8b290d561ddc570485791ea0d5419a833b037d1b467a98b5886ab0d543de805686ab23d41ac86d106aa1da45ad8c7713ea32b456b83c50b92139c3b8863d154d0d5636888f506b20d522fdd28524350d56355876913ea17ec2e484e716f61aac3b48acd156a1dc4988930f157e0d5497545fb98ea2b242fd8afe8da30d6447a819d076e0eec42b83cb052a01544778b2d0baa1b440ce83bb130e0ab41db8b5b18ce11a41c283d517a11b4602b88f506b2067448283b707960eec42b8987055a2af43c9893d0d564c3c81389150dea3dcc80d85db28aa272c229848323ea39d431b81d102e60a247e286d10d2e506a5c1c3cb29e12cb6596876916b62b5c1e28f7f28852cb63558769165a2dee5ac8b41262123be57f87ab11dd2cb635594f091df2d3463b8c7515921aac4774aff98ee31d43558f8e93eb323c64886f90d56409c98783cb122e27d41da4ac189ca31ea521c6f9255a4c3a2fdcc6d18ee17ec35587710df24c3c55f872d057e3ffa4dbc4051985225e02b833b0ec6067490785c30bea17cc316846703a65274009808b00e90d0e19a83430ec606742e188971ce9263619d8763033a170c44b89b2920b17c495848f58d7e315a45fc8d5293522c631b85f71486123242bc93d00ae261c0e981d5002251ca429c19513ed205648289108f3f1dec10387b08e9f172406346bf8f76015a2fdc6f91bae167c6a645eb8ef617a427492a50f6116c604686088a7724dc3d9446980ae06747f8809508a617cca2a420d880a32da0cfc6a10dee0b120a3c4d3099a0252063c5e9117d015e0a38057018e32520b1c8f70bd5031e0638057028e083402b814708d2058c2e3853b00ae051c2d88d4482c711a40638057028e058c802819f088f536c5aa419fa3e6058e23480c700ae051c2d8844702c61e3c3b38ad116aa322c1e287710bbe067c84145b1833a13dc40a4469818e015c0a385b10bf6171c234853b90ae322a234c5cf00ae051c2348d451a7e067494387710bc60edc271875b07961ed449c88b10a7604641bd45fb8bf6215c063876700ae051c35f91f30bf7031c02b81470bf61d9c22386bf96aa23d463f8c8b1f0a22fa2fdc19d0b620edc1ea83d307964a1c27183bb028e015c06384690ece3f345aa88f5124e35b4455851301c20744a2682050e9e51522d8c14700ae031c7e6816288d33dec2b78d3e888f31c45608c8a841b0cec19a8163987a2d52063c057018e051c6524159a1ee14a202bc79f02b2015c19d80c717910566063816302b208344db8d08841b015c0b1820d088e0cec7a94447841a05640b1805706760cac3b18769018e301459283c50efa111c6d085c70bbe420c4f2890906ce0e0c3a888b1137214ec2d8444782c6031c59283c5048a056402b833b06860d043b18769033a4a1c90785c30bf62bfc070810710a6006c2e884571a6d05661068057067605640b18f52841b015c0b1833516b106d623481b482c7015c35f833b0f3e52a43cf8057041a058c35f833b066a1da422382c88f3f477c02b4163866a1e7c0b144478b8e111a106c6bf00ae0cec19a8b2d16f6263402b833506761afc5968f451f4618f41958769018e0b247f48b4f165213a4485820d115e524480a49e58ed227925bdc5c70591263659686bf00ae0cec19a82c929521da4223c86907221e6422345af8db24d442d746bf82b21afc80280570676031c4d9898c8f3f401419d834306821d8ca20819d0b8617f43cf949d020e022c00d822b08ae2cde03a81d28d7f031c56c80c7131a39dc0ac863d00ae0cac3b18769048a1afc48485c719262cb602b8763250d2bfe29481d5090a518a4c6c057066a26322d5c5cb0b552be63af84f31a412ba63c5876514b31934a014963927a0edc0ca934e917f)))) (q (q (ReplayFast.packedGroup 6 0x2b86045808907b92b365a3829917692af63c7881095574c343354aa7866e0ce400d49dd8826277252bc33d14ad2a1e2de81ac842f085c3764a57867e006a528c4ad09b528ee38f87428af728ec4c9857b199128ee2bc8575132d27de0e481cb030127760848994935327744d4874293eb306c1e68bd2935b178c6ba49ab94ae334a4d4d1850575085600d8215135212f210ac01b012a08540c981d0935317fc0cd85c2932b4cc41ae898d866e006a266c4cd16a5258e17f82bb0e6227720bcc5ab02f1256e3c784fb067e1d9249ecbb916c124167b7801b01ea149247ac13324a6158c27c843a8f23177c3c848ef80de1232458c13306e922a607d835e90db4cd43c788698ec60dda429cc57106f311c2ba8c4c903f3d145b247b1935226b42f489aa8f031e046d7474f9f0a3132382c5b516911b6e5ae8a87071a263a368cd3b19911afe0cb85c28c5b1e24316462f811a0244115462d867e0dda2fdc21b14a116d61c78a72842f191433586450de212d416c8735042d15061c8854089a30e3c54244cda88a3272234c235106d0ee62e58d8e875313fc2df43638bf204dc2b2421785ba19ac16c806305f653547d341958c8a0aac3768195033a51441dc8301040246020cac21703290d0e4368cb6842f0aaca3441958c8a0aac37686f1096a2d0c232418da41e515427e8466818f0f1484b409f80ae1ef4629818d013e23d40638ac50676071c3b88b49048a4c144698f7311d6315437c85fb24c5031e19d91f2813f314c0c680c7013e23d45628567032a0d0c10b85790ace065480c899f0af216d21a1c78f075231dc3558b4d048a1dc498288d3287a3dcc1e59262855b1eec62b40c7813e159c0c6819506761da41d480c70a3a1afc1aa82ac818f027c0c683a90ace06540638343290e2b221a1c4690ad60d0c2e48363169d11a6636863d169a31dc63582450ee21aac37c85e90cc241ec3d840c7831a027c35f856707520cec5d18c79032a324c2e480c6832b0cec02b819d032a3fc41dd83b7099a52da156cd691b421d3c6c44195833a0eec4c38195055a11a21d4c33b06b108e631b82390919063602b87bd031908e684384511f85063604f88f5031a3d6c02b856709a2159c11c859c831b23d43168c030c5a23d404f86d10ace015c1d4821d031a06fc10bc217159a168e2e48c4a842f2db43178cea831b015c0ce81d3031a085a1d4c5a307522d82317c5c906c518b619a88f5013e499c314cc470af225f22dac81f130516ae2d58c470af226522d5c56b188d168e3c9857914750d56a3d8cce868715ac66a40c78ed2031c670421780ae06740ca85b50ec6483c3168342832b015c4fb82170c6d0636314848328a905e666989a10ada312204fc355013e06543b1833b02f2149407e818c8a8b15848c6855a865331245df811d12f9065602b87bd013e26341aa876902f206542d18545065216ac295930f0802245c46a934527521474647905f15e916ae07e8d63065216ac07e839113ea25fc4ad85cb159915162d1809f06aa05e42a281950c5e1b6c91385250a561d6c200930f122e245446a934527522c1c48f8c8e8db70d542d1809f032a1b6c1aa80fd032a358c04f46db81fa0e44434895a8b5703f48fc45a3838e027a2a2c19502f2027c1aa805709a30ea411cd00501fa08742d5928f03a106560bc809f131a0d543b48239032a0ca4268851d17662e645bb86ab0b964c42268c63d09a214ac5ad84010d56504a268c63d127a03f408384d109de1e3c2918401280a504c35186ab175d13465ad86ab261e245c46a93450802148c3ad8b8312c506565ac863d278a065427785230802504a11cc98d16b205e404f898d06aa4f14987891711aa4d14200852b01fa16720e3c6ab18a906563178b5111de17a45a7418d931a0ea42ce4179813e1e4c1aa80570b16263429e409f80ae1ef404f4159833a170a04fc159131a0d5402b86bf1746151419d893d013e4c2427789050f1e4d2c08385231152432c8f88655032a071c0e5871525b20ed41e9817908d606345928bb51b8a37041228704831b1da457085a3154e09145878e65164d05e60a388b0813f151419d898d0d7e2e8c1aa876902f20ca45bd83550a8a0cec0bc83290d7e26345d181590ed2168c11c809f0a56100495788d9121e324c2e58c68813f263435f81790a8a0cec1aa83290ed22e8c2d18239127a056402b80fd020e027c0c68183032a134436d85230f1a100495788d31ee623ac6b88caa87b71d6c291418d86760edc0e983d5249a01d42d88636813f015c19d893d035e0e6c31a862d039a071c9b283b71d763a447848f051c8e0f4c0f1818d0932027c55e8ef320ae4f4477d432980ae13c40ce898700320ca20bcc6bf195e0d542a2833b0c5e1afc0ac805710a603f410e85250a5607440eb84e3082e121c0ca80650c6e176c30483db0976024c9e183250d9605e4145804e82f305e408c8ce128d61e7a28fc51f1199214e4c686bf0a7918be02b819d28820edc1dd8ff110a617cc94e45a3976e2e747328b788a8b0d544c681590d7e15148028b6a8a8b15142d1928f16d616ae07e817a8b472bfc0e8454580ae08745b5451d96822d620acc0570f7a0562268c33b17090ca6a20925b0b8508e65d18b8e82b30d5402b858b0afe263411c832902b218cc0eb84d10676258c1da875b1556) (q (ReplayFast.packedGroup 6 0x6c078835aa1d3193421a8698a16713942b594f30a2542b63b491e70e96484a855c8130ce219ac1ae83f3006e03c400d50a78ec61d742af50978df222fc9824e7987960dda5c4cb891cf1421e23185bca0f7532483d9464a0ff173482fc3c311ed40be0558499205d3dee4788f7aa0b3538c36c504d8ed242b281cc2e5286540ce05590fca03b1eec9cd501588e24fba809c3692341404605c820122013ffe24e83e908513fd606a93dc9fe707ac8a64a518172188c5284b8d8dce2e327f8c6450dd93fb605180409fd3192c8f64fa3894a08c44974f8f8ba2511a7c5c32f077e0e9a74cc36706ca3a627c1c5d70a313dfe3b0875906f51f0601087c122553dee90d829505b13de645293a09ecb1de49394f5f85d24dc27adc36920653d4e037848e93af275ca774825a8de20927a2c3fb27013cbe29990aa9e4b1da498e4f0f84fa4e52782c2fb237924ae172892a9def0d94a054ecb85ce1fac4268e48925f19f449793829b3b008c01f4bc9905e1f5c01e800304ad2ee60a490e91fa2241c004800123992e3e3b488f6957b172c48448cd806e107a407c33906b51e7e05e909a8f23162c29246698b9a139c0738513101e40721c5c2fb25750d561aa85f12a12333a18fc5df2029085604780910e3504a61c586c715560e2c10a812905a701bca7c41298f7a04a429e41bf826a15845e7855e825b295c55e4129842a0e2c3638129082a3d7a094c38b042a16743638813037e19a43af87610c8e04a41c586c7037e19a432387610ebe0c7c4098f0f057208542ce801b01de2f2416980df025604b42ff859107b22dac7c28f251d963d241d08c0685a703bc1c586c70cd2191c466859d032603540e482d30b2205ea169c6470eb21d7c1698d9d0912133c7cc8605177106fe1c582150b3a1b1c4098411171e1d7c3b081bf0253006c07783a90336037c2e1812d0252114c30341bf971e190c3b0875f042a1044200831f07161b1c787893b01de2f240df80df023204ac0968b6b1f0a1e7a0dfc7590ec203541bd8183037e2d02164c353159906fe0df8b6b0f220b226cecfe11f8615925e4c0ef0eb21d843af8567101a04b4764819301bd2e56095837a971f0e2c4d4c6c70cd5258e09992530ec648d23d4c75b0eba037a2cec41903890c7e1c58da300ad08561c586c71026085418d94770ce219ac16f87610eb2191c322803500c61ef48cf8b8312c626a210ac7bd07161b1c5e4862f0e82204c7878b8f07161b1c5e48f0f10261d0431782150c86015c00d890501ea159c94080d501b60c7c2ce85971e0a2b8491a431f80ae401418f82050f5229ae3c68d208f53315c5b58f8510ca1d9c9b0931c863f075c0bb80ad815a01d210ac38b0d8e2f2478788130e8218bc3d48f6f0036241407a8567063e401421e831f00ae085477b81d7040a29ac5d18d9c94d721945354b7396e62e52535d3610ece23dc4658a6b189918be32384130cd10c7e317831f1e09085618f831704293c3e1c58da38d8e47aa6cecd9d15b131766d18c5d0baa31b25e4c38b0d8e3c3c4d94b6b97922d4a4d9c6710cd6191c20f459d96d626cc2ce47a9971e1ea2787c38b0d8e0714018828e8f3f311c624879f1e1731443808c528c5f3bdc0eb862f01163c123a0c41b03891cde3b0875906f108563a0873704293c1603a928103ae3c0e0f7822a9def01d49268d6c9de704bc1ee4ebb8baa23da757c17305213a4610083dc9cef376c2e78cb98baa32e273ac78d0d312e0e58f8b829ccb13c427a81ac97073dbc5c1479f89ca1e7a51dc1ef035918be317904d1475364e19f81ac935b52244d68d92971f2e3c00d42a38c920a8a69cc01b033234e2729c33b08f92c0e3c78b029c8f03bc8884bff85ba0b7c18a82ba94d73e1430e43938bc6413a1c5cc570b6a46542da88a9072629ac1c5895287270e4c5ff4ddda3f62d426ebc6a918a136ee623856b189136be2f892649b4717242e58c589b3b32bc5ae8cab183631a464982990eda1c0422285cb247535d607e932893bb04246bf841b13b934b620984f30a511c2638486ec90231e2c4084d159a5a355c2e88d149a5b173c2ea8d2c9ae703e401c4d6da6f21d0a6b4c03706bd358610083b6977319245dc4d4d9e12394c1658f2e9a97295c69a4d459592173c5674d3f8c8e34ee20886688753066c1d44d3785ee0ada69ac4f726910c8604983209a670bdc17d86ec9a370bdc1594d0f8112343a68cc1f70275322e5df838b12f90c860468320990f07dc06a813898f707e40d64c6187de006a612cc250aea307a151c01100320a8a61ec2fd057530de36b829c985f0fec2324c05821214a4601c76306b52ff61bd837703fa04ea10bc645042d16c604485b097eb1bd43764bef857e2b124b3c6450cdd1b6e36d85418a82259c1c98a6497d73fec2e14bd386021c7a5e7c4b708752f160c981d103e2037a5dcc7590ebe2fd400d4bb58c8e19ba5d9c45709112d065a08ad8975f3e648cb8742971f13fc0cd8b8f172f2fa42e14b8f8b7e066c00d45fd8bfa2e160cb85be8b6b2d242da8c569707006c48280f50332037c0e8816b1b352dee5eb8bdd0aea2f9a5bbc78d14ae1d925a0cb4118f12d1e1f6801a96870fb45534b4197a6327460d92f1195d15ce68c8572965b2d3c1c78a7896534a645a64b0f86f62bfe06c876495eb1e3c0998a5706f5) (ReplayFast.packedGroup 6 0x4a0286bc7250cee09b4842c2e521921fac842822f046a231415e8e1d0e0e4a247f586d3075a261a7eec4b1253a387411a8fdd1feb0afc70c4e498bce132a44ac67303ea12dc3458e1b1c5e0b9413688950fba025471480b51ba23d6c7248e269eb712543f14e49896e07d444a8095016a374470d8fc50aaa2fa67ad8e12912b1a2c7178e1b04da19cc18082ff0e1e388470e906d212221247da8e290e523922449ce13254e438a36fc20503ba076c709847f9c2a075c7fa421f88de11fc71081e503d238547098ff5043e4fb223fc4b300f602040ec916717a60f7439086d30dce0e6c2638e1d234a226a160c2e90e4e02ac24b87ed21ae228443a84cb05821c1c187c67d1c350b062e883e907ca0fac05584971b8e11fc449889511d6243c36f82c1061d213e42782811ebd222e2e89080909f19d417487270156125c4248845109e41cc44588a1252210bc8e0903309960f8c1f485e30da611bc7138be91c5950e6174872704be02ac70d8e190cfa4e148488849062150d62568df18c46181a423c2631c310a7611a829d1c4a09a49c1429d846a0bcc70c8261057e095c87a867306c2495c71386d7053a416c4238df11c523e6400b9121223a385a6f8c7271be150ce96d8438a8631ebc71051bd9c324e748de54198e461c947148e1f05f2441a7e7c0b502d2014c026800f002644842aa8e2d0aa250647e78e23086e12ac2458475197950662aa8e2d0aa212c47e7c7af1c420dc495e8fcf0515504e33e83e5094a10c296dc555231f1ebc71646898936029413f8727231e0112342c6890d09429603181d6935714947e381168af715ec4d54ed18c321844768506792fe2d2c1c88c689d1f0f0419892da9d0f39cc1e08b389c6f2f2c1e68c128a93152429f876495772aec1e68ac29be302ac8334ddf9bbe37c40a78e869bbf05846ef4e33a16a42949b742c385860b1c15f8e36858738cc1618e8ea80f31e450780eb16b950162ac8764a80704dc3c7855e9ce70f141df8ac288eb500c73984751c51500e23b84711c4d434e05290d322154fd60ee853302494f4624b861909954f3e0998590a79b129c46853c5806604529ddc47122161b5c44d888d08954c1e01b8114a21711c488553038062013a004c8830f9600242144e999d324c821dac3bb03f20ed210cc2190c6d487e3b086e527f5036e06d81a49caf2994a6e8a7e907f1dec41f415782ae487c72b458f8b1e161c2ff42d18ba20b42289c4e50ad6144a759c6432605397e27380e70a25303e3b48c0e9cb31e243d24e3fa60e39620dbce3f1d6606dc72f4e41836e39029cfc75d28694e7670c865d1c454e6e34c876106ed4e5627b85c4a7130c6c360828aa70310549e69220a4ab176447b523585ba43b416f4ba9802e13f4526c5c3246a16f24a8cba926890b5616a82f912a20eea51cca390b9e2932621c491091a10042219254938b310c4e2537d88a617cc2de537185564f9c9b5c2dd26cf02c403953658792174c47b535d8d3a3f143755355880a4d129a8c36923f54d3e25a914aa69b08c413282588907120c05984a909b940fe81f865ea1f743ec0214487890e476297cc63b25f14d2666586ab19a140b605881d68b5f02ac816437f8f1a0dfa222c4450b9616ba99cc77d079a0f0c97953338c961bb2997c31905bd3dee1818f7aa63f150c7e2531b86560d6298cc4f10a4a4c362e194070b794c2e9219498a29f00448a75305882a148a096c12d00350e2e25d838aa603116ca2a52f7897612cc8e94d6183f635826b5c4f10676068c6b552ef89de4bb63c781330ac1081e3bd82070f694bae272877b2146178c2b482068817162c29540ad87ce112c9be840a805b00b4056521189de4842974d3090afe4b5601b8522a5a70f3419883a49c7704cc0be45bb8b760eea384c64b0e11361639a942a89c31a8437d877909c1359617f879e936b06ec0d88e3a8adb36144da856d1ac94aee178825aa563096c837942e90d31d6c43452af857a0e6c15949318cf20bc44984bcd982a0f345e652ad894a5162611c299183a11146114eb985fe0aea731c4ab087d39863b585d711ed390e33c867d1cfd38f671e81b70362390a71ece3d03763ae272dce5b1c35397672e81b31cc524be252892e9cb7396c0d98e60a557388c70d8e25254b1294118892f87ca24ba92ec02124b90a0e1418044a543008401f529986021c6a6f1c14b02b6057c6f1528784d62f22941c0c902414a0696c82b2a4f707e41d881a8a4e70fcc210526fa5b23faa936c1df1d05497613b803ca4b7206c10952498112024426e45a58952169291ec4430b7948160079204a4770cc41d3523583f60692917c1ff027d487e0aa820502ae4e72816c2e9205a3d7a902c017084120e67108e131c2a386c41c8e1ca3f707748fd51fd83ba052c8fdd0f9023d47e61718310a3e308c412b51ef8172137c89a84d923c712a42474b3d96ce2cf28f0d121001e427235dc6430d7619aa4f3c9e703e2074268cc0d51a313f7e0178fdea3bf00bc089422b816a08aa8e8c13f027a02248b551cd89620fd422051bd8cee4e1441988e90d653c3e33c8f0f085546863e5842b231b002c86450dd85f643747d34d498c8635228c2d12d05114536066813c97832f041c28b4aa25704cc0bf5119a1d22bd2885c495098d44062e9931ca1fb1d8433550f7954e))) (q (q (ReplayFast.packedGroup 6 0x43c470d48318ce6359470e8e1b26c609bc418489580fe020c24b84950932126c7128e271c5a38c48e6838b112a387a6f8c3711ba201fc04284930266050c1b08df11c52125c24a8e251c4e42fc82091cc9be30dc46e8807f010a124c099812f02864fcc71284a31be238b29f9c361217e398c820ce230ce6008c70d826f20810dc60b68370a1e304cc8788e2d289e00ec24984bf026604bc0a1836127e637c40c053f3a5464efa878c4a3289d24ae17282eb1c3e43c470e4371826605a49f98e29125638841b88373281e38942529011060238c2a07d1a91f254fce09993f2a7a704cc9e98181017238a49f9c497092a38949eecfc51c4d4f4e03f8083254602ec24b84950932126c70f8e251c4e38b47188895239924ae49580b9030124ae4958180a77f01fc0428493094a38c404a82ff05f6387470f823504d620c412a492b9c2e04cc095812f02860d8404184931c56149c712849d094612947138e2d1c62025417f82fb1c36387470f823504d224ac41681af27ba3852293cf932802398c0098527009e36ec7db8c56a4bb497470c462782ea189c0fa822aa71b09d470c522f83b207740ed8e131c2a05b42a380d502752496054820507d212549178e1f061e2494447889d20ee077c0f081dd03b638847168e131c2a03549c693d1217b38ac0b690bca71b125439087271c623efc94a86d3089e166c0eb94e8a45f12fc22191c9a372122c23982871512458670c82631c35249624a83e920e610ac33980a9061e472471681e10c2a234444c892522c21c84393808b011a1c7471851c9892a0fa4839842b1ffe14b484891c903be07740ed8e211c26385494783611c3619f413490f51c6238747df83b115c1472670c830f092a02a446888452122472413a8a72a3930c3c12f94391c3638c477b929f06223884339872122cd0c3e1728e1a84c3098411882e5092e02ac04684bb096a38b4713830f1c2e078430a88d120ee22648399160a363050c1095161892e13147ff84730a6e14bc9f1906f9c2605b4715430f892e0c3c4439073207641dc12a81eb03ce0d8470991c91c2940ce21586791c5d09de70f80ab04ee008402087d110fe414c70d82e5046250ec12a8e3106c212ec25a8e2d1c4e4b147ff81eb03ce14b4709928f1c2940560a08e12a023128c8088e2c9f73159c8bb8e2300623ffc2148e2707c64f4a66cce1b016a519c9818e2b1c460b941348e1906d2054c1189429281e20cc4449176844b1bd466c82251c26405470f8fb90286386c17484a5288619f41b4825b105e20cc7e88889277e048a80accd9094a46e47119177110a221c7e8903b202a050c70d82f30cfa0da412e80070245405614393f29f7302d49f18e2319b23864736ce6d1c353eae36992931c3939b613094130cfa221c81d9384844b38c466c80b502d24f8c71182251c523e5c70c8053001e0a1c8908e1f1c3639b41b0941320de50a2112c169044a4e4c70f4f0f9c36211c95542259c62129466c80b502d24f8c71183e5085241cc44e84bf03e2516439380ab206638ac26584750c1618441128e2d27da075266cc52d1e1e33647094f0f8a6614dc7878e2b1c5a05d49c984ad1c3e51647144cd9816a07c40b4813b001e3e5c0258e2928720a1c70f430f87d212747ff842b11ce0c3c71848e78a5a239c7878e1303e23362787c52d0a6614dc7158e2d02ea44c43138fb92482164a66cc0b502d204ec68c813f012a003c70a836105f60c0417f8f970096387c7108e1d1c3638a412f80ab046a46c2473c52d012212ec716852f0a6e38ac70981750276003c116487b816a444c04a8e1303ea530238bc0a5008115f62b68e2b2262388c1f284971c324e740158f0f1c3515b605a856d1c460f947d58e1f1c3215f4718872304fa1aca2bed39d1c32388c1f284270ace1a7c24b82fb071638b42978429110221ec80a93ef1c4e11bc25a9359222619b42b18cd88adb00c438b800b0ada15f4a2e80b5092e10bc29685330a5e384c7168169213a34641c58fbf04be385470f8e2103ca386c055938c8adb159c34f8497084e38c433a879911ce10bc29685330a5e384c71681f102d248bc09d8e5901b2149434b856c91cf1c8c33a88e68e2f1c5c718867525221c8c473c88711ce46cc45ac27d1c311c5e24b94630afb02d424b8885110e41cc7e8903b113a15f438b8e1f28e251ba38bc0b505f60e2c95e8095222638b471081ef1c2603141b38ff28afb221c81d8885116a02d424b8093097638b429786110f3215f40a181530096384c70c825f1c3619e477b823122c238841b08716a8df02ac39484ca9f57213c7188729015651bc25d84b51c5a389c297910b1f563ffaa37c84f1c621ca405a80ab092e51bc44390732076227426594718c2238b40fa809505c20bfc70e8e1b046a19e41368256a8df0f9424b94638856517633c8e1aa8b350e4a33430d857e098418646b38cea4e7494894b90d6551461428042a89f3f14712544d87ce4c0c71154478fda4324448800b089d511646890c90fa2000c9f8544384c23862a20c8491ebd50ee05582f304d64ab22d2c4810b49435e05381e121ad23ee13082bf11f5470605c8fbea023125c8088e28a1c7438c70e906d106621d438386d30dae389c8d2c5b91fc1438e25b820105fa4a741d880b501ba385c0ee8e130aaa470c9478373214a) (ReplayFast.packedGroup 6 0x8961738e25044a17847188e210536387c14391b905f6519c7118e2b1c360d9426491e11c2614cc0f483eb0ffe2224a1791770926503a264c37503e205a484e800f071621b409d42e785ce386a1ccc013009d0b9e05a8e190992388417888e704be0a1c70f83651dee20bc8488fd110ba21241738e3106164fe470e801307ea0afc026822d061205a4715945d0732384a173ce1911ce097c2648e211dee4244424882f10ba3f441438e1f06ca3d7c7148a611c260b9c1cc8e2a94c33864473825f0992388477b909110920a1c70f8f5f1c5212ac0f8816925b645ba1ccce210232054c0f48375073204942988f690c5638b2473c4c91c4202d40298169108e384c1ba836d14d90a6e1128e311c360a6c47384a3092e38b471487331f69239e05a93031c46386c1128e31061e239c8bb8cd9110e384c81d8bec8bc308947188e1b14c20a1c70c8e1f0bc212bc1308e2894c3089471883012022239c70d80b52606388c8bb88872076298470f82e519b2384c5f6d1e106c20e72530c301217521be17c81f3016e21bc8c3814302d2384c2648e2f04e245ac95e84b7097238b471881eb0a620bcc43dd15f0249132626485e090df0be40f980b704be0a1c70c8e2f046245ac12c92bd220e20cc25c8e2911d238c4127c723236508ae0ba913127264f1c1278e2103e618cc115424fa26205d49c98e2f273a386413e8e2302320f2c4378e25049e08b429680131f8a3e4c1ba848b08ea2fb2437c175272638bc8988e2309460f944988e1a849f4e4c7178e1904fa093c3fe903b10f5167e92b8e268aa710ec1f68e2285cf07a4173859f1ba2028c2a9459f816a05d4313804d00a638b4009859e849f07a49b7812526be38540a1814b029e030c0008e171ba2189c89880b51c5a014c70c825f049e21bc848887ba816386a127c14f1ba2052c70b80b50286014c12f804d0026004470c81ef03d204641e5859f1c3e0a1c70d83751c5e0bc49ce824f068e0f443d7839b1c6206b41a291971a2e13dc347459f86061ebc71893f905150fae299815302490c2e25c80b5267e0bfc710809522260bc40fa81ef1c2638b470a836d018a0c2c3fe903b073b50a470c430ba6de449c2968e2b045a004c68b429b9c32097c77b9091109220cc444882f11863f44415905b050e387c1b282f104620894718829b1c3a0bfc185809103de07c443d94711c290c2e17f80b51aca38a413080948537089471880b51c321a7c6e382bf25260a6c18583090da60e74390807b00fe02ac4738e29095e137c7da871525fa1cac3058e2d0ce624042f7843111da167c1f586d88bc302d40f985e11c4a089471883010129178605a933f1c3a38642f082871c3e0bac118825f03e6448412a882b20b64a4c369882f1186450c71886d71c4e495c7e283f51fc2025436186bd06aa29848988031248a108a530cfc51fc213dc2cd852d24ae19cc1fa8e311f9e4f2c70992a11c2a4694716855d03d605d42cc860b0bdd178605a933f1c3a386495e82631c3e0b5c15f8a608993386c2588e27095638a425b8493016a07cc8a18e310992387c8dc8287108e5162264c2f31c3208c47138e2d1c5209a405587272922388c239912104aa20ac4199091111a228483b93fd0bc21322a48ce19046202d49f181692242384c12a903b26d945ae33c86771c4a450c718512186c202d470d83691c2644840b4916aa9130e840c854339c62126c055867305c2024c29694331c26386ca43c1e906da41dc8469091000e0972186c72701560b8417e8e1b1c3a510c70c906d1fb60c32a19c43528654a7e94f8e18a9030b8417c8e1b1c4208d41b692a184ba1fec9b743559c62022c24d84a5094e12847148e251c5a389c2a18e2b2666150c7f092270be23ecc3dc870306aa34220a8c6730a5a386c11a8e2b1c26054471083010f1607ac71688fb0ebe153434e48fb9c2607ac71681e31c2a19cc29682351c56054471082f91c3e0c04718878b0ac24a848d28e270dae23ec70c415185c2022c0f4836d04ba20bc7e8812502a2050c0268dd0a5430a543899332a3e319cc17080311ba2386495380a525421f448298e1b04ca47c2a3dc7210e4e137c7144aff81ae2bfa119c23305d6099412b5479817e38a424a84970932126c7138e251c5a38c41fa85551a2d51d609c8e12a02b14b429b9014a8e34dbc70952018aaa38b27d4c4991f51454610086e72007170c3044553a08a386a06ec3b101ba12dc100929d22a2389c7e285b92402154c0d686e9200545461d884b704024a7404b82fd092a1fb444894711c5645442a18e2308e610e41f3844b003251ce36982baa8e3025c24a80871036053430c8212a8bb389c71480ab1c3e46e41439459891611cc54454378a5a0bcca2794371c31513e4178fd106d20492a1cd1d7281f19cc33c871d0e6a38ba9e9c0b701294efe71693bf0a5e38ac0b58e1703c220c40a180971c3609bc02287d7103623440f08097011a02244958e290c2a084a9dfc13318914de613d8e18a1e302fc71480bb1c2e025c04680891c4611cc6ce87d10fb621dc45093fd098a166c30586150c0238b2820c1df05ce23426f8ce1f0286025c92e48958dce4de2418c12f02860d841b88dd11be24f4c4188e25277e386a418c133092610fc09983711be2060444a8e291ba201fc097814306c220c471884a11c4e)) (q (ReplayFast.packedGroup 6 0x40ec1378e1b06da502c70c40079c3609cc00380a11c2e07c40f781f31c263854710836d0d6e239c8d18fd100061f5c0214d0f8e72137a449d0430089001e35b80068d3707cc0fe8e170292384a003ce1b04e61a6c71680071126241e8618e189127386c3e887d50fea4b0c71081fd03f2384c8ad8e148f3f4b6415d40079c3609cc4498e3100fe1a6c71684a31c4a001c3e8849f1c4e0fd402280410f3e00740118e231f8a12048728d0e8d37386c0ec81ff040207d4709869b1c41224e03f80851c36076425386271c5a07fc10088931c4120061b68e20800f414c40087f5010a386c719867320da095c12d8e1d045e001c7248e1306da38840f982011c2e38b4483849f0a5a4f72724c1d90122023c0fb81ff1c2a38b424f8e2707ea1b9c15d846d0736460a719c7f500fe386c0ec8e331c42359471681ff03ea384c34dc69b1c2d38ce0f981fd03f2080470b8e13018a38b4483849f0a5a47347134d65893e167a66cc0910112137a051c0a701462fb670b80ab1ba129b639084de94c307fc0fd8e13018a46fa498c1d903fa07e41008e13018a4f5471642e385c60afc88e429ba73a0a6a473c1f103de384c82a8e148c2f07cc0fe81f91c2e185c709486f829e3742436c14b1c2d20e6835880780423862115c22b1c311ffe048808927c2013a3f4c1f102be385a3cfce2b254e05740f88e168d6f056c70b81f10d67053c70946a59c2607c40ad8e168c4f129425384a11c4a38b498f8e2686cf0d9c7104617900e38522f0d0bf1c4515f604a929d05c20be470e8e1b1c3e08d48b58257014620cc43a91630dae3f74713456d85e609cc24984b7095612c47168e291c4e02947248f5a899319d487d842e881b013c6e843eb897211021ccc0bb22250c2e71183e50d65083e0558e170152052c18586730cfa19e47188e2f124a389c1cc80b71c3e0b941079428873312d41808fbf012a38b40fc85371c2a44dc6ea8e1d05ca361470f430b84620964107c20f105d0b9e11893832852096471882e105ca12bca078e1e845702ac70b81dd045638a424b80a9049e386a107c0ab1c2e02a40a581dd1b8e3f4440d885d20aa084c10783950c2e0f1c77c424f86ce08c413182f1207908ae1b380ab1c2e052c0ee8e1b0462098c1788255234620bc70a8fd1024a14b429b8e2d03f650d2112c6a518a1054e315860682a30e647cc40ab844a38bc70d824f04be0b9c0558e2b2262189c71681511c4a0c2c1168e1d0026007470c939d046a465c68b86730a9641b4709882b1046093415f8e1f06d208aa0a8c0ab1c56189c71691311c460b9c127825f1c360894717867907ca128c2158887207641b470e82ff02a2384c0f8879f0afa38a20a8ce1b049e097c1128e2f0cf202ac71591311c460f943138e2d094610ac443903b110a3f441b48259000e3fca055c2e7049e097c70d82251c5e02d40a88e23015638a425781531c4a0f941f58e1d267e0bfc71087dd222638b470984a306da24c21f5ce1b044a38bc0a98e250cf20b9c0558e2902a2388c127825f016a1034047830105f6388470f83eb099241b47098833111250bc296813f1a320d844168e1489930db487a8833111214cca17440d9c3608d41758295095e1e7c3ee9113081902ae173824f04be386c1128e2f016a15b471284b90616387417582350156025488981f5081b07cc0f78e131c5a388470a88390a620db495086d30ce61c7a055c2e7049e097c70d82251c5e0c0417d8e211c3e02ac394836526e63f6c87a415385ce12e41278225016a054c709911302d30bec145415385ce08947178151016a05a4026939d0026465c9e38153133105a670d82e70616387425c824f04be050c1f58e1f22720bec70a81ef27a505462b382e7049e386c1128e2f081a05a470983690f320544714856d1c4a0c2c1f68e1d232e345c1f58fb71c3e2f9c43788b082a30894717840d0f32386c0b48e1306d20b9c05a84af203a054471286790a6634145f38ce1273e11f20a8c2e7081a05a4709824f028600c42b3825f1c360c2c7d094011c3a19cc29683eb20da513c70f81d902a2441a173c2251c5e0b9c8988e2b081a1e6470d81691c260da41278143006238c433b825f1c3208c49c2883311d23cbc35b86b51c4a1c84391865707da38a42118f9326123e7a206c0310fd10b9e71882e7044a38bc70d824f04be46f2173ce23044a38bc70d8677049e097c39087231c5238649ce938510662224474829b1c56189c3188e2d1f3e129c71283e528c50a6e3cc86b4849f386c05a829b1c62014c1128e2f0cee0bcc0ba81691c56384c138879906d2096c41988e905ce3e741278e2885cf19dc9ce86b48537386c05a829b1c3e519c71582e71c4a0c2c70e805307d708d417282251c5e09b40a181691c260da412a882f10ba24b2173c2251c5e09b4a338e2b05ca15b433c8e291f3a388c17381691c2614cc1b492b085cf0894717826d28ce38ac2b68e291f3a388c1f2867905ca02d4025801d1c324e74118840c853702d414d817500a50a6e70d829b06c238ac1128e2f071638b417d80b5064e3fe439c82bd1c5215f471284b906164af49e991131c3a38840f78e13046a38542988e32853738ac1128e2f071638b417d80b523c2384c29883271ff21ce415e8e290afa389425c830b257a4f4c70e8e2103de08d41b68e331c29) (ReplayFast.packedGroup 6 0x385c7158619098a227443e93ef1c3107be06283f507da02e40ec8e2b03de384c0fac5550a4d07be06283ed07ea076405c8013009a02ac08c817a83b3123c52840c5818a386a06ec00705c20ba40ec40c5979e02ac70b80c51c5207bc0fa8e2f0d1638c4179884701b907d60f780c51c5212dc0558e17000e049406e82e105ca07669e98e1e81bb2f3c33984b7087214b42aa8e1303ba076471080a52782375470e80dd1c2907be0628e290156385c25b84390aaa384c0ee852d179e19cc042849b1c624fe4717812506d221ea0ecc36d281a4aea092c2671c3103160558e17096e10e42aa8e1303ba14b45e78673000e02e40628e31238238841b68095024a0bfc3fe8e1d023f40ec9b140c58156385c70981dd286d001e0038e2903b2125471384991c5a047c71280c5263e38aa062ce1b000e38a40ec84991c5a080471081ff1c260db40fa8e1703f603140528619029a47ea0ecc0071c5202941078e1703b238840fe8e1302960804716861503f203149a88e1a83b3001c71480a503de09446e8820f1c2e047c7128e1b03b2024404482f1010e206c1298e1303fe38b430a8213028609c42a582e7087109c63f48e2a84a7386c0038e29014a0764178811f1c4a0db4a4389df0a5a097c3ff4251800e38a405281ef1c3607641288e2f04e61f8c1788e2103fa07e434d8e131c2a01143e887f522b509461078e17000e38a4052811f1c4a386c04882511c621a2c3018e2304a60bc417582e51c42387470f82010d3636147168d9d08ea18548664253800e38a405281ef1c3607648754251800e38a405281ef1c36076417987e304ca3862127c54b1c25083e0038e29014a386c0ec80ab03e207cc6e88e13285a3882052c0a501522fb20f7c67303de37440558e17023e38940038e291c360244044843b087e495c00983ed07ee14b4713848b009a11cc0a181311c26418c71081f9040238542e28e2d0b4e32da0f7c673023e389470d81d9012207bc21d83ed1c46008c13790d483df386c178825304a2388434d88930c2d047e70d811f1c2607f471082f1000e38a40f88e17015207bc6e88497045619f41078e30845709bc3e1420f800e38a408f8e1303e2385c05481d91c3607f471082f103fe38b47d487210122023c339871c83df386c0038e29023e384c0f88e170152125c0ec81fd1c420bc483b909120e602240f7816d041e01341b0803123a2388c296917683df001c714811f1c2607c470b81ff1c5a1854715863703de14bc4cb813119ad07be715811f0fd2384a08fc0071c52125c70d81d903de385c054811f0a6e38b410081fb1c420314178836d20ee4174848814302923744107ce1b0112014c70c825f2815047e08f8e21000e38a40f78e17092e02a45dc8dd11c3638641318369041d047e0038e2903de385c24b80a91772374408f822b1c5507be0038e29092e386c05581ef03ea07cc6e88e151c5a388405285371241047e0038e29092e386c299811f1c2e02ac0f781f31ba2385471080a51241047e0038e2903b202a430c814d21f2047a003ce1b049e38bc1388006823f053470d93f512622002003c11f1c36001c70981fd1c423bdc70c40078536001c6e880ab023e093c7178e1b011204641b4817b1c3208c412c8bc905cf004c026429b823e1a9470f824f1c5e001c6e88e1b0122022470c8ef7046238840fe8e1306d2095412c82e705e619cc5e48e251c62004c21f87392212137a08fc0071ba202ac70b8e1b03b202444178fd110ba21c414d8e130296241c8ad83691c5a385408f812503f2030c29685371c420dd471282f107a210fc7c98395073600641fb87af068e0d143478e308537093c71780071ba2386c048808903fa38844968e2b053619cc33c8bc91c4a004c21f8131009924b670d81fd1c420bc40fb8e15000e374470c8231105e21c44158823049e38bc0ec8089011e05b4887804d06ca446c9ce8011003a0f4470e92af04990a6e417885d1066093c71780071ba2386c14d910f02860d94496429b91d2093c14d8e2e9acb496c4174bc98ce619e47cc8e248d4b093c3528a6186060a2a483c20114c23882352ce1b049e38bc13680071ba23e749ce86711521093e0038dd10156385c70d86a51c3e0b94053824e8d4b023c14390c4849f001c6e88e190156385c70d824f0296384c0fe81ff0d4a3884716909111ce4b0a127c9071c5a239c1274907920e07fc709490783f638541008e211c360db485b87fb120d239e25188e71c49241e1ce8e1a849f38640ec80870fd63f4481d86a5049e384a352ce1b03fa38841b29428849f386470d81d90d4a03140fc824f1c411a9670d81d92315001e70d80071c4207f40fc869b1c2638543528fd122b51a960038e210d3607cc70b80a10d4a386a473c4a7093e1ade7188bc91c4d1a963eb8906800f001c7178e1b03b2024404482f10d6e384c0ff81f11c5a385c05086a511ce387c39f8d65102e084c30584de9acb076496288d11c4e129c2518e311c4a2f261fa93f891cf1a9435b8e1303e2385c05081ff1c5a001c7178e1b03b20244044826b11ce084c30584df1c360bc40ec87210e66248c71893cd1089239e35286b71c2607c470b80a103fe38b470d82f103b2205c40d88d11792128c3398d651c491a9635286b78d6e386c1b682f103b238cc4738e1701424112719ce1b0ffa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38b471384a30b4e511a425c1e5001a030c00b823507424f048368191093a20ac2cd8e2720b611b4369829e8e3f001c13682731c3e4f4c6e845578e061b9437387650b86155a234c007012a201482b839d0ffe035470a81e50796386c06c80d70186005c00a84d7112611a4713884b0e063f0c70e859b291111a600b839d112620ec71287ff01aa385400681e51c36035c06c8007012a135c3f6889107d21c7c00386d3089e166c2ab87650dca11a22abc5570c11224e1ce87ff01aa385400681e51c36005c06b80d9000e025426b87ed1122201482b83cb0186005471688931c4e169c96783a11c3a1c0c37286d30eca113c1f48e250ab20faa449ce15109621f62df846c90971b4c373846988d2387226bc4d71c5a128c24f8e251c4e1ce61f587392809135e003883b1c4a125c71484d7093a389a26bc71d09aa135c9ac87650aae181a41dc55507d520161ce87ff01aa38540f280d901ae003400b8087107638b44028497092a389471385550d1e4732402c01701ae03641ce80d51c2a07940068e1b0ffe021c0038493012a20ec716884b105e0f2c00a8e29220602e470f8dd104d60c4439088051c4a1274713871d0ce641b470e86e70e0520ee2518e25100b1a3c8cb47ff800e025c0528095095e38a21cec0071c620e7404b80a50ffe02521dec6d30e0638721cece31077a386c06a8e15001a079440287eb20760d941ce480581ae035425384a5094238b47128e271fc647321dece3101aa005c0038673100a1e2c3c6813f077a20ec24d84a51c523e4c712483b9c6238540f2800d010e206c3d78e2d25ee050c0f28007012a181c30582210426385a1dec0d51c2a0f2c70d80d7001a00543818e1d06ca0ef2402ce3101aa38540f283cb1c36036406b800d0186005c00a87650c961c0c70e82350742201414f86d71c4e202c04390570322166c7e1918e9017035c06a8017094e126c2528e2d1c5238947f18f92900b0034061883b20b6415c3f28191094a12842cd8e251fc2389a381c3b705750ef60f283cb052a0e849b183bd177a4244381907690031fac43991328fff38a4256918e8feb113c1cd9472856b0ec470a400d85c200540038e1b05e60b941758e311c3e387400687f5056a418438d47f59c360bac70e82f11c421fd41d88017001e2c7c00682f31c62005400386e50ffe38b440084fb116e155c06f4801a2a213fc30447ff9c360bac70e82f31c621b9c71386d305e238843fa83b11c2a0e6c1728e1f001a4af470b87e91c52021404080c3002e18542d392cf10162244463844f0bde0fa42968d171c491fd670d800705e2388417592031c39003670d87e91c520bac70e82f11c420bcc718807d05c2030c00a8007097638b400683e123360aec1b0833f1c2e1b9430a8b0f06e647f4709400d85e638c425a8e27097238941f484bb1c5a1fa471482eb1c3a0b9470f82f11c420214061839b076238542d392cf100a202c839889127fa388c70c8231001a00846e891b920651fa61798e31000e12bc49547c98a5a1844715854b1ffe389239cc4b50dc64b1a2f6c611093633cc8db941b19d2132c2f687c88adb19dc179827304ae20cc450856c8d4b0cf49e18b308d370bcc29b867d2541185e1358fec887f029425f8e2708ea125426243958972001c1a2c2fb27a50ba670d82311c4a4e0c419888925960ba4716852f0a6e41ba174ce1b1c4a08c49c19091094a0bcc0a180ab1c2e049471480a505ce38ac917907685cf029470d8e2504624e0c41988a10156385c95593d10e4e1c8c70f91b91c5d014e05f828700a6050c0928e2d000e0b5c71891b91c46386470d823105ce389488382f928610b9e423892e85af0bec84d429b8156374470d826f1c3619cc0558dd1094a058413c8281a70a386213cc83320a622243e8842b000a010a138c16b2111099e70c802126f20102129c0a5015646e470b8e2303c241d2128c2ef186d07d670d80070cfa38c425d82fb012907be00380ab1c2e249471384b327a6386c17d867d1c61049605c84ad018a38940558e17000e07bc717809503ea387c053825123820bfc7108e1b1c3a077c092867920da20bc848881b1092084c8fc860b14d9094670f8e2f1c4a38c4392828b1f3a386413c830a83eb12b405c8007012a389417d8e1b1c8651fa0f7c0b9095a031471280071c3207bc70f91b91c4602541f282fb1c3638c44238fa283df386405c84ad018a38940558e17014e0c3c0f78f9d04be386c0fa8e3123821ccc71084df03be3bdc3058d6483eb02ac70b8231014e001c9c1882f2122206c42482e306223874a3d929d0c1638840ef821283df386405c84ad018a001c04a827503b24aac71841d98606386417f8e1d05ae2fba062c0ab018a004c1f683f503de38bc10780b91f2e07640bd81f51c55083e00990ff1c3e0c3c0558e17014e0fd471383ed1c460fdc00b80071c5211d424a820f1c561864262889b11322234468904127fa07740ed8e210b36384c70a908f0aaa05049f48c7a841f0c3c0558e17014e4a34917868b1c62386c39388d104d2422a0f7c0c507ea389c1f68e2307c6004c25b80ab1c2e001c0f78e29091611d405284951322083c946922f0ce6094405b93d321da013c70d82e11c3a097c9e042519c52029434f8e1f0e520a047658cc1151238843a180491f7d083e71480a50156) (q (ReplayFast.packedGroup 6 0x374409192a70ffa3f4481d87d71c3600fc001825c874702ac062814d1c2d0e760528017087214b40438e13001a030c0f58499211909c6135861700060952091c0871c26030c2968543254e048a0c7c27313bd035e0438e130186005c06b82f905ee386c7108e1d087210ec296867326be03663fd936281af021c709800d0186001c04a93d3012e02ec6e88e170292077482e40d5901221cc8d64087801a030c00b80d501ae036470a808704e2063c71882fb06020bfc70f8e211c3a028c1d083a3073a389441d8e2d0e72389c967849f20a10e76043818f1c620bec70f8e1b04d20c0471082ff1c3a4624043818f1c62386c06a8e150602388417f8e1d074208d417d8e1f014609c4049800d0186005c415909120b6200c83b829f03221274369839c8747021c0c78e311c360bfc70e823505f6387c05183011c42024c06a8e1501b2035c00686730d1e1a147128e2f04da212c85c8256831f021c0c78e1f05f20bdc7108e1d1c360e8c41583df0ce60d949b143df874620ac043818f1c3e386c17c8e2105ee38741ef8e2506ca1f7a1efc087012643021d1c0d51c2a021c0c78e1f05f2388417b8e1d0742386c11a827101260034061801720b6200c14f81910da61b5c1cec59b08da389a0c7ce1b010e022c007818f04be09ac206418f84e2021c049800d002e063c71684a706e638948b880a32782387417e93f71c410dce051867d253d0a763f190d50ce60a6e0118552831f005c0c7849b094a38a41ef8e24831f028c138808701b2035c00680170fd640ec0c78e2104e2021c049801722ae389433e93f6831f024c04582fd1c3a08d414e93831ba2063c7124271810e024c04580d51c2a036406b800d002e01ec04181e703b607947168e171c423efc05592bd1c62374470f8e1b04d6063c9568e24831f001c2be85551c5e1a1c220408781aa385400b818f0746389404381e722ae38b2043c007031e02540438e17254609c471883991c3e1c9c24d829b012e0e747108e1b06e64212043c2711c62202c04343df8aaa3e4a1b9c3a31c4a063c00b9170810f035470a81db031e0e8c712801722e2386c06a8e15001a001c0c78095012e1fac462808720ae0e8c71283731c4e09c4718829b073a388406c80d70186005c4ef93c106c238741f0839b0322166c23686d30dd21c1c3b294190ab238bc3468440874709c4718829b000e063c04a80971c36035470a800d0cfa12941d18e1703b646821d1c097073f02ac9568dd086e709c471884a1000e063c04a8097073a388406a8e1501ae003406183731c4a0e7c09a8fe307c238b41cd81e720a24b3a1cfc3731c4a09c471884a108860a6c003818f012a025c1ce8e211c36035470a80d9001a030c00b84410ce60e8c8018e2c86e709c47188e1b0cfa0faa138c29b000e063c04a8097073a388470d80d51c2a036406b800d002e112436982711c4e11a41b984d70eca1b9490f8e1d06c204d411a90f51056424482d888d20ee0a7c0c5839e86e7001c1ce8e2106e60f7a234c00701aa035c06c839d1c4211241388e270ce61a3c1f58e2484e31b8c37382710ec9112614d8007031e025404b839d1c42386c06c80d701aa003400b8bd30e3619cc34787211c4a0fac713887d08ce11bc26a90691c520d8424b84c7227a096a1f5c29b000e063c04a80971c36035470a800d093a46840ed8e1701561f0c6e843a383ce277c043836120ae0f841cd92ce873f1b4c325844f07d60fa4712429b800e063c70d94431c3e4f4c104427186e64fea0c7ce1b108e063a104c26f1ba1063e70d82090aae387411a849301aa385406c800d031e389425b84b1097238b42e28e271c62079c2d386d70fd61fb486487032076224433b8aad21ea11a4717835f0d922e641c28da0831f386c10485571c3a08d424980d51c2a00340618dc704e238c425d84b51c5a389c0f385a707d2021c83b87ed2192415c83988910cf619fc967818f1ffe11241cf83a30a6a43ca138c2350926035470a800d270619f441993c11112079c3fa8e2d07d212cc71342099c36035470a80d9000e02943ff8e291c6212ac25684a91c4a38b42e28e270cfa169c42382091ba2028470b82711c560a6c67342099c2a029471484a91c4e12b471685a7095638c40558e17039e029c70f820900a61a5a104c0ab1c2e386c0528e290956389433e8a41041226bc1748e188aaf124c70d80d51c2a00342ab81e703b638b470b84bb096e02ac7188e251ba219f411545578926023470d80d51c2a035c00680870fd641dc3f69057207623148398891077a38c42ab84b10966389433e87f500164e0c12f94431c3e201436987070e420c9a402c01505760d7452783268feb124c215455781aa385400684931c36021c82b87ed11220ef4718907720e6030c00a8e270e060aec1cd92cf0aad1c0e7138e31092600343f6889120ee41cc369921908d2169c2abce2d096e389433e90d888d3124c00b800f089e11341f3846f0842388a1dec4930186005425c84bb096a38947168e270b4e4b3c1f487f4873b035470a80d7001a030c00a83cb03ca0e743ff880520ae11a424984b9097612d43f68e251c5a389c44885a7259e0fa41d083bd089d11a64029057073a1ffc06a8e1503ca0f2c70d80d901ae003400a800708d219cc34786851c4a38bc38f884b1c3a1c0c2ab86d30dce) (ReplayFast.packedGroup 6 0x19dc17b8e1d20da414c3e8882f1fa20be4710814f237e000402140d5800e025c0528e290146387c16b8e31220e025471284a925220fa471340c3835a3852043c1e12589021605f82d6807f374470d807f01060214822400d800e005c0438e13007e389406a8e15001a124c25284a3093a125c7188e2d1c4e38a42dc84651f364fb470b8623028e38ac17d8301029a386c70f8e21024a4f246e8400d81aa38540438e13001a030c00380d91c5a097408f81231c6212ec04a81271c524a8c88b80b91c2e387c6e8814927b5049e08f80d91c5a051412e80871c26003406181271c2e07741d14127824e047c0918e3101b238b40a2825d1c3600fc71280871c260034055838b1ba2387c8738209110e222481d87db04e2046c0224209807e389470d81231c620364716838b1c3e049c0558dd1207219cc006825d023e051487380070976025406a8e15002e3ffc2148e27001616e410f8464824f048c7188e1b01b238b412f81271c2e02ac1c58dd104d6387a093c11f01b238b40a2825d007e38940438e13001a030c00781dd17720ef4441412381b238b408f814504ba035470a803f1c4a021c709800d0186003c0918e1f222e38a4093825f0412385c0ee8bb91ba202dc0258143110508260938e1b01560822093c11f01b238b401f8e251c3619f40a2825d010e384c006819103ba0e7c70b4123807e389470d867d01b238b408f814504ba021c709800d288606440ee8e1701561f746e8943b1c51047e12e8e1b007e38940438e13001a0d9c08f83731c6219f4a438e2105f20bf470f8e1d28860c348368e291066222496694131c4e3e54711411f84ba386c06c8e2d007e38940438e13018601ec05280a31c52387c09182fb05ee049c7188e1d0ffa19f408f437384ba386c0438e13001a030c1eb436784ba386c0438e13001a030c1b383731c620f5e1808e2103d2437a1b9c36701aa385406c8e2d0b72389c2cd825d1c3600fc71280871c26003433e948725a2388436b82fd1c390d9e12e80d91c5a021c70980c300f602940518e291c3e048c17d82f7024e38c470e87f7111a0dca12ece1b01b238b401f8e25010e384c003852d0a6638ac12e80a5014605147148e1f0126188c09182fb05ee18047188e1d0cfa4d8c9d9837284bb00fc71280871c2614cc715852d1c360364716800d04ba077470b80ab06ce3744718826f255909760438e131c360da401f8e25010e384c2998e2b0a5a0364716800d01860974718836710da417212ece1b007e3894006867d20ee424412e43bd828601446e8437381aa385401f8e250b3616e48498e2686cf12ec9054145800e025c0528095095a38a206cce1b06ce0dcc70f803f1c4a0ef4718867d01b2021c70981eb0a6e003406181452119036601f8e25010e384c06182f705f23874710836d01b23fca1dec3731c3e021c70981eb007e389429b80d51c2a0034061800705f61ffc441908d077a050c1b0836d1c2e388405d83d70332088a1dec3731c3e0bec3ff80871c2607ac01f8e250a6e003406183a286e7021c70981eb007e389429b800d0186028c1b98dd10156385c1d1c14b11050e863738eb8873b19f4a21819086e7028c0438e13001a07ac82241918f96463421840d581aa0dcc7188e1b010e384c0f1800d000e0bec3ff819127a641146e8419186e638c40438e1303c600fc712800d092612d425d87ed1c4e38b444483e90a6e10a206ac0871c26386c1b48e1f01aa386c01f8e25010e384c00381911c420e742498497202202549518dd111fa385a1cece1f01460dcc71880871c26078c01f8e25001a030c003908d0a5a14dc2998e2d1c5612ec31286068323035405183731c62386c0438e1303c600fc712800d002a001c0c887e512420e741d18803111a14b429b8e1d073638b41de82bb012a1b4c3738e2707d2113c2cd85b0832300fc71280871c26001c2498497012a38a405c92a31ba24f2470b40d581460dcc7188e1b010e060c3d48e1303c600fc71280c3000e024c18082ff1c4238741b683a101aa0e740c884a3092e166c7168e290c12426427d909486e7386c0438e1303c600fc71284a507c20dcc70f43e187d6024c01f8e251c3619f40438e1303c6030c00382f705f23874710823529020e841b6869b0a5a14cc3ef83e11c5a38ac41580a5100638a49ef819087d700fc7128e1b0cfa021c70983eb06d205121f5c0871c26386c1b483e1807e389425280871c26078c00687eb2076386c33e825d84ba0f7e1188e18828b00fc71280871c26030c0038097014a025471484ad095238b40a28e268747021c70981e3001a473a1cec0871c26078c006880086cf021c1b48e1286ab428470a4123810e384c8be836681af1c8439391671c6100fe01f80871c260da470d403f807e12dc71680871c26124c0f584ab1c520294061800d20ba050c046800f009a21ba01fc0871c26003400b800f087210ec2968673007e38a406b8dd1015602e470b804f009a077412f814310f6386a06bc0d71c3e005c21c852d0876021c70980c30246150c71681eb024e3f440a780a30ce600341aa412381ae387c0518017087619cc21c84fb1fae021c006855f254e048c7e88355a50e386a06bc03f1c52005c21d8439000e035c05f910705ae43b41aa403f802e10ec3398439010e384c00680a5073a38b42a18e2b0746))) (q (ReplayFast.packedGroup 6 0x18542158885110e230c81d825906c240542f785a706a907be0048e2f000e031470f815f27a6124c70d825f0156385c0f78e31072a12ec7128e2d0cf207848d041ef801238bc00380c51c3e057c9e984931c36386412f80ab1c2e19dc9c2909120ee078471684ad245e12dc71482e71c55057e0628e1f1c36097c0048e2f0156385c17082fb05f20bdc7188e211c3a19dc0ef93c10936129c3138e29058238b2062c30300120a2a029c5af1c6101460518310809f0b9424b867928de2274839909122d100260558e17009e384c0ee815f1c520294004825f050e387c70d8e1902960c3c1b49429105e424481d881b10920d9c18884c10fd500260af8e29014a02ac70b804f1c2607740298e1f061e031471880091c4a1a2c9fc92570026083c71380511c5a4b1430a8817236100260558e17009e384c0a580531c3e00249c689548013014c70f830f009e384c0558e1703ba057c71480a5092e234440b80090a6e38b429680c51c62249471384b5000e46c43058606801302ac70b804f1c26057c71480a500a6387c187849703ba0022062c0531c3e03140af8e291c36510c13940c582be38a424d80531c3e0c3c05280ab1c2e013c70981dd02960314716861520920d9a029c0ab1c2e057c71480a5009e384c0ee81ef1c62126c70c8e1b06d20bcc02941ef82be38a40558e17000e0e5413b8e25124a389a0afc2d70d3e01fc718804f1c2602ac70b814b024a38b42538e1903ba028c1878e1b06d2014e81b9428809f1a7c0f7852d04a638a403f8e191c62013c715816d0a964e4c8878e251c3e39b4711404f8d3e094c714807f1c6207bc05c83451c5a0c3470c80ab1c2e001c0af8613009e12ac0298e1f04ea0d9c40e884d05c638743d7929d1c41013e0558e1703de094c71483451c5a184c0af869f00fe38c4253830d0a5a389402780311c4645dc442881b05ae0d9e0518212809f1a7c03f8e311c3202e4026804f04be0ba21a2c0ab1c2e04942a38278861b02ac70b81e11c5a48bc160c12504f3057c715425383de02ac70b825303c238b42aa8e25124a1b7c713425383de001c13c8e1f23720b0413b82531c6238b42aa8f0f1c31094e2ed82791c3e02ac1438309097e07bc00382771c62094c2a5863722c22a3a129c49904f2387c8dc8e23061202940f7852d1c4a0f942149073113a132c37d86ff04a509de25a834483df02ac0068007027605b4715830d06ce3894714830903de38b431b852f19ad07be0068007028204ec1b38e2901560c347128e17124a389c1b982791c3e46e471180a506e207bc259827727a60b843e543739c2e07840ed847f1c590d9e1868e25001a001c0a0837102da38ac0a180ab1c2e049471681e10c2614bc1b38e1f0146084c40c90731f710d9e34f807f1c6238648dc8f0e861b05b471581430156385c0628fc51c5a07841608e290172149a16bc0531c3d0b0671384bf04f2472470f427986120c3c05580a504f238941608143018a38b424c80ab1c2e050c1098817061e2342160ce17014a0034003813b0a9615547158e2d02be126481542798156385c4928e2704f2388c1f78031092e0c2418780a5001a001c16b82c111a238c440b8899096a084c262814308de04ec09c93591a961192184c0ab1c2e003430a8619217a38b216bc0ab1c2e2494713800d04f2388c0188c61045e125c187800705ae41cc84884290a5a05041b08fb11c350b5e052907684f3125c18780a5001a001c1f2827902da04ec29687cb085109e60558e17092e0c3c0528e2b0c32057c8154277892e4512139ce251c3619f470c8273270909867128e1b1c3208c41308e31270609ce848944084c30c0c13082771ba109763038e2c849346d4716421f9c3202340458e1f043e1c64a158faa843f387c70c8097011a1c84263846f08ce22547d5420984d60b94051800d000e1f54848804504e2050c9538361027107661f680a328de132c717872727f238c206bce23004609ac06b90d30b3d05361fc86ea828b3e84711407f80fe387c7178733097e053495180b91c2e374470d814503b20b940ad80a306c2466470c41d99c3e385c6e88e1b03b2384c172827f014600340038139236a0504716858711ce0784a22867305121b3a0ecc36911f905160a684bf254602e46e88e1b1c3e09fc00680070302076470e814521ea404c1b0947483b3053405c84af0e66374470d8e1f04fe022c38e86730d16389481c849d1c4e1b9c94a414d9c3e12bc00381d90129051613482e5014642444248ff50611049e5f48dd08143512470e407f800e021201dc0a11c2e00ec0518e1f014a38a403f8097000e036416b9107220638c47128e2d02460a1440384c882470034003852d0a5e04ec0b58e2a8003028c70f80a51c52001c01d80d90002440c71640018d66384c0518e1f014a38a4003803b01b2441c71280d5110a22247e887db27ae0004a2840d99ba2028470b80a31c3e0294714807f012e0034003809305f60bdc7188e1b1c3a19dc139906d1066222406c8e2525224b2c13c83e907ca14b40a18e271c4604ec24092a70c62136a06ccdd10146387c70d827305f638c433b82f71c3a41b482987d1106623a4417885d05f238840508e1701b2047c0a1816b1c560d943cc83970d6a010c1248e18823f003400392db0275036670980a31c3e386c13982fb1c62) (q (ReplayFast.packedGroup 6 0x97c193832305ee0af470e823504a101467d18e18809700ec02580511c39012e0258e271c4a38a470d80410012374486d88872076013e137906c809738a4025804e80a3001c876404f8076386c7128041009e38c40288b8d1c39014624b80091ba20294175822a8097386c7148e25000238bc0048dd10e6a012c718404f80123744025c2f304de00246e880a5255900ee7128041000200ec04980511c5d00ee04980091ba2001c12f8e191c36008401d8e31270a20cc82988890fa24fc470b87171c52440c2548e2d1c4e246c96681231c2500ee0048dd100420034003807f097638a471680a51fa640541b0803a808300040048dd1001a001c6e38e1b0096097c70c802100f6389433e867f0cf638c403f8f051c520af4052849703ea010438b8e2d0fa21f4c43f905310ee208c1258349015612d471383e91ffe1f0429a8537202a1fbc3ab836111e2032c87a804e815719f471882fb281d01ee0008e2f0ce601ec71492b71f42495c247407b801237440008e2f00963864010825f1c3619cc03d8493096e12c425c8e2d1c4e38c417980811c460fb421e91c7014a00246e8800d000e1c5c86a87d103d6079c0f6887f1c26385471085590aa21f242a581ad075e14949bf876508de199c20e4081897e11d486983e70e2e1bdc3e88877089501ee0048dd1009638640108e1b04be001c38b87d120a63bdc71082f90129013e90d85a7089d012e70d8673000238bc0258e310cfa389492b804f1c524adc7d0848e809f0004717804f05ee014639e8326809f02940008e2f009638c470d867d1c4a19cc92b8e2709420bcc0048dd11c3a08d436b804f1c460fb4301843d179e0c8471682bd0dde09442f6883d1c564db4127404f8dae12fc250802308ea0f9c05693bb0cae4562025c73505f60c9a020c2650462008438b824d104e1f62000ce1b0002001c33b86791c62389417d914080774d34010837c800300246e88285009638c434f80091ba2001c01d8e1b0d2e0bcc00090ed012a387406c82f920da388482987d1008a050c08f8e13254e07a41b68627031d00ee70d804b1c6200246e8800705e6000487680951c3a036483690530fa200ec71284a50f8500ee0048dd105360102000c2f3001237440038093092600043e18e25220e38a439183df0ad900060048dd1001a001c00080d50076221c0a1903b22ca04e2025c0091ba2001c04282fb1c52025425a8e270972389486d88890fb60294133400980f619cc02780090096387a004c07b0ce6031402780091c5e1ca4040404f9c36014471280091c5e02e47148497016e387c04b808d011601ec33980ab1c2e1c7c17280dd009d01ee0288e25001238bc0558e171c3619e403d808b011a025c05b80b90e3e387c714804f05ca125c06ec309275a4682040ce1b00a2020471880091c5e001c13680dd012a12bc1308e2881bb0024717826d00a2389433c80811c6202ac70b82ff06023874710906d1fb6248a03dc0511c4a00247178e1b0cf201ec0258e1f04da2a02025c0511c4a0204718807b0156385c003808505f609dc71480951c4e029424b84bb07d238b421581e10c2a2214839881b113a084c262814308e600c402540519c36002471780811c620e5470f80dd017238a439482e504da049444f884d00a1049609280091c5e020471883951c3e037405c8e290e52028c25c81510875057e9008e12824b002471780811c620e5470f86731c360b941368125109242441ef825682a30fb41fa8e232216389a092c0811c620e5470f80091c5e386c13682e501ba02e4714872900a103760408e31072a387c25c80091c5e02ac70b8007012a0b8417f83011c363874710826d046a037433982572122212488f8e1881bb02ac70b80811c620c0471081df05fe38741ca8e1f001238bc70d826d05c2028c03d80dd1c521ca44918849108a424446890f5092a12641b68e271c5a384c1fa883a8103002471780810cee386a06ec0b902a1020604080c59c5201ec7ce80091c5e38649ce827d15224f1c5494081810238940048e2f109e387c05b872300f64c0c70c827d0615020604080091c5e12ac7148723116a02ac70b84b71c5a12ac714861500f6031455987bd156103162588e27095638a4046807b001238bc981939d091611cc9e38a9c8103020400488b51c5d020670d80811c5a50c425380091c5e02ac70b800721ae387c17c93d28103002471780dd0156385c00380810106077c0ed8e211c2a50648714081801238bc06e80811c3e1c94028884921220a02040c0dd000e02dc87693d31c3a0be4710836520da20bc438882b111a02dc03d800d000e20b41e88e15073606b42cd85b91c4e1284a2690ce80f702ac70b8007018a387c05b8081014a38a40428e3100f612ac88382f9062e137c71087af1c5a0494311827880f7097c0628e1f1c32386c00380091c5e02040528e29010a38c433b9385105e21c403d807d016e02ac006815f21da4f4c70e82f91c420d9441683d11c2a0e6c0eb81a482bf389412f80c51c3e386470d8007001238bc04080a51c5202147188677270a20cc444800d095212b47138e2d259a246c2968e1305d204ea040c0c51c3e386470d8231016e097c0048e2f0156385c006800702be4f4c24981ef01021fa417982f105d638a47188e211c3a0e5413b84bb22d638947138e2d07d2) (ReplayFast.packedGroup 6 0x50409d88310286000404680091ba2000c05090bf0076030487893dc80770034003813b028605040008097011a00246e893f31256386a001c00d000e04ec000800900064a8c0c04003801a001c09d80010012000c01f8e1e800700ec71880091ba238ac25f800d000e050409d88310286000404b808d06060304110827f008a1f6c45080030081012e2b7857518d50106a3781d91c5e388c34591cd087d00ee71580410076387a020c009001a001c09d8001007f02ec0c0403b8012374425f800d000e04ec0a18001011a0c0c06082210d12000e308825c800300246e8800d000e00040208e25007638a40278003096e12e47168e3103c207ac70b8e13007e012c0508e2b0c221a22025c04f0082389400184b71c5a07ac709843700a500fe02780411c4a000c25b8e2d03d6384c0048dd1001a001c0a181610276152c71540038012374470d804f0006384c0f48e21000e4a7470e804b0fa2414c809400380a200ec714803f008238940008e1b05ca00246e8826b001a001c0a0836100961f4482990f504aa096c70e80030ce647348a480951c4e388c17f80811c61012e028803b1c52010471280091ba2000470d826b00961782028c0411c4a00246e880011c3609ac051800700a2388494e8e1d00fe19cc83690530fa2020c2a580a59c5605840224083801237440008e1b04d600ec7148007008238940288e21253a387403f867320da414c3e8804b1c46013c70981eb1c5a15342a1809523e223ea03fc0511c42013c01d8e29008238940048dd10002386c0298e1303d638b430180d680a700ec714803f0082389470d8001014600246e8854b0aaa38ac716861124ae0824713889d098a07642394051809e010471281e903da057a027c03f0002386c17280091ba209ac051804f1c46008c86a404f808238941f6804f1c3a00ec71480411c4a0004003805108764a7404a84391c420bfca1940518012374400080a31c360b940208e250962389c13584b71c5a4b14422803b1c5212e48a38e30809f00ec714803f008238940008e1b05ca00246e8826b01464f0483b86730faa012c71183ed232e014a025c0230e2d00ee01f80411c4a000470d82e50012374413580a3000e12ac01d807f012a0bfc70e804b20ee4f043ea867323aa0512025c03b008238942558007012a0c04025403b8082389425580091ba2000470d826b0146001c028804b253a387404186731f42388c011803b111e1f54848803d014a43d201dc0411c4a12ac041867308760f8c731803b1c4e38c4003805100964a7470e86d7007e112c2379155015638b40f0804e8157155431593ae810700ec7138e3100823894255800700a2012c94e8e1d0dae386c11a803f00020b940048dd104d60034836882b1066416c4468875053e1c1c1cd872109ba11bc226859b0316030a028c0011c360b9405180091ba200fc0208e25095609ac14e404b9c4212ac00381e903da077c7098e2d1c2e15540a9403b8082389492b86731c6200ec71080411c4a3f1401f80010146386c172852d290e4b6c709403b8082389425580091ba2000470d826b000e4a7470e92570ce600ec8368e2320a6008c3e88616807f012c7098009007d012e0208e25001237440008e1b04d60034003804b027204ec1b085510aaa38b424c84a7093e38a47188e2700fe0fd483282ff1c3a43d482987d10c2e475400e8e2314ae545c7d0404b808238940048dd10002386c13580a3001a001c0a18831028215547168499094e127c7148e311c4e01fc8328283225e0bfc3e88e2123223872020c00d000e0104041804b00a214b409d88310281010670d80411c5201ec00082e50012374413580a30f8502961b0800d000e050c08d9474814305ac09d407b8cfa01ea028c0a1093a014471340a1808238a40008e1b05ca00246e8826b014606441ce807b8cf201fc7184051808238a40039065008238a40008e1b05ca00246e8826b01464ab4718807f05fe19e470e906d1066414c44487d1085a001430b404b8002386c00481268083109c0008e1b0012374413580072876098471880a11c3600246e8800104d60b9424b80a30f8619e47178673287638c4213826100823884180804b00a2464c709405183d638b439891668097386c11a84970012374400082e504d6028c006800711a241dc87387d1212214b402282550286047402540419c3608d424b80091ba20004172826b01460034003804111a241dc87387d1212214b4022825502860db4025c13b1c25010624b80091ba2000470d82e504d6028c006800703d2384c02082551066414c3e88617008a00140a1813b0a5a469a020c3651c3500ee05287090b49000670d80091ba209bc70c80011c52387c01d804100123744003804b0fa2414c11993851c3a38c425c90ec809700246e880210e2d000670f803b0082000471780091ba2001c03f873f095638c487684df1c3a0bbc70d82350096097c12b8e1920a600843e893f1009f18d470b404b800e0004717803b0956386c8768e1d046a1cfc03f8e3100820c9c19182f9057a3884025882b20b6094485a8e271c2a495c7189333234a463a025c009009e374201dce1b1c4a0004717803b00961cfc03d8e27014a388c1f2807f1c62211c02840a58902137203dce250002012c03f8e31094a38bc39f804107d210ac440805120b6)))) (q (q (ReplayFast.packedGroup 6 0x113e2e789da889b3dcc95f444b8ed61db45a644498ed61db453344419a9e10fe2eb945e872327444a38391141d10e65708374886336c40de8db4885f1914364866a884b13dc21285bc885b427c2ed8a5a88570c4c18c809488530d1464c442589ee49948e1855c881b1d743b1879e87d713a42f4853887d303cc080801a87cf172472f43e58ef652aa1f0c45717510f7e2c38e3a813f195c04f43d7893a376214ec0bf053903663c580d887a30af474343bd82ca3f7a1d1c58325dd0e7e3c590e8873b13bc97441f783ee40c21cdc6c915550e56059848687171e3c7a24387867e2c3a1bec49b16010dce3b3931086c71e3c1b14371867a2cc21b6c3ed07ee14a21b3c6eb0de212e4a2440af815e47621aac1e325050d164c5820b14150c862e884050aea4c2a18bc6a31a01094631d82510d4225140744311879a53b2187c5e3079a420a186c76b25c90c2e10e81d0861303f40c042f38b163f1a177c5cd03122052175cfc509110ba62ea8d3c85cf0cc48a942e38b0a158a16bc78d27350b0e0758f828583091493b42718cc2215413842b5856a370c3808dc4856b1be437d8dc0853f115c208848e853b12bc687429b8ed21dac665429788f647ac8869476821f116c98684ff021e00dc0199336850b1be445f934485071bc437582ff0e390a06529872a84fb1e046c88cc8843f148410f405580aa0b0c71a42798ac203342a242778f0e0a5a139c2b10475044e01b85211fca044a138c32f077e0d5a136c19d130d09ae1e585db12c5099e2828f8884cb0cc448542618c2252fa12ec24511aa21442d9866084b7013c3af922284af00ec34a425385323b8a128c56900fd093e34886f084932aa46684235a03624dc43188b90c360e9a119c9c7078227b2115c76b0849087e01b89f90845015602a82c31d1a0b2c74d421392fa0e1c5df4211a35210e2107c1dd0421082623b865d197507d601a916c83df1c5c24b93a283d7074c01981d083cf0a647e040d381a630d20f0c5f70c6e12ac2b141df820607666018524832347fc337418f819e069a0c5c03300e505863c59021116204cc72987630ec2157c2b08ae1096e080421a809516ee0be40afc0470511057637882dd096a4dda0a9ca930d422a420a8c01905660ae417f93ea829319d429c4145a3fe19b20a0c2ab05b9049e261872a824b13bc2798a6a824704bc19d94ae823f1c348ba411d954e0d7208dc66d0ec20d72074c4050cbd039620b852881bb0ccc07f835c81b3193421a869281af175c50b40d5802e004c08640cb8196039c07489e2819728dc0728b86818b030c51680e516f9030e07380e913b102f65938b1709862bda056c33b1b2502ae0558e89029e37ca055c15b02963792052c75b0ec60de2051c0bf1f6502866f18dde812f160c913407b867601ea041c29906620f341e083a4810303bc93f407f89ca10142ea851080f7483c0ac8d611ff5014e15586f080a3006c32982b1009f116c378404582160d72020ca390bae174c6ab403f80363dbc146403b8ec21d641bb400d92de0f344bb400b8b6e4ad49598d0a801300d463040078e2a1c7425a86f0800b01ac69c4003890a4b82000ce1b000e001400682f105d6388470e80011c2a075c96040018006384c1b4800122c200246e880071c2e052404b8838800f001400080bb061e387a002ce1b0006384c4238e19046200143e8905306d20952002ce190012374401088470006384c0008097029e00f2001c0010012374400280bb1c2e056c020800b20a600040028003012e023404580091ba2001c1b0878f1c3600ec12f831921ea00fc70e833b008a0bcc7188fef0eca50e42a88e24808b386c0059053000e0d8401d825f21ea38740008005007e000c3c780410176385c04b88d1287a076c15a403b9c3600246e8826f007501060009479000900fe70d800b20a6001c1b080011c32502c5708e208077001c001813312a5001e70d8007001a04e400080050176000c004803b001621fc00080050176385c05f8e29000614b404b80091ba2003424b92cb1ffe10bc7188e270ce619e47178d851c3a0bac3f381e1049100ee0c0854b1c49002e70d87d1001237441378001000a02ec70b8097001237440ad8044800b000c0028e250aaa38b42a58e2b0012374470f8e1b0002025c1048819113a002c71484990c22131426581d928de11cc39386b71c5d002e00180051c4a1554716854b1c56387c0048dd1000202f470b815d03c2184c1b340059c3e386c17280091ba209ac001852d000a1f4443f9053007601ec12b800b085900ee001852d000a1f4443f8fff1c4e387c70d82e500123744000809704d64ab471887db114220d47148497207210a433983e3043d00160048dd11c3e000404b800d000e001409c814324b900160048dd11c3e386c13580030a5a000404b8361000a38b42a380a4800b0b940048dd104d60004251803b03c2385c951871704e200148d388328077000404b800921ce3742001ce1b0076387c0018e25001a001c0a0813b0286000404b808d00123744135803f00f6030411080450fa2181c9df403f8076387c17280091ba209ac0068007028204ec1b0800104b6414c3e88df08077000c712800d000e050409d883102860d8400080970012374470d826f008a1f4482991d700020234045867d281e38c2001c00d000e) (q (ReplayFast.packedGroup 6 0xa6c67e8a1b0fa2175c49b87b324c61bd40db891110c212049694121988e0b9c3da83ab061610942b3829b0ad6153409095030622337a090c3cd0ee20484435893f0f5a1ecca649263291a175c37a8a1d096e287a090c3cd066215ac2bc85750ee2166c84f92d30306158c2eb8e61267206140c3908310b2129c37d83890bde23043fc9091024241b41b745638dae36bc50c454d8ace2dec1888bd8884b159c60f8c250ad63084188cdaf0be246dc21291c307ea158a185c29b06161dc49878917122a218c7b987c917ae334450983cd25a60c44931905f052a3334667854d0c96013c65947c9a61e245c3e487d91cc228823ecc3cd204e1bd498789151ee6245c3b8831124c60dcc7308a1d143e12dca4647d19996398450d47c99cc227a2185cc1f13de175c1b940fb81f60c2a1e0cbe317c212dc5ea43ab8d36315c3e082e70f920eac2b38dbb10a61f643e843ab87824c3c48b88630fb61f745eb8cd115ba0cc41e6831129e2409c4998ccd0756333a3eecbbf18aa0f3481386f50ee20ba418894f1188a314425b8c528fb74c3c48b886319fa2f7c5728331079a0c44a789027126633e467d83ab8dea176c99981dd07520a5433483ab00d204144f547c9984e307c3e485670af215ac612897918421f6610e80fb0be246dc0eb84830c6d1f265dd877718561eac98782e9122e307492184010f5e1354a78806f266e30a2173c7b501ae1ebc34d829b177e301c62582e713f5035e06b87c914251f5e39983728fab1a145ef41f7843a07440fb817a8fa3311c4be857918ad1f2e5ed8d8f17b11b5e36b8a128f93175c2e68cc68f871c4438980948f83169c62747af8f5e2efa3dac8a90e71083e010820e8f5f0f3460347a9a5b20ae23c0cb4914e61d5e1c6897c8d531aa467c47558b9a176465b47478b96284239ec103202d1ce66458c568e6b039400d473393d217345ed469b8d36301a394c9fb180e41fc625472581163eba391c71f18ad088e046809104451c86922852509ea18ae31581d483834914292852b09ea13cc21081c1006a18aa0e0c1c108411c7e5df8719870a2d2238bc6e1007d1c26573824516d11c1e1a691f68e0707f42b246f7851e45e414546efa7c60a22374c28f051600c48bc46e59a32279a26ac4d5180d1a363468c2c824b1d7c09246e385164f4c14742118ebe1d8c10846df83f23662106c20d19c91abe35786a315251b5e511856b142901de05880768da734641bc46b78d2247b235ac9fb07922b12359cfc50d391a6e1e189fa84e3091413841a983521702308c77509ca0cc4308877523cd1a3e2ea840506421d2c3a693170cbd0ba6174949881af172406b468d984e1aac61546898f9a3dec3964687879622c2342cbe50d562f9a2d3cc550d56315a26ac3c11589093e2d38cd480a3103c20b805080c3488c0d1921708b60ec412786ef1f7e1354030848c8cff0aac90a80528cfb02c419246798cf20ec4911467b8976269233cc45b009e1bbc32591668cef485c980875f08b6013c93d85c08ceb334c4db8cfe8cd313fc843801a80a3108491181a300a119661f784208c6b1a443b24527880a311a26dc52709b518c6a29920f054e13fa315ca3b03ad133e2078522862b01bc16e924f062a0c7493f81d5298e133c47784550966114c3158bff201e293a315c015054e28ea05dc0bb05ee0c9a313c0cd0275189657f813a8c47379c0ad8e8a8c37053c0a58df48c2f139418645dd8bba47ca30ac27b04de3bd20e7c075039d184e2f893408c231964971460984d237e2301c6f70e55180631d86a10cbd070601b81c08bdb1da4a82430f8f060c3a2f0cebf06d23a0a2eec7630a4916e637586f105fe4a022dbc2fd081916ce60e84c3185516be2c387872675155e05a8175260614aa10cc6f70aae1caa0ddc585043106c60d88e3e836f34bc6df87471b8906c60db81bb036238e202dce511d5a3b9c02d8e708b4b324464d85dd1909167e2d8863681933dc41db40878c2a021a04dcf2b1d823b6404d8e4a814f032405391fc8ac31e3c2b093b70ec615ca2becf6f0a5115ce581812c8adb1d9427fc4ff09fa006a2afcbcb194a0e2453f44738c8a11cc14141e9a60e19ba0f2c09709de0dc496f41e380a612d48f640c18092088406041dd8ca60aa437641db83b6078c0ee81e91d6d076e2af81db03ca3a122afd26d1d010b6e15582da8abb48ac6d9449589fe037a043c4950152021c89d43af83f20ebc06d45598ca2194c1f4455788e21b622aad5071d423f022a9ca4f23ed11d623a8fba8a9b17642ea8a128a8713dc2af4537a92e175c2ea8a2a8a6b032c4a780eb12d914c605f84de8a4f14b42b98cf70ae226821ebc3d721de3ffa074c5d5080a51f407444db8ae6338226bc52f0a623a7a265c75d0ec21a52264c48d27ca1222263c4b526e91316154823a896f116c8e9421184221a72258d261260912b619f9110894b0aa4329823a89471de42ef87b48943082c2bb8668893f1da47e4449d90c622e41d387551eed025e27780970b060e8c1f4849b87da148a24ccf9d23dd125e52b801b0ca64d2a249c5df0469122e7ca86ea890f17e4a014481852a4cca23fc0170026045223bc6af189d11d65e793b688e71c4c8e942358312173411a446d9f4a30bc2b041c394ae070a234cfe5260d031606289a301d625aa093c6fb024d) (ReplayFast.packedGroup 6 0x18cc3ff80dd0f2601fc19a8801062e1aa43b387bd18a21a8c50d8ae519de0f242e99365122224dc4758d708d531a7c2a18aab0d51209e3ff86338d3e2aaa0eac1991a7207541dd81d101be018c319937b267d0c5e400831719f520762e585d11b191d0618d81c50e820b7a40dd24f05be01a44d9481995ae0f145ad481786b2205620983370925202e0fd860690132b4465082991825201e3b887b28eab175c3aa48019d662002402c3c914bd200640087fe90070e145aa480181ba1e4c7e6807e8fff037438f47fd94b21a523fdcb530ba22d2a3fcc02d03ad0a4618c82908fef0efc53745fb8bf6075a3a4c76106f50b8e09982e289f713ec0df46dd85e61d22129c29904a64d5c36e47f590d216f23cac4ff0b791ac619d8d7082931e5469385d51aa1037635880dd0292352411247ef87da1582112c22518a91fb67b787c88fd7176c91e46b182921ac23f4c1651ef904b6208812c8d6329cc3588c548fcf4a5476647e593022d320a4c7bd02911f8e24989948f930fa43c847c18c8a256a3a0c39523b202c46b6462f825e0f541ba453ba3360dd2025c04b18fa15ac637414981ba1f240a4869f10260ccc338866b06ba191c24988cc82930524a0a41bf8f1e06fa0a4c0dd0f821f243f1879302521f9c34f8813029218bc3a0801b0256150c412877101ba1d9c34f853a829303743e087c90f2604a43b880dd0fce1d9c34f87e513f6311c6268c51169204cc0a48c488fcf1a7c19990aa8fcb4bec29dcc4513f619ac32287371e160f2c92a853a8fc71f046eb8a728fbf106c8ff47c981ba1a7c55587c928291f7600d91ff1a751f6e7de86708fb33e1464b47d78a32311a3e4c0dd0f92104420c8a570d3e19ac49d875917291f5632483e88fa3191c23a47cb8822106457a47c9946203723e0c47b01b91e66046809104511e562e785d11a211d561e380eb06191d1e18d93e68e670fbc1f441498bc6052206ec0dd189d1ca627f85c481bb03743518c50846708cc1e183c915851c866c08da524ea356238bc4ef0ac91abe9a98d8a89675024259870e8bfb13dc2fe46a98d5e1aa4548470f89e24c3236bcf6f0ec91b4e3af85bc8d57173c2ea8a9a8d1b02246954685806a075a308c4f10ec917c67b78b768bdf3de449b45dd82d60dea2d3c2a705b115e61e983d50129124e08584928ac712dc2a6c5250a46103c1f444b789e63dbc1f484170a550ede327875f0c9a0fa429241f586761b4c1db4119891207d424640dd81ba046223bd255157a28b2227c39d089d081e96a8524823311dc53940dd81ba081c08c9414889f10848ce42078f1a1a7c88c81c7808e0a3a08cc78d0d3e12da06ec1c70f7a1e3434f80dd096e505206ec11901ba2d2208cc347282a0d1c3c981190d3e071c3c68481089e0f2c4868c4d1892311c10385e3024a312c1b8854d25f627ec2e990808a9b313462485e300f614e4432888b1889150e18d828a8a7303f438b44b786663f341bb837b03fa129e858828a82331a7c62681191891113e3c6869f06ee4e6c1ba84cb097204bc3878095156e0a46024829081bb1e34240869f01b90f062eb844e8613087418440dd866603741e0449d819e06aa103c4e90f1a081c2f487610939071e0e38c4e823313942f1856f0f1a12743b0803b06f60f2c08c92ea893b1dc43c68e750d2a109c37a853911664eaa24ac5f126d1124e07b801a840f17a4274837706f60f2c08c820684af1e3417c82fb04ad120619f8b94885b109c9cf4425833612520a4c7950f3203ac272927511463dcc456814927550f369318ca08783296473a91a914d50e1e1c38bfc87572efc1c48a7286df27ec2ec8c448663348c5a4431189f22ba2185c7550e8e285a173c7231f9a061a132cfe918a508d61e183cd063e177c0c4849d126d061e62b807f836e1ebc3918c4f0e7201fc5df931513f6301c62682351896174c34d8767188e214c3088c490ece24440c3908080ff1ef403f41df8b16077a12dc57f233908d61e18492838317c42a141b78f6a1c8a090c4630dd503ee2ef93a480ff315c39187c100fe03ec11a856703b103ee3d780fb0eee06dc603812100fe1e6c48b88632476060c49985db28121d9c39440fb836e301c090807f17be1a143d780fb0ace070411ac1030e7107064f48767248a2f6c39982350bbe1f2c9848bdc81f72f943b889e90fae479c2ec80fa836f313c2d38bbf00fe048460381090f5e06dc2b385dc836f1ddc3cd891710c648ec0c189330bb60dcca0485a11895048634d812110c906160e0806f0e41048678a807f80fe1c8a07dd4f129da409c37a83c080ff0a6c17383ab0242334c67f8d0b17ce30b43be83cd030a21ac969829500fe288c2eb93390dea1bec37c8d052666342203fccd30efa0f340c2886b213e060c03f80fb1b5e499467b85db1b3d03ee40680fb02f1061649f87ad0f66532493185d50dea341468484b7198501fe1e6877d213e4b4c0c1829500fe173c2ea8cf7198636bc12d8ce11a121394931863d04ca24da03fd0831222249c2ed8f73115649942df926319c21d7c684807f009e330a090c3ab05ce1ed4090800b0d1a4d243b881850d5606dca8185670ad6337c3c58daf0be2470c2a141b782424d243da82e707561a343b881852966175c35587d50536184466f83cd1222420c0c3c861085906163ea83cd0016))) (q (ReplayFast.packedGroup 6 0xdc21148fb91f609a41378e0691f7380c13f8f1291e323c41b483651d4923c674b8f168c47163c3a78e988c374ae41ff43c38c36188a177c3c305dd23a620893968a6312ac298479f86be03fc7e6811d05be0b64039808b0f3d239e13f827b04de3bba45fccf5117e2882468c04d02160d7a1adc40f06b5231e67a899f1442337c67e8c2b0416178c3b483c32201230e3b083fe918330cc14c8afc917f30ac5f2823519d5224e6688be518564bc4575488f99ba333c9348cf291134e5c429c88f06bd054e356815281cf039c350863b01d121263c7858502660702422d2e1249a167a40ec81d1a3e171c69348398ba2172c2ec8a3e8fef32cc55e8cc688ef1eac23b883914491a063208701037a14bc34047778eee17642e589cc8eef27242e68af08eeb03f4460471f89e222fc1f785c28e3317342e58a288d472a6c2ec89c08abf0cec1f08a568a6b4a5c52c8b7685ef493ca3482f70f3d14163b9877519010f363fb8a6487131dd42b791e686bb23b40f34333a7024884079810123fd01160228bbe85eb14d42ea85cf1a510b9e48c8892808b011462942198bae27ea022cc8b008a1c7c173811d823a03fc0788191082220f208ec35d023a1d846b3411d86ba04743b0894c839f46ec35141b9843642920dbc583233901fe3c98128808b1c640e78c8b008a1d9c0db871f00fe22a4a50885311ee24dc9cb8f9106b20d7c62a88cd0eba0fb417a81b880ff1c7c0db8719008a1ddc645807f0f261d9c45494a123ce23dc484890f0712240449b88d711e2157c1998fcd0f7a0d64422832b079a18f424f8f890a0a316410c8c728abf157c53b935514e906de0db88491f9a1a6a429c7bd008921260db92fa908b31dc651935518cd1c6602281cf1916211438c40458e3e01143c988e710a5200e05782de8207479c4248dda808b322c0818889008a200c541877700fe23ea444c80315061ddc03f91e710064bea424c76711ee4ffc65c480382061e4c190c1290f7d040e3bb807f06422a0c8f38321039e040c645807f10063f3442448038eee1e6c48b88031f9a2222401c58311850c8608188a91915040e03f81030eee1e4c5b5880323d20c845e04103839e1ddc645807f200a2a0c8f38c8b039e401497d404582060112461c76702064c6c463487b8baa2bca3a0cd490d8e1d02437d13523720b7a133c0fd118a0fa20e7c777118621ec0e7871f11d2322c6dd807f0ece1e6c13389168ad739844fd426786be0d649cb88d101fe2a9c20894a0839f1e4c38c88fd039e31fc2af8c7109ca15ac1998c9f120e328c98d8b92839f23f438c88c30eee18f403f8767188e073c48b879b0ad628047e683590bae222c1958267093d073e0e784e510de3f3444549078f7a21ea0e7c63d039d23f638c887b11d3077c645487b91861ddc38f88e910f523ee3b3879b122e234645293971f9a0d641af840106720cdc07080ff0036146420889ff284e495462c487b80fe3dac3cd89171892229422088d110f523a638f88e7a62a322a022c04506ba34b420d8aa691a30d7c7e680e10a26509a463c63d11aa242c9a284e3264d23161a082a7031f0eec1da818e8b4f0c6c2d348c3991622a438c48c1843a075c034927f05e6162c426d3470a550d6e426835a917f13c45cb940891734ed433848b78b32151245ad24f017651a2459d49305b922b608380f523fd10366f48c6111dd0c76045831d081a0b62450d4dd1cae090455a44a397e62fdc2518bf08a6b344c2e88d52819714d406589a6913f2b2463b8c7303ce302a44ec31b1129073e98d890a827f04fc947914d011207c40e743d787ae1a0244dcf6f11330a9c9c54895a30a0b7a419c833144d011699881910cde1d840224871987e3252426c76310e11f4642688248d1f190c3e843098b160c222bac5750d1d0fae3bd83ea84bb0f1412e41bb8bf206ea2dbc2f91f590eb61d685b6851b13cc146415d82ba1bb2449c76912110e2e00b838a912339944d5488f806e45ea446c6bd278d06de3c981b691175094606488991120ba4a13488998120f0c4fe4887a1a20baa442c313051121de033932e8f171e2c3b08877154d220e16f84b305b92206a34924f09670c4c15d44678e1e119c0488117096521fe189828a86673524199487d906e0dca43dcf6b23cd01ae035803890eb173c63b433385ce21d4199878d06ee0dec0fe8fcd202e42c40b2828890eb21d41734877886a1a7243acfcd06661e341bb837b03fa42c4570901712520a22173c79305cd21ce249835e90e30cdc24980e5154d21be6358e6114010f3671b83cc90db1dc402591e690b329941e28a5e90ab28d45ab484f9eba2d32426c057062d21264248c12909730645ad48498786281a423c6f907c91aae3558aa50ba22a5a422c10326110bbe27485e905dd20f6553835890770a9c11d48398b9a343241ac8350b9e175c52348359aa2174c51948338b8e28a2418c831146e174c6aa48318b9e175c525482d96ae0f1c504480587b2089c10145c180d253e20d0c1a1100217043b18d60900306842e147ff9cb626d47208eb48d5320144dd46a3822e0d6a319cb7116fe17545ba410591520f441ae810501a609e21e8c763067215121e4c35906be041455343179ce60f4455a42258ba617444de40839592302c0418c7480ff2004112807f0f2603740db407f8ffe) (q (ReplayFast.packedGroup 6 0x16240c3400d801a0d7c02a917b006625740138359066a0cdc442809880ab00341ac8763066a0cdc1af80270216124c02a84cf112a0c4c9b3809985760b7202ac00d06b20cd44ae889d06721efc2c0813d04f100be2e98d1c801b3f3402a802701320d7c01783d9008a026c3dc857b0142003405140a187b2089c4fa8e0902b63b7204dc3d9008a089c04d80a1001a028c1cd80bc814715ec020896512f625d44dc8dcb1d1d02661af8055013200be017917a8133015440285990736026c2c9878706b2214c8bd87630066026424880a30aca14c414440a381460a2205ec3d9044e1ebc220829b046a246c4cf86f9133902664028227078501567e6835f00aa02643dc835901ce061a04cc05506be14840e2809880ab3f341ec8027044e097c1af83592662042c3b1875d066e21cc3d4805501ce02f408d804d225a02e405b8089011a4a5409c91bb03b6148c630840f07da1c7c4d2854506d5046e04d80a081cf1d8c40a8522817b02f47db819e817b01144c7409ba08e023c04480aa80ab0d643b180270eba1ea4998876106be042c1ec80450a42039c026912d017202dc044929502720154910811b111a1b2415a89f51e8e3c8472280bc80ab44b43b1875d0f5202248dd83d9044e076c94a80b70172159c12f80550f16231c3d7820f12f901561ec822703b64a54044825f0dee1b2c2c0868d0d5e01541be89430f62391478f405587b2089c0068abb179a06cc02a814b0df6026c76a82bf1da50df610785a51d4e052c76f40e786be14841ac87610cde0d7c073827987b2089c3d7823512f9043e36187be81cf45342c08186804f089c013835906be1d8c3ae8761066a257444e837d22f6214c444801300660b7416f82a50632039c08780a1030e110414d8fb71251043e8a6904704f2024421d8fb7030d039e1ec822701ce0f0c08789d709421ebc14d8235125112864958490878713641ec87af046a26444c98145133210147994235846a056c0a58de0846b3a140a78dee81cf411c66c84910ace528c11a83c3189e311462889fb18aa039c6234235a946164c2a58547190e1664361946d27221bd49ca829b123627ec2508c07189a08d462544a197ba12845dd437d804e0d6419a8763066e0d7c08587e308ba1d744ae83d906721d8411388d112b604f42ff80a1001a1ec444a837d12422d9c74c897292bb013489680b705bd256e13c83f5086610d414148d186be042c3df87a30ded20163dc85988e4f1e1c13c4717954e05444ad470f8ed2484a381c08b12a918164c185df1309117600b870281a3023c0448324804f3f34013885312ce0264013835f22f600bc7e683d9044e03448a6859304fa0284006837d021e13640a28f4286fb17fc3d88f4881a3009c429835f22f600bc7e6823306b20cdc3b0875d0ec603441be808b0112023415981cf0272117408794a312ce3f3437692650dea176c3d7829b17f1117676486ed0b321c74361828e87870a6c494437d81f60df404980aa86fb0254699828881f7023c055c3250511009e1ac835f004e20544b34027804e3f3404cc7b9030d009e1ac835f01a23f3419b84930e1e06ac08583d90ec2009c0458089011a0acc09c860512b601e404c80ab0f62250c0068e4d1e3e0b1c77f40ab9f9a0acc05581871f6e001a055cfcd0566042c03c84d907b2089c0ed84930e1e181412f859701f61c7405593d306d706cc3d7820f841e052c02a8e9d1d520df4751420f9dae3b843938eda8367169474c8bd081f71b0c37b40ab8e9e02aa04cc7610eba1c5c1fa84350e3a1bca013c35906be03447e6833709261c3c0d5810b04660f64113825f11a201c41e1800d08ba45342ff87b11b9a3b147268e0b1dfe3a9c76f802703660264835836b041e03ec4a5445d86be042c1ac875d0ec603443df85810a8a2d0c6b743c386be0d6419b849312ba23441ac835f01a23f3419b84930e1e06ac113914d0bfe028405588050b2e16944af845d0f460f0a4afc7c30d86132a4aec3590ec21d743b18fcd12ba0fd42dc495d86b21d741e885810f7d1c3e231870e92b71d844798aa692b30f8400d495788ba16924aac2b3000d1c0e2318a4c84031d743b182010e0523ce22c86f08d5f2fac2df44a39aba4bfc6ca431f8946354418f8d4688bb11743ec86a111e511763ec86a10d5d1146228845d0369250e4ab894312b2258411a895e809b0134017835e92a733ec680907b1a0d253e52a8cc8889f2c646d4844f1801224e4498d06889f35746de92f11881096e2bf825b07da113a4a4cbf31a8628bc0c485e089432f5c2508bda9283250413d826f1de124ee5f2893b17a9156e2ad8564928b374c13787fe928337ec1318e008ab7059c2ad4811804607ba407d129101e04e20dac1b5002e11aa188c8110622006a255d37505050d6e0f1914a821304241ad448f89b23f14255848f00ca137a241ccd909b2005c22b848308a206b44a0493f9a16330c2618cf6828b267c4c884c3132d046e08d810b028924ee2618bdc924b330c4928932833f265c4ce899f129226644cd895d0ba6067a498d46b29cd24be22c883c925b137c25793eb107924ae66c829d20ca474a494c99f13361bec48d4925996e17a465a492392ce3184891492189b20a749f5491b92f225c499c8948921b098c7024007800e1bb217fc2ff0565241e34886ec91fb) (ReplayFast.packedGroup 6 0x1e8c09c40218536311c49388ab004104fe00688a9009a164c0448fd9175504f6361925e82730fbc4b38186826303c493c869281e31af40c34027801a0f24006802700871ee40784027804e003425c804302621c5438d868b02d104c61fc80bd09720a0c051c3ed180a10d47db88a90b25010e006802707da30141fb80bd07b204c4022871513ea10d405180428263009c1f68967001a22a4098801380261bda098c0270d161b2a05ec3f50791009e0068027017a1ee439883c91a7e061a085c90f04564b8c46c8508817b003401380bd0f7e042c38a86c30f0a1c541e4864d0d31042e1cd810b1ad204242118019002e0fcc07b840d053a493a085cf53079219440a888f2817b009c05e87b9001a009c05e80f18252061a05ec00d0792116422b87150f7e1b0c3c28190814716f42e184bb1015009e05e839b004e00341ac80a301d33c5420e40e78116023438e40a38ec61d8405140bd8f6a0032053c02d02ea075a051c3ff079101e617d8324804f00344548027001a0f2400c83a128ee12d403c8fa7112901e61ac875d01464d6403c40a3801a0f241f79397030d009e013835881431da40d94027801a0f24009875d004e0f4409f83ef180a0f6413e87af06523a92013c00d07920fbc6029359004e028425a85950c0e17fc3dc8463042902863ae800d07920fbc60283fb002e12d445b880501421c7438a808f08c64262050c75d00f31b0c34c4027801a0f241f78c050b261d7400683c907f6004c00b8565190e009c09c8089166d0156024822102fd0086328830d04564bfc27183ff08c60832006cfcd001a3d5c02a835906be1d8c3ae8761262a0384010866b135235249cb839b023a1a7c41e840107de0fb40509219050601e437a8091097612742ad917329421ebc1ec80a3188e029c2f093211d2a135c12740a797ce42cc5ec40a38f5e1a6c115902719a502867ab811d01060d6419b875d0ec612cc3cf407980f24862010c00d00aa0d7c15e83d902860d1c12f81870f72028405187150f5e24c478080211c1a05947548f1b06d22efa051c00d06be028c0c340a1801a3d5c02a80a7107a0d7c1ac8337030e1eec085849d262a04f443b875d0f721d843b183d9125e23cc49693eb054a039c05e82830802434404887990976156c8b980e90f4a05fc8dc87af167a028467a81310ed603c426b932117b903c66bc80f11aed04c64a48c3081e3222ca8240e987b21a6c31188bf189e17b45f040e79f6e257c0b881670b1e080a053c00d00aa061c3dd8359066e0d7c7ab80a701060aec045808f0126062c91a40a7801a3d5c02a808306be0d643ae8761262a061c41e80a3054a1ee41ec841d0f5e029c3d280bd0dd6118c1fa845f01ce472c14382de81cf097c144831921da039c2ff874f1dfe3cf479b8f4d254a3c62073c13108d902f63b087630dce46bc38e40a781ce0d7a051c6c329163eda050cec31dba3a9479488f1014d020e9b582d88087164440685ff135a3d22010c02100861f4c411824b1e3501e614180910976073c2e2405581061ef40068f5700f20154474883c80f3003404181df04660f647ab807900aa0e6c1af835901e21d8c3ae8761066e028c02282b90a6e27d46a48715056a373c7278f211e0224441638f73257e2c8204dcf311f96534c667405580aa020e05e87b9001a3d5c05080bd01d204f404d839b0466020c7db81d9013602f40068f57014203a409e80831f6e1c5411983d90ed2243c3e687af12620d7c1ac8ac51e0203c43b1875d066e25643d487a5117e3c8434f83b2827b275c1f0883c8107003405080bd013604f41cd82330106076671b829b19f24b7467d41b38ed637244608d5a833f1d3c4988f4c810702f404d82330ed21eb44358909114e003405080e90b0e159c1af835901c203c407f833712b2020c18692ff1581020e0418bc2827b1b0c09e41918c9a3f8434c413da9160d7a074c0bd01360f64006835f06b203fc3b1875d00f21ea43dc80e91f6e1ebc08dc71512622b147808f21058e393a074c0bd06be0034073c1730f460a3a04dc00d01360d7c1ac80ff0e2d026e006811b07b21ebc0098651002e006400680bd013603a41cd87b909b23edc050841d06b21d8c07389550bfe1c9459e8cef0bfe1d3c4a78f3681d33edc3dc87870236006400b80130ca213e44aa80e70b72023c04983f520e1026e006811b07b21ebc00980bd073602843dc8017001a161c2b3823306be0d6407081730ec6039c2ff809b01d204f43b586d11b9904f6a5189091222229c7b987212992128a074c39b083a528c119813d12020a6c47b409b8bfe0f641cd841d294608cc3b4890f0f9a04f404d895703223bfa04dc09b0ed224447b9890911ae03a20c8c5ff0cba255c79b40e98cbe0924a64831f01d232f209ec5ff0736004c03c801700320f6436182930606346c48386f5117e1d3c397872d1dfe39341048f3682370d7c1ac80f101fe2632085c3e121ed03de37882ff0dd502f61ac83370ec21d743b1800d06be03fc07880a1017a061c0518b4081cf2934231883c817b01140c380a392ce31842dc40a1a62a003204dc7690ea218ec47b830d126e0c7a04cc20b193900367e6800c804f07c4407400d804e1eec0064027804e22240c34027804e076400680271f22148c40b80558f76061a013c35f0a42042c07b8191001a))))) (q (q (q (ReplayFast.packedGroup 6 0x3a640683c2819334d407482e2804f0a6c413879301920f9c1f1817901920f9c1f183f51b460bfc1e9833b12ce412c3228d350ae612ac018802687eb0a6c2a043e792ce412c3228feb0f7a1bc49a78ff087c70a6c17f88271ca60f42064c64512ce0a6c413879307b21b6c6d180c91fca412c4aa81cf011e06946d785ab079103263c9829b05fe0f6436d8da312ce19144138793019205e60bc83c881930cec3c78d350eca12ac04880c887b30a6c17f882711620f466dd83c98ee2528441291e687872ca459694f327410ece4e5902509790e86277921107462f3c2098522867313c419c43698d9e0da21cec03b0cdd0e6e0c093cf02ed0dfe15385f085731af414542b7867a08ea11bc31100361d8c21a8564841b1e3481a82b9056e3e1c3d4823701261a941bf8551042106fe4ea838f041903562779227040e0352086d309073a13bc2bf80d581aa06fc08640a782e6029a1bec293136600c4338436b826605f49768031168d0da67bf866a86cf30f41bb434d8266161434743478ece1dc4979433991221aba19bc1ff28110cd658f89051ede006c29081d48653106c2098905003614840cc823e864b22b46bf40db81b61aba0d4c45b2592014c14184bb012206a218fd371006a050205ad303016a05ea17fc79305eb0a6c39142e19666298a073c45b25920a0c07384af09910aee1b78372842f18dc25e91f483170aa410b408b8106062c04582ba822f470c8578116858f44940eb42bf825e480a14dd195001a0eaa13ecfa506cd09e68ff856c849f160c919424b8c964d7211ac5d10b9e2bba119c689121d08961128a450b9628aa112c5d90b9a3492110c4e710ad083e2768878841b08943514209880a4be2101c5d3071107c60a3848c831f0aac0c741cb89fe115c2e185bd0d7e072c8ae848c83df24dca6441df9676466c0e941db8602056a0ecc83f08f1073e4aa8093095507363af8651262506d671e8e5d000106ce592849f1635067e3b391e70f36508448b891908ed064686593d8830f1e6c48b88d5157e49dc6804121824219a423188010e16181a0b4c3cb204d047e08f86ec82b72cec74885be82431a44090801a82a339e483d414d9f5a0a220a5d5150b92175468f400da32a00320a2cb890c0504fe31d8682827b12ec1414139913e31d2098d4a311ed046e6468c7313120f9c504410f9822173c60541098dea4faa082c34d263102664c78099141d03ee291820721c103c6322823b124503a62fb84aa81b31754a4240bf8c9e20ea05ec50f171d02ae92b89350dd5028e05f91ab220a0c92043c525244e1d6c57c40659a660c92022c093004f02340554021804e3bb2006c00d115200843dd873880433f340104043833a13f423185c2804f052c7584021801a00841e4402382921c0417a4021801a010c00c8027001a00849f580231102011469f806502121ebc49883d91e9e021c6274065804e0084006804500461ebc1ec8d3f00324fac4408c0502a2028c227806510123c82051d3eb12620f649f58c05003222047a78087810e02863508c50810f224c67a4045804e00849f5800d008a008c08487af07b224c404388a90b2609f47a54087a7d605a43c383ed00321e8c08240658df23282022c04507ee003405e8027004600849f587af07b2019494585bd033d01963d78045004e00849f5800d00322204011815108660f6400680bd004e24c47a0888108de0d7c454811b00ca44b40e681cb01f602ac26f8ee1134a0b847a380871e9901369048db8808b06440068027004600849f58169180a1ebc1f183d904be0fec22b8483009a14b43c380451262383479f8f3910223d1a026c02707b217fc0cf4045802e0064006813f0209008e013810f01b200846a4800d030e193409e80bd07da123c2444021808a00841fc83ed004619b40068c05017a0fdc00c802701461ebc09884d907b20ae40508e771262135402687ad1e723d1c62785c310d6253c49d8183247616ca051c02107f2003405e80270dd5011601083f907da008c336800d0146061a011c00d0042009c05e8023029a0114454835f0f5e0f644ae84d90032220c0e689311e8e3834770815b028901160068027004202f41f68023029a0fdc00c82b9001a009c0b4839b0f5e30141af83d9009a046c0e585c280471b0c078402187b200340108045004e008c1f981b301d227741cd88a913ea0ad409c40e9801a03a401141b3827a1efa011c02303230d640b8c763118501361ec84d9126201347a38f391e42311c62794d308e2308c56d4169808a0f644fa86cb056a277445481398b3215ec7a54131915225741474023804e0ff4011813d001a0fbc602802107b204c41ac88a90eba257409c827d0b261ebc4988f4a82730fec0da84510bfa10ac1444131804e0ff4011813d073600341f78c0508860084026c7af07b239dc26a8931188e313c60794d31e71008e1fe8021004e01144fa83d909b204c415a893f1e8d008601386510dd6008c09c800d07de301401085670f4a1d743c3926704f90086011800d07de3014231828f004222a44ae402192ce1b5400b802d09aa0084070862a8047009c3288139027a0fbc23183fb07c600640068169004622a4026895d0e05008e26c800d180a0f6412f87af00460d7c454872704f9008e7a18e091e763cd401181ef0a5a17fc3a78f4882d3) (q (ReplayFast.packedGroup 6 0xdc01382ff0f26010c09487bf0cde1d644b3808b09020aba045c21d029619ba021c03712ce0a6c41380430fa21dc4081404380fe00dc17f83c30536141401b896705fe209c045833b0085022e282879b122e23b418b8373009a175409c404d83a23302021c8270f36009c14d803712ce0bfc15d818b18ba479a01bc29b282a00dc01382ff1b76013441b4037853650543c980ab0086412c7f28027006e100417f829b104e1e4c094821d009a0b8c282841f136631843cd83f10d9e245c431808b014a31744328372814b08741718c6101e217d42e185f3030610ac16c829516923b8c603408b8a0a1e6c48a8f73122e23b445289190ece0cec0ac808b23ce311c048d3a10a324ef41a88b8a80871e4c01381290f7e1e4c17f8027025200dc0ca864520963f942008827014a0874282809105c61e6c0708c61122e486414188a5097619a462e87d6806f0a6c0218401004e0bfc413807f006e1f4441b81030ee605241b18c72806f00dc6dd9415009b087406f4037806e0c5c8258fe50802032410e80df0a0a479c02685db18ba0b8c078cc610f29013607885d5009a3dd2078ccc11b2e319206fd04b0b0a04cc895817b00621fbc4664037867600dc6dd878f2196467c466803503ae0874a0a4037a0960cec136840101be00dc01a81d7043a4c3c0c580c881bf0cec3b3919f0ede1e6c48b89151232062c47688f71ee6022a03fc07f004d010e3c980f10536009c0948043062e19148f58401104e20dc06f80c98f260322081c79b0206245a078c79305fe009c094829b00860c5c32291eb0802209c06f80f101931f9483385d506c5010e02187930157009c09489e08087009c17f829b104e505432280ab0f261ef419d8401043a032402185051b7612ac04692e1058e038462e879b122e229428c884f23cd085e0348d7283a331946048ac703ce318a0d6c715043a40146ba80fd05e6162c69684f50a5610f4235841b03ae2114803889b035a023c92481fb042d052e324864703a2088c077801a8117052c0458d71197d0b8e07c868485770cec9c3819d04da0f541e991812096542a157c66f117219248ff80691105088e03481eb05ba0ec41ce41d183a2075c0cc81bf80d247fa0c5c9151ee6245c476851d1ae221520aec9670826106c52b8645032a09cc19440f18ace19142d580ab209612540e740919fca19140eb81d100d2492c20f921905060fc404884bb150d037e367904b1fca25540498d3305060a240238c6081171eac2ea87f68087010c4669398808b087420d84131aea03f42c587ed031621140eb4027853650543c9808b0f7e011414d82ff004e043441380df25f60dbc074c5050ece243c48888e51ee63124629868118a1037e17f829b008a009c0868505104e1e6c48b891511da3dcc0ae82ba808b009c04582ff05361e4c8f589670c8a106c2098a570fda1b3c00a84c504e603c406f84ab01220114901886906ea0ef43c840df804e259c209841b0fda005417f8a57011603c4157829b0c8a1314139810d09e2056c1ba91c32812176c1b788250a0a1d9c62a84790df63142045c02705fe0a6c41382230f7a022c54187451ed603a2045c29b004e0bfc11187bd1ed61414413833b01be022c185879b01d2245c48a8b3513e620b2045c79305fe009c11187bd01be0a6c413808b0aa61d642ed89a920022cb40df84cd0ade3dd4380882d06e5037e17f8027063e037a045c33b09e235ac30883070c8e022c8ff42a38eca1f54292408b88360a8a019c03301150a8e92c924107d2165a0d1c1a30e3d088e2c183a0821b4b7c08640df92ce104c20d8a570c8a47ac11182a3002a13d4079812b01be0dd494486f1098e3fc2151ca5704e6006a111cd6b00361cc41588ff0818713445ad40278536030c013850529420bfc4138dbb03831e6c48b891511da3dcc0ae91e6804f009c061829b29420bfc413879307a21d140e083c906e507061518bff04460b8c18e81c087a30a6c17f80c30f26009c19d8223104e0f441e4c8370186009c17f829b0f260f24a0a43d1867652841b98b35105a520c2aa928529e10d8e3b388f7122e48c43cd42238e8211f436d40c38536009c18f87452942209c06182019b760dca074c50523cd030e3c980e912ce1004013831f05fe0a6c41387c10f7e0d8c052822301ae1f942b387710f361f3c06140e992ce1004013831f0c8a0bfc14d88270f26368c36d80ab01d211f44588ae10402480c08f431f863e259a1e4c34d0cde19ac82584690d9e394c0bc91cb1105088e4b38645063e1f0405283630956088c2fb8637095e122a1b1d1b71b5e13dc92b836303490b8e3c78749007607f461e80c5a1620b62061c519277a030c062894a83834764337415d966a1d14358882c814b19144b381330f1e16140e0815d054a02ac17192ed1d220292013c027033f0a6ca0a4027853620944138027294621f2013c3d90796009c14d882505fe209c3de83d10f1e04cc309819f294224c43cb876725e5067e3b8819e87870d343374179826616140be40e99b7652841e14027853603a401388270f26528c412857b06e503a61ec802712ce100432282ff0536209c05580e91b4605e43c7813308fa1d8c19d923724de459c7f841798f2605e2074c0e90f1e04cc23e8763067648dc9378ae11f7e3fc2074c793294603a20bcc80d0791) (ReplayFast.packedGroup 6 0x3f40dc404b8f26195c36587bd039a03740ee8dbb0a0a012c622852707c507763c981cd001a36ec32b86cb0a0a03743b4879b122e012c62282e910da1d1c0ee404b8f56012a0eec2c11699073603086570f261b2c2e0831b0f7a03f40e68f6b01fa141406e8c5312a21004144818b0a5605b47be41cd839a1cc40ee86eb0cb215f208ac7c30495018600687930a7a003406e839100c21e3408a804d02ff0f0c06b817f03e60f841e98d7a83e70c4c3c684810512011c52c855f06022c520bfc00d01ba0f0c06b82290cae05fc0a3808d03e60cec2298118878736ec98789170ed24bec47b41f381ba36ec98789170ed21d141ee886906c607ca1cdc24b0e261c440bf422981ba36ec98789170ed2023c317812f0e8a0dd47be815b03e7035c47b417f828e0254215806701810456030878d090200341c887930cae1644026811506260c641438169085608a41cd847f11fa4f148f1849082d318bc0978375233605fa08ac391001a36ec03087930b221b0402686570f1a12041448047022a29640f9816907ce1a720b4c289008e037437a83c302d235ea1e1d13f001a1d1406e8b150abe0f0a1f3cf9f110d01863c986570d961ef403043e38f36254448b8c83114a4e8463a4061801a0e4422086570f261b2c18d804d1b760f9c030875907c618bc16d82ab00ce047a030c00d072236ec026844107ce12041f1862f287a0f4c03043e78a0a03740e04061855601847fb43e3801a141406e83911b7611043a291e683e704bc0bd81f306e90e461c886c1009a27840d6c58b04221e341db83c906020f8c19d81ad096e1d921f1c3dd233604bc1ec430181260c04a7043d9a8b605fc1e8c04714ad0f2658a8869067a1f221e1c76907734c3c4e290a8874313c41f0837107d21cd21c8c7930cae1b2c3de804d0cae1e4c36583a1138a13c428280dd1ed60c6c1448049008e0e446298951080249640b985288743013432b879307421b2a1dac06d0202105c01c43b1881e4fac22c861a82e33dbc00d8635081e4fac22c92b902e10e860068f6b0a0a037418d82890092011c0e08391a7ce0c741b7c33d09490c767b7854d02e605b414683751efe006c18e8b3b09590aee47089370575012e025810286c74df404a40e98fca419c2ba80e885531d6c3ac85230476100414a8b9e854b005419e8bfc827b04f437540cf80de22d4a34924f24fe074c15282a91cfa033c56a848c85831eac1608c0a868f31b42e38c6e834348943af81a08617084448242ff9212183c3874085842a021490388ee85ab03e445d41a188b64b24980819d034219ea160c3bf11ed04e609c932284d309a47b2429b8ed209147c0405189e201447f3406188b6014c33f875f00c109f693b844d11a5096e25f9096809b009c62782ff232a0132019c0331165013697d804c8403235448092a8809b0134622413986921c3a026c04d150604e20d3c2df0f32477209cc04d05fe03741b981391ed5067e5a98389169d04e617f819f0272069c9084139809a0bfc06e887c81d32e045a9404d85360dbc3b382ff01ba0dcc2b3804d0272009c100941501d235ec12d83cb2102176c3838c490772312a074c0dd021a03a2138c49f25f2329a074c0e906e508063b382ff01ba0dcc2b38201009b0bfc06e81390ece528448488d7009a52840f1c0dd06e6159c6dd813308fa429c0d3c5db03c501363f29355009904e61b782ff034e09c409c94150582009c3c68d7b04b60f2c13e42c18ece242446b80dd03f109f616a834684e3069c17f80dd0f2609f418585d909e20adc1c889ed13a21e441f480e10ab20dc419e8a09098a18ec13889c684fb1d9c17f80dd06e6159c0d38201804e5054100825b84b60e8a100c10513f6301c62482ef189507e66288b4905822b120d3c70505fe52840d380dd06e6159c1008849026611f402a87630ec2121c13e92ec83c71a1c84041a781ba18a41b94139867605049b8921d23ca4f9c09c800f03f2069c0f185f308c21b4a1a0c64b16ed0ca60068b4884c324dc480826117f50c7e31d88d711c6305c93b431d811e0bf408f4307848a42b216ac6f504950aeea5f852f271d02e605c84dc8573194c13942b789e21172157c839106506b632781ac852f005c27d418ba00a062a136c64f056d088e2e38718842313cc26741d5802a07520e8c769207d06b61a0883a831725a436e406180c219e433b415d812611ca0accfd50aad052e3638296827302c416a40df80a6078c2324007855647b41da87c3000d009e14d80271a921c12057c0af23b20e542cf40c98b62507a05bc29b05fe009c01b8704815713c45bb407f8ee20cc48f34043811a4a54108403788f61af415c920d051e02dc03c4027853650543c98027006e010c17f807f064204a40d6407f81fa34b46bf841b14ae04a432284c50fda1efa026cd6316b1010e0cf8037004e0a6c413900501fa141403f804312ce490429581ad0ace1f44022d36123cd010e03f8037004e40140228f6b008606b2022c07f053600dc0139005104e01140d680570a0a1e6c48b88ed0fa2479c052804c808b01fc14d8037004e401428282ff104e0574021879b122a3dcc02280a518be316c631873b18cd02962e88c4c808b141418b91e680874014022403785365054021803705fe36ec1e1883680870a6c021941481171d6424091fe8087))) (q (ReplayFast.packedGroup 6 0x22c4729847d1efe0f2c7f5810f065624cc40383a7074a176c37a81830b420a6493286ed191d0156047805481670cf423e4055a00a0132022c04500aa02f43b890191b76003402580dd0f36245c0c580c101ae086406e879b122e23540258ac90d8a4c9463a8401266e3f9c0599029202d062e53b86a91cc226ea060cac504821ad485640bd8e7a015602a804b01ba36ec0f88055008a2d2402580dd1b764c3c48b88a511aa03040c58ac5066202f412e418b8ee203746dd930f122a3dcc3c6804b159231ac1228abf18ea092c37a8dab2756201c63685db0796116c3fa40c181821992084c1a1013d03060c5865e80ab1c140cf87bd00aa141406e8f6b0f36245c02581cb104a1da406084010212067c0e58045009607da060c91711aa030433241f7a4b249040b9828f05121cfc8bf84908183245c46a88250cae0b9c9d888290ba6325a02ac19f0096072c412804501ba1da43c686c10902015406081f30ace0ee20cfc7050096072c02287930cae067c2c5817f8086051e365828b051e01c40248525235621a2038c28b051e0ef402491ab06e9010e2c58563067a0054108878d07920edc0f9945b060204bc0a38371067a516c3c6801102fe010c8d580710512431c11c419f9ed603740cf85050f36245c42888d50096072c41282010cc207dc93b875301c20d5c5ab420181ba012c0e58825040209145a98b4f04062742100c9c71596080c567419f9ed6012c0e58825008a03743c6848103e62714100830701ba067a100cacb07122b3a0f9c4f1074207cc9f4837107d107ce27883a101ca0cec29a41cb8e0a01140e587bd009603740f181f283ef49dc3328855192e100485692410b8e32320f9cf6b03e314143cd891711aa07e20f1c0fd051a1e34360812514d6120432785388397072c38241df8cae22820e5c04b008a2784001c0fd0b16087417983091aea158c295875f009207dc0eb8003013e0ac437841b781fa0a343c68171082e120401f8a5914ae09b458a837b025e05fc04f820c82ff09b417e827307b901160bf8045036e03740258dbb00fd062e3a8818a836f01141608dbb01ba012c987891711aa2294332865f0ea208a40c5c24506a61454564417fa0320132022c04500960134086c21d01fa1fe418440458e7a04340c585051ed6012c06e804d01fa0cc43cd817f08024904022418b80960134382818781fa1b0414780a7010d05fe48b88d527620b9c3328c630ba22c441228ba082e31e3407e818b0a561d7c3b184f31efa21a42ee816d0602075c33e8288821b012c32b810d009a1c14078c78d090207340bf828902e2061c28d80f105c605ac2db837481e3453c80480fd0f1a2964210853506da4fa494d869d01e201e417d84bb016217ea0c3c0fd1f8e06042db886882ff03f40168047014e075c7e390c71ef905c607e818b0a561d8c43485dd205a46aa086c7930096195c365804d0e0a03f41478047014e21347e341038a4e32f2025d19500950156108878d00a9012e0259414816b02d40be404b80961c12060c78d0b16084402ac3b71a41012e025854300aa012c060839f02e1030602a878d0902012c32b89e1018208743ba810305aa296473a8fc521a23d4a081c0c10cae27843ba841d0206011c10b410380aa278406086570eea36ec3c684810096037452c87fd1cea12e40f9930f08560e4448b40c193c201543c680dd009a05fc0d6804c80ab1c1408180c10266161402a804b021a08740f088f50bf221fc04a410d82060304086884901ae4bec0f140c182061ef43828103030e012c06e86570eea03020c3c705009a012c06e8187018336ec987891d0f9a315462886fb14c24aa2033c4d300ce0c6406041878112012c081858b04221fb452b84a505160a3c1818187080231546288931040218020c3c5230fd214aa0b8c47d07a20a3a081c1030e0904264e288f68207278418d804b051503be24081708113011c1da404ba32a012a042c089025e22f2025c705010a1ef432b87930d960214025800d0a7a03a62c28160810b00343c9853d009602144f0831b01d220dc16f82d900da0374458847d0796295c1d68109204d03a6042804b001a1e4c29e808f836e0e8c908840f082e295ca084085801a03743c9808501d2021406e80ef0d82311400688370ee20ba4081808f069e2d82047c00d011e1d1c0c340ef809604cc0428657083a01343c787930d96516ca4788b109023dfc19e80ef06260a1c10b8e91046d03be32b87930d96012c099945b067a3dfc3c784811162523c5708289008e295c11b84351f7e1a72047ce7710ca42b2042c04d009600343c990050a79012e0068793009614f2030c1cb0035012e025806105a6195c3c9804b00c20b1c10e927f01de0b540ef806f0d961e3452c808f0736493c44280850d6607c2163c2d30f7d077e143924e811f023c317812f03be0dd20eec06f01fa0c54163404b80c2003406e865700961e340ee87751b764c3c48b88d5114a07cc16086650cbe4d143a88391063204541e1439181ba1e3445288d5001a36ec1c8828900920454160865f268a1d441e1cb5906a6145463a43918cca0b062938c4484532d7c2ea8b6083e7037400687930cae1dd46dd930f122e24643b4808f0c5e04bc1ba8f7d0796056c43289251d761fda0eec79300961b043df41cd81fa04bc36f83748373) (q (ReplayFast.packedGroup 6 0x254a087c657001a043c4a989310db1043e32b807f0db248ac2e98701105101fe5ac824500fe2c8a073c55901cd02c632b80950d9602c404ed2450b1a1efa04ac78d013a12040f980f728c204243608125012904263df80f78b1a3eda078c0b3074610d41f440ed893e195c08781b280b3195c000800d104a01ac2c687b90f1236dc7db869f01da0404077802f01e2148c3af87631ede3df40b28769121e2104006823b05122b1414a830301820b3c5af805913a503c63b486570802453c210849f21960fcc19d81cf16b24be40608b1c805f20e401740ef89e2041492c92732a2103b62c68fb725be36dc34f87b90f12195c00688250ed249143ce852b09c61d7c3b184f30802108402381810f32119414180ed093e3f2c97c8b59048a2c72076c1cb0eed039605984ef0b06093c14b836a812b26b42ff800d104a1e34240814304be0d84147828b008e0124181825714b21ff45358e7509724fa404a81ab15b22d74097824505363a4c77a91371d79037e32b86cb01630034038408f89e6023a032c76900ca4be4590409f9da23c1a04ec58302c101d627886ae8003000432b807503ba03f42c689690ac622640c24075800206e407e90050cae01ac2c68b3f12d23edc3dc8789248a06148a789cb0ebe13cc7b784d90bfe037c091846b00d21c5416f82dd097a43b2035c04518ad000607e8075051a000434f8db7008a00345d1806b013a295c04f80b101ca33dc076875f1ede07dc02e40ed81fa14a420087690b8e243c46c8b5d048a198c31d8d0481cb40140f181b681631a7c6db8cec813f03f4146806b14ae1a7c6db865709e204240fc853502e2002a03ac0010d3e36dc0228ad90002011404f80750ec61d7c34f80e500ae09cc05840e580ea1a7c02e80b1838e3dba03ac0fd200a00347e3852912d22e8c50289ad19ee159c34f8769263a081405381d705c601d40588292813f011404f80fd248a163467b409f81fa49142c6900509e201ec0068045013e2d741978c2c813f03f4922858d09e2003432b8b5d033e279431d8d05030e03c2012c1f1051d00060008025013b01140e68aec804b000402280ed0049023e3b1875f0eb6012e7be8b1506023bca012c0fd051a01ac52b8025013e0ae45c1402580d6009402e8f6e804b401410081e3039a26b40068ba301fa14a40128401011e019402589370862171c649406b81fa011c20b806a80bb4e2c43482bf1ef90096802820103c607344d6800d174617fc07e828d08de06bc12f83610a5203942008a5700ca03bc3ac80f7045e08ec14a8025174e171c5ce4025848a4ea49358ef51cd623740128843059a0274172805d0fc2095207bd00503c603f4072828d14ae03bc3ac8529007e03dc723819308aa3e542428ab70406025418e8a488407012481140ef81de1d92100c1cd200a00340db81d0839b16344b485630ebe1d8c9c581cd10d2480c0fbc273013d07462ff8657135a1b2c786824516dd03b6000810901da05c607e9241082e0a3452b81f9007e4014278924502e21d640e881f7201608ec1ba8d37168907e6095842483ef03f41469241082e295c2789245075247dc5c2803f08a62adc11d8289206a07c60b68374811f2d645d88acd011d07469649223242e1c2c38681970d1a02520b8c0fd09e249141bb837b02b605b452440ed8002042407e9241082e49142c684f1200a06bc281814304be011432b8361036e1b2c0b8875903421c5415a8f111cfe091412380ed072e217c3f941a1a42e116c09e417181fa0a3452b9005001a1d9407787a90e2a0ad47938f11059239fa077c65301dd01963b480c725f22ec2000c0fd200a0034022800100ca2b642c68b3f12d23edc3dc87890802138c3b1823f030605c4198876912224be47fe8b0d0fb216b20b8c5ff16e6207431d877903a20d241a581510b4a39aa032c0fd248a1634576400181fa003402287690342159c2959245080200043dc8ba3140a07c2000d00501fa49142ff852b0802149427984f50ec61d7c3ad84e3035e140c0a1800d04be011432b836102e23edc210823f05c6007401a821b1476015c03281cb03ee0e5c40f885b0fe203b40008e6b059639ba0fbc3c50181072e2ff876916e6207412293a90c7605443bc88d30f8e16941a58e6a82e340142ff800d135a28140b88b5c8343003402281cb0f7206845028b5d0ed200343dc8ba3121e23641229277030e34120d0c7b9001a2e8c07e8769248210040d081f1a5f2031c0c38bb0839703f4802800d0cae072c2ff81f10b1a2cfc4b4914f240a1d7c7b7823f05c600d410d8a3b00ae01943a78d4c83e3401400681cb0bfe2e8c4d68a05171e232c0b88bb7174e3e3c5bc4171a00a195c063824508023c340b886ca839703f492292410b1a10040d080c716b9068664e819f8ba231a20c5c76920f1030612280c1018d043e0638b58818316a402a402f855e088c017408f8e022e7a03fcb1d16261cec58340558ed20bfa022d1950089012e46a825d28464ea2022d415232a1c14025804500aa03743b4808f104a01fc42480e901ae243c46c81f880ff023c02280550882012c06e883700fd023e02286570f26023c099858501d208743de81e10d9623d42fc88b11ca6129a047c0450096015406e8837011e01fa05ecbad068d023e0258d450f5602cc09980dd261e245c48a88631ee6) (ReplayFast.packedGroup 6 0x109c92b86f305161a7c011809b121e012432d88e504924e3c08140498ed209c2011c1490092008c13e4007801a001c12481030c761a8473b8331129e1c3c02c8adf15ba094456d4059848a2d22003c657001a0cc40038e591a2a0162003c00d0d3e001a038c93d1741019626c841d02c23edc33a880d127e3d42024c633048a08d443d8afa805f33445cd8b6c800f1da473b92f915ce031c5b440038cae01140008003005e001c147804902da0dd48d5828a80871da448788d90216198c31d8ccc805f136420e814304be0d8409980b3116211f42c38e531fd60ebc33a893f1d563c7476391371e45001e34f80010006528c00688250cae10743b485910f421b0c0038173139e05d40b6837506f60f2c1d78065005d001e14480010b221e8424086c30d3e0034001882500ee0344021833b287a0dec2ee83cb02ce001c032c10304921da409881ee800f195c20e80392946195c20e87691f96001c97c82b90d2218d4414856d1ee206d2021c0d100ee0c0c24094a3001a42c40d2837502ce05ac03282490206010c3e68f2c80cb528c00688250cae10743b4802f836a00bc97c88288007029c14780030511010e3b48317121d00be73b8fca8007000406880030f461642003c7690136127c03f40039162394c858400180021ef400080450006001c044858b0422295c2b184a50166195c3ba87bb001a06b438a82b500161b2c21e8f591ece0a3c072879101ce0ef41548eb10a663622003c0450002000c00387bb0b16003432b877500161b2ca868043020203cc032802f0515019600c914f07b6039a017c65700161da47b78523080231840328225005d01960828707100217cc21540438b161da4994852b044a1004017d2f91a09001e2c5865701d20edc3ba8007005e040405f8065011e148c05782de805f162c3c8852b09e6057c21040078f76003432b87752a1a162c1db80e90f1a1da418183130632001c08080bf00ca023c112890f0a4603ec46c87cd080239d434e869f23721bd49a281690e5a04546e2400786320c4c3dd800d0cae1dd4a86858b076e03a43c893290a56021c3b1808f044a100434f8007093e32ba001c001005e195c00180430f76162c00681468087162c2b180b3008500be022800100e21eec017800301bd01c6017810101e6296407487bb000600345d186570b160194112807901060a241de8f7d0a461004038869f01d9020e32b858b01d200bc08080f314b2000c03280790f1a0034144816f077a3df4a4783d90a460fbc2dc40798f1a03248d5807910d203ec34e406589e202ac9f48104805f162c98480030f76003432b817f26521eec2c5852b0802000c0068ba30cae0894017805980160192017c79109e61d7c3ad858b0a564c241e484210602011c0a681808007000c086400180b202c43dc80a301e200bc04192df01e60404000800d008a02744d694612a1a1da408b409d863600342af809d02c6154c2078d6122ba2eca04ec4f1001a256404e82890eb20ef411d83750542056a073c101001a295c14783bd06f502c602c80a301e200bc041810100021efc2c687891b6e08442b1869f14ae0dec1bb812f02ca0f2c144842b2162231492c861108a6100431c91f70bb6197c4698f7312621eda041d2df0ab2042427983b0805f03c4051805900020114017808325be003402287b92a1a39a43b489111ee60c6c08080b101ce154c4d68d05037a3422073c68d00e60b7a058c0e702fa119a041c7b9021203cc08092df09e60064041833b0242063a041c2b701cd00be07892df008a000402c80a301e200bc080865701060cec058858d0f1203bc46282671ede432c29140b18e2a02c2041c0450002016405180f1005e03cc00681710f12020c0bec0190065020e08083e900ba4b6404141718e8a39a407382b509e229342218c0f1a1100be07981010ab2042496f802f067647941ad86b6805f13cc00c800d0e8a0adc01780e70b1a36dc34f85230802318437586f50ed2243c97c88d90fb2197c3a58478821304041f48a57094903c602c80a3020203cc52c80bf01e21e34084831b0d82023c53586991d5e126a05fc78d067602fc36b41638b4e006a08bccab02c632ba051c0a3021f1ee403540e78ed233845118ced05de30b2051c05901461efc2c6852b0a4a158c20b80e591360172051c0590002011432b84d902120394051871501ce1634922879d0bfe13cc29584210766011c01a817d03020b7c392839881cf1c5432b80b189b2002c36582b5127e3d8a051c6570f7e1634922879d0ebe13cc29584ab08421e64023818080b3011402c87b918ad02761bb81172016502204ad2172592013c911868d03f6512a02cc059008a000404a92df001a209404e80a3020202c42c687890422158c52b837706f604bca748165051245fc85892d70572147a058c7690cae518400589111ee6074458b8b2716121cec59040a3808a000402c809d012a4b7c0068825138a028c2c68db70a5614942b1869f0802127c7e58763001a1da402e82b900ff41f403f40a38bfe20943b48657135a002c365890f1cf6236405192771955028e32b800b06a6074455c409d812a4b7c00688250cae13c404e81010abe039c058858d0f1236dc29186110d3e100431c8f7f0076197c09781650796234c19c82891ee623ac8bf80a3091a110c087849f00fe)))) (q (q (ReplayFast.packedGroup 6 0x2742cd87b9000e00846268769007e028462982710df23cc40158c0f08124bf201fc769190a32a43bd85e3195a1c0423c4021804200fa03ac6c300c900fe278878900020a9432b8fb724b2081c03f840f0616157c32a86108043195c00680010f721e24152803f00c213c43d180650e2a01fc0508c530df200847588227029e1b841168e1080c3346419b8074807f13c464d85d10ba6319c50680490dc2018410f840f007e295c0cd83a9084a07fc03a406b8efe00ba032d48f28b60dd47be81db0995018692084f10dc203d40304007804a1ee404487bb000200343b4809d00ca026c6238c5518a218ec35086fb00d631146268b490b9e15dc00385ed25fa139c20084bf1fce312a032c09d004a1ee404487bb0f1200040068fb70d86192c2b385811cea0e7c34a84370a92152c29f83410e260cec1ba913f1676466c0328cd903d604440ab86e9225a12446238c451896139c06c409d800225f204dc58109de0a5c291861f040e125c348838b07da04f499a4089804a1eec04480250f720004009809598aa01e46264089804a1eec000802500261ee43b48c47012a314491c8088812b000401280130f721e243b4865700a201fc628808998aa3134043cf8d189101fe0528c4480e7325c2e88c6280a313c404a921724461d843468d191f660de4028900a80271b0c325801314d501ae3b485d50411019657091931efa056a02cc371009308444828417020e14aa021c6e10ded009600680010a79002e19f80cd28b5000600087bb00d5000e2f783e48003043c00580010802000c006833125f63d4c6f484a910ee137a000c00b0802000c000800d0cae009403580430b0e008c02c8c47009201cca0d807f010e10fc6f484bf00c9021e3b4890f0d12314a03fc76919e234042e782328093020c3b4890f11b23144024946480cb1bec3bc84e104d60a0202cc06b0086161c32b8025004614b4001846f001a1da403f8d0319ea2db431d85cf0ef201cc6838931121e016460788e509ce0f5a021c025001610040018001001a019462a804300f2021c6788cd716ca18ec272877f0df601642e4843f19c601bc7a98de9266e110c25f905919e501e662880791891010e637840108de02246398cc500862d82047c6fb25f902266668cc50882178c6f484bf09c101fe0008c7680cb00940358c550f120034032807f010e33c466b8b6515c613943bf824502a20cac0c5407f8ed2173c48788d918a2519480680798b9e01da032c001004a332462a800d00c901de3b48f8c80cb31cc6358b6115ba0914a328f6d11a5016631d813880871a8431d877f0e1e00ac11e8349264613ac107402f89ca399c30b402580061e3424087bf287e1b0c03b400b8f7e002c012943f005e314430088d31ee61a1ca64402f801a394c425402580161eac00087bf0006003462a8025005e314431d86a10c02236c46a88ab008631f415d93a08087180446d88ab001a30ec3d593a10a320d445b1402f8f120164639833b005d00963c48078801700043df80030cae019403f8043004a161c01180730112002c24f85ed1a01002e2e7808f0c02234c7b9800a811f20d46d6806f050a12fc62140898b0e195c0118089093e341a044c0b3106201bc7298882804b000c3df806500fe009462687690b9e17b449388ab0112139466d40898b9e14442b48cda804b00043df8065000601fc012400ba97e002c05e4043804a020c00686570bda022401185670e12010a044c5ed0e123f2a043c6a119e1020e2e78c4c804b00942e78cf480ff1e24a1f80798d86120403bc28b051e011c52c87fd1a421a6414e83ed05d501ce09985871efa01c6099807124a64bb492b813c80e3194423a40658002311a02dc697227e0b5a005c5db2685001e38783530619000e000800d000e1e2400182490016040c03288650676016c017cb61069e0542005c00d1f6e1b0c005802e80cb040c35087691cee253c48787cd00b6049c659402fa87e3edc2b3894f005e016e2028c44805f1da46598cc50bc626c2001c007001a000c0178c5510ca394c628860111a63dcc626873b1891016652e8b4c805f00347db86c300172194a47816d051d000e00386570002000c0068769001639dc0178587004601647e5890f121217b446c88a70cbe1d44666851706a62da202cc76925f2340a017c657004a00bc7e580230ace010a017c00d0ed2195c48789090bda2364453802f0046159c6668b9b16d100be3b48909114e243c46c85ed0cbe1d440178ccd0a2e0d4c038402f8cbe1d442888ccc804b00343b48657121e242446c88a71a064ec40118567005d002e3c48657083a50fc7db86c309020af41b0829110fe0094147804702e605d40b687fd291e3df47df913f02b61b7c039874f00b5001e26c86570002107400680450cea24fc00580070053394c432400b8b2220347a840078cae00040228675083a136449f8d150ed2002c03280070ace042c669400b8d96002c7aa4007808a195c0008675083a136449f8d150ed224444308003057a050c12f83610ce6019478e85670b2208c429681331162394c12c8eab079620ac41788231fa221740148355072e08ac7c58c38800701140008003000d012602c8ac480471a7c72c800a800f195c0328007016604cc0068769116211f47298f7d1efe429c1e58ae123560c5c7f592ed1f7e) (q (ReplayFast.packedGroup 6 0x12c2e788750882331456e8ccd23d61cec6678057126e0d7460f404b8f723154021802f0d9236dc22583310d7616bc0438c5080931db47c640458fbe0c92007c00f002e04d40e140438f0200bc36486e90ce100ce49388f7115624dc08d81bd0bbe18141058a02805f000462740298ba6281a005c74f00150086010826304f637b2005c00b0c2a2432012c76301b50066208841914ad00060228c570f760002008caa3137e2a841778a70800346543dc8029003200940008011005e31bc2ea844118be01bc64d80cf16ca1ab41218033193100be0008a8e8023010c3c480010cae16343d2802f0086006401280010cae00444e2404380520004032403384b6310a014c7b90032173c6238001004a006401485d30cae27ec008d00501fa0042017c0830d9900a600c85cf0ba6171c2e88001005200cc017804b00a2010c0248c4680a32d441c68982809729ec53a8a77009313c402c40438ff60e344bf40298f12000432b8029006700642e785d3000200bc019804914ed00ce3c48657003200942c0923900fe13c403080510e92544417b402f80b629ca00cd195003100a636687a480331ee40128075005e01cc00c8b490002161c12180290f121e9434f8fcb00aa3cc420280eb18a6311406789fa80330064623402f803200940198c4d00e602546238c55187631243c484e50ef6178c5a482430eaa153c4fd8c530c9600bc19d82ab00a64874a88850d0b760664280402f8ed22d242f1877b10ca301c7e59457005e413c30b847921060f3c2038403015218fc26080e30dfe1f1201fc569151900ce0008019006631540478c5080672a3c53b8a95008600fc03c401980ea1e2400086570b1a1e943dc86cd011201d42c686570f7200043c487a50d9a0edc041869f004a1da400880fd020200642b18f6f0be2544429180330e8a10041f791d30dea012c4878fcb0f9a2a3c12182750e5a2e92025c789004a01d42c68657000200443dc87a50d9a020c1db80fd003204047b795110ac600cc291886f0be20fbc8e986f509b201cc4a083430b6627ec28581890bd6316a00cc78900320cf41b888c5009500462c687b90f121e9436683b701061e74295876309ea13cc05a812f013600448a7837706020f741bf8ff703720c9c995409b9ede00d401882df05ba02ec0c0408f8d5a1de437d831f12061cb413a8268807f29941a78a7914fa2a1454092710e7500968ca803f004a1ee40008c4d14e60254433808e812b1ab462a408f98aa2b1418283310ed23cc45c78f810e1e240414a86390e5a2fd4629402580ea1e2400086570b1a1e943dc86cd011201d432b87890b1a1e9400087b90d9a020c01f80250bfe0c8c53e8c9b159e31f464483050bd23bf2012c0750cae1e242c687a500021ee436680830bfe0c8c01f808f0b8e02543068efd004a0b8455740958b8e17fc1918efb1e1216945998b2e811f01d432b87890b1a1e9400087b90d9a020c01f808f0bfe0c8c34f80951f0a0096012849902b2027a04ac85914ca030452f408f8bfe1d3c784408989de0dc404b40838b1a0edc2789259248a3f1c1b895110e664c3203ad195009201ce0008a7280cb29f45a9838d1309016e4a3838d13a101263ab8b488087195c0a9403f8002077a012cefd04fe37f2005c6151bf9001e003800a80433b3c1378dea8017239c3048df6800f09d4131827b1bfd000600587bd008a0034000800700161ee4a868ba30042306c0128caf06760c6c2e08c9d009232ac01f8042809300343dc93891745010e31e8701037a24dc476921b052a0eec9958183033a419c2228c92807f176c2ef86311925009619d831b05b6479490e82ab00c60f54012811e80170004006800b0a7900861df8b5c80171eec62a80070042010c194800700020d3c1a88049189a35ec1e9948f03fa1b0c7db803f0b02152c2a3800b0d2e39ac37184b50bbe471c625403f9af6523c0fe8fb706761e240068625027600fc313864d001e075497d404986761e241a7815118a1010e006886480571e247db86c306ea18b401d82d70d2a152c10a813a804b066434880690281008e35092770df641ec7b288d311aa0bc47b98901297e1cac39685e7205d0086003800d0661002e006800b23be0a3a003c025000e0084011802b0f72097c3b48c55014224c46288c5311ee1de4047904d08f24bcc162890105da07b4817872c80571eec3dc80010ed23edc2b3858112fa31546238c530df2303c2218c4d124e233c01584790c3a1d340aa830c8057176c2ef91c51895008e0128007004200ac3dd80230106311a011c7bb0f121ee4000800d0cae16042778d6f004603541038401008601cc21093b107da234c99a8f730bb652fc64d85d118cd010e10382110092295c96c837706f651a40fe805715c242c4377402b8f761e243dc86571f6e1b0c2c0802b017a110403285fd0a96016a015c33b1af6523c1e9854b0d2e1f9c94c9207238e046436a4021804a1eec0038025004200ac3dc8769008648e43a7893103b1010e3dc878900021da47db86c30ace049404e804311ee24444578075191231f448f842d07d501d63b488f7126e01d4624884718a501d647b88af190a1694648877b09d2369ca2b4043a6c2010c4e24021804a0084015403f8f121d7c3b1838680571ee400085931f6e02546234021804a000403080750a06) (ReplayFast.packedGroup 6 0x106400d401380261efc2c6879d0a46104c1f4402b801e1e02014c643129a295c188401b8902006a009c75f26b63dba007c00f0f72004c094802e802700a4002800f0636004c0178d4913520714363802705be191c1ca8059175e00aa014c00f0f7200b40948028805b0014007831b002600a46a489a9038a1b1c16f86470c92491c0368395175e006c015c743274e12ec0a540298056003e0098005001e1eec014802f0a7a35242c28133043a1a3c016866a8053003c0098029005e352402194148053004c00780291a920104021c585016601d2020c04b001d00a6014800f802600bc020800e806f501c01b40418b5e1efa01bc041045631e2019c94d0259003e0028013005e003c3df8d490f1e1b24a80842f102619ac87e87a508021d7c31c86470ace1604089841f06fa00d418c82dd11060a5401981d71e06366a019cc4d25f6112ca5180370c42010c82784290fd600ca021d22d068a188201bd4a313e2032c1158c76801f1efc009802f0d92003c3ed402d816604cc895817b008e0a1c06982d908fa22c403883ac80270014009831b005e1b1c145402b8f720152009c045000a004c017802b006e009c199802d00ce31dc2eb85a300862832022c013000a00bc6a480370a0a037401383331b7600b43cd891d0f9a01146284043843a01bc927804303a60b5414f8313003606740cb805d06c5011606e8c470df6175c3968303249e27ea016c005005e35240098037004e0ccc0168dbb0a0a009c06e80451906321452192510381011662a80dd261e245c45280270ece011463993a10a261394200866f0c72242c1a58b56808b0374987891d0f9a245c4528c47274210040a28c52805b004c002802f006e009c199802b1b76352428280dd06de19144b3894d0802104400d879b0256010c48b81a9114a035c0168c851b7600b464094ed07960dd2021c21d010100de156802b8f7e00140178d4900261e243649501085e19ac6db90fd0f4a21fc01581c7136500ae32386390ebe10043ed841902561cdc1e58567000a00ac01b8d7d1b06361c5c88d410b9e1de438087b3126e229428885190586225c0708a3d247e056a01bc77b19a200dc4518f73214615743d9403789ca159c9d08515106203840ea82f6805731241e5877b005624dc45280370f4e010c2728515121603841a584ad078229a40ce8b3a808733242208bc700f60bda01bc02b126e2294016d3a1188d00ae3bd90a32992498c6d640298002010a009c04b0f7e001401780130f121b24a808029054a19ac87e87a510fe191c3af81130b261b94022841b0e6e2f1419a83dc802700ac0098005004e089c26c802d0b2e136c49f80991dd100b626c8d490f121b24a80842f054a19ac3d28715248e191c2c983190836476400d888303ea068c2bc85ff076500ae009853d00531e2436495010f4a10542c940138002325463f8871005200b40008c7f0ef632542f18ca3088e179430e83cb11923dcc39d8c9f194a004c015402d8ae22662002c001006e01843c9805b000a1614099802d00ae0d34013808909620a5c041866f0252021a016c0370f7a00dc002805b016604cc2c280e910920124026821d225605ec0f08047005a02e406988f5037601e4976404d809201340304049806e001402d80e90b0a0a5c017834d00c900160308705006e1ef40178061016e018401b805b005e025c04a8dbb01ba4c3c0288c47000a168c027804916b2245c47680dd222a0f2c9c38c5516722d5c0f38ab480930184017805100b6025c01b8095188e36ec00285a3009e037498789151ee624743e68c55043a037402494bf29da1bec59585db07961cb425f863706063b92024c0dd15a6329ca78805307964e1c60a400581ba4c3c48a8f73122e23b42828005009e479c28e83170d622152002c0dd261e24547b9891711da229428291e7062e2064024809110aa0cec6b884bf080253b428e849129a212241e584590009025604a810c812f0184026802f00b6018406e8037012e311c6dd930f122e20942b540978b1612c204ac0fd082a102a044c47b0f9622e2043d3070169020e099836880ff1eec2da4075869a0a5c03a4079a83a02b40e94075812e04cc2c281e902f2011c00d80738ac20fb433740658166025c2c280651c7644ac10e81e880cb011c6b3801a809f191422d804f034204f40ae945500ba0aca030c2ad006d016e01b804b8f7614f2021c7bb194900de01b80430b6900de626805b005e00dc025847b1b46037402181290a7a31440f28773106e11040e0404b80b6010c017803701ba1d9c0948f6b158a27ec9879365122d00de025802f00c2173c02180370a7a4b7c6234061805e016c06e803718aa0cc40308c50809700bc02d80dd0ece3dac198930f122e23dc2e7804b188d01863b3837311ee098202dc04318ad016636388130b3a1f7202bca7f071e2d5202ac0011949014e987891711da218c029404b8086012c05b40539b2e1be42ed825280a31af43218d3f14d5012e25883330b2d012659588548087313402187b918a9010e0218789005e01242e78051188d0126025802f0d760cc4024844b14e62b1462886a70df6014a024c02f00861aec96f8c4906622d240248c5080a74b9c58540518b1a01444e294bd265901462789259040e104c52b82a280973134021802f0d9236dc35d85af0f72))) (q (q (ReplayFast.packedGroup 5 0x4a43674003805e000c1ce40079c1e007c72a4003805e1ee43c4802b000a0004007840110de18b4434837506ee50f44b4833d0032136400a87a3030203e46308003003600844a086191899000e3c487b906ee0cf41ba812f10d225a4a1e800721ba486445989f70d5e02f42ff800b152a000c53e4007800e29ca001ca9315162a3437d8002802b04bc4b4821b02d6005400d8017000d006e626803f1515005610d820512d2005447d8017864e02ec04982dd0c0e07242df800a802b11241e686ab14fa315416880150df62a7a00ac44918aa0b4454b800315310026209841b0035000600780010f7216d2000c001000a00bc00480138f1e0cf4582837b06ee0a9c150813707b900260028001067a0054009878d04da00245fe401380020cf4002802f1026192400786cf0f122c141c3800986f60ddc15382a11de5000601780010f1a003c00e800f002600ac2c380090b06159c01788b90802009ca868036801300bc0008643129a003c009802b0b0e0024266802d0052005c27c843527d20ffc4ac844308b2009499e9000805b190c01940259bba324a009c00f005e00043c68013003b34c42da4013802600bc00086bb0b21004e0178013005500060158005005e003c00980010f1e04cc23e8749067e07a41b4801188fa0cec19f876307be161c89a836b0039000600087be8013030c65840018f1200140078011287a0f4c0009135282e0b7a000c005001e00bc01680010f120024008943d07a600ac091848100264bec22583cb294619bc4b38639126200940c080e1278a223c16e829525e9009648981a6803b259c45940098f12004419d837b00221e240078005287a0f4c017802b0ace0004009802d294604ac0b681670012259c01c805f08960c9c00389fb00820f1c53240118f12000401780110e9219ba008c005005e00ac000812f0f1219bc4b3876100760d9c0624009a3fe357a000c02d0f120014007802f0056004c23480010f4a21bc0c0891310050006002802f0056004c0168fe50f12002419d919f006a00c4a1e85dd05ba4b040004009801e00bc0158013005a11a4021800902ee10e498140098056010c0178013005a3f940b691c3002200748ec803500121a34394401da38604bc7f28789000a00bc000802504f100062348143057a00041b0801d13f625146e987ff036208c412688211046414c3e9825500fa00f2008c02b02da159c2c78745001e00bc0158013005a1004a51800b0892004411092e280871c940b5853a805b0014007802f005a00aa020cc53188e31446248b490c8201aa016c789005a01045da801a808301b41ce82df09220be473e402d8822) (ReplayFast.packedGroup 4 0x315c3c2877d14e6084c7e6835f262a0d64454869b180e1ebc07f8763154e110418790831892176c21a855a800b00040068a73042631540028c4d000e2b149cb811d1556311426c886f09862502003c001001a0eac62b8a73042600242c38c490f06001c35d8c50800f00340038a728013000400683ab18ae29cc3be800918a2001e37d86a7000d00263c28d30800f00345398001161623fc7b987b31f9a1eba002c001001a0eac15640038b1a25a43ad87a480034654007807f005e00041908003005e1e3c0028001001e00ac2c381330e92004c008847d01f201cc52b4003805e000c9dc8007005e000c35c87be800f00bc35d8003805e000400186710642000c015802f001e1ee49148001000e002417c832704362b84171808b2a210026002802f000600ac3c487a50b1a206c0004007805e000c3c490fd06ed000e0178001001e002c001802b028600140178001035e003c15e87890f721e8c004801505f243741938e7d282e023410d8063203e2b843468195031a24c4626874f000e3d8430c8eea802b00ac3c4800f0006001401780010f721e8c00484810cde06fc16f40098cce21bc240800905f20c9c0b483dd0372086c346833b03220b8c3184009a49e0b7c16c806905fa02141ee833b054e00248cf4003805e000400780030017)) (q (ReplayFast.packedGroup 3 0xe4c3aa86fd0dfe270a006c7bb189a000c07b89fb18a2174c03b400b969200240038001177e0e0c4be87bb189a0e04539877d065a1db42d78c49001a314439d89370cd618e43ac890b0f4a1394005400d969200045df83811a9229ca004c001177e0e1462b40078d3e2d243b68001177e0e0c196838112fa29cc36486c3189e314431d800d0012234c3009465000e0d3c48840098df61df47b988df00125322006c6fb0efa23e48ed893906ca5322003c507000e002e2c68c4680130d9409f400789c610042838523188d00160008bbf18aa00140068a7300020eac62b8c4f011e31443dd8c4d0ed2182c000800d0756) (ReplayFast.packedGroup 2 0x300020bd462b40038f72000462a8005169200240038bbf07060e044be87bb189a002c62782771892003497d886506620f141a783510006008c6238c5124fa1bd437c8264801b00240008bbf070625f43dd8c4d070229cc3be876d0bc6003462385cf0ad2139423c90831e4a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42989 : (runProg 6 (evenMask 217) (s42989,get4 s42989 0) p42989).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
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
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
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
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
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
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h54 h63 h64 h82 h83 h94 h96 h100 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u3 := (R (R (R (R Z4421 u32 32) u36 36) u96 96) u100 100)
  have u67 := (R (R (R (R Z4422 u32 32) u36 36) u96 96) u100 100)
  have u5 := (R (R (R (R Z4423 u32 32) u36 36) u96 96) u100 100)
  have u69 := (R (R (R (R Z4424 u32 32) u36 36) u96 96) u100 100)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s42989 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3441,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z751 71),(R (R Z4982 u32 32) u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1712,Z5496,Z1712,Z1712⟩,⟨Z2449,(R Z6813 u83 83),Z2449,Z2449⟩⟩,⟨⟨(R u7 Z314 7),Z3644,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u28 Z988 28),(R (R Z5122 u32 32) u96 96),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1951,(R (R Z5620 u32 32) u96 96),Z1951,Z1951⟩,⟨Z2634,Z7173,Z2634,Z2634⟩⟩,⟨⟨Z481,Z3827,Z481,Z481⟩,⟨(R u71 Z1175 71),Z5275,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2131,(R (R Z5698 u36 36) u100 100),Z2131,Z2131⟩,⟨(R u63 Z2836 63),(R Z7538 u82 82),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R Z598 u92 92),(R (R Z4828 u32 32) u96 96),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u28 Z1396 28),Z5376,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2271,Z5802,Z2271,Z2271⟩,(R u57 Z3033 57)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3488,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z802,(R (R Z4999 u36 36) u100 100),Z802,Z802⟩,⟨(R Z1761 u100 100),(R (R Z5523 u36 36) u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2480 u64 64),Z6892,(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨(R u7 Z339 7),Z3696,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1050,Z5148,Z1050,Z1050⟩,⟨(R u7 Z1993 7),(R (R Z5639 u32 32) u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2667,Z7259,Z2667,Z2667⟩⟩,⟨⟨(R Z515 u3 3),Z3866,(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R Z1229 u96 96),Z5305,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2177,Z5728,Z2177,Z2177⟩,⟨Z2878,Z7659,Z2878,Z2878⟩⟩,⟨⟨Z641,(R (R Z4847 u36 36) u100 100),Z641,Z641⟩,⟨Z1461,Z5398,Z1461,Z1461⟩,⟨Z2299,Z5833,Z2299,Z2299⟩,Z3105⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),Z3531,(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,⟨Z877,Z5031,Z877,Z877⟩,⟨(R Z1817 u67 67),Z5574,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u57 Z2518 57),(R Z6933 u83 83),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z386,Z3753,Z386,Z386⟩,⟨Z1078,Z5214,Z1078,Z1078⟩,⟨Z2038,(R (R Z5660 u36 36) u100 100),Z2038,Z2038⟩,⟨Z2699,Z7352,Z2699,Z2699⟩⟩,⟨⟨(R Z545 u67 67),Z4733,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R u121 Z1279 121),Z5334,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2219,Z5758,Z2219,Z2219⟩,⟨(R u128 Z2924 128),Z7786,(R u128 Z2924 128),(R u128 Z2924 128)⟩⟩,⟨⟨Z675,Z4914,Z675,Z675⟩,⟨(R u62 Z1509 62),(R (R Z5432 u32 32) u96 96),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R Z2345 u110 110) u125 125),Z5864,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3317⟩⟩,⟨⟨⟨Z286,Z3589,Z286,Z286⟩,⟨Z971,(R (R Z5061 u36 36) u100 100),Z971,Z971⟩,⟨Z1911,(R (R Z5602 u32 32) u96 96),Z1911,Z1911⟩,⟨(R Z2582 u54 54),(R Z7069 u83 83),(R Z2582 u54 54),(R Z2582 u54 54)⟩⟩,⟨⟨Z440,Z3786,Z440,Z440⟩,⟨Z1129,(R (R Z5250 u36 36) u100 100),Z1129,Z1129⟩,⟨(R Z2082 u100 100),(R (R Z5678 u36 36) u100 100),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R Z2745 u61 61),Z7460,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u28 Z566 28),Z4777,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1341,(R (R Z5353 u36 36) u100 100),Z1341,Z1341⟩,⟨Z2239,Z5779,Z2239,Z2239⟩,⟨(R u121 Z2962 121),Z7847,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z714 7),Z4948,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1605 u127 127),(R (R Z5449 u36 36) u100 100),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2405,Z6755,Z2405,Z2405⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3447,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z769,(R (R Z4986 u32 32) u96 96),Z769,Z769⟩,⟨(R Z1734 u36 36),(R (R Z5510 u32 32) u96 96),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2453 u127 127),Z6852,(R Z2453 u127 127),(R Z2453 u127 127)⟩⟩,⟨⟨(R u71 Z320 71),Z3651,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1017 u82 82) u83 83) u92 92),(R (R Z5127 u36 36) u100 100),(R (R (R Z1017 u82 82) u83 83) u92 92),(R (R (R Z1017 u82 82) u83 83) u92 92)⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R Z5625 u32 32) u96 96),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2644,Z7199,Z2644,Z2644⟩⟩,⟨⟨Z485,Z3833,Z485,Z485⟩,⟨(R Z1203 u32 32),Z5283,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2145,(R (R Z5703 u36 36) u100 100),Z2145,Z2145⟩,⟨Z2852,(R Z7561 u82 82),Z2852,Z2852⟩⟩,⟨⟨Z609,(R (R Z4833 u32 32) u96 96),Z609,Z609⟩,⟨(R u28 Z1403 28),Z5380,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2280,Z5812,Z2280,Z2280⟩,(R u121 Z3048 121)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3498,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z808 u96 96),Z5005,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R (R Z1787 u3 3) u36 36),(R (R Z5528 u36 36) u100 100),(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,⟨(R u128 Z2488 128),Z6896,(R u128 Z2488 128),(R u128 Z2488 128)⟩⟩,⟨⟨(R u7 Z343 7),Z3712,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1056,Z5152,Z1056,Z1056⟩,⟨(R u71 Z2007 71),(R (R Z5644 u32 32) u96 96),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2675,Z7264,Z2675,Z2675⟩⟩,⟨⟨Z520,Z3875,Z520,Z520⟩,⟨(R Z1234 u96 96),(R (R Z5314 u32 32) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R (R Z2187 u110 110) u122 122),Z5734,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z2897,Z7701,Z2897,Z2897⟩⟩,⟨⟨(R Z649 u69 69),Z4868,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R Z1472 u61 61),Z5405,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2313,Z5840,Z2313,Z2313⟩,(R u62 Z3190 62)⟩⟩,⟨⟨⟨Z184,Z3547,Z184,Z184⟩,⟨Z884,Z5038,Z884,Z884⟩,⟨(R Z1893 u5 5),(R (R (R (R Z5589 u32 32) u36 36) u96 96) u100 100),(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨(R u121 Z2542 121),Z6983,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u1 Z398 1),Z3758,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1087,(R (R Z5237 u32 32) u96 96),Z1087,Z1087⟩,⟨Z2054,(R (R Z5665 u36 36) u100 100),Z2054,Z2054⟩,⟨Z2707,Z7387,Z2707,Z2707⟩⟩,⟨⟨Z551,(R (R Z4739 u36 36) u100 100),Z551,Z551⟩,⟨(R u28 Z1290 28),(R (R (R (R Z5340 u32 32) u36 36) u96 96) u100 100),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2223,Z5764,Z2223,Z2223⟩,⟨(R u57 Z2937 57),Z7791,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z680,Z4926,Z680,Z680⟩,⟨(R u62 Z1520 62),(R (R Z5436 u32 32) u96 96),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2354 62),Z6457,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3326⟩⟩,⟨⟨⟨Z290,Z3595,Z290,Z290⟩,⟨(R u28 Z975 28),Z5080,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R Z1921 u69 69),(R (R Z5606 u32 32) u96 96),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R (R Z2607 u118 118) u122 122),Z7079,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩⟩,⟨⟨Z456,Z3800,Z456,Z456⟩,⟨(R u7 Z1139 7),(R (R Z5254 u36 36) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2095 57),(R (R Z5683 u36 36) u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2764,Z7479,Z2764,Z2764⟩⟩,⟨⟨Z577,(R (R Z4787 u36 36) u100 100),Z577,Z577⟩,⟨(R u28 Z1349 28),(R (R Z5358 u36 36) u100 100),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2243,Z5784,Z2243,Z2243⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u7 Z722 7),(R (R Z4954 u36 36) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1672 1),Z5454,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u63 Z2413 63),Z6764,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3455,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z780,(R (R Z4991 u36 36) u100 100),Z780,Z780⟩,⟨Z1744,(R (R Z5514 u32 32) u96 96),Z1744,Z1744⟩,⟨Z2459,Z6883,Z2459,Z2459⟩⟩,⟨⟨(R u71 Z331 71),Z3670,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1021 u83 83) u92 92),(R (R Z5132 u36 36) u100 100),(R (R Z1021 u83 83) u92 92),(R (R Z1021 u83 83) u92 92)⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R Z5629 u32 32) u96 96),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2656,(R Z7211 u82 82),Z2656,Z2656⟩⟩,⟨⟨Z489,Z3841,Z489,Z489⟩,⟨(R Z1207 u32 32),Z5293,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2157,Z5712,Z2157,Z2157⟩,⟨Z2863,(R Z7566 u82 82),Z2863,Z2863⟩⟩,⟨⟨(R Z625 u5 5),(R (R Z4838 u36 36) u100 100),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨(R u28 Z1410 28),Z5387,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R Z2289 u100 100),Z5820,(R Z2289 u100 100),(R Z2289 u100 100)⟩,(R Z3069 u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3505,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u1 Z814 1),Z5015,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1791 u3 3),Z5544,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2498,Z6900,Z2498,Z2498⟩⟩,⟨⟨(R u71 Z363 71),Z3719,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1067,Z5173,Z1067,Z1067⟩,⟨(R u71 Z2016 71),(R (R Z5650 u32 32) u96 96),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2684,Z7292,Z2684,Z2684⟩⟩,⟨⟨Z526,Z3879,Z526,Z526⟩,⟨(R u57 Z1248 57),Z5320,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2196,Z5743,Z2196,Z2196⟩,⟨(R u128 Z2909 128),Z7729,(R u128 Z2909 128),(R u128 Z2909 128)⟩⟩,⟨⟨Z653,Z4880,Z653,Z653⟩,⟨Z1487,Z5410,Z1487,Z1487⟩,⟨(R Z2320 u61 61),Z5845,(R Z2320 u61 61),(R Z2320 u61 61)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u100 100),Z3564,(R (R Z191 u67 67) u100 100),(R (R Z191 u67 67) u100 100)⟩,⟨Z924,Z5044,Z924,Z924⟩,⟨Z1898,(R (R (R (R Z5593 u32 32) u36 36) u96 96) u100 100),Z1898,Z1898⟩,⟨(R u121 Z2550 121),Z7013,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u65 Z421 65),Z3763,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1101 u54 54),(R (R Z5241 u32 32) u96 96),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2070,(R (R Z5669 u36 36) u100 100),Z2070,Z2070⟩,⟨(R Z2718 u100 100),(R Z7408 u82 82),(R Z2718 u100 100),(R Z2718 u100 100)⟩⟩,⟨⟨Z555,Z4749,Z555,Z555⟩,⟨(R u28 Z1300 28),(R (R Z5344 u32 32) u96 96),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2230,Z5769,Z2230,Z2230⟩,⟨(R u57 Z2945 57),Z7808,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z4939 u32 32) u96 96),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R Z1574 u32 32),(R (R Z5440 u32 32) u96 96),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u62 Z2362 62),Z6713,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3351⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3610,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u28 Z979 28),Z5105,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1925,(R (R Z5611 u32 32) u96 96),Z1925,Z1925⟩,⟨(R (R (R Z2612 u82 82) u118 118) u122 122),Z7149,(R (R (R Z2612 u82 82) u118 118) u122 122),(R (R (R Z2612 u82 82) u118 118) u122 122)⟩⟩,⟨⟨Z469,Z3806,Z469,Z469⟩,⟨(R u7 Z1146 7),Z5260,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2115 121),(R (R Z5688 u36 36) u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z2770 u118 118) u125 125),(R (R Z7496 u82 82) u83 83),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z585,(R (R Z4801 u36 36) u100 100),Z585,Z585⟩,⟨Z1379,Z5363,Z1379,Z1379⟩,⟨Z2249,Z5792,Z2249,Z2249⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u71 Z736 71),Z4969,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1694 65),Z5465,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2428,Z6789,Z2428,Z2428⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3471,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z791,(R (R Z4995 u36 36) u100 100),Z791,Z791⟩,⟨Z1757,(R (R Z5518 u32 32) u96 96),Z1757,Z1757⟩,⟨Z2472,(R Z6887 u82 82),Z2472,Z2472⟩⟩,⟨⟨(R u7 Z335 7),Z3689,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1032,Z5139,Z1032,Z1032⟩,⟨(R u7 Z1986 7),(R (R Z5634 u32 32) u96 96),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2663 u83 83),(R Z7224 u83 83),(R Z2663 u83 83),(R Z2663 u83 83)⟩⟩,⟨⟨Z493,Z3860,Z493,Z493⟩,⟨Z1220,Z5300,Z1220,Z1220⟩,⟨Z2162,Z5718,Z2162,Z2162⟩,⟨Z2874,(R Z7602 u83 83),Z2874,Z2874⟩⟩,⟨⟨Z631,(R (R Z4843 u36 36) u100 100),Z631,Z631⟩,⟨(R (R u28 Z1419 28) u32 32),Z5393,(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨(R Z2294 u100 100),Z5828,(R Z2294 u100 100),(R Z2294 u100 100)⟩,(R u28 Z3091 28)⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3521,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u65 Z856 65),Z5019,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1813 u67 67) u100 100),Z5549,(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,⟨Z2507,(R Z6918 u82 82),Z2507,Z2507⟩⟩,⟨⟨(R u71 Z367 71),Z3735,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1074 u69 69),Z5206,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u71 Z2022 71),(R (R Z5656 u36 36) u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2693,Z7299,Z2693,Z2693⟩⟩,⟨⟨(R Z540 u67 67),Z3883,(R Z540 u67 67),(R Z540 u67 67)⟩,⟨(R u121 Z1271 121),(R (R Z5327 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2210,Z5750,Z2210,Z2210⟩,⟨Z2914,Z7775,Z2914,Z2914⟩⟩,⟨⟨Z658,Z4899,Z658,Z658⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5418 u32 32) u96 96),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2336,Z5854,Z2336,Z2336⟩,(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨⟨Z267,Z3574,Z267,Z267⟩,⟨(R Z941 u3 3),Z5051,(R Z941 u3 3),(R Z941 u3 3)⟩,⟨Z1903,(R (R Z5598 u32 32) u96 96),Z1903,Z1903⟩,⟨Z2563,(R Z7054 u82 82),Z2563,Z2563⟩⟩,⟨⟨(R u65 Z428 65),Z3780,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R Z5245 u32 32) u96 96),(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R (R Z1124 u82 82) u94 94) u118 118)⟩,⟨(R Z2077 u100 100),(R (R Z5674 u36 36) u100 100),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7443,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u28 Z562 28),Z4770,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),(R (R Z5348 u32 32) u96 96),(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122)⟩,⟨Z2235,Z5774,Z2235,Z2235⟩,⟨(R u121 Z2955 121),Z7832,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z705,Z4944,Z705,Z705⟩,⟨(R (R Z1601 u96 96) u127 127),(R (R Z5445 u36 36) u100 100),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u62 Z2368 62),Z6732,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3357⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3632,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z983,(R (R Z5118 u32 32) u96 96),Z983,Z983⟩,⟨Z1942,(R (R Z5615 u32 32) u96 96),Z1942,Z1942⟩,⟨Z2623,Z7167,Z2623,Z2623⟩⟩,⟨⟨Z477,Z3823,Z477,Z477⟩,⟨(R u71 Z1163 71),Z5268,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2123 121),(R (R Z5693 u36 36) u100 100),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u63 Z2827 63),(R Z7513 u82 82),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z594,(R (R Z4814 u36 36) u100 100),Z594,Z594⟩,⟨(R Z1390 u92 92),Z5371,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2258,Z5797,Z2258,Z2258⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u71 Z745 71),Z4976,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1701 65),Z5469,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2434,(R Z6795 u82 82),Z2434,Z2434⟩,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3443,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z754,(R (R Z4983 u32 32) u96 96),Z754,Z754⟩,⟨Z1720,Z5503,Z1720,Z1720⟩,⟨(R Z2450 u127 127),(R Z6814 u83 83),(R Z2450 u127 127),(R Z2450 u127 127)⟩⟩,⟨⟨(R u7 Z315 7),Z3645,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z989,(R (R Z5123 u32 32) u96 96),Z989,Z989⟩,⟨Z1954,(R (R Z5621 u32 32) u96 96),Z1954,Z1954⟩,⟨Z2635,Z7179,Z2635,Z2635⟩⟩,⟨⟨Z482,Z3828,Z482,Z482⟩,⟨Z1182,Z5277,Z1182,Z1182⟩,⟨Z2136,(R (R Z5699 u36 36) u100 100),Z2136,Z2136⟩,⟨(R u63 Z2839 63),(R Z7553 u82 82),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z599,(R (R Z4830 u32 32) u96 96),Z599,Z599⟩,⟨(R u28 Z1397 28),Z5377,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2272,Z5808,Z2272,Z2272⟩,(R u57 Z3034 57)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3489,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z805 u96 96),(R (R Z5000 u36 36) u100 100),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R Z1762 u100 100),(R (R Z5524 u36 36) u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2485,Z6893,Z2485,Z2485⟩⟩,⟨⟨(R u7 Z340 7),Z3707,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1051,Z5149,Z1051,Z1051⟩,⟨(R u7 Z1995 7),(R (R Z5640 u32 32) u96 96),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2668,Z7260,Z2668,Z2668⟩⟩,⟨⟨(R Z517 u3 3),Z3868,(R Z517 u3 3),(R Z517 u3 3)⟩,⟨(R Z1230 u96 96),Z5307,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R (R Z2183 u110 110) u122 122),Z5729,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z2884,Z7662,Z2884,Z2884⟩⟩,⟨⟨Z644,Z4860,Z644,Z644⟩,⟨Z1464,Z5399,Z1464,Z1464⟩,⟨Z2300,Z5835,Z2300,Z2300⟩,(R u128 Z3114 128)⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u36 36),Z3534,(R (R Z165 u3 3) u36 36),(R (R Z165 u3 3) u36 36)⟩,⟨Z879,Z5033,Z879,Z879⟩,⟨Z1871,Z5582,Z1871,Z1871⟩,⟨(R u121 Z2535 121),Z6938,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z387,Z3754,Z387,Z387⟩,⟨Z1079,(R (R Z5222 u32 32) u96 96),Z1079,Z1079⟩,⟨Z2044,(R (R Z5661 u36 36) u100 100),Z2044,Z2044⟩,⟨Z2701,Z7366,Z2701,Z2701⟩⟩,⟨⟨Z546,Z4734,Z546,Z546⟩,⟨(R u121 Z1280 121),Z5336,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2220,Z5761,Z2220,Z2220⟩,⟨(R Z2927 u118 118),Z7787,(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨Z676,Z4915,Z676,Z676⟩,⟨(R u62 Z1510 62),(R (R Z5433 u32 32) u96 96),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R Z2346 u110 110) u125 125),Z5866,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3318⟩⟩,⟨⟨⟨Z287,Z3591,Z287,Z287⟩,⟨(R u28 Z972 28),Z5065,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1914,(R (R Z5603 u32 32) u96 96),Z1914,Z1914⟩,⟨(R Z2585 u54 54),Z7074,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨Z450,Z3787,Z450,Z450⟩,⟨(R u7 Z1132 7),(R (R Z5251 u36 36) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2083,(R (R Z5680 u36 36) u100 100),Z2083,Z2083⟩,⟨Z2757,Z7463,Z2757,Z2757⟩⟩,⟨⟨Z573,Z4780,Z573,Z573⟩,⟨(R u28 Z1344 28),(R (R Z5354 u36 36) u100 100),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2240,Z5780,Z2240,Z2240⟩,⟨(R u121 Z2963 121),Z7848,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z716 7),Z4949,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1659,(R (R Z5450 u36 36) u100 100),Z1659,Z1659⟩,⟨(R u63 Z2407 63),Z6760,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3449,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z771,(R (R Z4987 u32 32) u96 96),Z771,Z771⟩,⟨(R Z1735 u36 36),(R (R Z5511 u32 32) u96 96),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2454,Z6853,Z2454,Z2454⟩⟩,⟨⟨(R u71 Z321 71),Z3661,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1018 u82 82) u83 83) u92 92),(R (R Z5128 u36 36) u100 100),(R (R (R Z1018 u82 82) u83 83) u92 92),(R (R (R Z1018 u82 82) u83 83) u92 92)⟩,⟨(R Z1973 u118 118),(R (R Z5626 u32 32) u96 96),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2645,Z7200,Z2645,Z2645⟩⟩,⟨⟨Z486,Z3835,Z486,Z486⟩,⟨(R Z1204 u32 32),Z5285,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2147,(R (R Z5705 u36 36) u100 100),Z2147,Z2147⟩,⟨Z2854,(R Z7563 u82 82),Z2854,Z2854⟩⟩,⟨⟨Z615,(R (R Z4834 u32 32) u96 96),Z615,Z615⟩,⟨(R u28 Z1404 28),Z5382,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2281,Z5817,Z2281,Z2281⟩,(R u121 Z3058 121)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3500,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z809 u96 96),Z5010,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R (R Z1788 u3 3) u36 36),(R (R Z5529 u36 36) u100 100),(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,⟨Z2489,Z6897,Z2489,Z2489⟩⟩,⟨⟨(R u7 Z344 7),Z3713,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1058,Z5157,Z1058,Z1058⟩,⟨(R u71 Z2010 71),(R (R Z5645 u32 32) u96 96),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2677,Z7267,Z2677,Z2677⟩⟩,⟨⟨Z522,Z3876,Z522,Z522⟩,⟨Z1235,(R (R Z5315 u36 36) u100 100),Z1235,Z1235⟩,⟨(R (R Z2188 u110 110) u122 122),Z5735,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R (R Z2899 u54 54) u64 64),Z7704,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R Z650 u69 69),Z4869,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R Z1473 u61 61),Z5406,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2316 u61 61),Z5841,(R Z2316 u61 61),(R Z2316 u61 61)⟩,(R u62 Z3193 62)⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3548,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z885,Z5039,Z885,Z885⟩,⟨(R Z1894 u5 5),(R (R (R (R Z5590 u32 32) u36 36) u96 96) u100 100),(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨(R u121 Z2544 121),Z6991,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z410,Z3759,Z410,Z410⟩,⟨Z1088,(R (R Z5238 u32 32) u96 96),Z1088,Z1088⟩,⟨(R Z2055 u36 36),(R (R Z5666 u36 36) u100 100),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R Z2713 u100 100),Z7392,(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨(R u28 Z552 28),Z4743,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u28 Z1291 28),(R (R Z5341 u32 32) u96 96),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2224,Z5765,Z2224,Z2224⟩,⟨(R u57 Z2939 57),Z7793,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z683,Z4927,Z683,Z683⟩,⟨Z1553,(R (R Z5437 u32 32) u96 96),Z1553,Z1553⟩,⟨(R u62 Z2356 62),Z6585,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3328⟩⟩,⟨⟨⟨Z291,Z3596,Z291,Z291⟩,⟨Z976,(R (R Z5089 u32 32) u96 96),Z976,Z976⟩,⟨(R Z1922 u69 69),(R (R Z5608 u32 32) u96 96),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R (R (R Z2608 u82 82) u118 118) u122 122),(R Z7092 u82 82),(R (R (R Z2608 u82 82) u118 118) u122 122),(R (R (R Z2608 u82 82) u118 118) u122 122)⟩⟩,⟨⟨Z459,Z3801,Z459,Z459⟩,⟨(R u7 Z1141 7),(R (R Z5255 u36 36) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2097 57),(R (R Z5684 u36 36) u100 100),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7487,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z579,Z4791,Z579,Z579⟩,⟨(R u28 Z1351 28),(R (R Z5359 u36 36) u100 100),(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨Z2245,Z5786,Z2245,Z2245⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u7 Z723 7),Z4963,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1675 1),Z5456,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u63 Z2415 63),(R Z6779 u82 82),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3456,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z783 u32 32),(R (R Z4992 u36 36) u100 100),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1746,(R (R Z5515 u32 32) u96 96),Z1746,Z1746⟩,⟨Z2461,Z6884,Z2461,Z2461⟩⟩,⟨⟨(R u71 Z332 71),Z3671,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1022 u82 82) u92 92),(R (R Z5133 u36 36) u100 100),(R (R Z1022 u82 82) u92 92),(R (R Z1022 u82 82) u92 92)⟩,⟨Z1977,(R (R Z5630 u32 32) u96 96),Z1977,Z1977⟩,⟨Z2660,(R Z7212 u82 82),Z2660,Z2660⟩⟩,⟨⟨Z490,Z3854,Z490,Z490⟩,⟨Z1209,Z5294,Z1209,Z1209⟩,⟨Z2159,Z5713,Z2159,Z2159⟩,⟨Z2864,(R Z7584 u83 83),Z2864,Z2864⟩⟩,⟨⟨Z626,(R (R Z4839 u36 36) u100 100),Z626,Z626⟩,⟨(R u28 Z1414 28),Z5388,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R Z2290 u100 100),Z5821,(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3071⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3506,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u1 Z817 1),Z5016,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1802,Z5545,Z1802,Z1802⟩,⟨(R u128 Z2499 128),(R Z6903 u82 82),(R u128 Z2499 128),(R u128 Z2499 128)⟩⟩,⟨⟨(R u71 Z364 71),Z3722,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1070 u69 69),Z5184,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u71 Z2018 71),(R (R Z5653 u36 36) u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2689 u36 36),(R Z7293 u82 82),(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨Z529,Z3880,Z529,Z529⟩,⟨(R u121 Z1265 121),Z5321,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2198,Z5744,Z2198,Z2198⟩,⟨Z2910,Z7771,Z2910,Z2910⟩⟩,⟨⟨Z654,Z4894,Z654,Z654⟩,⟨Z1490,Z5412,Z1490,Z1490⟩,⟨(R Z2321 u61 61),Z5847,(R Z2321 u61 61),(R Z2321 u61 61)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u100 100),Z3566,(R (R Z192 u67 67) u100 100),(R (R Z192 u67 67) u100 100)⟩,⟨Z935,Z5045,Z935,Z935⟩,⟨Z1899,(R (R (R (R Z5594 u32 32) u36 36) u96 96) u100 100),Z1899,Z1899⟩,⟨(R u121 Z2551 121),Z7031,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u65 Z422 65),Z3775,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1102 u54 54),(R (R Z5242 u32 32) u96 96),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z2071,(R (R Z5670 u36 36) u100 100),Z2071,Z2071⟩,⟨Z2719,(R Z7410 u82 82),Z2719,Z2719⟩⟩,⟨⟨(R u28 Z556 28),(R (R Z4755 u32 32) u96 96),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u28 Z1302 28),(R (R Z5345 u32 32) u96 96),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2232,Z5770,Z2232,Z2232⟩,⟨(R u57 Z2946 57),Z7809,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z4940 u36 36) u100 100),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1590,(R (R Z5441 u32 32) u96 96),Z1590,Z1590⟩,⟨(R u62 Z2364 62),Z6715,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3352⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3611,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z980,(R (R (R (R Z5115 u32 32) u36 36) u96 96) u100 100),Z980,Z980⟩,⟨Z1928,(R (R Z5612 u32 32) u96 96),Z1928,Z1928⟩,⟨Z2613,Z7158,Z2613,Z2613⟩⟩,⟨⟨Z470,Z3808,Z470,Z470⟩,⟨(R u7 Z1148 7),Z5261,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2117 121),(R (R Z5689 u36 36) u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2771 u125 125),(R (R Z7497 u82 82) u83 83),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z587,Z4806,Z587,Z587⟩,⟨Z1386,Z5365,Z1386,Z1386⟩,⟨Z2252,Z5793,Z2252,Z2252⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z739 71),Z4972,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1695 65),Z5466,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2429,Z6790,Z2429,Z2429⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3472,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z795,(R (R Z4996 u36 36) u100 100),Z795,Z795⟩,⟨Z1758,(R (R Z5519 u32 32) u96 96),Z1758,Z1758⟩,⟨(R Z2475 u64 64),(R Z6888 u83 83),(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z3690,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1044 u5 5),Z5141,(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R u7 Z1987 7),(R (R Z5635 u32 32) u96 96),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2664 u83 83),Z7227,(R Z2664 u83 83),(R Z2664 u83 83)⟩⟩,⟨⟨Z499,Z3861,Z499,Z499⟩,⟨Z1221,Z5301,Z1221,Z1221⟩,⟨Z2164,Z5723,Z2164,Z2164⟩,⟨(R Z2875 u127 127),(R Z7604 u83 83),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z632,(R (R Z4844 u36 36) u100 100),Z632,Z632⟩,⟨Z1447,Z5394,Z1447,Z1447⟩,⟨Z2295,Z5829,Z2295,Z2295⟩,(R Z3092 u64 64)⟩⟩,⟨⟨⟨Z141,Z3522,Z141,Z141⟩,⟨(R (R Z859 u82 82) u83 83),Z5025,(R (R Z859 u82 82) u83 83),(R (R Z859 u82 82) u83 83)⟩,⟨(R (R Z1814 u67 67) u100 100),Z5567,(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨(R u57 Z2509 57),(R Z6919 u83 83),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z368 71),Z3737,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1075 u69 69),(R (R Z5209 u32 32) u96 96),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u71 Z2023 71),(R (R Z5657 u36 36) u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2694,(R Z7316 u82 82),Z2694,Z2694⟩⟩,⟨⟨(R Z541 u67 67),Z3884,(R Z541 u67 67),(R Z541 u67 67)⟩,⟨(R u121 Z1274 121),(R (R Z5328 u36 36) u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2212,Z5753,Z2212,Z2212⟩,⟨(R u128 Z2921 128),Z7778,(R u128 Z2921 128),(R u128 Z2921 128)⟩⟩,⟨⟨Z663,(R (R Z4908 u32 32) u96 96),Z663,Z663⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5419 u36 36) u100 100),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2339,Z5855,Z2339,Z2339⟩,(R u128 (R u126 Z3302 126) 128)⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3582,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R Z942 u3 3),Z5052,(R Z942 u3 3),(R Z942 u3 3)⟩,⟨Z1905,(R (R Z5599 u32 32) u96 96),Z1905,Z1905⟩,⟨Z2570,(R Z7055 u83 83),Z2570,Z2570⟩⟩,⟨⟨(R u65 Z430 65),Z3782,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5247 u36 36) u100 100),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R Z2078 u100 100),(R (R Z5675 u36 36) u100 100),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7456,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u28 Z563 28),(R (R Z4771 u32 32) u96 96),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z5349 u32 32) u96 96),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2236,Z5775,Z2236,Z2236⟩,⟨(R u121 Z2956 121),Z7841,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z707 7),Z4945,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1602 u96 96) u127 127),(R (R Z5446 u36 36) u100 100),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2401,Z6733,Z2401,Z2401⟩,Z3359⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3633,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u28 Z984 28),(R (R Z5119 u32 32) u96 96),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R Z1945 u54 54),(R (R Z5617 u32 32) u96 96),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨Z2629,Z7170,Z2629,Z2629⟩⟩,⟨⟨Z478,Z3824,Z478,Z478⟩,⟨(R u71 Z1165 71),Z5270,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2125 121),(R (R Z5694 u36 36) u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u63 Z2830 63),(R Z7518 u82 82),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R Z595 u92 92),Z4824,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R (R Z1391 u83 83) u92 92),Z5373,(R (R Z1391 u83 83) u92 92),(R (R Z1391 u83 83) u92 92)⟩,⟨Z2261,Z5798,Z2261,Z2261⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u71 Z746 71),(R (R (R (R Z4979 u32 32) u36 36) u96 96) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1703 65),Z5483,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2438,(R Z6801 u82 82),Z2438,Z2438⟩,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3445,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z758,(R (R Z4984 u32 32) u96 96),Z758,Z758⟩,⟨Z1729,Z5504,Z1729,Z1729⟩,⟨(R Z2451 u127 127),(R Z6815 u83 83),(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨(R u7 Z316 7),Z3647,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u28 Z990 28),(R (R Z5124 u32 32) u96 96),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1957,(R (R Z5622 u32 32) u96 96),Z1957,Z1957⟩,⟨Z2640,Z7193,Z2640,Z2640⟩⟩,⟨⟨Z483,Z3829,Z483,Z483⟩,⟨Z1195,Z5278,Z1195,Z1195⟩,⟨Z2138,(R (R Z5700 u36 36) u100 100),Z2138,Z2138⟩,⟨(R u63 Z2840 63),(R Z7557 u82 82),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z602,(R (R Z4831 u32 32) u96 96),Z602,Z602⟩,⟨(R u28 Z1398 28),Z5378,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2275,Z5809,Z2275,Z2275⟩,(R u121 Z3046 121)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3491,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z806,Z5002,Z806,Z806⟩,⟨(R Z1764 u100 100),(R (R Z5525 u36 36) u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u128 Z2486 128),Z6894,(R u128 Z2486 128),(R u128 Z2486 128)⟩⟩,⟨⟨(R u7 Z341 7),Z3708,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1053,Z5150,Z1053,Z1053⟩,⟨(R u7 Z1996 7),(R (R Z5641 u32 32) u96 96),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2671,Z7261,Z2671,Z2671⟩⟩,⟨⟨(R Z518 u3 3),Z3873,(R Z518 u3 3),(R Z518 u3 3)⟩,⟨(R Z1232 u96 96),Z5308,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R (R Z2185 u110 110) u122 122),Z5730,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z2885,Z7682,Z2885,Z2885⟩⟩,⟨⟨(R Z646 u69 69),Z4864,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R Z1469 u61 61),Z5400,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2304,Z5838,Z2304,Z2304⟩,(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u36 36),Z3545,(R (R Z166 u3 3) u36 36),(R (R Z166 u3 3) u36 36)⟩,⟨Z882,Z5034,Z882,Z882⟩,⟨Z1879,(R (R (R (R Z5587 u32 32) u36 36) u96 96) u100 100),Z1879,Z1879⟩,⟨(R u121 Z2538 121),(R Z6950 u82 82),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u1 Z389 1),Z3756,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1081,(R (R (R (R Z5235 u32 32) u36 36) u96 96) u100 100),Z1081,Z1081⟩,⟨(R Z2052 u36 36),(R (R Z5663 u36 36) u100 100),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2703,Z7367,Z2703,Z2703⟩⟩,⟨⟨Z547,Z4736,Z547,Z547⟩,⟨Z1282,Z5337,Z1282,Z1282⟩,⟨Z2221,Z5762,Z2221,Z2221⟩,⟨(R u57 Z2935 57),Z7788,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z677,Z4918,Z677,Z677⟩,⟨(R u62 Z1518 62),(R (R Z5434 u32 32) u96 96),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R Z2347 u125 125),Z5869,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3319⟩⟩,⟨⟨⟨Z288,Z3593,Z288,Z288⟩,⟨Z973,(R (R Z5075 u32 32) u96 96),Z973,Z973⟩,⟨(R Z1919 u69 69),(R (R Z5604 u32 32) u96 96),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R Z2586 u54 54),Z7077,(R Z2586 u54 54),(R Z2586 u54 54)⟩⟩,⟨⟨Z452,Z3789,Z452,Z452⟩,⟨(R u7 Z1135 7),(R (R Z5252 u36 36) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2086 57),(R (R Z5681 u36 36) u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2758,Z7464,Z2758,Z2758⟩⟩,⟨⟨Z574,Z4782,Z574,Z574⟩,⟨(R u28 Z1346 28),(R (R Z5356 u36 36) u100 100),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2241,Z5781,Z2241,Z2241⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7850,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z719 7),Z4950,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1663 1),(R (R Z5451 u36 36) u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u63 Z2409 63),Z6761,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3451,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z776,(R (R Z4988 u32 32) u96 96),Z776,Z776⟩,⟨(R Z1736 u36 36),(R (R Z5512 u32 32) u96 96),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2455,Z6855,Z2455,Z2455⟩⟩,⟨⟨(R u71 Z322 71),Z3663,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1019 u82 82) u83 83),(R (R Z5129 u36 36) u100 100),(R (R Z1019 u82 82) u83 83),(R (R Z1019 u82 82) u83 83)⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z5627 u32 32) u96 96),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2647,(R Z7203 u82 82),Z2647,Z2647⟩⟩,⟨⟨Z487,Z3837,Z487,Z487⟩,⟨Z1205,Z5287,Z1205,Z1205⟩,⟨Z2151,Z5709,Z2151,Z2151⟩,⟨Z2855,(R Z7564 u82 82),Z2855,Z2855⟩⟩,⟨⟨(R Z620 u5 5),(R (R Z4835 u32 32) u96 96),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R u28 Z1408 28),Z5384,(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2284,Z5818,Z2284,Z2284⟩,(R u121 Z3059 121)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3501,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z810 u96 96),Z5013,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R (R Z1789 u3 3) u36 36),(R (R Z5530 u36 36) u100 100),(R (R Z1789 u3 3) u36 36),(R (R Z1789 u3 3) u36 36)⟩,⟨(R u128 Z2490 128),Z6898,(R u128 Z2490 128),(R u128 Z2490 128)⟩⟩,⟨⟨(R u71 Z361 71),Z3716,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1060,Z5168,Z1060,Z1060⟩,⟨(R u71 Z2012 71),(R (R Z5647 u32 32) u96 96),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2679,Z7269,Z2679,Z2679⟩⟩,⟨⟨Z523,Z3877,Z523,Z523⟩,⟨(R u57 Z1239 57),Z5317,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2189,Z5736,Z2189,Z2189⟩,⟨(R (R Z2900 u54 54) u64 64),Z7711,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R Z651 u69 69),Z4876,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1484,Z5408,Z1484,Z1484⟩,⟨(R Z2318 u61 61),Z5843,(R Z2318 u61 61),(R Z2318 u61 61)⟩,(R (R u62 (R (R Z3194 u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z3550,(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,⟨Z887,Z5040,Z887,Z887⟩,⟨(R Z1895 u5 5),(R (R (R (R Z5591 u32 32) u36 36) u96 96) u100 100),(R Z1895 u5 5),(R Z1895 u5 5)⟩,⟨(R u121 Z2547 121),Z7006,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u65 Z415 65),Z3761,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1098 u54 54),(R (R Z5239 u32 32) u96 96),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z2058,(R (R Z5667 u36 36) u100 100),Z2058,Z2058⟩,⟨(R Z2715 u100 100),Z7396,(R Z2715 u100 100),(R Z2715 u100 100)⟩⟩,⟨⟨Z553,Z4747,Z553,Z553⟩,⟨Z1293,(R (R Z5342 u32 32) u96 96),Z1293,Z1293⟩,⟨Z2226,Z5766,Z2226,Z2226⟩,⟨(R u57 Z2940 57),Z7795,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z689,Z4929,Z689,Z689⟩,⟨(R u63 Z1566 63),(R (R Z5438 u32 32) u96 96),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u62 Z2358 62),Z6589,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3335⟩⟩,⟨⟨⟨Z292,Z3606,Z292,Z292⟩,⟨Z977,(R (R Z5090 u36 36) u100 100),Z977,Z977⟩,⟨(R Z1923 u69 69),(R (R Z5609 u32 32) u96 96),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R (R Z2610 u82 82) u122 122),(R Z7106 u83 83),(R (R Z2610 u82 82) u122 122),(R (R Z2610 u82 82) u122 122)⟩⟩,⟨⟨Z466,Z3803,Z466,Z466⟩,⟨(R u7 Z1143 7),(R (R Z5256 u36 36) u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2099 57),(R (R Z5685 u36 36) u100 100),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7488,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z581,Z4796,Z581,Z581⟩,⟨Z1358,(R (R Z5360 u36 36) u100 100),Z1358,Z1358⟩,⟨Z2246,Z5790,Z2246,Z2246⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u7 Z725 7),(R (R Z4966 u32 32) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1689 65),Z5458,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u63 Z2417 63),(R Z6780 u83 83),(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3458,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z785,(R (R Z4993 u36 36) u100 100),Z785,Z785⟩,⟨Z1755,(R (R Z5516 u32 32) u96 96),Z1755,Z1755⟩,⟨Z2463,Z6885,Z2463,Z2463⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z3675,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1023,(R (R Z5135 u36 36) u100 100),Z1023,Z1023⟩,⟨(R u7 Z1981 7),(R (R Z5632 u32 32) u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2661 u83 83),(R Z7221 u83 83),(R Z2661 u83 83),(R Z2661 u83 83)⟩⟩,⟨⟨Z491,Z3858,Z491,Z491⟩,⟨Z1212,Z5295,Z1212,Z1212⟩,⟨Z2160,Z5715,Z2160,Z2160⟩,⟨(R Z2872 u127 127),(R Z7599 u83 83),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z628,(R (R Z4840 u36 36) u100 100),Z628,Z628⟩,⟨(R (R u28 Z1415 28) u32 32),Z5390,(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨Z2291,Z5825,Z2291,Z2291⟩,(R u28 Z3080 28)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3517,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u1 Z823 1),Z5017,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1805,Z5547,Z1805,Z1805⟩,⟨(R u128 Z2500 128),Z6905,(R u128 Z2500 128),(R u128 Z2500 128)⟩⟩,⟨⟨(R u71 Z365 71),Z3729,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1072 u69 69),(R (R Z5195 u32 32) u96 96),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u71 Z2019 71),(R (R Z5654 u36 36) u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2690 u36 36),(R Z7294 u83 83),(R Z2690 u36 36),(R Z2690 u36 36)⟩⟩,⟨⟨Z535,Z3881,Z535,Z535⟩,⟨(R u121 Z1268 121),Z5323,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2200,Z5745,Z2200,Z2200⟩,⟨Z2911,Z7772,Z2911,Z2911⟩⟩,⟨⟨Z655,Z4896,Z655,Z655⟩,⟨(R (R Z1495 u94 94) u125 125),Z5413,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2332,Z5848,Z2332,Z2332⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨Z247,Z3568,Z247,Z247⟩,⟨(R Z938 u3 3),Z5047,(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z1900,(R (R (R (R Z5595 u32 32) u36 36) u96 96) u100 100),Z1900,Z1900⟩,⟨Z2556,Z7033,Z2556,Z2556⟩⟩,⟨⟨(R u65 Z424 65),Z3776,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1105,(R (R Z5243 u32 32) u96 96),Z1105,Z1105⟩,⟨Z2072,(R (R Z5672 u36 36) u100 100),Z2072,Z2072⟩,⟨Z2731,Z7433,Z2731,Z2731⟩⟩,⟨⟨(R u28 Z558 28),(R (R Z4756 u36 36) u100 100),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1305,(R (R Z5346 u32 32) u96 96),Z1305,Z1305⟩,⟨Z2233,Z5771,Z2233,Z2233⟩,⟨(R u57 Z2947 57),Z7810,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4941,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1591,(R (R Z5443 u36 36) u100 100),Z1591,Z1591⟩,⟨(R u62 Z2365 62),Z6716,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3353⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3613,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u28 Z981 28),(R (R Z5116 u32 32) u96 96),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1931,(R (R Z5613 u32 32) u96 96),Z1931,Z1931⟩,⟨Z2619,Z7163,Z2619,Z2619⟩⟩,⟨⟨Z473,Z3809,Z473,Z473⟩,⟨(R u7 Z1149 7),Z5264,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2119 121),(R (R Z5690 u36 36) u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2825,(R (R Z7498 u82 82) u83 83),Z2825,Z2825⟩⟩,⟨⟨Z590,Z4811,Z590,Z590⟩,⟨(R (R Z1388 u83 83) u92 92),Z5366,(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2254,Z5794,Z2254,Z2254⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z740 71),Z4973,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1698 65),Z5467,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2431,Z6791,Z2431,Z2431⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨Z35,Z3473,Z35,Z35⟩,⟨Z797,(R (R Z4997 u36 36) u100 100),Z797,Z797⟩,⟨(R Z1759 u100 100),(R (R Z5521 u36 36) u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2477 u64 64),Z6889,(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z3691,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1046 u5 5),Z5142,(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨(R u7 Z1990 7),(R (R Z5636 u32 32) u96 96),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2665 u83 83),Z7239,(R Z2665 u83 83),(R Z2665 u83 83)⟩⟩,⟨⟨Z503,Z3862,Z503,Z503⟩,⟨Z1224,Z5303,Z1224,Z1224⟩,⟨Z2166,Z5725,Z2166,Z2166⟩,⟨(R Z2876 u127 127),(R Z7607 u83 83),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z635,(R (R Z4845 u36 36) u100 100),Z635,Z635⟩,⟨Z1449,Z5395,Z1449,Z1449⟩,⟨Z2296,Z5830,Z2296,Z2296⟩,(R u128 Z3102 128)⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3524,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨Z873,Z5026,Z873,Z873⟩,⟨(R (R Z1815 u67 67) u100 100),Z5568,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R u57 Z2512 57),Z6924,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z369 71),Z3738,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1076,Z5211,Z1076,Z1076⟩,⟨Z2024,(R (R Z5658 u36 36) u100 100),Z2024,Z2024⟩,⟨Z2696,(R Z7317 u82 82),Z2696,Z2696⟩⟩,⟨⟨(R Z543 u67 67),Z3885,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u121 Z1276 121),Z5330,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2216,Z5754,Z2216,Z2216⟩,⟨(R u128 Z2922 128),Z7779,(R u128 Z2922 128),(R u128 Z2922 128)⟩⟩,⟨⟨Z664,Z4910,Z664,Z664⟩,⟨(R Z1499 u125 125),Z5427,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2342 u110 110) u125 125),Z5857,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,(R u128 (R u126 Z3304 126) 128)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3585,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R Z943 u3 3),Z5054,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1908,(R (R Z5600 u32 32) u96 96),Z1908,Z1908⟩,⟨Z2576,Z7060,Z2576,Z2576⟩⟩,⟨⟨(R u65 Z431 65),Z3783,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R Z5248 u36 36) u100 100),(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,⟨(R Z2079 u100 100),(R (R Z5676 u36 36) u100 100),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7457,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z564,(R (R Z4772 u36 36) u100 100),Z564,Z564⟩,⟨(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R Z5350 u32 32) u96 96),(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R (R Z1339 u82 82) u94 94) u122 122)⟩,⟨Z2237,Z5776,Z2237,Z2237⟩,⟨(R u121 Z2957 121),Z7843,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z710 7),Z4946,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R Z5447 u36 36) u100 100),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2402,Z6744,Z2402,Z2402⟩,Z3372⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3635,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u28 Z985 28),(R (R Z5120 u32 32) u96 96),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R Z1948 u54 54),(R (R Z5618 u32 32) u96 96),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2632,Z7171,Z2632,Z2632⟩⟩,⟨⟨Z479,Z3825,Z479,Z479⟩,⟨(R u71 Z1169 71),Z5271,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2126 121),(R (R Z5695 u36 36) u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u63 Z2833 63),(R Z7519 u82 82),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R Z596 u92 92),(R (R (R (R Z4826 u32 32) u36 36) u96 96) u100 100),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R (R Z1392 u83 83) u92 92),Z5374,(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨(R Z2267 u36 36),Z5799,(R Z2267 u36 36),(R Z2267 u36 36)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u71 Z748 71),(R (R Z4980 u32 32) u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1704 65),Z5485,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2440,(R Z6803 u82 82),Z2440,Z2440⟩,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3446,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z765,(R (R Z4985 u32 32) u96 96),Z765,Z765⟩,⟨Z1732,(R (R (R (R Z5509 u32 32) u36 36) u96 96) u100 100),Z1732,Z1732⟩,⟨(R Z2452 u127 127),Z6835,(R Z2452 u127 127),(R Z2452 u127 127)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z3649,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z1015,(R (R Z5125 u32 32) u96 96),Z1015,Z1015⟩,⟨Z1963,(R (R Z5623 u32 32) u96 96),Z1963,Z1963⟩,⟨Z2642,Z7198,Z2642,Z2642⟩⟩,⟨⟨Z484,Z3830,Z484,Z484⟩,⟨Z1198,Z5281,Z1198,Z1198⟩,⟨Z2141,(R (R Z5702 u36 36) u100 100),Z2141,Z2141⟩,⟨Z2848,(R Z7558 u82 82),Z2848,Z2848⟩⟩,⟨⟨Z605,(R (R Z4832 u32 32) u96 96),Z605,Z605⟩,⟨(R u28 Z1402 28),Z5379,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2278,Z5811,Z2278,Z2278⟩,(R u121 Z3047 121)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3495,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z807 u96 96),Z5004,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1765,(R (R Z5526 u36 36) u100 100),Z1765,Z1765⟩,⟨Z2487,Z6895,Z2487,Z2487⟩⟩,⟨⟨(R u7 Z342 7),Z3710,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1054,Z5151,Z1054,Z1054⟩,⟨(R u7 Z1997 7),(R (R Z5643 u32 32) u96 96),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2673,Z7262,Z2673,Z2673⟩⟩,⟨⟨(R Z519 u3 3),Z3874,(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R Z1233 u96 96),Z5310,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R Z2186 u122 122),Z5733,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z2888,Z7687,Z2888,Z2888⟩⟩,⟨⟨(R Z647 u69 69),Z4865,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R Z1470 u61 61),Z5401,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2310,Z5839,Z2310,Z2310⟩,(R u62 Z3189 62)⟩⟩,⟨⟨⟨Z181,Z3546,Z181,Z181⟩,⟨Z883,Z5037,Z883,Z883⟩,⟨Z1885,(R (R (R (R Z5588 u32 32) u36 36) u96 96) u100 100),Z1885,Z1885⟩,⟨(R u121 Z2541 121),(R Z6955 u82 82),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u1 Z392 1),Z3757,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1082,(R (R Z5236 u32 32) u96 96),Z1082,Z1082⟩,⟨(R Z2053 u36 36),(R (R Z5664 u36 36) u100 100),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2705,Z7372,Z2705,Z2705⟩⟩,⟨⟨(R u28 Z549 28),(R (R Z4738 u32 32) u96 96),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1288,Z5338,Z1288,Z1288⟩,⟨Z2222,Z5763,Z2222,Z2222⟩,⟨(R u57 Z2936 57),Z7790,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z679,(R (R Z4924 u32 32) u96 96),Z679,Z679⟩,⟨(R u62 Z1519 62),(R (R Z5435 u32 32) u96 96),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u62 Z2351 62),Z6029,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3321⟩⟩,⟨⟨⟨Z289,Z3594,Z289,Z289⟩,⟨Z974,Z5078,Z974,Z974⟩,⟨(R Z1920 u69 69),(R (R Z5605 u32 32) u96 96),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2589,Z7078,Z2589,Z2589⟩⟩,⟨⟨Z453,Z3799,Z453,Z453⟩,⟨(R u7 Z1137 7),(R (R Z5253 u36 36) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2089 57),(R (R Z5682 u36 36) u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2761,Z7465,Z2761,Z2761⟩⟩,⟨⟨Z576,(R (R Z4786 u32 32) u96 96),Z576,Z576⟩,⟨(R u28 Z1347 28),(R (R Z5357 u36 36) u100 100),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2242,Z5783,Z2242,Z2242⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7851,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4953 u32 32) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1666 1),(R (R Z5452 u36 36) u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u63 Z2411 63),Z6762,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3454,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z779 u32 32),(R (R Z4989 u32 32) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1743,(R (R Z5513 u32 32) u96 96),Z1743,Z1743⟩,⟨Z2456,Z6880,Z2456,Z2456⟩⟩,⟨⟨(R u71 Z330 71),Z3665,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1020 u82 82) u83 83) u92 92),(R (R Z5131 u36 36) u100 100),(R (R (R Z1020 u82 82) u83 83) u92 92),(R (R (R Z1020 u82 82) u83 83) u92 92)⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z5628 u32 32) u96 96),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2651,(R Z7204 u82 82),Z2651,Z2651⟩⟩,⟨⟨Z488,Z3839,Z488,Z488⟩,⟨(R Z1206 u32 32),Z5290,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2154,Z5710,Z2154,Z2154⟩,⟨Z2858,(R Z7565 u82 82),Z2858,Z2858⟩⟩,⟨⟨(R Z621 u5 5),(R (R Z4836 u32 32) u96 96),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R u28 Z1409 28),Z5386,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2287,Z5819,Z2287,Z2287⟩,(R u121 Z3060 121)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3503,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z811,Z5014,Z811,Z811⟩,⟨(R (R Z1790 u3 3) u36 36),Z5542,(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,⟨(R u128 Z2497 128),Z6899,(R u128 Z2497 128),(R u128 Z2497 128)⟩⟩,⟨⟨(R u71 Z362 71),Z3718,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1062,Z5169,Z1062,Z1062⟩,⟨(R u71 Z2013 71),(R (R Z5648 u32 32) u96 96),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2681,Z7291,Z2681,Z2681⟩⟩,⟨⟨Z525,Z3878,Z525,Z525⟩,⟨(R u57 Z1242 57),Z5318,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2194,Z5741,Z2194,Z2194⟩,⟨(R (R Z2902 u54 54) u64 64),Z7727,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z652,Z4878,Z652,Z652⟩,⟨Z1485,Z5409,Z1485,Z1485⟩,⟨(R Z2319 u61 61),Z5844,(R Z2319 u61 61),(R Z2319 u61 61)⟩,(R u63 Z3231 63)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),Z3551,(R (R Z190 u67 67) u100 100),(R (R Z190 u67 67) u100 100)⟩,⟨Z888,Z5042,Z888,Z888⟩,⟨(R Z1897 u5 5),(R (R (R (R Z5592 u32 32) u36 36) u96 96) u100 100),(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨(R u121 Z2548 121),Z7008,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u65 Z418 65),Z3762,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1100 u54 54),(R (R Z5240 u32 32) u96 96),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z2059,(R (R Z5668 u36 36) u100 100),Z2059,Z2059⟩,⟨(R Z2717 u100 100),(R (R Z7398 u82 82) u83 83),(R Z2717 u100 100),(R Z2717 u100 100)⟩⟩,⟨⟨(R u28 Z554 28),Z4748,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u28 Z1299 28),(R (R Z5343 u32 32) u96 96),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2228,Z5768,Z2228,Z2228⟩,⟨(R u57 Z2941 57),Z7796,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z699 u94 94),Z4932,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u63 Z1569 63),(R (R Z5439 u32 32) u96 96),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u62 Z2360 62),Z6597,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3337⟩⟩,⟨⟨⟨Z293,Z3609,Z293,Z293⟩,⟨(R u28 Z978 28),(R (R Z5102 u32 32) u96 96),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1924,(R (R Z5610 u32 32) u96 96),Z1924,Z1924⟩,⟨(R (R (R Z2611 u82 82) u118 118) u122 122),Z7125,(R (R (R Z2611 u82 82) u118 118) u122 122),(R (R (R Z2611 u82 82) u118 118) u122 122)⟩⟩,⟨⟨Z467,Z3805,Z467,Z467⟩,⟨(R u7 Z1145 7),Z5258,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2112 121),(R (R Z5687 u36 36) u100 100),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z2769 u118 118) u125 125),(R (R Z7490 u82 82) u83 83),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z583,(R (R Z4800 u32 32) u96 96),Z583,Z583⟩,⟨Z1367,(R (R Z5361 u36 36) u100 100),Z1367,Z1367⟩,⟨Z2248,Z5791,Z2248,Z2248⟩,Z3018⟩,⟨⟨(R u71 Z733 71),(R (R Z4967 u36 36) u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1692 65),Z5462,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2423,Z6784,Z2423,Z2423⟩,Z3410⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3469,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z788,(R (R Z4994 u36 36) u100 100),Z788,Z788⟩,⟨Z1756,(R (R Z5517 u32 32) u96 96),Z1756,Z1756⟩,⟨Z2469,Z6886,Z2469,Z2469⟩⟩,⟨⟨Z334,Z3677,Z334,Z334⟩,⟨Z1027,Z5138,Z1027,Z1027⟩,⟨(R u7 Z1984 7),(R (R Z5633 u32 32) u96 96),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2662 u83 83),(R Z7223 u83 83),(R Z2662 u83 83),(R Z2662 u83 83)⟩⟩,⟨⟨Z492,Z3859,Z492,Z492⟩,⟨Z1215,Z5296,Z1215,Z1215⟩,⟨Z2161,Z5717,Z2161,Z2161⟩,⟨(R Z2873 u127 127),(R Z7601 u83 83),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z629,(R (R Z4842 u36 36) u100 100),Z629,Z629⟩,⟨(R u28 Z1418 28),Z5391,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R Z2293 u100 100),Z5826,(R Z2293 u100 100),(R Z2293 u100 100)⟩,(R u28 Z3081 28)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3519,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z854 65),Z5018,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1808,Z5548,Z1808,Z1808⟩,⟨(R Z2502 u110 110),Z6906,(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨(R u71 Z366 71),Z3733,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1073 u69 69),Z5198,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u71 Z2021 71),(R (R Z5655 u36 36) u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2691 u36 36),Z7298,(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨Z538,Z3882,Z538,Z538⟩,⟨(R u121 Z1270 121),Z5325,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2207,Z5748,Z2207,Z2207⟩,⟨(R u128 Z2913 128),Z7773,(R u128 Z2913 128),(R u128 Z2913 128)⟩⟩,⟨⟨Z657,Z4898,Z657,Z657⟩,⟨(R (R Z1496 u94 94) u125 125),Z5415,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2334,Z5850,Z2334,Z2334⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨Z265,Z3570,Z265,Z265⟩,⟨(R Z940 u3 3),Z5048,(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z1902,(R (R (R (R Z5596 u32 32) u36 36) u96 96) u100 100),Z1902,Z1902⟩,⟨Z2560,Z7038,Z2560,Z2560⟩⟩,⟨⟨(R u65 Z427 65),Z3778,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1123 u82 82) u94 94),(R (R Z5244 u32 32) u96 96),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨Z2076,(R (R Z5673 u36 36) u100 100),Z2076,Z2076⟩,⟨Z2735,Z7435,Z2735,Z2735⟩⟩,⟨⟨(R u28 Z560 28),Z4769,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1313,(R (R Z5347 u32 32) u96 96),Z1313,Z1313⟩,⟨Z2234,Z5772,Z2234,Z2234⟩,⟨(R (R u57 Z2948 57) u61 61),Z7812,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4942,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R Z1600 u96 96),(R (R Z5444 u36 36) u100 100),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u62 Z2367 62),Z6731,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3355⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3620,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z982,(R (R Z5117 u32 32) u96 96),Z982,Z982⟩,⟨Z1937,(R (R Z5614 u32 32) u96 96),Z1937,Z1937⟩,⟨Z2620,Z7164,Z2620,Z2620⟩⟩,⟨⟨Z476,Z3818,Z476,Z476⟩,⟨(R u71 Z1158 71),Z5266,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2121 121),(R (R Z5691 u36 36) u100 100),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2826,(R Z7508 u82 82),Z2826,Z2826⟩⟩,⟨⟨(R Z593 u92 92),(R (R Z4813 u32 32) u96 96),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R (R Z1389 u83 83) u92 92),Z5369,(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2255,Z5796,Z2255,Z2255⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z742 71),Z4975,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1700 65),Z5468,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2432,(R (R Z6793 u82 82) u83 83),Z2432,Z2432⟩,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3475,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z799,(R (R Z4998 u36 36) u100 100),Z799,Z799⟩,⟨(R Z1760 u100 100),(R (R Z5522 u36 36) u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2478 u64 64),Z6890,(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨(R u7 Z338 7),Z3694,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1049 u5 5),Z5143,(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨(R u7 Z1992 7),(R (R Z5638 u32 32) u96 96),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2666,Z7258,Z2666,Z2666⟩⟩,⟨⟨(R Z514 u3 3),Z3863,(R Z514 u3 3),(R Z514 u3 3)⟩,⟨Z1227,Z5304,Z1227,Z1227⟩,⟨Z2171,Z5727,Z2171,Z2171⟩,⟨(R Z2877 u127 127),Z7657,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z638,(R (R Z4846 u36 36) u100 100),Z638,Z638⟩,⟨Z1455,Z5397,Z1455,Z1455⟩,⟨Z2297,Z5832,Z2297,Z2297⟩,(R u128 Z3103 128)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),Z3528,(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,⟨Z875,Z5029,Z875,Z875⟩,⟨(R (R Z1816 u67 67) u100 100),Z5572,(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,⟨(R u57 Z2516 57),(R Z6932 u82 82),(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u71 Z370 71),Z3739,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1077,Z5212,Z1077,Z1077⟩,⟨Z2030,(R (R Z5659 u36 36) u100 100),Z2030,Z2030⟩,⟨Z2697,(R Z7323 u83 83),Z2697,Z2697⟩⟩,⟨⟨(R Z544 u67 67),Z3886,(R Z544 u67 67),(R Z544 u67 67)⟩,⟨(R u121 Z1277 121),Z5333,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2217,Z5755,Z2217,Z2217⟩,⟨Z2923,Z7781,Z2923,Z2923⟩⟩,⟨⟨Z669,Z4911,Z669,Z669⟩,⟨(R u62 Z1507 62),(R (R (R (R Z5431 u32 32) u36 36) u96 96) u100 100),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R (R Z2344 u110 110) u125 125),Z5858,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,(R u128 (R (R Z3315 u96 96) u127 127) 128)⟩⟩,⟨⟨⟨Z285,Z3586,Z285,Z285⟩,⟨Z970,(R (R Z5060 u32 32) u96 96),Z970,Z970⟩,⟨Z1909,(R (R Z5601 u32 32) u96 96),Z1909,Z1909⟩,⟨(R Z2581 u54 54),(R Z7068 u82 82),(R Z2581 u54 54),(R Z2581 u54 54)⟩⟩,⟨⟨Z436,Z3784,Z436,Z436⟩,⟨(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R Z5249 u36 36) u100 100),(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R (R Z1128 u82 82) u94 94) u118 118)⟩,⟨(R Z2081 u100 100),(R (R Z5677 u36 36) u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7458,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u28 Z565 28),Z4776,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),(R (R Z5352 u36 36) u100 100),(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122)⟩,⟨Z2238,Z5777,Z2238,Z2238⟩,⟨(R u121 Z2961 121),Z7845,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z713 7),Z4947,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R Z5448 u36 36) u100 100),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u63 Z2404 63),Z6749,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3375⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3642,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u28 Z987 28),(R (R Z5121 u32 32) u96 96),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R Z1949 u54 54),(R (R Z5619 u32 32) u96 96),(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨Z2633,Z7172,Z2633,Z2633⟩⟩,⟨⟨Z480,Z3826,Z480,Z480⟩,⟨(R u71 Z1171 71),Z5273,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2128 121),(R (R Z5696 u36 36) u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u63 Z2834 63),(R Z7536 u82 82),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R Z597 u92 92),(R (R Z4827 u32 32) u96 96),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R Z1393 u83 83),Z5375,(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨Z2269,Z5800,Z2269,Z2269⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z749 71),(R (R Z4981 u32 32) u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1706,Z5489,Z1706,Z1706⟩,⟨(R Z2448 u127 127),(R Z6807 u83 83),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3430⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42989 ok42989)
