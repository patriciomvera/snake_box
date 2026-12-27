import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s29328 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 128652189499498) (lf 155653) (lf 155653)) (node (lf 6862972516324592599178) (lf 112157702848564) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912791199888) (lf 972862187813158934) (lf 114912791199888) (lf 114912791199888)) (lf 3350935)) (node (node (lf 1433759) (lf 8486276978811053899804) (lf 1433759) (lf 1433759)) (node (lf 3557187605) (lf 119859250413626) (lf 3557187605) (lf 3557187605)) (node (lf 119311374647448) (lf 7674638256163890004000) (lf 119311374647448) (lf 119311374647448)) (lf 3178813)) (node (node (lf 119309428072601) (lf 94566456066088) (lf 119309428072601) (lf 119309428072601)) (node (lf 1515697) (lf 126458199326806) (lf 1515697) (lf 1515697)) (node (lf 108203214782563847118798886) (lf 7969930282029413957674) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3441009)) (node (node (lf 88521223381137) (lf 11543150636) (lf 88521223381137) (lf 88521223381137)) (node (lf 15638143177) (lf 7305631306099873546252) (lf 15638143177) (lf 15638143177)) (node (lf 1957999) (lf 8781623065464292442182) (lf 1957999) (lf 1957999)) (lf 425991))) (node (node (node (lf 106663500726410) (lf 94568200896536) (lf 106663500726410) (lf 106663500726410)) (node (lf 96768634470564) (lf 15435874356) (lf 96768634470564) (lf 96768634470564)) (node (lf 8043744303020015894674) (lf 909823886718533654) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3326223)) (node (node (lf 1450129) (lf 100066027552796) (lf 1450129) (lf 1450129)) (node (lf 1107986675685277862) (lf 112163608428616) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 122060489179290) (lf 8781587015776552484896) (lf 122060489179290) (lf 122060489179290)) (lf 3342667)) (node (node (lf 6862900449933387776138) (lf 900822184887795752) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 14295867587) (lf 15301738596) (lf 14295867587) (lf 14295867587)) (node (lf 135805189808295) (lf 8781541988576371720240) (lf 135805189808295) (lf 135805189808295)) (lf 3187075)) (node (node (lf 15235080355) (lf 837764096207568940) (lf 15235080355) (lf 15235080355)) (node (lf 8634058124478226456714) (lf 8781587004781436207116) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 62129856913489) (lf 8781695132953935151192) (lf 62129856913489) (lf 62129856913489)) (lf 100064887177270))) (node (node (node (lf 614411) (lf 8486457120597125791768) (lf 614411) (lf 614411)) (node (lf 11879702695) (lf 7379535399074901999670) (lf 11879702695) (lf 11879702695)) (node (lf 52232641372183) (lf 936857579513495574) (lf 52232641372183) (lf 52232641372183)) (lf 3326235)) (node (node (lf 29139004497941) (lf 116558702215196) (lf 29139004497941) (lf 29139004497941)) (node (lf 104466155389082) (lf 1026930674659786824) (lf 104466155389082) (lf 104466155389082)) (node (lf 6913040483) (lf 855785095410728998) (lf 6913040483) (lf 6913040483)) (lf 3359063)) (node (node (lf 720662262378037388) (lf 109959216431144) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 127007083520195) (lf 1053968764695822438) (lf 127007083520195) (lf 127007083520195)) (node (lf 57731273269289) (lf 972886383511928902) (lf 57731273269289) (lf 57731273269289)) (lf 85770362912779)) (node (node (lf 56628540153895) (lf 11543642156) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436465223) (lf 7453205263087864905748) (lf 5436465223) (lf 5436465223)) (lf 2023603) (lf 109960491827272))) (node (node (node (lf 918828891648401546) (lf 837755296490520604) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 91882494582086001678942224) (lf 12214845494) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1777753) (lf 7453205266386399789082) (lf 1777753) (lf 1777753)) (lf 3309867)) (node (node (lf 84022336846697872777953286) (lf 1026906484464451612) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11732412989545260630046) (lf 117661971955796) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1876069) (lf 8191327237512327004198) (lf 1876069) (lf 1876069)) (lf 3424613)) (node (node (lf 10805829787) (lf 917544) (lf 10805829787) (lf 10805829787)) (node (lf 1477237858288402505) (lf 7453151215494289850380) (lf 1477237858288402505) (lf 1477237858288402505)) (node (lf 61030076801099) (lf 8560181067388035842110) (lf 61030076801099) (lf 61030076801099)) (lf 837764098019508268)) (node (node (lf 57727649128487) (lf 1026922976333217844) (lf 57727649128487) (lf 57727649128487)) (node (lf 14966972615) (lf 7674737328758622568468) (lf 14966972615) (lf 14966972615)) (lf 16577781975) (lf 15435874315)))) (node (node (node (node (lf 286731) (lf 702645108243398680) (lf 286731) (lf 286731)) (node (lf 8633913991695749628042) (lf 1053958868151468084) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5839167571) (lf 855771894291628054) (lf 5839167571) (lf 5839167571)) (lf 3383707)) (node (node (lf 1187857) (lf 774704906270769180) (lf 1187857) (lf 1187857)) (node (lf 34638307680279) (lf 128655343566906) (lf 34638307680279) (lf 34638307680279)) (node (lf 52232909905995) (lf 1044936279357980704) (lf 52232909905995) (lf 52232909905995)) (lf 3350935)) (node (node (lf 85231410240267290920763402) (lf 119852807651368) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5033746499) (lf 14362329174) (lf 5033746499) (lf 5033746499)) (node (lf 135805726957799) (lf 8781623050071129653290) (lf 135805726957799) (lf 135805726957799)) (lf 3359091)) (node (node (lf 725166411895472272) (lf 94566053478444) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 99740291179273090748661770) (lf 8560009903114404757516) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826438324327) (lf 8560226109981379395658) (lf 69826438324327) (lf 69826438324327)) (lf 126453166161972))) (node (node (node (lf 319495) (lf 1053925882802372632) (lf 319495) (lf 319495)) (node (lf 1433647) (lf 1032244) (lf 1433647) (lf 1433647)) (node (lf 186922681647124) (lf 1071953475719790614) (lf 186922681647124) (lf 186922681647124)) (lf 3326229)) (node (node (lf 1204243) (lf 7379535384781250838556) (lf 1204243) (lf 1204243)) (node (lf 12416630936) (lf 117661166649416) (lf 12416630936) (lf 12416630936)) (node (lf 69825364451359) (lf 828753601907441700) (lf 69825364451359) (lf 69825364451359)) (lf 3457357)) (node (node (lf 8043618172539877081226) (lf 12482723880) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 15369609417) (lf 15435956326) (lf 15369609417) (lf 15369609417)) (node (lf 9076843046387410583718) (lf 8781560002974881234992) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3383707)) (node (node (lf 1351717) (lf 8633977040986658373676) (lf 1351717) (lf 1351717)) (node (lf 44535388921869) (lf 720657306387398676) (lf 44535388921869) (lf 44535388921869)) (lf 1657386792662138960) (lf 12482723847))) (node (node (node (lf 1663115) (lf 954846692342661144) (lf 1663115) (lf 1663115)) (node (lf 12819226795) (lf 900819988549009462) (lf 12819226795) (lf 12819226795)) (node (lf 119311441748167) (lf 972888576092618774) (lf 119311441748167) (lf 119311441748167)) (lf 3277089)) (node (node (lf 46732801122309) (lf 954848890963263516) (lf 46732801122309) (lf 46732801122309)) (node (lf 483373) (lf 109959216758856) (lf 483373) (lf 483373)) (node (lf 6913024035) (lf 972878685722574886) (lf 6913024035) (lf 6913024035)) (lf 3440987)) (node (node (lf 87971467526284) (lf 1053954470104891432) (lf 87971467526284) (lf 87971467526284)) (node (lf 127008023044291) (lf 128651317149802) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500738633) (lf 972888582535184458) (lf 66527500738633) (lf 66527500738633)) (lf 327687)) (node (node (lf 88859811084653856798556166) (lf 1053936878321745964) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6375989323) (lf 828753600833699860) (lf 6375989323) (lf 6375989323)) (lf 135255098540210) (lf 14227767307))) (node (node (node (lf 385035) (lf 10469310492) (lf 385035) (lf 385035)) (node (lf 11879686289) (lf 100064014762038) (lf 11879686289) (lf 11879686289)) (node (lf 66526426882121) (lf 8560009910810986151962) (lf 66526426882121) (lf 66526426882121)) (lf 3211569)) (node (node (lf 84023517546408279781031942) (lf 1035913683719208988) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819325087) (lf 981901274516242516) (lf 12819325087) (lf 12819325087)) (node (lf 195719848542244) (lf 8781695105466144456742) (lf 195719848542244) (lf 195719848542244)) (lf 3424615)) (node (node (lf 14966579355) (lf 125351842578472) (lf 14966579355) (lf 14966579355)) (node (lf 1646791) (lf 8559955859918876213260) (lf 1646791) (lf 1646791)) (node (lf 1630363545429098538) (lf 7969930293024530235454) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 94566456066059)) (node (node (lf 1333122667527872548) (lf 102262634922036) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 1712209) (lf 7969930269934786052116) (lf 1712209) (lf 1712209)) (lf 1693419988264484952) (lf 983051)))) (node (node (node (node (lf 548899) (lf 8633778871607937433624) (lf 548899) (lf 548899)) (node (lf 26941055131661) (lf 14362001460) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698586323) (lf 972865486348091414) (lf 14698586323) (lf 14698586323)) (lf 3260685)) (node (node (lf 3288604689) (lf 963856087936040988) (lf 3288604689) (lf 3288604689)) (node (lf 101717107957927) (lf 8486529196882861523002) (lf 101717107957927) (lf 101717107957927)) (node (lf 1558297154224209946) (lf 7453376406470775062560) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3227975)) (node (node (lf 102815008792731) (lf 128649974415400) (lf 102815008792731) (lf 102815008792731)) (node (lf 1859779) (lf 126458467762266) (lf 1859779) (lf 1859779)) (node (lf 135805324288167) (lf 1071957878195994672) (lf 135805324288167) (lf 135805324288167)) (lf 3252619)) (node (node (lf 2886000675) (lf 819749697698054188) (lf 2886000675) (lf 2886000675)) (node (lf 120410282221763) (lf 8781442889593360089100) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407411994831) (lf 8781623067663315697738) (lf 131407411994831) (lf 131407411994831)) (lf 9329115188))) (node (node (node (lf 13423018128) (lf 100065759117336) (lf 13423018128) (lf 13423018128)) (node (lf 7449485359) (lf 125352782102580) (lf 7449485359) (lf 7449485359)) (node (lf 14564368533) (lf 122058139484182) (lf 14564368533) (lf 14564368533)) (lf 3277079)) (node (node (lf 10403094675) (lf 837755300114546716) (lf 10403094675) (lf 10403094675)) (node (lf 34638576115755) (lf 125357748158536) (lf 34638576115755) (lf 34638576115755)) (node (lf 122610245099679) (lf 1044936279626416164) (lf 122610245099679) (lf 122610245099679)) (lf 3244369)) (node (node (lf 2214830107) (lf 102262098051112) (lf 2214830107) (lf 2214830107)) (node (lf 125358017413314) (lf 15704457322) (lf 125358017413314) (lf 125358017413314)) (node (lf 62129454243941) (lf 8191327243009885143088) (lf 62129454243941) (lf 62129454243941)) (lf 3506559)) (node (node (lf 55528894341157) (lf 954857687056285740) (lf 55528894341157) (lf 55528894341157)) (node (lf 182524299550732) (lf 999880487445118996) (lf 182524299550732) (lf 182524299550732)) (lf 974931) (lf 1053944576715079738))) (node (node (node (lf 81000834017446539126980612) (lf 126454038577176) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040583343) (lf 117659958689846) (lf 16040583343) (lf 16040583343)) (node (lf 122609976631495) (lf 1071971067906097174) (lf 122609976631495) (lf 122609976631495)) (lf 3227943)) (node (node (lf 117108257235091) (lf 963856090620674076) (lf 117108257235091) (lf 117108257235091)) (node (lf 368669) (lf 117661435084876) (lf 368669) (lf 368669)) (node (lf 15369789635) (lf 8560145025396877279270) (lf 15369789635) (lf 15369789635)) (lf 3211615)) (node (node (lf 4228128799) (lf 981902372551442472) (lf 4228128799) (lf 4228128799)) (node (lf 1035945575462789314) (lf 5903624713299868942348) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 66528037642281) (lf 1071971072872398928) (lf 66528037642281) (lf 66528037642281)) (lf 128649974317067)) (node (node (lf 127005875364007) (lf 12214255668) (lf 127005875364007) (lf 127005875364007)) (node (lf 7449862223) (lf 7674638249566820237332) (lf 7449862223) (lf 7449862223)) (lf 8121147479) (lf 1053959969877868630))) (node (node (node (lf 81605370723245044590002182) (lf 85769423487004) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3557187619) (lf 8633977048683239768122) (lf 3557187619) (lf 3557187619)) (node (lf 66526426865689) (lf 1044936278955327514) (lf 66526426865689) (lf 66526426865689)) (lf 3326257)) (node (node (lf 48930482233367) (lf 94561490010152) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015911309471) (lf 14227996756) (lf 105015911309471) (lf 105015911309471)) (node (lf 15638241445) (lf 7674701312056231444522) (lf 15638241445) (lf 15638241445)) (lf 3441003)) (node (node (lf 10625473221738958618640) (lf 128650914381864) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 14564270279) (lf 855760899175268364) (lf 14564270279) (lf 14564270279)) (node (lf 131407411962027) (lf 8560262132181328658494) (lf 131407411962027) (lf 131407411962027)) (lf 102263909990452)) (node (node (lf 102816082665643) (lf 13422362676) (lf 102816082665643) (lf 102816082665643)) (node (lf 101553901283135817486237712) (lf 8560262109091584475156) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 69826438225983) (lf 1053967664244621323)))) (node (node (node (node (lf 1597579) (lf 981868287690604568) (lf 1597579) (lf 1597579)) (node (lf 97318390292621) (lf 14630469684) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430134467) (lf 1044926379994693654) (lf 14430134467) (lf 14430134467)) (lf 3211535)) (node (node (lf 10805715085) (lf 1053928081825628188) (lf 10805715085) (lf 10805715085)) (node (lf 135802505322663) (lf 1035930176393625658) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610245001371) (lf 7674755349754201849888) (lf 122610245001371) (lf 122610245001371)) (lf 3457353)) (node (node (lf 120409073885339) (lf 954863182198259752) (lf 120409073885339) (lf 120409073885339)) (node (lf 15235375299) (lf 14630764634) (lf 15235375299) (lf 15235375299)) (node (lf 127008828350631) (lf 8781505959779352690736) (lf 127008828350631) (lf 127008828350631)) (lf 3449251)) (node (node (lf 12013838499) (lf 7822257251347178405932) (lf 12013838499) (lf 12013838499)) (node (lf 129207314800843) (lf 8560181039900245147660) (lf 129207314800843) (lf 129207314800843)) (node (lf 1076488969238724782) (lf 8781623070961850581072) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 1026920779927552054))) (node (node (node (lf 1138699) (lf 109961363914776) (lf 1138699) (lf 1138699)) (node (lf 4228243495) (lf 126452293746740) (lf 4228243495) (lf 4228243495)) (node (lf 52232775720983) (lf 936853181466918934) (lf 52232775720983) (lf 52232775720983)) (lf 3195163)) (node (node (lf 14161240211) (lf 8486403079600620503068) (lf 14161240211) (lf 14161240211)) (node (lf 105015911276699) (lf 13422755912) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610177917086) (lf 828755801064947750) (lf 122610177917086) (lf 122610177917086)) (lf 3375445)) (node (node (lf 88521223397525) (lf 13422362664) (lf 88521223397525) (lf 88521223397525)) (node (lf 98530627489893313900199942) (lf 1032312) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454243913) (lf 8781695110963702595632) (lf 62129454243913) (lf 62129454243913)) (lf 837755296490422283)) (node (node (lf 15302172834) (lf 119858310889516) (lf 15302172834) (lf 15302172834)) (node (lf 14027432077) (lf 7674539170375017906196) (lf 14027432077) (lf 14027432077)) (lf 679987) (lf 102263037575179))) (node (node (node (lf 112711552868493) (lf 10201579544) (lf 112711552868493) (lf 112711552868493)) (node (lf 62125695672361) (lf 126456051843126) (lf 62125695672361) (lf 62125695672361)) (node (lf 1108007568621101266) (lf 1044957166320730134) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3457321)) (node (node (lf 116558434312338) (lf 128653330300956) (lf 116558434312338) (lf 116558434312338)) (node (lf 69823216705583) (lf 128656551526476) (lf 69823216705583) (lf 69823216705583)) (node (lf 15504007331) (lf 8560199068592405823526) (lf 15504007331) (lf 15504007331)) (lf 3342687)) (node (node (lf 6375596059) (lf 119854284357672) (lf 6375596059) (lf 6375596059)) (node (lf 48933703852103) (lf 6493920523659648335884) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638249700) (lf 1071984267011932264) (lf 15638249700) (lf 15638249700)) (lf 9329049640)) (node (node (lf 126456052433063) (lf 100064014286900) (lf 126456052433063) (lf 126456052433063)) (node (lf 16040730831) (lf 1044936278552674324) (lf 16040730831) (lf 16040730831)) (lf 8523800631) (lf 119855223881739))) (node (node (node (lf 1695889) (lf 7379472334386467536924) (lf 1695889) (lf 1695889)) (node (lf 12282388627) (lf 116560715481146) (lf 12282388627) (lf 12282388627)) (node (lf 119311441764505) (lf 8560262112390119358490) (lf 119311441764505) (lf 119311441764505)) (lf 3359031)) (node (node (lf 14563877013) (lf 1026915279751708712) (lf 14563877013) (lf 14563877013)) (node (lf 12819243169) (lf 1053958868554301524) (lf 12819243169) (lf 12819243169)) (node (lf 61029942616103) (lf 8560181056392919564330) (lf 61029942616103) (lf 61029942616103)) (lf 3309935)) (node (node (lf 1297054836503805968) (lf 837764092583641132) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 1777865) (lf 7305604284502109274124) (lf 1777865) (lf 1777865)) (node (lf 130857656139946) (lf 8781560015069509140550) (lf 130857656139946) (lf 130857656139946)) (lf 112159514787892)) (node (node (lf 129205167038635) (lf 109959619084340) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912724066449) (lf 792718200033984534) (lf 114912724066449) (lf 114912724066449)) (lf 3187075) (lf 1053968765970890854))))) (node (node (node (node (node (lf 286725) (lf 128652189565034) (lf 286725) (lf 286725)) (node (lf 8633859947400709554314) (lf 112158642372660) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912791167120) (lf 1044919782924828694) (lf 114912791167120) (lf 114912791167120)) (lf 3482023)) (node (node (lf 1695903) (lf 8633850931400998748188) (lf 1695903) (lf 1695903)) (node (lf 3557072917) (lf 981886980865081402) (lf 3557072917) (lf 3557072917)) (node (lf 119311374549144) (lf 7969786161343779700768) (lf 119311374549144) (lf 119311374549144)) (lf 3244351)) (node (node (lf 14564139161) (lf 100059182432296) (lf 14564139161) (lf 14564139161)) (node (lf 1515681) (lf 128657222615126) (lf 1515681) (lf 1515681)) (node (lf 131407277777123) (lf 8560226092389193351210) (lf 131407277777123) (lf 131407277777123)) (lf 3457393)) (node (node (lf 10805813401) (lf 1035922479140732972) (lf 10805813401) (lf 10805813401)) (node (lf 1663051) (lf 7453205258689818394636) (lf 1663051) (lf 1663051)) (node (lf 62129856929895) (lf 8560289158177139441734) (lf 62129856929895) (lf 62129856929895)) (lf 425995))) (node (node (node (lf 1409392645) (lf 774702707247513624) (lf 1409392645) (lf 1409392645)) (node (lf 96768634470540) (lf 15704342580) (lf 96768634470540) (lf 96768634470540)) (node (lf 1744981) (lf 936845484885409814) (lf 1744981) (lf 1744981)) (lf 3178773)) (node (node (lf 1712273) (lf 8633895967397272535068) (lf 1712273) (lf 1712273)) (node (lf 1107989974287311014) (lf 116561655005256) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 120410617757850) (lf 8560262115688654241824) (lf 120410617757850) (lf 120410617757850)) (lf 3375437)) (node (node (lf 8043492070650799079562) (lf 918836583665713192) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15369609411) (lf 15301804132) (lf 15369609411) (lf 15369609411)) (node (lf 9076870068535266394310) (lf 7674755358550294872112) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3219847)) (node (node (lf 12013887651) (lf 837764096744439852) (lf 12013887651) (lf 12013887651)) (node (lf 8634058123378647646346) (lf 8560262104693537964044) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 62129856913457) (lf 100064887242806))) (node (node (node (lf 1155211) (lf 8634031073187070640152) (lf 1155211) (lf 1155211)) (node (lf 12819243183) (lf 102266795671606) (lf 12819243183) (lf 12819243183)) (node (lf 65426780905495) (lf 972886377069330454) (lf 65426780905495) (lf 65426780905495)) (lf 3178785)) (node (node (lf 46731190542357) (lf 8486457122796149047324) (lf 46731190542357) (lf 46731190542357)) (node (lf 102816283967642) (lf 1035937872975020104) (lf 102816283967642) (lf 102816283967642)) (node (lf 7181475939) (lf 891813892429758502) (lf 7181475939) (lf 7181475939)) (lf 3342681)) (node (node (lf 87971467575444) (lf 109959619084328) (lf 87971467575444) (lf 87971467575444)) (node (lf 118211393167559) (lf 126451891175526) (lf 118211393167559) (lf 118211393167559)) (node (lf 66528037642341) (lf 1044943977549987910) (lf 66528037642341) (lf 66528037642341)) (lf 3489988619)) (node (node (lf 30239724199971) (lf 11543707692) (lf 30239724199971) (lf 30239724199971)) (node (lf 6376005711) (lf 7674566191972782178324) (lf 6376005711) (lf 6376005711)) (lf 1859795) (lf 112157702848523))) (node (node (node (lf 918828892453707914) (lf 900805692213231644) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 11216124826914795126800) (lf 1035927978309894198) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 48934106603593) (lf 7674566195271317061658) (lf 48934106603593) (lf 48934106603593)) (lf 3326251)) (node (node (lf 84023517438318590189256710) (lf 1026906485001322524) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11732696719070564040734) (lf 963886876543598676) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 195720049893474) (lf 8560262118987189125158) (lf 195720049893474) (lf 195720049893474)) (lf 3457381)) (node (node (lf 12819112095) (lf 983080) (lf 12819112095) (lf 12819112095)) (node (lf 14027399367) (lf 7674512144379207122956) (lf 14027399367) (lf 14027399367)) (node (lf 61030076801067) (lf 7674755366246876266558) (lf 61030076801067) (lf 61030076801067)) (lf 11543085067)) (node (node (lf 57727649128485) (lf 1035930175722176564) (lf 57727649128485) (lf 57727649128485)) (node (lf 16040714439) (lf 8560181044298291658772) (lf 16040714439) (lf 16040714439)) (lf 16577781943) (lf 15704342535)))) (node (node (node (node (lf 548875) (lf 7895909108658213191704) (lf 548875) (lf 548875)) (node (lf 1417261) (lf 116555749425204) (lf 1417261) (lf 1417261)) (node (lf 6107603027) (lf 891800691847462934) (lf 6107603027) (lf 6107603027)) (lf 3178765)) (node (node (lf 2214731789) (lf 837755296490618908) (lf 2214731789) (lf 2214731789)) (node (lf 34638307581975) (lf 12483166266) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909840411) (lf 7674701306558673305632) (lf 52232909840411) (lf 52232909840411)) (lf 3547567)) (node (node (lf 85232590831888008332066826) (lf 426024) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1630403) (lf 1035945570495938646) (lf 1630403) (lf 1630403)) (node (lf 131407277777095) (lf 936849889374634032) (lf 131407277777095) (lf 131407277777095)) (lf 3391859)) (node (node (lf 1335331) (lf 94566456131628) (lf 1335331) (lf 1335331)) (node (lf 99740291233317385788735498) (lf 828753600296828940) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 110620845065368920025317422) (lf 8781587038866296668234) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 128652189450292))) (node (node (node (lf 581639) (lf 83570400329752) (lf 581639) (lf 581639)) (node (lf 3288719403) (lf 1035953265466703924) (lf 3288719403) (lf 3288719403)) (node (lf 186922882998292) (lf 111063023042582) (lf 186922882998292) (lf 186922882998292)) (lf 3162391)) (node (node (lf 1543675923) (lf 102265050841116) (lf 1543675923) (lf 1543675923)) (node (lf 1531963) (lf 119860189937736) (lf 1531963) (lf 1531963)) (node (lf 12913148743045081579550) (lf 8560036937906308562980) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3490125)) (node (node (lf 1286173) (lf 1026922976333217832) (lf 1286173) (lf 1286173)) (node (lf 15369674953) (lf 15436021862) (lf 15369674953) (lf 15369674953)) (node (lf 9076870068535266164902) (lf 7969930285327948841008) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3408255)) (node (node (lf 29140078370853) (lf 112161729380396) (lf 29140078370853) (lf 29140078370853)) (node (lf 182524299550794) (lf 792714901499068436) (lf 182524299550794) (lf 182524299550794)) (lf 1657386792662138928) (lf 12482723851))) (node (node (node (lf 1155085) (lf 117657945423896) (lf 1155085) (lf 1155085)) (node (lf 16040452267) (lf 900819989488533558) (lf 16040452267) (lf 16040452267)) (node (lf 122610110881991) (lf 1044946171204288534) (lf 122610110881991) (lf 122610110881991)) (lf 3326241)) (node (node (lf 83417800140907063963435012) (lf 954848891365916700) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 483357) (lf 109959619412040) (lf 483357) (lf 483357)) (node (lf 7181459491) (lf 999900283486847014) (lf 7181459491) (lf 7181459491)) (lf 3473755)) (node (node (lf 1302559) (lf 112158642372648) (lf 1302559) (lf 1302559)) (node (lf 127008023109831) (lf 8456700016) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500738601) (lf 1044946176573243466) (lf 66527500738601) (lf 66527500738601)) (lf 327691)) (node (node (lf 88859811120685952419553286) (lf 94566456688684) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7449731147) (lf 8560036929110215540756) (lf 7449731147) (lf 7449731147)) (lf 2023543) (lf 14228217940))) (node (node (node (lf 647179) (lf 1026906483658653724) (lf 647179) (lf 647179)) (node (lf 97318457409680) (lf 100064014827574) (lf 97318457409680) (lf 97318457409680)) (node (lf 66526426882073) (lf 828753601236353050) (lf 66526426882073) (lf 66526426882073)) (lf 3244337)) (node (node (lf 1253401) (lf 1053928082228723740) (lf 1253401) (lf 1253401)) (node (lf 12819292335) (lf 125358553464916) (lf 12819292335) (lf 12819292335)) (node (lf 195720049893412) (lf 8781442906086034505770) (lf 195720049893412) (lf 195720049893412)) (lf 3457383)) (node (node (lf 14966841503) (lf 125352379449384) (lf 14966841503) (lf 14966841503)) (node (lf 119311039013063) (lf 8781316788803793485836) (lf 119311039013063) (lf 119311039013063)) (node (lf 1630363545428901930) (lf 8560226103384309628990) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 100059182432267)) (node (node (lf 1400875) (lf 102263037575220) (lf 1400875) (lf 1400875)) (node (lf 62127843434573) (lf 8560226080294565445652) (lf 62127843434573) (lf 62127843434573)) (lf 206716307161192) (lf 1138808)))) (node (node (node (node (lf 77978150488493595035746308) (lf 702645112269930520) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055082509) (lf 1035945568885194804) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916739) (lf 999887084514967574) (lf 14295916739) (lf 14295916739)) (lf 3293453)) (node (node (lf 5436088337) (lf 10469408796) (lf 5436088337) (lf 5436088337)) (node (lf 105015777091751) (lf 8634103149472806371386) (lf 105015777091751) (lf 105015777091751)) (node (lf 1558295504352788506) (lf 7674737335355692335136) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3260743)) (node (node (lf 120407194837147) (lf 7516618792) (lf 120407194837147) (lf 120407194837147)) (node (lf 13624729795) (lf 128657491050586) (lf 13624729795) (lf 13624729795)) (node (lf 128108608413863) (lf 7674701315354766327856) (lf 128108608413863) (lf 128108608413863)) (lf 3375481)) (node (node (lf 3422904355) (lf 819749698637578284) (lf 3422904355) (lf 3422904355)) (node (lf 129206375243971) (lf 972878683977744396) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407411994799) (lf 8560289160376162697290) (lf 131407411994799) (lf 131407411994799)) (lf 8456142859))) (node (node (node (lf 1638544) (lf 8043618169236979400728) (lf 1638544) (lf 1638544)) (node (lf 3154468903) (lf 1053968763756265524) (lf 3154468903) (lf 3154468903)) (node (lf 118761551708308) (lf 127555697704982) (lf 118761551708308) (lf 118761551708308)) (lf 3293463)) (node (node (lf 12013707411) (lf 837755300651417628) (lf 12013707411) (lf 12013707411)) (node (lf 34638576050203) (lf 126457259802696) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610177982670) (lf 8560262117887677497380) (lf 122610177982670) (lf 122610177982670)) (lf 3260753)) (node (node (lf 15944730714125) (lf 102262634922024) (lf 15944730714125) (lf 15944730714125)) (node (lf 125358554284226) (lf 15704506474) (lf 125358554284226) (lf 125358554284226)) (node (lf 66527500755045) (lf 8560262124484747264048) (lf 66527500755045) (lf 66527500755045)) (lf 10201686040)) (node (node (lf 125905692565667) (lf 117659287601196) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027432139) (lf 1044916484389912596) (lf 14027432139) (lf 14027432139)) (lf 974899) (lf 102262098051083))) (node (node (node (lf 81000834017453136398098442) (lf 128653061865496) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1450033) (lf 963870383332311094) (lf 1450033) (lf 1450033)) (node (lf 135804653068487) (lf 999917870841004054) (lf 135804653068487) (lf 135804653068487)) (lf 3260711)) (node (node (lf 117108525670547) (lf 119857237147676) (lf 117108525670547) (lf 117108525670547)) (node (lf 1423169371576303644) (lf 119860458373196) (lf 1423169371576303644) (lf 1423169371576303644)) (node (lf 15369789603) (lf 7453376409769309945894) (lf 15369789603) (lf 15369789603)) (lf 3244383)) (node (node (lf 6375612447) (lf 14362001448) (lf 6375612447) (lf 6375612447)) (node (lf 1035945575865450695) (lf 6051198665889813790732) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 62129453998121) (lf 999917876880851032) (lf 62129453998121) (lf 62129453998121)) (lf 128652189450280)) (node (node (lf 100067236438178) (lf 1035927976698888244) (lf 100067236438178) (lf 100067236438178)) (node (lf 14027448523) (lf 8560081965106489327636) (lf 14027448523) (lf 14027448523)) (lf 8121147447) (lf 117656200593419))) (node (node (node (lf 1187979) (lf 85769960357916) (lf 1187979) (lf 1187979)) (node (lf 3959873587) (lf 900822187572265018) (lf 3959873587) (lf 3959873587)) (node (lf 66526426767385) (lf 8560181047596826542106) (lf 66526426767385) (lf 66526426767385)) (lf 3391797)) (node (node (lf 48930482233365) (lf 837764092583575592) (lf 48930482233365) (lf 48930482233365)) (node (lf 860289795624386718) (lf 14228062292) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 127558718603428) (lf 7969849217236121141290) (lf 127558718603428) (lf 127558718603428)) (lf 3457387)) (node (node (lf 10625473221738958618640) (lf 8053981224) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 15638012103) (lf 936825693675896844) (lf 15638012103) (lf 15638012103)) (node (lf 131407411765419) (lf 8781623061066245931070) (lf 131407411765419) (lf 131407411765419)) (lf 109955995041803)) (node (node (lf 129204361732267) (lf 1035937872303685684) (lf 129204361732267) (lf 129204361732267)) (node (lf 12396716465226540220432) (lf 8781623037976501747732) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 1720444884563640414) (lf 125351842578443)))) (node (node (node (node (lf 1335443) (lf 10200875032) (lf 1335443) (lf 1335443)) (node (lf 95119232770189) (lf 119854284357684) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430134419) (lf 936842186350477334) (lf 14430134419) (lf 14430134419)) (lf 3244303)) (node (node (lf 11879456909) (lf 85769423585308) (lf 11879456909) (lf 11879456909)) (node (lf 855785096552530086) (lf 1053944574903140410) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 120410684874907) (lf 7969903254934091546656) (lf 120410684874907) (lf 120410684874907)) (lf 3490121)) (node (node (lf 120407194820755) (lf 963870381587218472) (lf 120407194820755) (lf 120407194820755)) (node (lf 13758963907) (lf 1053962167089184858) (lf 13758963907) (lf 13758963907)) (node (lf 135805726941383) (lf 7674737344151785357360) (lf 135805726941383) (lf 135805726941383)) (lf 3473785)) (node (node (lf 15235063971) (lf 102266124582956) (lf 15235063971) (lf 15235063971)) (node (lf 129207314768067) (lf 7674755338759085572108) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407344681134) (lf 8781650092559614853200) (lf 131407344681134) (lf 131407344681134)) (lf 1035927979182309430))) (node (node (node (lf 106507) (lf 900803495874592792) (lf 106507) (lf 106507)) (node (lf 7449468967) (lf 128650914381876) (lf 7449468967) (lf 7449468967)) (node (lf 48934106488855) (lf 972881979022753814) (lf 48934106488855) (lf 48934106488855)) (lf 3244315)) (node (node (lf 945853788618653843) (lf 8633977032190565351452) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 105015911211163) (lf 13422805064) (lf 105015911211163) (lf 105015911211163)) (node (lf 122609909481630) (lf 8560054953404329705510) (lf 122609909481630) (lf 122609909481630)) (lf 3391829)) (node (node (lf 88521223397517) (lf 1026930672914726952) (lf 88521223397517) (lf 88521223397517)) (node (lf 98531217785703672605851654) (lf 1035953266137808996) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454243881) (lf 972881985465417790) (lf 62129454243881) (lf 62129454243881)) (lf 1053928081825431563)) (node (node (lf 15302230181) (lf 125355869110316) (lf 15302230181) (lf 15302230181)) (node (lf 114362968260748) (lf 7969687075554907602964) (lf 114362968260748) (lf 114362968260748)) (lf 1666396739890462770) (lf 102263910547514))) (node (node (node (lf 112711552966797) (lf 1053925884144992280) (lf 112711552966797) (lf 112711552966797)) (node (lf 62125695672337) (lf 128655075131446) (lf 62125695672337) (lf 62125695672337)) (node (lf 1108004270019068102) (lf 1071984262045827094) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3162411)) (node (node (lf 116558702747794) (lf 10469900316) (lf 116558702747794) (lf 116558702747794)) (node (lf 69823216705567) (lf 13691125836) (lf 69823216705567) (lf 69823216705567)) (node (lf 15772442819) (lf 8781559997477323096102) (lf 15772442819) (lf 15772442819)) (lf 3514795)) (node (node (lf 4228112407) (lf 15301640232) (lf 4228112407) (lf 4228112407)) (node (lf 57729796874311) (lf 828743704692031500) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638249672) (lf 7674737351848366751806) (lf 15638249672) (lf 15638249672)) (lf 9329115176)) (node (node (lf 1035927981531652258) (lf 900822184887795764) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 13893198023) (lf 7674701299961603538964) (lf 13893198023) (lf 13893198023)) (lf 7986798679) (lf 15301640199))) (node (node (node (lf 1302667) (lf 7822194192156302082076) (lf 1302667) (lf 1302667)) (node (lf 12550824099) (lf 954865383100809274) (lf 12550824099) (lf 12550824099)) (node (lf 119311441666201) (lf 828753601639006240) (lf 119311441666201) (lf 119311441666201)) (lf 3424567)) (node (node (lf 119309428007061) (lf 1053936877918584872) (lf 119309428007061) (lf 119309428007061)) (node (lf 1564849) (lf 119861129461846) (lf 1564849) (lf 1564849)) (node (lf 57731273252903) (lf 7674755355251759988778) (lf 57731273252903) (lf 57731273252903)) (lf 3342703)) (node (node (lf 88521357631641) (lf 900814488306352172) (lf 88521357631641) (lf 88521357631641)) (node (lf 1908937) (lf 7453178237092054122508) (lf 1908937) (lf 1908937)) (node (lf 130857655943338) (lf 8560226107782356140102) (lf 130857655943338) (lf 130857655943338)) (lf 116553870114827)) (node (node (lf 102816082649251) (lf 954875276826345524) (lf 102816082649251) (lf 102816082649251)) (node (lf 114912791199944) (lf 101165404733462) (lf 114912791199944) (lf 114912791199944)) (lf 3195139) (lf 126453166243942))))) (node (node (node (node (node (lf 548869) (lf 128651317035019) (lf 548869) (lf 548869)) (node (lf 8633913991695816810634) (lf 14227767348) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 114912656949392) (lf 792721498568917014) (lf 114912656949392) (lf 114912656949392)) (lf 3514795)) (node (node (lf 1695919) (lf 774704905331245084) (lf 1695919) (lf 1695919)) (node (lf 1387137825643986964) (lf 125356808634426) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 119311240331416) (lf 8560081971703559094304) (lf 119311240331416) (lf 119311240331416)) (lf 3277119)) (node (node (lf 972878685320454292) (lf 102258474123304) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 1450145) (lf 14362214486) (lf 1450145) (lf 1450145)) (node (lf 128108608643271) (lf 8781587021274110623786) (lf 128108608643271) (lf 128108608643271)) (lf 3482023)) (node (node (lf 10805813393) (lf 1053936877918650412) (lf 10805813393) (lf 10805813393)) (node (lf 58829979623499) (lf 7674566187574735667212) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826572574827) (lf 8781695123058330501190) (lf 69826572574827) (lf 69826572574827)) (lf 1138740))) (node (node (node (lf 2483134469) (lf 10200973336) (lf 2483134469) (lf 2483134469)) (node (lf 95119165653132) (lf 917556) (lf 95119165653132) (lf 95119165653132)) (node (lf 186922882998354) (lf 999895880608120854) (lf 186922882998354) (lf 186922882998354)) (lf 3195157)) (node (node (lf 11879587985) (lf 819740901605031964) (lf 11879587985) (lf 11879587985)) (node (lf 1107989974220161190) (lf 8634031099575349706824) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1826911) (lf 8781623044573571514400) (lf 1826911) (lf 1826911)) (lf 3391821)) (node (node (lf 8043618172539944263818) (lf 954865381221548072) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 15369674947) (lf 15301853284) (lf 15369674947) (lf 15369674947)) (node (lf 9076870068535266394278) (lf 7969903263730184568880) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3416479)) (node (node (lf 15235113123) (lf 837764097147093036) (lf 15235113123) (lf 15235113123)) (node (lf 8634058124478159274122) (lf 8781695091172493295628) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 62129856716849) (lf 100064014286859))) (node (node (node (lf 1269899) (lf 954846691403137048) (lf 1269899) (lf 1269899)) (node (lf 16040468655) (lf 8486340043499488362550) (lf 16040468655) (lf 16040468655)) (node (lf 103367511432038939215151126) (lf 999907975236206614) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3211553)) (node (node (lf 46732801155093) (lf 8634031075386093895708) (lf 46732801155093) (lf 46732801155093)) (node (lf 855786745484361882) (lf 1053952271484534856) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7181492323) (lf 909828290939273254) (lf 7181492323) (lf 7181492323)) (lf 3359067)) (node (node (lf 87971467575436) (lf 13690830888) (lf 87971467575436) (lf 87971467575436)) (node (lf 127007486189767) (lf 126452293894246) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129454227529) (lf 1071965575314260038) (lf 62129454227529) (lf 62129454227529)) (lf 9328558120)) (node (node (lf 56628540203047) (lf 11543756844) (lf 56628540203047) (lf 56628540203047)) (node (lf 7449747535) (lf 7969714097152671875092) (lf 7449747535) (lf 7449747535)) (lf 1859763) (lf 112159515148364))) (node (node (node (lf 253969) (lf 954848888546983964) (lf 253969) (lf 253969)) (node (lf 11216124826914795094032) (lf 1053942376416755766) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 66526426882133) (lf 7969714100451206758426) (lf 66526426882133) (lf 66526426882133)) (lf 3391789)) (node (node (lf 84023517546404981246148614) (lf 1026906485403975708) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12819325111) (lf 119860995244116) (lf 12819325111) (lf 12819325111)) (node (lf 1603338648727339044) (lf 8781623047872106397734) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3359079)) (node (node (lf 14966595743) (lf 1032232) (lf 14966595743) (lf 14966595743)) (node (lf 14564270279) (lf 7969660049559096819724) (lf 14564270279) (lf 14564270279)) (node (lf 61030076604459) (lf 7969903271426765963326) (lf 61030076604459) (lf 61030076604459)) (lf 1053936877918584843)) (node (node (lf 10920940892388331929636) (lf 1053944574500094004) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 16040845519) (lf 7674755343157132083220) (lf 16040845519) (lf 16040845519)) (lf 16577650871) (lf 15704342539)))) (node (node (node (node (lf 286739) (lf 85772107743256) (lf 286739) (lf 286739)) (node (lf 26941055131685) (lf 116556286296116) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107619411) (lf 909815090625380374) (lf 6107619411) (lf 6107619411)) (lf 3195149)) (node (node (lf 3288473613) (lf 900805692213329948) (lf 3288473613) (lf 3288473613)) (node (lf 11437512784544503578662) (lf 12483231802) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1558297154224275530) (lf 7969849211738563002400) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3162439)) (node (node (lf 85232590957989897410068490) (lf 125351036878888) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1663171) (lf 1053959968065929302) (lf 1663171) (lf 1663171)) (node (lf 131407277777063) (lf 972878686393663536) (lf 131407277777063) (lf 131407277777063)) (lf 3424627)) (node (node (lf 2617548835) (lf 6863008545114027376684) (lf 2617548835) (lf 2617548835)) (node (lf 120410416455883) (lf 8560036924712169029644) (lf 120410416455883) (lf 120410416455883)) (node (lf 110621361578709332299202606) (lf 8191327257303536304202) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 7516618763))) (node (node (node (lf 13490135185) (lf 83570937200664) (lf 13490135185) (lf 13490135185)) (node (lf 3288719399) (lf 125351842578484) (lf 3288719399) (lf 3288719399)) (node (lf 14564368595) (lf 114361557975062) (lf 14564368595) (lf 14564368595)) (lf 3211543)) (node (node (lf 1812111379) (lf 8412553052910864777244) (lf 1812111379) (lf 1812111379)) (node (lf 4228341803) (lf 8634058121173113978952) (lf 4228341803) (lf 4228341803)) (node (lf 12913288357382577569822) (lf 828759099465662500) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3178833)) (node (node (lf 18143888236565) (lf 1035930175722176552) (lf 18143888236565) (lf 18143888236565)) (node (lf 15369674957) (lf 15436071014) (lf 15369674957) (lf 15369674957)) (node (lf 9076870067985174806694) (lf 8560226095687728234544) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3441023)) (node (node (lf 55528357437477) (lf 116559775957036) (lf 55528357437477) (lf 55528357437477)) (node (lf 1495239061920104460) (lf 855765297221779476) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 1657386792259289136) (lf 12483387450))) (node (node (node (lf 80999653353768227677749252) (lf 119856968712216) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819226791) (lf 112162400469046) (lf 12819226791) (lf 12819226791)) (node (lf 135804653084887) (lf 972891874627551254) (lf 135804653084887) (lf 135804653084887)) (lf 3162407)) (node (node (lf 83418980732527781374738436) (lf 117658213859356) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 434221) (lf 116561923440716) (lf 434221) (lf 434221)) (node (lf 15504023779) (lf 1044936279760633894) (lf 15504023779) (lf 15504023779)) (lf 3490139)) (node (node (lf 2214846491) (lf 14227767336) (lf 2214846491) (lf 2214846491)) (node (lf 963883583378350274) (lf 666609712141336588) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 57731139051561) (lf 972891881070067792) (lf 57731139051561) (lf 57731139051561)) (lf 125353654517800)) (node (node (lf 88859811120685952352403462) (lf 837769590141796404) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6375989319) (lf 7674611227969055965204) (lf 6375989319) (lf 6375989319)) (lf 8523817079) (lf 116556688949259))) (node (node (node (lf 647199) (lf 1035913683047612444) (lf 647199) (lf 647199)) (node (lf 1466419) (lf 109963645616186) (lf 1466419) (lf 1466419)) (node (lf 66526426865737) (lf 8560054946807259938842) (lf 66526426865737) (lf 66526426865737)) (lf 3260721)) (node (node (lf 18143619768341) (lf 1053928083168247836) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819292319) (lf 126458065109076) (lf 12819292319) (lf 12819292319)) (node (lf 15638241507) (lf 972878685991010346) (lf 15638241507) (lf 15638241507)) (lf 3359083)) (node (node (lf 999903581619609754) (lf 126451354222632) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 14027399367) (lf 792710503452557324) (lf 14027399367) (lf 14027399367)) (node (lf 1630361895557480490) (lf 8781587032269226901566) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 100064886702132)) (node (node (lf 90067113590792198824411146) (lf 954873077803057204) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 62127843418185) (lf 8781587009179482718228) (lf 62127843418185) (lf 62127843418185)) (lf 206716307161176) (lf 1032203)))) (node (node (node (node (lf 1204363) (lf 702645112806801432) (lf 1204363) (lf 1204363)) (node (lf 11068262641749675245580) (lf 117655261069364) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14295916691) (lf 1044923081459761174) (lf 14295916691) (lf 14295916691)) (lf 3326221)) (node (node (lf 5436219409) (lf 1026906483658752028) (lf 5436219409) (lf 5436219409)) (node (lf 135802102669479) (lf 1026922977138868282) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610245066955) (lf 7969885240535582031904) (lf 122610245066955) (lf 122610245066955)) (lf 3293511)) (node (node (lf 102814874558611) (lf 8053489704) (lf 102814874558611) (lf 102814874558611)) (node (lf 15235342531) (lf 14630649946) (lf 15235342531) (lf 15235342531)) (node (lf 131407143526599) (lf 7969849220534656024624) (lf 131407143526599) (lf 131407143526599)) (lf 3408249)) (node (node (lf 11208532131) (lf 7379535393577343860780) (lf 11208532131) (lf 11208532131)) (node (lf 129207314784459) (lf 1044936278015803404) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407344877774) (lf 8781695125257353756746) (lf 131407344877774) (lf 131407344877774)) (lf 918834384642424839))) (node (node (node (lf 1638552) (lf 102264782405656) (lf 1638552) (lf 1638552)) (node (lf 4228243499) (lf 126451354222644) (lf 4228243499) (lf 4228243499)) (node (lf 1761367) (lf 891817184522125334) (lf 1761367) (lf 1761367)) (lf 3326231)) (node (node (lf 14161191059) (lf 837755301054070812) (lf 14161191059) (lf 14161191059)) (node (lf 11584834533905444192282) (lf 128656283091016) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1004422578034032798) (lf 8560289139485441769508) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3293521)) (node (node (lf 18143888187405) (lf 102263037575208) (lf 18143888187405) (lf 18143888187405)) (node (lf 125358554316994) (lf 983152) (lf 125358554316994) (lf 125358554316994)) (node (lf 57731273498665) (lf 8781623053369664536624) (lf 57731273498665) (lf 57731273498665)) (lf 83571339624459)) (node (node (lf 11544076450) (lf 963864885774172204) (lf 11544076450) (lf 11544076450)) (node (lf 114912724082829) (lf 7305604288900155785236) (lf 114912724082829) (lf 114912724082829)) (lf 811091) (lf 102263910432826))) (node (node (node (lf 95118293082253) (lf 10201464856) (lf 95118293082253) (lf 95118293082253)) (node (lf 62125695688745) (lf 119858981978166) (lf 62125695688745) (lf 62125695688745)) (node (lf 9076798002144061571270) (lf 1044953867785797654) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3309863)) (node (node (lf 117108525703317) (lf 125354795368476) (lf 117108525703317) (lf 117108525703317)) (node (lf 1564735) (lf 125358016593996) (lf 1564735) (lf 1564735)) (node (lf 15772475619) (lf 7674737338654227218470) (lf 15772475619) (lf 15772475619)) (lf 3277151)) (node (node (lf 2080595991) (lf 14630469672) (lf 2080595991) (lf 2080595991)) (node (lf 1035945575865442498) (lf 6124985642184786214924) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 66527500509225) (lf 1044953873154637912) (lf 66527500509225) (lf 66527500509225)) (lf 7516520455)) (node (node (lf 126455515504802) (lf 1053942375476805684) (lf 126455515504802) (lf 126455515504802)) (node (lf 14027448519) (lf 936849887495585812) (lf 14027448519) (lf 14027448519)) (lf 8523800679) (lf 117657073336406))) (node (node (node (lf 1302673) (lf 774704901304713244) (lf 1302673) (lf 1302673)) (node (lf 12550856883) (lf 900822188109135930) (lf 12550856883) (lf 12550856883)) (node (lf 12691760790363645214744) (lf 7674755346455666966554) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3473717)) (node (node (lf 10805780629) (lf 981879282806915112) (lf 10805780629) (lf 10805780629)) (node (lf 12819308721) (lf 14228111444) (lf 12819308721) (lf 12819308721)) (node (lf 1892455) (lf 8781505956480817807402) (lf 1892455) (lf 1892455)) (lf 3162479)) (node (node (lf 1297054836638056464) (lf 8456699944) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 1712329) (lf 972854491231731724) (lf 1712329) (lf 1712329)) (node (lf 129207851638955) (lf 7969903275824812474438) (lf 129207851638955) (lf 129207851638955)) (lf 112155286732807)) (node (node (lf 102815948431523) (lf 109958679560244) (lf 102815948431523) (lf 102815948431523)) (node (lf 12396716465226540187664) (lf 8781695095570539806740) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 1720444884563640382) (lf 125353654616164)))) (node (node (node (node (lf 1597587) (lf 83570400231448) (lf 1597587) (lf 1597587)) (node (lf 97318390243469) (lf 119855223881780) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569923) (lf 1044928579017981974) (lf 14698569923) (lf 14698569923)) (lf 3260687)) (node (node (lf 14026940557) (lf 85769960456220) (lf 14026940557) (lf 14026940557)) (node (lf 9076653869361651925158) (lf 102262635364410) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122060489244874) (lf 7969930276531855818784) (lf 122060489244874) (lf 122060489244874)) (lf 3162443)) (node (node (lf 120409073901723) (lf 12214255656) (lf 120409073901723) (lf 120409073901723)) (node (lf 14295834819) (lf 126459138850916) (lf 14295834819) (lf 14295834819)) (node (lf 135805726941351) (lf 7969885249331675054128) (lf 135805726941351) (lf 135805726941351)) (lf 3506553)) (node (node (lf 11476983971) (lf 8486340038001930223660) (lf 11476983971) (lf 11476983971)) (node (lf 8043708269824413548682) (lf 7969930265536739541004) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407076245678) (lf 8781695128555888640080) (lf 131407076245678) (lf 131407076245678)) (lf 1053942375476805643))) (node (node (node (lf 221195) (lf 112160387203096) (lf 221195) (lf 221195)) (node (lf 7449600047) (lf 8053981236) (lf 7449600047) (lf 7449600047)) (node (lf 52232641470487) (lf 999903577189629974) (lf 52232641470487) (lf 52232641470487)) (lf 3277083)) (node (node (lf 1220629) (lf 900805694897848348) (lf 1220629) (lf 1220629)) (node (lf 104466155454634) (lf 1026930673720262728) (lf 104466155454634) (lf 104466155454634)) (node (lf 1004422578034032798) (lf 828759099599880230) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3424597)) (node (node (lf 86322065875085) (lf 1053952271081603112) (lf 86322065875085) (lf 86322065875085)) (node (lf 98531217821735768226848774) (lf 1035953266674679908) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500755017) (lf 1044939579503476798) (lf 66527500755017) (lf 66527500755017)) (lf 85769423388683)) (node (node (lf 1368103) (lf 126455380754476) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 8559982885914686996500) (lf 1695823) (lf 1695823)) (lf 2023651) (lf 13422362631))) (node (node (node (lf 774704907479523466) (lf 774704900767809564) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 62125695639569) (lf 12214730806) (lf 62125695639569) (lf 62125695639569)) (node (lf 1108007568621101254) (lf 7010483408616565243930) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3195179)) (node (node (lf 116558702772373) (lf 10469965852) (lf 116558702772373) (lf 116558702772373)) (node (lf 69823216672815) (lf 13691191372) (lf 69823216672815) (lf 69823216672815)) (node (lf 15772442787) (lf 8560226090190170095654) (lf 15772442787) (lf 15772442787)) (lf 3375461)) (node (node (lf 6375596055) (lf 15435874344) (lf 6375596055) (lf 6375596055)) (node (lf 57730333810761) (lf 7010429357724455305228) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638233288) (lf 7969885257028256448574) (lf 15638233288) (lf 15638233288)) (lf 8456044555)) (node (node (lf 26940786663461) (lf 954865381221548084) (lf 26940786663461) (lf 26940786663461)) (node (lf 14966972619) (lf 8560145015501272629268) (lf 14966972619) (lf 14966972619)) (lf 7986798647) (lf 15301640203))) (node (node (node (lf 1433739) (lf 7895981168451274506268) (lf 1433739) (lf 1433739)) (node (lf 12550824083) (lf 117660227125306) (lf 12550824083) (lf 12550824083)) (node (lf 119311307448473) (lf 8560036935707285307424) (lf 119311307448473) (lf 119311307448473)) (lf 3522871)) (node (node (lf 12416458905) (lf 94565516541992) (lf 12416458905) (lf 12416458905)) (node (lf 1564833) (lf 981902374027870294) (lf 1564833) (lf 1564833)) (node (lf 61029808136231) (lf 7969903260431649685546) (lf 61029808136231) (lf 61029808136231)) (lf 3375473)) (node (node (lf 10805829789) (lf 954857684640104492) (lf 10805829789) (lf 10805829789)) (node (lf 14564335817) (lf 7674539165976971395084) (lf 14564335817) (lf 14564335817)) (node (lf 129207784521898) (lf 8781587036667273412678) (lf 129207784521898) (lf 129207784521898)) (lf 119852807651339)) (node (node (lf 129205167055019) (lf 981896874993221684) (lf 129205167055019) (lf 129205167055019)) (node (lf 941365585509941392) (lf 855768595756695574) (lf 941365585509941392) (lf 941365585509941392)) (lf 3227907) (lf 126453166309478))))) (node (node (node (node (node (lf 155659) (lf 6346382606463792283672) (lf 155659) (lf 155659)) (node (lf 8633913990596238000266) (lf 1035944469373550644) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1728595) (lf 101165807435798) (lf 1728595) (lf 1728595)) (lf 3547567)) (node (node (lf 927837191354318986) (lf 774704905868115996) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 1499191) (lf 126456320278586) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 8781442900588476366880) (lf 1794139) (lf 1794139)) (lf 3309887)) (node (node (lf 1269787) (lf 116553870114856) (lf 1269787) (lf 1269787)) (node (lf 104465954111648) (lf 14362280022) (lf 104465954111648) (lf 104465954111648)) (node (lf 128108608643239) (lf 8560262121186212380714) (lf 128108608643239) (lf 128108608643239)) (lf 3506545)) (node (node (lf 10805780625) (lf 94565516607532) (lf 10805780625) (lf 10805780625)) (node (lf 99739700883462732043010058) (lf 7969714092754625363980) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826572574823) (lf 8191291228506517274698) (lf 69826572574823) (lf 69826572574823)) (lf 125351036878859))) (node (node (node (lf 188423) (lf 1035911484024455192) (lf 188423) (lf 188423)) (node (lf 96768634421388) (lf 983092) (lf 96768634421388) (lf 96768634421388)) (node (lf 1531272257522515988) (lf 1044931877552914454) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3227925)) (node (node (lf 14027202705) (lf 819740902544556060) (lf 14027202705) (lf 14027202705)) (node (lf 12416639129) (lf 954873079682203720) (lf 12416639129) (lf 12416639129)) (node (lf 69825364451415) (lf 8781695102167609573408) (lf 69825364451415) (lf 69825364451415)) (lf 3440973)) (node (node (lf 8043618171440365453450) (lf 981886979388424232) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 14295867593) (lf 128658296356966) (lf 14295867593) (lf 14295867593)) (node (lf 8781695141208057757862) (lf 8560199074089963962416) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3359103)) (node (node (lf 8338730055520019054755) (lf 109962706092076) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1679437) (lf 693635708220522516) (lf 1679437) (lf 1679437)) (lf 62129454063665) (lf 963872580610506763))) (node (node (node (lf 1400971) (lf 954846691940007960) (lf 1400971) (lf 1400971)) (node (lf 11745452199) (lf 109963377180726) (lf 11745452199) (lf 11745452199)) (node (lf 122610110882003) (lf 1044943972181000214) (lf 122610110882003) (lf 122610110882003)) (lf 3244321)) (node (node (lf 46732801187861) (lf 954848890426392604) (lf 46732801187861) (lf 46732801187861)) (node (lf 483381) (lf 1053952272424058952) (lf 483381) (lf 483381)) (node (lf 6913024067) (lf 936849888703545382) (lf 6913024067) (lf 6913024067)) (lf 3391835)) (node (node (lf 86321998758028) (lf 1035940071326973992) (lf 86321998758028) (lf 86321998758028)) (node (lf 127008023060679) (lf 128650914431082) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129454227497) (lf 936859785516154954) (lf 62129454227497) (lf 62129454227497)) (lf 109960491499560)) (node (node (lf 88858040197222780681601030) (lf 1026915280557473836) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5302214727) (lf 8560009907512451268628) (lf 5302214727) (lf 5302214727)) (lf 1728691) (lf 14227767303))) (node (node (node (lf 385041) (lf 963856087935942684) (lf 385041) (lf 385041)) (node (lf 11879702701) (lf 1053942376819408950) (lf 11879702701) (lf 11879702701)) (node (lf 48934106603545) (lf 8191075029336124031002) (lf 48934106603545) (lf 48934106603545)) (lf 3178801)) (node (node (lf 84023517546408279848181766) (lf 8634112140179386712092) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12819325103) (lf 8486484175180238897236) (lf 12819325103) (lf 12819325103)) (node (lf 1603338648727339044) (lf 8560289140584953397286) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3408231)) (node (node (lf 12819095707) (lf 1035953265466703912) (lf 12819095707) (lf 12819095707)) (node (lf 15638012103) (lf 8191020978444014092300) (lf 15638012103) (lf 15638012103)) (node (lf 1630363545429098570) (lf 8560199081786545356862) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 94565516541963)) (node (node (lf 1333122667058085924) (lf 102262098051124) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 8781650092566125297862) (lf 8560199058696801173524) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 135805122822326) (lf 917515)))) (node (node (node (node (lf 548883) (lf 8486204919017992585240) (lf 548883) (lf 548883)) (node (lf 3288703019) (lf 116556688949300) (lf 3288703019) (lf 3288703019)) (node (lf 14430150867) (lf 936836688792256534) (lf 14430150867) (lf 14430150867)) (lf 3244301)) (node (node (lf 5435957261) (lf 954848888547082268) (lf 5435957261) (lf 5435957261)) (node (lf 11437512784544503578646) (lf 12483280954) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1558297154224275482) (lf 8560145022098342395936) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3211591)) (node (node (lf 87421711769747) (lf 126450682724392) (lf 87421711769747) (lf 87421711769747)) (node (lf 1728707) (lf 125358956118106) (lf 1728707) (lf 1728707)) (node (lf 135805324288199) (lf 1044936280431722544) (lf 135805324288199) (lf 135805324288199)) (lf 3506547)) (node (node (lf 2885984291) (lf 100067101294636) (lf 2885984291) (lf 2885984291)) (node (lf 129206509478091) (lf 7969786150348663422988) (lf 129206509478091) (lf 129206509478091)) (node (lf 110621361574202983892762670) (lf 8560262138778398425162) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 9329049652))) (node (node (node (lf 1245328) (lf 83571339853848) (lf 1245328) (lf 1245328)) (node (lf 4228259887) (lf 125352379449396) (lf 4228259887) (lf 4228259887)) (node (lf 14295916693) (lf 118759604551702) (lf 14295916693) (lf 14295916693)) (lf 3227927)) (node (node (lf 1812127763) (lf 8633913981795782049820) (lf 1812127763) (lf 1812127763)) (node (lf 4228341787) (lf 981894677446475848) (lf 4228341787) (lf 4228341787)) (node (lf 122610245099727) (lf 972878685588357156) (lf 122610245099727) (lf 122610245099727)) (lf 3211601)) (node (node (lf 18143888236557) (lf 1053944574500093992) (lf 18143888236557) (lf 18143888236557)) (node (lf 116561924391106) (lf 15704391786) (lf 116561924391106) (lf 116561924391106)) (node (lf 1908841) (lf 8781587024572645507120) (lf 1908841) (lf 1908841)) (lf 3473791)) (node (node (lf 55528894308389) (lf 954857686519414828) (lf 55528894308389) (lf 55528894308389)) (node (lf 182524098199564) (lf 936830091722407956) (lf 182524098199564) (lf 182524098199564)) (lf 974947) (lf 1026922976333217803))) (node (node (node (lf 81000833945388945089052676) (lf 125354526933016) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040452263) (lf 116560447045686) (lf 16040452263) (lf 16040452263)) (node (lf 135804250415303) (lf 1044949469739221014) (lf 135804250415303) (lf 135804250415303)) (lf 3211559)) (node (node (lf 86321931657363) (lf 8634040082585348653084) (lf 86321931657363) (lf 86321931657363)) (node (lf 434205) (lf 8486457149184428113996) (lf 434205) (lf 434205)) (node (lf 15772459235) (lf 1071957877524906022) (lf 15772459235) (lf 15772459235)) (lf 3162463)) (node (node (lf 2214846487) (lf 116555749425192) (lf 2214846487) (lf 2214846487)) (node (lf 1035941177416278210) (lf 5682263784414951669772) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 66528037642313) (lf 1044949475108126800) (lf 66528037642313) (lf 66528037642313)) (lf 126453166161960)) (node (node (lf 127005875298467) (lf 900819985864507444) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449731143) (lf 8560054943508725055508) (lf 7449731143) (lf 7449731143)) (lf 8121147495) (lf 14362435670))) (node (node (node (lf 647215) (lf 1053928081825529884) (lf 647215) (lf 647215)) (node (lf 3691421747) (lf 8412616119798322495546) (lf 3691421747) (lf 3691421747)) (node (lf 48933972287513) (lf 972878684917268506) (lf 48933972287513) (lf 48933972287513)) (lf 3309873)) (node (node (lf 48929945346069) (lf 85770363600924) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015911309487) (lf 128657088397396) (lf 105015911309487) (lf 105015911309487)) (node (lf 15369789605) (lf 1044936280029069354) (lf 15369789605) (lf 15369789605)) (lf 3391851)) (node (node (lf 1318945) (lf 126451891093544) (lf 1318945) (lf 1318945)) (node (lf 128107668906183) (lf 101164465176588) (lf 128107668906183) (lf 128107668906183)) (node (lf 13355938164155175485482) (lf 8191327250706466537534) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 102258474123275)) (node (node (lf 90068884478223274941366282) (lf 981894675969933364) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12396576851988690042896) (lf 8191327227616722354196) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 206716307046488) (lf 1035953267949748324)))) (node (node (node (node (lf 1335435) (lf 702645113209454616) (lf 1335435) (lf 1335435)) (node (lf 97318390292645) (lf 117656200593460) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698602707) (lf 101166210138134) (lf 14698602707) (lf 14698602707)) (lf 3162383)) (node (node (lf 1187981) (lf 1035913683047710748) (lf 1187981) (lf 1187981)) (node (lf 105015642841255) (lf 1026922977675739194) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610245066907) (lf 8560181050895361425440) (lf 122610245066907) (lf 122610245066907)) (lf 3342663)) (node (node (lf 120407060603027) (lf 8456142888) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161633475) (lf 14630715482) (lf 14161633475) (lf 14161633475)) (node (lf 131407143526567) (lf 8191210149419573297200) (lf 131407143526567) (lf 131407143526567)) (lf 3424633)) (node (node (lf 11476967587) (lf 7527109346167288709164) (lf 11476967587) (lf 11476967587)) (node (lf 129206509461699) (lf 7453376395475658784780) (lf 129206509461699) (lf 129206509461699)) (node (lf 131407344877742) (lf 8560262142076933308496) (lf 131407344877742) (lf 131407344877742)) (lf 981884780365135879))) (node (node (node (lf 13423018128) (lf 837753101628162072) (lf 13423018128) (lf 13423018128)) (node (lf 7449468971) (lf 126451891093556) (lf 7449468971) (lf 7449468971)) (node (lf 52232775721031) (lf 909831583300042774) (lf 52232775721031) (lf 52232775721031)) (lf 3162395)) (node (node (lf 12013756563) (lf 109961632350236) (lf 12013756563) (lf 12013756563)) (node (lf 105015911276715) (lf 13422690376) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610177982622) (lf 8781695104366632828964) (lf 122610177982622) (lf 122610177982622)) (lf 3342673)) (node (node (lf 1946329101) (lf 954873077803057192) (lf 1946329101) (lf 1946329101)) (node (lf 1630279) (lf 1032304) (lf 1630279) (lf 1630279)) (node (lf 66528037642343) (lf 8560289146082511536176) (lf 66528037642343) (lf 66528037642343)) (lf 85771235524636)) (node (node (lf 125355869642914) (lf 963864886713696300) (lf 125355869642914) (lf 125355869642914)) (node (lf 13758980237) (lf 7453178241490100633620) (lf 13758980237) (lf 13758980237)) (lf 811059) (lf 102263910498362))) (node (node (node (lf 112710479126669) (lf 10201530392) (lf 112710479126669) (lf 112710479126669)) (node (lf 26941055115281) (lf 125356540198966) (lf 26941055115281) (lf 26941055115281)) (node (lf 999917878962176198) (lf 1071975465952673814) (lf 999917878962176198) (lf 999917878962176198)) (lf 3326247)) (node (node (lf 85772108734610) (lf 126454307012636) (lf 85772108734610) (lf 85772108734610)) (node (lf 69823216705591) (lf 126457528238156) (lf 69823216705591) (lf 69823216705591)) (node (lf 15504007363) (lf 8560181054193896308774) (lf 15504007363) (lf 15504007363)) (lf 3318163)) (node (node (lf 4228112411) (lf 1053962166686400552) (lf 4228112411) (lf 4228112411)) (node (lf 1646665) (lf 6272559594774731063308) (lf 1646665) (lf 1646665)) (node (lf 128108608659657) (lf 1044957171689521246) (lf 128108608659657) (lf 128108608659657)) (lf 7516520459)) (node (node (lf 126456052375714) (lf 100063074762804) (lf 126456052375714) (lf 126456052375714)) (node (lf 14966989007) (lf 972878684514615316) (lf 14966989007) (lf 14966989007)) (lf 8523800663) (lf 14630871130))) (node (node (node (lf 1433745) (lf 6862963500321660567580) (lf 1433745) (lf 1433745)) (node (lf 12282388643) (lf 112162668904506) (lf 12282388643) (lf 12282388643)) (node (lf 119311441764553) (lf 7969930273233320935450) (lf 119311441764553) (lf 119311441764553)) (lf 3522869)) (node (node (lf 12416393365) (lf 11543085096) (lf 12416393365) (lf 12416393365)) (node (lf 1564857) (lf 1035944470044786772) (lf 1564857) (lf 1564857)) (node (lf 61029942616135) (lf 7969885246033140170794) (lf 61029942616135) (lf 61029942616135)) (lf 3285391)) (node (node (lf 1297054836638023696) (lf 819749693805723692) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 15638143177) (lf 1044912086343401484) (lf 15638143177) (lf 15638143177)) (node (lf 130857656139978) (lf 8560199086184591867974) (lf 130857656139978) (lf 130857656139978)) (lf 112155286732811)) (node (node (lf 129204227498147) (lf 109959216431156) (lf 129204227498147) (lf 129204227498147)) (node (lf 114912858317001) (lf 720660604922314774) (lf 114912858317001) (lf 114912858317001)) (lf 1720444884563509310) (lf 125352782102539)))) (node (node (node (node (lf 1597603) (lf 774702702281457688) (lf 1597603) (lf 1597603)) (node (lf 792728653582860428) (lf 15301640244) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698569875) (lf 855780690384781334) (lf 14698569875) (lf 14698569875)) (lf 3293455)) (node (node (lf 1319057) (lf 85770363109404) (lf 1319057) (lf 1319057)) (node (lf 1107989974287311026) (lf 102263038017594) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 122060489244826) (lf 8560226086891635212320) (lf 122060489244826) (lf 122060489244826)) (lf 3195211)) (node (node (lf 120409073868947) (lf 100063074762792) (lf 120409073868947) (lf 120409073868947)) (node (lf 15369576643) (lf 128658162139236) (lf 15369576643) (lf 15369576643)) (node (lf 131407143297191) (lf 8560181059691454447664) (lf 131407143297191) (lf 131407143297191)) (lf 3539321)) (node (node (lf 12013854883) (lf 8633913990591875072044) (lf 12013854883) (lf 12013854883)) (node (lf 8634004080183119200394) (lf 8560226075896518934540) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1076488969238724782) (lf 8560289168072744091736) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 1053942377691824182))) (node (node (node (lf 352267) (lf 116558433779736) (lf 352267) (lf 352267)) (node (lf 11879702699) (lf 8456699956) (lf 11879702699) (lf 11879702699)) (node (lf 47834326425623) (lf 1044939574134423574) (lf 47834326425623) (lf 47834326425623)) (lf 3293467)) (node (node (lf 46732801122323) (lf 112160655638556) (lf 46732801122323) (lf 46732801122323)) (node (lf 104466155454618) (lf 1026930674257133640) (lf 104466155454618) (lf 104466155454618)) (node (lf 1859683) (lf 8560081975002093977638) (lf 1859683) (lf 1859683)) (lf 3490133)) (node (node (lf 88521223348365) (lf 109958679560232) (lf 88521223348365) (lf 88521223348365)) (node (lf 98531217821735768159698950) (lf 125352379547748) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500754985) (lf 936857586492899398) (lf 66527500754985) (lf 66527500754985)) (lf 85771236081692)) (node (node (lf 56628003282983) (lf 128654404042796) (lf 56628003282983) (lf 56628003282983)) (node (lf 5436465227) (lf 7305631310497920057364) (lf 5436465227) (lf 5436465227)) (lf 2023635) (lf 13422911560))) (node (node (node (lf 918820095555379338) (lf 819740897712603164) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 11215841098488869093392) (lf 12214796342) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1108007568553951430) (lf 7305631313796454940698) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3260715)) (node (node (lf 47832447000599) (lf 10470015004) (lf 47832447000599) (lf 47832447000599)) (node (lf 69823216672799) (lf 13691240524) (lf 69823216672799) (lf 69823216672799)) (node (lf 8634112179769926238370) (lf 8781587019075087368230) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3391845)) (node (node (lf 6375858207) (lf 15704342568) (lf 6375858207) (lf 6375858207)) (node (lf 12101532535098593321030) (lf 7305577262904345001996) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1925227) (lf 8191246185913173721150) (lf 1925227) (lf 1925227)) (lf 94567328546860)) (node (node (lf 57727112241189) (lf 12482723892) (lf 57727112241189) (lf 57727112241189)) (node (lf 16040714443) (lf 7453376399873705295892) (lf 16040714443) (lf 16040714443)) (lf 7986667575) (lf 15435874311))) (node (node (node (lf 1695883) (lf 94568469331996) (lf 1695883) (lf 1695883)) (node (lf 837769598262853778) (lf 963872582355566650) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 119311374647496) (lf 7674611234566125731872) (lf 119311374647496) (lf 119311374647496)) (lf 3391803)) (node (node (lf 14563942553) (lf 94566053412904) (lf 14563942553) (lf 14563942553)) (node (lf 12416589985) (lf 125358687682646) (lf 12416589985) (lf 12416589985)) (node (lf 108203214782563847118798918) (lf 8560199070791429079082) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3408241)) (node (node (lf 10805829785) (lf 963864884029063212) (lf 10805829785) (lf 10805829785)) (node (lf 15638077641) (lf 7969687071156861091852) (lf 15638077641) (lf 15638077641)) (node (lf 1071985919098699946) (lf 8560262136579375169606) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 119856096297012)) (node (node (lf 129205167022243) (lf 13690830900) (lf 129205167022243) (lf 129205167022243)) (node (lf 941365585509941392) (lf 936833390257324054) (lf 941365585509941392) (lf 941365585509941392)) (lf 3318163) (lf 128650377510923))))))
set_option maxRecDepth 524288 in
private def p29328 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c1437145fd8e5217f2372c7290dd91b6639486e48d131a2437d46d78d121b62361c6890d851ade34486b68dab1b5c37c46818dee1b52324c6f70c9117ee39185fa8b771c3c2dd45fd8e1216ea169c68105a5004e2fe80128bf717ec0094ee58566055c11a82e09d8b00a47624e61815e009c7304ee3812e00ba37ec0470df938660238e189bb3028c6ec439d80920e72031c04300c501860218060873f01241cf43a380920e8a104c0470411080602382008407011c1014205808e08126e6c0471b99081e023820680bf010c02f4db5808a36d2091c045024504860228120824f01140934df3862637ca1bfc0a306fd3b8610581b49dbf136c0104b83970604bc0968b6097072e0c0998bc09d5f23140b84e7d8c8605da341c62f0d051a8625c84bb0d0f105c25146518dae1a1a0e3c2390052055c75781c70ca21c4434146378d121a8230bc7210c6d17e604880411cfa17e430b4edd815603b40704edb835e372276cc195037139c61a3845a8c3b0d6c73840718c3a01c273ec3bf1cf93b5e1b980329dab029c1ea80869da7029c768c3d7010d3b3e2d283f09d9b00fc73f4ecb8c721a3a764c8c502ed3b1e1848eb49ccf399c0384ec58466071a761c0a71d7d3b06347869f8e461a7a75fc047047e021a1d0c049074139a60388e6901c50e9602483a49d7b09040434ebb82ae00f40578eb9851639fa75bc6ad07e1188631080709d6b15941c54eb39ce60cf2758c61700e1395672a81c88e171c9438585ba9d5f0acc1704e679cce072a342c6f70d0939360388e4d02ed3ab6317863a8cc31b5c3304eab83723aa60cb82228d2f1a2434b48a9858e22a273ace7500e13a9e10d8ea5832e06d230cc61900e1397e15980711cbe04226f0c07107ea378430b4e63832a398a751c2c7152907b615981ec9d43102c2124e9f807e07b20f2ce9503ca3a7632c871a9d370b1c4cf467f8e4a19fa462c62f0c8d22be35b86890c29184e33086d70c25210e16388ae8c03180435b4829902220a450480c31131204640880c1018a2312408c843018e204274cc24103a5196638286589c7b102c2388e3c8c0b181435f4e9784821c0a74ac5cd0bd53a4e39586c78e4a1b1a38bc7190e2d187e30f80708d771c9435d4e9182ce0bca747c5331b911c9e39487271c6d3a361ec80869d170f9425c4e89812e0172743c195036921de16388768cb71c8432d4e85858e262a741c19109fa0732740c7110ca139fe01380711cd203a273ec09500e139ee04182f28c1b1c8c3064e799c9e0982737c03f0052064473781ef0c9e1976391865c9ccf399c3284e77805239ba73ac6170e42182a02ec04300b939ce34b860180e21804310461b8c3601c2738c0710676186c348c7110d2139be0c881c89cdb0c24220833e8cdf19bc0384669809a097c30687230cd139ae02483d3010d399673280708c5f1c443174e698c5e399e388861a9ccb18746fe80e08cdf187c13185ff8bfe19ba315c7210c55398e126829303a518f637b863c9cc3055407046398e4618e2346c7210d19397e31c87230c3117e62fc8e5d8c8605ca726ce4d0c85049602281248c6318c437b86529cb705c40658e598c8a189639186249ca7011c7294df1809237c232ac5ff0ca9395e39586ef8e4a1bba72ac65500e217fc30f4e53849208120e3c191038d394612f8e4f80e2199c726c7210c2d392e03a8e4980ee0bca723c24d0e0706540e946038c061c0a722c5cd0bea36ee6dd85e89c87007c0da4129808a04a26dfc5cd1b7d390623085ec8cfb17941538277053d181e303867c9c7f067c0d085c89c7b109c71dc6bf0bda1816302871c9c7338bc304c6090e4d38de2e685f69c6b1c54339c7250ce5182630487130bd938ce2e685ec9c6337d40104e2f8bb217da33cc7290cf138b620784791c5703542194e298816109a713c0df051d389613781c105191c3638685ba8d7b1c6435e4e23816e1722710c6b90d8b1ca436246c18e521b0270fc2bf058209ec1014e1d8036007426f4e1b830a015c0a24e198492080237ec247040510162f985a90e4e1ca437e43fb87f601e42024e1788c6385620484249c2700741974e118332065c1614e0f857e0b0c02381970492080a706c0a1005d382e1c0803488bb0c4c22e4e0980920f6c18983a49c0f035c702c01b0371380e130864d8c9a1c843334e01869e17841a64dff8d2637f637b86309bf70d3c6fcc5050a1e17226fbc07f004137d60cc819b0b9137ce1ed834c9be30f741d24def87ca021a6f6c0b5084137ae04f80fd005d00c604f80ff06f200c2367c7210d9d0dfe1bf80329bd30f5c2014de7814200ca6f2c37b0065378e3468de18e421ab26efc2450b39117602483db0739115e22e85bf08ad37760b281889ba701241868dd29bb70f541b184b786160d3a259c4b7010612ca6ecc3d51b9d375e05183750065375605183750061374e1d983d3073937461ea836d0699373e1b684029b9b06741004dcb870a15aa6e4c5eb09ca371e38a86df8e4a1b7a6e2c5c70b7e059c14f4dc3870a124a6e0c5cd0a5214b429785811b7f17ac6dec5f51b771c4c6dcc7290e4d36de2e8846b0bd936d605c81229b67170c2df85290a4636c612781d29b5f2bc42328b049b5b174c2f64dab882610540104da9833a091c0ed4da794a211a45234da5838207926d1c3ed15b9) (q (ReplayFast.packedGroup 6 0x1e7c3cc85988f3f01f400b81d30f1e1e7c6ac47998f3e012402180471de61e64111822504a606a42d58f8b202b1b84380479f8092011c2c085830af61e7a3c8c76100fa005c0e990050ffa1e8c3ad878f838233323b8c5510a6e1d3a3b0c7ad0f1e1eb43c88551058e1d123afc75f0ee21d82809ccef172a08446874ba781862e9a808c3ed0b51403e024804509411d7e164875e8b7716ec35f8424a017010c00a804501b2051a802d0050f5a402c3afc2c70ebd40360218047002e06e4112500b860240223c7c2c70f1d402602180470445401e0218045028d40161648771859a1dc2801c5e11ce1400636a861e9fff0b5c6df479b8ba6173c3cd4ffd898613927fdc5510bd5389e1c28566975301240228ffa974f2e9c5a6812f1751177e2ef8e268f231e443db4ffb8822128a7fcc043008e08927fbc0170369140e28185c88e7f0b2c39f4ff5802e06e27f9c54b0a861d627f7c5d31fdd3fc6303828e9fdf0a3c2f686078c0e1c7a7f6c40307751a1e02480450d0d1e4616387909fd7010c02281449fd318142134fe7808601140c1814096fb04d40968b7c9fcb01f4039826a9fc704cc5c34c6f97ae31bc0998b929fc3091c0ce81d49fbf09047ec4fdd834606942e44fdb807e08ac30f4fd9832a0752760c3c706120cfc760838a9e2f0c2c78b4fd787960c2427e833e9fab02bc7344fd380820f2436d4fd18baa17d27e7c163010d3f360b280869f9708fc10b8fc9832e08027e3c09f005d3f165ca802317b11c9e39387129f87150c7e0c4eb1f7f371c2f544e9898613a27decf4f0ad13eee2d58fb98c061c6a7dbce93091d3ed61d4804e8c27084402686131d3d3ece0aa80af02113ec60238249010d3ebe6e98b609f5b02ac0578b4e9cd3009c7344fab815604cc7d4c15502123ab40714fa789e206e27d2c4d71f47178c2e44fa180f201dc2cd405984d20164111418f8456063c10681ee9f3f0f3c27b833a9f3b01e40194f9b8b4a09927c1c3db1f053e6615d8e189f2f09041354f958ad20b540f582bc9f271b3439886cb0dda16142b385af0be53e461728275057938e616b8e38945f016c0a4490d9f22243448a8547145d24362a8854312193e4651e89130a9628b27c7c24305e526964f582cd13493e364ef82cd13353e2e26084e49f1302c40904f878b0a17d27c2c6ed0ad53e0e189834e9f03138c7bfc6e10de13df61db830d065d3dee20884329ef31aec36f84e30b6a10927bbc4090d7610927bac5e508bd3dce187832e9ee3103c2194f6f8bca0a7a7b6c1f9058515ae2c2856a9ed7133c2bb4f69872a12727b3c119093d3d9618680209ec7134c0104f618e2a17b27afc4d309a200827aec41109393d6e020803f0ad53d660fc85789eaf03ec0a14f55899e13ca7a9c1f905791aa635486ca9ea3065c1014f4b808200fc7a54f4f8e2e1bc27a6c7170bd93d2e261856c9e9309cc16b82b49e8f102c2494f4584920aec7484f4380521a5434886550c3600240e44f4180820f2c36d4f3f808602640434f3d9c36021c02181449e770c2c1b2834c9e7318343474c1f82be057460f4d179a2e056c6124f37804e110437c8dff01d13cd6011802701163cd437b862b0c153cd609a804c9e6708bc1704f3189aa15da797c61f0ca20b82796c4af082e12726dac4971b693cae03c80771d6a13542cd4f298b4213dc2c54f278e4a0132792c0a11bc93c8e090812501721272790c37d006d3b7e26e8ede8a37145428d85c89e3f137c2e44e5f807e08d472f4f1d86220cba78dc40b09193c661b880369e2f0d9c1a74f15825e05c2789c3c30db53c4635b83f49e1f02847414f0d8566055c0844f0b84ea0b0a784c2e9010d3b4e121816b1da53c1e0b58ef49e0b16742cd8f0389aa15f2780c4f5069d3bfe0b9804f1dfb18343224efb86220cca77cc1c900220cea77bc3e51d693bd61288dee9de7133c2be4ef18c4e183a777c4d50a511c8e048813500461c8a775c6270c1a3baa776c37900691c8e10887229dd7032c166804c9dd3128c25e4ee786160cba76ec01f06613b1e21c8173118a038a701c22d09f2168c70181c89d7711040744e5d8db6397275bc6db1d6d3ad6128859c9d6338440da4e8381ee00ba737c435096939b627a83549ccf0f8c25b4e559d8a18c47304729829a1c96308864902e11c8e026861303dd0c46188830f0b9119a604f80f5005d0a8e11681dd011a0094109866885370a6c2e082a28cbf197c34282e08cd300ec33447218052395238cc0291ccd07b601f81ec8e230f0c1fa470f845e0992386c0411d691c260208ec68e0b08e475d46fb80563a0a37cc3c91cd91bde0a78edc8deb08cc7374109807a0422028c03b00a107be01f81ee821700f4085410d807a043219dc02b0675013601d804c871301041c4433980560ce219fc02b067d0cf6015833c839b00a40e641c9805207220e5c029039503a601380e881c7009c07140e5804e0392073c02701cd038601380e0870f01041c3404f8076013a029c03b00a50e2e020838a8de71c6438646e98e321ba233dc7190cf51b8638c86e08d4b1c9435246658e4a1992009c7110025189e38886268db71c84758469d8e421bd2345c7210d3919de34586768d9b1b6c36646bf8db61afa355c6db0d551a6e36d869a8ddb1c1437946eb8e0a1baa354c7050d511a6638286988dc7) (ReplayFast.packedGroup 6 0x16245944817818e031440b50e18b0a162451a4edb804209f4710c41b0b9128ee2058f471c421092519c4a7160127562a58eda8f1f2c9c52d8b310f1e257a488c911146627543c78a3aa1bf38ec21550dd835e16ca86cc269044d279686c856e8e4f1c9c2f6456f898a16242b7484390862792722c5851c89436e38b8e94a1b31bcc37850d78b0e3f4286ac161010d434e16788c0a1a317346e450cf8e2a17a2866c6bb0dde10942da856ca1970de40824f4f9e9e15aa864c19d048e0822863c9e70596226a862c1970371430686090c3859e0b1c45550c193be42fe165889290870b3c42150bd8496166a4f0c5cd0ba6276244ac9e10596225285dc7a11b5a27624f2c9e50596226282bc88d0596276a001c22f000538e62ec8e389d8f054c7634e5f82ae397a400c53310010136048804ca0a31754828478f8a7e1e3a7cdc0951f353cde0ae8f369e530f3c7944e0383c2380a391c22b0e453bd60218ef4804b009482b45fb805217ea800c15920013ea60b284ba9a2f02bc7d44c1f983e345a388c0930e211c3e048870e8e130f1c38446fb846e1bea37cc02b0df142660cf909898bf05a462f50b982d241c282fc02320bd42de0508f969f1714c47c546f7804e1bda76bc0a11dad125e0b484969b6b05a46da4dcd848e3732853d0a700c142d6186839ea167080c858c085073d42be08c84a0a15b0464855c49f2153171c16150a780ee01e4101801f073d42961f2824b010d428e1f0844b1e7542862e082bc8e770b3c39d509f8a6e17aa84ec11921111d9e16687668e0f09d414e46ab8d561c1a84dc47b08ad426614881d6a12f06540eb50958b5a3ee42f750938b8e0a822ccc3df049615cc2cc508f87ca3f8e0b584b899df06446774c65859e0b444c44b7f96fe3f8c63245db8bb617442eb8b448a8b151484750918bc613342914abf8586085c707493ba11e2afc2a8893aa11f154c2a7896a892f02e424b4ef5812e3bd2846c63101cd422e04b805ea113104424f50878b920c44842c4d9004136ee2e68dbb0be5420e16182f2a037142c80d46fd833a1bf262fc3dd18bd165e26d83930aed16562ca80850b2d42060fc8220a0ff161c2fa872d0cf61ba414685b70a0141f612081d4a0f708bc04a85a71bc141e6233846b15e541de1bd80369003173c26088010bd5411682285eaa03f13f480f404d826a013283ac13b00bd182630485f2a0e7121c25a50718932048a77fc02301163bfa837c14f012239a2330ce9f0cc23f6a836c1351e4f022c793506b884217225bfc135025a2dfa0e1c023007602ac0a7905f0116183c305862f00261b6c0e180e087670ecc1fe50698882038a6e9c3b31ba6419e7bd832e809b084c026506588460cba831c4f10ab94186306804ca0bf04d482f45fb807e06442fd505f8116013a82ec5e505493bfe09a8efe9703008c0458b80a0b73ee42d450598bc2117a82bc21300a1180625586d70c6906de27881b687e718041f950558c9205da829c3b700bd41462c384fe8d3718142f7435f8d360d7a827c5d10bd941363028424a09706443904e77846639da824c7271d29411e078814f02ed408608c9020a08b17f438950438d261a446fe861b000e038a820c4cd09e53bc62e185bd08b51a6e34d871c98bf126425c452b8d3e193a293c52b0b7a149a5c0c1351de12de65bc8c5f02662e025bcc135025a2de281fc5ef0c0a385a81ec5cd0be540ee25f84e2a0730e542bb503786120e1a7eac1551fa93bc60278ef1019940d626084e29e733ce40275033818a10aa818c40f08b540be0e6863101d140b608c8142a057133429450298ae615d42914f3382a23cca813c22d0e4140962e185c7034d408e05b80b30285408613a82bea03f08ec0e4501d812e00da80dc3e3069d406603c80770b3d405e1db9015861a0e72309c0ad0266042a24bc497025107b671f81d280070acc1088003021200040068612800718fc31e86610c2207b4001804ca003122c08646138456184a7c0c155015e03a2781c02702ba187a71ac3190b9136960398f6499df08cc0e646f5827a3e22331c38d1e59096e04b803284af01042b2819104ae1c840e486f50cae096c344858a84af095c0f786630cba1a2430c825d0b15095e12c82572002162a401c6ed0d95200638a86df09c51ff620787f98bca17223f7c5b7050919d626184e28b67150c2d986e309ca16bc2db85eb1c6a0a122d9c6750e360a142d985ea8f47058c7d847a18b9a17a23cfc06102891e6e26781f30af11e661c783ba8f2316142618f810acd1e262c184c50acd1db602d82228ec30c7c010475b8092011c781474f84a616aa3a2c76100fa005c0e987ad0ebe401403f80490086011c3a785591de61664111822504a606a43a287a10eb21fec40081c10ea732e46628565199d1d1603e801703a61d143fe87a30eb6200c0e08583199d1d163cd85eb0e361964163876d0f1236943a2474f8ec201f400b81d3200a1d3c3d087590f1e1fea3a7c7610ebe40140248043008e1e443cc874f1de615f43a68223044a15ec25f8253035216042d5901509c91d3e3a7807f00fa1d4c2cc85831ab11e663cd87610ebe401403f807d0092011c3cc8cef1a9617ac38a86df0f3e16643fc85651ab11e7e0248043008e3bcc2be87ef044a12fc0d484e48f331d8403e801703a61d7c802807f0f1e))) (q (q (ReplayFast.packedGroup 6 0x134c26891909ec71714269915a8a7b14f4707caf515da16245774ded857e428413d91908a7b2bd45768aa30a7a36fa3d1ca2713e211b4502438d949e11b452341818302046435587a31bda12ec03f838d07c20f942518323065216fc2e185c7083e008416186fd034a14b42ad4ded80f645c23d1c7a3215d36ee1ee84ba8843010c024807300fe3fb2202c0571efa0ee41f380868303060480383231b761014022807b00fa01fc79e440586520c8c8c5919100363d8c707911700650606355832908c6465c29786ab0652118c19191af200e37b46dd818105ee428421085c10b960af415f81eb020e04f420250a1808a46526ddc2fd02724652202d007017a12cc35590a107760fa46dd8b3516722c5c598858522c210126ddc5ed0e2a1aec2158ae115e22bbc5728dbb15e942861c189850de6433438a85e914762c5a0c0c3230302428485a9190a14309f46fb90a105ce0ba415c8f3c830313c42768329003609ec7e885e70a22069c0c090a19e4a0c1a0c0c2bb030200ca803c323200e46cc8dc91ad05fa42848db51ad8646401c8d991b9235a0bdc15e85c504f606d427951ad8d560ca423f91b1235946e60d29190a36f1aac8038420a367401c8d784b306520c8c35584ed09e246cc18182f7028605248db811100ae3df41dc91b90b82179c284850f07ce07ec8c851b98d5610868c8801b08423f428dbc6fd236b462c15e51ad865246ae80e814883f7069c0fd808688c746b48d58462a3670ca4355847f006a46c60c18104a35f0ca419182751f2242d437e91830bc646442ad81a4a35b2b845798469154546ae232846d155146961a68526a16b011400b915a9c1f383c09e8dd70775118e55c8463160d298e2e685d30b9e298a355d0b50d560cac1968a27234638b48d28825235311cc4f851a7898a160c2b44a378a9e14e451b51a5944e46644ff8a23145228944f885850f42416e1f6905aa347286450889ff144628a4512916d870a45b28d0c82508d628428cfca1913fe370c511416382c6050a8cec09b04d5466e2a8853f1469465e8cb8a27233327c42a78a24a32f28645088a231452289c6dd8a24a32b0afc16080472315464e0228047058146468c58021022a456a8c7d18f08d611cc554518f907211a4425518d80f212d28c5c27b04fa00828c4c08500f209aa8c3c5d10ba6294272cc0cd1cb205ca355c6ab216b104408c84a3213a0f7419690b4a30b161481e4fd184f6134c2e44f95898a16247ca8fd0a27b035489e46aba27e1aac8a1518385ca460613a82a48d571bcc355917f859a270a355c32d06560b344e089ab134e16141c283ed0a9e0eac35585a8a2fb129c81e517b9f763a528bcc27d0b9145de2c385370b5145d6294852522e70f8c1a65171810205ac70f4985930a45be16689ac930b42744c2516d881a129c7c9848ca2d716142b385af0be9429e85687a3214d45a6010827b210d44b67c882e52259459e083912894cf17342e98a66930b0cb444cc30d0745220e4418985113145960d881af11ed458e2f184d90b9145862538b06a2bf262c168889ea2bb1bf415e515b85860afc12482029c831c5c7205159894e2bfa8abc5c5057945562348afe98cb319444e4887859e221a8a9c1ad122d45466e385e8a29f17842e441ab8356256a8a6c47d086543ae37886e90a0138de8758e369caf16248598e571fa126c616689b0a29709d416251499f7e19d28a2d0b31cae45128a3c2cd1365070e01481c291070b341678882a27b060c0a446f3859a26fa2b7c40b098a16242ea90b30ade1bc439586f3227a17d289cc6e5227144ee26181af09c915be262840b0d8e1bbc3858f47227615ba8a2c5890baa17ca7b0c26f0e163d828a1c2cd137145060d68dc893970b344e5513f859a271289ec2d504da0af289dc1eb2275208e4c989b701be208a417c0c3105d44ee083826d058544e68598a20911f25f4168888ea26f07ac7c85135835e240236cc6d90e253a3e26085cf1d1d44ce13785dd0bf93d8e7b184f2a263152c4a647a3a24a0e3408c90ad093e171c15f83b7028a06043d1512f893617220c0c057028a06040a3512d8dfa1c1a51fca3f0b1228da443c2cd110d38d618b8e34a257119457f50b3898a16242b350a7a166429c08c8145028e060c06c487b859a21ea894c27505ca0afa4c2c2d1130942ce00d801d2165449e1298220a24b107c08f849ea2471784291512184ea3e9288fc31307b60e7a88ec5c7057d446e23288cca08b102c822511988ca2c0a5d0c2bd02ce048a39cc2cf058e1ce25c8cba11722169c5d250fb80ee01e487d511780f20e9282bc5e10a5922a682b82cf115144560248dab08660c3406980209ecb01247b25113956211cc4274dbb8b0a129c6dd51118de21b8433a510f8162035a886c01b003a082404283a4a217060c5175109814600ca883c01b0251441616a828ca20709bc14243f987f2021a880c419004138f60628e3ca1ff041c7a341818302036287ec1110289411626285cf2089279626285d513c906960d2819709e543ee104801f074943e629b90e721b7436c39650f788da2ad287ac46d156d43ce2e185bd08a943c62a785e88b7316e421350ef8a8616aa876c3df0b3543ae16a8107057d43a608382d50de609b415f46ff8dfe16a2873c5d50b0e17ca872cf8b0b56077428050e38b0a) (ReplayFast.packedGroup 6 0x436e86d903ca38f196c32150ab899e07e42bc857d009242ac8e781f9099e15f42bc83df2386471c024839323153c261738f08a157470c08c90ab1e0e0b028e7c1f9239b133c2be857923970f7c80a51c982220b028e3c04905860af408882e7010d471617d876ca38701541348222a383152c47e51bf8bc21492534c5cd0ba629a27c2c1190945370e7c28dc28acf130c2b351bd8a92152c2a1893e95fb102c2048afc9f6f0b3448447a18812254237fc5851f761e822f9c6df0dfd175e2eb84a7081a3edc2f94ae38816103457146f38de62bfc716832722251bce23486f2a377213c2358afe8de70c9c55841818de6060489c51af864200828b3c5a71cf144fe2e1841322e9421626b90848de746bc37984c322ce46bc89f85cd13aa46e616688f6a27f44fc8d751b788ca2c228d7d1af144546ce08c82bea35f26045138a290b9a450448551a3935a11c4410519f8816465e2538e36a2ff11ac42c51798a86436c8c250878bc2421a8b8c6b70c9545be2e685ed1c6f1c5438986c71b7238dc247514189864502393c5cd0e4d45ae23b8f709203245c1668900a283152c8a051698832135c8a748af915e0fba888d111200d371e6e385ee8cc308ac330516793860b34513515d935a454e1668a049ec3174c7b04dc79b8e3ff2425c47108ca212a8a1c47108ce2c1a7c2cf8509d144e64dd82cd143d26fe4df9135859a288a854c2d5215143fe03886810955438e13a915d0e0d43364d982cd142142ee8a18a18a16b0b3451450a98bae10342538fb70bed1aae87186ab166d429e85382cd22a5429e89a898aa09b041c2475007898615a27f6c4c50bba160c7dec1c10a010fe61ef8e3507490fde1fb83f890073d1c40185669f470e141d54f858d8a1b727b1c45908b60f8425c4f5787da0eaa7a6c0d9028507b612781ec9c8301e425d4dbd9b7a17b270fc3e5096934e620c85c8947f096484a49e58b0a45ea3c7c3831e8d1b361c190fe8d931bf414982bc820304047ab46ab8b062cb22b7c1950a5106063c78a270ade046435581810f1e281436686c90f4611945088417095e128c18f839e8d9315bc08c86c90e5a1c5c3c791291b5a2742364c6ab0ade1e3c5128a230d9a1b24514478f8f1e45fa2ecc5850bb217ca3c7c6ab0ade1b3425282cd138a26fc4e085cd230a1cb438b8a3e8e630f741cf46cd8232429c25046c9894a46122b7c6c914321b242b78a268d9713344f2456f83021e3c36486ab140a102c51189ff070a28a48d18a250b0a1b2c7b186cd0ade0b5472b87311442423c4f2456f94461e141608e1f057e1bf4125826d0b8214942b78a208e6317345118e570bea28843968e411a711b362e6852f0aae44e438985ea8d97288c083919f0d961b347c986ed0e621294859916b0ad6288416a81eb0bc20d1c15e8f3d8b8e117a51dc5e114751b26364917e922336c489146c9a28606043c786c9122137b61538f6e947f3fec47b49e5868e448a364c40b0de60b344d589c5070a173471e8821147e263c137856f137a13342ab89e50d921b347a6873108ca26cc1a391230b0240f4252909a93cb0e146e1848d020e129425389b308f634e22b7c40b0ade07ac4f24d399ec6155c1a385e10a52115437e90a8947f44a47c8810703d63d1c3658f85138128ee1a38528935f0b344d7478f947e1aac3c787a313a2289c5028a190ba628ea51fc6ab22de0b344e189c5134e26e42e6846d147738ec750478f8d561e3c3d18181147e27fc50c8a23070a459c51d4a3f8d56281251bc143028e0264030478f83021e3c4884a098816370a4e5c5850b51261600f832e8f1f3e4437e9129020e0b9413a86ab130a0b344d589b90f1e26fa4c2d05d08c52446355916e8f1f0e1451d46b9899a3e8a29ed17110ad1016236839188e220e20fdcfbd0bd50606194853d03021aac0fd841709460e446f682fd1efa05120fdc4210a7a44a470d8f6303021aac75884f30646156c6f685e105aa0b9c17482fd0286051405e8911080e171c161915b0dfa07ec866834b080a16043c7898508521ae46dc8a271396297c4d8c5d90be926164d88a0c8f1f14f47b184211d620c8c279855b0302178448884071bda0b5429790070a7a3d8c758832309e6156c3c78180922345e48b4478f9bda0bf417482e705aa17842108f630d563cf48c5834b05861bf46e08af48a7b0464826804503023fb419191b91f220ca427986ab216a391c16a82e705ee0bec4c285950a7a24443c78a3d13ee24544c48a3f146e096469c478f8f46466485d8a088a7b45fc0c081191fda4134022832323723e4427990b51c8e0b9c4c282f705aa0ca43c7853c930b178429485251c12465a3c7c78f130a46b64ae85510aaa2ada4aec95d0a6e25824c2c5951ab2401c871840b163114f635589850a7a17842948525232f0d2c78250bba1761c5435d91919d422862826c04503020c8c194852f022a1aac2ad85e122d2101c82687a3140a109435f871d0bde289a826d04d22fd45c62378ab8a09b060402283230bc204548b483290d5641348b790f508da43dc55d8939134e161488b504d880e41348b7511784b245ea866c5e1097211441f2852ca16b3a940da90a184f60af283fc5d920fd28265058a09141a39145075007a09a43d4236900721ed413682685eea00f2aec2c28dbe930b317c4c24fed808a)) (q (ReplayFast.packedGroup 6 0x44ce26091329e73023c94483a91e714b7e0ad9222a5bb0294113485188e22142464c8c9018a227296dc47110a94b6694b8b249c9f025472752d78bc60a9296ad1bf20ae0d1c2ae4fbd89aa15e22eec5dd1f794b4e6668c33051634f20fdc4c50b0614dc0fd512783d6449a371c2530dc54b46957852ca59f112c6f94495862e12541d252cd858e2092867cf79219d497e2e4852d1c7e497a93bc1f50585497e126829703a5062604f8188a46f0b3441250afa4be0082777c395215d181e16b85d30a7e3bbc3038e94a25f0f941ee8f309f7305a491b4efd882e4872777c1c124ed31660aa815918b139660aa814d02b2304a6cac40f1a6f179422d4cdb8156053c72c4cd98ab214d469b45698b0a15a2669d12f058532b62e98ffa98db0f949654bc5816202d424f41cb8472072a5dfc03f007a31b25ddc43b1de92ed60a880930c412cfe125820883bf077c6588d0f03ba33320efcb3f03c6077c65e4b3f995a07846544b3d967a33646bb84fd1b292cf659e8cd309ee336a59ec4fb09f235e24b3c96716bd25be2cd8eef0b3925ae5b28bbb025e2f124b3cbbf025e2ed229ac9670a6a25ac4b9853112dd2cee4b58915036223fa4b6cfb90b59259e59d896d12d214dc4b3496d8a66150c4b64b3b8a7e152c2a88b3a8a6b14d459f853b167914d629a8547168515362a68b3e82f3022c09a905f1dfa05e2965c2510b354b260ec81d5052a38fa963c01906614b167ee8200a5870f7424c9014a583059c15d8f22a57f0f7480a52bd833a14340ea52bb895602a4243812297fb05445fe52b9858e2682727c2311c9e3e6a95ac14f25694ade0a792b3256b3b2407052b381da2d6a790c0a31e414ac60498172a55f067412381d2a55b1c0c03b802ea5570f6c1898354a553002c0088720a54f0d641f752a5872a128a951c24f03b14a8624f84a307ba0c3478491948c0b3854302904ea53f170c24f84a306321cc294ec3dd07391b46255810b0c721b4294dc5870a6e3ffa94cc585207a176452f5297950a0b5c52b529587da353a949c15f07863cba7bbc17f1d3f0bb4183435f86be17a2330c39b0939197e2c286e289ff106c22d42b1854e060c18342ad8b0a17342628e951b7e436c88b87150e36057c37786eb0c0615a427f802b055a19820c9c2b10326197c74f46ed812a0f0c72846e389861b8c3768f7709c91cbe232872ea52313f427c8d42a51f1b7c35d84eb050610a20fec1fd03e20602767c0951d9d3c5e2898f16a51b057421c92229da3028c0b58ed0a517011c1238086a5130f1c1848338a50f02b40a6810a9d77057475d52858ae642f2941c4cf0af14a06664828b1a7549fe26a8f58a4fb3d9c88ec119223949ee1c18576a4f315cc1cf514d81aa453293bc27305193ee67dc85ea9fd33fa42f450e584ea3d4a7bbd007035207ac110472f9c663ddc38a46e989821cac396872f0dbe1ba430190e4a4eb3d640fc91568cc3161c2e78789098a15a48bb917b079214040c88660a22f154488b4661812a1982026c02300993e6e1188f9a9deb03b493a408d82d63bd2012c08d004939960138e64a087009c8215275829e488a939c03d1fa949c61348267010d49be36f84eaa4db174423585e8a1ef43dc577526b844e08941338208a4d3085c17a82c0a1b3015486c43e787ce415c25952678102020c2cd42a39a1a32bc5c982a319914996919826aa4c7011402484a2a4c3116c9098458a4bf47a48f8525d8b7e170405d525ba3160084067811524b3106c05d5257812e0182001c08d00051efe27984d1065d1cce39984730f7d49562e285bd053d494e28e85c8a4a3102c214524f893a128c7968169010d49362f18528871b0e3452f51fb8bc636ac8fd524b88221054094524989a606cc2795247834a0822922c1610251490e0a49241828a02c406c523f84f204a2905d161162d1a1e343920aa47b008408a91949a73045405d4b0b8bca34e22edc5db161546468c88a049c431784710523b808a011c1615107a20e080291ccced1a1a08445c9523782d60afa91ad1e90ff1474629391bf1be5045e08b91d08ff3105c3fc51a5a37e4692919c23f048a15e2918c23f040148be0cc81b4a45b059c094522b803606d2914ca6d08da29e2913c2cd23d53a161648e84a44b038c00386daa44702ac07152218492082290fc2c70592260290ec3170739463603a918ca437477c7b79219849a075290bcdbb09454856128859ea4270f841a7521188823f52907c46108ae118a906c39b1ed5482e0109209883e045c90292078e62128a902c49d093e0e7c08b8df6a407021c900c4b123ff044c24f4ff18b9a3fc471951fd8bc647ee8f485c8a3f3053c7344e5f815a397a8fbca0523eb0b1c53c51f3888e11346fa51f18bca38828f7c4cf0afa3a9427951ed9d4226e28f4c27723d147ae163899aa3d309e401051e7849e07521c8c391154536f62e68dbca3cb341c6b882b318f1095e11d82568c131734304453d8a7a2bca0bdcadf070a2c62087c10f019e05ec0a051e38bca106c13c85c894eb36ac01080d3086527de53a82c713ed478625290daa3b72ce48ed8af482db05ec0b651df8bca0a828eec05b0775476e2368abaa3b32b842538ae4a3af02cc05a85c8a3ab02e42e451d380aa05121d6c3ed0759474620f849e9617173c5854a9d858e2a728e7c2c71265) (ReplayFast.packedGroup 6 0x2d7a1bec03306ae00bc0ce8b5716d608dc27a83cf26be0cf45a680eb203e2d440a790430122024c5ac8b6306fa0bd4082535f969a10ec5b29269005d4d760ce8b57086a007c00b823716d64d747838b6708822d7c28f835587c60d529aec22b01422d629adc22b046e2d645b580a707b23af29acc15b26694d5e80f80a1005e00cc86580a1054e00ba9aac09316fe2dec35b86349cab0f7c0248251010e059c5a78e550b322d5a9a5c3090675163e6eb8b62876713d43448b63048e2d5c1208b59049e2dac0138229010a01dc7ed93350daa1a449a5858d0b1e168c2b28b6916c2144c5af833d06ae0eca9a5c085010217c49a54689848e2d5c01f824116b2093c5b58027045202140408095078a169431086190d1218e42c5858d0aca17c45b08b67097a121c24c8b4f1f5a0acc086502f82b6009c14580070c3639fc740800d0399001e0038009205d4d4e1268f2916a93ace21a84f506ae0d1c5af802b1d654d46114824104862d545ae819105164d3e0e686311f014d365b58077078a0f3c1e88b6316be2d9c1a38de884af0f2c12b4e79807e147c5af802b0a1a2da4044807900ea01dc03980a3013e4ce45b18b5116b20f042d3822b041a078c7cd8e78a69712ec5b353499dee2daa9a3cff316b54d1699f8b4c9bc30f0c6f05343878a2d8a774c16b0ae63ba299fc0a116b20dcc24b8b6903c2078c5aa8e2396b6398c5a94497813e2d440518b6301422d64016837306e22da45b285a701e22072229c2bb092e0f840b58fb1267e2d846f9849921f6114c09485751c454cfe1f0816b1f624cfc8518b64a683157c104533f8112009c1df8041267b01c432480f102ed489635886ad0c5e489299dc3730a263e741a753398142021a99bc151045e1b6a99ac03f046a186a761c22d04662d647618b56a6670654998c31100414cbe0ad8e72a64f4c94049802b077e01047928b59257a4c9c7cd861a8eb31d645ad532da0aa1aca995d2691c154c9e1df83090d220cec27a9326a65349a4776532786f6156a95ec229045608b41188b5716aa4af45b5532586b22d941ab9269006941de9349076a6470cec27d8b68a64311045a6531f833a0654112531d832a2d4c987931b833a06a403c80a116b2087c1b4819d16ae083400f834f0a262da40f188f69da30f347688b66a63310ec5a65317812a169c1fa449587ba125298ac29316b54c4e184931196be4c3e1b48032a09700fc825426581460994986c35700650996132930b81224c265a8901f9bd62d6a132c37f16d2168c11d9307203e0992983c1e116d23ca41bf8b629e5313f41e780950b4a19c45b48b5b1f6637ac5b28b5116f60d64358869106763e6c794501f89fa0f3c3488e810676004480f526982062d6a90ac09102a60812768c3c707822d845b180491da1380e7018b571cee195c344858b0abe15945b0907b89323822701c3e102d63ec404f8f9b16a109963358264840b168c27c81e1045a41ec01f803d00122d5c5a78e0303920aec124820b0cae0814344855f0b1541ee11680290e42187c73c818b03221b541058b570b163e6470c855f056e456a802c15d16993e6e0a78b4c9e53002c1188095078200ac31086b7012a1a562d283f48ce30f04015835b0ce23e6c0f081e316b62d545a98deb1cc62d445ae81510d2a3e7c005907a8d2b19c47cd81e316a62d6c6f58b5103c22d547318b5d02a2169404a823104c6082c1e0802b0d2a1a4436a861b1e5200fc2af86fd16ad19c61ad85a5012a0f0478886708fd709443f592149fe70bd45ae4ed58e8e16842d18b6316b2090c76a4fb38206382a756cf811d5a3eca281c5090a050d9e1b3901a9f1301540a4453d886638ac7c444058a7a0e461c8840508e620fa630c47115d5113e22784490b912ede8d189c290931fd44244b838bca11625bfc14f0876039a5bdc3c106b20fd2496c0ab1cc9230e01f9306913f243c163892c905f3f847ef8224902f39a4821800f0671203e161816705791fee40788c3018a225a3fac817105e227a3f5c5c50ae2420a3e0c1a921011e2e25c8ecb010d1dfe05b81208eb3028408180368e9b103c8a747478fd61d343a3852f0eb2011c03f807d00921dfc1b48f0521211dfe03e801703a60da403f807d0092011c78285268ee3011493490048eb31fac3b887590a7e1fea3a3c7eb0efe1f042a887468eff1fac2aa854f0eb11de63e584650f9d1cde3bf87370ef21e2c1c287f492d72dfc4b547f58092010c0228b830fea318409a8b7a8feb0124021804517062eda3a6cff30e9a15443fa4ff39fe61faa983c2351cc94c162e085c50a452de6782857a8c3b0c2430e496796f2259a785c047008a3c2a981c049008e15f2765c049008a3b2c250530188620cca30ec02b011e187297fc69106754bf634b8bb49d97012403f807b008a1a8237cc6f91d96400288bc585222d4b4626692d0a5f715242e89151a2a219d23c8c3bb07061e4297cc18301aa28ba97bd2f503ea46d297ac021023e4652979c4cf003a07e413e8f591de60b0c1ef811f07394bc602380491de54bbe0fc908125db089404d805ea5d70f7c75a52e9871e15da973c0ab02ba038a972c0ab01c945964858a1f035a26020d5d165035626ea971c1192251123e157848e87ff0ed404e83d307fd41460fc8f90866f41448738337094a1152970c3b900bd)))) (q (q (q (ReplayFast.packedGroup 6 0xa2c77242659e5209945b14355877a02a400d83e307ca0f7c5af8b6716c2122c800830906a9072e00681e103953eb600a800d0112395404383d916c539e6897800d0975148628c85210b910d561c582ab26810bd6114801b05ea0d540e9459f81462d8a1aace7916d60d545af859f05ea01bc0548015001a0a1c13c8fd509ea143428b85910df22da48f8841f169a12f45b38ebb1e6e18d45b086970ae64d945ab835b1f5a2d8a7eac2f504523c4600d81d49cf30bd4114801b03a608f47ea8b5c86ab0bd473c8f1104f2167c17a801d047a08d45b58b570a3e15c48f883549fab4c5417a4e7985ea08a400d81d28b3f0bd4114801b0b3e074a711d00116c1167e17a859f16d608f47884dff9bfe03a22cfc2f5045202a400d859f07b20f8c1f283df16c62d7c5b38b611c46076c1439325169a110475d8dff9bfe4a22711c59f07c62d7c1ef8b6106120f945b383d916c60bd403780a9003a005427a850d16d20d6c19d868f0c72388c155918b20021be405c8b4e9c47167c27a83df16c20f945b383e316be08a4054801b001a08245ab823516ba0bcc1438f371699167e17a8229002a006c00680870b3e08245ab823516ba075473c8e228b3f005411482f5003a006c8c5859f1dd3075437cc51724a5167e00e82ab05ea08a4054800d083e02e420d8b4d074a2d3c5b0859f09ea147c5af86f9097a2d9a761cee90c77107c25e42f596aa08b45ac800d002a08a499c8b55045a2d6411c8b5d00ce08a4054800d0c760bcc17c828716a20bd495b8b4c8c7708ec5b583df16c20f8c5af830907ca2d9c7618b6304662d5c1168b5904722d7403780a905560aec5a790010c761a44792932526453b0e11d8b6b001a0f647614fada6b608cc5aa4f1985ea2d62781cf031e2e01e41a180329e07007c1b483509daf054c6f04ec7814e100a746c28b268d392611d844109fa4d3a6f4c3c5047a186a430c3e3001a091499c87471dae2da22fcc43901e200a4020815307863954006822d0bf218847ea8e6902561b5c95d8b4e8d0308b4048814f031a072432986550d02428c5b383c31e06412c0208b5716c215cc6f98e090a0b10d424384aa896f09147464453814637a20dfd0430671067e18583e1203e2d44909834d086a112c5b28b4d033e2d5428f851316d62da43a383810b1e0f140df4381801a08a411881ca837f053c0138e550b420d7491283f4833f0f841a68b4d08a210d490984f5001a375c5b181bf1caa067c5b485050a1637ec5b5823b24e640bc5a78b5d008a0ae401991fd1c91067e0df8dd716c60f8480f8b51001a1d1c098819f045208b40e5d33916b1067e90984f507c20d3421a8b4d029e067c5ae8e55209649cc5ab8453169d06fe6eb8b63203e2d441f0834d169a053c21a921309ea0f145b5901b16d204c40cf8b5d05ee2d6a0cfc28b211a072a098c1e11bce2d62034c65519dd00366eb8b63001a0efc5b083c316ce06fc5af806916ca0dc49674069833e2d546eb8b63001a0f0c5b3816b16ba2d34145816516a205a47d68e5501e24ad2006cdd716c6395480f8b51001a2d740b3816b169a2d3c7d68b6700d20e045b281311d8d0e06934838080d306fc5af807501d603c478c8b64801b12dc80f8b51169a067c5aa80291bae2d8c72a8069029608e430d8e81037e2d7c14581cd001a2184732906981e22d92034cdd716c639540df8b5f033e2d540418041007a01a45b08b4f0626059c0b48b4d16ba2d9c817843508720d34764c37116c939560499308896f13d40df8b5f06d206fc5af8083096d06fe5a68dd716c60f040cf8b5502963b245b2901f16a2024c0df844116ce05ac0b48b5d169e3eb411c828b007a3994075838186f2071603a8036837f375c5b1901f16a2024c1e0819f16aa00a40a5807520d22d740b38b4f007a06fc0e292730c361a4419e835726d507167648b65033e2d541168b5906f23b249b641bfa0d22d740b38b4f007a05ac5b38dd716c6407c5a883c101263b245b2819f16aa01d427a84fb09fa2da45b5932707022d849b59211038a06fc72a50699bae2d8c80f8b510782024c7648b65033e2d5403a8239205e13ec83b8b689d934c246eb8b630296024c0788ec901e2067c5aa8b7f20d24d529b6c75916c94dae0758036a6c73f74104535585162d72834c14b02ce05ac5a68fad20d22d9a788d31516b9067e03a802f24d2067a430c07506e200ca0cfc19f203e08de1538104833f407c5a882370102074c957819f16ae3c440b5816916ba2d3c0a082c5056604c44304f11846e02040e98075005e4c745af8b4d00662d6c0818b650876426c4a94237969a4d5411b437d8c6a1a5c19e423780ea4d9c9578b57007e02040e9801f03b2009c03a901f00662d441ab93632676147c1b6837d16d22dac5b18b5d046e0f142d080931e222ed29b1c08103a606545a981d926c614345b481e316b202040e992af032a089485b536396be01d40198357203e2d4401792af16ae00fc0a58b6b079e08dc5ad810326c62d929aac07526aa01d46f25355850e407c5a88b6926ae2d645ad8033005e03ac0818b6506d2375c5af8b630b4e4d529b4c26b16b14d9e075802e86d70f3c1e883c507962d7c5b38b6316c20dac967536588820cf29b1c43b102e024c2c7536180162d5c19f84f51fc14d7e14381d286fb147c019837d06d2) (ReplayFast.packedGroup 6 0x13f4341819f16be2d34054823f04862d5c5ae828b0c623aea341cb4d0d063a3473c4683833e2d7c1aa8b6b09fa0d445ac8b4d08820bd4817934686ab0d445ac8b4d02ba067c5af844105ea02a41228fad04ca39fc1aa828b16a218fe17c8b5c84cb00445a7801d003600fc0208b5704ca2d821aac35116b209147d68b4d02ba067c5af844105ea02a47348e7f1da64aca1a8cb4d02ba067c5af844105ea02a4985901f16a20d545b583510a4339a407580f11dda2d921a8c01b007e01045ab8b6106a20e2e2b98b3e86ab4c2c5a6815d033e2d7c22082f509fa4c1c086435180222d3c0cf8b5f169a02a415582bb16ba0a2c75d86831e6509961ef85730412047c1d2410d9e864aa419f4011833e2d7c5a6802705ea00f40aa801116b20e2c98584f5021a2d9c1e692110c4203ac34b936506ae00d2086c35516ba00445ac8265033e2d7c768835516ba00540088b5904ca00349858521010e2d340aa803d020e009c17a80a9003a186431c8351050e0bcc155918b021a02ec2438dd086a300f41a88b55169a05540088b5926160e2c27a819f16be0bd40548e7f16b61c6421d81e116ca167e7d98b6886ab00445ac835116aa2d341458354802300445b58015001a09147d693390a4300445b58b4d02aa00f40cf8b5f004e0bd41de83df07ca0f643108b6116ce2d8c34b8520871700445b58b4d02aa00f40cf8b5f004e0bd45ac930b0b3e188434b838b07be0f941ec8b6116ce2d8c290c30908824c9419c438b96b22d341a88b5507160a2c5ae828704ca041c00e8015001a14845a6800d020e49740088b6b16b209941c5828706a22d541458b5d0c7e2d9c00a80872616055417a803d004e167c30c86390152003480c82f30ae60aac711463f802a021c00e801b20321fac179918b1db63b0c161459f969a0d445aa838b05162d741438b5904ca00445b58107033e2d7c00e8015001a0ef41e3808716c240642b9852185e6462c841438b96b209940cf8b5f06aa2d747688b59261600445b58b4d02aa00f40cf8b5f05ea02a40068e7f086a11045b383e509750d56132930b00222dac1a88b55169a055401e819f16be009c17a80150036003429086190e0a167c34486390d3e10d42208b5705562d9c1aa8209010e157c2b98b6106120e2c243918c8a43067c5af8015001a1482132d30b00222dac1a88b55169a05540cf8b5f01520034128824b16ba2d5c14582b30c7e167c08683cd090e3a2c5b3401186a22d540cf8b5f04ca0044042819f16be0d445aa84fd169a0554054800d047e090c5ab8b5d03224d44159828b1c9210d437d8b670c9e18e4839810c8023067c5af835116aa13f45a68011261639e47468b588023067c5af835116aa0044132c26516b100465a6835116aa3a340084ed385163fca008c19f16be0f3c5a6815505ea00f401386210d2e187c32a835116aa13f438c81cd260e00445ac833b06ae379a73cc19f16be2d340548015001a022472a808716c60f5c1e98b671e6e2d821a8c01b06a239e4985907d16b139e608383511cf2006c7698247049a2d5c5ae8fd50b3d3b4e1a88f109cf3067c5af8015003600341de83cf079a2dac5b3824f03b6021c13c80bb083e374620d918c86a3006c1a884bd849a4c540e9435186a22da425e930b1e4a2d6225ecb4d09ea2d741a88b690a1a2dac28384bd033e2d7c1e7815505ea00f40548e7f086a11045b3859f16ae1a241558e7921911a265a6803d02aa0bd40138f2e8b3f2d3401e815505ea009c30f86511dc912f60cf8b5f16d60f3c5a68155007a009c17a80a9003a006c0068287211a2d6498581d3255e1864310808516ae18e434b82b3021a121c2bc83a516c20c24800833f1cde2d9a1a8c107033e2d7c00a800d0a5e0d4412784bd0a430ef41e0859f010d12f60cf81070a5e0d441278fad0a2e2d340aa803d16be009c17a80a9003a005400d800d00e237f483b8ebb1f022d9c21a83e5097a107c8fe81d286a3497498285230b8602ea0cfc35109ea14841438b4d0036407c5a8814f1ba22d741458b55033e074c1a3836d0d122d8a6e8c19f169a407c5a8814f1ba20d4400a800d068a0db41b9933f16c62da40438e5504a2090c1268b6b16b208145aa419fa0d200740cf8033006a01e41a68e01083649a422c4dd1969a37445ae8ed325693746036835109ea14841438b4d003a006c1458b550a3e074c9a686891ba22d8a95ac3bd06a22d3400e8015001a44240438251269a2dac6e89342a2134cfc051819f16c60f0c5b35069969a3b4e075906900693b265a68015001a3b4c0538b5d1d7a0a2c5aa4351803a0d441b4834e86a32d3417a80a900f20ef41f083db07aa2d9c5b08b6302ba010472a83511cd203ac01b906916990d465a683e116ce007421a84391d920d42290cb4d05ea02a400e8521077a0f841ed83d516ce2d845b1815d0082395473f843508722d94884836506a1442629083e116ce2d341de815d07aa2d8c72a80a905ea0f6c5b080411cca03ac03c8345006d14861b4852122122d8a290c01d06d20d345a6852116ce112c5b29273a03e067c0788b508a43395400e8369069e13d41a6841b086a2d3417a80a902ba0f0c73f803d000e2d3c5aa80b70a41494e0a79308a0d3407c1b8906916a118c63188ceea11b090483bc01b26bd410e73f8fd5850e075a31fc63f0ca2)) (q (ReplayFast.packedGroup 6 0x2d44006921516b2090c99c406d84ca2da43a38381203e2d4400681c700da05440a68b5d169e3b5470141c784ca2da43a38381203e2d440e38b592616168c18a870f16ba2d3410283c506d62d8c5b2836d24e50c56014826516d21d1c008866b0cce3a047a081c916c2062c1898020838f09945b48747070200340508ebf26722d5c1218b5d038e0a661458b4c838f39dc32986850c9e1a7c0508011001a071c1708b4f055604a4243849916c20f2c989870c80d70d6c1e0817722e24c5a004c22d07820d6c27d93170d621a447408ef8800f001c80f8b51029e08b4014826516d2169c985835d1bc22d9c1b49272800f407c5a8814f045a00a4985826516d20104035800916c20c4c1ed800716ca0d7407893170d62489474084351cda0722003c04116c200f45a7803f16ae01ac80f8b51029e08b49858371000d09961328b6b0532029c5af42f581d600d214ccf2516b24af45a6837f16c6407c5a88e5505ea06361e0814f01e20d6421d818d0016205a132cf2516b24af41bf8b631caa407c5a88b4d029e009c1e285a504ca2d7c9948b6501e22dec21d9224831b03c41ac818c84cb0dfc5b183c51e4a2d6495e8e55203e2d445a6814f06e62d6c1328b55053200fc020803d16ae2d845a780079be63e0c21a84f5000e40bc5ae82871e890a661b98b4d05322d9c93982f5a6562d9214cc37f16c639541e28b4d004e3c945ac92bd203e2d440a786210dae2d6c1328b5506e616941f983a705322d846f9850508b90a667928b5906fe2d8c5a6901f16a217e401a810316c909961b9851326763e7484c8f03062a0d4c58581d6833f0f7c1229338831b053c21d81be821b407c5a883c107be2d849939325262e2da2074cb5f16aa08b40158e55077a3ca45b583df07ca2d845b3804106124c94802861b0d224c8419c40a786160d9a034c1531fa5019605384b68023067c5af8011169e01941e683c716ce317c5b04065a61201940348b6b04ca0a645b3833f031a2d3417a80a9029e1482034c29916ce019419f818d169a0bd40548015001a01a45ac80e916a2053c99c80a107ba00bc5b080eb008239a2074c06505322d9c0348b59031a2d341a88b55067e0bd40cf8b5f09fa40bc31f4069833e2d7c1a88b5509fa0a645b38065067e06345a682f5260e494c0864065831a0d445aa819f16be2d3417a835500ca0ecc5b584fd205e2d74121824916b22d5c98393531cee2d8c32b86971fae3eba032c085031a0d445aa829916ce067c5af8b4d0152019472a930b16c62d647648245047e03a45b58b570c6613f403443b3831a0d445aa8b4d05ea02a4128824b16ba2d5c0ad828b1d990d560c6835116aa0a645b38011169e2d3417a80a909322d84020835507662dac1288b5d02b63ae21d9c35500222d3c14c8b6709322d84243818d06a22d540cf8b5f169a0bd427e902f1d822d742b2824916ad0d56042818d05322d9c5a680a900ca39549858b6316b23b24122823f01d22dac5ab862d0d3e141a0c6c35116aa0a645b3819f16be003421a818d1caa4c2c19f8b6316b202147648245047e12d45b58b5709fa33bc2958506831b2d34929835116aa067c5af835516ba0634121824904a22d645ab8b6b007e064427e9307204d063621a83b3169a0d445aa8b5b06aa2d740cf8b5f08762d9414c8b670aea063478c81e10b3d06361a88b5500222d3c5a6802705ea006c825872116ae063415d8f9916a63f2c1058e5116b115d627a84fd26910d560cf8b5f169a10ec5b2843506a22d5414c8b6705ea02a414583550aea2dac13283e51cca03ac34184fb0c611a260758eec8d072d3417a80a91cca03ac1a88b55002a1c640e586319c162da22bac35506a22d540cf8b5f169a0bd405484fd0766399438c80eb260e38345ac43b385322d9c0088b4f002a00340208b6107ba12648c6808686ab0a645b38011169e003404283b300820d545b043b380ee2d3417a80a926ce39921a8c3510aea0a645b3824716ae093c5b5803f05ea09045ac930b169a009c1268b5d02b6188431b8507010a02a40068e6f1cd20ecc0758eb3006915d614c8b6706a2091c5ab824f16d600fc17a824116b24c2c5a68027049a2d740ad86210c6e141c04280a90036003473790428a0f00445a7819f16be121c24c870916c10d461a885750a0e2daa2bac011169e02e405b801b1dd1141e0088b4f0172067c5af801d002a006c0e981d523fa141c5b493570ce22d621aac49909690d4614c8b67002a00345b183d70146021a19fc015001a022472a808707ae2d8a14cc01b06a22d541aa824d26be0d445aa8355049a2d340ae819f16be11040088b4f017202dc17a80a900363aec31a86970c6239fc01f804100162d5c5b0833f057613d486481db0aea0a642e4463180361a0a1aac35116aa006c5ae83550c624c2c5ac82410d0739e427a81d48c632d74318819f16be02a45a683551d7618d434b862f06a22d540ae844100222d3c05b802705ea006c73f933500162d5c19f824709ea09940ed8b6b1ede17c43e94631833e2d7c0548b4d06aa3aec31a86970c5e0d445aa815d0882009c17a86311cfe4cd49b0463180222d3c05c930b16b2090496484f51cf10d561a88b55211a2d649858287169a05740cf8b5f088212940088b4f0172006c0eb81d320b20eca1a8c35116b2067c5af835516d6) (ReplayFast.packedGroup 6 0x12dc53c85c1096a0b5415e81f915de45e457844b785ae12d68989048892f17042df835123ed114e1638a0487570b5c13980df08d63fc21c0c6bb0bc20b341bfca1106d628121b6c5e30702178c19f836d1d2a1c5435d85e114a20dfc1b58a4e86ff178c2f08a510b7e0eac8a6883108d60dfc52b833f06da172c2e0914914b627441638a4307ab49fc0fc8581057a0b546de43cb9f7a08842c0874e8757178c52e85e10bc6369c1bf8a57067e0db474a871b07960eac52d43cb8dfe094c32f43ab8bc6291c2f08da7067e0db474a871b0c0629441ea85810c1216a425383ed14aa0d4c526437f867e0db474a871b0c06178c1bf8a4714ba0eac1e5832d149a0fb42d4858514b616041eac5e30b7a3d641e8ca43058e27421e5c37f0bc6291c2f0833f06da3a5438a86bb14a2385c52743b3819e28ba1d5c5e30703263c16689d086ff0cfc1b68e950e2a1aec2f185e114a20dac1958a4e86db178c52e855112390dae204846508490d4e2f085bf254a3da4089835286cf0b244ef433f945216fc2e085e1067e0b1c54783519ece0d447c24353a25e12ea1a8cfb91b750cfe58c85e1161210342e5833f0e26178c5308a2904de17f42df83530e2a1aec36f83510e021a9c7508af5166e0dac592854306ce13aa1b5c32b065a2aec56f854f07da16a41d58581070615847b58b3286cf06bc4b243558a9213aa1a9c46508d211ac57a8abb229a21621a8c717067f178458485e314c216fc19f8dad08c211947158af4867f36dc42c433b82d612ea18ac1f90af90a7601084dd03fe0a661ca857c84cb17142de829c84c30f0c0af86da841b09447e74131812204c2102cbfb025e2dba0f1c3c3011e0ea4245810b0c8218f431b8611070e001402741cd81263c4a0e5c5950b3a0f7c2be41c9871e3cc20e3c3b700c1043603b81d281d30c2c1a6406d80420c7c0dc400da55e3a5c11240099c7e0752003c1c709ea002400381c916b1001e2c78009038e13d40038b5f00da2dac1328b690e8e00341e0835b0b4e03a4127808707be04345b086b100230c2497f4009838e01b45b5826516d21d1c008807701422d640048b550a3a072c0f18b5316b61c0c0ca82912661072e5a6800916aa09945b480a116b2028c5b185a7000e2d7c1ad83c10112071c27a802b203e2d44008814f262e1ac435a86ad0d2217fc19d833d0e1e002c1848b5d0db62d849ae8f648013001c5af826516d2028c5b180a116b201e403b8747039600220e3c00716be09945b48747038e2d540e6807700f2028405181cb16b200245b141cd800e2d7c1328b69038e2d5427d806d16d61d1c80f8b51001a07340748b5900ca09140cf8b63010e2d841e0835b07ca0c245b3833b1bc61c42074cb55000e01b45b5826516d21d1c0068205010e0f640748b62840b09945b481e1000e2d7c27d806d16d6407c5a8824b04a22d5c5ae8e770c9a1c3a0e6c00716be09945b481c716aa13ec0e48b590b4e163a0e4c00716be01b45b5826516d21d1c80f8b51001a0194122819f16c6021c5b08e5507820d6c1f2830916ce0cec0a986930c924d9c0bb41c780da2dac1328b690e8e407c5a8800d049e3f848f38fd91f362d5c5a981c7010e00bc01983d901d60d5c5b1931f0392169c9b441c9a03e2d440368b6b07b22d8c72a83bd265a0fd20e3c03f000e2d7c015826516d2022405080a316b22d8c115820d03c60f048b3400784ca2da40368b6b10c22d640038b5303c6071a003c00704ca2da40368b6b10c22d640e680771fb22d540f081c7800e01b45b581cd07c60c2c1a784971699001e1328b6900da2dac4308b590e8e004427a851f16aa08b40f080070cd63a040e4818b038d001e1028b5700da2dac4308b5904ca2da428f8b5503c208b427a81cd01462d8c2d3930b203e2d44387826116ba2d3410593451d4a2d4c340800716c908160368b6b10c22d641328b690a3e2d540f0822d09ea07340518b630b4e4c2c80f8b511cee3a04335870f16ba2d340a7933f209600d40759108839b01b45b583e304ca2da43a3800d010e407c5a8806d16d609445ae824b16ae21845ac826516d2093c5aa81e11bb22d8c2d3870f0cd63a0414c8ec480db09945b48747002201b427c84f716aa2d7c0e6826516d201b427b8b5f09f22d5427a820500ee4c6c0ea420584ca2da403684f7262101b6036858e826308c430d406d80da2d7c1328b690ce22d640988b650eb204c41bc8b64826301b45af826516d20d6c2d08e55079e2dec358869126320cf2036c06d00f204c4036826516d20f545b185a1165104c61a2803280db09945b48747002201b40988b5903c2078c5aa81cd96a606540e3c30b004104c6036826516d21d1c1c0901f16a200340508ebf26723af45ab824316aa00fc0c88b5d005204c45a6815106da0a2c5b181cd1caa3a046f4406d84ca2da43a3800d00da2d540e38b5901423af20e3c06d16aa4c7480f8b51038e2d9c25e8b5d02a20c545b183c504090c561b68452840b09945b485a316c61d5c3aa8e4e838f09945b485a30e8e0e0480f8b51038e12f45ae41c787a217c4387858d0d3a199a036c26516d21d1c1c0901f16a201b45b38153038e2d741028b592616168c18a870e840b01b45b3901f16a2054c1e8826516d21d1c1c0800d01423afc5ab904b1caa373c5b141c787a209945b48747203e))) (q (q (ReplayFast.packedGroup 6 0x1fec31880c3018e209a318c8410182281a2ffc585200d17e610b8ea48b6302d4880459f8162048a2c7cc9918ea04bc5cd458d8132017a2bac47b1ce1158e2be822507be405a2b0d20b167114ae00f8201040e092c2cb45218a8636fa28fc1f90449139636f86730fde1392289cf9105ca3f84152450f8aa23fec74e81e68a0b135c1a48522896b0a440e791f12661109e2d88426892f0d1c81544458dfa4b5a21ec43d0186031444d443d918e03045054189a0f206242388ae087570f4c1da83a08703214457642b580920f747e64189a0f22c1a09cc18901620a6c09c812704ea0a7c2f182b48273062409c8307027a02c414d824124aa0eac135807507010eae41781cf1ec906261d581611c1a0c1a0b0c16103110eae14d925507563b8c0a443a5874a215a1eac16902510eae0b083818702178c14f8275247d0e96425883e87033f847c88129003600740ea91e7010a15e41d243618b7e171c14f4351a3ce15e219fd0b3098a43aa15acfe11f22049c092801b01020752147c3851f261242144c4791ee1037e2df85c10bc20cfc14480df056a0a3c1b0820b06a242ea1b0c36108c211ac7159236851f0ad42df85c10bc2037c1a88289067e0a3c4dc838108c211ac7158820870317041b0428f856a16fc2e085e101be0d44144833f051e38cc1b6833f0b7e17042f0828901be0d4415a828f1c661c4c6dc87150dde0f545898b150b7e17042f083512476172c7c3858505aa0af40f581f5200e2c3c192923c86db10348cb428fa4761184235828f1c560c744268a7503ea0b0c15e810721510d86253840d22dd0ad62f08a110bc216fc2e080df06a22bec144833f0b960d8438a87130dde0ad416a82bd228e07ac0fc8b03160a16148038dcb15fe0cb456843618bda17ac147832b15fe150c58242b581be0cfc6dc85cb0bea16042f082cd136649fc5818f871609037e2f080df096a29f2147c4611c56463a06fc28906da178414782b5106a037c2358db70e2a1b7c1b08a8507560e0427543ab851e178414482b506da20d406f846b06c22a1449481af13bd0e062a5892886c30cb41958a77090629b454583fb07da313215ac28f05120cfc2df914d1c56035453684611c661c6c30182b506c22a2497d8a85065a2a2c53b85850a9e40421b0c35314ee0cfc2df82891c561184719871b0d3245345368a8b0a9e0fb41b04377873615da15ace330e2a1b1c540840d094e060c8268142851f0a241b6833f0b7e0b5c1d5828f259a38ac2308727094e0b1c50c428f86da0cfc16b82890bc216fc14782b50e4d0a3e14485e10b7e0a3c15ac4611c560b1c8d0428f851212942df849d067e0db414783ab05ae09cc2e58e331b7a1c4c2c08679058e0a340de82b5229a209215ac5bd0aba4742147c3ab05ae09cc2e585bf051e38cc7f78dbd0e4e1c5421e8581094a19fc3859089020e0b1c15a428f88c211a4715832b10710a262f085c10b7e0a241a891f7067e1cbc14742b5856a07ac2b1928314450a261478289067e17842f185c106ee2bac587912b094e38cc3938497252d0dde1bb828f06da0cfc2f085bd0b820e0492484f30e5e1f2c8ec8ae5140a1034222846308d61d8441f80cf030647d425ec1150586086c0a044459c6638e471b8a7887030a3c1b6833f0b820e04719915d081211144dc84a71c7238dc4cd4445867e0db41c0915d051e0b342048e330e2a1b1c50c84a7091a182471c83830b02277c7b5818087030a3c232915c86ef0cfc1b6828f051211141bb85e10b8216fc1c084bd06a2141c2ab85048a0f2a1416489ba8a0b16fc2e085e1067e0db41478289088a0ddc25e8351070214bc74a921f0e2a1aec5368e1714f10dde2f0848709660dda222c5e108c611942ab8aea86ef14bc74a87130d8214442f085cb088a0ddc23f44bda1760e0619f852f1d2a1c4c36085c10b7e140c288828f05120db42f085cb07020d4493f84b3092e155c231847f088a2c4c58a8e450b0a1412222c40d094e1c9c222828b19c1125e575919f161d0e0619f852f1d2a1c4c33c8db9051e0a241b685cb092e09cc16b83811fe2412422084bd058e287a25ec50f0bc2155c23f8d5d05ee350224bc33f0a5e3a5438a86bb051e0a2453c8a850aae385c536428f8bc2254c2f084bd14fa0a2457f87cf06da178c2e08497051e0b5415f82bd022a4abc28285070a26060428ed2490ec1144e0ff87608a0f2aa4231847f0aaa338c1458c548a0b17842e085bf0a06155c231847f19ca0a2c62b44978bc212f453e828915fe0cfc5828585160642ac866428f8bc216fc2e084bd14fa0d4457d828915fe2b841b6833f0256172c6de85f508c6450c395872d06521b1c33d8ad1142209bc166828f1366345c8558a0916050a262f085cb05121c542f5854b12a6172c2f6846512990e0614784391c5d0a261b6833f0bc20e0424b872f051212f62f084b5858e2842144c5e1067e0db41c084970d8e1aec36f84b5051226cc53e8afb081610a425e8b0309d20a0c50844bd8b7a17040fc83150d9a0b0a25bc0bd08510a2635d84b5067e170423284091c660a244dc919713350a2620484650d760db419f85c1096e0f5414484a71626130c7b08a188513119471987130d8210242e585c10e4e1114144870b098638dc58944b79d422a0225ac5e10b8216fc1b5835114f9125e4d6849723b2) (ReplayFast.packedGroup 6 0x12546cf424797e22f8c1e0892b046f10ec1be406f86ae375c1b48379016a071c0b7806700de08dc706406f9d0e0d5c6eb836906f202d40e382471fb213d41438093029e05bc033824d005e03ac0828e6318ba02ac37b86350d2e01bc394c66f19f235846bb83bf118519be1e08728849b025c111424786ae375c1b48379016a071c1438093029e05bc03380770452093c1268241005e3174075806f048e02ac6c78d7f1a0e35c41e388c2838f024c0a78027032a4abc74b81d31c8e425c03b8229049e13d463482471afe341c6b88da1078200fc2d28de90cde1a4410582110e52071c5d142478126053c013818d19f2361401f83c5267902d60a7806706f20da46eb819517d6365c6bd80ed015610ec05a92af1d2e074c6818d2d0452093c01f80911cd20f3c6ce40b59bae0d5c1b48d7b06f2365c21d806717d62eec31a8697251236240b7828700de38340178ee300ee2e7c7ec8f350bc6082c5a490290df901be0ca8f6504f20c340dc810509de0ca414a8b5916ba1724941841f1131019e1bc8dd7171231f41238067002a007405a87d300de1fac07b8d4e8fd702d413c8195005e01dc6428fd88fa7065407580f1005e355403b81b91fb20a54416406f80ce02c40548b89048e053c63e828706d20654070862f0c8e01bc63992b10fd604ac5cc809700be0ca40dc406f8152053c04980b104f206541e08c871fc22efc3e94067832a3d941238c7d050e2e241bc83691bae0d5c64f802f01d601b4022807d1fb213d40338d7b1b120f1c670406780ce00e4022802f01d63a0c1238c7d050e2e241bc8369012632846a1406780fa3f6427a8043008a00bc075824718fa0a1c5c4837906d2375c1ab806f19c235ec033820b1d0d338639486931bfa24ac7308c788e530cf49a5843b1b1d019e0338b991aee31cc1d4812f0e52014a650c14f0782063473280af18f131a66348d1e993f06546504247848e327a650c07300d9327e6138f0f1865321e05a8c858d7206e2123c247187e398c6194247971208bc0a8809118fa0da46eb8195189e311c1e0802b1866091c0dc8e831fb20a5414884cd00e6475c999424780ee091c0178c1d01d600fc7264c7d8cd23a5c9568e4701ee0c1a634cd2d031a34ca5c4c669171203dc6444b8986d219a464b8dd7193e0f041bc8ca3032a3834956802f1dc63214143807300ee02245c48fd9007601b40548279016202d460a8c690df210ec0aa8ca7046239fa5cdcb9b1db1317e21d8dfe98bb2f745f88beb17c62f4c5fec22f03192e6e1b4909096ff06548c991b5057a06e400e82750a3a0432416d041099a20b25bdcca7192e13f463e44278d76109a0fdc5cf03f52dae18a83df1eb11f0612987c0913b0b2c163889c96d336bc59a40fb81f610c406e4b6789ba07dc2bc4b6596ca05540a7815b18b92d965b2814d02ae30225b2cbfd17ed2d8e0fc82228e1f170c38790f296c31aac5974b5f804207540e9841f0d712d761ef91e7202a107c37c4b5b87be49e25acc049255e3f842f191e9205243241d1811f083e02ea5abc04721492d560b382b90efd2d4e51484a714212d468ac8b24969f11b44d3410d821a00ca43bc2cf059a21da4c5c1ad035e262a5a6c0cf028120ae20b8458902710f440980c7105521f6167887c9693340c5cf82111a592d166cc85a31a5515fe03f83990942128c78385c30afd2d0e040807504d51bee01f822b0c351b3637d86cc968307e49414afb886e10e461a405d80ba0eea576c1f709ba069a38bc7171ea92b96144884d061628f2570c47701b9283604f8032919747a401084dd0ff923262e7853f0bd5218e2ab9040909322f42a88862908f13142ee47f587be0e72060c7f51092232c0608a0e905b475c71848158b263cc21e4c03d09160f2487f40c3902a232406180c1141920564238815018e20b2028c08b00a12b465688c810b463282568c5a70b42321a54ec2790ec12a0611c8235197129562e085c726c522c686382c7059e22c2526c2d71c5d291e4d382cd13e10d7e2a7835e947b034401047eb829a1faa2bac5e10ae9144e13c851293470f349b2418d81260632495c0f116fd231e0498b7a90c30f14767485780364822001c157000521461e390368a0b1784282419f8092067a426c4791b29212e1ef9284908303bc946483f825a4a1a2c6c2a71eed04fe09f858c813b0274970482f882e493a3fdc2790541070e07681c284af00a412b45db8b9a176a3f7c27722c5180630092228133026483a47eb81163c523e9c1d703aa0a1c1148e648eb308748ce475782fe0c1a3aac30d076e0cc23a7c2bb00ea01dc916910701623e22396c4991be11c9e2df90928e43034c84241d9849a076238cc5590e2f0ca42ad470fa23e1272386c41122991ba60e781a68bbf161c37490e684e709cc2ef47099f7617aa22ac3470bc2103c22a470588da3a82380c6d50b15076e0ed8da905791bee37d8b430b122d1a37dc5850b0e2d02366cb451696160c5a446c18bc2116a353d24f0732480a2f9c5850be619d234ec57d0aee1a66125859c8d0748ac06d4681899a453a33dc53b1fd919c60ff81a680130a7c150824d0011076e12681da8cd70b9413a8f6e8cbf0b1c4d14657858e24c2329c2c71255193e54e8a3c881310242e88fe88c9b053c0b9464181e64ac231fce1d01ad18de28692a28c63)) (q (ReplayFast.packedGroup 6 0x31dc055812d01ce2e741088d2b012205c432386450c5e18e437b8f0d050e4abc68040e7832a0742003c0e506f20da46eb83571f8e3834956802f1dc60a1c2f180890282001c073815516ca0a5419e437d8bc61b0477884b506c10cf65b280ab18c632746498c81170a322c09980ef0876000c7d5880b1bfe31fc15586c1082e326481490fa82ab0d5c1b4837900ce03940038dd71f8e3b8c3a380e7015600bc04492ad0bc60a1c14b93330176170c29182ff067a318c64e8c931932055462f433d829e0a5637b80ed0c5e191c5be817281cf06545ff8c4d16e6303c0a680f303a1001e7e38ee302824ab41438dd7032a2ee45e18007025e2ebc0a68be117d202bc21d80f11bfe202c5f286c108363d92072c06706f20da46eb835701ca2ebc5f48be10876039c27a82951f8e4ab45e18287125618d434b9289067a2f941e782ff17d90a561ab8dd700ce03945d7836917c20de45f4843b01ce06540758295255e3a5c0e98e47179a2f44114824f17b600fc5f6815b079e205c0488bc31bd62f5214ac1b909de091a073c195212e075490c91e7050e01dc5ed8bed005e056c27b83cf01d60df407340e580ce1d1c0ca81b909de0c7c3b080b901ca4ab4017807723fa3f62072c19500ce1d1c0dc8761016e02e4195832909de0394743837906d2375c1ab80eb052a37ac04c866d050e091c7f081d523ce02142458c2d1a9a34fc21d92e50c6a1a5c9448d468cdb4abc74b8222852b065464e81050b920a5474b81d3212e093c2ba8ad116d10396743816f00ce1d1c1bc8369032a0394098802f00ee3f641318517048e06e2131d0911db104c60ca81b9020a13bc54e8761052a4752072c06706f20da46eb8357032a4abc74b81d3255a391c84b8db316fe02040428229049e03ac27a86c11f7a03943368263187202ac098466d98a234146cc8d7d015600fc21d906f079a0f1c6cd8d8b061a1cb2131c151012203ac10585a304c619b43248171025604940dc848b09761272072cc231a56346c6978bbb08760392098cc391a26356c6b68cf11ad2053c04883cf007e10ec734406f9882306c6118c3918a200ac7cf803f02a20f3c348813080cf375c0378067189d084610e8f9683a304b40118ee11e4d019e0ca81b90e52093c381819523ce145c27a81d10cde0d5c1b4806700de311c1e083290422091c5d98c4b184e300c9a580950d1e18343e28b770436495a3e2c02302663ed2108c1950e52479c27a81d10cde0d5c1b4806700de311c1e087c5008a010c5d98c4b184e30746018b772696025401182110266418434747c58e52093c381819503a219bc1b4806f188e2a743b0831f23ce145c27a824f078200ac1ab8c4b184e30748f18b5f048e01049a580950456300c348861b0296387c62c472983a219bc0378379032a1ca45cd8fe103aa01f40dc84ef06564a0c3b091e318aa312c6138c5b183a15942d28b47161a119457c472983a219bc1ab836900de311c0ca90970e520de41b481b909de0cac8918d0f1ab235542d28b688e53425c27a819503a608a472383c1005637ac60a8c4b187e1a5602092fd269519be0ca82ff0cde4abc0e980850372122e186848a8cdf0c340ca8b9b1fc2075404281b909170ca4941839e85ff0c340ca8f650092093c38191e916ba0ca476c41d1832a3f7c74b824103722e6c18f832909160de40378c551d2e019c0ca81b906560ca418f80a11f2e3f7c5cd8517043a0da40e882ff05f20d845bb8c4b23fa1b041d487790f89074674b8e0d054e432a0e3c3bf00e102d61e2869480df019c1bc83691bae0d5c0ca806f016a4abc74b81d3255a391c84b824f01d6071c64b8deb1a85071e27a80270cde0f040e8872908760cf434887d3179e2f4c0e38bdc8fa74b7c6478deb1a791ca66518deb1aa907461e086350c5e1a5c0e8843b067919be5f58d971ad6367421d92df01cb0f3c1be40b580ce0de41b48dd706ae065414380b517d6365c6bd80ef08764b940dc8635063e0ca434b92891b1201247b28a9d16b22d7484892832162075205ac28706f20da41ab8195016a41f47f081d52432479c03e8077010a00bc07581b9063e0ca49418761073e02a40728d851a3e33e46b083c5012a09360ad88c281cb093407280e10876056c6b8424d8782009c31a862f0d2e074421d928919fe349c0e38d6683a3009c6998d071ae2071e04a9358816b01bc1bc835709ea074405a83c1038e18d434b866f13460cf421d8ca31b3e027c15a41c79736145c143806f00ce0de40ca81c7049a3f1c07581b90e524b9421d824718f11ca61238bbc849b2f1c65180ab01de10ec07241c79cc23e04075843b1f8e328a05acb9b0a2e074427a828700de019c1bc836906ae065464b8d7f17c6027c6f580ef03720c7c19481c7048e31cc24581551cc218d434b8d77077e15f40558d7f01de02d421c824c891701241ef839d153a2d7a05ac0ab1afe03bc2be8d77016a09366c183e518da059479f8729011e2e6205ac0ef0169091e18f80450ec202e48fe41c786520c7c07785e3008e2d6c54e876123fa35dc14f80b9077e3c1c6398c591b0610e405ac48b0c0101be033837906d2375c1ab814f016a071c143806f1fc213d45cd8517048e1bdc31a862f0d2e191c1268d7f0c8204ac09a8b9904363a22126c4f5008e0f0433789a3067a0c342b9843b23fa) (ReplayFast.packedGroup 6 0xe5414c857b09aa3bda330cf691dde170c1ca829925821282320c55b09e518ee00886610041070e1d481c2853b0cc4952811f053918e676f85c88c6b09f406b461d822a2d32302d0ad1ece07d4008458fa48a0522092c2bb02491596878854f20b5153617b82a48a8b0aa41834531838214ec83f446788ce385228cc3c10671145e29b85cf0b061c221fcc05b044d0f26232860487774a0461743a5898214c4271437d830a474a19ec1ff05850bfe44282cf130d07b62e285c10b8e14a40f6930485c7157429442638aee15f412592c4848f092452a42379fa23b6a108c4d3032a13ca106c9b308ca26b20d5c1ab22c9081646988cd094e237a0f1c5a10b4e34d20e8c04521a906fe5a98a1883130b1c4cc415582aa46f449d8abd02b715544b4415582aa2b242a6897282ab151449d8547128104c659a90f515e104360a08181025103be8208332800f06540038033021a01cc03b80791fb203bc28c830b23d201bc1a640ef832a001c086803300e601dc7ec80ef0a2e379c0dc81550bc628340ad81311e39056e0ca8007021a00cc03980771fb203bc28b8de7014606e42f181b504b60c8c8f4806707760fe42b9822282ab0c948fd413185220a5c18340f38c86411a077c0070066065403b8fd9021a3e9c131400b902e002c0df40e78bca116c77885c700dd03960478093170d01be58590ae80db06241d2406b80d6110421c8d5c80d7357c21d8d6e80cf1724008c41f083a0082003c19506f6019c3a38011255a00bc03b8fd90bc601b499980ef00de0044956802f00ee3f642f1837b00ce1d1c0ca806d06d24ccc05483111dc63f1c003806b1db213bc848824716be478c17f918d180e2fec6158b6f186208140a681e280d70dec0338747002200bc03b8fd9000e01bc95685e3032a01b41b48e0d2666022403c80751dc63f1c1bc83571cc60df407280e700d6098c31d86f881cf0dec337406b9cc601ac61e8bad181230d461d8c3716e22bec01181351e7101ae73180a9050e098c37c80b9083e2d940e880e701e601ac4b58c0116ea31240f18c5281e72db46128c2117f205545d5406b82622ec462280f300d504c611787110d6a1acc328864905c605d40bb8ba723b1039e6028c0b182230346098bf7045e00ac21b83c881cb0654070c32b037101be008802f00ee3f640ca80e706f6004401780771fb20da41bc8067032a1d1c956806d0bc604c4003933301520a1c7718fc70a4617248f182ff082a02e420f918d01ca01bc07040e5829e39640ae8c6681c30de4017918d1dc6050427a8e0d06d20d5c07080e502b634746928f371a61056e0c4880c81c325ac070896681cb169c771814111b5038607080e482634ab401780771fb2178c3a38195266603be8eb80e7899a06e2072c237087603c46ff8bc081c303bc11b406f877e0f045ef8b971aea324409a8641118a1bda036c27900d900461bd80670e8e0de41b48dd706ae0654075801120fa425c7f081d52432479c1438085045214d424584ef063e0ca4195876123c647a4054806f1bd619a414f80e524ba0a5404c80e10b42169c5c88ceb18523464047824c81c30a5405480eb16d2187461780e102b61594732808f171d038614a86351a2901be0ca837b00ce1d1c00890971bae479c83e85350ec202a4277921903aa02148f18fe106560ca42458229050e00b4075837906d20d5c0988b65041a03840378b69193a039c5f4406f95a22d14108833d0612317c037433d9b16168c69142119a36168c6be40e196ca02a48f1828701d60d5c07b80cf185a422c070862d0c7208445a28d3f087637fc2c7833c84232da46a6420da296375c1bc83690422083406788b0841b375c1b483790422452c0a188b0826302c4098401186f6019c3a38379032a004476c831f06521d848f4820d2116033c3368099026119b606785e30cda0a7c6f581428cdb398c8d8433d98ea358c7868cfa841b0dec0088ed9032a019c3a3802d0bc60da4131831f23d206d428b833d1bd6091c14f820d0b220be41119129167d0cf60ca801106f6019c3a38ed9063e47a43b08379067a321c082433d854e004211bc23701c1093e232895283a3169c5fc85a7184a2eac6028b6d1842055609681e2802306540dc836906f206541bd8db30d82074c1278229010a02047238e97255e13d4033874706ae13bc19487610916148c0e8829502aa0cf42d080111bd619a492e80990c3a343431acc2f0aca34ea30ec03f008233f22b2c15b004e025475b8b930752352219ec2951ae6315c6848d811b2234d40ad8027007e4d2c04a8e7282ab0da4245837b06560ca46eb83790d8213d40aa833d21160a5425d8b690b4e16846948c1f17223484020861c867b2da40c18ad082ab0da419583790d8205545b4429587820f141df8d78802300446528c9b191a320c64a8c11078a01049a5809500564cba008c295078a00446248c3b188601049a5802b25f900461e28093004e053c0088d1d1aea33dc7ed85650e0100460a7802701260cf468a8d6519e6004437d433d804e0cf434a8cfc867b053c0138093007e4cd476b8691269612ec6c64295812635cc62b8d091b0236440a88027007e0f04739934a84232b442d385a102aa34d20e8c02d032a039406781b500be19b2072c37b01ca49720aac5a70b4230a40c68d2081cf05bc5b28d69189a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17442e98a5292230d1c92484cd1222125a4c6ca45058e274a4bcd1b715e9256608e89590942171c7dc4959823a128a4a7d12b15d520c64188471149d24de5198b1090bb0b3c166885c92633184427491f9d0a2692481c90305920b1c4bb4903931a0b344e6489b8bc20d1c23b9030912f462c8d9488182d6115a424c471118115be2b78db2903b0b441658978892f178424b4729822a48f417e814282b7056c8d643a59102225a0adc81d10921ca40ad889b01ce1d1c29783a5099a49242798325247a29d4010918b05fa10c425e489b82b646641638a6c9093056c8cc82cf10911ca6394815b03021bda394c15b0e5121c645e82cd2571056e2a78555103a1d1c297815b099a226c92484f3064a466401082cf058e21c449880d3247a462c17e84bc9137226c0c0854f05fd226e2a78555113522f64c382c913cd226e47e82c91261056e2a7854902b50a2651e82889077240c167885e8eff103c24e84a3133212c43bf481d82aa13348cc881d126e0554266852f23322074073883b0aa224e241dc4cd09e606a452485d3158220ec16788bd030643d42e98dad0b720b1c38a80bd14e61aec816889a903b15542a789f5129e14bc27981a901ce247c16788710ba62b0440e8183059e21c42e990df0bda0b1c05e8715126240b435d8ea112b124de5538551126d2abe08c8a3691373a8455742ff85fe2b2c168889a9483290445b4b498e2a1aec8194a6f89de29ba120cfe104812d1e0108f5f1615243e8cd890e961b0e0429b8950953b106c54e4acb859a0bfa561c7f909a61a1a560c0c508e216e24c1c2751f29225e4c182c905a2278c0c0889691030b3416382cf133a06044404951a5b62bc240cc2cd058e0bfc0c089a088cf3a8440c846712a116e62f687150d7619cc2dc828493eb153c236894e921f243c29b891281cf039c4aec9f512b928d647482cf1469195e32b891293ef01dc02f4241848207524fac5510a7e2ca22cdc913096b0b3c43840e781ce178c45d852f096a00bc1b48a2d00ee01e48488f550b35276e15082f725ad14166d78551049f093c4a644b5854e22ec2f184b501ce1d1c18f91e9054112d60e782a70bc622ec26680e7063e1d1c01091d723fa432c17e836086970c9458640e7806a039c45d852f099a13cc1a5832313e90d2e45d852f099a13cc2f1874723d20a9c56040e7968e22ec29784cd09e649243a3850508c2039c1a4834b004247a425a8afb13b62b0a282cb47117614bc26684f32492178c3a3850501ce0d241a5802123d212d457d8ac113b70a4c96591be8a0b14bc45d84cd168e13cc3a3924923c627dc01085c704ea0c2c2828f750b02129430489db0aa215545654b47968e48ac2f18747245e4ccc2a682a0968f22ec266852f09e52c3626691fa95f7133c8f143519fc20d42568c7470ec109960ea8264848309041104ac983aa479c3cd4ac585da0a6a516c36914592b0e2f18ac1800e0a8255ed11b11812a762f2926094df10b42e44a559a1a0784664486d859e21b2525c05f0445290616789f093eb13342f187470a5e27d42f1852f065e0c2c516c007205527de26685e30e8e14bc8f1844f266640aa25ac5e31ede12d415249f5864a45d40e791fa927b38748f1447d88fa24f47bd49f3863a29d2482cb51161d1e7e0be81130f3d23ce20b920091e323c416382cd11e523c648282c911e1276e49a8917858e245a4e7c07500f212e24d1c0751c81111613a82e5088a3e424ccc4110b910bc608e82be85df0bbc1788086932b004424e497b83720882291c5c308a2148a4a1d17f161125061638a84853f09d4172829e917722ec49fc54b0a86258249ec31d147924ae0e7924c91c323841678a2c91772c842a8895a90d723842a8886a874b05541d248b98832421a388c1810e510e9652383a511722504558892b0e360e9438886970f8322ec1678a228e232ac41d2894112561bec3e0893d0e2207e402c927f0eb616442c98f051e120e4c8da493d8df607e455883a5128224ac38d8603127a49fc3ad858121de36fc86d825305aa12945b182bd0582017c13d827d00ea18ec091493d8df62504558892b074a1c443e0c71b0c061c5436f85871f161f0487743a592822ac42e686fb074a24f48a48ac4927b17344a18ac313ea13044ea893e874b1bec4a08ab112561c6c1d289430b9a1a5c511893d12e706bc7e143a5956224ac55987150dbe0e924b5c2a91aa9250e3ad894292d316a411780952525259e78491b4928707e493f91c31285254e93f89438b22164c78491c9010d250656089f91496174c4a08fc3159503b60768cda928306bc4a1493b9556129c55448c380b6051237dc9f70df60b1c4f846fb918629bc4ed85d314e61bec7e146978b0a1a5a495c5eb1d2a174c52548c58b22164c04347038e063cc2461c9cf058e290245cc8bd059e27d2446c40d226522166d5843290f32f1406b482d8176008240bc5a51ab1202e08892708fd708ac65c458f8b1e051a3e9d18b0b91058e0b381628e5b0b3c45b47298e520b3c168897a8e53223416688788dcf1bbc373471193e60b3c45c47039be614b2380cf2309411bee0d789208df316d427146f78dee0b24163897a8def265416689da8dc7016c11246978c061b8c2d5429d86420a7234ac1f922ae0c52347d11d1f0919b633682bb254919be1f286a08cdb) (ReplayFast.packedGroup 6 0x30446098c0918222fac2e985eb0e2a1a944fa885f07da1cb2609c2cf117d30464e88c0917d6174c2f587150d4a27fc5f58a25181f28fc42fc96d04a6217c1134c0d9216302e1678868947f0fb44f84a0f859a0b3c43f488f944a26044ff83ed147d21ee5058e291435201e4038471103f21ec44748099466283a403c809059e0b344034809903e0b444044c09981221fc166889298130b441678980980f2aec1f68ade980b0f947b54c0389660fec6a98d4d18de24ec5e084a68e030e5481c83150d3a0f9404187008ac707e42b14c0183ee2d9c779859107392ffe508846913e12fee26792f123162a7c0334bf98bc23b6a54fc27b153d01761ca90390d3a2e7c1ec805c9587142c22e8f6a93ef49ac4fb8208953f3d545a8867089a31fe42688ac295332a6454f858915352fde5ea899290b711c442d49479f2a251a5f6c471219d2fae2978f5502b518060ae860097d34a0c7b58201010a40525f2c1f70ac52f7e1888bde97c73d7c03344df802e006426f4be19dc63834111470389aa1c0a12cc38f010d085612c821497bf37d478f4bdd965614ec59a4bdb950e2f54544484988e220d2406c84910191b9e1c286e68f134abc7de46e78f121b9c33d4bd5995a1b6433d47a188161e825e8d11915dd20867aa832b0ab511ae410846b13652f361278962978709643844853960611ac4294bc187da22fa2d8c5b108b120f641e8838977f0c44835459b8902166a1bbcb05008e3b7c1bb8020901f2ea44074bbb87ca1a724ccca7908ca29f2407cedf1331080e0408203101d198e33183950d392ee61918020961b17b458685ea97673e0c7338576976323142bb4baf88663dc42df913e8ae3137476f8571008e2c125d6d00f0022127a5d5ca370b1e018403a8128974f046420e839b094514ae26d852b07252e7e03b80790b3915c62ca8edf0ae201f45c84b9d8d562cca5cdd2ed0441092e2be824b0aed2e666d18ab8972f46148738b26972709440e54b9189b62c146fb859c87270e4c2be485988e221625c7d25702892e2690b849e841f083c65d4b8787323cb25c2c30502892dfe49b8b2c96fb298c2f54b779dbe2d125bac3931de52dce2108ede96e30d240f64b6f861638025b6c4d51171113e22785289173388445c802096cb405434e4b5f89aa1d32199c01d06652d764b083ed12892d66082901c8e4716144a5419183221c8a41ec85507da20f25a8d2af0c6e4a0a5a7cb4f09f213ec6a24b4f998613dc6674b4d9eca3bca5a2c1cb0af1029605292648497092c1004b058af215ec0248ede847308cc11d823919e926d670a89b4927724ec55d456f8b8616fc2b74afda4e2087a0f1c1e31b4234cc2d28d96894f2c1459b84a716292b2e0428e7a958305ac19d808505e52a9e6a28ccf09f63562539cf5f23d21ff252ac6d90bd5246e208891b061a128a529cfa5210a47f2524c5cf0b9a2cb211fc3f90dc608fc9b145b587f21db48ee8197008e0c347b2923d022e44320d3d249036607d428881a688531b7c35d84e30b6a10a237cc6f9251d291623290ce8d97155c3654589898a16242ee4a3584b63c94113486d90da28124f3c0d52476279c51e4a338b0a40424f3c27b03ea0b0c407859e93bb0b5c722491b8822481c84441bd9b56171c48d81f5037a441415e49cd83ea1c724d2c4cd0e9924462ab891092fb215c08c8f4c908b3d948ee4813817a437a21ec813087a211248dcdab03ea409244bd193112d24662e08f3c8a4717842914605a01e18123e2c08f0f8902d604a80b48bbf17542ef488b8126222a11ac0930469125e2ab849688fb2ea423e412582ce049242bc01d10ad091e15b82468ac7158c2bc46d1a4c64a8219fc589067d05660ac86d08d4f105c35345df8a8e177a25ec27d097922f60489336839b054c0e6453da49614f245dd19325e9222e1e092a6846b054c0ba4193846a064a156c53f05591a5e34b89c290eb464c97b471da32646d234bcb4f1359166e0368d548a0b3a5434b871a896b16042b244678b920c44217832e82b7257445d859b0a5e49240ad80e70e8e0ca419589112082147425a831f10ae141438e811504fa48f41618abf1c8e086c43582a90902295423341e183c23432435c1830c391c7629780e702b6166c45d891106561d1c28e84b50a0a0ca418f88570e3a2694435887194160b1c53d471d8aa21afe48582c71251119e233891910ea36b22cdc4b5030223c42a8887088cf119c35f871d0b3521d638a86bb08ce2532435ce3b1399078e0f18b44831306244be82c913b9062616681889033060440c88bc90cf0604283486585ae3e1a3cfc0750f3d1b2e24b8db10d95217e02583b090bb05ac7c747ff8ffe3d2c3f9445588ee11522cdd04f1b5a246a25ac15b096a0cac2cd481d903a222c43a459b921a12d40ad832b13cd12d625a859b0aa2242a25ac4b5059e166c2a1855102b6039c297885f10d62174488850490bf14bc073815b0b36154416782cd10be174c2f687150d76279c43f88651222385443349e7859e166c2a188d48b37166c4f3832b02b5279e4fa8a0b0b36056c073852f05fe12d448889e693eb0b3c46d49e787922852487ca0708ca284a470c98105a2224a445c2c9111521ee167887a90db119450844b5921e12d429b855110d912d651a853f0969166e470854b0b35273657e8424934b)) (q (ReplayFast.packedGroup 6 0x4bc448188e914c2293c3978a5084ff1dd47aa400380061afc13f865717d6174c2f5871b0c06202443187d284ff0f2419f827f05f33fe4192872903ea088417d871c84ff217c1e48003067e1afc13f85d317d617ac3898db90e36180c38a86ef0d4a0be4025804307622d7449c831f10c6462c2d68949128e252a2d6c3af12be0e144aa43b18b520ec4391894885f32fac2f5871b0c060894113804703ea094c2d6870916ba24e43b0831f10c60454435923d1c1e206c17c84711026050242fc00312c11ca653a802108621ca213fc33f07921afc00185d317d617ac38d86030da209fc195865710132024163890a901324bc49a89231466248213fc33f07921afc42b8ff90da23d7c279800304fe155c32b87d3913e24a494d891684ff0f2442b8ff90da23d7c279898504fe2f8c06f855a8da3436408c88bf12360cbc18786d08d7f0f2419f90ab00061afa19fc3c9067e060400188f08a23489c47743e78f460f9a19fc00311e20cfc5f585d3079217ac26792f100062a7c2c48511111e0b344854589864a29d40108431022a28da288d1b907cf1c5435d9190867f0f2400188f102322e9c44b82fd171d09862678a9e837b385453f40038ba60f245f5826104de000c19f885f101222642f587130cf20cac0de83e70ba617ac3898db90a222b7c53b886515b114462f587150d4a0b1c6098a6c87cf2fac40485d30bd61c4c33c871b0dd616220decff921b20cac19283fb231606f43e984ed0ab617246fc8503034e14441f38f0924791f4e7fc84f324923d7c06987288b133fe413785d317d62cbc59b8589058e2ca454584cd01be06f419287d290bf0f24001841110be1184715832b0069217e0018ba907920cfc42b8f5f082209845f5880909e60cac192891b0ab6008408c89fd0ba6037c7ee822104a6217c56f8a7713ba2b6242fd0950e12301c1f6858515692026166818123d50cfe00182610ba60f247aa92f116a2133c19583250ab60cfc166885f1586202425a846114ea2a7c91344b5899e037c4d389ab096a14b242fc0031eaa0cac51a826100060cac1e48f550ab60c9406f8bfb244d20267aa832b14690cfe1e48261059a270485589fc8007000c4f6885f1012174c19f8ffb0e2a1a945f58a010ba63fec38a86ef1c1e1c241298aef04422f540f58acf1b962b9a001c90708da217c1e489ed0ba60cfc7fd87150dde1b1c352812b17d627ec43190f723b62aac55083850b0a36fc8bd83af1412000c2b549fb93da0f24404826110be43642e9833f1ff61c5413789fb08161c2c25f8de509e50cfe4f6885f120e098413785d317d62b6c098886314062be45748af7070a070419f8b3694072cbc58a9045165127ee5898bd51621241e4fd885f13da20241308beb0ba6241c82092490b2a075c5018e0f0e1232dc0ee8ce89407174c2f487150d7610ac7508283195607045884907920e0f22500c863159a304c55149fb90be2fac2e985e90e2a1aec5788ea11629217e40483c904c2174c5f585eb0e361bac4f689fb10be2804163922910c62f6a500cbeb02622cdc4318a990c0e2ca242fc809079227b44fd826110be0b1c53b485f84c22fac1e488090ba617ac4f689fb13fa0b1c38a86bb0d4a217c53c83ed1c2a29f45ed891114d927f61638a8a93f743647fc8119117e261400886d093df0b1c4cc48e991e623a24f6c3c910123d54483d0d91bc923a686c8b870d4e49c40f982209013098491383c903022024913826090130f242678f5525e209845f58a9f11d21dd440448e9859a223e1068697176e0c7c92d48098ba617a416687150d7647b44d64775974e0dec19742d3859a3a6a130c9ff0ba609844748a2506562fac2f587150d4a303a130c5d3111e23a45f585eb0e2a1c6c38986a50d76180c6dc826113fe288c483898524d6012c4fd8a2484c3082c1e48a2302560aac1698261120e1e8a130ca2317d620243ba87771402280c37f8585230a391412e825504c216a2404c3c921b2288c5f58809120f218c60848bf90ae3b2c08c831f0ec2181443a918b03ea05ac17390829013202421288bf080e046436848e9911e0f240c08a231032247c88b8980901327b44048a0a917f27f445f8ea1070a27b47ab8a0a917f27bc50d8a331439223e9788f55079222fc502832b064a156c447846117fe29d420785e11fba116c80d9282911f2fac2e988bf140a17ac38a86a5065628944ff89f11826223c4f848bf87922fac21188bf0f4628944318a2111d228a2477c367130123a62e9929b0b0e277c5e190ab130122fe1e48beb0ba617a438a86bb085602f47508e1511d2436485592f11452286450888bf13bd23a64c08a1905922abc4ef48bf8d4e3ffc2c0879a8e5b11b421243c987921cb41678a248e5b0f2446d467b91d2162447743c98cf60f2416789d08cf722841e4c3c9059e22fc60683c917d6174c2f582cf0e361bac50782cd11b219ec46b886310fe2fac2f587150d4a304c45b43c99126283c2e98907181a1cb41e48a2311c230444888a108e5b2fac2f5872d0f461c5435d86a5085604dc4ff89fb947e0ec2483c72d141e288c5f585d30bd61c54352890713f6207c5ea8a0710c6304c4f64a0f982a283c4708c15a5de43024fec9fb1d4227f2609c3ed10bd1cb6195872c982328945ea8a2093eb0b3c437472d98221cb416788a08e5b) (ReplayFast.packedGroup 6 0xac4001830104110ac617c822703aa3b8a13fca490702254413f8708849f0c7c8f484d083ab075417d800303aa0b9417582f9024e018c110837b248d075617c8003030e049c03182b103aa3fe418784051b5e25e44cc824f058e288c156890e880b000c17c81870562049c7fc830f03aa176c5f585e90e2a1c6c35d860317d6018c1298003030e049c0c182a707ce10ac05e90ca87cf383c2d58870861f3e440fa833e85f3061c03183c8830f061c17d8003030e0b942c483d0830f049c195812710c6061a13fce0f0b0e160c42d4187880a061c1c0880d00c6000c4a8827f04120b2c167884312520ab44f5427f80c6000c13f830114922c3438a86ef12a20e0411081eb234e119a0c3c003080a061c17c83e703ab0a9c14d867d20f9061e0018127054e101418381d5030e2af418782d10419101609388630006101418082092181119e51182cf11b110162c48beb0bde1c54377812700c6000c1e88f9103d6101425f82ff1106469c2b48b2c880b0dec279430f80be089a0eac2a7053619f46f681d504f201f43b042f9854e08267c88fe10535049e09382f9061e118409382090006119c20282a7216e0bec14d44b5864a29ca233c4670e66463c7b8832501a629ca233d257227909ae1358aba88bf4364019430f824e0be4187438d858e2a3a187c20900c6049c1298beb0302206448f86ff05a70b4c51142098412049c17cc26900650826104806308be000a112d1d701b50826093806300060e3413482670ab6017c2799249044a16f410480470403144c7af412780c6000c09384cd096a08041109009061e0be419290c923d2178c4ed430f8bc62614197830f061644848648b3f0a59080603184b50006049c23381810ebe13341a582010545119e0938063096a000c26681810a1a119c0c2803288cf178c74f830708ce01847d0832f061e0c2c92f44679c2626142f18149028a119c197804502523d94008829706161274636852c8a1b018c25a8003024e384c26682a701b2143418181488a1b178c0308fa1065e3c7418582910a5912d60018127099a018c25a8221044e402402f850d064a47a42c690c90bc601e47d0852d0e9a0d322c6c1f523f514364c2832f13ee0c3c89044b58006018c093845f888a0f4643b881c854709dc3744207917200842e3834908bd080672986fd040e068c96b412780c6000c151812704020884023832523d20be4864855b09e649242de92210549080603183c9024f018c001838d0442049c100438d80c60f44001838d218110b620784790bca3d8a1e4c1810a210a8e2ad87be824f0a8c093438d85ca438c151c5bd0c8108062ad924913ed049e7c881f505ca09d412082a480c73d54792800304020cac267832525e247a43fe8063231e11842c681270546178c8fd8467003630040e7867117563022135c4691611049e3fe8411071a14f45c4406384020c94978800323d20cac267826b0546178c8fd846700361ba460081ff17560a8c00182010656133c19292f123d21ff48fd91fd085a1ba40ff826b1802006c2f1846700c6049c601800304020cac1e442a390420802135c201064a4bc400191e908221ae441042019eaa3c94286826b1eaa000c1bd8f55080a2614709855b054e0ac415182e5096a0802286cf551e4a09ac2678f550a1a16b4113805f00f2273c5b285571586483a2d6c50d000609ac26792f11eaa16b4431831f23d21afc1f392f1099e47a435f8b65010a2d146e6827f23bd1afe1728f9103fe3f84037829b054e01b22d6c4051c2608042c68123225114362868589a116089a286c00304d63d542868557080a261470982a70b59143626792f10ab60c7c91a838d07cf2af4165899884d709ac1bd8f54871b0b947c881ff117509ae7aa8a3504d50a8e86c92f1044e3df47b588c502fa3a7a135c3d11c2626142678f550006156c2f182a324664624135838d0402405417287070a1a3daa1c6c3e7246236942be42a380063d542ad85e307a20a8c14f82008547000c7aa838d0ab60f447098985099e0f9c151848503061622151c38d00063d5426783d10ab60f9c3cf812b1c26261497884b501b228dc2c48185027623149418dcd054512d67aa84cf07ce12d4158438d87a2384c4c284cf1eaa000c1c685e30da20f9c35f82fb24624a0c286829a8da3384c267820104ea44a42e48dc502451afe01a85ad9eaa133c1f38589030e37922c4c307096b38645a643e78bc609d417291290e0e1724286849b0aed0f4600183c9854e00d21c6c55b1ea909fe15388068403133c2ad898517d216442c99015040215f2130cbff1c5a2092001c3c9000609fc13082f907a1098600183e7079209fc00183d125e242ac130858884ff000c1e8800304fe12d45f58a5d0b5a0e3453088630b9a29642c3870904a6088452d81eb03f516b6001827f079212d43688a5d05562fac2f787150e361c4c37786031b72296c53089e5230a39142c28253045e057c7ad85a904420b8404a83c303d61a142b580710f2a0e143cb44b584fe000c1f3c3c907630604481427f80060f2413f90ab07a109fe001827f12050cfe18f923c84ff000c5308beb1d2a1c4c6dc800304fe0f2419f84cf25e23d5454f83b110c60c7c91e82d521ae29621d8cb51067e173474a838d0ab60f9c56182cd09690cfe4eb82cd132109fe1e4800304fe))) (q (q (ReplayFast.packedGroup 6 0x1e54951855903be0bf4969891c8203144427081bb06e6040426a872305ee15643af4101a6060dcc2d785110ca61dd408082b903aa05b4016879482db13845318fbf07cd0406040808305d204443a782bf020246540b685c70b2e12cc2ce83490d810ae61b985af0eea144432984e103761e7c3ca80571c36052430e80bd0f42160437e825301ee0c1c16a8125057236fc1c989010042262c2d6863719611e862cb87a10af11e7e27081bb0ab21d7c1b985af0a221dd43cf807700ae2e7c5a2861d0b2e1e860ff80208f3f13842ac85ef0e260dcc2d787750a22194c0fe8581254600cc3cf91891bbd1e7e27081bb0f3e040c6598ce303ba34ca3cfc4e10376240486d894d123a1e7c23d81ab19651e7e49b81bf0f4244ca3bac5110b5e0dcc27082a90e9e1dd42ac879500ae386c0a48797822a03623cac8c503f91dd60dd875f835632c23a7cb4305d20c1a3a6c9ef10d91c8e2e2923b09ba136c91e4707872a3e1237ec5ef0e2a1c6c35d860321de21ec16689c084b320942388a0483fb15e42bb81fd04b119be25c8e8b25d1194e1ca90391dde04644ac866e86cf0b341b34113872a40e408988c50d39044e1ca8113094116be09c81a90ca616bc7e04653a1a2194a10dc2970b1e086c2be857907be487237cc01f03711ba68e18f088dcb212453c43cb879648f233ec67d13b11b460dd8138853b2ea4193829c8d2f358427e8cd0879707fc38e429d88220a721b9c93f0d2e0f2c1b946bf859e229a34bc3cb14511a3e4de898f136622344dc467d859a264a1e5c3cb085717348a443cb8796288c16788d90797302421582cf1d2a1c5436f90c1079619c60d484ea8cdb160493f442b9d2a1c5436f8893085621a21cbc395062a1a542e183968cc307e47a98b6b00b23c2232bc41120723da42c091e08ca73724320c5d314c118ee26a91fc88d711ac16691a08bb723541678a1e8b1b16348af42d192fe0b444484219843222522d6c4dd0ce1162600e8a9c85471364151439389b60e4a2bfc321105915b61b4884c8a9701e4017454381263b5a28fc81905fd13461bd8a2c88ab403c31d43978cda19821c6c0790afd04963a7812484cb01148c5422190f23dea0bdc1eb1b9504e6268817b02b604e42a1854b04420dbc32b422182f604e42a184d102b64bbc4584139800613440bd815b027208841b786530aa23a8a110c003027213440bd815b25de086208ecf09023a0b020bdc39704ca088409c8455071a25940d78b3309863ff46e486dd0ba61b9453092e31f2207ac0bd856c88ab08840018b24872f08841b9813884cb04e4163822109a209941b78a8e84cb088409c826525de13421b9c2cf11bd099616782c71169088609c822104ca3a5438a82c706d71b7c215892884cb088409c800312810886132813909a2000c1b7822106d617348a48e950e2a1b7c215895e86d72b5474a87131b721c6c3018b1f16424614519895b094a2ac4156909d163a1154482422189a209941b7813906e63a5438a86df04420daa1b9c00315aa000c1b78b1f16420dcc89389e486e73a543898db90e2a1bbc2e68b1f16423e1c2c2856b05aa372c1c1868f161d0dbe840851f21b2010c1488f0916d6171476f81151ed90dae577913b1299099609c82650b12303214bc31516d60e72132c003059e2352110c6df0df1086616382cf115904e65148003121a16b474a87150dbe176c4ff84d10b5a190474a871b0c06000c1b58ff90442094c133830105f60a4414b81390b0216ac512413985f60c14180826716ce04e410c85791f7a099209cd13d028a05240588edf06ee04e42bb42978b9a289434b896d0b02161c4ef89d1147e2d9c51082d703a6135406f8dc106e634f2148c1f90d2a0b0493a83df101508867fc90d91d2a1c6c30190810442089c0f981f71b5619f451282910b02212c80890db13e2242c25286bf093a11540df42919b56242c35f84f509aa47ec2f18f3106de17241cb8291052e021c0be83068d7f3f842ac81df054e3b8a33ed2af144a1a5c2c0858706df288406f84d50a5a4b542928f311be60dbc88a436b8c823a5438a85cd00060f2c1b5867d140a0a9c0c190cf0852118405e810486d73a5438a86df206a1aec34b858116ce1afc74c836a8d7f0884957836a8d2f36fc4ef82d713a10dae5028a2106d6135496a8a108cfb28145f688248c833a5438a8c150dbe176e33a8a228797420412981f91d2a1c6c30185cd144a1c241e58587144116b60018a1e8b1b0b3416788888b133a5428687148ad3161c80844d1800613442b482cd121915a62b48543238115a647c8551138d145e0d789868a1b06bc93744d189a242d44e244d1800644e40018e950e2a1b7c1f3442b835e13aa202c5eb059a27821f3c1ab09d50d2e47282cf14610be6258909a85630b344dd427f88da40fa127c4cd064a093c600834a849f2ea420891fc83ab1e8c1668696830f3d944ca4127a0223d5c2c0927a80c70b3c46b4003824e218c093832b00060bec158400380c60ac412981d517d609fc03182b105f2094c0ea8beb0bde1c5438d86bb0c060c04001848107ce10ac70a8beb195e0a0c2688a148007049c00182b117d6018c0c381d505f2094c12785ef0e36180c38a86bb080a13441f382c720663a84419424f9d96093a268ca230a2e279451c440595160c3e1638a2485f3) (ReplayFast.packedGroup 6 0x2ce2162d18b058916be3cd8ea48b5b018402f81b30105163e8e789148af717246fa80b71ec91246864897a85733fd415c445188a237ea02ec70100b90e461c18490866f09641c8883100ae163c2bd8931066e0b1c372433788c20e4441880e700ae3a543898db90e361bac2f2841704ea1fe435c84bf07020cdc4a8457b81ce3a5438a86df035e0b1c1668ffd09ca1b948d192e320a220421c8c2590af60e422c7c81b08e225322bdc5d3050e003449881a90af619dc38f82cf059a0b1c2f5880d23461b94855815a8af709bc14282c7017a1b94167902d10190e46143800d12620e442bac3290271080e101812322b50f661ec859c8a7b0cb4001452b9b560de421943cd99860f34665452381ce36fa151c1f505450ece19183b309c5145e7f09219057913b61928a3c89cf0c8c27690ae89c749240104131836604c2133c32708fa10446fa826688df17943fd446b872a47ba22ac27924b110be26783511ea910860c0858c84c7105c1314405899e2d12131c4cf04c50fde267903886a306541a84373894a045c0df4353864647a2171c39b0202020a14fcdc52495082610485e3053d051619381448363288c0d782e2835b06b428b88fc835b06b40d889128693171c13b8279086627cc06b42e3944606c447d42db9c6a0e8a169c47713e50b2616c82db0dd90b0e2379032853b22744f482cf11650a461488989059227a2148c2cd0cbd098e1ca826284e72e6459a42679fba2e6a130c411171108fe7b483950201086e8d4826083fb1e8c2ba8a20838b23142bc419da1c2288a0b6c3470aea426c20b8361211e148a0b1c1f52141051606a870d229a0c742e184151b56086c5f24131854609dc0ce8aec824b23140e44113822a0b0a080cbbb0aed029638385c30ca5020e08b845480af216457a400d927e0dcc2d7800d00ae016c09887150dbe02940be8185064e0c842108083060a1db41fc81f30352021c2738799071e12fc1ec857681071b7c33a83730b5e003402b805b1446299c0418147060a1db41fc81a9032e0b1c7e18021022a2a6a041c0bd01a6020c01040a58b5e0dcc006805702621c5436f92f91fd628bc05e80d3064e0c8433a8021010607dc02c80368107288c27281af058e06a437181f5125d015e1b98057030a060c00685af064e00da02bc3730b5e00347f584e100ae0c9c207816d01060a74190918b07962d7c17382e9014a2ecc5a2866f1e8a115c9808142814b16f476f823f1a71020e2d7800d06e605b409887150dbe015c19384e1081e3fac27184bf010617845af826320460e541db858f02260514218816908b1020e1938e2d0cc646ac069803700ea04a470d405786e616bc0068feb00ae020c0c083210795020e00683730b5e1384080852b014a052404184d5064e1d54798857d22e6373409285bf05c5049626a80df04c5020e1b985af014a050c0a4800d020204c438a86df09c2179c19387552076098c34e8083249502962d78101001a0dcc7f584e101aa034c76f80a5064e10bc092839506a6098a092cedf038a044e09481451c361d545d840a58b5e0404295800d06e63fac06980211dbe10bc2f381310e26098c7ee8395160a247c2c090db037e0b343474057801a0dcc7f585af09c20b5402b80a50226060414e82e909aa1e5470d81250af216046df867d128628a41378fef059a208a089c0a500ae0b5400683731fd616bc5658e4b1582058c39081fd0226247c8249227037d058e0a1816324960c9c241843283fb461c02b846b03f9029600683731fd6179c052818105ce08fc0a18f45022a2dda11fc0d31dbe2d140ff82b71b5618e2052c2d500ae461c23585e91002029202bd187001a0dcc7f585af01aa0c9c89e814302c6015c11f8267030204545b9879484cf0dcc2d7800d01aa058c0a1913d05e614f423083b7102a07f211fc3730b5e003406a81431e8a0c9c11f8181022a0b9c5b98b44847f0dcc2d7800d01aa050c7a28163227a461c179853d04a211841db857b03fb454416940a58e2619e4052882713a6284c13989e2814b0b34163899c801b0dcc2d7800d03060294182900b09c21db41fc8e050df207560cb802082633a5432085ea801b16bc052837300b605140fe800d0b7a170c1b985af014a28bc02d8145016201142708349060e094c133829105721b8c11f81f50222075409883e787ee211215cc6f91c610a4627083730b5e029402d8349060e05140228291057100361b985af014a016c0a2800d03fb3d148e2400d86e616bc0528a2f00b60514058804509c2003408881d500ca0d24183825304ce04c41fb831b139a2112032c29116c500361b985af014a016c51781450162011410583a70256138415c80d901d607f43a68349060e099c006806525aa15646448b951a7a0544045872500a50196933806521da4772098c13123b6279487b41fd83fa28ba1a4c3010eda43141fc42b986e616bc052805b145e0514058804509c207543a6834905720c1c13482670d4e04a4019816906d2426a1a4c6e5058e09620eaca2f03aa07f60fe837b0ab90ae6180876d07f207dc0dc41fd81ee03e46aa41d5945e016c92040a5814a05b61b9818102030b4c08087151d2a10144e2410189c21b7c0d58ffc814b0dcc2d784e10a2204040c1900b014a136c26e82fd247902960c182a9030a05f40dd80a503fa)) (q (ReplayFast.packedGroup 6 0x22403c8379004a0e9c1d48cc5061a4afc1e7832f090e31ac218814d179220fc1ce863d199e01c41e287ea804b0de40508cbd012e2e2c0518cc70136330c1e0804d0112073465480250c2a1adc43083f1199e169c1238ccc839b014c026807900ea01cc4d18379089a111c8f98311054238c42e484ef1df60cc4980857f0972047c37d418f811201d482f804f10a20ada0aec5a7156d026e029844b1346014e665809b1986025c5c58053014f027c63d405382ba00ec01580a3198e0f0c026808900f2054c0298543039a1864356865d07de0e9c1d480a1198a32f42d38ccd06f6063a029c15d0146331c1e1804d014232f4117822b198232e405386b10d5e1a443068053198a4a242208c1680a7022403b8573078a009465481971ea20e2c10582bb069e014a1e2c3a7061a2d6a053c04d0146331c04483ef262e0e9c1d48ccd014e33120aecccf092a00ec01580a3198e0f0c0268089046202d435686db02ba305a0eac4f123dd029e5ad85990a1238d204dcccb0892029c662831303aa2e2c04d8cbd046208ac6678cb9076e2d6a0eacccb0146331c1e181d50c2a1adc1e2849483ab332c22480a7198a0c4c03980a1013e32f463d82310456333c65c8b5b0ae60e9c704802520be32a45e48bc503a90d3e0978c6a814f028c66383c3014e1abc306834f092b028465e434f8146331c118822b199e32e404b8b8b075200946548197013e0d3c2948c7a869f01e4039830b06d200841a78e010a2a475a053c04d0146331c04483ef07522e2c04d8cbd0462029a224c35d07e7025c5c543c5809a028c66380b5262e333c666850b173d0d760518cc719960f0c026808900f200ec60b802702ba1b6c31086ad0dae0fbc1d383a9198a117424384ab086a10e417acf3b1991029e98b8ccf014e3332026c0a3198e01e41ab804d19920d641ae8cc3199a028404b809f0616029c65e8b8b18f60d3466785a5086a08c417a8ccb02a617cc1adc027182d0bd60518cc7009a33240508cbd06b2330c1ae8ccd014e333c11883c506ae01e4185834d086a027c63d8097171600ec2d2808900ea305c01380f1029e0fcc24a8e5d07520ade5e48703198901361ab80a3198e01e403982f5009a33340508097013e0c2c79d90a3197a2e2c63d834f086a112466585a702a6305c01385f3045e08c41158cc1199e32e428a851b056e47f41ad45f38146331c1e1803b01120fcc87f83a70752121c22e8cc486b708bc7258cc0809b0bd40538357199e0d6c6658c17004e05740264495826a3abc77a404d8146331c1e280890142025c04f8cbd171631ec118803b1cea01321add0a305eb0d5c0518cc70112330c0508097013e00ac1e0835b197a2e2c63d8ccd007601343068247199e08c424a4247814232f401580a3198e0f0404f8c7b012e2e2c01d804d0c1622f4660868b0cb618342f982f51996091c6628851090e423a123c0a1197a027c63d8097171600ec45e8cc10112091c65c822b092b194c30c42f5813e31ec0a982f4848f15cc12384950a0640622f9c0a3198e01e41d383a9198a063e1868b5b073e0cc465c855f09e2063c654404d8be60e9c1d48cc5061a01341978431179117ce82f8bc901f2382a17ac0971716027c63d80a1197a022417a8cc5061a00d407580f9179204d4392804d8be601342788ca885eb0bd404b8b8b0146331c1d4809f18f6028465e808920c632a401290550c211c0e095812f18d602c48384653829e305a2f9c33126020e9c294d05f179108461088db08a4b007400f85971f7a15dc1bb8653255e117482b440380b61e441f485f287c7105c80143d9814a06021d9c1b317c50e3e292852907c642f2061c43d018618c40fd8828830b06142788185065228d20c2c38f009201cc03f8184871f0c8c271838f145e02c4461438f87663f1a0c2d1dd0652100a092c05b25e21c0c19683b3024a490c182818502fa1db40f98087071e1e641ec8f6a8e074bc43818a2f118602c427886e303ee2ee2381c30509e20fe2092c32925e2133c02d8323065a0ecc9218305030a05f43b6866f024a4a2c8d243b383060eca1c9d2331495015602a92dd1f1109967a981f907260994160470183f249d434a83df0dfb2e7c6ef8a4a8d83215c28e469d83f2101233ec5590a6a3562337c75b11890f3e24c929c873b04cc01180ad007a00ac1e7823100e2186431e860d0216013c24383a70739158624384b28a2f06ac0c044a7825e2e52180c101093906ae0d5867d06021c5c7c881ff20a206d2180cf9103fe0c0482881b5027106ae1808f9103fe09d433e851720a20b942ac81bb027206ac15280e70b7e16f42e585e5047e17ac2598715196a1b7c5bf89051f16129a0d5d05103550c067c881ff04ea19f428b923b20a20b9434e86c1060219bc97184b30ac21bf40da8f55067e156a37ec5350ab206ec66c8ce7196a077459d46c185ca3e440ff82750cfa145c82e469d85ca0a6a347c2e504130a9c104467da25209d426a85e30b9202e47c881ff24764cc233bc15b1b7d19be4438c648cc70c8c001401980322dc445c4661a5063dac22e92d08437086c3d14563899e07e45ba918b0cc114ce26790ab03f2158c14c92ee8a4306a409c42c98a6643e42c385a90a420b248bd465f8aa22f0a329cfbd255e1c0a320c15b13c918760d980208b872af446e405780ae) (ReplayFast.packedGroup 6 0xae0b7812f0062331401583bf198e03cc0b8402b825e05bc0158dd7009a02445c5402b825e05bc07981051baa03cc5e48ccb0056333c005804f1982029c1ad809d15022d5c0b48c6b025a305c0978cc902de00940268b8b031e023466140a78126375c663409d809e33040a88031198a01040128e4c805700ac5c58dd7009900ae097816f0122013c660823d025e332c0b780f300160234661802b013a331c1eb83b906ea0ff204ec1510062331402080250016024c5da8e5d0d6e025e095810b00bd02361b48b58809f375c0978cc9198e002c665804d1716010c7838ccf02de02440468cc3006233141848097199a0dec02740978b423e7c34886b1118d023600580431e0e333c0b583e1011a021c1148243197a02d42d286b50daa162c18583691e010246079835716b1013e026804e811b00c4005808d02d63ec43a9404f84b62e2a026c0f3179204d4013404b81fe3c82018c00b00620de4019403181e6013c5c5804b076e0da4018404b809e2e2c00590530122332c6648cc3086e0f340798bc9009631ac056804f171604ac02683b701362aa40ac837b090e33348e58b4f0a4e2c02048c04f17160edc1ee804b009e2e2c079800b009a017c7d481428097013c5c5804b19960f7424c901680970244663804f171633240798bc9004a027404b813b18f6054c04981730c8e18bc0254097809e025c5c5409d809e2e2c0958097876e422a048c04f17160ed4048812b21150246053849b0016013c5c58097012247fc04e40918016013c5c58e6b013a029c005804f1716025c66583b507a6012409d811718f6054c186839f0abe08a492b8021041607cc0c58b67197207bc8e38090814f013c5c583d3202d025e1da849902d20f3c1d5801d09b604a40308e8b1eb1023e18983db1be6380404790b91056048a047c31307b638047c18df30092006c05c80b708b22db483d404f81e608ac0798bc9026e009a025c841182d009e0798bc9004e02ac60b402780164c3c0134031861a419c22e4027804e3324018809b01e62f2401180251986013c1d3804b019a188c31486170d86023c665843708e9023e18680f317920f3c95f8c6b090e20fc3098c7b02ae014a025ccc3004e33240e68cc700620c3402783a708460cbc1bd8ccd01e6012c04785a10b4e333c65e91cb033e383417c817f02922332047ccc719860f0404d808f01e62f24011802507ea1ac477586ae809f331c66183c10136023c0798bc9004603c2018c00b261a03cc5e48023198e33141d4808f009e185435b83bf07dd009e2308cc7011e03cc5e4802506f200c463d8c17012e330c0138cc5061a053c0118eff01da0e9c83240278782009c047802300760ea4184804f1702183c30586270c5e004c34580cb1dea09c41c4843f0886132c2dd4097806231ec60b814f198e03cc5e48025012e029c66283a91dfd025e04780f31792008c01283710896332c60b8097015618b43068625009e03341d384231dcd029e1b28df2812f03cc5e48025086a4b9c60b404d814e03cc7b8800b076e01346638cc9012e332c1e1823108ba115a118cccb086a03cc5e48025090e08c204bc00b076e0184186833500be01240798025079e4afc3988c6b02861a9c85581f31972025c0c186e5106d01361db804c814f0edc01283791efa11e41ff80a681370d5c04d42318c02305a048c025048a024465e422b861a0dd46e94171820a3752048c09102e1042e1d383b702160fba0c7c14f0c9a10ec007864282ef21b451340f381e60dd404d417586d2330a0aec369013503ce334812f1992331c04d8357004a31ec04983691986305c21d83c1029e03cc007c68d0c560ce400780e2825f0de404d40a7907a331a04dc00b006501361e98400804b03ac017800b87e6002c665809f18f6028c66383c3009a022405383ef0d66192411a815d1792027c63d802500ea04ac097809a82bb028c663800b1996027c63d83c3009a02240118135014e03c6457804e814f00940518cc700f20e9c1d490151989009600580250b8e121c24f83f3004a029c09580b700ea04845aa8cc10016332c0af8089013e31ec0ba813502ee2f240758634814f029c0518cc70016332c1e1808902a6305c0c784ab0da61b5c317864b1dea05cc5e480f102ba33220c7c00b199601e421a844108720bd466141758016332c0a980a3198e00ec1e1804d0112190c32586cf0d6e12b41f785f10752333c7d08cc50ae62a041ae86db0056330a0aec37901f200d2005c9a30016028404f83068017028c663800b0782330c8518174801710d40ae8cc90896305c3448cc3004a1704026808900f201dc050809f06f232f463d814f001608c4667824712dd05760ae846102eb00942e085c700e6116c185918b23d2392a0aec0a702de0284183410b877e331204bc2b300a70bf46604025804a330c0508cbd00a601340518cc700f20c2c1b4834d08a205746664025812e2e2c04f8c7b00a6028c6638089004a0e9c1d48cc5061a4afc1e7848718d604bc0a68175021602bc60b41758c2e190c0ba40258146331c1e0809f18f600946648053009a222c35886af0d221a7c306818f000a0ce40e6c43b182d063e04b8b8b013e31ec82f8bc9011201d4027818f025604bc243809b8b3e31aa012c09f18f6028465e8097171600ec0518cc70136330c1e0802b00a6)))) (q (q (q (ReplayFast.packedGroup 6 0x40635d8a2701ce01843828f7924a227c40bb8259017a0a9c0c18100826f289c0738e950e2a289409780611ef211840bb83e30f4504be10580cb01fe039c3c087831452023451084d50cae04ba046c0e71d2a1c6c30184c11d1e0b24066858703ba0232097c41109c21fbc096c1b9027104a651380cb0a21049e4008a268127157c049410d899e0a640cb81b708d5042e19184e281e32a2c06380f113bd03fe5468a8b018e277c07a80f1150903d600680c7951a43040638a8b13be03cc49480f522d60cac05e90dd150903d6063892901e603d441a80e713be29f4936871501fe143454240ff865603ca07ac2a7229a0354076c183053e050a063c9df01e6018407680f501fe031406388351156060c54781010e5e29f2080c47b020903fe07a80e701e60dec5ec40f580c2039c07a89de81db018407389df01da03d615388350dca2d242f740ed81ce2a2c05e80ff01da03d207fc06114fa266420440f581ce0a1c3d487ab15122a3c3208e950b0a1c6c86d8dbf0c0625a2076c0bd1516277c07980f50aea2a1407685b281eb179405e8a8b13be03cc3d681a90b662a1401284cf15f6155c1a880d901b62b1423d91df0e4e3d8c13b82e323d103ce07f806101ea29b454692291516153c2f787150d76040452189df059e22ac288818500060b0c41a82a701e504064ef8287151a2a2c07a80f181e224a207fcf8d218203d40c28a77151a29b4494855501fe040454385cf0bd21c6c3018a8f0ad22a2a080ca8d14da24a42aa80ff0bde430438d8603151a03d40808a6d125215543d68511030a2a2c53b8a8f1466093c5444101951a24a407a89df01e22a2a07fca8d14da11cc234883514fa38b486040f5951a2a14536854913be2a3c74a836b0e2903c60788a87148632b438a86bb059a266c07a8a6d099a1c6c30186a50aa2430c0c28a77151e049c5198a8881eb0cac488806114fa266470a40f394ee29b41fd84f1252903c6546800d150a2a2c5468a43038213d42e98bdb013a06a428740ed835e24a2066c5870a6e45ea065c1ab001902ee2088f72816f070453240b598e2129c64440ad83e20f9a053cf450445027638b80028137133c18a81b325e60e6c010409983e20b9c16040978bca38b4207847722d60d2406986750c72288a049ca2302b64522048c0b1027a035a046c5cf14aa1402030c06115d62bcc027800c80c32bcc4a680610aa22bc2030d153135a2bcc030800303662b340278a4f140a2bd42e987cb0bd60b1c38d871314f20b3c3018db9118242ac5778af10b0a40447c38aa305aa0cfa030d153135a28140c290d2809f2bcc8a989ad009e41448fb404f95de039c14387c70f922bc457a8e950c82161438d90db0a46180c0af822f0b520f0c04a80710d0a114c170404b86360f2a012c02506d20de477884f2804b001c24b804b08f60da40128ff720121dc402787271a6d013e3a2923b0b8e170422d402589de0c7c02580250ec2187403081970af211ec016836908ae065c04684af12ce013a046c1970332013c1e48ba11c2101860128761032e13bc00384971726012c0168329063e009430e80610ec2065c0cc82bd011a37ac07b814907a1023601287610332065c15e8007063e012c30e84ef06d211ec24b8291032e16040e5859524660c1c0c18457094a257486d858c809f0f241e8404b804a00bc0398f5f0a3a028c03c807500ee3f1c7068ee3000e125c1b4832b063e1d841bc819701b22e7c202848b00962cac0ad804f021a18c45f381230c622fd45e78bd3178e2f2c5de814d04ad012e0178b9f00ea01cc771802705523e4491a812902820f42015cb2b0c620e045eb402586d20de4277832b06520dd40038497004a00bc7068b9f00562cac1c0804a809f0cdc025c1e3165100ae277802f173e001c8f182a9004d00961bc836908360054003802d1a6e426c27f85c1004a03dc07a80b1019e1a0c02585950056009e013800a805700ac595404b82020f7480a84b124e2021c0f98a4a80571294015815b157e2174969898c8057056c18382d520922cb2012c36906f213fc2e585c12136129420d802d01d60dd400e800701760f3c080802b1bd60094595815b0bd61c4c6dc8b29172e2cb2012c01d083613fc2e080bb079e165459e8041245605a42e580a9003606a421a802500be3a9c10e84bd0d0e12e417b83bd0096056c2c7853b0c9d012e5bd8053009636146748c5b1b4208e40c6404b8126013c34b8c1919ae338c5fe8cbe804b165459e802502b617ac5bd871b0cb2012c029ccdd1b3a13f46bd404b967a010414a80930096013c5c681e707522512027c23b09fa47e4623404b9b0a33a45fa8c5b00962e92012c5950d9a00946538d8519d22fd462d8d9d174a0f1c025c309038500ae00e83692136106c1bc84ff0b8202ec1e7837506ae432c04c802a8063337c27d8d7c8057165421a800b004e2cac0ad8d551a9e352c7e28d43172a07f41678f38804f4a44553402597ba258a005c15d198600ac63d800b182e0094220843b1996332407f8ddd02563b8c0158c7b1716012c0134025998600c46628c17004a026c944404d85764882012c0f3179200ac63d80250d2637f496f80528057375c0268b8b04b605d41ab8dd7009a2e2c0158cc70126054c0188cc5004a002c1848379199210dc28c86930d221924358809702e5) (ReplayFast.packedGroup 6 0x9e40778ff9004209d41908139053903be07085c52606038413b8279096a06e2070cb5f081e1ff426784dd0bca03841528ed90481038617b8008802b03bc00d801501f6038406e40fb81de03ec20d9003002a037419381390bca144c14e40fb81de005457040ef806a005600e8015003628f40778333038e03ec0e441c7883609e400d81c681df03bc0e584ef23c5072e00d81b901df11ec15380ee8393106c13c83330d7216220e3c681243503be13c846f003a006c00a8a3d0bca13fc2d883e11e2e486c1a380ee83870d4c277806e83831cfc3db416382c606020aec31f23d20d1c2ab84cd02ba22e20d3c1651bdd067e21a8204831f36d4887843282ef3c2415f413381ba3b8c334924281db03b4099894f02ee063c0d38003059a08340d984630ef2067c0e080cf0ec1070607681770266253c0c781a700060b3410682c71332067c0c184630ef212f418f861c834f0614166820c831f03b40bb82cf157904ce0768bd1098605dc4bc85cd13aa2f32076c19f01da00340998b1f031e069c06a86f303061c3456a8143161e041c5928905051e2c820d3c0ed001a176c099c1c10032067c076813304de11a42e8846102b614f40d482cf058e17ac07f87150ce60a1405e81a7065622da0d3c1811c563f9c0d341c181da00340cf846100322bfc3e782cd059e26cc46681a71c5506de16882cd10f904ce0998da6834f1054209861d0a7903b60cf8461054e069c34790c101da38aa0d3c19f01aa43041728209033f01b40cf91bb0656463a0cfc85302b610ac4a1418fa2aa2ac2099ca5f001a0cac52b40af899e15e42028b9f0725011621a8c551aaa01145f880731d050116143804518f23e0431986550c5a183405780491b1e010c5d180471a0e355409980230f8a3ab46cb91e50526338c2fd8cef061213d46ed8d7e831b039c2f5418785ae26c20bac1f51f2105ce2e9865e82e318dc108416f8abe190209ec27b027905b60d5912c82bb13644954159854e19aa0abc5910391054e26a8b9082a311942044083810648120a6d00f030d050626a8570827b13640d3412f83561112093c2a71aa904968558ab08203039c74a409b8032024e16380fe811b13147134019944a00640498a208033289c00c871b0b9e427a00cca27011a27440498a21003203fc4858607145100665138093144214dc046800d143e27442e986eb0032288c09b8b412156160448581c11192177438985b70cf20a3416a82650e01024e00c8a23144e02340068a1f099e274409b87851216154465687131b72024c93f80978a660c542b1809b2395024e51480ff001a287c09b89d11ffe29342c084a516ce430409280df01061982046ca270032288c09b905101fe025c5108a29024e287c04682cb0126224a04bc0e7026e13d42e780970202287a00cca270032287c2af813702b61414514401980320a1c2af87810f06242c513815b025e0aac7c881eb145216144f28dbf21b63a5412e825502be1c5438d82e10dde180c342856b038e16a2097c019025e289c0938136825f289c510890b0a76006409b85cf03f644dc08040199216157c513815b027a287c4e88bd5195a288438d86030032155c4f88141144e27442e98137027a287c0c290c117aa288426680190aae32b43898db90f0a28a40978585230a17d48c582d510ea0af40df81f517f100664e88a27195a1c6c301813d143e157c0ad801906560cb44f8814193fe28cc5144019827a287c51389d117aa28842668137249232b438a86bb0f0a0dfc48885e10f46464400c8067064606148c590c080330064197413d801a289a09dc2ef21c904de5138129826e242c4c08a1f145217348a08a230252287a09bc1370792238209bc8e11452173409b89ff06520cb451289f1043643c438a85110d760f648c84137945217341d381412506160409b89f1043615945124137874e04f40a092832396000c27884cf14520cac030922f02761fe409b41419d4a000a09ec1d5000504ee0d4898113a2242c0da8ea5032a1cbc5088a3b1442070429f820f03c904be0978a24826f1cbc508412f945217344f8890b0aaa17ac3898db90e36180c4e884d7003a007c19189ff14664044511858116820ddc29280ff143217845a98a4c824f03fc85f80e714523a543898db90e36180c2668a250f0a06144ff81271446461451989f10aae14748f18372824f061400181b301ce28a474a87131b721e1409380830022129431d903d0b024832093c0e714523a543898db90e2a1b1c07f87851432049c81e90490b020abc1c88f6a824f000c0d985e3099a12940df8afb040d040607f85eb0e2636e438d8603144a082c3c287810f06288451490e721ae161c252815f05b21c248bb86ed055a288c04e81b30596224c0c2808313fe06fc51f8afb0ec1025e0938a208127024c4c0851706cd024e0738e950e2636e438a86bb0b9a1e148a48a2309aa04dc50c8093012e28448be85810b2e2d9c8fd4097881e0c8431d409380c23a840bb87a304b20a9c1bd816c811b289c07387810f06289451485cd1d2a024c38a8a230dbe1b1c0658129025e03fc10582cb011a224c5108097026e040450c412f944e28442e880931446289c0738a110ba217ac3898db9144a291403080cb025203fc514812f143206fc206848f0bed025e51380e70f0a025c4f8852106a9)) (q (ReplayFast.packedGroup 6 0x3cac425825f1476352c33389a300d2355a04bc96101f6025c687802f01462e7c40b8d4e812f03ec01780a3173e01060208d110b4e3542020c5a10b46342a01fc0eb04b603e45ca8fc520da2f6201ec5951d6a094434e8aca807707e44a940398fce1fa401c803d0fd217343c987e90b9a174c3d282c70fd2173c3f085cd0ba200e407385ef007e010404b827502b200ec39a87f708e226943e640978fd217343dc40418fd217340d587b8807f1fa43d381ab01d900f67fd874a80771d7440281af01c100e638a86ef007200ec3f487f30ffe032c01e403b8e2a1a943c68767008200ec167873d030a0ebc3e1403d861e1eca01cc0f50fd200343ee81010e2a04a43898db90d4a00e401e8581007e288c3b58793030e1dbc2b1853325e61ddc30e80d7063e1dca01fc03d007e040438a8129058e025c07f90ab0fc9025e39d87390072025a069c1f90ac602ba01ec1010e2a04a433f813f007900fe3f4871502521c6c37584bf099e13343ce815b0fc2034c2ee8750807b00f401f8a230ed61e4c5a08f490edd04fe16387e5168203fa094c6ef008200fc2b587ec82031c5408086ef007e01042b58769059a1e4a080c101226a1d92080c763059a1fa400687150f0e1dac3a184cf0d8e19943f4803d008205cc0948581035215dc001853d072a1dec7a3877c81eb1c5437781011e9605040808019058e03d43f441018e2a04fc0808019012605060d587e482031b1c3f48039007a010401f81fb02021f843c982c7059a1ee43b482751f220b940fa86b91b561f341678f470e8240843ec413f8f0e0b1c3d781ab0fe204043fb4129807600fc10a41018fd2010401f8f4f020103867fe8f7f1e95035e020803b0759034e2c385831009009e9558026816f2dac0fc86e88167082c166812880fb392c1834047808e012403e807f16f1015602a81b8814f115c5b784588123029c183405f802a38b401a401591360054026805f001a02448b580d7016602c40708f6d05390246048840f08ee10cc069831d064e038402a80b714e90386026805f001a0cac00a86cd0b2a0aa433e4091881e11dc2198015064e01345d488f305a60384048854b24e103864798b8716ce49c409f405f863a005423b8327009a103c070805f0866034c05b814105a607dc5b3857d07be377c09fceb5029204fc2a2405f81c20cac00a847700be3dec11080d7031e02cc7b6821880bf038418e8477064e103c02f81f9052e1c742de82e91ec5017e19580e1063a0c9c0a1805f0271050e47182cb152d03868b5801501c203ee134802e81c30cac0708b2281230c7400a832712361a1c048814881c3038418e8477064e103c07d8143201229d20a1cdf5027103ee195801501c2170407d814303d62f820a1c143058e289451581fb14450526754822682872a4454a81fb152503ee069831d002a48ec169804303ea03ea070c32b064e00540708b2281f7024411140e19c0e04e2068cd8f17460ea46cb4055803e137402a40b7802e011c03e8ba902a603ba00ac015063a0c9c8b580d1028202dc23e8021008e03ba05bc015063a38b419381f716ce15f4077839904ce178437e405f8372066c02ac1f701dd0056716832700aa04e414e8477064e015409c8015063a0cac207804d23261c748c581eb03ea400c0ed8b2b1646165436685350ab2444467480b712e1015600a831d06560154862871c80ab38b4026832b00aa0a72021c021231649da00ace2d08ee0c9c02683691102017c0218acb0029010e02f916b0656403418e8e2d064e010c51e405fa2d611dc1b48881063a0cac2078e2d064e034415c85c103723fd40cb802d2116115c398805f0486088a02fc04d05e6021c79689e680ab003410c404383ea2e6a00ace4b1f1e017c7d8821e80130054004804300aa17942078bde809b005400480430bca103c6fa8ff51c0a4cc200ac04d0ada005402680091dba4b1c5724015809a11e42078327002a10ca026c03522d60154026800900861ff426f803508ee0c9c2f2840f0c7e0b4c7ee8f9101c223cc94f870f0dea12bc57e40e1881e179402a804d0012010c3fe84df006a18fc1698fdd1f22068449e8477064e0b6c152845b17060bb491683430d41013644d8034808b179422a804d054900567fc80430bca103c218845b17060c2c909840f0ffa294c39080148013010c3fe80450012134c20786810bca09042a64045808613bc3fe40098bca010c20786810011010e13c8277008a010c010830b063a213480e404584ee09e4070802100aa09d402286f924d50386022805504ea09dc13c814301c24b1c07d8feb01ae45aa07dcba900f610b2022c0fb01c209e413b827500aa12d4195926b00f61d1c5d484f1008a3fac21687330381050e8d7832d1fea49aa07dc27704ea015493580fb065a0c847fa91e881f709dc13c8f6504ea17142f280e1086205243bf846100aa49ac0d480fb096a1d1c39b9009058e094c3dd87b70f621bfc3da40fb84ea0a7413a80e70432371c42140e181c247a4182900881c30bf41828277060609d402a832509220a6a02ac0e104ee09e47b280e10b8a09dc13c80550bca103c2be8047004210c4185845a81df15e43fa857c80ab038413c82770b8a103c0778ff900423d9418585770afa07cc07d8055105e071c0a181a71231071e13c827507aa3dd207dc0e104ee) (ReplayFast.packedGroup 6 0x2040998307245604840c1802e803b00740d29283173e00ca00ec02d017600742678f650601007601680bb099e014424e8f55093e15ec00d80fb022e384c00e92f10062179c1448de702c201f401b4031805a02ec028849d099e10bc1cc8bb305360bac2ce803101ce0002028cf55245601441cc8c0480a300b470984cf00362b2405d805109322ecc036803110961674057808100be2e22036d1ad000100f6978803d02d6392c3cd808680a33dac34c8ef2805b133c7aa92f1072a0fdc14c819700222eec7b4400b80160494000802d0aaa154c59a402d92c2153c0a1400b80e6003c0128369001500960b88788801701cc0f68f550ade1a0419592f10a4e16442c983791bae009400580eb005a19bc03f817f00da0c1c02887590bf21474054811b021e02c42e18b69053a154405a40b19a9a30bc6a083bb1a7633b407283c1049901b619d8167093d002e0058e0d00d9009697880731eaa15bc0f686810a4e16442c9837906562f3401287591c1a0bec99c80510a3a043c1dd883a804b01cc7aa856f03da1a04293859106f20cac01282fd013e3f1c3ab866e804b2f34183833b093a127c42580b121963b8c012923911ed02c697880b10a3a036c08c88f0826f001c01440898a72049201fc2e10ca20222007c03f026e2c5c0a6817d0196003a0bec03f162e04dc00680e7163217348a48b1a829b286c01fc187007e2c5c09b8b19029a06344ab80cb02f90636006804d0e2a1b7c0738ffd080614820c3c019162e04dc58c85cd12e504de587818713722c3c0c382cd026d061e00c82c7029a06145698b171632061c0ad8e950e2636e438d8603162a05340c28003036617343eb8b1301e23e1c51982d5067e04920c3c14d2156026a0bec909058e249a0bcce950e2636e438d86030b9a3e1c0b789cb0bb20b7c16e80a082e7164c2bc416d82fa43f20acc1972456080a0a9d2f115f6232a0a6c13f11a5041626e801b03fe09ec0828299174105162e685eb0e2a1aec00c80611c7a102c42782cf11aa060c25b8a2e8287245416682c7059e23fc49990ab10e505064a78b22826707cc919822281a7011c85580d28253011c06940e381c60062092ca47003229040948ab9058e03fc0658124825304a40a087c1157204a40a088a9026600347c881eb009a1c5437785ff156d04a655c8133001a013438a86df02b627e456381291ff9050655c8133001a013438a86df02b619d455c85cd026600340268a23058e0b3453889a925c609d4556836d1552017c0ac8aa51c7a20e2099cab50266290209fc2cf003104ce04d8abb157204cc5588ab7030a000c0d981a9127204ac0ad8e9513ca161415687150e36094c12e867721b619cc36386ef0c06402416a84a5139648f430283c31276017c55180190f7a2a845598aab22d2372c504826d1cbe0a12099c7110ded04a60d78938813b3a9404e410584f60cf2029c46d00c1009e0138f6a80632cac13983fb0ab600c402940299dce00a2080c02d055101fe78482f0806300c427c84f719a901ee03d807f097503ee892814c81f30b3c0df40f596322ccc596808d15bd03a60268b7c81a31afc4ec406f864a1ca2031c0630031019e07c84cd04ea3c2c0378066811302541e180888173056c0768ca317e203440bc8ba280af03a426685e304ea172402b80b91e1603ce07c8daa817304bc07440578bc603a4033805702d9019e2f184cd01d23c2c13a80f900ce03cc0398019017203d207cc1b3054502e623f818501720b3c46640b98966061411280b901f2354c5f782a7018102e60c280b901f30b3c0cf40b98ba209d42e4804d0e2636e42fb82d5057e02e45df40f58bc603a413a80731e3903ce07681ab01d3006403980e3858e03ca070c32d01dd015e13a81ab05ca015a06bc421123d015e3649180809b039c2f78e95009a25e40c680e71d2a174402687d50bde03b450b82cd136e015c4a182cf028a234202bc04d01ce3a5413585ee809b015c02680e71d2a035a02bc057054e039c2f78461031a173c2e58e9523b62cb41a39003213613fc20b841906c21c9c7f181cf1bed015e07385ef1d2a015a06bc0b3138900e601c892c814300e43764097807241ba038c03900e1023e01c861a811300e430f40138072004a039c8630aae13341b48007249901a66d584ed086501465a1875680833a4c246403f9f6e23d2007c2c71505001618983190a59000612d8b95006601d403c80890146028404f8d4f1a1e003c01a80eb007e03e40208c89186635545ca8001025602d42cf808f090e352c1df83a9000a191482340058d3e18341c3800500a100060a78f270c9a0004323862f01d210d4071403f806600d404f8c890142096c0348c33020a053c01f400f9a8600d401980a31a9e0f0404f8c89011203ac0398d5506b230cc21d814f001e39f2039c033013e3224050825b1866053c01f80699a1e2e54020c20b0426404c7528cb08053178481540259dc600d40148041005e38340038073001605240348025012e14ac240806d80da07842cd4097865604ca034cee30082383475540419dc603ec113402981f600a43a3809712c23b8c1838227005e088c003807700ea028c0208f2b1f4207e4179924d0e4e0d048fe4029812e2584771820b19122e54045802f04d2028c6878307044e088c6a780070b4a002c6ac8029045a))) (q (q (ReplayFast.packedGroup 6 0x180c6dc8069050e01b415592e3001e01cc3ed8b21230a05bc4e58f870952095401f4073801a2c7a036c06900320b1c0634069801a219c0068b1f02b6017474a87131b7201a400785cd001a2c8494c8f87094a0b5493e92d880d3056c02e8e950e2636e438d86030e2a1bbc2e6800d16424a640b789cb0b0a3e1c252825307d20b5496c85b502c62b540bd897a80bb0034592404f82323ac201ac71909e5005e6068749002e01343898db90e36180c07389650b9a00d44af804f041625848c28f8702de272c0af822f0141013e00b80190a2e024a01ac069002f006400682c712b603fc16782cd11ee258443490ab0e9224744b2815b02f2257a006c00d01ce013438a86df0ce204e401a806d002e0494006804d0e2a1aec07384e100a601cc02e92e3001e1c14027407385ca09d46f6847f0aba049a01ac03500da003478580730032013438a86df01ce19d4286926f035227d437181f500f30c843944073819601b60718017802e032c0364017802e0064006804d0e2a1b7c07386750a1a27d2036d0c1002f01b401a910b006a0c9c00c800d009a1c54163806d01ce02f406784e5035206bc1fc8ff908520bec4928275002d01b61938019001a013438a80e7006a01b404d8073017a13940d483f90f2e0c144614073864e402c02d8a2f028e0c14088811500b61db40a480ac80db0c9c02ec019001a039c01a805d087a030416385051052032c07f405d80320034026871501ce13940d78c0a806b003402687131b721c5437786df01ce0a1c059805d00da130c7fe90a70b9a16148bc85ff1f0e159c252815f03260e0c2fe8407091200d2036c00d01ce013438a86df09d600340d880698356026a02ec0b3001a013438a86df01ce06b47fe89c903560c3c4d04035893a003a019cb9d01e9009e08c8f671f0a007404c837d056a25f200ec11903f20b048e1838d1e11006e785827501e61ae200bc05b02da0af40328163015900461f687051c2e3d5c760835e800f109c2dc4001806a001c017802b00224bc46d58125004e000407b81030865004600380eb005e379c015815b0022096c0da8a0d0066402403c80a3139e36ac00080f702060cb405383a109e202e2000c4f100010046003802f00562ea46f3825b036a2834019806900ea11e4081809104c1001e017801d0056049400b801b003e065c0cc81b3004e00cc03b807500f2001c0088411065a0e7c7ae89a308f201747b880f7000100460919083058a0f42003c02f032e00ac269801f25060384017802b04b604940138199082201b4003800102060042036c5030ab501767fb81b50ab60664843403781f2081200ec02b006a0c9402e92f1005e0494278803714ea040c00e4037805600bc01a8325006e0174267801b032e0664077880f1c5a01b202ec02f0056056c02e805f01da01cc154848309e23552039c02b005e017402f81b3030603547f58325110a18748118a6f00db037c2f3405d8032147c092815b006e0ec42e982c70bd60b3438d86030302035c4cb8a33133d00de196802a805f00dc0158003005e06141e4405180a2062201bc037001e00ac29e8beb024a0184028c46d0d361c1201bc02b099e14f47aa8003005e06145f58125014a0e5414c824b034600dc2038417230e17ac38a81890d761cb201bd0390a0608fa017c02b024a00dc8608beb099e14f4001832325e2158c082881f0b1a11b413f8e95036e1c545fc86bb005d00de0158003065a00ac092806108da2fac33180370bde1c5435d8ea1001e3b2c70a8425080e04fc01584cd119a178411b90c0806f00ac5f5855b14c613cc25f8037144617ac38d87130dd619e416788eb114623b443788e70bba38942f890f8806f298c0158beb0bd61b64015855b09e617145318beb006e00f4028825304b6089a028c6ab0e1100f64b08a25059e19ec452403797d6298c2f587131b721c5437780d707a2220c7ca83a48063003c7508060805f0174750800e805700ac00c800d056100ae015800d0bb500ae01581390df20cc2016c705001d00ae0168183005628ba016c00d222605542ae896b090a017c241402b81ee05542ae8000800f0494015846100a600cc01a8079000e03b4207800101ee3dec4e780a6800f118409280530a7a00cc03c8035000e0cb401584cf000203dc7bd8baf16c900ae09280278aaa153c4b0402384b60494008801d803a153c000401d824a25842aa800080230aa407b80fd01d600444b08a250aaa2fc46518c551746008c09a814f059a3c9a008c54f17e2328c62a8ba3004604d4045814f01563c9c1668e5a8017003c00584cf005e15e47aa801d063e065c00888bb1f9615dc1cc92f1060e009c0b2802b013e021a015cf55099e16bc2bc4027899e15dc1cc85791eaa0c7c0cb88bb1f960c1c5d680270f3606d2013c09f03a10046978801d1eaa133c0178579032e1d84008857707320cac18f802d049200dc7e482fd159200c45d68083178a3d148658afb0902009c015403182d600c401e40379eaa133c017857901a63a92018cafb097500be01784cf1d6a4bac0288037060100be00e802d006200bc028c39907ca1282017c31f232a2e7c6ef8699060e00bc0c180af07a100c601b801d005a00c201bcf5525e216fc2e3841f09360ecc8f740319eaa133c5cf831f25e20c041cc8573258616746ef89670b5a) (ReplayFast.packedGroup 6 0x44193839700b20504482803b0c120d2a008c007013604e4000875b09aa1be414b801d03f22dac008908b16c50046134811d24e10026003809b09aa0c545b580010bc200240088efd04fa0ae409c4009800e026c0fc875b0012016c3b682fb00c90026003809b072e003c26a8001001a000c0158015020a002451d852f028a0d2a004c4d5255e05cc0e94003800609d4000800d0a0e001c004815700060004009800d0bb609e413b81b9108a3b1c1fc401389aa4c0c2e3831b0c7500260018277000204b2001c00100060022008c5c916d60c54009921c8007001c00184d50bc61724203804d0002004404d8013862a07e466940118e2636e438a86c7001a003c482848d07063cc42c0903d1649000e00380030022055c26a9303002601d409d809a8027001c0018011002607e404d4013800e004c26a930302ae0164043401389aa4c0c03b808103e60712008c0010013003489c4003800600043684003800e13543fc8b0b052e026a000c00725e2000402b815d024a013438a86c715f610d42f180e7050e135427a80031eaa12d402981370646042c0e183530c7648d48f78ea50316073c2278407001e0e0c62a8d0719c6124c119934e8007002427880028013001c0008057001204c497884e68013001c978800100ae057409280090bc6039c0d5826300a2003a005ce430cc50026190815280030024092800100a6001c012800b002200a423f80228023001c00b8009024a155400080530bde1c5435d802f002204340184011800e4bc42b181852181002e278802e8013001c195802f00c6155c19492f100121474979874d000e4bc42ab80090a3a0ca4979832b005e018c8c380250bda1c5435d8011001616049418527042e0d141b18f3b03c5002e003802f0656018c97885570012147419492f3230e17b438a86bb0016004651282c7037a29ea005c007005e018c8c385ed0e36180c978855700121474054832925e6009400b85510b5216ac1f4825304ba095400582a901d60de40f18ce30b22164c2688369020203dc6f58d7f010e49745f88ca318aa0f040a581691d22025c01c828b00d5002e1bc8d548013001c195802f00c6461c26a8557063e0ca401280171d4a4a0c0778581002217b438d8659002615441bc81a9000e157c00b800b05520024010c25303d1002692b80f71bd60022009d1870bda1c5435d8a25135e0b344da400b890e002c00340119b5e197c10640099a66338c5d18d07194606445f84007807e001c00880450135001e04d803f000e002429e801122523c2c0c0811500d900260088007007e002404d8f912252047c29e8ba9032e0c9401040098012004402687150dde001c01f832d006500260078011000e026c00980090115004e0088007007e09d47c881590a790046003803f06560002003c03f02b600d4009803d005e06a400c82c7059e03fc030800714d2236c52e85eb0e2a19cc35d9103017a03140338854800f018400c82c701fe0b3c00b803f006a004c01e8011005e06a40ad802d030a001c07691870bde16e438a80bd0d76009a003c013002e00fc01a803d0022006416382cf00c200b40c280ff005e06cc0d4815b0d96049402985ef0e2a1aec00380bd004d00b607f815b1142237c65685850e2a1c6c33b90db0d76180c16a89cb006e04945e0802d064621d201bc911063e21d401b4067830640b4041800e805f218c017401180ce288c163801101e1019e076891121ed004651182cf02b6299c2f587150d761a9427a8067024a00bc0d480610b7202f4038801100d101c64758185004f009c212406995b2061446c406794460b3c0ad8a670bd61c5435d80610652155c48880731c2a003c46787d10d8100f64df80d7007a060400b851f027e01a201ec03d123d018e3658195092d00f628f803f01e2056c2c28017222e00d41638fff12ed004e009803f00320b1c078401380ce00fc01e8185000606a40ad80e90e2a19cc0308035002e018c51180132206296a009c03500c200fc033803d030a000c0d4801700c62cbc01a8061007e019c0ad80e9007a061400181a9002e018c5118b2714c60a0438a80bd004e1c2c26484c7017e032438d860315b2296c59987e30a6245dc066801305be0b7404a83eb011d018e0ad80e90e361bac0318070804f101c205800f1d9640b40c1802680e32ca45b0884714b9018e07487131b721c6c30187150d8e19cc00c86ab0b5616a412e825500c60ab45ea8a6080c704ac1558a630fbe2cb456b8a59230a3e1c1f59103094a057c05f860500e2003c31e8109141100f60ad80e90e361bac01a801708ce00f403182ad17aa0342033c035002e060453183a511060bfc03f82ad17ed00d601f809f008a00d4030404580ce04ba01ac09f1f2209d491d8091007e3f840508045006a16f4100404583d6030c06e804d0e2a06a40cb807d008a2d1a03ec15b02a203742ca80ed0902001c5f98a1700fa2242050cf911fc20b94153829a806b00d409c409fa182024601f809b009a1c54377818125c609d47c8912924760614033800f03ea04545a38033011709d402687131b721c54377836d1602260c58140838e0a01cc092407f8b06197a03ec2cf033901ce48880ed1d41019e00d806680db0c9430e406990fe445c46c403f807e017600685da807f056c00b800d00ba173474a871b0e26)) (q (ReplayFast.packedGroup 5 0xdf4004807b001a0f74026803d0076010a006c003007e02641be800900f605dc2e3827d04f63d940264009808a012c3c54005a156001c0c28005094a1584004802b00420e140059145005a2444785803480130614855800700120e140104009800a158402f90ab030a1294003802100c23c6c3548fa2800b42ac00381850012017c006800f002a0cac1fd802b00ae00841c28d8700a6014400d8085003e074c002401b87be014a00ac009030a42ac01680290b2a0cac00a400f9f22006c01b400d8012017c2e0923b001a179c0ba806e801b170491d813d00dd00260c290ab000e00342e085cb2476003c0178009122204f40138021067e002c1c282d5004a01042fb4009800e00b40148008805f05d4024400f8056001c00785e1005a00a42ca8014801b0614017800d005a013c13a8f730d71013e0c2802f001a00b422f8f1d1dce13c40f6402f801a00b40c290ab000e218c18f8557036601440108385005e364c024891100ad01261728f0b067d00be4318ad1005e0454894400d89ea00347c880379fc2460a00ac3fb005613d42ad80551b39003685584f50052001c0c28009804200dc00680150dce002201bc03700c100be2ab84cd0e8e2b4419f802f1c8e0e3a007c021004e0e147d186a30d8a015c2464003807e013c001800f00920c5c021404f807e013a02cc001035e006202ac08900aa258202bc025001501562a0812480a7121c1d04051890e0e8a007c49f001d013e250800e809b128c007404b895e003a022c4b1001d00fe08c800e807b1074007403b883e003a01cd19300c900de26285d5011a0e1420586f1100643a472b403582ba2442019c3150d2a135416a90d7005900c62058dc2805f09f4089401d859e0072000c001164500b60008b2a80570004139402980021b32013c00115c50096000916080470004583402180022b7200ec00111b9005e0008962802b00044ba40138002270a008c001166900360008b4a8017000459c4009800229aa003c0011661000e08b800e8003026c00480010652002c0038009000215d400190ab25e247340ff922b0ec1002e0038009000215d400190ab009d0006000800d00163f948c48ddf0376000c00381390b2e0bec1e5400b8002000c00580110ab200340048007002e06ec368804703be0bdc0254011a55e075c0ec90a0801b001c0fc80030002005c29a8047003a03a438d865906de00343b68054801b06a4010400b8356001a004c007001206ac01540098006000400390ab00160274202928304a21c72001c05d0032001c60480010252024a000c001001a44e4000800d000600ac003875b013649fc0fc85810012) (ReplayFast.packedGroup 3 0x19003a000c00080928007144416680130003000c00880090002016c5c290090019000600580050002003c003858500420e148b6856700461bc402f86e10d7a0184274925105060062007c00903f23db402382c10b8a02da004c0170022002c00280010a8e003c0048403000d003e002800b020e016400c801100020084007805f00ae008c14785df0bae001c336802c801f00842a380610a1a13ac018872b0dba001c362878f0065003602d88c3028e2e140c182fd02920afc13e807901b100260fc805b0eda0bec01c4005800a000e01f80030132))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29328 : (runProg 6 (evenMask 217) (s29328,get4 s29328 0) p29328).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h48 h64 h66 h68 h75 h84 h90 h96 h98 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u34 := (R u98 Z1712 98)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u128 (R u126 (R u96 Z3294 96) 126) 128)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u120 := (R u128 (R u126 (R u96 Z3305 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have good : Claims4 f s29328 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4712 u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1070,(R (R Z5370 u90 90) u120 120),Z1070,Z1070⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z7184 u75 75),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,Z3328⟩,⟨⟨(R u71 Z330 71),Z4932,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u30 Z1294 30),(R (R Z5559 u48 48) u112 112),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R (R Z2291 u112 112) u124 124),Z7439,(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,Z3598⟩,⟨⟨Z591,(R (R Z5072 u84 84) u127 127),Z591,Z591⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R Z5797 u48 48) u112 112),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2635,Z7678,Z2635,Z2635⟩,Z3828⟩,⟨⟨Z795,(R (R (R Z5201 u48 48) u90 90) u112 112),Z795,Z795⟩,⟨(R u68 Z1864 68),Z6939,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2825,Z7829,Z2825,Z2825⟩,(R (R (R Z4285 u48 48) u90 90) u112 112)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R (R Z4777 u48 48) u112 112),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R (R Z5398 u48 48) u90 90) u112 112),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2131,(R Z7242 u75 75),Z2131,Z2131⟩,Z3390⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R (R Z4959 u48 48) u112 112),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R Z1391 u75 75),(R (R Z5656 u48 48) u112 112),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7482,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3670⟩,⟨⟨Z646,(R Z5103 u84 84),Z646,Z646⟩,⟨(R u98 Z1743 98),(R (R (R Z5840 u48 48) u112 112) u120 120),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2659,Z7717,Z2659,Z2659⟩,Z3866⟩,⟨⟨(R u65 Z853 65),(R Z5232 u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1921,Z7030,Z1921,Z1921⟩,⟨Z2884,Z7851,Z2884,Z2884⟩,(R Z4360 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4863,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1161 71),Z5419,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2207,(R Z7273 u75 75),Z2207,Z2207⟩,Z3449⟩,⟨⟨Z452,(R (R Z5014 u48 48) u112 112),Z452,Z452⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5697 u127 127),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u57 Z2509 57),(R Z7588 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3716⟩,⟨⟨(R Z699 u94 94),(R (R Z5136 u84 84) u124 124),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1794,(R Z5864 u124 124),Z1794,Z1794⟩,⟨Z2676,(R Z7750 u28 28),Z2676,Z2676⟩,(R Z4119 u127 127)⟩,⟨⟨Z926,(R (R (R Z5295 u48 48) u112 112) u120 120),Z926,Z926⟩,⟨(R u7 Z1984 7),Z7076,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2957 121),(R Z4504 u120 120)⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4907 u84 84),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1205,(R (R (R Z5493 u48 48) u112 112) u127 127),Z1205,Z1205⟩,⟨Z2242,Z7301,Z2242,Z2242⟩,Z3524⟩,⟨⟨Z514,(R Z5044 u120 120),Z514,Z514⟩,⟨(R Z1574 u32 32),(R (R Z5754 u48 48) u112 112),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2560,Z7627,Z2560,Z2560⟩,Z3778⟩,⟨⟨(R u71 Z733 71),(R (R (R (R Z5175 u48 48) u84 84) u112 112) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1844 u4 4) u34 34),Z6895,(R (R Z1844 u4 4) u34 34),(R (R Z1844 u4 4) u34 34)⟩,⟨Z2731,Z7780,Z2731,Z2731⟩,Z4200⟩,⟨⟨Z977,(R Z5334 u90 90),Z977,Z977⟩,⟨(R u71 Z2021 71),Z7153,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z3058 121),(R (R Z4655 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4735 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1075,(R Z5378 u90 90),Z1075,Z1075⟩,⟨(R u57 Z2086 57),(R Z7193 u75 75),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3341⟩,⟨⟨Z334,(R Z4936 u127 127),Z334,Z334⟩,⟨Z1353,(R (R Z5568 u48 48) u112 112),Z1353,Z1353⟩,⟨Z2306,(R Z7451 u28 28),Z2306,Z2306⟩,Z3613⟩,⟨⟨Z620,(R (R Z5080 u84 84) u90 90),Z620,Z620⟩,⟨(R u1 Z1672 1),(R (R (R Z5801 u48 48) u112 112) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2644,Z7684,Z2644,Z2644⟩,Z3833⟩,⟨⟨(R Z806 u112 112),(R (R Z5206 u90 90) u124 124),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1894,Z6944,Z1894,Z1894⟩,⟨Z2836,Z7835,Z2836,Z2836⟩,(R Z4296 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4795 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1129,(R (R (R (R Z5402 u48 48) u90 90) u112 112) u127 127),Z1129,Z1129⟩,⟨(R (R (R Z2161 u34 34) u46 46) u58 58),(R Z7247 u75 75),(R (R (R Z2161 u34 34) u46 46) u58 58),(R (R (R Z2161 u34 34) u46 46) u58 58)⟩,Z3420⟩,⟨⟨Z387,Z4967,Z387,Z387⟩,⟨(R (R (R Z1444 u84 84) u90 90) u124 124),(R (R Z5673 u48 48) u112 112),(R (R (R Z1444 u84 84) u90 90) u124 124),(R (R (R Z1444 u84 84) u90 90) u124 124)⟩,⟨Z2417,(R Z7491 u28 28),Z2417,Z2417⟩,Z3675⟩,⟨⟨Z651,(R (R (R Z5108 u48 48) u84 84) u112 112),Z651,Z651⟩,⟨(R u98 Z1750 98),(R (R (R Z5844 u48 48) u112 112) u120 120),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2663,Z7722,Z2663,Z2663⟩,Z3881⟩,⟨⟨Z864,Z5254,Z864,Z864⟩,⟨Z1928,(R Z7038 u75 75),Z1928,Z1928⟩,(R (R Z2899 u54 54) u64 64),(R (R Z4393 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4867 u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5451 u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2217,(R Z7279 u75 75),Z2217,Z2217⟩,Z3472⟩,⟨⟨Z460,(R Z5019 u124 124),Z460,Z460⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5705 u120 120) u124 124),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u57 Z2522 57),(R Z7593 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3737⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5144 u84 84),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1805,(R (R Z5871 u124 124) u127 127),Z1805,Z1805⟩,⟨Z2680,(R Z7755 u28 28),Z2680,Z2680⟩,(R (R (R Z4161 u48 48) u84 84) u112 112)⟩,⟨⟨Z940,(R Z5307 u120 120),Z940,Z940⟩,⟨(R u7 Z1992 7),(R Z7097 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4563 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 Z309 7),(R (R (R Z4914 u48 48) u84 84) u112 112),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u96 Z1222 96),(R (R Z5507 u120 120) u127 127),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2250,Z7305,Z2250,Z2250⟩,Z3546⟩,⟨⟨Z519,(R Z5048 u120 120),Z519,Z519⟩,⟨(R u96 Z1582 96),(R Z5765 u120 120),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R (R (R Z2585 u34 34) u54 54) u58 58),Z7632,(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R (R Z2585 u34 34) u54 54) u58 58)⟩,Z3787⟩,⟨⟨(R u71 Z746 71),(R (R Z5180 u84 84) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u98 (R u68 Z1848 68) 98),Z6899,(R u98 (R u68 Z1848 68) 98),(R u98 (R u68 Z1848 68) 98)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7787,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4251 u127 127)⟩,⟨⟨(R (R Z996 u4 4) u28 28),(R (R Z5338 u90 90) u124 124),(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨Z2030,Z7163,Z2030,Z2030⟩,(R (R Z3092 u58 58) u64 64),(R (R (R Z4667 u48 48) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4747,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1079,(R (R (R Z5383 u48 48) u90 90) u112 112),Z1079,Z1079⟩,⟨(R u121 Z2115 121),(R Z7198 u75 75),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3376⟩,⟨⟨(R u7 Z342 7),(R Z4943 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1369,Z5572,Z1369,Z1369⟩,⟨(R (R Z2319 u46 46) u61 61),Z7468,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3645⟩,⟨⟨Z628,(R (R Z5084 u84 84) u90 90),Z628,Z628⟩,⟨(R u98 (R u65 Z1695 65) 98),(R (R Z5818 u48 48) u112 112),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2648,(R Z7696 u28 28),Z2648,Z2648⟩,Z3854⟩,⟨⟨(R u1 Z823 1),(R Z5219 u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1902,Z6991,Z1902,Z1902⟩,⟨Z2863,Z7839,Z2863,Z2863⟩,(R (R Z4308 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),(R (R Z4806 u48 48) u112 112),(R u68 (R (R Z189 u66 66) u67 67) 68),(R u68 (R (R Z189 u66 66) u67 67) 68)⟩,⟨(R u7 Z1139 7),(R (R Z5407 u90 90) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u98 Z2177 98),(R (R Z7254 u28 28) u75 75),(R u98 Z2177 98),(R u98 Z2177 98)⟩,Z3427⟩,⟨⟨(R u65 Z418 65),(R Z4976 u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1458,(R (R Z5687 u48 48) u112 112),Z1458,Z1458⟩,⟨Z2440,(R Z7529 u28 28),Z2440,Z2440⟩,Z3691⟩,⟨⟨(R u30 Z655 30),(R (R Z5112 u84 84) u120 120),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u98 (R Z1761 u66 66) 98),(R (R (R Z5848 u48 48) u112 112) u124 124),(R u98 (R Z1761 u66 66) 98),(R u98 (R Z1761 u66 66) 98)⟩,⟨Z2667,Z7727,Z2667,Z2667⟩,Z3885⟩,⟨⟨Z882,(R Z5275 u124 124),Z882,Z882⟩,⟨(R (R (R Z1950 u34 34) u46 46) u54 54),(R Z7050 u75 75),(R (R (R Z1950 u34 34) u46 46) u54 54),(R (R (R Z1950 u34 34) u46 46) u54 54)⟩,(R u57 Z2940 57),Z4408⟩⟩,⟨⟨⟨Z270,(R (R Z4884 u48 48) u112 112),Z270,Z270⟩,⟨(R u71 Z1175 71),(R (R Z5474 u48 48) u112 112),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2226,(R Z7286 u75 75),Z2226,Z2226⟩,Z3501⟩,⟨⟨Z470,(R Z5028 u127 127),Z470,Z470⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5718 u48 48) u112 112),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u121 Z2541 121),Z7603,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3752⟩,⟨⟨(R u7 Z713 7),(R Z5157 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1815 u67 67),Z6886,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2684,(R Z7762 u28 28),Z2684,Z2684⟩,(R Z4175 u84 84)⟩,⟨⟨Z961,(R (R (R Z5320 u48 48) u90 90) u112 112),Z961,Z961⟩,⟨(R u7 Z1997 7),Z7123,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3021 57),Z4608⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R Z4918 u84 84) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1244 57),Z5528,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2258,(R Z7360 u28 28),Z2258,Z2258⟩,Z3551⟩,⟨⟨Z553,(R (R Z5057 u84 84) u90 90),Z553,Z553⟩,⟨Z1591,(R (R (R Z5771 u48 48) u112 112) u120 120),Z1591,Z1591⟩,⟨(R u98 Z2602 98),Z7655,(R u98 Z2602 98),(R u98 Z2602 98)⟩,Z3805⟩,⟨⟨(R Z779 u32 32),(R (R Z5188 u84 84) u124 124),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u68 Z1853 68),(R Z6908 u75 75),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2758,Z7792,Z2758,Z2758⟩,(R Z4260 u90 90)⟩,⟨⟨Z1051,(R (R (R Z5356 u48 48) u90 90) u112 112),Z1051,Z1051⟩,⟨Z2053,Z7168,Z2053,Z2053⟩,Z3231,Z4679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4760 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1105,(R (R (R Z5390 u48 48) u90 90) u112 112),Z1105,Z1105⟩,⟨(R u121 Z2123 121),(R Z7225 u75 75),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3384⟩,⟨⟨(R u71 Z362 71),(R Z4948 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1385,(R Z5578 u120 120),Z1385,Z1385⟩,⟨Z2336,Z7474,Z2336,Z2336⟩,Z3656⟩,⟨⟨Z635,(R Z5092 u84 84),Z635,Z635⟩,⟨(R u65 Z1704 65),(R (R (R Z5822 u48 48) u112 112) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2655,Z7704,Z2655,Z2655⟩,Z3861⟩,⟨⟨(R u65 Z845 65),Z5225,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1911,Z7020,Z1911,Z1911⟩,⟨(R Z2874 u120 120),Z7845,(R Z2874 u120 120),(R Z2874 u120 120)⟩,Z4348⟩⟩,⟨⟨⟨Z194,(R (R Z4842 u48 48) u112 112),Z194,Z194⟩,⟨(R u7 Z1146 7),(R (R Z5411 u90 90) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2196,(R Z7260 u75 75),Z2196,Z2196⟩,Z3443⟩,⟨⟨(R u65 Z431 65),Z4997,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1485,(R (R (R Z5691 u48 48) u112 112) u124 124),Z1485,Z1485⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z7568 u28 28),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3707⟩,⟨⟨Z679,(R (R (R Z5131 u48 48) u84 84) u112 112),Z679,Z679⟩,⟨Z1787,(R (R (R (R Z5852 u48 48) u112 112) u124 124) u127 127),Z1787,Z1787⟩,⟨Z2672,Z7732,Z2672,Z2672⟩,Z4067⟩,⟨⟨(R (R (R Z914 u66 66) u84 84) u90 90),(R (R Z5285 u48 48) u112 112),(R (R (R Z914 u66 66) u84 84) u90 90),(R (R (R Z914 u66 66) u84 84) u90 90)⟩,⟨(R u98 Z1963 98),Z7063,(R u98 Z1963 98),(R u98 Z1963 98)⟩,(R u57 Z2947 57),(R Z4419 u127 127)⟩⟩,⟨⟨⟨Z289,(R (R (R Z4888 u48 48) u112 112) u127 127),Z289,Z289⟩,⟨Z1195,(R (R Z5489 u48 48) u112 112),Z1195,Z1195⟩,⟨(R Z2238 u75 75),(R Z7290 u75 75),(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3512⟩,⟨⟨(R (R Z490 u66 66) u90 90),(R (R Z5038 u48 48) u112 112),(R (R Z490 u66 66) u90 90),(R (R Z490 u66 66) u90 90)⟩,⟨Z1568,(R (R Z5734 u48 48) u112 112),Z1568,Z1568⟩,⟨(R u121 Z2548 121),Z7621,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3757⟩,⟨⟨(R u7 Z720 7),(R (R Z5169 u84 84) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1823,Z6890,Z1823,Z1823⟩,⟨(R (R (R Z2714 u84 84) u120 120) u124 124),(R Z7768 u28 28),(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R (R Z2714 u84 84) u120 120) u124 124)⟩,(R (R Z4180 u84 84) u120 120)⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R (R Z5326 u90 90) u127 127),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u71 Z2013 71),(R Z7135 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z3031 57),(R Z4647 u127 127)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4925,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1277 121),(R (R Z5544 u48 48) u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2272,Z7393,Z2272,Z2272⟩,Z3572⟩,⟨⟨(R u68 Z587 68),(R Z5067 u84 84),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1640 96),(R Z5783 u120 120),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2620,Z7671,Z2620,Z2620⟩,Z3824⟩,⟨⟨(R (R Z784 u32 32) u48 48),(R Z5194 u90 90),(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨(R u98 (R u68 Z1859 68) 98),Z6925,(R u98 (R u68 Z1859 68) 98),(R u98 (R u68 Z1859 68) 98)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7822,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R Z4272 u90 90)⟩,⟨⟨Z1058,(R (R Z5362 u90 90) u127 127),Z1058,Z1058⟩,⟨Z2069,(R Z7177 u75 75),Z2069,Z2069⟩,Z3318,Z4696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4716 u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1072,(R (R Z5372 u90 90) u127 127),Z1072,Z1072⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z7186 u75 75),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,Z3335⟩,⟨⟨(R u71 Z331 71),Z4933,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u30 Z1305 30),(R Z5563 u120 120),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R (R Z2293 u112 112) u124 124),Z7440,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,Z3609⟩,⟨⟨(R u68 Z592 68),(R (R Z5073 u84 84) u90 90),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R (R Z5798 u48 48) u112 112),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2640,Z7680,Z2640,Z2640⟩,Z3829⟩,⟨⟨(R u96 Z796 96),(R Z5203 u90 90),(R u96 Z796 96),(R u96 Z796 96)⟩,⟨Z1871,Z6940,Z1871,Z1871⟩,⟨Z2826,Z7830,Z2826,Z2826⟩,(R (R (R Z4287 u48 48) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4783 u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R (R Z5399 u48 48) u90 90) u112 112),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2136,(R Z7243 u75 75),Z2136,Z2136⟩,Z3412⟩,⟨⟨(R u71 (R u68 Z367 68) 71),Z4962,(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R Z1392 u75 75),(R (R Z5665 u48 48) u112 112),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7484,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3671⟩,⟨⟨Z647,(R Z5104 u84 84),Z647,Z647⟩,⟨(R u98 Z1744 98),(R (R (R Z5841 u48 48) u112 112) u124 124),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨Z2660,Z7718,Z2660,Z2660⟩,Z3868⟩,⟨⟨(R u65 Z854 65),(R Z5233 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1922,Z7032,Z1922,Z1922⟩,Z2885,(R Z4364 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4864,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1163 71),(R (R Z5424 u48 48) u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2209,(R Z7274 u75 75),Z2209,Z2209⟩,Z3469⟩,⟨⟨Z453,Z5016,Z453,Z453⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5699 u120 120),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u57 Z2512 57),(R Z7590 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3732⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5137 u84 84) u127 127),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1796,(R (R Z5866 u120 120) u124 124),Z1796,Z1796⟩,⟨Z2677,(R Z7752 u28 28),Z2677,Z2677⟩,(R (R Z4127 u84 84) u90 90)⟩,⟨⟨Z928,(R (R (R Z5296 u48 48) u112 112) u124 124),Z928,Z928⟩,⟨(R u7 Z1986 7),Z7077,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2961 121),(R Z4543 u120 120)⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4909 u84 84),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R Z1206 u32 32),(R Z5502 u127 127),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2244,Z7302,Z2244,Z2244⟩,Z3525⟩,⟨⟨Z515,(R Z5045 u124 124),Z515,Z515⟩,⟨(R Z1578 u32 32),(R Z5759 u124 124),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R (R (R Z2581 u34 34) u54 54) u58 58),Z7628,(R (R (R Z2581 u34 34) u54 54) u58 58),(R (R (R Z2581 u34 34) u54 54) u58 58)⟩,Z3780⟩,⟨⟨(R u71 Z739 71),(R (R (R (R Z5176 u48 48) u84 84) u112 112) u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u98 Z1845 98),Z6896,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2732,Z7782,Z2732,Z2732⟩,(R (R Z4227 u48 48) u112 112)⟩,⟨⟨Z983,(R Z5335 u90 90),Z983,Z983⟩,⟨(R u71 Z2022 71),Z7156,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z3059 121),(R (R Z4657 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4742,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1076,(R (R Z5379 u90 90) u120 120),Z1076,Z1076⟩,⟨(R u57 Z2089 57),(R Z7195 u75 75),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3372⟩,⟨⟨(R u7 Z336 7),(R Z4938 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1358,(R (R (R Z5569 u48 48) u112 112) u120 120),Z1358,Z1358⟩,⟨Z2310,Z7456,Z2310,Z2310⟩,Z3620⟩,⟨⟨Z621,(R (R (R (R Z5081 u48 48) u84 84) u90 90) u112 112),Z621,Z621⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z5810 u127 127),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2645,(R Z7692 u28 28),Z2645,Z2645⟩,Z3835⟩,⟨⟨Z811,(R (R Z5207 u90 90) u127 127),Z811,Z811⟩,⟨Z1897,(R Z6961 u28 28),Z1897,Z1897⟩,⟨Z2848,Z7836,Z2848,Z2848⟩,(R Z4300 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4796 u90 90) u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5403 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z2162 u34 34) u46 46) u58 58),(R (R Z7251 u28 28) u75 75),(R (R (R Z2162 u34 34) u46 46) u58 58),(R (R (R Z2162 u34 34) u46 46) u58 58)⟩,Z3422⟩,⟨⟨(R u1 Z389 1),(R (R Z4972 u48 48) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1447,(R (R Z5680 u48 48) u112 112),Z1447,Z1447⟩,⟨(R Z2423 u48 48),Z7499,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3677⟩,⟨⟨Z652,(R Z5109 u84 84),Z652,Z652⟩,⟨(R u98 Z1752 98),(R (R (R Z5845 u48 48) u112 112) u124 124),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2664,Z7723,Z2664,Z2664⟩,Z3882⟩,⟨⟨Z875,(R (R Z5261 u48 48) u112 112),Z875,Z875⟩,⟨(R (R (R Z1945 u34 34) u46 46) u54 54),(R Z7042 u75 75),(R (R (R Z1945 u34 34) u46 46) u54 54),(R (R (R Z1945 u34 34) u46 46) u54 54)⟩,(R (R Z2900 u54 54) u64 64),(R (R Z4395 u48 48) u112 112)⟩⟩,⟨⟨⟨Z247,(R (R Z4869 u48 48) u112 112),Z247,Z247⟩,⟨(R u71 Z1171 71),(R Z5453 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2220,(R Z7281 u75 75),Z2220,Z2220⟩,Z3475⟩,⟨⟨Z461,(R Z5020 u127 127),Z461,Z461⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z5706 u120 120) u127 127),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u57 Z2525 57),(R Z7594 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3738⟩,⟨⟨Z705,(R (R Z5147 u84 84) u127 127),Z705,Z705⟩,⟨Z1808,(R (R (R Z5872 u120 120) u124 124) u127 127),Z1808,Z1808⟩,⟨Z2681,(R Z7757 u28 28),Z2681,Z2681⟩,(R (R (R Z4163 u48 48) u84 84) u112 112)⟩,⟨⟨Z942,(R (R Z5312 u124 124) u127 127),Z942,Z942⟩,⟨(R u7 Z1993 7),Z7105,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3018,(R (R Z4564 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 Z310 7),(R Z4915 u84 84),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5508 u124 124) u127 127),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2252,(R Z7322 u28 28),Z2252,Z2252⟩,Z3547⟩,⟨⟨Z546,(R Z5051 u120 120),Z546,Z546⟩,⟨(R u96 Z1584 96),(R (R Z5768 u48 48) u112 112),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R (R (R Z2586 u34 34) u54 54) u58 58),Z7642,(R (R (R Z2586 u34 34) u54 54) u58 58),(R (R (R Z2586 u34 34) u54 54) u58 58)⟩,Z3789⟩,⟨⟨(R u71 Z751 71),(R (R Z5181 u84 84) u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1849,Z6900,Z1849,Z1849⟩,⟨(R (R Z2743 u54 54) u61 61),Z7789,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4255 u90 90)⟩,⟨⟨Z1023,(R (R Z5339 u90 90) u127 127),Z1023,Z1023⟩,⟨Z2033,Z7165,Z2033,Z2033⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z4668 u48 48) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4748 u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1088,(R Z5385 u90 90),Z1088,Z1088⟩,⟨(R u121 Z2117 121),(R Z7199 u75 75),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3378⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4945 u48 48) u90 90) u112 112),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1372,Z5573,Z1372,Z1372⟩,⟨(R (R Z2320 u46 46) u61 61),Z7469,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3647⟩,⟨⟨Z629,(R (R (R Z5085 u84 84) u90 90) u120 120),Z629,Z629⟩,⟨(R u65 Z1698 65),(R (R Z5819 u48 48) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2649,Z7700,Z2649,Z2649⟩,Z3858⟩,⟨⟨(R u1 Z828 1),(R Z5221 u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1903,(R Z6997 u28 28),Z1903,Z1903⟩,⟨Z2864,Z7840,Z2864,Z2864⟩,(R (R Z4311 u90 90) u127 127)⟩⟩,⟨⟨⟨(R (R u68 (R (R Z190 u66 66) u67 67) 68) u84 84),Z4818,(R (R u68 (R (R Z190 u66 66) u67 67) 68) u84 84),(R (R u68 (R (R Z190 u66 66) u67 67) 68) u84 84)⟩,⟨(R u7 Z1141 7),(R Z5408 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2185 u110 110) u122 122),(R (R Z7255 u28 28) u75 75),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3428⟩,⟨⟨(R u65 Z421 65),(R Z4977 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1461,(R (R Z5688 u48 48) u112 112),Z1461,Z1461⟩,⟨(R (R Z2448 u112 112) u127 127),Z7562,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,Z3692⟩,⟨⟨Z657,(R (R Z5113 u84 84) u124 124),Z657,Z657⟩,⟨(R u98 (R Z1762 u66 66) 98),(R (R (R Z5849 u48 48) u112 112) u127 127),(R u98 (R Z1762 u66 66) 98),(R u98 (R Z1762 u66 66) 98)⟩,⟨Z2668,Z7728,Z2668,Z2668⟩,(R (R Z4024 u48 48) u112 112)⟩,⟨⟨Z897,(R (R Z5278 u48 48) u112 112),Z897,Z897⟩,⟨(R u98 Z1951 98),(R Z7051 u75 75),(R u98 Z1951 98),(R u98 Z1951 98)⟩,(R u57 Z2941 57),(R Z4411 u120 120)⟩⟩,⟨⟨⟨Z271,(R (R Z4885 u48 48) u112 112),Z271,Z271⟩,⟨Z1182,(R Z5478 u120 120),Z1182,Z1182⟩,⟨Z2232,(R Z7287 u75 75),Z2232,Z2232⟩,Z3503⟩,⟨⟨Z473,(R (R Z5029 u48 48) u112 112),Z473,Z473⟩,⟨(R (R u30 Z1521 30) u32 32),(R (R Z5725 u48 48) u112 112),(R (R u30 Z1521 30) u32 32),(R (R u30 Z1521 30) u32 32)⟩,⟨(R u121 Z2542 121),Z7612,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3753⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5158 u48 48) u84 84) u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1816 u67 67),Z6887,(R Z1816 u67 67),(R Z1816 u67 67)⟩,⟨Z2685,(R Z7763 u28 28),Z2685,Z2685⟩,(R Z4176 u84 84)⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z5322 u90 90),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u71 Z2007 71),Z7126,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z3022 57),(R Z4619 u127 127)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R (R Z4919 u84 84) u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1248 57),(R Z5529 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2262,Z7381,Z2262,Z2262⟩,Z3564⟩,⟨⟨Z559,(R Z5059 u84 84),Z559,Z559⟩,⟨(R Z1605 u127 127),(R (R (R Z5772 u48 48) u112 112) u124 124),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2608 u118 118) u122 122),Z7656,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3806⟩,⟨⟨(R Z780 u48 48),(R (R (R Z5190 u84 84) u120 120) u124 124),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R u68 Z1854 68),(R Z6912 u75 75),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2761,Z7793,Z2761,Z2761⟩,(R Z4267 u90 90)⟩,⟨⟨Z1053,(R Z5358 u90 90),Z1053,Z1053⟩,⟨(R Z2054 u48 48),Z7169,(R Z2054 u48 48),(R Z2054 u48 48)⟩,(R (R Z3232 u61 61) u64 64),(R Z4683 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z4761 u48 48) u84 84) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1108,(R (R Z5394 u90 90) u120 120),Z1108,Z1108⟩,⟨(R u121 Z2125 121),(R Z7233 u75 75),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3385⟩,⟨⟨(R u71 Z363 71),(R (R Z4949 u90 90) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1388 u75 75),(R Z5581 u120 120),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2339,Z7475,Z2339,Z2339⟩,Z3658⟩,⟨⟨Z638,(R Z5093 u84 84),Z638,Z638⟩,⟨(R u98 Z1739 98),(R Z5832 u120 120),(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨Z2656,Z7713,Z2656,Z2656⟩,Z3862⟩,⟨⟨(R u65 Z847 65),(R (R Z5228 u48 48) u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1914,Z7022,Z1914,Z1914⟩,⟨(R (R Z2875 u120 120) u127 127),Z7847,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩,Z4352⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4846 u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5413 u90 90) u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2198,(R Z7261 u75 75),Z2198,Z2198⟩,Z3445⟩,⟨⟨(R Z436 u75 75),Z4998,(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1487,(R (R (R Z5692 u48 48) u112 112) u127 127),Z1487,Z1487⟩,⟨(R (R Z2452 u112 112) u127 127),Z7576,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z3708⟩,⟨⟨Z680,(R Z5132 u84 84),Z680,Z680⟩,⟨Z1788,(R Z5854 u120 120),Z1788,Z1788⟩,⟨Z2673,(R Z7737 u28 28),Z2673,Z2673⟩,Z4107⟩,⟨⟨(R (R (R Z916 u66 66) u84 84) u90 90),(R (R Z5292 u48 48) u112 112),(R (R (R Z916 u66 66) u84 84) u90 90),(R (R (R Z916 u66 66) u84 84) u90 90)⟩,⟨(R (R Z1974 u110 110) u118 118),Z7064,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4420 u127 127)⟩⟩,⟨⟨⟨Z293,(R Z4900 u127 127),Z293,Z293⟩,⟨Z1198,(R (R Z5490 u48 48) u112 112),Z1198,Z1198⟩,⟨(R Z2239 u75 75),(R Z7292 u75 75),(R Z2239 u75 75),(R Z2239 u75 75)⟩,Z3517⟩,⟨⟨(R (R Z491 u66 66) u90 90),(R (R (R Z5039 u48 48) u112 112) u120 120),(R (R Z491 u66 66) u90 90),(R (R Z491 u66 66) u90 90)⟩,⟨Z1569,(R (R (R Z5735 u48 48) u112 112) u120 120),Z1569,Z1569⟩,⟨(R u121 Z2550 121),Z7622,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3763⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5172 u48 48) u84 84) u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1824,(R Z6891 u28 28),Z1824,Z1824⟩,⟨(R (R (R Z2717 u84 84) u120 120) u124 124),Z7777,(R (R (R Z2717 u84 84) u120 120) u124 124),(R (R (R Z2717 u84 84) u120 120) u124 124)⟩,(R (R Z4184 u84 84) u124 124)⟩,⟨⟨(R Z969 u67 67),(R Z5328 u90 90),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u71 Z2016 71),Z7140,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z3032 57),(R (R Z4649 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u71 Z324 71),Z4927,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1279 121),(R Z5548 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2277,(R Z7413 u28 28),Z2277,Z2277⟩,Z3575⟩,⟨⟨Z588,(R Z5069 u84 84),Z588,Z588⟩,⟨(R u128 (R u96 Z1641 96) 128),(R (R Z5789 u48 48) u112 112),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2623,Z7673,Z2623,Z2623⟩,Z3825⟩,⟨⟨Z785,(R Z5196 u90 90),Z785,Z785⟩,⟨(R u98 (R u68 Z1860 68) 98),Z6926,(R u98 (R u68 Z1860 68) 98),(R u98 (R u68 Z1860 68) 98)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7825,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R Z4275 u90 90)⟩,⟨⟨Z1060,(R Z5363 u90 90),Z1060,Z1060⟩,⟨(R (R Z2077 u112 112) u120 120),(R (R Z7178 u28 28) u75 75),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,Z3319,(R Z4700 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4719 u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1073,(R (R (R Z5375 u48 48) u90 90) u112 112),Z1073,Z1073⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z7191 u75 75),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,Z3337⟩,⟨⟨(R u71 Z332 71),(R Z4934 u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5566 u48 48) u112 112),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2294 u112 112) u124 124),Z7442,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,Z3610⟩,⟨⟨(R Z595 u75 75),(R (R Z5074 u84 84) u90 90),(R Z595 u75 75),(R Z595 u75 75)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R (R Z5799 u48 48) u112 112) u120 120),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2642,Z7681,Z2642,Z2642⟩,Z3830⟩,⟨⟨(R u96 Z798 96),(R Z5204 u90 90),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1879,Z6941,Z1879,Z1879⟩,⟨Z2827,Z7832,Z2827,Z2827⟩,(R (R (R Z4288 u48 48) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4792 u48 48) u90 90) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R (R (R Z5400 u48 48) u90 90) u112 112) u120 120),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R (R (R Z2157 u34 34) u46 46) u58 58),(R Z7245 u75 75),(R (R (R Z2157 u34 34) u46 46) u58 58),(R (R (R Z2157 u34 34) u46 46) u58 58)⟩,Z3413⟩,⟨⟨(R u71 Z368 71),(R Z4963 u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1393 u75 75),Z5668,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2401,Z7485,Z2401,Z2401⟩,Z3672⟩,⟨⟨Z649,(R Z5105 u84 84),Z649,Z649⟩,⟨(R u98 Z1746 98),(R (R (R Z5842 u48 48) u112 112) u127 127),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2661,Z7719,Z2661,Z2661⟩,Z3875⟩,⟨⟨(R u65 Z856 65),(R Z5234 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1923,Z7036,Z1923,Z1923⟩,Z2888,(R Z4367 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4865 u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1165 71),Z5426,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2212,(R Z7275 u75 75),Z2212,Z2212⟩,Z3470⟩,⟨⟨Z456,Z5017,Z456,Z456⟩,⟨(R Z1499 u125 125),(R Z5702 u120 120),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u57 Z2518 57),(R Z7591 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3733⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R (R Z5141 u48 48) u84 84) u112 112),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1797,(R (R Z5868 u124 124) u127 127),Z1797,Z1797⟩,⟨Z2678,(R Z7753 u28 28),Z2678,Z2678⟩,(R (R Z4128 u84 84) u90 90)⟩,⟨⟨Z935,(R (R (R Z5297 u48 48) u112 112) u127 127),Z935,Z935⟩,⟨(R u7 Z1987 7),Z7078,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2962 121),(R Z4548 u124 124)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4911 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1207 u32 32),(R Z5504 u124 124),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2245,Z7303,Z2245,Z2245⟩,Z3528⟩,⟨⟨Z517,(R Z5046 u127 127),Z517,Z517⟩,⟨(R u96 Z1580 96),(R (R Z5761 u48 48) u112 112),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7629,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3784⟩,⟨⟨(R u71 Z740 71),(R (R (R (R Z5177 u48 48) u84 84) u112 112) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u98 Z1846 98),Z6897,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2735,Z7783,Z2735,Z2735⟩,Z4239⟩,⟨⟨(R Z992 u28 28),(R Z5336 u90 90),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u71 Z2023 71),Z7158,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z3060 121),(R (R Z4659 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4744 u48 48) u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1077,(R (R Z5380 u90 90) u124 124),Z1077,Z1077⟩,⟨(R u57 Z2095 57),(R Z7196 u75 75),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3373⟩,⟨⟨(R u7 Z337 7),(R Z4940 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1363 u28 28),(R (R (R Z5570 u48 48) u112 112) u124 124),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7457,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3642⟩,⟨⟨Z625,(R (R Z5082 u84 84) u90 90),Z625,Z625⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z5811 u120 120),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2646,(R Z7693 u28 28),Z2646,Z2646⟩,Z3837⟩,⟨⟨(R u1 Z814 1),Z5208,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1899,Z6969,Z1899,Z1899⟩,⟨Z2850,Z7837,Z2850,Z2850⟩,(R (R Z4303 u90 90) u120 120)⟩⟩,⟨⟨⟨(R u68 Z185 68),(R (R Z4797 u90 90) u124 124),(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R u7 Z1135 7),(R (R Z5405 u90 90) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u98 Z2164 98),(R (R Z7252 u28 28) u75 75),(R u98 Z2164 98),(R u98 Z2164 98)⟩,Z3424⟩,⟨⟨(R u1 Z392 1),Z4973,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u30 Z1449 30),Z5683,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R Z2425 u48 48),(R Z7512 u28 28),(R Z2425 u48 48),(R Z2425 u48 48)⟩,Z3689⟩,⟨⟨Z653,(R Z5110 u84 84),Z653,Z653⟩,⟨(R u98 Z1755 98),(R (R (R Z5846 u48 48) u112 112) u127 127),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2665,Z7725,Z2665,Z2665⟩,Z3883⟩,⟨⟨Z877,(R (R Z5270 u48 48) u112 112),Z877,Z877⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z7044 u75 75),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R (R Z2904 u54 54) u64 64),(R (R Z4396 u48 48) u112 112)⟩⟩,⟨⟨⟨Z268,(R (R Z4876 u48 48) u112 112),Z268,Z268⟩,⟨(R u71 Z1172 71),(R (R Z5457 u48 48) u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2221,(R Z7283 u75 75),Z2221,Z2221⟩,Z3498⟩,⟨⟨Z462,(R (R Z5022 u48 48) u112 112),Z462,Z462⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5710 u48 48) u112 112),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u121 Z2535 121),(R Z7595 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3739⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5150 u48 48) u84 84) u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1813 u67 67),(R Z6884 u75 75),(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨Z2682,(R Z7759 u28 28),Z2682,Z2682⟩,(R Z4168 u84 84)⟩,⟨⟨Z943,(R Z5313 u90 90),Z943,Z943⟩,⟨(R u7 Z1995 7),Z7113,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3019 57),(R Z4587 u127 127)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4916 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1235,(R (R Z5525 u48 48) u112 112),Z1235,Z1235⟩,⟨Z2256,Z7341,Z2256,Z2256⟩,Z3548⟩,⟨⟨Z547,(R Z5053 u127 127),Z547,Z547⟩,⟨(R u96 Z1585 96),(R (R Z5769 u48 48) u112 112),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u98 Z2589 98),(R Z7648 u28 28),(R u98 Z2589 98),(R u98 Z2589 98)⟩,Z3801⟩,⟨⟨(R Z754 u75 75),(R (R Z5184 u84 84) u120 120),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨(R u68 Z1851 68),(R Z6906 u75 75),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7790,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4256 u90 90)⟩,⟨⟨Z1044,(R Z5353 u90 90),Z1044,Z1044⟩,⟨Z2042,Z7166,Z2042,Z2042⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z4671 u48 48) u112 112) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4749 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1099 u54 54),(R (R Z5387 u90 90) u120 120),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u121 Z2119 121),(R Z7200 u75 75),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3380⟩,⟨⟨(R u7 Z344 7),(R Z4946 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1376,(R Z5574 u120 120),Z1376,Z1376⟩,⟨Z2332,Z7470,Z2332,Z2332⟩,Z3649⟩,⟨⟨Z631,(R (R (R Z5086 u84 84) u90 90) u124 124),Z631,Z631⟩,⟨(R u65 Z1701 65),(R (R (R Z5820 u48 48) u112 112) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2651,Z7701,Z2651,Z2651⟩,Z3859⟩,⟨⟨(R u65 Z840 65),Z5223,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1905,(R Z6999 u28 28),Z1905,Z1905⟩,⟨(R (R Z2872 u120 120) u127 127),Z7842,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩,Z4325⟩⟩,⟨⟨⟨(R (R u68 (R (R Z191 u66 66) u67 67) 68) u84 84),(R (R Z4819 u48 48) u112 112),(R (R u68 (R (R Z191 u66 66) u67 67) 68) u84 84),(R (R u68 (R (R Z191 u66 66) u67 67) 68) u84 84)⟩,⟨(R u7 Z1143 7),(R (R Z5409 u90 90) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2189,(R Z7258 u75 75),Z2189,Z2189⟩,Z3430⟩,⟨⟨(R u65 Z422 65),(R Z4978 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1473 u61 61),(R (R Z5689 u48 48) u112 112),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2449 u112 112),Z7564,(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3694⟩,⟨⟨Z663,(R (R Z5114 u84 84) u127 127),Z663,Z663⟩,⟨(R u98 (R Z1763 u66 66) 98),(R (R (R (R Z5850 u48 48) u112 112) u120 120) u124 124),(R u98 (R Z1763 u66 66) 98),(R u98 (R Z1763 u66 66) 98)⟩,⟨Z2670,Z7729,Z2670,Z2670⟩,(R Z4047 u127 127)⟩,⟨⟨(R (R (R Z911 u66 66) u84 84) u90 90),(R Z5282 u120 120),(R (R (R Z911 u66 66) u84 84) u90 90),(R (R (R Z911 u66 66) u84 84) u90 90)⟩,⟨Z1954,Z7061,Z1954,Z1954⟩,(R u57 Z2945 57),(R Z4412 u120 120)⟩⟩,⟨⟨⟨Z287,(R (R (R Z4886 u48 48) u112 112) u120 120),Z287,Z287⟩,⟨Z1189,(R (R Z5481 u48 48) u112 112),Z1189,Z1189⟩,⟨Z2236,(R Z7288 u75 75),Z2236,Z2236⟩,Z3505⟩,⟨⟨Z479,(R (R Z5036 u48 48) u112 112),Z479,Z479⟩,⟨Z1553,(R (R Z5732 u48 48) u112 112),Z1553,Z1553⟩,⟨(R u121 Z2544 121),Z7613,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3754⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5165 u48 48) u84 84) u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1817 u67 67),Z6888,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2686,(R Z7764 u28 28),Z2686,Z2686⟩,(R (R Z4177 u84 84) u120 120)⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z5323 u90 90),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u71 Z2010 71),(R Z7132 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z3029 57),(R Z4620 u127 127)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4921 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1274 121),(R Z5530 u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2264 u48 48),Z7383,(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3568⟩,⟨⟨(R u68 Z583 68),(R Z5065 u84 84),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1637 96),(R (R (R Z5773 u48 48) u112 112) u127 127),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2613,Z7659,Z2613,Z2613⟩,Z3818⟩,⟨⟨(R (R Z782 u32 32) u48 48),(R (R (R Z5192 u84 84) u124 124) u127 127),(R (R Z782 u32 32) u48 48),(R (R Z782 u32 32) u48 48)⟩,⟨(R u98 (R u68 Z1857 68) 98),(R Z6913 u75 75),(R u98 (R u68 Z1857 68) 98),(R u98 (R u68 Z1857 68) 98)⟩,⟨Z2764,Z7819,Z2764,Z2764⟩,(R Z4269 u90 90)⟩,⟨⟨Z1054,(R (R Z5360 u90 90) u120 120),Z1054,Z1054⟩,⟨(R Z2055 u48 48),Z7172,(R Z2055 u48 48),(R Z2055 u48 48)⟩,(R (R Z3233 u61 61) u64 64),(R Z4684 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4765 u84 84) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1114,(R (R Z5396 u90 90) u127 127),Z1114,Z1114⟩,⟨(R u121 Z2126 121),(R Z7236 u75 75),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3386⟩,⟨⟨(R u71 Z364 71),(R (R Z4950 u90 90) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1389,(R (R Z5584 u120 120) u124 124),Z1389,Z1389⟩,⟨(R (R Z2342 u110 110) u125 125),Z7479,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3661⟩,⟨⟨Z641,(R (R (R Z5095 u48 48) u84 84) u112 112),Z641,Z641⟩,⟨(R u98 Z1740 98),(R (R Z5838 u48 48) u112 112),(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨Z2657,Z7714,Z2657,Z2657⟩,Z3863⟩,⟨⟨(R u65 Z849 65),Z5230,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1919,Z7027,Z1919,Z1919⟩,⟨(R (R Z2876 u120 120) u127 127),Z7848,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,Z4355⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4852 u48 48) u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1149 7),(R (R (R Z5415 u90 90) u120 120) u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2202,(R Z7262 u75 75),Z2202,Z2202⟩,Z3446⟩,⟨⟨Z440,(R Z4999 u120 120),Z440,Z440⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5695 u120 120),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2453 u127 127),(R Z7578 u28 28),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3710⟩,⟨⟨Z683,(R Z5134 u84 84),Z683,Z683⟩,⟨Z1790,(R Z5855 u124 124),Z1790,Z1790⟩,⟨Z2674,(R Z7739 u28 28),Z2674,Z2674⟩,(R Z4111 u120 120)⟩,⟨⟨Z917,(R (R Z5293 u48 48) u112 112),Z917,Z917⟩,⟨Z1977,Z7066,Z1977,Z1977⟩,(R u121 Z2955 121),(R (R Z4485 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z4904 u84 84),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1201,(R (R (R Z5491 u48 48) u112 112) u120 120),Z1201,Z1201⟩,⟨(R Z2240 u75 75),Z7298,(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3519⟩,⟨⟨(R (R Z492 u66 66) u90 90),(R (R (R Z5040 u48 48) u112 112) u124 124),(R (R Z492 u66 66) u90 90),(R (R Z492 u66 66) u90 90)⟩,⟨Z1571,(R (R (R Z5736 u48 48) u112 112) u124 124),Z1571,Z1571⟩,⟨(R u121 Z2551 121),Z7625,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3775⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5173 u48 48) u84 84) u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1835,Z6892,Z1835,Z1835⟩,⟨(R (R (R Z2718 u84 84) u120 120) u124 124),Z7778,(R (R (R Z2718 u84 84) u120 120) u124 124),(R (R (R Z2718 u84 84) u120 120) u124 124)⟩,(R (R Z4187 u84 84) u127 127)⟩,⟨⟨Z971,(R Z5330 u90 90),Z971,Z971⟩,⟨(R u71 Z2018 71),Z7143,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3033 57),(R (R Z4651 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u71 Z325 71),Z4928,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1280 121),(R (R Z5552 u48 48) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2283,Z7421,Z2283,Z2283⟩,Z3579⟩,⟨⟨(R u68 Z589 68),(R (R Z5070 u84 84) u120 120),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5793 u120 120),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2632,Z7674,Z2632,Z2632⟩,Z3826⟩,⟨⟨(R u96 Z787 96),(R Z5198 u90 90),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R u68 Z1862 68),Z6927,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7826,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,(R Z4283 u90 90)⟩,⟨⟨Z1064,(R Z5365 u90 90),Z1064,Z1064⟩,⟨(R Z2078 u112 112),(R Z7179 u75 75),(R Z2078 u112 112),(R Z2078 u112 112)⟩,Z3321,(R Z4704 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4734,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1074,(R Z5377 u90 90),Z1074,Z1074⟩,⟨Z2083,(R (R Z7192 u28 28) u75 75),Z2083,Z2083⟩,Z3339⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4935 u124 124),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1341,(R (R Z5567 u48 48) u112 112),Z1341,Z1341⟩,⟨Z2295,Z7443,Z2295,Z2295⟩,Z3611⟩,⟨⟨Z599,(R (R Z5078 u84 84) u90 90),Z599,Z599⟩,⟨(R u96 (R Z1653 u94 94) 96),(R (R (R Z5800 u48 48) u112 112) u124 124),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2643,Z7683,Z2643,Z2643⟩,Z3831⟩,⟨⟨(R u96 Z801 96),(R (R Z5205 u90 90) u120 120),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1893,Z6942,Z1893,Z1893⟩,⟨Z2830,Z7834,Z2830,Z2830⟩,(R Z4291 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4794 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R (R (R Z5401 u48 48) u90 90) u112 112) u124 124),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7246 u75 75),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3415⟩,⟨⟨(R u71 Z370 71),(R Z4965 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u96 Z1426 96),(R Z5669 u120 120),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2413,Z7488,Z2413,Z2413⟩,Z3674⟩,⟨⟨Z650,(R Z5107 u84 84),Z650,Z650⟩,⟨(R u98 Z1749 98),(R (R Z5843 u48 48) u112 112),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2662,Z7721,Z2662,Z2662⟩,Z3880⟩,⟨⟨Z859,(R (R Z5251 u48 48) u112 112),Z859,Z859⟩,⟨Z1924,(R Z7037 u75 75),Z1924,Z1924⟩,Z2897,Z4387⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4866 u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1167 71),(R (R Z5447 u48 48) u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2216,(R Z7276 u75 75),Z2216,Z2216⟩,Z3471⟩,⟨⟨Z459,(R Z5018 u120 120),Z459,Z459⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5704 u127 127),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u57 Z2521 57),(R Z7592 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3735⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5143 u84 84),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1799,(R (R Z5869 u120 120) u124 124),Z1799,Z1799⟩,⟨Z2679,(R Z7754 u28 28),Z2679,Z2679⟩,(R Z4144 u84 84)⟩,⟨⟨Z938,(R Z5300 u120 120),Z938,Z938⟩,⟨(R u7 Z1990 7),Z7080,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2963 121),(R (R Z4561 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4912 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u96 Z1210 96),(R Z5505 u127 127),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2246,Z7304,Z2246,Z2246⟩,Z3545⟩,⟨⟨Z518,Z5047,Z518,Z518⟩,⟨(R u96 Z1581 96),Z5763,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R Z2584 u34 34) u58 58),Z7630,(R (R Z2584 u34 34) u58 58),(R (R Z2584 u34 34) u58 58)⟩,Z3786⟩,⟨⟨(R u71 Z745 71),(R Z5178 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u98 Z1847 98),Z6898,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7785,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4243 u120 120)⟩,⟨⟨(R (R Z994 u4 4) u28 28),(R (R Z5337 u90 90) u120 120),(R (R Z994 u4 4) u28 28),(R (R Z994 u4 4) u28 28)⟩,⟨Z2024,Z7161,Z2024,Z2024⟩,(R (R Z3069 u124 124) u127 127),(R (R (R Z4663 u48 48) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4746,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u30 Z1078 30),(R (R Z5381 u90 90) u127 127),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u121 Z2112 121),(R Z7197 u75 75),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3375⟩,⟨⟨(R u7 Z338 7),(R Z4942 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1364 u28 28),(R (R (R Z5571 u48 48) u112 112) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7459,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3644⟩,⟨⟨Z626,(R (R Z5083 u84 84) u90 90),Z626,Z626⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R Z5817 u48 48) u112 112),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2647,(R Z7695 u28 28),Z2647,Z2647⟩,Z3840⟩,⟨⟨(R u1 Z817 1),(R (R Z5215 u48 48) u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1900,Z6988,Z1900,Z1900⟩,⟨Z2851,Z7838,Z2851,Z2851⟩,(R (R Z4304 u90 90) u120 120)⟩⟩,⟨⟨⟨(R (R u68 (R (R Z188 u66 66) u67 67) 68) u84 84),(R (R Z4798 u90 90) u127 127),(R (R u68 (R (R Z188 u66 66) u67 67) 68) u84 84),(R (R u68 (R (R Z188 u66 66) u67 67) 68) u84 84)⟩,⟨(R u7 Z1137 7),(R (R Z5406 u90 90) u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u98 Z2171 98),(R (R Z7253 u28 28) u75 75),(R u98 Z2171 98),(R u98 Z2171 98)⟩,Z3425⟩,⟨⟨(R u1 Z398 1),Z4975,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u30 Z1450 30),(R Z5684 u120 120),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2438,(R Z7527 u28 28),Z2438,Z2438⟩,Z3690⟩,⟨⟨Z654,(R Z5111 u84 84),Z654,Z654⟩,⟨(R u98 (R Z1760 u66 66) 98),(R (R (R Z5847 u48 48) u112 112) u120 120),(R u98 (R Z1760 u66 66) 98),(R u98 (R Z1760 u66 66) 98)⟩,⟨Z2666,Z7726,Z2666,Z2666⟩,Z3884⟩,⟨⟨Z879,(R Z5274 u120 120),Z879,Z879⟩,⟨(R (R (R Z1949 u34 34) u46 46) u54 54),(R Z7048 u75 75),(R (R (R Z1949 u34 34) u46 46) u54 54),(R (R (R Z1949 u34 34) u46 46) u54 54)⟩,(R u57 Z2939 57),Z4399⟩⟩,⟨⟨⟨Z269,(R (R Z4883 u48 48) u112 112),Z269,Z269⟩,⟨(R u71 Z1174 71),(R (R Z5466 u48 48) u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2223,(R Z7285 u75 75),Z2223,Z2223⟩,Z3500⟩,⟨⟨Z467,Z5025,Z467,Z467⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5712,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u121 Z2538 121),(R Z7596 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3750⟩,⟨⟨(R u7 Z710 7),(R (R Z5154 u84 84) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1814 u67 67),Z6885,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2683,(R Z7761 u28 28),Z2683,Z2683⟩,(R Z4172 u84 84)⟩,⟨⟨Z958,(R Z5315 u90 90),Z958,Z958⟩,⟨(R u7 Z1996 7),Z7116,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3020 57),(R (R Z4596 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4917 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1239 57),Z5526,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2257,(R Z7358 u28 28),Z2257,Z2257⟩,Z3550⟩,⟨⟨Z550,(R (R Z5055 u120 120) u127 127),Z550,Z550⟩,⟨Z1590,(R (R Z5770 u48 48) u112 112),Z1590,Z1590⟩,⟨(R u98 Z2596 98),(R Z7650 u28 28),(R u98 Z2596 98),(R u98 Z2596 98)⟩,Z3803⟩,⟨⟨Z758,(R (R Z5185 u84 84) u124 124),Z758,Z758⟩,⟨Z1852,(R (R Z6907 u28 28) u75 75),Z1852,Z1852⟩,⟨(R Z2745 u61 61),Z7791,(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R Z4259 u90 90)⟩,⟨⟨Z1046,(R Z5355 u90 90),Z1046,Z1046⟩,⟨(R Z2052 u48 48),Z7167,(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64),Z4676⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4750 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1103,(R (R Z5389 u90 90) u127 127),Z1103,Z1103⟩,⟨(R u121 Z2121 121),(R (R Z7217 u28 28) u75 75),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3382⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R Z4947 u90 90),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨Z1378,(R Z5575 u124 124),Z1378,Z1378⟩,⟨Z2334,Z7472,Z2334,Z2334⟩,Z3651⟩,⟨⟨Z632,(R (R (R Z5087 u84 84) u90 90) u127 127),Z632,Z632⟩,⟨(R u65 Z1703 65),(R (R (R Z5821 u48 48) u112 112) u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2652,Z7702,Z2652,Z2652⟩,Z3860⟩,⟨⟨(R u65 Z843 65),Z5224,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1909,Z7016,Z1909,Z1909⟩,⟨(R (R Z2873 u120 120) u127 127),Z7844,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩,Z4337⟩⟩,⟨⟨⟨(R (R u68 (R Z192 u67 67) 68) u84 84),(R Z4824 u124 124),(R (R u68 (R Z192 u67 67) 68) u84 84),(R (R u68 (R Z192 u67 67) 68) u84 84)⟩,⟨(R u7 Z1145 7),(R (R Z5410 u90 90) u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2194,(R Z7259 u75 75),Z2194,Z2194⟩,Z3441⟩,⟨⟨(R u65 Z430 65),(R (R Z4995 u48 48) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1484,(R (R (R Z5690 u48 48) u112 112) u120 120),Z1484,Z1484⟩,⟨(R (R Z2450 u112 112) u127 127),Z7566,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,Z3696⟩,⟨⟨(R u30 Z669 30),(R Z5128 u84 84),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1765,(R (R (R (R Z5851 u48 48) u112 112) u120 120) u127 127),Z1765,Z1765⟩,⟨Z2671,Z7730,Z2671,Z2671⟩,(R Z4060 u90 90)⟩,⟨⟨(R (R Z913 u66 66) u84 84),(R Z5284 u127 127),(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨(R u98 Z1957 98),Z7062,(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R u57 Z2946 57),(R Z4416 u124 124)⟩⟩,⟨⟨⟨Z288,(R (R (R Z4887 u48 48) u112 112) u124 124),Z288,Z288⟩,⟨Z1194,(R (R Z5488 u48 48) u112 112),Z1194,Z1194⟩,⟨(R Z2237 u75 75),(R Z7289 u75 75),(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3506⟩,⟨⟨(R (R Z487 u66 66) u90 90),(R (R Z5037 u48 48) u112 112),(R (R Z487 u66 66) u90 90),(R (R Z487 u66 66) u90 90)⟩,⟨Z1566,(R (R Z5733 u48 48) u112 112),Z1566,Z1566⟩,⟨(R u121 Z2547 121),Z7616,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3756⟩,⟨⟨(R u7 Z719 7),(R Z5168 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1818,Z6889,Z1818,Z1818⟩,⟨Z2695,(R Z7766 u28 28),Z2695,Z2695⟩,(R (R Z4179 u84 84) u120 120)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z5324 u90 90) u120 120),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u71 Z2012 71),(R Z7133 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z3030 57),(R (R Z4624 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4923,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1276 121),(R (R Z5535 u48 48) u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2270,Z7388,Z2270,Z2270⟩,Z3570⟩,⟨⟨(R u68 Z586 68),(R (R (R Z5066 u48 48) u84 84) u112 112),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z5780 u120 120),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2619,Z7669,Z2619,Z2619⟩,Z3823⟩,⟨⟨(R (R Z783 u32 32) u48 48),(R Z5193 u90 90),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨(R u98 Z1858 98),(R Z6915 u75 75),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7821,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,(R Z4271 u90 90)⟩,⟨⟨Z1056,(R (R Z5361 u90 90) u124 124),Z1056,Z1056⟩,⟨Z2057,(R Z7173 u75 75),Z2057,Z2057⟩,(R (R Z3234 u61 61) u64 64),(R Z4691 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4768 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1123 u94 94),(R (R (R Z5397 u48 48) u90 90) u112 112),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2128 121),(R Z7239 u75 75),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3388⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R (R Z4951 u90 90) u127 127),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R Z1390 u75 75),(R (R Z5585 u120 120) u127 127),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7481,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3663⟩,⟨⟨Z644,(R (R Z5099 u84 84) u120 120),Z644,Z644⟩,⟨(R u98 Z1741 98),(R (R Z5839 u48 48) u112 112),(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨Z2658,Z7716,Z2658,Z2658⟩,Z3864⟩,⟨⟨(R u65 Z851 65),Z5231,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1920,Z7029,Z1920,Z1920⟩,⟨(R Z2877 u127 127),Z7849,(R Z2877 u127 127),(R Z2877 u127 127)⟩,Z4356⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4861 u48 48) u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1158 71),(R (R (R Z5417 u90 90) u124 124) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2204,(R Z7263 u75 75),Z2204,Z2204⟩,Z3447⟩,⟨⟨Z450,(R (R Z5005 u48 48) u112 112),Z450,Z450⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5696 u124 124),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2507,Z7586,Z2507,Z2507⟩,Z3713⟩,⟨⟨Z689,(R (R Z5135 u84 84) u120 120),Z689,Z689⟩,⟨Z1791,(R (R Z5860 u120 120) u124 124),Z1791,Z1791⟩,⟨Z2675,(R Z7749 u28 28),Z2675,Z2675⟩,(R Z4116 u124 124)⟩,⟨⟨Z924,(R (R Z5294 u48 48) u112 112),Z924,Z924⟩,⟨(R u7 Z1981 7),Z7075,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2956 121),(R (R Z4488 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z295 u66 66),(R Z4906 u84 84),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R Z1203 u32 32),(R (R (R Z5492 u48 48) u112 112) u124 124),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2241 u75 75),Z7300,(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3522⟩,⟨⟨Z503,(R (R (R Z5041 u48 48) u112 112) u127 127),Z503,Z503⟩,⟨Z1572,(R (R (R Z5737 u48 48) u112 112) u127 127),Z1572,Z1572⟩,⟨Z2556,Z7626,Z2556,Z2556⟩,Z3776⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5174 u48 48) u84 84) u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1839 u34 34),Z6894,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨Z2719,Z7779,Z2719,Z2719⟩,(R Z4192 u90 90)⟩,⟨⟨Z974,(R (R (R Z5333 u48 48) u90 90) u112 112),Z974,Z974⟩,⟨(R u71 Z2019 71),Z7152,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3034 57),(R (R Z4653 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u71 Z326 71),(R (R Z4930 u48 48) u112 112),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1282 u90 90),(R Z5556 u120 120),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2289 u112 112) u124 124),Z7429,(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,Z3591⟩,⟨⟨(R u68 Z590 68),(R (R Z5071 u84 84) u124 124),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1649 96),(R (R Z5796 u48 48) u112 112),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2634,Z7676,Z2634,Z2634⟩,Z3827⟩,⟨⟨(R u96 Z790 96),(R Z5199 u90 90),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u68 Z1863 68),Z6928,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2771 u125 125),Z7828,(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R Z4284 u90 90)⟩,⟨⟨Z1067,(R (R (R Z5366 u48 48) u90 90) u112 112),Z1067,Z1067⟩,⟨(R Z2079 u120 120),(R Z7183 u75 75),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3326,(R Z4711 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29328 ok29328)
