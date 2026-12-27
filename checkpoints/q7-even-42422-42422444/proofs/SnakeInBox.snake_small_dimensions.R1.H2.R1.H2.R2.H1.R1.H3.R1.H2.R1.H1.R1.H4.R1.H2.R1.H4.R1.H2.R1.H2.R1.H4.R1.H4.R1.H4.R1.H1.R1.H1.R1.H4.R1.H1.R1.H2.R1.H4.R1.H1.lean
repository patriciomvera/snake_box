import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1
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
private def s22494 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1053947873035026443) (lf 90117) (lf 90117)) (node (lf 15369281669) (lf 864790090273521716) (lf 15369281669) (lf 15369281669)) (node (lf 16174948559) (lf 1103503964563554326) (lf 16174948559) (lf 16174948559)) (lf 8121147479)) (node (node (lf 1400971) (lf 1117024658043895920) (lf 1400971) (lf 1400971)) (node (lf 4228243495) (lf 8412580088802280210486) (lf 4228243495) (lf 4228243495)) (node (lf 14832853205) (lf 8191246163922941165590) (lf 14832853205) (lf 14832853205)) (lf 3162391)) (node (node (lf 46732801122323) (lf 9371900838335818137628) (lf 46732801122323) (lf 46732801122323)) (node (lf 106115288719541) (lf 9150666030031676768320) (lf 106115288719541) (lf 106115288719541)) (lf 130307497681093) (lf 3506533)) (node (node (lf 990879889489035404) (lf 119858310889516) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 15369674949) (lf 1080983764853276758) (lf 15369674949) (lf 15369674949)) (lf 69826572574823) (lf 1144000076319801372))) (node (node (node (lf 1335431) (lf 16644104312) (lf 1335431) (lf 1335431)) (node (lf 11879637157) (lf 131953475846196) (lf 11879637157) (lf 11879637157)) (node (lf 981901281160872082) (lf 8191029983444245594120) (lf 981901281160872082) (lf 981901281160872082)) (lf 206716307161192)) (node (node (lf 647179) (lf 9371720694350722990108) (lf 647179) (lf 647179)) (node (lf 12953460911) (lf 1116992771199778870) (lf 12953460911) (lf 12953460911)) (node (lf 69825364451407) (lf 972878685722574886) (lf 69825364451407) (lf 69825364451407)) (lf 3260711)) (node (node (lf 99516339626117) (lf 8634103132980131954716) (lf 99516339626117) (lf 99516339626117)) (node (lf 16711688377) (lf 16643981398) (lf 16711688377) (lf 16711688377)) (lf 8781695141208057757862) (lf 3391859)) (node (node (lf 53328528793629) (lf 9371900847131911159852) (lf 53328528793629) (lf 53328528793629)) (node (lf 13893198019) (lf 9150639022727563657306) (lf 13893198019) (lf 13893198019)) (lf 131407411994799) (lf 1053936877918584839))) (node (node (node (lf 4630814725) (lf 1144030862645379156) (lf 4630814725) (lf 4630814725)) (node (lf 828759099600830600) (lf 1116991671688151092) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 52232641470487) (lf 8559982881516640485388) (lf 52232641470487) (lf 52232641470487)) (lf 1720444884563509310)) (node (node (lf 1187857) (lf 819740899860201500) (lf 1187857) (lf 1187857)) (node (lf 12282405043) (lf 136352327729216) (lf 12282405043) (lf 12282405043)) (node (lf 53332287299617) (lf 972885284000301124) (lf 53332287299617) (lf 53332287299617)) (lf 3162439)) (node (node (lf 12416458901) (lf 8043591158634331406380) (lf 12416458901) (lf 12416458901)) (node (lf 69823216672815) (lf 131956697071716) (lf 69823216672815) (lf 69823216672815)) (lf 16712016101) (lf 3408255)) (node (node (lf 12953329809) (lf 8486511174787770613804) (lf 12953329809) (lf 12953329809)) (node (lf 14832771269) (lf 9372026978707803340900) (lf 14832771269) (lf 14832771269)) (lf 132507192074449) (lf 981883683873701940))) (node (node (node (lf 1368199) (lf 1080983764853276683) (lf 1368199) (lf 1368199)) (node (lf 3288703019) (lf 8634103146174271488052) (lf 3288703019) (lf 3288703019)) (node (lf 1794139) (lf 8560199054298754662412) (lf 1794139) (lf 1794139)) (lf 3383707)) (node (node (lf 14027071633) (lf 10469687324) (lf 14027071633) (lf 14027071633)) (node (lf 9002839869819446395028) (lf 8634058116775067467840) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6913024067) (lf 8191327255104513048646) (lf 6913024067) (lf 6913024067)) (lf 3424599)) (node (node (lf 14698127515) (lf 8855256905078282829868) (lf 14698127515) (lf 14698127515)) (node (lf 13356277955) (lf 1117009263874195540) (lf 13356277955) (lf 13356277955)) (lf 1071986469458493610) (lf 10470121500)) (node (node (lf 55528894341157) (lf 9150666019036560490540) (lf 55528894341157) (lf 55528894341157)) (node (lf 7449731143) (lf 1103463281961631756) (lf 7449731143) (lf 7449731143)) (lf 2007251) (lf 12214919222)))) (node (node (node (node (lf 155659) (lf 1144019866924613643) (lf 155659) (lf 155659)) (node (lf 125906229436549) (lf 8486367063997741006900) (lf 125906229436549) (lf 125906229436549)) (node (lf 132506252353681) (lf 1103500666968145956) (lf 132506252353681) (lf 132506252353681)) (lf 8523800631)) (node (node (lf 9731940485) (lf 6715389547731715719196) (lf 9731940485) (lf 9731940485)) (node (lf 11879702695) (lf 125356540198966) (lf 11879702695) (lf 11879702695)) (node (lf 1843421) (lf 999887084515213344) (lf 1843421) (lf 1843421)) (lf 3293463)) (node (node (lf 83418980840616371454885892) (lf 1116978477548617756) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12953526455) (lf 123159530176596) (lf 12953526455) (lf 12953526455)) (lf 9003074083391570215076) (lf 3391851)) (node (node (lf 2080595991) (lf 128654404042796) (lf 2080595991) (lf 2080595991)) (node (lf 1026937276495052932) (lf 1117021358502264918) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 110620845065368920025317422) (lf 810742494416699403))) (node (node (node (lf 1335443) (lf 17046790270) (lf 1335443) (lf 1335443)) (node (lf 11879637129) (lf 8265096207105371308084) (lf 11879637129) (lf 11879637129)) (node (lf 1531270608053633044) (lf 891813890416492552) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 136904835801273)) (node (node (lf 1433745) (lf 7822230220953321111580) (lf 1433745) (lf 1433745)) (node (lf 11879686289) (lf 8634112154473037873206) (lf 11879686289) (lf 11879686289)) (node (lf 140202699612367) (lf 8191327237512327004198) (lf 140202699612367) (lf 140202699612367)) (lf 3309867)) (node (node (lf 7822230220957683957892) (lf 8855473069064303984668) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1458346) (lf 126458467762266) (lf 1458346) (lf 1458346)) (lf 1908841) (lf 3375481)) (node (node (lf 10625756950164884652048) (lf 1053936877918928940) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15772246211) (lf 8486529217773582450784) (lf 15772246211) (lf 15772246211)) (lf 9372026984762366017710) (lf 1144008871808172043))) (node (node (node (lf 11074117765) (lf 125351037157387) (lf 11074117765) (lf 11074117765)) (node (lf 1044936280432214152) (lf 8486484157588052852788) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 103367511432038939215151126) (lf 7969741114352389636108) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 17114710238)) (node (node (lf 2214731785) (lf 105563585773596) (lf 2214731785) (lf 2214731785)) (node (lf 1499315) (lf 8265096213702441074752) (lf 1499315) (lf 1499315)) (node (lf 1585320401054597152) (lf 1071965575314260038) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3342663)) (node (node (lf 12416458889) (lf 8633886968994110799916) (lf 12416458889) (lf 12416458889)) (node (lf 35738356162593) (lf 131956831289446) (lf 35738356162593) (lf 35738356162593)) (lf 61030076801099) (lf 85770966892555)) (node (node (lf 2617548835) (lf 9371954890327439704108) (lf 2617548835) (lf 2617548835)) (node (lf 15906513037) (lf 9372026982006338224234) (lf 15906513037) (lf 15906513037)) (lf 1085498367919587504) (lf 1026919680147488820))) (node (node (node (lf 1188959098322862084) (lf 1053965465221333003) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 26941055082509) (lf 8855473082258443518004) (lf 26941055082509) (lf 26941055082509)) (node (lf 1558297154224209946) (lf 8191029990041315360788) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3260681)) (node (node (lf 1812127763) (lf 126454307012636) (lf 1812127763) (lf 1812127763)) (node (lf 34638307581975) (lf 8412724209487914467392) (lf 34638307581975) (lf 34638307581975)) (node (lf 15369789635) (lf 8781650096957661364312) (lf 15369789635) (lf 15369789635)) (lf 3473755)) (node (node (lf 1286173) (lf 7822284272944942678060) (lf 1286173) (lf 1286173)) (node (lf 13624729795) (lf 9371927890719907987540) (lf 13624729795) (lf 13624729795)) (lf 1941739) (lf 981870486713761803)) (node (node (lf 10773348927598900822020) (lf 100067638165556) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 16040730831) (lf 134699570151436) (lf 16040730831) (lf 16040730831)) (lf 2023603) (lf 1026920777309929483)))) (node (node (node (node (lf 548899) (lf 15033491552) (lf 548899) (lf 548899)) (node (lf 10846928735012479320070) (lf 9371810779537410097204) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 6107603027) (lf 134705745166440) (lf 6107603027) (lf 6107603027)) (lf 16712130791)) (node (node (lf 10537246853) (lf 774704903586414620) (lf 10537246853) (lf 10537246853)) (node (lf 16040452263) (lf 136351656640566) (lf 16040452263) (lf 16040452263)) (node (lf 1810589) (lf 8191327234213792120864) (lf 1810589) (lf 1810589)) (lf 3244321)) (node (node (lf 99516339626131) (lf 8855419025868775440412) (lf 99516339626131) (lf 99516339626131)) (node (lf 16711622839) (lf 136353669906516) (lf 16711622839) (lf 16711622839)) (lf 61029942616103) (lf 3244399)) (node (node (lf 6375858207) (lf 954857684774584364) (lf 6375858207) (lf 6375858207)) (node (lf 1035941177349128326) (lf 9371954915616207143002) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 132507192090799) (lf 11543085067))) (node (node (node (lf 1089541) (lf 1008922873824018516) (lf 1089541) (lf 1089541)) (node (lf 11879620745) (lf 9150539922645040398388) (lf 11879620745) (lf 11879620745)) (node (lf 9003002018649834406084) (lf 8191327221019652587528) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1121530463204868280)) (node (node (lf 1695883) (lf 8412526031313100505116) (lf 1695883) (lf 1695883)) (node (lf 12953460881) (lf 116561118134336) (lf 12953460881) (lf 12953460881)) (node (lf 1144037465621479582) (lf 972878686393663536) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3309873)) (node (node (lf 12282159251) (lf 9150666010240467468316) (lf 12282159251) (lf 12282159251)) (node (lf 11946770586) (lf 139652607492186) (lf 11946770586) (lf 11946770586)) (lf 66528037642341) (lf 3473785)) (node (node (lf 12953329823) (lf 8265123224305089069100) (lf 12953329823) (lf 12953329823)) (node (lf 14027415749) (lf 9371972933313251541088) (lf 14027415749) (lf 14027415749)) (lf 9372022478413690945710) (lf 864790093561856052))) (node (node (node (lf 13221798021) (lf 131948912230411) (lf 13221798021) (lf 13221798021)) (node (lf 11611234467) (lf 9371927873127721943092) (lf 11611234467) (lf 11611234467)) (node (lf 66526426882133) (lf 8560054939110678544396) (lf 66526426882133) (lf 66526426882133)) (lf 3195139)) (node (node (lf 5436088337) (lf 8265006121918684200988) (lf 5436088337) (lf 5436088337)) (node (lf 1466515) (lf 9150539929242110165056) (lf 1466515) (lf 1466515)) (node (lf 1013431976446263456) (lf 1071971072872398928) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3244369)) (node (node (lf 972878685320429716) (lf 7084369473998944649260) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 12953518240) (lf 136355146301546) (lf 12953518240) (lf 12953518240)) (lf 1630363545428901930) (lf 810733698323546119)) (node (node (lf 11208532131) (lf 9150611975841031946284) (lf 11208532131) (lf 11208532131)) (node (lf 1062970472298791052) (lf 1103469878763061256) (lf 1062970472298791052) (lf 1062970472298791052)) (lf 974947) (lf 1053941275965161483))) (node (node (node (lf 1187977) (lf 1080989262411497483) (lf 1187977) (lf 1187977)) (node (lf 95119232770189) (lf 9150639001836842729524) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510733373595) (lf 8191246162823429537812) (lf 121510733373595) (lf 121510733373595)) (lf 3195149)) (node (node (lf 12013707411) (lf 139648446742556) (lf 12013707411) (lf 12013707411)) (node (lf 11437512780695877238806) (lf 8855464081656258527296) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 15504007331) (lf 3408225)) (node (node (lf 2214830101) (lf 8412580083304722071596) (lf 2214830101) (lf 2214830101)) (node (lf 15235375299) (lf 8634103163766457532500) (lf 15235375299) (lf 15235375299)) (lf 16175177901) (lf 1026906483658555403)) (node (node (lf 99517413499043) (lf 8264961099116549947444) (lf 99517413499043) (lf 99517413499043)) (node (lf 14966972615) (lf 1103473178103300116) (lf 14966972615) (lf 14966972615)) (lf 1108019663920054450) (lf 12885426187)))) (node (node (node (node (lf 1204357) (lf 15435874315) (lf 1204357) (lf 1204357)) (node (lf 12282355879) (lf 123157382692916) (lf 12282355879) (lf 12282355879)) (node (lf 14295916739) (lf 1103509466550960216) (lf 14295916739) (lf 14295916739)) (lf 16577781943)) (node (node (lf 139275) (lf 8486276978811053899804) (lf 139275) (lf 139275)) (node (lf 11216124826914795126800) (lf 1026920777310191670) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 53332690001999) (lf 1044936279626416164) (lf 53332690001999) (lf 53332690001999)) (lf 3309861)) (node (node (lf 14295474325) (lf 8634085118581622439964) (lf 14295474325) (lf 14295474325)) (node (lf 1515701) (lf 15301640278) (lf 1515701) (lf 1515701)) (lf 108203214782563847118798886) (lf 3457393)) (node (node (lf 10671579287) (lf 8486457131592242069548) (lf 10671579287) (lf 10671579287)) (node (lf 58829979639883) (lf 9371972930014716657754) (lf 58829979639883) (lf 58829979639883)) (lf 140203907735759) (lf 94563771711499))) (node (node (node (lf 4630585349) (lf 1053958870097805396) (lf 4630585349) (lf 4630585349)) (node (lf 12416589961) (lf 1026919677798563892) (lf 12416589961) (lf 12416589961)) (node (lf 52232775721031) (lf 7305604284502109274124) (lf 52232775721031) (lf 52232775721031)) (lf 16376496348)) (node (node (lf 1433759) (lf 9150395794262824747036) (lf 1433759) (lf 1433759)) (node (lf 1466419) (lf 125357211287616) (lf 1466419) (lf 1466419)) (node (lf 1843297) (lf 8781650074967428808752) (lf 1843297) (lf 1843297)) (lf 3408183)) (node (node (lf 12416376981) (lf 7084360466799689891884) (lf 12416376981) (lf 12416376981)) (node (lf 434221) (lf 136354475212896) (lf 434221) (lf 434221)) (lf 136905372803303) (lf 3219847)) (node (node (lf 15100813469) (lf 8855419034664868462636) (lf 15100813469) (lf 15100813469)) (node (lf 15906463941) (lf 9150621013826612281444) (lf 15906463941) (lf 15906463941)) (lf 1657386792662138960) (lf 954862086109429812))) (node (node (node (lf 319495) (lf 1026940568519524363) (lf 319495) (lf 319495)) (node (lf 15771984035) (lf 8855446060660679245876) (lf 15771984035) (lf 15771984035)) (node (lf 15101272277) (lf 972878683977744396) (lf 15101272277) (lf 15101272277)) (lf 3350935)) (node (node (lf 11879456909) (lf 8855301932278463594524) (lf 11879456909) (lf 11879456909)) (node (lf 1387137825643986964) (lf 1026926274868330560) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 7181475939) (lf 1044957171689521246) (lf 7181475939) (lf 7181475939)) (lf 3424597)) (node (node (lf 1269787) (lf 8043600165833586163756) (lf 1269787) (lf 1269787)) (node (lf 4765294659) (lf 139654620758136) (lf 4765294659) (lf 4765294659)) (lf 131407411962027) (lf 864776899422322716)) (node (node (lf 15235113123) (lf 9150620983040286703660) (lf 15235113123) (lf 15235113123)) (node (lf 5436465223) (lf 1103490769484300296) (lf 5436465223) (lf 5436465223)) (lf 811059) (lf 1116991671687872523))) (node (node (node (lf 352267) (lf 1117021359509012586) (lf 352267) (lf 352267)) (node (lf 1062946280693858444) (lf 9372062981116543303732) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 999920078253867162) (lf 972878684648833046) (lf 999920078253867162) (lf 999920078253867162)) (lf 3293455)) (node (node (lf 14161207443) (lf 8412670146501176623132) (lf 14161207443) (lf 14161207443)) (node (lf 1107986675685277846) (lf 9150620994035402981440) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 55531981545509) (lf 3375461)) (node (node (lf 720662262378037388) (lf 9150449846254446313516) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1459221259480481796) (lf 9150639019429028773972) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 1957999) (lf 1080949681536499740)) (node (node (lf 11611185285) (lf 9150404814656219037748) (lf 11611185285) (lf 11611185285)) (node (lf 62128917192721) (lf 1103490770289606676) (lf 62128917192721) (lf 62128917192721)) (lf 2007221) (lf 105558888153099))))) (node (node (node (node (node (lf 155653) (lf 1080969471201902603) (lf 155653) (lf 155653)) (node (lf 99517413499013) (lf 8043645206227906461748) (lf 99517413499013) (lf 99517413499013)) (node (lf 16175079633) (lf 1103492970118201376) (lf 16175079633) (lf 16175079633)) (lf 8121147447)) (node (node (lf 1663115) (lf 1144046255204073483) (lf 1663115) (lf 1663115)) (node (lf 7449468967) (lf 8633941017687197483062) (lf 7449468967) (lf 7449468967)) (node (lf 1810651) (lf 8191327228716233981974) (lf 1810651) (lf 1810651)) (lf 3211543)) (node (node (lf 46732801187861) (lf 981870486714236956) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416639157) (lf 9372026958916594040896) (lf 12416639157) (lf 12416639157)) (lf 9003074085041039229124) (lf 3359079)) (node (node (lf 2214846487) (lf 123156845821996) (lf 2214846487) (lf 2214846487)) (node (lf 14295801989) (lf 1080987063388209238) (lf 14295801989) (lf 14295801989)) (lf 69826438324327) (lf 1144000075715018763))) (node (node (node (lf 1597575) (lf 16644137080) (lf 1597575) (lf 1597575)) (node (lf 12416508069) (lf 136351522422836) (lf 12416508069) (lf 12416508069)) (node (lf 48933972254741) (lf 8191102041038283653128) (lf 48933972254741) (lf 48933972254741)) (lf 206716307161176)) (node (node (lf 81605370723245044590002182) (lf 6715425576528734748700) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16174686383) (lf 1144014369366655030) (lf 16174686383) (lf 16174686383)) (node (lf 140202833862875) (lf 999900283486847014) (lf 140202833862875) (lf 140202833862875)) (lf 3309863)) (node (node (lf 117108525670533) (lf 8855464061865049227292) (lf 117108525670533) (lf 117108525670533)) (node (lf 16711688377) (lf 17046683734) (lf 16711688377) (lf 16711688377)) (lf 9076843046387410583718) (lf 3424627)) (node (node (lf 53328528777233) (lf 981879282807259180) (lf 53328528777233) (lf 53328528777233)) (node (lf 14698537163) (lf 9371999951612480929882) (lf 14698537163) (lf 14698537163)) (lf 140203773485263) (lf 1053936877918584843))) (node (node (node (lf 9463472261) (lf 1144030862041055243) (lf 9463472261) (lf 9463472261)) (node (lf 1044936280432230564) (lf 1144013269855027252) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 47834326425623) (lf 8781343810401557757964) (lf 47834326425623) (lf 47834326425623)) (lf 140204243271902)) (node (node (lf 1140957193) (lf 8412535038512355262492) (lf 1140957193) (lf 1140957193)) (node (lf 1482931) (lf 139650862661696) (lf 1482931) (lf 1482931)) (node (lf 1585320401457315920) (lf 936857586492899398) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3227975)) (node (node (lf 14563942549) (lf 8264952087519248678956) (lf 14563942549) (lf 14563942549)) (node (lf 69823216672799) (lf 136354743648356) (lf 69823216672799) (lf 69823216672799)) (lf 16712081641) (lf 3441023)) (node (node (lf 15101075617) (lf 8634085127377715462188) (lf 15101075617) (lf 15101075617)) (node (lf 15906513093) (lf 9372063007504822370404) (lf 15906513093) (lf 15906513093)) (lf 132507057856721) (lf 981883680853491723))) (node (node (node (lf 1630343) (lf 1117012563415990362) (lf 1630343) (lf 1630343)) (node (lf 26941055131661) (lf 8855464075059188760628) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232909905995) (lf 7969930265536739541004) (lf 52232909905995) (lf 52232909905995)) (lf 3178761)) (node (node (lf 14027202705) (lf 119857237147676) (lf 14027202705) (lf 14027202705)) (node (lf 1098977826827436180) (lf 8855419045659984740416) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 7181459491) (lf 8560262138778398425162) (lf 7181459491) (lf 7181459491)) (lf 3359067)) (node (node (lf 14698143899) (lf 9150404810258172526636) (lf 14698143899) (lf 14698143899)) (node (lf 13624713411) (lf 8412697198885266473044) (lf 13624713411) (lf 13624713411)) (lf 1062978719843958954) (lf 954848891969896476)) (node (node (lf 55528357404677) (lf 9372026947921477763116) (lf 55528357404677) (lf 55528357404677)) (node (lf 14027448523) (lf 1103464381473275916) (lf 14027448523) (lf 14027448523)) (lf 2007219) (lf 100064618528822)))) (node (node (node (node (lf 286731) (lf 14228185172) (lf 286731) (lf 286731)) (node (lf 8412526040113556504708) (lf 8633941016587685855284) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1080987069898670224) (lf 1103503965637296166) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 7986798647)) (node (node (lf 95118293082253) (lf 7084324429206577840156) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040468655) (lf 126456051843126) (lf 16040468655) (lf 16040468655)) (node (lf 15101304989) (lf 7674728328156437577760) (lf 15101304989) (lf 15101304989)) (lf 3195163)) (node (node (lf 10537312403) (lf 8265123215508996046876) (lf 10537312403) (lf 10537312403)) (node (lf 136902151184567) (lf 125358553464916) (lf 136902151184567) (lf 136902151184567)) (lf 9003074085041038983332) (lf 3441003)) (node (node (lf 4228112411) (lf 131952938975276) (lf 4228112411) (lf 4228112411)) (node (lf 12027664488512300269574) (lf 8412724223781565628506) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 132507192090855) (lf 864785695515344940))) (node (node (node (lf 1597587) (lf 116557292945492) (lf 1597587) (lf 1597587)) (node (lf 15637815463) (lf 8412670159695316156468) (lf 15637815463) (lf 15637815463)) (node (lf 119311307530437) (lf 972878683709308936) (lf 119311307530437) (lf 119311307530437)) (lf 1121531563521933528)) (node (node (lf 1695889) (lf 810733700605444124) (lf 1695889) (lf 1695889)) (node (lf 16174686381) (lf 9371981917422762115126) (lf 16174686381) (lf 16174686381)) (node (lf 140202699612319) (lf 8560289140584953397286) (lf 140202699612319) (lf 140202699612319)) (lf 3178801)) (node (node (lf 1237015) (lf 8855491083462813499420) (lf 1237015) (lf 1237015)) (node (lf 1458330) (lf 128657491050586) (lf 1458330) (lf 1458330)) (lf 62129454243941) (lf 3408249)) (node (node (lf 10805829789) (lf 1080958476085805100) (lf 10805829789) (lf 10805829789)) (node (lf 15772377291) (lf 8634103170363527299168) (lf 15772377291) (lf 15772377291)) (lf 8855513644349823500462) (lf 819754097288069172))) (node (node (node (lf 13221601413) (lf 126452897726550) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 8634058110177997701172) (lf 1400875) (lf 1400875)) (node (lf 103367511405016791359471638) (lf 828755799320117260) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 140204243271902)) (node (node (lf 3288473609) (lf 7822284264148849655836) (lf 3288473609) (lf 3288473609)) (node (lf 12282388643) (lf 8412670166292385923136) (lf 12282388643) (lf 12282388643)) (node (lf 1013431976714764496) (lf 972888582535184458) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3162443)) (node (node (lf 14564139169) (lf 8855247897879028072492) (lf 14564139169) (lf 14564139169)) (node (lf 4362477601) (lf 136354877866086) (lf 4362477601) (lf 4362477601)) (lf 58830516477995) (lf 119855827861515)) (node (node (lf 2885984291) (lf 8486529189186280128556) (lf 2885984291) (lf 2885984291)) (node (lf 14832672909) (lf 9372063010803357253738) (lf 14832672909) (lf 14832672909)) (lf 1085498367919390896) (lf 1026919677798285323))) (node (node (node (lf 145136138895364) (lf 1117015861950873696) (lf 145136138895364) (lf 145136138895364)) (node (lf 97318390292645) (lf 9150620987438333214772) (lf 97318390292645) (lf 97318390292645)) (node (lf 1558295504352788506) (lf 7674566191972782178324) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3293449)) (node (node (lf 5570224147) (lf 128653330300956) (lf 5570224147) (lf 5570224147)) (node (lf 11437260579116744491030) (lf 8634085138372831739968) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 15369789603) (lf 3490139)) (node (node (lf 18143888236565) (lf 864785692227010604) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161600707) (lf 8412724220483030745172) (lf 14161600707) (lf 14161600707)) (lf 15906726061) (lf 1008892087498440732)) (node (node (lf 11611185315) (lf 7822239241346715402292) (lf 11611185315) (lf 11611185315)) (node (lf 13893198023) (lf 1103503963892465676) (lf 13893198023) (lf 13893198023)) (lf 1859795) (lf 1035927978913873974)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15301927012) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144907794593103878) (lf 116560312827956) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6107619411) (lf 134703730999358) (lf 6107619411) (lf 6107619411)) (lf 16712130743)) (node (node (lf 11610988677) (lf 8043555121041219354652) (lf 11610988677) (lf 11610988677)) (node (lf 1450033) (lf 139650191573046) (lf 1450033) (lf 1450033)) (node (lf 1826911) (lf 8560262115688654241824) (lf 1826911) (lf 1826911)) (lf 3277089)) (node (node (lf 117110136283283) (lf 9150566931048665137180) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953526453) (lf 139652204838996) (lf 12953526453) (lf 12953526453)) (lf 57731273252903) (lf 3285391)) (node (node (lf 10805829787) (lf 8043735273822407524396) (lf 10805829787) (lf 10805829787)) (node (lf 126457193447558) (lf 8486529214475047567450) (lf 126457193447558) (lf 126457193447558)) (lf 140203907735783) (lf 954857684640038919))) (node (node (node (lf 872488965) (lf 1008922871206674443) (lf 872488965) (lf 872488965)) (node (lf 15637815461) (lf 9371900851529957670964) (lf 15637815461) (lf 15637815461)) (node (lf 9003002018649834406036) (lf 8560262102494514708488) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2007277)) (node (node (lf 1302663) (lf 8486313007608072929308) (lf 1302663) (lf 1302663)) (node (lf 16174817457) (lf 12885606464) (lf 16174817457) (lf 16174817457)) (node (lf 9371954918371161129118) (lf 1071957878195994672) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3391797)) (node (node (lf 12282224791) (lf 9372026939125384740892) (lf 12282224791) (lf 12282224791)) (node (lf 532533) (lf 125359358771296) (lf 532533) (lf 532533)) (lf 132506789404901) (lf 3506553)) (node (node (lf 123708011454623) (lf 8412697176895033917484) (lf 123708011454623) (lf 123708011454623)) (node (lf 14832771275) (lf 8855491120846208843872) (lf 14832771275) (lf 14832771275)) (lf 1974385) (lf 864790088797028363))) (node (node (node (lf 1105927) (lf 131950724382806) (lf 1105927) (lf 1105927)) (node (lf 15772000427) (lf 8412724202890844700724) (lf 15772000427) (lf 15772000427)) (node (lf 66526963769431) (lf 7674638245168773726220) (lf 66526963769431) (lf 66526963769431)) (lf 3227907)) (node (node (lf 5436219409) (lf 8412580074508629049372) (lf 5436219409) (lf 5436219409)) (node (lf 1482805) (lf 9371900858127027437632) (lf 1482805) (lf 1482805)) (node (lf 1013430876934635680) (lf 999917876880851032) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3342673)) (node (node (lf 972878684649324680) (lf 100067101294636) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12953452704) (lf 139653681234026) (lf 12953452704) (lf 12953452704)) (lf 1630361895557480490) (lf 810733703893778460)) (node (node (lf 11476967587) (lf 9371972904725949218860) (lf 11476967587) (lf 11476967587)) (node (lf 1062970471896088716) (lf 1103473177297993736) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 974931) (lf 1080962874132037639))) (node (node (node (lf 1138699) (lf 1144039658134208523) (lf 1138699) (lf 1138699)) (node (lf 1062946280693907620) (lf 9371999930721760002100) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 122610245066907) (lf 8191291198819703324692) (lf 122610245066907) (lf 122610245066907)) (lf 3244301)) (node (node (lf 14161191059) (lf 954848888681562140) (lf 14161191059) (lf 14161191059)) (node (lf 11437512784544503480342) (lf 9150611986836148224064) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 15772442819) (lf 3440993)) (node (node (lf 88521223397525) (lf 8486367059599694495788) (lf 88521223397525) (lf 88521223397525)) (node (lf 1613893) (lf 8855464092651374805076) (lf 1613893) (lf 1613893)) (lf 1941733) (lf 1035913685262712860)) (node (node (lf 125905692565667) (lf 8412535051706494795828) (lf 125905692565667) (lf 125905692565667)) (node (lf 16040714439) (lf 1103478675661520916) (lf 16040714439) (lf 16040714439)) (lf 2040053) (lf 12886040640)))) (node (node (node (node (lf 1597573) (lf 15704580202) (lf 1597573) (lf 1597573)) (node (lf 15503646887) (lf 125356405981236) (lf 15503646887) (lf 15503646887)) (node (lf 14295916691) (lf 1103512765488545886) (lf 14295916691) (lf 14295916691)) (lf 1144050661371723958)) (node (node (lf 253969) (lf 8633850931400998748188) (lf 253969) (lf 253969)) (node (lf 11216124835161333678096) (lf 1035927976699150390) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 69825498701911) (lf 7969786164642314584102) (lf 69825498701911) (lf 69825498701911)) (lf 3162407)) (node (node (lf 12147925125) (lf 8855446047466539712540) (lf 12147925125) (lf 12147925125)) (node (lf 16711622837) (lf 15435874390) (lf 16711622837) (lf 16711622837)) (lf 135805726957799) (lf 3482023)) (node (node (lf 14966579355) (lf 8634031084182186917932) (lf 14966579355) (lf 14966579355)) (node (lf 58829979607107) (lf 9150621008329054142554) (lf 58829979607107) (lf 58829979607107)) (lf 140203907735727) (lf 981879282806915083))) (node (node (node (lf 2483134469) (lf 1053958868151468043) (lf 2483134469) (lf 2483134469)) (node (lf 15637881009) (lf 1035926877187522612) (lf 15637881009) (lf 15637881009)) (node (lf 52232775720983) (lf 7674539165976971395084) (lf 52232775720983) (lf 52232775720983)) (lf 69826438225983)) (node (node (lf 1695903) (lf 9371756723147742019612) (lf 1695903) (lf 1695903)) (node (lf 3691421747) (lf 126456722931776) (lf 3691421747) (lf 3691421747)) (node (lf 53332690018385) (lf 118759604551742) (lf 53332690018385) (lf 53332690018385)) (lf 3522871)) (node (node (lf 14563942551) (lf 98967589650476) (lf 14563942551) (lf 14563942551)) (node (lf 434205) (lf 139653010145376) (lf 434205) (lf 434205)) (lf 16175145191) (lf 3416479)) (node (node (lf 106113677893777) (lf 9150566939844758159404) (lf 106113677893777) (lf 106113677893777)) (node (lf 13624713357) (lf 9150639028225121796196) (lf 13624713357) (lf 13624713357)) (lf 1657386792662138928) (lf 954862082686615563))) (node (node (node (lf 581639) (lf 1035947770123173978) (lf 581639) (lf 581639)) (node (lf 8633859947400709554314) (lf 9150593965840568942644) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16711885013) (lf 1044936278015803404) (lf 16711885013) (lf 16711885013)) (lf 3482023)) (node (node (lf 14026940557) (lf 9150449837458353291292) (lf 14026940557) (lf 14026940557)) (node (lf 99517816152213) (lf 1116998268757917760) (lf 99517816152213) (lf 99517816152213)) (node (lf 6778806339) (lf 1071978769453793374) (lf 6778806339) (lf 6778806339)) (lf 3473749)) (node (node (lf 10404098780955983101962) (lf 8264961094718503436332) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 5033730115) (lf 981901273039814740) (lf 5033730115) (lf 5033730115)) (lf 131407411765419) (lf 864776894657298443)) (node (node (lf 8338730055520019054755) (lf 9371981911925203976236) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6376005711) (lf 1103492968507588616) (lf 6376005711) (lf 6376005711)) (lf 1666396739890462770) (lf 1144013270459334708))) (node (node (node (lf 614411) (lf 1117021358502264843) (lf 614411) (lf 614411)) (node (lf 1433647) (lf 105565330604086) (lf 1433647) (lf 1433647)) (node (lf 999920078253801626) (lf 999900282413105174) (lf 999920078253801626) (lf 999920078253801626)) (lf 3326223)) (node (node (lf 12013756563) (lf 8634031075386093895708) (lf 12013756563) (lf 12013756563)) (node (lf 9076626847213796245654) (lf 8855491103254022799424) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1603338648727339076) (lf 3391845)) (node (node (lf 990879889489084564) (lf 9371810775139363586092) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 14295802051) (lf 9150666041026793046100) (lf 14295802051) (lf 14295802051)) (lf 62129856929895) (lf 1080949679992307723)) (node (node (lf 15369347237) (lf 9371765743541136310324) (lf 15369347237) (lf 15369347237)) (node (lf 1513271052884099088) (lf 1103492969312894996) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 2023543) (lf 981890277923356683))))) (node (node (node (node (node (lf 286725) (lf 1116998268757737483) (lf 286725) (lf 286725)) (node (lf 125906229502117) (lf 8265006135112823734324) (lf 125906229502117) (lf 125906229502117)) (node (lf 15101206673) (lf 1103496268653133856) (lf 15101206673) (lf 15101206673)) (lf 8523800679)) (node (node (lf 80999653353768227677749252) (lf 1144050653854679160) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449600047) (lf 12214517814) (lf 7449600047) (lf 7449600047)) (node (lf 14832853149) (lf 909828290133966874) (lf 14832853149) (lf 14832853149)) (lf 3227927)) (node (node (lf 46732801122309) (lf 1026906483659030556) (lf 46732801122309) (lf 46732801122309)) (node (lf 12416639157) (lf 9372062987713613070400) (lf 12416639157) (lf 12416639157)) (lf 9003074085041039229092) (lf 3424615)) (node (node (lf 4228128799) (lf 125355869110316) (lf 4228128799) (lf 4228128799)) (node (lf 15369543813) (lf 1035953265466703958) (lf 15369543813) (lf 15369543813)) (lf 69826438324303) (lf 810742494416699399))) (node (node (node (lf 1335435) (lf 17046757502) (lf 1335435) (lf 1335435)) (node (lf 11208532105) (lf 139650057355316) (lf 11208532105) (lf 11208532105)) (node (lf 1531272257522516036) (lf 7453250292487068925960) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 206716307046488)) (node (node (lf 1187975) (lf 7084360458003596869660) (lf 1187975) (lf 1187975)) (node (lf 132504104607919) (lf 8412697182392592056374) (lf 132504104607919) (lf 132504104607919)) (node (lf 140202833862863) (lf 1044936279760633894) (lf 140202833862863) (lf 140202833862863)) (lf 3326247)) (node (node (lf 117110136348821) (lf 9371972895929856196636) (lf 117110136348821) (lf 117110136348821)) (node (lf 2039993) (lf 123159932829786) (lf 2039993) (lf 2039993)) (lf 9076870068535266164902) (lf 3506547)) (node (node (lf 53330676293661) (lf 1008900880974135340) (lf 53330676293661) (lf 53330676293661)) (node (lf 15772278987) (lf 9150666044325327929434) (lf 15772278987) (lf 15772278987)) (lf 140203773452463) (lf 1080958476085461003))) (node (node (node (lf 11074084997) (lf 119855827861590) (lf 11074084997) (lf 11074084997)) (node (lf 1044936279761125512) (lf 8265123228703135580212) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 52232641372183) (lf 7969732107153134878732) (lf 52232641372183) (lf 52232641372183)) (lf 17114775790)) (node (node (lf 3288473613) (lf 8633895967397272535068) (lf 3288473613) (lf 3288473613)) (node (lf 12148170915) (lf 954868679890862144) (lf 12148170915) (lf 12148170915)) (node (lf 1585320401457315872) (lf 972886383511928902) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3260743)) (node (node (lf 12416360585) (lf 8412526040109193527340) (lf 12416360585) (lf 12416360585)) (node (lf 1581121) (lf 139653278580836) (lf 1581121) (lf 1581121)) (lf 1117024664621465828) (lf 3473791)) (node (node (lf 123708011454609) (lf 8855446056262632734764) (lf 123708011454609) (lf 123708011454609)) (node (lf 14027366541) (lf 9371999958209550696550) (lf 14027366541) (lf 14027366541)) (lf 132507057660081) (lf 1008905281637974068))) (node (node (node (lf 1188959098322862084) (lf 1144034161180262490) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 3020251173) (lf 9150611980239078457396) (lf 3020251173) (lf 3020251173)) (node (lf 1558297154224275530) (lf 8781623033578455236620) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3211529)) (node (node (lf 1543675923) (lf 123155772080156) (lf 1543675923) (lf 1543675923)) (node (lf 1098979476296204436) (lf 9150566950839874437184) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 15504023779) (lf 8560262142076933308496) (lf 15504023779) (lf 15504023779)) (lf 3391835)) (node (node (lf 14698111123) (lf 9371765739143089799212) (lf 14698111123) (lf 14698111123)) (node (lf 14161584323) (lf 8855419056655101018196) (lf 14161584323) (lf 14161584323)) (lf 16175177963) (lf 954848888546885643)) (node (node (lf 10773132750418740527108) (lf 9372062976718496792620) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14027448519) (lf 1103466580496564236) (lf 14027448519) (lf 14027448519)) (lf 2023651) (lf 100061329932299)))) (node (node (node (node (lf 548875) (lf 1106006) (lf 548875) (lf 548875)) (node (lf 1368103) (lf 8855301945472603127860) (lf 1368103) (lf 1368103)) (node (lf 1728595) (lf 1103492971191943216) (lf 1728595) (lf 1728595)) (lf 7986667575)) (node (node (lf 10537279629) (lf 94568469331996) (lf 10537279629) (lf 10537279629)) (node (lf 11745452199) (lf 128655075131446) (lf 11745452199) (lf 11745452199)) (node (lf 1810645) (lf 7969876233336327274528) (lf 1810645) (lf 1810645)) (lf 3277083)) (node (node (lf 12147925139) (lf 8412697168098940895260) (lf 12147925139) (lf 12147925139)) (node (lf 1515703) (lf 128657088397396) (lf 1515703) (lf 1515703)) (lf 1892455) (lf 3457387)) (node (node (lf 6375596059) (lf 136350985551916) (lf 6375596059) (lf 6375596059)) (node (lf 12027736546106338197510) (lf 8634085152666482901082) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 140203907735787) (lf 864785690750451723))) (node (node (node (lf 1597603) (lf 981901276059746388) (lf 1597603) (lf 1597603)) (node (lf 15637880999) (lf 8634031088580233429044) (lf 15637880999) (lf 15637880999)) (node (lf 119311307415701) (lf 1044936277747367944) (lf 119311307415701) (lf 119311307415701)) (lf 1121531563521933496)) (node (node (lf 1302667) (lf 8043591149838238384156) (lf 1302667) (lf 1302667)) (node (lf 106114751766673) (lf 8855491097756464660534) (lf 106114751766673) (lf 106114751766673)) (node (lf 1144037465621479630) (lf 7453367404769078444074) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3211569)) (node (node (lf 10256632915856606773254) (lf 9150638988642703196188) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1392794) (lf 131956025983066) (lf 1392794) (lf 1392794)) (lf 66527500755045) (lf 3424633)) (node (node (lf 106113677910173) (lf 1116987273641639980) (lf 106113677910173) (lf 106113677910173)) (node (lf 129207314768067) (lf 8855464099248444571744) (lf 129207314768067) (lf 129207314768067)) (lf 9372026984762365821102) (lf 819754091852234763))) (node (node (node (lf 11074183301) (lf 128649974693899) (lf 11074183301) (lf 11074183301)) (node (lf 10994466657705893576714) (lf 8855419039062914973748) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1777753) (lf 7453250294686092181516) (lf 1777753) (lf 1777753)) (lf 3162371)) (node (node (lf 5435957257) (lf 864776896133988380) (lf 5435957257) (lf 5435957257)) (node (lf 12282388627) (lf 8634031095177303195712) (lf 12282388627) (lf 12282388627)) (node (lf 1013431976714764448) (lf 972891881070067792) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3244363)) (node (node (lf 828750302433935496) (lf 9150395803058917769260) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 106115221553312) (lf 139653412798566) (lf 106115221553312) (lf 106115221553312)) (lf 1630363545429098570) (lf 774704906874748956)) (node (node (lf 3422871587) (lf 8634103141776224976940) (lf 3422871587) (lf 3422871587)) (node (lf 1062970472298791108) (lf 1103463281693196296) (lf 1062970472298791108) (lf 1062970472298791108)) (lf 1085498367650955440) (lf 1053941275965161479))) (node (node (node (lf 145136608681990) (lf 1144037459715145824) (lf 145136608681990) (lf 145136608681990)) (node (lf 97318390292621) (lf 9371981916323250487348) (lf 97318390292621) (lf 97318390292621)) (node (lf 12765570287405265141786) (lf 8191075026037589147668) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3326217)) (node (node (lf 10134659219) (lf 131951865233436) (lf 10134659219) (lf 10134659219)) (node (lf 11437512784544503578662) (lf 9150593972437638709312) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 15772475619) (lf 3318163)) (node (node (lf 2214830107) (lf 8043645201829859950636) (lf 2214830107) (lf 2214830107)) (node (lf 15235342531) (lf 8855446078252865290324) (lf 15235342531) (lf 15235342531)) (lf 16175177957) (lf 1008892084880637963)) (node (node (lf 12148056227) (lf 819754093999734836) (lf 12148056227) (lf 12148056227)) (node (lf 14966972619) (lf 1103512759985618956) (lf 14966972619) (lf 14966972619)) (lf 1859763) (lf 12885426183)))) (node (node (node (node (lf 1106053) (lf 15301959780) (lf 1106053) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 12080300084) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5839151123) (lf 1103500669920936016) (lf 5839151123) (lf 5839151123)) (lf 17114783975)) (node (node (lf 11611119757) (lf 8264916049926136627228) (lf 11611119757) (lf 11611119757)) (node (lf 62126769446957) (lf 8634031089679745056822) (lf 62126769446957) (lf 62126769446957)) (node (lf 53332690034775) (lf 7969759141945038684196) (lf 53332690034775) (lf 53332690034775)) (lf 3195173)) (node (node (lf 10537312389) (lf 9371927859933582409756) (lf 10537312389) (lf 10537312389)) (node (lf 12953526453) (lf 14630469718) (lf 12953526453) (lf 12953526453)) (lf 56631493189671) (lf 3375473)) (node (node (lf 10805829783) (lf 8265096202707324796972) (lf 10805829783) (lf 10805829783)) (node (lf 1035941177349128326) (lf 8634103167064992415834) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 132507192058063) (lf 954857684640038923))) (node (node (node (lf 1409359877) (lf 1026937269984591883) (lf 1409359877) (lf 1409359877)) (node (lf 15637880997) (lf 981883680853770292) (lf 15637880997) (lf 15637880997)) (node (lf 9003002017000365523092) (lf 5682272791614206427148) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2007261)) (node (node (lf 1433735) (lf 8633886960198017777692) (lf 1433735) (lf 1433735)) (node (lf 16174686353) (lf 119859653066816) (lf 16174686353) (lf 16174686353)) (node (lf 1144037465621381278) (lf 7969885249331675054128) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3473717)) (node (node (lf 819742003734659206) (lf 9372062967922403770396) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 532525) (lf 128657893703776) (lf 532525) (lf 532525)) (lf 136904835916005) (lf 3539321)) (node (node (lf 10805813393) (lf 8486484153190006341676) (lf 10805813393) (lf 10805813393)) (node (lf 14027415693) (lf 9150639026026098540640) (lf 14027415693) (lf 14027415693)) (lf 62129856913489) (lf 12080701492))) (node (node (node (lf 73735) (lf 136348502523990) (lf 73735) (lf 73735)) (node (lf 11745452195) (lf 8486511179185817124916) (lf 11745452195) (lf 11745452195)) (node (lf 66526963769429) (lf 7969786150348663422988) (lf 66526963769429) (lf 66526963769429)) (lf 3260675)) (node (node (lf 9731940489) (lf 8486367050803601473564) (lf 9731940489) (lf 9731940489)) (node (lf 3557187621) (lf 981890277923536960) (lf 3557187621) (lf 3557187621)) (node (lf 1859683) (lf 1044953873154637912) (lf 1859683) (lf 1859683)) (lf 3375445)) (node (node (lf 972878685320429704) (lf 7822239236948668891180) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 106115221553312) (lf 136355548954736) (lf 106115221553312) (lf 106115221553312)) (lf 13355938164155175485482) (lf 810733698323546123)) (node (node (lf 11476983971) (lf 8634112148975479734316) (lf 11476983971) (lf 11476983971)) (node (lf 1062970472298741900) (lf 1103478674856214536) (lf 1062970472298741900) (lf 1062970472298741900)) (lf 974899) (lf 1080962874132037643))) (node (node (node (lf 106507) (lf 1117019160485757030) (lf 106507) (lf 106507)) (node (lf 1062946280693907596) (lf 9150666023434607001652) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 122610245001371) (lf 8191327227616722354196) (lf 122610245001371) (lf 122610245001371)) (lf 3162383)) (node (node (lf 10403111059) (lf 8043735265026314502172) (lf 10403111059) (lf 10403111059)) (node (lf 828762948696850582) (lf 9371972915721065496640) (lf 828762948696850582) (lf 828762948696850582)) (lf 15772442787) (lf 3490145)) (node (node (lf 88521223397517) (lf 8633941012189639344172) (lf 88521223397517) (lf 88521223397517)) (node (lf 55531042021443) (lf 9371972926716181774420) (lf 55531042021443) (lf 55531042021443)) (lf 15906676909) (lf 1053928083772227612)) (node (node (lf 125906229436579) (lf 8633895980591412068404) (lf 125906229436579) (lf 125906229436579)) (node (lf 16040845519) (lf 134700107022356) (lf 16040845519) (lf 16040845519)) (lf 2007269) (lf 954868679756480523)))) (node (node (node (node (lf 1138823) (lf 16107233392) (lf 1138823) (lf 1138823)) (node (lf 127005875298467) (lf 126455917625396) (lf 127005875298467) (lf 127005875298467)) (node (lf 14698569923) (lf 5682227753418909384712) (lf 14698569923) (lf 14698569923)) (lf 2039929)) (node (node (lf 253963) (lf 8855211860285916020764) (lf 253963) (lf 253963)) (node (lf 11879702701) (lf 1053942375477067830) (lf 11879702701) (lf 11879702701)) (node (lf 69825498701855) (lf 891813892429758502) (lf 69825498701855) (lf 69825498701855)) (lf 3211559)) (node (node (lf 14295408773) (lf 9150593952646429409308) (lf 14295408773) (lf 14295408773)) (node (lf 16711622837) (lf 15704342614) (lf 16711622837) (lf 16711622837)) (lf 131407277777095) (lf 3506545)) (node (node (lf 999887088878043286) (lf 8855392013067104190508) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 12175328513094792527882) (lf 9371981937213971415130) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 140203773485287) (lf 1008900880973791239))) (node (node (node (lf 4630618117) (lf 1080980466318344203) (lf 4630618117) (lf 4630618117)) (node (lf 15637815433) (lf 1053941275965440052) (lf 15637815433) (lf 15637815433)) (node (lf 48934106488855) (lf 7969687071156861091852) (lf 48934106488855) (lf 48934106488855)) (lf 1720444884563640414)) (node (node (lf 1695919) (lf 7084369465202851627036) (lf 1695919) (lf 1695919)) (node (lf 3691405347) (lf 128655746220096) (lf 3691405347) (lf 3691405347)) (node (lf 53332690018337) (lf 122058139484222) (lf 53332690018337) (lf 53332690018337)) (lf 3350935)) (node (node (lf 14563860617) (lf 7822230229749414133804) (lf 14563860617) (lf 14563860617)) (node (lf 368669) (lf 126459138850916) (lf 368669) (lf 368669)) (lf 16712016103) (lf 3359103)) (node (node (lf 123705863938193) (lf 9371927868729675431980) (lf 123705863938193) (lf 123705863938193)) (node (lf 14832722061) (lf 9371999957110039068772) (lf 14832722061) (lf 14832722061)) (lf 1657386792259289136) (lf 98965106901044))) (node (node (node (lf 1122439) (lf 1053962168632688730) (lf 1122439) (lf 1122439)) (node (lf 1417261) (lf 9371954894725486215220) (lf 1417261) (lf 1417261)) (node (lf 16711950553) (lf 7453376395475658784780) (lf 16711950553) (lf 16711950553)) (lf 3514795)) (node (node (lf 14026940553) (lf 9371810766343270563868) (lf 14026940553) (lf 14026940553)) (node (lf 1098979476296319140) (lf 8265123235300205346880) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6778806307) (lf 8191291225207982391364) (lf 6778806307) (lf 6778806307)) (lf 3490133)) (node (node (lf 10671595675) (lf 8412535047308448284716) (lf 10671595675) (lf 10671595675)) (node (lf 5033746499) (lf 1026937269984608340) (lf 5033746499) (lf 5033746499)) (lf 1071986469458690250) (lf 10470088732)) (node (node (lf 1351717) (lf 9150638997438796218412) (lf 1351717) (lf 1351717)) (node (lf 5302214727) (lf 1103496267042521096) (lf 5302214727) (lf 5302214727)) (lf 2023669) (lf 1144013269854748683))) (node (node (node (lf 1155211) (lf 1144042957273284714) (lf 1155211) (lf 1155211)) (node (lf 3288719403) (lf 7822284278442500816950) (lf 3288719403) (lf 3288719403)) (node (lf 990912328639266970) (lf 1044936278686892054) (lf 990912328639266970) (lf 990912328639266970)) (lf 3227925)) (node (node (lf 14161240211) (lf 8855392004271011168284) (lf 14161240211) (lf 14161240211)) (node (lf 1107986675685179542) (lf 9150639008433912496192) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 1603338648727339044) (lf 3424613)) (node (node (lf 990879889489084556) (lf 116559775957036) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15369543875) (lf 9372062998708729348180) (lf 15369543875) (lf 15369543875)) (lf 69826572574827) (lf 1116978478555529244)) (node (node (lf 12148056197) (lf 105565196386356) (lf 12148056197) (lf 12148056197)) (node (lf 1513271053890756624) (lf 1103496267847827476) (lf 1513271053890756624) (lf 1513271053890756624)) (lf 8523817079) (lf 1008911876090232843))))) (node (node (node (node (node (lf 548869) (lf 1144019867529101376) (lf 548869) (lf 548869)) (node (lf 125905692565637) (lf 8412580087702768582708) (lf 125905692565637) (lf 125905692565637)) (node (lf 16174948497) (lf 1103500666699710496) (lf 16174948497) (lf 16174948497)) (lf 8523800663)) (node (node (lf 9887652990688889487364) (lf 6641602571436743295004) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11879702699) (lf 123157516910646) (lf 11879702699) (lf 11879702699)) (node (lf 15101305045) (lf 8191327230915257237530) (lf 15101305045) (lf 15101305045)) (lf 3277079)) (node (node (lf 10182836931262867980292) (lf 1053928081825906716) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12953526455) (lf 14227783764) (lf 12953526455) (lf 12953526455)) (lf 9003056068993060733092) (lf 3359083)) (node (node (lf 6375612447) (lf 126455380754476) (lf 6375612447) (lf 6375612447)) (node (lf 125908377182341) (lf 1080990361923141718) (lf 125908377182341) (lf 125908377182341)) (lf 69826438324271) (lf 810742499986800684))) (node (node (node (lf 1597579) (lf 17046683659) (lf 1597579) (lf 1597579)) (node (lf 12416589991) (lf 8043735278220454035508) (lf 12416589991) (lf 12416589991)) (node (lf 1531272257522515988) (lf 7969786148149640167432) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 136905775456473)) (node (node (lf 1302673) (lf 98966515908636) (lf 1302673) (lf 1302673)) (node (lf 12953460909) (lf 8634085132875273601078) (lf 12953460909) (lf 12953460909)) (node (lf 140202833862815) (lf 1071957877524906022) (lf 140202833862815) (lf 140202833862815)) (lf 3195179)) (node (node (lf 117110136283269) (lf 8634112140179386712092) (lf 117110136283269) (lf 117110136283269)) (node (lf 12013887643) (lf 125358956118106) (lf 12013887643) (lf 12013887643)) (lf 9076870067985174806694) (lf 3252619)) (node (node (lf 10625612834976808796176) (lf 1026915279752052780) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14698504387) (lf 9372026973210245202010) (lf 14698504387) (lf 14698504387)) (lf 9372026984762366017742) (lf 1116987274648551468))) (node (node (node (lf 10000375941) (lf 123154362794070) (lf 10000375941) (lf 10000375941)) (node (lf 1044936280432230536) (lf 8412697181293080428596) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 103367511432038939215151174) (lf 7453232280287582666764) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 17114775774)) (node (node (lf 5435957261) (lf 8855256896282189807644) (lf 5435957261) (lf 5435957261)) (node (lf 12148170899) (lf 8043735284817523802176) (lf 12148170899) (lf 12148170899)) (node (lf 1585320401457250336) (lf 999907981276201030) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3293511)) (node (node (lf 14564139157) (lf 8486313016404165951532) (lf 14564139157) (lf 14564139157)) (node (lf 4362592305) (lf 128658296356966) (lf 4362592305) (lf 4362592305)) (lf 1925227) (lf 3506559)) (node (node (lf 8265006124671624773776) (lf 9150593961442522431532) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14832771213) (lf 9150666053121420951658) (lf 14832771213) (lf 14832771213)) (lf 1085498367919587536) (lf 1008905279020367883))) (node (node (node (lf 1188959098322862084) (lf 1144034160575987723) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 3288703013) (lf 9371972909123995729972) (lf 3288703013) (lf 3288703013)) (node (lf 1558297154224275482) (lf 8781650055176219508748) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3227913)) (node (node (lf 1812111379) (lf 125354795368476) (lf 1812111379) (lf 1812111379)) (node (lf 1499191) (lf 9371927879724791709760) (lf 1499191) (lf 1499191)) (node (lf 15772459235) (lf 8560289168072744091736) (lf 15772459235) (lf 15772459235)) (lf 3440987)) (node (node (lf 8043492070650799079562) (lf 105564659515436) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15235326147) (lf 9150566961834990714964) (lf 15235326147) (lf 15235326147)) (lf 15906726117) (lf 85770967367708)) (node (node (lf 10773348923200854310916) (lf 7084369478396991160372) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14966989007) (lf 1103473177566429196) (lf 14966989007) (lf 14966989007)) (lf 2023635) (lf 981884783385329718)))) (node (node (node (node (lf 286739) (lf 14630838362) (lf 286739) (lf 286739)) (node (lf 56628540137507) (lf 9150449850652492824628) (lf 56628540137507) (lf 56628540137507)) (node (lf 5839167571) (lf 134704671424600) (lf 5839167571) (lf 5839167571)) (lf 17114800375)) (node (node (lf 11611021453) (lf 7822194192156302082076) (lf 11611021453) (lf 11611021453)) (node (lf 16040452267) (lf 131953610063926) (lf 16040452267) (lf 16040452267)) (node (lf 14832803997) (lf 8191237162221244547104) (lf 14832803997) (lf 14832803997)) (lf 3178785)) (node (node (lf 14295408787) (lf 8634058096983858167836) (lf 14295408787) (lf 14295408787)) (node (lf 16711622839) (lf 131955623329876) (lf 16711622839) (lf 16711622839)) (lf 61029942616135) (lf 3506539)) (node (node (lf 4228112407) (lf 139649520484396) (lf 4228112407) (lf 4228112407)) (node (lf 113263053914246) (lf 8855446081551400173658) (lf 113263053914246) (lf 113263053914246)) (lf 132507192090831) (lf 11543830572))) (node (node (node (lf 7158066364012550996100) (lf 981901273039798283) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637733513) (lf 8855392017465150701620) (lf 15637733513) (lf 15637733513)) (node (lf 121510330671253) (lf 8191246156226359771144) (lf 121510330671253) (lf 121510330671253)) (lf 1121531563521802424)) (node (node (lf 1433739) (lf 8264952078723155656732) (lf 1433739) (lf 1433739)) (node (lf 132504104607917) (lf 9371999931821271629878) (lf 132504104607917) (lf 132504104607917)) (node (lf 1008928926708908190) (lf 8560199070791429079082) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3244337)) (node (node (lf 10256777031044682629126) (lf 9371999917527620468764) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11946770586) (lf 136354072559706) (lf 11946770586) (lf 11946770586)) (lf 66528037642343) (lf 3449251)) (node (node (lf 123705863954589) (lf 1144008871808516140) (lf 123705863954589) (lf 123705863954589)) (node (lf 8634058124478159274122) (lf 9150612004428334268512) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 9372026984762097385646) (lf 864790088797028359))) (node (node (node (lf 13221666949) (lf 131950455947350) (lf 13221666949) (lf 13221666949)) (node (lf 11745468587) (lf 9150566944242804670516) (lf 11745468587) (lf 11745468587)) (node (lf 53332287348821) (lf 7969759128750899150860) (lf 53332287348821) (lf 53332287348821)) (lf 3187075)) (node (node (lf 3288604689) (lf 8043645193033766928412) (lf 3288604689) (lf 3288604689)) (node (lf 1466531) (lf 8855392024062220468288) (lf 1466531) (lf 1466531)) (node (lf 1013431976714698912) (lf 999913478834339920) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3178833)) (node (node (lf 972865490509791368) (lf 9371756731943835041836) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12953518256) (lf 131957099724906) (lf 12953518256) (lf 12953518256)) (lf 1630363545429098538) (lf 774704900767711243)) (node (node (lf 6644097059) (lf 8855464070661142249516) (lf 6644097059) (lf 6644097059)) (node (lf 990906280788394124) (lf 1103464381204840456) (lf 990906280788394124) (lf 990906280788394124)) (lf 1085497268139327664) (lf 1053941277911760948))) (node (node (node (lf 1122437) (lf 1053967664244621323) (lf 1122437) (lf 1122437)) (node (lf 130304007577771) (lf 8855491096656953032756) (lf 130304007577771) (lf 130304007577771)) (node (lf 122610379350171) (lf 1044936278552674324) (lf 122610379350171) (lf 122610379350171)) (lf 3178765)) (node (node (lf 10403094675) (lf 136349911810076) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544503578646) (lf 8634103152771341254720) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 15504007363) (lf 3375457)) (node (node (lf 1946378261) (lf 8265006130714777223212) (lf 1946378261) (lf 1946378261)) (node (lf 14161633475) (lf 9150593983432754987092) (lf 14161633475) (lf 14161633475)) (lf 1974509) (lf 1026906486007955484)) (node (node (lf 15369281699) (lf 8043600170231632674868) (lf 15369281699) (lf 15369281699)) (node (lf 16040714443) (lf 1103469879568367636) (lf 16040714443) (lf 16040714443)) (lf 1728691) (lf 12886007872)))) (node (node (node (node (lf 1138821) (lf 15436144742) (lf 1138821) (lf 1138821)) (node (lf 12282290339) (lf 119858847760436) (lf 12282290339) (lf 12282290339)) (node (lf 14698586323) (lf 1103503968992739416) (lf 14698586323) (lf 14698586323)) (lf 17114783927)) (node (node (lf 6346382602072256233604) (lf 8412490002516081475612) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11215908654132681342992) (lf 981884780365398070) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 69825498701915) (lf 972878685588357156) (lf 69825498701915) (lf 69825498701915)) (lf 3227941)) (node (node (lf 12147990677) (lf 8412724189696705167388) (lf 12147990677) (lf 12147990677)) (node (lf 136902151184565) (lf 15033172054) (lf 136902151184565) (lf 136902151184565)) (lf 61029808136231) (lf 3408241)) (node (node (lf 14966595743) (lf 8412670155297269645356) (lf 14966595743) (lf 14966595743)) (node (lf 1663051) (lf 8855464095949909688410) (lf 1663051) (lf 1663051)) (lf 132507192058031) (lf 94567060389932))) (node (node (node (lf 2483101701) (lf 1035944471588290644) (lf 2483101701) (lf 2483101701)) (node (lf 15637717129) (lf 1008905279020646452) (lf 15637717129) (lf 15637717129)) (node (lf 9003002018649834291348) (lf 7231817308207136849932) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1941725)) (node (node (lf 1695879) (lf 8855247889082935050268) (lf 1695879) (lf 1695879)) (node (lf 132504104607889) (lf 123158187999296) (lf 132504104607889) (lf 132504104607889)) (node (lf 1144036915530023070) (lf 8781623053369664536624) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3359031)) (node (node (lf 10805764245) (lf 6715425585324827770924) (lf 10805764245) (lf 10805764245)) (node (lf 532509) (lf 131956428636256) (lf 532509) (lf 532509)) (lf 15638257893) (lf 3187075)) (node (node (lf 12953329821) (lf 8634058105779951190060) (lf 12953329821) (lf 12953329821)) (node (lf 14832722117) (lf 9371999954911015813216) (lf 14832722117) (lf 14832722117)) (lf 62129856716849) (lf 12080021515))) (node (node (node (lf 188423) (lf 139647037456470) (lf 188423) (lf 188423)) (node (lf 15772016811) (lf 8634085131775761973300) (lf 15772016811) (lf 15772016811)) (node (lf 136904298930389) (lf 909828289194442764) (lf 136904298930389) (lf 136904298930389)) (lf 3318163)) (node (node (lf 10805715085) (lf 8633941003393546321948) (lf 10805715085) (lf 10805715085)) (node (lf 3557072917) (lf 1008911876090413120) (lf 3557072917) (lf 3557072917)) (node (lf 6913040483) (lf 1071975470918910040) (lf 6913040483) (lf 6913040483)) (lf 3391829)) (node (node (lf 972878685320413320) (lf 819749695953223724) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1597507) (lf 139654083887216) (lf 1597507) (lf 1597507)) (lf 131407546245291) (lf 819740903148535836)) (node (node (lf 12013887651) (lf 8855473077860397006892) (lf 12013887651) (lf 12013887651)) (node (lf 5436465227) (lf 134699301715976) (lf 5436465227) (lf 5436465227)) (lf 811091) (lf 1116991672695062580))) (node (node (node (lf 221195) (lf 1080992560946429963) (lf 221195) (lf 221195)) (node (lf 1062944631225090188) (lf 9372026952319524274228) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 999920078253867210) (lf 891813891356016662) (lf 999920078253867210) (lf 999920078253867210)) (lf 3211535)) (node (node (lf 12013723795) (lf 8265096193911231774748) (lf 12013723795) (lf 12013723795)) (node (lf 1107986675685277862) (lf 8634112159970596012096) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 1876069) (lf 3514795)) (node (node (lf 86322065875085) (lf 8855301941074556616748) (lf 86322065875085) (lf 86322065875085)) (node (lf 55531042021381) (lf 8855491114249139077204) (lf 55531042021381) (lf 55531042021381)) (lf 1941677) (lf 1053928081825431563)) (node (node (lf 12148121765) (lf 8855256909476329340980) (lf 12148121765) (lf 12148121765)) (node (lf 1712209) (lf 1103489670777962516) (lf 1712209) (lf 1712209)) (lf 2007253) (lf 105562176667712)))) (node (node (node (node (lf 1204359) (lf 16643981319) (lf 1204359) (lf 1204359)) (node (lf 8486322024707295297670) (lf 128654940913716) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698569875) (lf 7969624018563054534664) (lf 14698569875) (lf 14698569875)) (lf 1693419988264484952)) (node (node (lf 385035) (lf 9150359765465805717532) (lf 385035) (lf 385035)) (node (lf 106114751783085) (lf 1080963973643943990) (lf 106114751783085) (lf 106114751783085)) (node (lf 69825364451415) (lf 936849888703545382) (lf 69825364451415) (lf 69825364451415)) (lf 3227943)) (node (node (lf 14295670933) (lf 9371954881531346681884) (lf 14295670933) (lf 14295670933)) (node (lf 1581241) (lf 16107044950) (lf 1581241) (lf 1581241)) (lf 9076870068535266394278) (lf 3359091)) (node (node (lf 1318945) (lf 9150539918246993887276) (lf 1318945) (lf 1318945)) (node (lf 12175328519691862294538) (lf 8855491117547673960538) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 131407411994831) (lf 1026915279751708683))) (node (node (node (lf 4630683653) (lf 1117009264881107028) (lf 4630683653) (lf 4630683653)) (node (lf 15637880969) (lf 1080962874132316212) (lf 15637880969) (lf 15637880969)) (node (lf 52232641470535) (lf 8191048000041778364428) (lf 52232641470535) (lf 52232641470535)) (lf 1720444884563640382)) (node (node (lf 7600842271574581133446) (lf 7822239228152575868956) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3691405331) (lf 131954281152576) (lf 3691405331) (lf 3691405331)) (node (lf 53332689952801) (lf 127555697705022) (lf 53332689952801) (lf 53332689952801)) (lf 3195205)) (node (node (lf 10805747849) (lf 810742496698466348) (lf 10805747849) (lf 10805747849)) (node (lf 69823350956087) (lf 128658162139236) (lf 69823350956087) (lf 69823350956087)) (lf 16175145189) (lf 3383707)) (node (node (lf 123708011454621) (lf 8412724198492798189612) (lf 123708011454621) (lf 123708011454621)) (node (lf 15906463885) (lf 9150666049822886068324) (lf 15906463885) (lf 15906463885)) (lf 132507192107185) (lf 98961818288139))) (node (node (node (lf 1237127) (lf 1053962166686400523) (lf 1237127) (lf 1237127)) (node (lf 26941055131685) (lf 8486529193584326639668) (lf 26941055131685) (lf 26941055131685)) (node (lf 136354476007636) (lf 7969885229540465754124) (lf 136354476007636) (lf 136354476007636)) (lf 3547567)) (node (node (lf 11879587985) (lf 116558702215196) (lf 11879587985) (lf 11879587985)) (node (lf 1098979476296319124) (lf 8412697187890150195264) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 7181492323) (lf 8191327254005001420868) (lf 7181492323) (lf 7181492323)) (lf 3359063)) (node (node (lf 10537361555) (lf 8633895976193365557292) (lf 10537361555) (lf 10537361555)) (node (lf 6644359235) (lf 1080980466318360660) (lf 6644359235) (lf 6644359235)) (lf 1071986469458690218) (lf 10469212171)) (node (node (lf 55528357404707) (lf 9371999926323713490988) (lf 55528357404707) (lf 55528357404707)) (node (lf 6375989319) (lf 1103500665089097736) (lf 6375989319) (lf 6375989319)) (lf 2007267) (lf 864791188308672523))) (node (node (node (lf 1269899) (lf 1144042956669141003) (lf 1269899) (lf 1269899)) (node (lf 4228259887) (lf 864791189785149494) (lf 4228259887) (lf 4228259887)) (node (lf 15101305051) (lf 999881586957074454) (lf 15101305051) (lf 15101305051)) (lf 3277077)) (node (node (lf 1220629) (lf 9150539909450900865052) (lf 1220629) (lf 1220629)) (node (lf 1107986125593821334) (lf 9371999937318829768768) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1603338648727093284) (lf 3457381)) (node (node (lf 990878240020267148) (lf 11543429164) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125908377182403) (lf 1026940568519524438) (lf 125908377182403) (lf 125908377182403)) (lf 62129856929839) (lf 1116978477548142603)) (node (node (lf 15369412773) (lf 7822284277342989189172) (lf 15369412773) (lf 15369412773)) (node (lf 15101206735) (lf 1103503964429336596) (lf 15101206735) (lf 15101206735)) (lf 8121147495) (lf 1026926274868150283))))))
set_option maxRecDepth 524288 in
private def p22494 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6340c58c7e8197033406180cb18a5362e276855c8cef122c0c0438d871a19dc033472780fe129425180bf003e059a34bc57707a5194e23980fc83d3159c39341098cfa1a5c32981e902111ab627a86ac9b130f9c25a4d87891a17dc31c436d891e18e21b5c36d06d617c26c2c29b042535f616082dc9adf15a42b14d0d89ce140a62ec5650b1a15822e2c5c50c711cfe2b786388e7316bc2d6873789da158a397c58f017d1c9e273856283d30dd40f4467b8aca158a0d4c67b03511a1e62e851318c1085634382148b87170c31c47258be618e233ac0a30ce91c8e08881ed005d19fe33f801287230fcc1c8435986b20e321f2c3e507291c7e26b8d008e3715a431c40f7805203dc16f820a8e270d9c1b285f085fb1bd426142f585ea17a417e429b9ade0e32043c075010d016602c829a8c9f0f74327406980b601a2386c11b1a19003e13f800e8e0f01d46be46a180c61a82340c0750d0101ae02a806a80cf0154033415b80ee056a1c6c05b0719021603a8084873b01ec1ce438b80b60e2a10ac059042904be02b812e825b015c096439f80f60e7a382c72f0e451bf639787048dc31cbc37046f78e5e1bf2329c7270ca51a5e39386968cfb1c9c33e40a38e6e028a326c7370c991b2e39b86ca8deb1bdc37a46eb8dee1baa36ec6f70db91c0e38d870c8dff1c6c37f46558e7e1952376c73f0e0d1b4e39f87028d7b1af436946998dda1a62349c7130d251afe39c86be8d2b1ce434a45db8e4a176a32ac71f0bb5004e32a80128ca7194c009464d8c9a004a6b4c0e900ae35a2694c0811a510a36040828c9a0f018c68345058bea1412170c5f905c10b8e2fc82e2843f018410f425b8102096a315c5f30c5510ce2fb8432826b017c09a409780fa025a281c5f50a05142e2fa850a8a0f17d428345098bea142221bc5f7086d10c62fb8430886b17dc21a42df8bf20b7a172c5f905c90b762fc82dc8c5b17cc316462f8be618ba07ec07f01f9059e03f81668727018c1c94d198bf23462676c06119d9360e34881a69b0315cc31c46ad89e600ba353c6ad0d4d0e5603183949acb15ac13a473b8b1a1922390c5e70c8d1b3e24d89a28d470a3c2d8421380b2084a350c0e307ca02fa32bc0e307ce02fa043c657010d0a8615080be85470a8c05f467f8e2619fa33bc6a10cc5193e02a807b0c9e19da344c30d05ed0ebe04183ae8513018414480be83cb0794199829680070ba400146818066021a33bc3d700aa0d741c646758d9e0fea051c67501450d2615983528537359410942118e761c842ed406580aa0192036c05500d9019601b8064801f0d2414d400380aa000c37686a30422003c00286808007015433586890005194600980a30cee1942354c6ed0d511b2635e86c88caf195c0514d7f8516171a6bec0550186021403386738cce19ca6bdc413092a119a126c079049935e60db817a9aef0d3c0a083528cbb197436e4d759a4213126b9c5fd0c4135c63a086e58e761b92396c72f0e5919e633c80a28daf1cec36b4d6b837e0d4a39ec60709361902363c52d1a011a7e39f873d1ab103561f480be80870354021469b8e4e1a7a33dc6910ccf1c9c333466f86c60f5232cccf30df1195e33a87370cdd010e03e8043012d193e36480a30cb219ea034c69b0d46193c32b86630d8e35ac03446c38e4e1b0a6b7c6a30dda1b1a001c065000604b2338c6710d5b1ce43564d6d87c602fa342c7270d091ac632b86b09ad7001c1c6468d8e261a326b4c18902591b0639b869a8d171ce434546a18e6e1b0233bc7390ced1a1e34387130d411a0609680650d021cdc3314c75810631d26b3c7410e131cec3844d658d46028c32b86788e330a5c05186ab0e6e19d232dc65b0e31358e67a861e9ac30fdc1e64d5f83fe346a67bc5fd19ed1aee2c986448cbf197c35d4d5d884e1b74311865d8cba1cca330c6610e79356e04683d49ab317f43204d578e561ace39d86b29aab17e46aa46618cc21ca43114d5585820b7a6a9c6130be60c2c3174d518be6150c3164d4f8bfa188a6a6c4c5081e1bcc6a5c6d9084d352630486409a8f045c6a246b78e7e1ada6a2c5f305860c7416f4d43833e04640bd4d41863234f269fc4550c4534f62fb82c3023e0b7a69dc4830c7134e62f983210c5d1c8e39185da9a6f101c2e546d98e5e1b6269ac60f0c8934ce36a86e38e7e1b8a698c6e30e7e1ca2697c5db0dce1cbc39146df8e7e1b7a696c32b065a0b3c12d4d2b856e0a9405f4d2983b20a3c12d4d278bbe340a146c28d04b534962b4848307560f32691c4c31a431cb439786f29a3f103c2124d1d81060fac1b483ae9a3717e418982dc871f018c1c74d1985860b7268bc0b1016e00ba63ac3ed075d31c624483d098d331d4634843d18e1131e24b84c69a2b12241ea4d13814a02cc0e34d118aee18e2318c5f30c61343e2f9860f0c5d343608681f1005d342e30786150a8934262fc81ff0a1512c61f2839180c60d841c844ad896202ec2564d0787ca0e3a682c5770bc2340e24886389a03188427e8cff8e561bee39d86fa99fb15dc67dc4890c7133e62f785e703320be267bc6210c7e33d63948cf38e7e1cf207ec0fd02cd2e0e6798b6d08a22e0a679c45308aa2d7a678c6030c4533be20c841b005d33b60ea828d043d33ae24a841308c92a1e5598453156d2a165428453150d) (ReplayFast.packedGroup 6 0x14f4120c8130a5202dc059806100ba205c71081dd04820a4c2dd85790b0215ec412881b0c8634942574cc7998e19a4226805f00ba2044405814d101a067c6a64cc780be0174405814d036e1d740818d450f6932ae2418dd89863150c40e4c2f85860b7a425c51319b11bbe309830b0c5919a619286688d8b2044227880c8a1f0c942874539816e02cc29c443d80c6017c02e8c31184210f4617450f8a1e19a6334805f00c6334c6638c7b087a2032334c0b7016618bc29cc60f0969143e28786290d8a02dc0598061096a328c28786c50a7202cc05b84b50c52018c6678669198e145c66d45398a1e18a436280b7016612d405b80a5199e102c29c88168a1f0c946a887e10d8a02cc05b84b50a1e32f4412833f0fdd143e05986c5016e12d473a844d0c5a17a42fd86110a1e116c226880b1022130c37883510dae06dc0a18e1f0eba385c08187b48a1f02cc05b84b500c2215c423884b09861bbc679863d0a2e143c6554e7580c6331a6a8c6130c5933462428638993f0b2417f46c58c1e116c192862d193e1b12661c4e50a45327e05b80b3095e183c0528023002a18b464f8d510816330c2a083889987018c66180b7016a14f440b85171a4a16ac6684d518c1e354264fc60f0c5a02dc0528061193e150c20546c58c86333c334c0b7014a39d2003c6690d8a0e2c003806680d301a41094e9d85920caa74dc28304250e561f983949d33185c3224d159a06025a5c3c0d702ea025a429c1c5080a133a427cd1518a504e630085fb02722e042518646827318042fd86030bfe2e1c54f86470c8a129c25285a50b3a0b242308853109e0ca409c832a843b1c0c3744139817e101409c825b011e15dc74c4139817e00a410e816705fe0bdc0d7808d027219da74ccc5318e13a5e18383509d2b1cac37d84fa9d2717fc30f4e918a6235ca747c613061e18ba746c4d909f5355e24584ce8d6b0c146aa45d98c2e191a2eac5310baa1bfc27e85d10bb218846ab82d88bab1ad439882d90baa1882718c4971c62175c2e9854d1ace18f2718c4971c623a12745c5fd0c3d3a26190862c9d0f0eac1e94e018afa1364700854c82270b1c08982e29d0b125c2324e838aee025413a4e8188b237d239bc08301021cda73fc34f052616ea73ec07d010215d410282769cf701f403f81b702f139e636f84488d77185435d4e778c2218b273ac5c1081539a62448e689ce7070c1aa4e6b810602040f4807d004e005c2b48e6a9ce31b742124e6f89220f42736c2b30b9d39a62b78e689cd70e241e94e6580fa01fc7324e69810601f420183d09ccf136427e4e65891606fc0be4e638822109a39ac08300fe120420b847c8cbf124c23342ef8c060bbc311865f0e6908c611883548d03125c23346738066019c33986809cc306dc1a84e5f80fa01fc2458e5d837205f266fc7050e85323e2c685ca83af075c0ec85f08cf333ac22984950dca1bc4262427d80f209f433c411b862a046c1724c8d991a12ec2608c8e991b337c25f8c8c9cb7181431f43b989120ee431c419781be065c05f4aef866a2bba72cc5311691395e581833513c53956297852d1681394e580833513c11a7e34f87289ca3277419a8afc9c9f10442334e4d866a2612725c53109fe392667f86209c8f279419a8b049c87390c5724e45933e0cd45684e43866a26ea720cd990a9d38fe2dd8e3d8cb61cc2179cd7108cd0bae17585d505e538ee2b4855e9c7301440174e3789de1a9e30c85f0852f09f414b86a7049919c62b98508853319c414c43eb833203d409a436987d60da271ac54f1c67092c1944e318dd61d1c37487030afa1534717c5d10c7916161648328894312842c2863c9c5b124404a81809c57070c1a84e2983863862713c44f1a993896227849b1c3e1b5c1a886f11c47067c2624e2189ae13f270fc40f089e109a369c5190da61be270ec40f089e1cf421386d90e85386e22e848b0999386615383549c2f0c6c16f4e15822e0b7a709c1f705b9384608b831905bd383e18a82de9c1b121c31c4e0b890e10c2704c57d0c7d381e20b84309c0b17cc39f4e038aca18e21b4c3690729380627d8dff8dee1c2a6fec56d0b9d37ee2f685089bf30c943174df7892e13126fac481082e10ca6f9c2c3065d37c636b86fb09f6175c2124def893e11b26f6c417086937ae2fa86389bd308141714de785860b8a6dcc0951b71379618a82e49bc715e431e4de1856617226efc7030aa537761c085089bb717e467d4dd98bf218e26ebc253065d35762288d5c9bab15f42a84dd38bc618e26e8c1bf06a1373e24183ab08ed37262428dc89b9b11546a74dcb8de2130a6e4c16108f111a624b84689b8f01dc03d8d8d0822352e6a586e69b8b0acc1aa4dc38e56188a6e0c4830bea36026dfc123086936f627584e9005d36ee22a8427084a03fc1b98db983020f540cf83f7099136de20b84769b6b01ec03c85509b67177431c44098b36166405f81af0812133a0dec59b017d06be0de81af017d36c63968cf09b5f04941714dad823210ca6d5c1ff05b936a6129855e9b4f051c0bd4da584a60ca26d1c2c30651368615785ca9b3f074c12d4d9d80f601e46c74d9b8c3e3666396870a9b2f0a9c1a74d959af6364e3738d918e5a188a6c7c4d90aa53636208846a9a2b01f406b80be98ff120c23e4c53875e0d8c68a418d8312)) (q (ReplayFast.packedGroup 6 0x34143ba4d21899234843124d058906058468284788d3f1a7c3114eff89be160c2aa4efd8afa14c41ca4efb83a6142277cce8b0c3e180452147758eea3bca77bc2a704f12d1e5a38b4e9abb040c6ae4ef58a6e1412779c4831de311e4777c5e10c7135763008d5c9dd701441ea4c8b916e0cdc5064c6b91760cdc50847c9870a1de610385088eeb037c01947238e5a35ca06fc3a3074e020c3ba872304a2059424180de8eeb120c31c85dd0c8e0c9c3e483a30496020c1cb88531916017c03082ff1dd617d42f98c6b06761dd43b787810ef21df43b3875709b237542fe840f05763bb6382870a9dd7100c0e184ce9cb7160472d4ee9851e172a3e7c193017d1f2624183a3074e092c041839702ca094431c85dd0c8e1f2406fcc8b005e101404784cf07aa037c77447c98bea17cc3e487cf0fae1ee43ed84d90bfa1ef42a984511d753ba602882789b670cec19988d0839f22bc19b8a04838f14fc28240e39b66191a043c33315d500ce12881650066071c1d183a70106021c0e780e2810f09440b28033038e120c1d183a701060f540e78c8b010e00ba773c51307293b960fd85089dc70c2417a4eb383f6142a6cccdff09f92ffe4778bf98a6223b25fbc45517e30ccc5604be788aa2d425f1c455089e2152071cc8b01c600ba5f0c5fd1a012f4e36b8709084a175c2a94bcf83f609e25e6cd991ba9232e503833711611f163e2833b0666232a3e2c8a9066e27fa3acc8b5066e282a391c7590e451d8e14785c880d31924323861500d114ce36e8e1e87bf0a9c13e42fd8c1e191a154c455089e2c820c8c5cb0b9e0a3c29985b08067071c24183a3074e092c041825d02ca0c9c12886390bba191c0198c8b005e0644071c0e303f209e20c8c3d5010f01441548278806717d42ee85f3072e005402f806102520bfc3e283f707620bf4019803d86761d8a019c06300c201740298bcf007a040c019403d97fe2fd45fb8bf117f22f340c8803d05020f7c0618086979f018402f8be917c22f8c5f3810305d21d5a17ec7b90f921f6c63987cf0f7a13642a9849b05fa1c3a3e2c7c507a900ce030805f00ba00cc3ab8bd717a60ba45e741c789060e8c1d3808307760ed4049808f038e073c6454cdd86762462645c24f02c602fa0e3c1c7191532360cf83529917020c0b28251005e31ae3b1833b0f71071e13681650252071a3acc33b06661d620e3c63904fa071a260c3330676235a13ec31f069d071e2f98163038e09f42118eb3182912f619d875c897722dc6ea88ba8847113425e84bb098232342118c6c897b31ac66e84bd191527ee7458cf113f53ace60384bf182d31ce22a8a2298d7108c63984bd18d51c8e3a983370f6103de0fe872281db03b407b46d38a561b4a423c52d108d001e06680068e4f066c393464f819a193a743c56b1d6538c62be8e309cb3120c7434e1b8372386a6f7c52d1cb11c1e2098dee801f033c007403380661c1a770c4851dc11aa60cd86a89d630364758450f8922143a735c4891cd534a62958e208d6b0cfc6a44653822e1ad22e6c19b0ca515662ac8d28847308e411f85cc800b145c0024ee182c211ea76fc16108f217bc1974edd87ea0a3c05f4ec59d8a1eda76dc33306721e3276cc07b109a33ac42f4ed78bd20ca276ac29306a53b4619d8ed09da70cec3bb4ed186721d3a766cecd0f3e159c3d14ecf86721e42766c5750ad621ba765c72d0c413b260df8d569d8f17a419547a586721e92762c3390aee1e42761c2c905ed3b0629886249d7f364c6754ebd8c2a191275dcd990c453ae627385670a093ade161832a80d30fbc147855b0b55001600280689d6b0cec19e894c890f121c2194e55968e2d342bd8b52968f16042be8b469ac714ac2988b4a8a3b2d0c72a8b3c89e313c401743958bfa358c31e428d8a3a0e520eac1d5051916a62b484f30752157210fc48b109507460e8821e8b4f169c05e85a89d67094c13946d389ae38842c086d29d6309b4757c04b012d194603b80e903121942084c03f0211211e2ff84d71d2a1882418c8471062114c415484788aa11444234e9b8a2e3a6a756c49103013aae24684349d5315cc753c5f519f53a9620884249d47198431e46a988ea059a13ec5f708bd093612686a904f93a8619288549d3f12242694e758186063c0014e1789060f426a8c56f0a091cfe244873e9a9b17ac21a4cdb803e005422c8128999f124421a4cc78b020cfc72d4cbd8c02188a618c33b0ecd212e2b886389037183c315481386761d323e2c023002a17dc2fa83888353058474e4065835201923b5c5f50e3b15cc68141cf8ed60cec3e241cd839e073432a46db8c3e19a632a87288cbb197430f466589ca1412314c5f91a05000e14080028a4b0cec3be45218a4a179429046278bfa18f229cc3ab0ab9143e2bb809507a90e3668181668483078427f40118cd214e43138629089a143c408845b1016203433287010e3a0fdc01180150a7a150c2a0881d07120902002c011000a0e3229cc539016e02cc19286bf1aa220943f087ef067e12d465e46bf8c1e18b2332c05f00ba1b7437a8e1f098a03fc0cf814c8a730c84334845b0db618b43088539102e39d4030884b19450de62b68502807300e403383790d7e199236dc5411862143c3348cc71022008c00a838901fe189c1fb880b101a387c36d86ff0cb6) (q (ReplayFast.packedGroup 6 0x23dc47d47d3944e3c9c51641a18bea06843e98913123a33ec19d8f291baa15f42fe87030e8a18f44858e3111c9242e485849b1205247619d892f121e246c67d8918923717f422a8d931e0d244e2fa8a1f19f6244a48bc8b3066e2822489ca25142e38c450c47d38fa60cec4968b7719f624723e9ca711e7e33ec52d41a18bea1f4c0d0890d867623b20d0ca6f116e33ec0d047d3921a29d2391c7230e85161e22a8b348347104426f86051dfe1c2c38787050dd60ae449041a194ee296452687d30bfa115424b8f070dd61b943a386f10c4e128426284c30b0e06840d1867483330be407ac19901ea059a484c33f13e912ee7998191049e1dd41cb8069122a12ea46ec4c111fe242446d833b0666237479e88d291b70cec19988da92131f146358dd50afa1c2c38187090e8a1c5c48085fd0c7e242419b83471162244629885ba9213281c5018f0b09b210440ac8f30920322e419b8a0e91ff236464544bb8496108c24486390bc612ec78b88c711fa0cec47f89011e7a23e247ec8fd067624247948dd50bfa3aea484c45111c123f619d8913126a15f460d849f1211231e48688c7067623f2463c24b067624cc49189110bfa136420885530e161c3c38286eb0576363446381591d3924561f785ac921b0cec49844bb921a12ec5198a2f14623cf451544bb922e246c45c88b11176245425d491b9236247c5128dd50e1e1bac490cf351b19247e5238f4308a228d248dca4f14f210446ea870f0dd6119424f8a40922f293453b8a63082213642a9870f0dd6119424f8a3e921b29cc5388a6114de292c45a8a2d0bfa14c4208890d0c3e1cac36b86e51e8124362288a3c88473c84211890d067623de78e88f6921b243419d891f123a245c79e891a922b17f42988eca921b248419d8b7708aa24347188f391249243648a890d1baa17f42988d9a96ef244c718893492430cec4998f0d1245108e78c8cdd16ee0cec487892f125a108c4904b7797922e7c5bb8bc71a973c1c20884551a953c8679d8f21144e3c9e7938a329e433c845298a5d14b6296479ec5311baa17f4765cecb0e153c8679e8f3f08aa3d147a18f2111753d165238e3114cd3d0e26c85310aa61c2c387872d0db21bac745861f14a2174c7a0cd8d02de109a79fca4f1c6229e279eca4d14ee298c6efcddf1e0d3cee5398a7114c229bc5258a57145a108e2fe84550a62108a79cc4d90a62154c385872d0c493cde46e8c6a9e6b05641954f338eea0bf42f98191072e18e42448f33039d3ace2a08eb2959b0ccc5664f338be618e41de877503222f3c78d4f318e0a0ae41954f2f8e123cb638b85b8979f0a9c5e74f2b8c0a160431e4f1b8be618e424482fd04960e5c78d8f249e4f28bc7188a289e373c9c7948f1b1e560cec4724f2b9e5638c419d88e29e573c345a04f1b867623dc78d88f49e1b13642a9833b0e1e3c344884f29867623c2793ca25143228847188a169e4b287c78bc33b11d52bee19d892e95ef2bec2c08af6839f073c260c4c1143d073e78b81cf144a27f419b8f2091b30cec19988d896ef24ac0818b7691bb0cec19988dc9e4715f42c18b489e4322b471888b69e3f0c8c1a84f1d91ea240478dce3111f93c6619d88fa94d315f42c18a68832336c40c84b0788a62c1a211c61f0822108a786c6eb1e0f10447424db388223a142fe8f0c9b630fbc2008d318556172a644ca4b14ae29c4539841108aa3a1469984248ce337c4395463580a20e220c8c2ab0ce21dd41d7836306e218d42fa85030a1209c433c83b31a5e064233cc5c307a918d63ba8f090ce232241388635072e3c0428d88cc8c6b09c47808f171a62146c7848f01072e18d433c4d318766172c2e7853b0d4634be76386468c6b0e5c1258f01075e146c015801b0252038c78a86348cf322d45058a57034a19e2466c19f0cf20ccc4668db28cf3073c78d8a03141e19e45004c898ce23c1c13c4c6d867622f2211cd311d090676125832b1d3a038c0ce82b90256108c26083331b661f1419d88cf11b6237446984110bfa13646978e848847322431a8c6d039e0cdc21188a898db3c6426c8553066e1c2c45c8db1114518d650188a5140a284431a849702da05bc6364c89949622d45058a5713ea322453948cd8676233c46d867911993c6e19b88ad117219e44554f1994ce29944f9833f05dd19c615587751e0219c4263cf17098d35762078d5c9e2f0ccc789c33b11913c262a187250766173a263c3af0056059c0c9832702b20d8c1b88f0104960e5c2638f1307663c242fa85c30a05322624b81a5067e322278ac337114d3c4e13c85cf0056059c0c98199003604a411b8235029918d678589fe898f146c1d7802b003604a41b1837106de0e5c5168a4b116a282c52b8d8d0dce1b9439686f1098d146e2018c52898f069426386350766172c2e785f1084614a428d85fb0c3e1a8c17e8a70898f0f5407183f7098e29ca338c775075e00ac0b3819302b20d8c1b88f0104960e5c13883b5077a19c43ac80e3099e1304788c33b066636cc46788dd11a6377c2344f0f9b1a3c3669886208eb3092c3ac8f098f8a3c2c19b88ad1e1222c2785ca03140e3c266c68ddf89b2377c3744f01855e34141d7802b1e023c1c13c8f0507660abc2e78235069d3c1e1de8f058c723c0e2f1832a9e03059c0c983529a0b10041f785ca8eeb) (ReplayFast.packedGroup 6 0x9c41ea4ad382ce02ac01583ae95a3126c5bf4acf8a622d42566c48d070636fa37bc70b0dee3a32514c6e51b95289e04a883988aa24d4312419183221dd43a2883910ba21f4504c333156124ce4998333159636e4569493386662b3a43ec85d0976021c3a2824f0922092c0348deb012a2ddc1cb887d1266363c5048dd515fd28261cb8d8f09222b8450485fd15ca11340dc8ba290fb21f41998ae71b722b7a492c455166521f61998ae290bb12ec043824f012a2ddc125839700d228a442e8bcf012a092c4928a27159a38c46ea887d16d52b365ba84d90a62363c38586f71771289e1258b7316da363c38786eb19d62d7a492cb6516d236e45b1487d8e2a337242ec09516ee28a443e8095072e24944998d8f141237545d88455036e2172504cbad123e2f02492c095124a28242fe8dd50e161c24396871719ba34fc5c54a0989222e645c884d90a6211542a9870b0e1e1cb436c86f50c3e174c6dd4925974e2e5c5c785fd178912ee0438745049e02542488b7709762494199872515a12496248839700d21c945148b7d16f62d9c7188b6e8977282425d80870e8a093c1258397144e2b3449989251baa0ccc6c78af095ff0ccc57a4ae186662c0a566c3331569289e127824b072e0bf457089330aa613641998af28977021c1278095049601a45e784ba90bb104404a84911c5a05f407f8159084e34cc6c644bb89221c941cb84bb1266154c26c8bbf1baa2f0a25dc4910e4a2cba043c74516f22174566874516f22174127809509222ddc0418397144e01a457f8087037205f425d8d5695ff247c57f4a278e8a2de4513885d849e01a45868095179e217243ec095179d217604a8b7714520e5c42e8b8d173e21f25d1c491010605f425d84d09413094404a8a0916ef008c5bb4b9f812a12441cb8bab176614c40db817d02b23634373872d0b0e3a2a43ec87d14522eda5c6c41108aa247c49a8bc91d822ef242ec09510ba2e545d18b9f145217f42988b8d08aa187c39589350df6175c5dcc4fd03ba3bda5bcc745092201a45fb8bb90e4a2de25dcc24f09222f2c3928bb895ff0ccc57f4bcb8822025424883970e4a21e45e58a29176a125c78386e70dca1b643788be71b352fde248872517412ee61998afc90731dd40c88745049e124412583971262038c3e9883911ee218c4898ac7175e2b141998aca958b092c26c855306661c2c38786f70dd62b1456484030a1e171c1b9852909f52b166758ac4975f17f404a83971266247c6c7849115ca11345998b058806132a572c41118352b1e563833315a52b1e1cb8933124b0ccc2a984d915e9244e47b84910e4a244c492833315a1249647b87d3072e24cc0d18d8f09221c941cb8bb9158e24945d74ac78822125c78386e70dca1b643788bf71b35244e1998b0490c7093c47b87d31262218c572891306662b1a489c5fd1226092c1cb833315ba2b7c5e2c4551713136475d855291ef1f4c15788f71a0a008c1d74ae590ca23dc1998ae690c71244392886311ee2b861998ae490731dd40c8824f0fa61244071874515c2109441c88f7159910963e98931012a124468e839708222e2428d84030742143c2658373089a10941c486d5009e1b8c0bf81591b192e262088491012a0e5c5c48bc50bfa161c60d4bc5812a2edc22a893519e22abc31186250bfe14a46448bc4971310442488725072e2ed45e584971d0a1b9c37286d90de22e246cdc4c5084e067c07f8e2c9713113c5c44ae1849e1f4c3a2885d11ee289e1998ae089770f8c20284ba8e8b24c43a24a099412143c1f1890b875e0dc47724745849e092c1cb8745144e242c6cd8ddf1dfe1c244998717145628bc5198a3119bb14c466e4eff8aa613645338dd514c5377e5238a4f149a29446dcc5311baa337438ac6ed0e29366e24887249267104404a849101060e5c385870f0db21bac6c6815902fe03fc21483730a1e0f8c1d78023126533762be8e010b722f4e1b983f70a1d18fe304833f0c7d242e04a8491072e29845258a2d14de29cc3928a71121617f42988e5d02b23c3a514c491010606fc429817d1aae05746b64a278e8a01a24f5c6030c4124ce0be80e10f7306ac05f4745849e124468e824b072e038c50f87d3126628ac5138a330f72136447b855313fe1c2c38787030dee1bac3a289eb1452100c28785c706e614a474649eb892e11a435a81591d3a27aa499c4910e4a0e5c49984030a1e171c26583730a5211345e98a250e563a2c511493389221c9404a839719ba104453c8933123e294c26c85530e1e1bac2328d93893e28da499c49114ce297426c85530e161c3c36c893294f3299453c8ddf14b533762488725072e291c5278a4514a2136422a85530e161cb47458cf10a5214b44f78a491913086c29047d38922020c1f783af00460d8c3e9850e9837188c39586d70dca109c6c680ff02b205fa5bbc0b7075d242e525890b145924d6248893494131244041837d070a00bc0af810b02fd24d639587330dae24ce37a8dba926312446f54925880614ec2e3491f8822124478386e70dca1b643788dba923b1bac3a3863c9227100c698490b94e229cc2488a57191211547838d4b06e61b9407f86f11b7123de2488083055e368468287d3880e3c1425dc15d017d06861fb85b883231dd4125839703223ccc25d85f500d2068467d87d30676)))) (q (q (ReplayFast.packedGroup 6 0x12442948aff16fa21f45c7891b067222525c7c33911252df645688b91b6622ba57fc8a1123f0ce445d48b196fa2812429cac501c60e5c0008b8f1162247c57f8b7908222e5c19c8852972f136437486eb0e06363c19c824b0b0a258c15d86090bb52de619c89ba95ff0ce44e8491f872e17f45bc8b970822247c19c8aff08a2269257fc4d915fe256c5d1c2bb173f08446e14b99867226c25cbc33913012de653c891b067226fa53cc33913651d9610d876491632e3c1cb88b114ca293c52d8a7909b21044783824b0dce16144fc860916f21c12458c3971162285c50c891f882213642fe8f070dce1ba43828703057238cc6c748b18bfa0e5c4588a4714a63c1c24b8db3123e1bac29483b50e8e378c2e34b8f971e28925c8c33913912e3e19c898e971b0ce44de4b8b867225e25c4c33512992df619a894296f7280c19a894092f72dec199833912f52dee4a78a11866a284247bce83049e23da5bcc2b906512dde016825a96eb0acc7844b7382b20cb228dc0830912146c31c80bd0176178c696832902ce00a412d485393763c1c4e3451b875e006c244851b10a6025a582c48916092dbe15c832e81c715bc0714b69927a0cf44544b67866a283a581c2c90b0a184c18581d505ed235624d863c91670cf445947d38c260c2c17b4721867a22c20e7c1630e4211e2071c0e3039d1b1e26b85ff0d8d1d3615d860b0ca9073e3e9874d090600040e788d48fa70cec3e9493185660d3a3e9c0010e9a1f4a44fcd7f0b9d222e29f85ce8edf1154472474d890637ac3a68ac50002120c0e7876e8eeb25e419c8a0e8edf120c3b783390e4a227a3b7c72511711d36562800116061d3424181cf0eed1d365818ac509060e8c000808316d21dd420184cb099e073c226876f06721d3444581b31a562d9c2e7476f8806133c469876f12611dd65818ac5090600040e78483072e18e42f18e330ee92bfe57f858496db0ce44b84b6986662c0a5b3c4d90a52189439586fb09fa07844464b63866a282a581cac50906073c4534aff84962e22570c33512752b4e19a8944926318e442985e312612b1e15985ca926306cc69580bf1262172a562c001122b0cec48a49338806133a498c28f0651245619e893a85470ad415149138c26150c187862c9217086c34449098672222a47ec887066a229246ec3f70af2171a21cc5ff0871235641988a8919b266c19c8a2c918f0fdc2bc85ca90fb0ce444f487b8af218fa431c451112121762428ede909f137c2c1854c8cf30cdc33c48438672266a419c339111d20be199833912d11f4e19e893c8f8f22d43bbc33911351dd63b68d8f06721c2c45088950e5a37323b6c339112d1d9630c8ec28eb30cf44a44745867225d2361c40d084d19e619e89388cdf0dc41b1853f0a05131e19988d4897711fc31c4471883e059423c40e381c6191c2388ec6887314b43104425859238da211c90914e50ef62f7832a876f12140e7c1611de1037e0fd82728003000406f83bd039d0e2e76b864681bf000406f41cf855609d20cec09304e9064624180df8c72021e2f183288003000449880df0eea000412583970e8a021c25d885d10fa01a449940df8eea0004248819104960e5c127874501c623dc3e980df10c6244c5638baf158a20d206fc85f084a20ea019c755066e1eca000c1910496020c1cb824f00021224392803316ee073c06f83e3076a100c20280bf00d2245446e848900ea33ec0d98beb17d22fb4266863b089a1f740ce8842839f3a9c00041a386661d6a06fc0df0002122478240df800200cc1278191072e037c034891509121c941258cfb0996113409e81a3118e23f419d876483471f643dd87550faa3d0c3e5413d9e2e1f4206fc00100662ddc244824f099e36c40c9884e8067037c7794001832200cc00084f7027a0ec41f183b5075e0dc42848503046e068c04c800d00ee01d461b80391839068e2fa83b307620ed41f183af06e2140c33c8ad30815067643387830206371a09ec0010066093c0c88397027a0e2c1de83b700d224540d18eb30eee073c125819d10321394772419d80ea06742bd833b18ce1db43b484970f050e2e6f58000839f20f4419882f1c62210a0d1c7c30fa21f1c3ea8e310fb9067644181a310c104f643d813d076e00cc4858000827b00040198db1075e0dc41b18ae08003064403b807500020ecc1da813d17ca18e209ec03300020ecc58183e3075e00ac0b383b51e02131a000c13d049e00cc21182fd122a17cc0e78d1d032201dc03a8639077a000461d8c430b6a310429e8e54827b073c0198d1d032216cc0008db1033a0ebc047866e8003026400680a100ee01d41de8c39187630fc1fd86d10d86199c1c58439088a30f461a8099000201dc03a813d00ce30720cec1cf15fe00cc6d883af0056006c0948b770106093c05f83630e4a0e5c0ce83971199073e57f8033072e1d6421182fd039d108e019824b072e01a42114b0384960e5c31c80690be6108a3acc0330eb200ac1d7887b87de34c23acc759077a2bfc0198167098f0aac05d84c68eb300cc57f819100ee092c1cb872501c61d64788877790d2217c43f8777107621ec0818d4a95ff00cc12583971e0201a42118f011e352b4e0538ad2806700cc7794ae78c22149a572c1a5192124062988a2091b7236c4804ae3875e0f8c1ea4ae18a12) (q (ReplayFast.packedGroup 6 0x2b4a5b6c33316d9206e2a1881a9e17286c784c33315713c1e4ea8efa9e030ccc49f4ad39e020ccc5694f0196da281a77fc74516c51afe19286be9df7210c4fe4ef3866625024eac33315c1090612084fb09ae2752778c49509893b963008d949ac30dcc6b04edf9b46096c76bc0bd051e3b1a765c15d07ea12ba763c4af0c913b061258da29d7f0c0c16f4ebb85863842759c3151c2939de161831b1b5539c62fe84551b221b9c34081591d6d2bb64e3833515d939b6395870916e52bae57583351385392619a8abc9c832b0c19a898e95ab2b5419a89a29c6b1b9c36c8ea49c63126c7954de3809605fa57bc3250c592ab63028b1a95532aa430486b515ee18f2554caad1e562aa20a5c14b1b4d377e2be86090c7937361fb849309852ebe0ac8bae9b970afc15e867f8cfe041a6e3c4e50a0d2dbe1258b6e9b87124c3234c3d8ada142a232c465187a11aa346c31f1cc1004e0ad868d0025348e69186229b7f0c1c7304dbb8b3212ba353c5f509ca1a9a340c4110d0136e629f82010a153686720862098e72844484482f905e2dde5bb89fe987f0ce44c64bb386722652176c2bb0c060bb200ec32b065a00741678c4296232864584cc73142502b60568bb2960f36843da401d80fe007461f42a996120aa45838b109927339464984bf19cd36ce60e83289b6300840ed8255017d2c265848db1167105460db817b07d60542621cc43187136c62288b169b430ccc3f74d9b80fe0caa3c3c787066a1ec2555c5fd0c0617fc5554d7f94e6125c5254d759446356e2298a14946b293c2298a3497cf183c3238d3507ea12bc0568be6945335ec24a8a28987b056461e4d3f89be15ec2a74d338c0618044f64d31866a27f268ec335126d337649f8335140132261f684b498cf319c52884951485319e24d84971469310e05a825a9883252c19a8a0c987f0cac1968081183930f62498d2e987701fc040832c987330740178c3782be0caa61ac9bb1af626b260ec2cf05a200ba60dc07f00fa05fa45ac617116a0ca25fbc62317db180c3008a7e9173123c45c4be5865a0cac04085e917c92b8e57183d297d70f4c06d840a97d30a1c12d4be783362eca5f2cd2d065a2f3e1478644979712bc1fa864497930ca42ac85f0978b15f43134bc38672271a5b9c4df0b0638d22e9c5d30a9e119c1258b72837706ec1a9451b8232146a5e0c6190436139429b851e9217126c56a462b8c32242a215c5e7085618aa5dfc3091d852ee671f8d72976f160429785b8871f148c28f83f3071d2ed62b68dea976702e469644e384960cb2250c49b08a60e52126c57d0c1235cc67b872b0e621ca41a083430e12196c6798dd50a9a16ec2dc84a109c6034c126496f86720ccc4b74bb182b211aa188c61305920ca40ea83108a7b14f473b4baf833e05ea5d5c24b0b091b8637086e697170ce44c44b75969e14c459f406980d20e2a557c5fd0c062aba568c5731b0d22d60ea86888e8b0ccc3a2475991ba1d6445a4ac58672268a507c49715a10c461888ec2928f0cfc39e49099712283a459c8b3128d23de19e88ba9173046421a489f83aa0ca21c1c48d01220e0c1ea484f99e227a2421c33912cd0006000866f8ade361a2d8c5ed0651149e6ba862287c73ad445c438d99fe187a113c4eb03de1412028c481082e014402684348003089c0008a2d158a210a071c56d0cdd000600080e30ade2dd2071c56f000217cc68182270f8900ae19c89a08003038c000802b0ada19bc1d782b31a090dc644f825a8057000411380e3171623dc4cc80e30ade23dc484837107de0ebc016802b071a0f8c1d98dd317550e3605c828f06520cb42f1838c87c715bc2d8853b1cd90dc6071856f11ee24241138d1d072e2b1c1f183b3075e18e41b885e30bba0ca40ea8527109d2eae12d8328958f15bc56348f78ade3c04157856f11ed2e2e1138a1293330ce44cf484f8672265c4d0884f133125a62b88da08003089c5c58bab0ade0ce4000896897570ccc5c5484f8bfa14b4765884e974f39247464b9788a63afa5c5c22713fe2b145bbc33512792d8e5b189489213038c5bb47019d1a39c438046798cf20ccc19d89088edb0cec3b6422781c6089c5bbcac50c920e2c1f7859b16ee0eba47ec4911ab519e633c88fc958b15bc00042278ade089a46ec3390f8f0cec44d4777866625b228dc1b70301089e113851b0be62b140008d030f8d146e56282270a36000420188dd17163b243bb4b8b880613045c3c1b91aad237645a89491d922d8a28dc22701c6000428d489f89d63bea28dc39712422bfc28d88dd113e2ed246ecb7d0bfa3c1c24b84551b661bac37285290e8e1bc431e88dd0985146e28d8afe96fb0ce44e14aff936e0ce4525492194e60ce44ef489f9236214e19c89dc8a3729c448d8a56844f146c071822707661c92113cd1d0a86171c2e7889f07de16c41d7861106e218b411385228a37038c4298403158a00044908489099e0ccc0dc851b121128461998b8a924300044298ac501c60e5c2448403099e132c2268b8707de248445c8aff12992486508892116f92e1e1d78c530036035c68a8b871e0524862e385291d161cac31c86e50bc624825bec941115a06fc19a8a029423253c45d81bf14212bfe19a81bf141d0d8e1b1863490a72b14071839710a617d4000866f075e10041f786390b8e) (ReplayFast.packedGroup 6 0xa543ba8a1116cd1dd61cd82950eea2bb254cc56f07a91dd61cd86530ee925e61818d188eeb0b0c3a281e3052a2e9454c89e5137625e44b1833f1e6a1dd254cc295066a2b023bac4970d0235c46a44745852a267c3ba839b0e89270e2be8ddf1367359c2a74745852a39120f1c76b03c61d144df89f105861e16759876b13851d165cb81e30ed61d145f2815902c205743c28b7f154a115454c89b312ba180c6ca89a6954b0fe43a24a9988aa33fc5528ee5153133fe30189e31b2a2e8e19c8a3896ff11541618da31dbe074c68c82e3060203fc5bf86dd0e66188c300860315312dfe2138e1f08222dfa3c2c76b03c6265c3c2890b867228aa3c2c39b0e8b2e5c0f1876b174633fc485876b0e8a11544ae8cf10e561b945d289b30f0a269a67fcb970ed6078c5d18cff066a35826ccc33313e5358619c8a0699ff0cd43b58745058611545408603174a2b7c6c886e7065605646bd8ad8975f0b0c08b82e2974b0b0c79d4ba39e3a2b2a3a2c6170e892e5e0f182950ed625b64e8896d14cb0ce4532496d85863acc3b5829513a20cd4579478585863cd46bd467f92ea25b44a884d9082215fa15ec455128225243c48785126e104426c860319e21cac36b82111d4a109c15e82bf06ea0ddc33f4b898a62098252dc33513d9295619c8a4e946328444a646e38dc6393a514c6eb0cbd1ebe5758ba484cb04840fe82e284c3098438b86fb0e12399c1328f468def1bdc7a34775867228c23a2c303113d078e34681e28cd3271c328c33914b515fe3018ba287f3185c184889e87370b0c75941e39d76078c45843998cd233c20f1c1e306663aec66f81e307360e6469983f908aa0cd44a08937127e33c424a8a550e561ccc07f86e50dea35ec2628491175d0fe6199845516c6058474e8d3309b20cd449b893f19e2103c776439b83c63aec14a8a111711078e67f8cdf0eea115475d81e31b320e6c3a284d9067225ac4a88601081e0aec108872b17ed0e6e22a8d331402280c5cb8397092215bc1fc815907350fe624a8a291ac238d21cdcf0315d5078e0f183998c2e0c3444f41e388aa078c19c896b12ea25dc300853114aa0b5c5f341e388aa24e43d78a0b141a34cc5008a030a62103c24a8b9717ce187c1cc839b04ca078c0ef82670e561cc439486e50e12196c36f84671e8e16f4224857f07f2194267fccdf0eea3aec67f81611d3a1154779833912d625d44a889770c02103c26c82bb0a621b6a779c1611d3a282c5068d3314021364298840f0c3e3bb6395821105723cea3bacebb052a1dd26ccc6171d3a1764322815d1b7533fe57585e31e75337e75d882e97cf187c67f8e6696db1bec36b8e6716da109a575c56f1a052b5619a89ac94ab1154311872b0dae387c213841115a928de19a895e8dc31b8423343bd891e058420b832b08fa2b3479f4295877a0a543b589bf13e236641618a3693e30ce452949c3937e0cd457443bd852a0ef44e189f10672295a4f8c2c313e228de18b8eb705be05cc1a849f1877a0a5457549db8672296244fc2c9113e3b0a1dec3bd1b322f9c5818295092238146a38eed09b22e644ed8943146e296452a849f0afa099466f89f093b70ce44d2895b13b6271252aca3714b2127c4f887410df614f46948a5497332e645224eed93920ce452e4e2f8c0e104c24f82f30c81366614a8d471161276e3038413093e276a4b7c0911d5922c64b788b093e327c452e8ddf14b10e9e2428161074e3cf460e43bd82c22f941de4cdf9ace3d1a5cec53d173929e615d860d0e0929b60ac817a93b70aec4ed49e394f2291a4e9c9d30672299a14ac29506470c8c73049db99be377a29ec3210a791c5639e8d49152d182e38a860b12411c5653b833913c5182e26c87150672276c4b2860b0af60aec7768f468e2b253c536852b0af6098438a8f46997338bc2a74b6d81fe0774171490b96da25122e9c49709b215f42e9863c8d9f0564233426189b216ec13082671b323d1a14ac29502b212447028f451a8e32e448586cf16df0ccc62046cf9a8e0cd42118ef30d9e3c02485c90b123b3c84506490b92162dbc4b5896d123a25d25b7c90b13da0ce466e8b63123b181c6bd857d123927b619c8a028d9f181c6bd86eb0e8e1ad431e857d0622257a14ac2951a8e3c3214ac3111e1e3d142568cb9052a1244702832b05720ccc485833912a225ac4bb896d12ea18247a54423892e1b3a14ac3111a8e319c2488e051e920cac19682b9059e096c143828f13da108c5b7833f052927b64f68a031416279c5068a011e9713646ef841319bd3d266a38c67092238145b18f49066a2dba4f6c6070c1227b25b7c4d9128224dc4a5893f0c122dbc35a4f4989b2280c4f38a0d140218246a48b6f8afa104c3a0870904222dbc7a34cb99a8e3d224fbc2c315a5242e24b890a852b27dc2be829519713d26787897a92e71d141998f470b0625ca7a3c4d90a9d3d160b08f0f077b0ef479c4f439716287a7a0c5ef1e753cfe1d38c1c9e7b0454048817e9e7705841954f3982c231fc6e483a3015a12d2799c3bf02f93cc62948e8895e30ccc5784f2786663c82421c33310853c8619c89769e3b0cd44cb4f1b9a6a0fd417e4f19892a35ec370c6e108910fb61f684ae9e2f2b7c19a89b29e232b6419a89a6843b363410e854c9e1f2f940b08be69c6b38d47274f0d8ed6))) (q (ReplayFast.packedGroup 6 0x26dc4ef87a30f42266c4af8411092e15fc31184db09ba1cac39486d70dca33cc75284270d0235641bb81010025039e01582c90ba605440f18aaf05860ae40b487d10f9a29cc4a48a2d066a282c2718a4b1afe10440db8a6f13f61cac39486d70dca08446f88cf3084e1a0426d84dd06ee356407380138316004a271cb6700550af615880be83af188c395870909c6363a0a8c15100560b2416185e90bde0af444f8a4103ae183419c86e1108e136438284971dfa198433789608cc3125c2fe857f0c46104c33089aa8e0b26bc20987748dc3268c4de84530e8518360eb802b0bd20af42f7889f1482054426c82c905860ce44c88a3109f6125c77e81b715e62d6c38a8b8889f7271c4d041d780560b0c2f782bd113e17a45208c6703ae0b240a88d3309b20ae414a84fb1aea183477e86e1091e26cc532460d891e34cc5c88a4289f7319c6998a3514a23bf43708a4c877b06dc1a441d7805617bc15e889f02a20b2416185e305720a540f18b0918ce075c4a78efd152d075e26c81d7077a2b542488aeb09f514ce2088b9e89f734cc5328a2f147e056420881b702f6176c07f8532877b34cc5218a33081e08440db872b0692187c2988a7683af294456a81d6857b0af41de815109b200ac16482c30c190af601582c3059205441de82bd09f634cc26c82b914b6259466e8413173d18363bb8339108e2b6a27dc941127e114c27d42bd857a0ef40a884d900560b2416187770672264456d42bd877a054401582c9058605a45bb8d3105790ef60158b670c1a1cd419c83330f160ef2306c02b05862d9c39a8787077905462e9848f09b200ac16482b90bde0a540a8889f13f2258c4d689bb0c1a104c38286e7136630d24fcc29500560ae416182c909b2174c0a885ef113e0ce44fc4a4197ca191c765864493f3123c4fc8a410c1a293c5c8c4130e0a1b9c6bd89b382b204646bc489f82c22f9479c4151852a284401582c3113d00ae0158b9716fa2e6426c802b1722323479d8b9702a216141fc824b03aa2efc2fd8619176626944d889c91382127c2c189b30c792ece19c8b9682a313642478339134a26c44ad84130afe113408c831f02a12e665cb802b052a2f0a278c4ef09e12e465c8829505512e4679d85d3172e00ac5c88bb30bfa188c16983391732302c4d24b9183c62e5c0158b90991b00ac70888b098171044600c49f15492e5e0158e1114312e360928e0e96ff33bc4d4c37b0869248629887231789211e229897e805724840158453108e22d619c897e805722d4423802b12420ce44f789a8916b211c015892116fe22d25c4c34913392dfe26c84971dfa210c0db833916b6104c2bf8e9715e52d6e1a489aa95e70d244b048b5908e00ac4908e110d1a136419c8adb116a25ea56dcadb082615fc199895095b70ccc4b54ad58afa2e22562c411154b1cac3728f3508cd29be298834914dd27be30089ee952f2bac4a548478d1a211a532c745147d292618f835093df26d419549e584961c247a349b582b236524b2c45319b91a7e2fe869e908f00ac4908e1119ba0cac0ac874489f7123c49f8937092a33c43a2873302b21bd46a184c483af2bac526402b92ca2484708829500563cec27d81d70e86114c5624747860e24c23a1caff0bfa0ce42118efd13721b86311866185661ccc37a8395991a13120ebcf3b1242075c2298b1483af0a54708892112ca00ac79d84fb171a0a54708892112ca00ac79d84fb06560fe40ae83290dc23b5c12d8aff0496123c2fb84d9067225642bf8623081a1cac0eb87090c2a3d1c4da857b108e0e544dc44fb946a13ec6338a51149619845e2866f1499198663387430e8e1cb437a8ef9098a14c40cf8349149913ee52584d9091e0cac1fc832913de092c678872b0df61c247a385790c8a179c30a8a490a5a15ec27d8a4d072b0dcc159843502e60d4a015c965124238440f1802b1e7612b43308a650b0a07545df861915fe279419c8423072a26d2532caff13ca136419c8a31932625644d18715881e15fa330c9e518ce292c330858503aa2efc30c8a49072b160c29683948cc3292c4f285fd13de0cac1f586610e2a377c526832903aa2bac60582e918012796229845516b5264622984551321274673c872892cb25947088f3b0eef296c3bb49659c223cec5bd49218d1a0a547088a11113f0a54484474588a63b92370c6010c062a5a328cad515b504ae0f681fd005d00ae2e981e30ca200ac3a28965113e3a740ac858503aa115437089bd08223b8c5df89af025617ec78c46e1913e3a740ac858503aa115419c8a5108223b8c5df8c67148604ac2fd86e0913f248422a84d9113e271e4de84110ee925963a281e3005624840f18f39081a058474e85d308aa13643ba889f867228923bac94f0afe25923a2ceb30ca100ae32881e31d6600ac51946e983ba346a328c1e31c81174e14a876b0ba6274432882c314c919463b582950ba627443288af31d662992328c33513a1174e14a85d3138e1dd432845d38eea0a543a281e314622a944f2894d13ba136437485ef0bc60b244b18f39137610445bf86e70e161d0c2e98aeb13c11ba614a89dd13ca3cec4dd84110656056434086e70dd21c0c5b989d916fe258c1848619113d2dfe15d86090e092a963ba8339052a288a518c2950eea2a945184b6783c62bb62f78f38954b) (q (ReplayFast.packedGroup 6 0x104c5af43f98822103c5c0434980260e640df834907f1136e010825a87f30e6426d8f3b09b2004c0df802307f236fc12684dd074e104449d857f12a5137619c8a2515aa2882130c339149a0984528424d89b213744c9899d0f2624f44aa824d09f515260df8e9689bb0ce426e8a2e87f3004c1cc8e65037e008c1bb83f906520d4c12581d5050e096c07381d903a61cac3848f470af2192425282b11b61138e1898dc489b73acc1cc43a7937226f4130c5311daa09821ccc4db05863bfc26d85e315d6337c26d82c905860ae401184e3074e0ccc26c8335128224dc208860307310e9e1d384da89c7337c26d82c905860ae401183a709c627b4208833909b228344f385310c061b6a271c67f1271137656a8a3289b738444ea8e111df5118e5b7891c865f04ac16e42618afa38fc74540e78c46189430086030a622a7a011c023065e0b2416185e90bc60ae42f780130916136c0df863914462664073821d10a6004c0df848b09b22d641308b7908c619542ed86d50dd6109c07f8ead02f60f240ac865f1d9108760b08f3308f9039e0098e65037e122c1798be50c8e129c25283530c8a0d4424985790516039c43c802b017e134c04681470ced039e0ac84d916f2118c10e8467072e1b9c36c80e71d49136e1618c72874f17bc009848b02c211f40418d2d016a0e9a197c013065e06fc78f43bf8bde058423e83bf1cb90cbe1618f0685e7128c6e4418b8df63cb2073c3731042039a011c0230026122c0c5832f037e3cec1798403099e02b425b83f50026100c56340ad82ba02b2179c32f05e6277419c8eb314e10bce1978b5909b62c843038eb305e615f44f0833914e9136e79d89bb1d662952197ce51065e15bc3148c72865f391c79d8e431ca615f4328860705e5098630386091541062e009818b08c209840df832f02ba10862458e1b08ba102625b83ff09a50cbe00981bf09161c940be83c908ba134a188c339142909861308e4913110986009848b1c0a062c130832b02b2395c19789ab12ee38bc19f831112c10cbe19a8abe84c30cac0ac8e410afa0984559833512fd0bce24f82610c7a05643a089e5065d0986303849f08260bcc31e418b8026122c70284091e7609843088b2b165a26040c58b2884c32c0c009826115fe06fc18b82dd06aa08cc316426189b209844ac8993137a268c4dc857d081e351c4a08a790e1638cc7a34261965a062c5ce857d1e620982204cf3b156a0ccc55a83351a8e25021bbc15d0655078e252864883af122c20486428047004c6cd81d70046078c0df8be506a60574194828704b6008415ec02b1d92129415e41e38c1e2842011cf3b002630dc6cd81e303ae008c50841d79e76004c61b8d9b03ae0ddc26e84db03c706fc5f2864706a605741948645094a0754143855904b6008401681d31b6200ac21083af011a078c3198c7089bb1774307861515d629c44a68a6b031629d226dc1d706ee2424011cf3b002630dc6cd85f300450dde0098377037e0f3e189835086ef17e457583cf0c1e1854231837710f21e9c440818b10e90dde195815d02b2185430780130bf22bac6cd8377133e27744f089d909b214ac2bd8701043a0dcc1cb80e70652092c1478f470c9228a438744638822104c5b043778c2a183c2fc8aeb066a0ddc58043cf802617e46cd8c371e76008a1bbcafd03162be214ac78f066a1fba0ebcf3b002630dc6cd81d7149e17cc307802283af3cec0098c371b3617e40eb80238656008c0f1cbc90c89075e307861517421ebc4dd8b9b031714ac2bd8260804705742f3842100461c4c1b780e702a32f3c19440e7891600ac1e78175011a355c25280be805710141ff80be8027004c3b5802b137e039c16189f081cf004c015876b137e27c4009878500571dac009802b139a039c009876b005605444e682c3171a2bba0a8c76b052a004c0158bbb03c62ef45b889cd02a21dac009802b139a2e940734151972a39c4073c33914c100ae3b580e7058617a415c85ef0056004c44f818b1482123c0a889e313a60ddc2fe8a0f0c46104c39587290dca1c241088cf308c633aa0c5c0130ed6039c2f7889f005617a452082c313a6283c0c589e30572075c1bb840f0bfa188c48d872b0e521c241088cf308c7152c2a48cb881cf039c3b58f3b0056004c231845306ed118e4f189ef06ef2e8c4d340e79d66004c3b589f701cd075e485899681cf3cec01580130ed60cac0ac80e683172494080c45316b9039e78b87451e2100ae3b58013052a25b2009c02b0586004c0738b7d14ad039e01585ef0316123c0a8810101ce0ddc0c5801300560b240eb83390f3a256c4d889c9049a19bc4e2424d89b215fc2988efd08c609320ebc10103ae0dda080c0e702020dde14a801300560b0c334418b8316174c0f1801300560b242f182b909c6136419c899512b626c44e4860308220844575872b1d2227120ebc01300560b242f78161090a11f41cb833912b6180c0eb418b8ba6078c080c01300560b0c2f1894314ba2b5457589da802700ac2f78013091e04040a8c44d1b5904060a88b8b0026054401582c3052a29c44a48101066a282c1618a4b059227d4301848f147a04640db89b502f504060158aed01cf00ac2f48a4102c22f92009c15100560b0c2e9801308aa2332009c02b0592174c0a881e3155e05a407384e30672) (ReplayFast.packedGroup 6 0x2032029c615007a1b4c2fd85dd0bd22044059801f1a5e0e2c324805302ce01ac075848f106220b44f7882a81d702dc05a86390aae16ac425801280d7115431187330dea13140cf8a4880a7120c035403d8f6a204436982ef087e203430a8495092600f442d86150bce372419d8772807b17ec30b84530c461cac2208445092a124c029880f0bce37240358481007901ae2ee85e70ded014e36b84530bce387c075810300d6014c3a58dc90e9101ae2f387e71b921d5a029c1050bf60aec031805d00a60c7c33f8c29041e01ac108866309c21932075c0eb01ca109a21fc43f074e124c3da85e706bd10fe408849b074e124c3da85e71b920bc619d878085df0bbc178435f9b9230c2178c6a110210bbe40686170c2a124c3da88110da617ec2298495093210fc3f5885b057632f417787290d6e0bc41af840f0e0220da1afc2810dbe112c0e6865506be361221fc8110da6114c3da85fb087e188c39486b70dbe112c38282bb05e214542bf47058c2e1f8221fc06300be10fc18f8c768e0317742f384810def11dc31c86ed8ade01a2375c5171dcd1b8634f82e913a232f236cc05f05d231ea1d3c811074e126c24b88448da7204441080110c1e1a86406849b10491a4e442849b10a9149e22a85268d230c7c0aa468f9c7a188233fc06300c232742228ca285730ae432a46699e8e077412582728cc315c415785c88cbf0a4c1a746518c7a094c2d8463d8ad636a231dc831107e113c43546058c0a1b4a0d3c565034d0a2604a828881cf121407346118ada36e2306c5770f91182e2b98ddc8c1315a472c44098aea10222edc4811c0d0a6e28b829b1d350ab605e8012853f0ab414f80be8ba7183c22e862e858f04d416382de899f129c26740d581c203522d6c1f71a31161e322828f02a20cb407d8166838f15b40e3448788b2121a0dec5990379156646283371505152e1a8834f032f0a2c0cb41798b0e2c32025c04b009e05e2299c0a9015616b227dc0b9017616b226ec5f50179136e03e808307a50f9603f808308f90bfe1b483e50799088e17c822305fd134619987b4899704c417d44bf8ada0e146dc44b78bea2baa22bc61904360e3a219c5ed0bca0be2215c6190a45108658883330691102627581f30a0910161608e3687ff2ac42288ab284c70dfc20c8434834f162c2af411182be04440bf405780ae097c1348c4e80af31141318c94800f0a1431d84c50986061406881a70d221a3c3498685000e015c09780090145001e64080071841061e157827880cb061c25f806487f314142f682dc879326444c142c5858a0b1c01742cb85960f221f8c9c9137a12544d743c9859a00ba1e1c33314490efe2fe8ea28773044c17182c5005d0e9e4368865092a215a1d0c841089e215a132c49304c90e6604a8e6e85cb045c172434995820d1e5588455156d0af60dc84d080cb034403240f389161c92078c0f101e617c214ac1b50f710a26248869684cb1c8c31342558bea15ac681417d8bea334209cc15d065902f624586388117022c1568274815b007422680bd0026122c0df84cd015a134c1ff8405080605f40098e65037e04e41a983510bd217b41448645051616ac350823b0a4505f625b81611e7605f42f180910792345210ec34719ed04ae6388c53074231d205ec0bd025600720ecc339144104ae2268013091604ac2fb8639091604640dc81d9086d04ae75d812b043a1144188421d866a2ac2095c97d08a225fa05ecebb18e602f4009812b037202b4210412b8026122c39283bf1e7502f675d8c73003a11343078df880470cd43c7401d8026008c00e84590026122c2fb8639037e134c1e183c9015a10c40be85ef082e095405e401d8046004c245801d0bde09946d6401d8046087400e812b0046004c2458265052a046421b862506e61cac37d8e8d1dfd0a5600e82950a623c9a14ac265003a04ac01182551dfe004c24584d9023210dc62083730a623a5477c426580461164009424d893e2f12120c24b04c9007601185f715d60072073c16108f90076095801d18e502f6245840901cd0076126801d004617dc009848b0e4a02f42f782cf05a210cc2188acd06f60ee41e18d170996134c056817308fa12da05ec24d1d1e02f20ecc3c309a502f6009802309161c94126801d0656039c249816102ba04ac25b80bd07fe0fd41f884d3065205cc12581d504b6121c21b81d9081a0dcc2158ae70a520a545b18b5315521d0437d8240852b3a3437b86f90dda0a544bd833912e50a56534860a84cb0e5c2a9401d849a004c24580230bee18e412a85ef086610c4566837b078600740b984d284ab004c2458d9b06ee0ca41328255051e19142f38431159a0dec621426589b60992073c48b01ce05cc2664265891600ac0d7c4cb09a612940d7426186c20e4a126c12b0046004c22b8c728257008c161812505be0c4c095421d8bee2baa095c023058604941718c371b36004c2458265052a07b45bf812a81cf10dc1e184ca8047008c0738f428273004c0df835317ca0574194828704b6008473282bc81cf0e6c1cc40238692178c575801309160e641a485e30c720b2416185e9057217bc26c81bf00460874073824d027213ec1d385fd0a6504e60df82610672104426c8a250bfa2e7a073c4d906a61914149857901ce1cac398865b122204e410883f916ca))))) (q (q (q (ReplayFast.packedGroup 6 0xf6603e80911871079e2b48d8a806f072401b867303ce1a64335435987b20d621cec4e70a110a361b0828c8193190c2f2855c80cf0324033435b87ae0d6c1ce40a3830a09fc051470186d6341a37fc7131c7119ce0668066856b04cc17c424981a60016141800481bb0ad42e780dd049114662b882ab0a3104a624883cc8187030c3394047808e04a2357c6af04ed1bde0ee8e868dd7181c55646e18666287236ec335066e223236cc02d07111b1609286c48da7086c12346c5891e306a182c305058236aa361c083010219ea213c40f08a2109a35bc573091a0e0426d46af802e0094155820a8b930aac2e446a98ad61cda291c5771a0510b6216838885ef086c29185ed05ed1a86040807f1be51a762b9850285cb07dc1724695891a0e046a6860a871b0e34746469387aa0f441b983971c011a3e2ba8dea83d3020404181e88d1715d41c387788a3307dc139420d841a1462341c969002519fe16b8290899b06fc266466984a6161232fca091425196626b874c8c9f20c442a464d961614c4587464186662aca313c1970b8d0ba66528c7d05d232fa30dc4df0af614bc6d045fb862624c22a5cf1b05fa152c69a45ad8642365a2c7c29303990db62fb836c8aaf15e474c454d8b3a3a6229ac1fb0aea1412292c48d070210c20cbc3f5032d14561d58ee08a1b066c19544ff892e189a270c47f0916059a07dc56b04a60cb419485ed01f61aa42b141a789da069a0f2c69d0d361a5435781e4895f15cc28544998b16362a002c3e1000911e62d385ab07ea191a225c53f1d71111e183821b048511162468436852f1a3c2de41cb8396097c14b444389ca14d428243db8ada0f6a082c567020911062728ef4887f15c4139443d875631fa148c5ff0e3d074614881d085c30c641704429858a00bc08682de86cf04dc1a842e18ada07fc1138d090a0a0b841b3804f021a00ba202c5f908090e862c083a0882b197c5dc43dd9a0a163c2ae43db856614fc2e443a7862616b213ec2b304f90e8669486fb0e2e39fa1cac32d06a6064c06a435f9cb61964694434d86120c960db834c85e30c046aa4285860235f210ac0d307b61c620e6c4d90dfe1c0c33484fc831f15f41a9829317710636157835283133cbc2a6415b8df61b5c27f82d70851053e19585e3065a020468185690aee34b20a0c257049e004a096c19300fe03846b6410589ce157a075c58d0b9102d602f805d016903960cf8dc3098902de19c8796816732841748cba80071ed400180e5101a02cc05b830d0fc102de00180e5101a02cc2268811197a1ca467980b7128e0c7c3f740b78006039440680b3063e0412059c44d102232f43948cf3016e02cc25a812d01d62092096c06100be0bd43f041058666201a075c0610936056c39e40e989da18f2072c821003f204435080108007017c02e800302a6000c05b80b3096a2044031806100be209400f85fd020a353c3948cf301d2126c39e8ce11952320c63480eb0502110c37580e5031e04b40e6821481d3000c3de805f00ba03a2082c01f1022000c02f805d08a61ef4074c14f06660cec3fb81b70ecd007e40888251d42126c00888208007000c3ed81050006215c07f8811003e00541d088410252387c36e873310ae02dc05984b5197a221400883a7000f3d046e4400381fe02dc05984b51022018402f80e9000e126c21e80110c7632a46418cd30282324406481830006126c34f8e1d107d001e00f801501d204a40b4881101fe02dc05984b5007a1ef4415800703120a1434986c51a720c94242806100be01740aa817308f217bc17d818d19750a1622a85fd0c461cac1af86d70d85062640880b7016612d40088be306660a143fb4007902202dc05984b500c6017c02e83a7108a00442088be310aa338421383330bfa352c36a86d707ba33cc3788641000e189a074c0e91019056e36c8ca281d30bc41d380b7016612d41ca80e90022046429240e9872a0cec303881108a60184654805f1906018c67084430dc202cc00f811902ce321c0c480e91ad21a0c345815a872b181c008881100c21f5c3e08453082632a437087ab072a04643a943958166007c0b481671d390bc640880b7016612d4031806100be105c1ca801105e2181c20a87d708a633846548c8308861b843d5820f0ea601ac6898ae50f6110560088417007a204420a833b041e1df220ac60700c6018402f845319c232a464184430dc20cec030841700be083c64f875685e3105c1784395882e02dc05984b51022126c178c35f0f790bbe2f48f3a807b134401e429b81ca1054224403d807a1fba0c6c7f7067e1f8a081c3e103920a6a029c3970ab900f6177810300a600f40c686d2850b0c7c669418d901a02dc05984b5102218742fd806100be01744128623077e1a7c407872b0e521ccc14284130e8a1b9436f86f500d606346758449088e130c30d87e10a1a0ba43278c2285df1ed4369881108a6179c22688311862083e2478dac820b04641784103816e02cc02984b50f6a179c6e484bc81d7018402f8ca905d2320a05ac1b702320532035c06100be3b8a029c5dd0bd202dc0598053095e01ac195846f0c7101ae02985fb0da61ed403586230e661bd401e80b3016e12bc07580b50ad60ce440940b5902217a405a80210652096c137839481d717a42f380e708ea0caa035c81108a6) (ReplayFast.packedGroup 6 0x8c02f805d04760a9c11980b500c2018c39986f5002a05346f2803d01ca000a030c24700460a9c0358811104218ec22987c9016e1ef200ac015014a025c011806100be01741a88143197632846158c791cea316205ac247004208ec730802280d700842948821106e05542268063105a03fc407880b0e561b5c213880c80c7008c035864e8043018c1238023054e1e9c18f806100ba091401081ff06721f5a010c063048e008c15387a7063e018402e8245002a008410587ef0979018e01184d100c6091c011806100ba005401082a7063e082c1224063816a091c3ae802300c6018402f82b3063e055401e82f5198620743f088170a5e0ba23aec02300c2017418a87f687f308142ba83f8816b008c05a84d1862a1fbc12380230eba0a9c2684831862a38aa05ac023106e02d44168dd119b502d641b8023016a117a3dac5731bb51e3e2b48dda8efb08542dc44bd867a1df2123c247097a008a268c33d0f1d091e4108837106203fc41f88110f6a018402e880b101a091c30084d11c3d20fe7398022906f0c7c011483180be0174416845f02a520b6011805f00ba070c0a6482b862a30bc0a183508f9f04946d785ef199d193e3e7861e8c7718ec32748259c06004a2b1c4970ac51fbe011805f00ba06dc3f7481388ba0552407c45902ab008c02f805d03860552240c4811bd915ee297857a900f07dc6d7457b8bfe15ec2d1402380460c645834725812a1c923fbc1ff04891fbe08b814c816702cc63c47eb88b2382a3dac80d08a2202a268c5290cb9008e3f784d10fde346419987b503ee008a3f3c5310c06168a3f1c5711bb11b6e20786da8fb7013c6f1476d8ad6374c6eb47218eda1c844a240fd882e03f23e9c89d0676252a3e8cc3b0f0d12f63e4831f016b02d425e87b48f9f180430187e28f9b18043018957067a23021aac31f06a91f2618a8d3c886f123c21b47c19286115449e47b996ea2eec5678bc68f2f01fc3e7466598ce1e5c52245b7855233522a7c5730cc9126603f8cf9080a03ba20fc601093110162f8841f083a00ba148ccd70b6e32c212fc36f0809072e310872b0e12168c12f854e81a717fc2bd84390c360a442d187310396196c06985b88c3717fc30d46f785261bda3d8cabf0f5f0ccc51047ab8676298a3d0c2531ac91e760408edc8f2f364c52e4767892e125459147539a4a37346e746f199e233d431f46df87922632368cc1d0655019e01a80668077335c64b8ccd198a00ec65041978bb20c040cb410584a60412364c5e90bda147a360c3d11d5e0f3235fc0950aee2b8a0f3c3ab03cd149629285eb0c151a9622a8e628cfb16746c5467183f60aac1eecc3d07ba0f1413c45b58a3a33520f5c1eb03f200ba28bc901144512ae5fc89228933180c2fe8aa2887f260c19c8a1887db0ccc50f43e18666285208ec3731d55043e087811d005d0c9e3c5832687bb15b444543bb8c0e23521aec56507b90d66244875285cb15dc6554299891a26a2141c31905c90796157843e830f15c40c341cf890236da0b9c1730ecd07262b38d0c8207159424c40ed803203b2063c4ab039d026e58a8b3109362c9202cc47507d900ee01d810318b100ee14c81c91d361b04331869b0a2e0a0c1f0803b018e19cc02c8c2b013633540f2823d1961040e0e48e9b0d4a1b2428b83591982040c1dd8cca82070d74081429983923a6c35286c90a2e01d403d8c5919960ed466683590776330204dc09b0da216d41fd40c588ea31d2042c0c5053202121a5c34b1a41192e33886248b27103c49a45438af22f02261c48d1a2111262b8836c864f148c009429b8a861afa0cec5ef0bce191c239832a83070c1c3c341078aee0c9c0ce8c1c81a3164c74c403f881e180422a86230a4e1cac39487330dae1b7c37a84271a3e112414d84c3007e060c08380d10cfa360a317c459041d189e2bb836c8b4738fc31045638822398c23380ff14d9133624584cc898b3bbc23b4269891224ca06fc575054e037a0f2c1c904d2031401d81e4819302fc25485a3098a18dc06444c588ee179c325418b8afa062c746428f8ac6157414785ae8863189c2e7442d891a10c218bc04f0859076e12c81da85bb0c5c16e85e90c5d05c637286f102e213123c9c1dd0d8d1e2e2b48d028f0f065c323435583820d521cec56707391c1638285eb08791e162298cbc8cf71ab433d47818a622d621aac2b106a916fe2df8638832f0d441a781970c891de62be8f468eef163474c47758c2a191a18dc31b1c251dce6de82050a1103be07781668ecf03bc0c9816687730c4c61742e3840a18dc1dc8dfb05c51d5e2b183bb04ed14e62b485388ea71774688474d875631723a5c4f50e0913862b5825304ed080e27086388243048410147498b1a19123a1c41908ad1cf62c580e88e6f15c415785ce8e5f1644397404d850a01341784045809a01140a9473583ee25e2392c57704f1080e1018de68e470bd4114834e87db066c1f646ef855e0d3a217c6ef0fa608ac1a743b986fe0e1c21783b88a1315d4284471f8826300238cc373072e0a22389cdc90e26039a38ac4d90afd1c4e2868c888e1f15ac12985628e0b0eac6b741278406049c17143d981220f64677837b199d1c0e2b4857700251a6606d8096873315dc1cc44418aea07ec220451d8a3a37bc6b18b548c87169c2d783ef0ac5)) (q (ReplayFast.packedGroup 6 0x34c30783210de5034e1778287037a04ac3e484b501a60a8447640d381a60f7c48a40d38a621d844538339111a034c4748615063e1bb2179c4790c89034e1a286c703ba034c1538e8711d50bbe0de88e707420a1c3e4812a85430cec510429f88261962143c1bd025617dc261859c8383057414f41bd838230ec095848f0bee148c19384bd037e26140de8339143509ae25385ab0c910706095848f0bee070425e8ab8838304ac24785f7097a070472641e38232123c0dc84590302134c1e284368383189c09541bd858604946d18daf1d5a074c1ec41bb8586201a0d7ce231c5906b64238982833b356c50c41718bd61d0a095c12b187605c4190854a82e304ac13e8170829b0adc0ce414b82960acc61d8353037605340d682ef037a19120a6cc3b06a606ec0d681bd029a3b1c32485e507ce0d74341414b987606fc2458dd106a60adc15281af029605740cec629037a078a0b8c171055205c422f812b1876067437686151a1616d20cec31f025505365e58646808b20ac0224069833a01a423b410d9436032619d88e6808b30ec161814d1b463adc18a8d1b07d60d3c1a88c2f04d601140e98287036207040868173005e096c1d680c885370ac4150421f914e0ce4446417182e204aa0b3c5cd02ce0b445e441af899a06bc253864e82e3070c52440238946008a095c12b043e113440d8170835f122c0d74171843e05c409582a90ba6197a10fc17115620bcc10f8171156217e4193831c843f04ac0b88b0b15620bcc55885f9043e0c720b8c29b062e10f44fe8f1302560c5c0b88ac1069210f42b789fd156e0c9c2f18ab306ee103c0eb833912ce10b45fb470d802619e218bc31705370a6c095400380061e7237fc0030f2d12660018498880b000c20246f380061f420f5c00303d5043e001810e8da3000c36840c9800603222a5c0030a951bb600187868863000c21841078006041a151c003054519ee001867a85c7000c17146e780061dca278c00309e11b8e001872e87b3000c1ec46dd80061bfa36ac0031b790a8600182a08d5b000c6d9429f80060a7a06ac00301a90b8600182e08853000c21441bd800606f21cac00307290a560018294858b000c162402b800600aa165c0030595195e0018c1c81ef000c07b464f8006195a314c0031a55179e001870c817f000c05f402f800600ba23fc00319dd0c5e0b8812b087a0f84154847f062d12d6477833b144511fe19385e306ee075c25a840f0ade0ccc327884e887b04ac2b786290bcd075e30b85d9035236ec32241718256075c55c81711192174c23f41718fe605c20ebc43d03ad199e11985ca8bcf06942ce443d887a04ac72f8170843f122c10f8e030039075e2f3831682e3075c39f81710bba1d2405641d78006122c25182ef018e075a2f3c12b0ba717e439f443d892a04ac197848b0fc63932095c12b15620c7475d82f2863b0cdc46f42f38666284a095c12b087a0c7446482f308fd0c7618e812b09a317cc193431d887a2ae409585d3063a13422e9c5f3091612f2179c2f30b3910f621e8317087a1674179812a863b0c742e9443d825617cc193812b0be6122c25e8333066a286c4c282f385860c6a0d2c2c30632384a0b6c0970c7904ae09586ad0daa0aa424181a505e610f42c785e7066e2adc0b68ab48bcf0b0c2f3859d0dce180420788ed11ca238c3338d7b02b2375a0d2c2a916862ae458c8b3311ce2c9c0d28ef10bce1bca36ac48902551ab6248812a8c670c64617412b825618ca34bc33711d9199e298861f0e562db455e833711d518ee24a8ab8825704ac381863b15660ccc3148a148c7704ac381863b0552199c56083330c52288a333c40f0e06180475d87b10a62187c32789fd156e10b4421464f866627542168a188c770aa455c8b1916661c0c5a1840f066a261404a8935197904ae09586338b1e17e4688859c8bcf18042288d908b3b1b74464833d12cd163e18b84d1919211fe19d89fc862f0ccc78a42f395820cdc477412b800611fc25e85e10c66178c2ee8d9b06ee054401581af089a0c5c00e8b87012a0bcc09541af800606ba18bc003005606e45c384a5017e23f4046867707a20ea418b44bd9a221e2c05644b58666288a23fc47f1571125619b88e688ff0ccc50d85f91a22393221ecab3066e23820bfc5690756120c5f58d24825b000c04a8e2d0a1e0a24096817e885b025449a43f584960a4c74143b38c2e060a1b7c1171c590556157856f0b1a0dbc2e58639076605542ae43a18676286a1b7c5dd0e910d9604a828902fe0e5c5d8432f8666286a0b8c4030ade02541cc82ab1a0a323c629416d892a05c47318e270daa05b4371417182de05c472742fd854e1c920c1c00303050ba62bb809504ed091e32d858f0b75080e54785311521065e55f8531158105562f28748829b000c30b819681d717d402e40e584a616c438740b79e82039a05ac3f5096902960b0843c812f000c356406b8cce1b32031c33b11c101862ce80e880bf000c197405980b2157202ec4830e3500f62b280ea8047191c2ee85e71a5e05940b1847f08ee1bb4101402184a2124404a801f06ca0dbc34b401f800630e200ac37b0859000e01180150642000a008c52b0741000e00a88130022124c00f82fd0005007e00f882b0045007e00a88131a1e007c00ac06b102220840108529048e) (q (ReplayFast.packedGroup 6 0xd8e2fb84170be104060808b6a86bb09441394349963211445854343987614a42b78403160a10c41f342f78bfa125c69142a391a60cf44b8413381da0c3410d8619187614a434482f705ea1b241f981330b2e02fc15180710da50d0619b8abe860714c4645853111b103b630e80ed0a39048619e892881db0c0c090861d01da145a181c33b043a048430e83410ca60c0c28b4341824214c42554303824214c4123c333157d066616481991d3900fe24d803e8243091c09083091c55091e123863a85fb0b342654247824215243298f0a8243091c5d6852f1752048410e8ae88243091c09086530666294a123c2470ca60482123c61d0a3a091c531821d15e2091e0908653048d03b618180ec848f0484785852f043a0b240d4832b172605643a28b84843b0c1c3b24121843a248c0908735067a273a090c121043b239c297821d06061cd4076833d13950876297821d060e1d9419d8a5e843b0cdc19d8a0681db34640fe87350bf20b2461d85290c32086c17d80ed00be13c41b5842a83b330ec1d9416d8936114c1df41218f56248a088ca7b066627a207bc4030e4a0e641b1850e800f03dc0b680070222145c298812102ff0ce44c5412181ee05b400381110a2e14c410e890c822314c458f8313185e0e9c4c58111166e03fc3c2872b0dae0cf470f88ed024a2c3a088c3a70f1e14c44c580ad034103de123816d0222001c07b817f024204ac009801d089a0d020bfc1d91315048607b80d302220c9c123816d000e0484095848f0bee1c6a090c12b0e661bd439586e50dae048421f81b705fa12441a18339142637c42b1837302fe285a1a1c4910e661bd439586e50dae25f46f8856306e605fc4c042fd879207b619c8b1082430bf42bc85691a06349c2f1853902420ce450b871f142904864c0871f12fd03de06983270e561bec0b68007058603dc0f68121169d07b607b80d302220c9c123816d015a07b439587091d821de20f6c989067a23aa07bc247000e03dc4c5839b03430cf4476412d8ad2361a07bc0f7000e034c08883270e62196c12382c31a360c4c0f681fd0ad2376c350812d07ee16e42bc85a9085103de00380d302220c9c398865b02da17f42b486a10586346c18981dd185e392c07b83730b520ea42bc81a1025104b63e4812c852323a419e8986825b0b0c68d831308be04b42bc829119aa0d0c1e4429184660a4436f8343867a0faa148c29119990d060df848b0bfa134c1fb8d6b05260a5a17ec5fd0b460a4c6b54247848e0bf4476800706760e9c51042fd800e04440b680d3064e1cc412382fd0aee0ddc475833b074e287a17ec16d048e034c08883270e62196c00382fd0682094c2b580e90d5215e42cf85a10e7224441d482930652041c1964341874e0c96474833b14390bf6398865b0e561bec2c08d290dee2442123c007043b0a9c18f832482db04440b6800684070c7c6e8416d82da065e4c28339067a286c1cd88e682db05b4473833b074e286a0b6c2a7168205b40cb8b330f0a2c620cbc2a71ad505b6394816d19e62cfc2be8d6b16660eec58c416d902a15ac129808b02da2cf409cc0e90b3e168409c80be82db1ca467987310cb63cac5db849307ee217476483a1164d04b618984148223001c0698b45069204445128b5715260c9c39586fb0c060cec4788339131e065c5a6816d0672263c2ea8d011c96399c07f84d506e62d4c31e85a1092204b20cbcd2902db077417e41218dd2399a088c0d3022223c419e898f06920c9c39586fb05862d14414800702420c5468d8c2f03ba179c73384ef16a6056e1d4870e82430b0c0698b57168a2d343748d288223034c2fc8b45016f124425e4007800e163c00380b702222ae40cb8abf0b3a35cc39587091b46092c129877915790446003849502220cdc5ff41118406001c05b8697067e33dc2bc85810afa0cd419b888d11d203a447540b7800e034c47883371585001e0908ebb043a001c75d81210222080c301816d157e1fc43f689fd0672259c12383430682056c05b8abc82b70ce46b987310cb615f4490877d0fcd02de2b5836c800f3aec09081110406056c05b864d0a62065c0038d4f08a22c7a05bc1611ae61cac384800713fa0ce44b380b7065a0e5c12582531b1e2af2123cd730e5233cc67b8e5b1c1215e455d80e91579001e3948cf30d6a124c003415b82b6087628b8333032d056e3018d730e561b940b68abf156a2ac44fe841105760ce40ad821112ce0dcc27c835d0ba905b63d78d730e5233cc31f8579067e180c6638e0906662b8450e80e9143d048655c832f15720cd414189848223034c5a28b5706922b0c1e183270e621cac5618c3b066a263c09080950aee08742bc8247092204440b68b52848f1bec73381dd175d087632d8911048e0a4c3d08b528407034c5498a8f1512080c2fe8a7b066a254c21e821d0b4510f62bc85810afa2a2c0748a8c885b162c6f043eb8ede237a1f3c4031d3d0f6604d8497093e2c5a1d0c49716650dde2be824682ff34943a9817f0bd60fa429c435d81fe12441b2434981a62d143c08b56864f18846b9860315250c762cf85a1017d0ade164850c80b316342b287490e7617a42f280590655087e15b8d368257245410f40d381a619bc0954317930a0cf447342ef943a0ce44c34287889217dc2478824837b15c46c340d3850e) (ReplayFast.packedGroup 6 0xab215ac8fb084e241a156c40f05722db2148c29112ea0cf446b4291866a0cdc44d428b96461144589402986320b140144243932e0cf447c420995b2109c56541318afa0eea02fc57d0de100a6214802900bd049609287cf199e082409841fd90ee3674438411b83fa046a111c7c1067a22a422a88ae843323e42138904842f245c19d84c68407058c0fb847b0bde14320fbc16308f904064928100826717fc09941d98672287a0d0c01d15a5060e19a83c882970cec419410d8672222206ac61d0a520354086814b0a3a068406a814b021a187428e814302960764297818283b3035414841a186320fe20a5c10d0bf203540a581a10ade0ab20d0c10d034203540a5852903fe35442f68d5f0b39068608680d502960a44296831682970374294851903ee0aac6768319048504ce30086031535043606a80dd0c3a06840868007071e07ec19d81330e4a0a9c0a5852f048d052e06a83c2821b068406a810d0296287429684b71435052e25b80d50a520aac0a583c30a5a3c22086c1a10ae2035429483250a5a0aac0ec810c840307ec39241f58bea148a0a5c6610e6e052c1f486a31d0507be2b8867083b307ec1ee41a18256004c1018f06826723a429788ec826307d423f40d581ba035430e81310266001a0c1c1a1131505c619a8ab882db23c419e898e82cf15dc6c341478c2a2f9401186470c8a066c0b3414383fe2eba099c52909ca05c2098c66f01ab035422080d5026207fc06a85290a9d04c606a81218ed604aa070c7d306c210c206ac0d301ba1874003861d01aa11341a182a881ab0374090857101c22d1458c8a8901aa2ae419f869f0926127c5938337076e239a06acc3b0a52198439b85790b2e05b40c68b3303660352070c1210ae2037429480e1026204cc5898143156104ce06e812101c204c40998b2316a62b0c155840f09b215fc512833703ee1c944784133824203840d280dd026215c4294813302871bc42bc85c882672acc4fe8abd081e1c52098c1a50221038606e8121083e30ec29482af0cc21cdc2bc85970c461cac384813301c204c458640e181c22c8c5a983a7081e13642bf8a24826703740708a92824304840a181470266174c00941478bf6050e0908ad302420ef43904121803a04842fd859c81c3353c39986f50e561c241558c3b0a52198439b85790b2a165c1fb818d072a067c070824b09920dac7a38b3482633d1c12583948243007409540f99b322a02076c143028e0d4206ec0ed060a03740908617187604c40fd820103de11fc07c837f1172060c33c40f98402185c20a82cb01f104c606e81210c2e03b42fa8c3b084a0e1c1bf82cb026214042f8847f042e1a22098c0dd01da0c34294850505160de207cc13104450376090861701da17d461d852901ba139c2b38eb90392089c0ec82cd0be203e411141d98bea10aa06ec0ed060a03b475482e1024203b430e845f01ba08640fd81d910860e3a122c37d0d39086617080ed0242187422f80dd0c2e0ad410c830d187614a417e824500de1b5210cc61704320bca15ac529044b15cc28240dd861a30ec06e8201044a1b54145c1310865089606e82010ada14a4113830d0c2e17d417c82cd044903762b68e990b320a2c1868617187614a46a880dd0bda0ad405f42e1824203b45e085a508820b846cf858485c3048407685290c2e086c6e384e505f50a2e2cd8e9882e30e0434e412182420a2c17080ed0bea14a41828171071f28842978a1c82430fcc17080ed0a520484273853502fd0d8616983390fa5098620d841482430b841b085a7051603b461d830d02422d3c58f8b570b0610241c3837f04c205b46648b370a26329c10b838e88130b840908b57169e160c58f828b01da30ec212820103de11fc0b687eb166d04861b082e1051603b461d852902420e1c1bf83390676275c4948409003d04861708361051603b461d8425040207bc23f88b9084a07ec09089d6884b30ec29485070a1617ac27484eb0c6e043c21a4361851603b42fa852902e313940b8842508ad0a2e076828b06c210fc2978305143910fe07682e1051610fa1b0c0ed0a52186410d8cc309ca0d8422b428b85160fce19983390a5e0b4c07683f3061a0c944c38abb036e38621f9c619043611045df8f06851703b4294828b09ce14d4170817e85170ce4199828b05c2262c55f830d1c510a2e170828b0b4e18745c18b5708be2d3c791830d19ad0a2e17080ed187614a430c821b1782330c29984fb07e602fc14585290c32086c66184e518760c3417e8243082a0d861b0869c88f307fc68c443f860a288221ec2c916e510c619e88b688570b2436e4415840207bc01743e78582047c75f438f88fe043c24342fb86fa0e3a112c13105f608940788152877f187422f4379987614a42858505070e1b5217ccc3b0a5200bc36a837d06f10b8607683bf03f60be41c2837d187614a425b82cb05c21d1c33c43bf81da0be41c2837d187614a42b68227005e04c418684330a090be6076856d187614a428185ed0bca184418686d502620be21ccc407080202fa151c2b31bf904ce1d082a281db03b40998ab907321cd4726439981da3c2a099c0ed026614b455d8399077d0f0e1998aba877f0cdc47443a1866e0cd444b43998ca61b82076c74701d90dae61d85290cc2165c05f81b30319029e05380ab0965)))) (q (q (ReplayFast.packedGroup 6 0x1864344409b87b2026c3b38b3a822739547918b56808b20c418a81130552117c0228b5516b22c8459c857d0936335c66984fb0169044e18a811305ba34e42f482df028618c2089c0ed1a8903e650f811301f1049e58e8b0d089e2cd2089c127125a069408941278f920c5409381818c6218b42f480ed05bd049e0938180827f04fc1184181862a34e42f482df05ba050e1198d76824f0c5422e8e77166a2c7458680d316a6389407f8d4482270cf44ee4111968e2d4a07ccafd05860c6c14840f781a6289200ec0f7003a156400e80f701f22a0c08881af146d03e600e80f7153a007407b8aa708a60354300861f0222004c2bb80950376164c54a40f7824e03dc08980f9003a035415c837902860e3c300820482872fb40c181bd14fd049e07b814301f103de07c8127003a0c2c07b82cc822703e4093801d0302044a0c1ca7d08a229fa07cc0f9024e00740c18a81066e0cd446181af12b9060e07c85f9024e00740c18cfd0571060e0d780ac81f3035400e80f906160b341bf8bed066634ca093c111003a069400982b88223007408841138572044c185401d830600741488ebb024d060e0d28182840b11440dec65d0379060e00e84c10506049e093801d07d9049e00e8abc823f020403e827682330cec46740418ae2020403e86af04e9007600e8041023211340c1811f034a050c0934183803a01040c18118835f06e41b74183830617e439f80068307113406a861d03060aa408fc11f070211120c1c1af0306180c0d7810109b234040ee8ba706e61884395870904820cdc1f541af889a180c310872919e6047c0d78444824f0cdc19a88630685044e08f81128233049c08c87b5008106862b98cfa824f068410281270082082400e42059d76010208cc01d0082049c08c826304c106f610281bc84c30694104c0d50742180c31087290e560cd419b8343055a22420dec2091a3d06860d28040824f3504020411980820a0c009405f9426114450a404180823aa402f40f789161a3a02fc01d00be0a5c78a405f81ee017c02080d5052e1c342b98119024e110450e411994b228fc517840f144d03de38681ef0081017e14b8041003a3c541c086b7023222e434a829904c1010600e80d5037a017c19980411472114451540418c061884395870909b22e9c6808d9d06e601040ee8a1308a20b141208cdc80bf06f400e80d500be0ccc165405f852e06f415e82890c060354310872b0dae068451581b901ee298c02f8e2d024e03fc52f8e6306d6291a07bc2ab01ed0a260de801d01aa0a2414b82cb9196180c310872b0e1213641c68be71b3a0104162c6030c421cac36b8729066e1f143a882c511550a260de8603003a0354310872b0dae0af4165829714c6294c51c8a2b0512347c5e981a085970af40de8297147228ac52980d5081e004c2b88a26858b103c1ba84271b96195215ec60301aa18843958be703ba0e341b9870909b209040d041af86e62e9c15e410f9b3606bc08741bd837a001a14bc33300390a261a58296837b0a240de8678857b2c64599894705f50a260f184490e19098e18c84788413109c1b980ff04c6142200ec01d0b3a069410442638bda37a2089c2e31cfa08140898de904c60e1c1624209803a163a0d7c2cf04a20ca2092c02d055607ac2b8835c803b007475481248303046422c8381086d049630180d50c421cac37286fb003a06e40928181035e0ffc7168633034106be30186210e561c2436b86fb01fe045c104842709b23a3473382cb05d1060606a801d0c06188439586fb0dca04943848acb07fe0df2092c48b037218bc08c84591d0210340c0817b086e05641b98e8d15be119c24983c50579007609283470c06035430f872b0dae1b9400e81af15922b5c248840f176a347c213837301fe004c2488e2d06ca143c14481b515ba0e8c20541af803a03540928ab10ae606bc04a8839081e2aca0d7c1430e1900763018125035e035430183470c3e1cac38486fb003a2ba20d7c0d5068e004c30f872b0e120d8404a857715962b642078838824b2a1c08c81af072a123c1318381024a120435f88b0872b0e5457441af891e17dc6c0839b0c06035430f87330dea04641ca8ad900262bd424d81ae8737123c08c80d304c60e0409284810d7e1c321cac60301aa123c08c8be7174e07741b988b90f9e120420c86bf03410de61bc8a7c871f0cdc460437f8c421cac38484d9174e0b2c680436b89461dd218bcc7500010ae618b82b886170c2c63689e6859b0dac16689e686fb0d840564379866e22fa1b5c3331a390d865f384d905960e321a1c337066a223a192c53f18790c5e19b833511110c2e1998305866e228a174c96b06722802093c61b07ea15ea089c11305d214242f6812683df14fc0f7421f8ade087a003c61d000d0496362812485f7034c5a2424589d2091214cc41905310be6185842e819f02e42c340a3819e028a171ce7d05c50ba673e86e685c330ec35642cd86722542165c37303ba090200ec4d91d1a399c1b981dd003a090617482410511017e53389f314c6017c50342198596087410c82cb0f921874121c83105510866165839b05961f2418980d505860e9c68c8c2f1abe1f340ee80ff0c3e1cac36b821917ce0ad419e89888433090c10c8427067a269a165c1a5058638442ce42b9917a0cf44a842ad89b2) (q (ReplayFast.packedGroup 6 0x1cc432d867911fe094c08880c70b760a4c6d281070659031e33c85790b0203a410b40b981720cec0118333117902e6011830513cd01a6011801d00d203ec03480b9004600742fb848d04a604443288da5065a16fc08340b9818e008c05c8069003a1cf455586210e561ccc37a80e11e6e008c55586210e5233cc199801d023209ac06d40e18dca1b5c0118c6b1e2a28144ff8a0302d6229206dc33b11a1031e011801d01ca01a205cc023003a01a42448253010e212a034c0230cf100ae12c82e08047045c01180d5025630ec1298da502220b4432b809303d61382011c1170046059c034402380460ce401586010c06255a015c023005601a419c84d90c422e9c680872b06e60cec16a82110172224420988928047008c034802b0a8e061c0ff8be502b234cc3108ba70e560dcc37280b9040a0a5c6bd82888173120407685da804701a424685f71a22031c03485f70056151c337814700462f9409980b901de03f408e8ba6818f061c0ff406987be00ac034814b09b2043430182bb06760ce413e889080d3061c27b80f6805700ac2bb8d87005601a4063818701c22bec06d833b123223ec462892b08aa180c312872b0e621b5c32d81090eea185424986450a4e15e40cf8ed50b75036e0c380e115f61aec06d872b0dae0cec084c927051e0ad2070c577030e12241ac8639151a178c301862106761cac49786e50c8e008c1958493121e069436740db82f21892063c0fb030e3ca2034c02b143e0b0c0c38155144900ae015812d0eb101764e0895b134a0a7c4d8402b830e0534015806903fe1d6419c85690676052c44a84550c4a192c39583730dae1b9402e820908221a94232828f072e19f444c4069805605340c38a1f00d2221c4a7893d12861154312864b0e560dcc36b805d12821a940b7828280d300ac1118187029a00ac50f81ff0ad2189439587310dae1b9432d833d040a03840a5875511461d446f8860306e6017445684110d4a11941cb867d1166135c363821103be099c15f85bd02121b341ad405d9876120c06380691a4a182402e84a901b6178c2ee8151017d00ae0c3816d031a07fc61d802b0f8d063619c816d830e287c73581ff0057122438d85dd0bc615a4195832902a2191c322819b0e4e156c01581c501960f347588352829b061c0a6816d11ba061c02c81da82db287c02c816c829b063446e8e69030e05340ed418d9cd2061c50f8a25029b100c0c681af036605320c6c269080612242c681af099e129410f82a5017d061e6b9872b04ca09bc39886fb1cce07741618577055e07940c381cd049e023c2bc89690cc210041e385c30bc6063437f832a84cb045c1328a1f0676099447541cb8bfa15f40e5426f822e04aa132c117058604ac13282bd0ad20abc6c38d730e5233cc137833b11c609ac472426f9ae61ca4679861d1622285c1378a1880a713fc0298e84858713dc00340e587560392104cb8f04110af6244871b0bc63694095416b88aa1a940b5868084cb01742f085df04c905ae0b58df684cb14e46e7857904c90ae6064811714350ab62b2853b0859076e19c81da85330acc29d8446852f24fc19e88aa83b70cec450411b8c3a046a092c4f503b500960128124822313cc088401588320052148c5ef09310a3e296867e80430204010410780fe041a144c20906720cec44941ff83fe0ce447b41ff83fe228207dc25301f60e2a141c943127e1d144a0427d88a21b6a03ece8709c201f40e0427786121bba0ddc36d03761612131c5f704c5070612980e5065a19441f781c084df13fc46382f684d713fc2bc865084c715ac70641ed8c3a07b2041c07f010611ea025c5e505fa1b5200bc017052a012a130c61d0841014e2bc805284932cec2298b2284870c1c6cb4231891e146a085c10b02f5017e02f83fe8433159c26e420992820cf4456410d86760432102c205115d052e0a58b68840b0cf419d894283db07b436f41ff8676253a02fc33300bd06561d5870e82af094c3ab4037992e32846668037185504d60ab8153032a04d2055c3ab0a720a3c05583e90d8107262948eb901a906f636a8404837709bc6b541b1874a02fa0d7c565191d06960d288f3082623d20d2c411081e240a05dc5290392035205cc0b9017609aa065c02b18e1001665b8c27196a326c06580048303319462a8c1f18c6317c1248c48827f04fc3614143805e0eb433d413f8bd60f9208bc319022d04de1b483910ab9045e08b82c31c29049e0b08485083a0eb423e40ab815202ac2d7411b969a2d6429682fa822f0694014859c8227199c2e34111875235ba07ccaab0c4100a61dc81170f9200a2059c113022100a61898d19024e00a2022c4ad027d00a61898d19008a02cc27181b106aa046c35080290dc616a2059c313069e06ec0ff8313044206040de83cf038606c415480f905b604dc0a180b3000e2a420a1c1ff028614740d741bd830201143c7845e830306040ddc31304660d3a0c1c6430abd04fe04d8cd2809f013c1c44127862a04fc617404584fa011207ccd550305011641883131a32011409381bb08be03e40ff87b9035d06ee07c81818626060207cc3131a320d14169804503fe03e20c1c2c702a503e60c180f8835f0c4c66a4045862a34640ff804503060c5406a861d035e090c66a41af808a1874418845e8307187410c85448287) (ReplayFast.packedGroup 6 0x12b423785690d81023606e83071d3a336411582f5011a03d205ac0b1060e3a7402784930172088411982f501ea073c1a880b5027603742db40b989260b246cd83b3060e045c74e8e97032602d406e808d01ea03bc3328ee30456326416b8c6e811b02c418382c91b360ecc10e8747011902d608b8669009e0192046c483011a17ac2f28477033102c618383511d3a0d3c1648d9b03260e9414d406580ca0f8a053ce170196029a037c0b116aa02e455f8029016a01bc00340b58bea02d438e88ec817b2f0400e40b5867628840148340816302c447680b50d2e02c60588b410be602da05acabf00520a82058c0b1052602d405e40b9822e1eba05ac0b5069d02c608b8a2102fe07ec2ba80bd016a02c422180b9017e169c1538cb2817f15d42738157073902f608b87b0817315e408280b2816b045c5108321048d018e03182f28163045c510860f01a61504744824680df034c5ab8a210bfa0ce406e862113161cac384806f169219a421e8b4e80df08743d84011802202c2031c25501f5004603183331566004458c833900de25fa055c01d1756186a03fc3210ddd004645a8011163a0ccc559807f012e16b4590407f815613dc0698b230dd62c6c164807f164214b4736862080ff02ac27b80d316461bac58d84d71226184c1878b1f0a560b242c18b730e163b0c37e820c8023190427b80d3164602ac58d80b516420c8405c8b1f002207740f0897f00fe3a1a05cc321126102d601580af867219a44bf40ab815e02aa058c117142902ae05880ab1642001c164862a815702c40698b23163202ac2bc858b163a02bc59085fd01aa025c310872b0e122eac7a340b1888225fc08b8310815702ac2768117142a18f445a40ab822e28540578b21016202ac58c8441116902ae58e84f709b2034c0558b22816302bc59080d5163a045c50a81dd01622c6406981e1164625fc6b987310aee02d429d8377163d02d658e8b2101aa02c458c80d3164615dc04b821b0c32147c29086c90bbe1c041bb85c7163d02c62728537044902be29e8ab3022e0f82055c0d517c1029610381f3005d025e015801c8123074c08b820a811b120c2b48195015502166eb85ed0e1d01fe129856b053a16c40c1407189ce094c30680b880a71cac39486e519e6014a037c2a7040101b62f5868b08fd01a61b382f480cb3ad443e405d83161c640c4405981a62b0a02bc52b1c4216041af86050df21bec1408cf30e2e3cac2dc85bb093a0852027c2c905f1011624781230fb6333a01dc0490d3100c622d8d52804b0094017402781ea1a440b98152803f17141e840178bc602f2002c023000a0254161802b003a0aac3d04005858600142038403004600ac00e8117002e30ec29682ef09da069c06d814102ba053a00bc11705860014201802b003a15a4011801706da07b200bc01f022e008c0158c3b0586001420384010922007401d80170b221b8c14a8aeb02ba30446d38c18802f008c015801d0586001461d803b080600c403483270e52101c20080450762009c2f588b90c3a12b422f801719cd01162b484910aba15840a0829501fa031c04b403b880e100c24885c10b86177c013c027035602d200fc2c3000a100c0158059003900662b483830032007a018c4ed034e162c081802702820e9414a40278922041a002c005058600ac00e802309ee2e1c0dc81e31cd215a424880bd01fa031c02785e30bbe03840468064803315a41bd83a9025100161618005050e008a00bc665067201741f84005800a045c0524005804600ac00e82c3008a06ac0da856909ee005c37185c7058600ac00e8023008a06d40d584f70ad20efc00b86e3092214ec002806f029208dc117803a800b00ac00e802309ee15a40028017892201fc01380af0162005c26d4005858614ec015801d077e008c02281ab036a16cc2b481690dc601b42d480190062024408a810b072604d4737823b045a0e940028181017e09ec12b8057010901b6015801d05861b8c2d48023092213dc1c48a9902ea1b42022c2c300461244015801d09ee0efc08680cd008900ee2b485a900760e2417f40658a1a1b8a022c02b003a0b0c1df810d0b66008c248804519aa01b40388145047205ec60d815d0dc501161df8023008a08fc60780b6808b0b0c015801d077e043408b8023092205a427b80c7008a0e240168127041612b47018c1718123054603806517bd011601180c70056007416183bf021a15a424884db1a4a04a407e83a9005e011432b8235045a0492086c569035e16342d485c702261aec11d822b072600ea066cc3b0a5a03f4063809701c215e42c5811b15161bc455d406d98663394066806d0cda1af41fe83fb19260f5c25683ab19c5042e24880911dd5013e2b4849118e20f5433b83a9009d005e00b8388814b00ac4588455105d01a605285eb00d104262b484911dde0292083c0c701fa0382061cc2d0186316a07ec15f021503b60e087a081c316a471d8259005d036e18e80b4818f04544b7402b80560b0a02ec42300b902d62b48e3b0aba05040d8406989220eac29c8515040602d2015c3bd0045007e015801e8047045c03480c700460c0a063c023003a031c39e8678818f01a42968023042d01a6011801d00d219e403080c70f26085a063c25309c2024c05cc11105c101a6011801d00d202e479b86030c42))) (q (ReplayFast.packedGroup 6 0x24e08b87ba81231d6c034c33b01010156034805500ce01a4199880480d301a4268408f86661f0a046c333066a1e22044c3351001021e19a87a8810b363441a408386661f2a040c1170f6501a608b806880ff0cec3a7406b86761da2034cec501e5019e03381170fb20cec346877e80cf045c3db833b06461d7a02fc07b00ea1a1c6234055822e1f6201ac809006a1ff2022c74519d605641cb8084807f0974002803f011a011201fc03f01860cf419c8117117500fe08b805f008a00fc19e801b005600ec39586fb067203742fe80c700aa287c27c81cb0cde22da02fc04500560974046404580be045c022832b05920012022c25d007e0ce450c80c31876004c022815919ba1d145bd4045882e049c0b08713008a195a01fc1170186019c12e897b00ce0cf419c8a1904ba0cd466e803f105d019e19e825d068a00ac08b80670672286404688ab007e22a2033c1170056030c19e825d011a247a02fc11704ba19e202dc3370ea9009e19081171b2e0c8c0954015804e0c7c00a8e2b004f009c00a81e3003a009c1f3858e804f009c08b805e804f009c1a4801503863a5c04b40278ae63a9c00ac015022e187458880270202016c0fa83390791016e08b861d002a019c5884027804e016a033c33b07d5016e00a811704c1009e04b8015022e1874588833904860f2200ac015012e00c408b801108a6286400a8a850576180400e844d01aa14940ee833b0c421cac35982d901fe2394009820f1cf6106c20c80a50a490056226805b002a16140138013046209b41a640279d3a37d418480f50e46009a00ac05b0612161400a81d500d1005622680150592043a02dc117033a0ccc5434055943e0354733405181ba1882027c53f054501262f08290808f02dc3b5803080830954018403b81ba35ca018c031130a05c40cb80318062010455c803b00fe2d0a01dc03100822ae41578571102a0bec01d80d51ae60ae41b68b0b0092178c02780471ad62cca027cac51e762c9a024caeb006100ee1578e870f4201246d285ed02b6195a018c041157201445448031009e2d0a018c0311616014454482fb01a617f406e862100aa2c9c20882c90076026c552405580a22a240208ab90052286c0d480c8806301540288a8905f601bc008860700622d0c06e86210e5233cc02d803b1665016e17d84a1026238c42bc8b3f03ce2cf202acb2700622d0c17d85fd00de014454480dd0c421ca46798041157200441268065167d00c60288a89008200c455c4047808e0bea028c041157200a450d80c900822ae41738007168617cc0148a1b0672148c4c2404789360042020c117065d00ee17d806f01ba00ec55c802900ca286c59f833b031e06fc473403b866e239c17d82c901ba17f43108f3b164e004438f82fa806b3aa4069402580020c5a00dc0650055003e08b8a22800712245da40018ade000424181611e09000600784830ade376400180010756009407580910036014401d4001801e120c2b78dd9000600d400d8001008203147824041800600d400784830ade376400d8d87007715bc01d863507990006241856f1bb20004262403b8ade18d401d83d2806b120c5da400f800615bc241800f0bea03ac0e3853f097e17ac2f685e509d6007c1f281bd02ca0cc2012c56f09060eac09f87050e961d346b785610172058c2f585910dc60e6423b8089014d003e2b78191001e0eac241856f1e0a11d431c85f90001007e12d8be90ec5003e2b784830c7202042b784830bc2178c2ee81f708ee003c00f8e16801f1784241847703ee17742f18081001e007e201839902a23622007c5e101ce17dc2fc8c7f02ca011c0018043090602042b785b308c21b041e680a90182036406b80890b96173c146801f0a8e09640178357004a003c01a805500ce2fcc5fd8bf517fa09fc03d83d7030a19d201acbdd17aa2f5c5ed8bd900f60f5c02d80a2801f198c33586cb0d620e7c606800f182500965f78bd11806301401a867300d60e7a00fc5f70db2096a001c56f0906007c0128203176a0b9402082ab010609e4139808f049e000c1cc85ca810700942b784830c722ed417280410406021c12782710165009600f856f090611d4782401f819a120c238808308ee178420e801f0126009200fc483040615bc70b801f017e0e62066c0e5022e000202ec57d092215dc02e40cb8ae605f2029c41100a5031e50f80d5174d00b60328a1e803700b400d820a8097121402540a3801e028c35540c389ee034a02ec4d9012a1a4c1fb805c81670e6470b406383ba112a025c1610ed900de2ba81fb006e12bc2fa86390796031c08f80b3070a14d42f2825d00962bdc031404b9d72072400e830d009608a406140b3854e031a031c11703ea236a01bc1670a8217d401b81a108bd00de220803709ce15040f785750bea02cc03185a70c723aa424182a9095a026c6744063806e17940fa81ef088217d46888483019e018a059c0370bca15e43228441006e139c0f780b2806f07ec2ba85f50a1200dc063c639079609e201bc5f50aea07ec2848ea90c1618e41e0822b047607ec11e854104ba13dc22f82a9006d02fe1278274817305940a140b5867623ba058c333022e287a046c01300cb0c1c715830706a206dc183834f009e045c3348065016a0ac405882c91b360ecc2c282570cd23a74046850d0c9e) (q (ReplayFast.packedGroup 6 0x743728001006601dc03d807500f23634016802b10b2045c017833b04a600143b480dd012a3a0c628823b189500b600e807b00ee1b946c681f5005601ac01c402b81ca000200ec01d001a0cd4033807b00ee1b946c6879b00020cec084874e802f045c00b4023866a003200ec7950672024a001c00d0666024a000c0010066035400e80031b390076058800c800300341a2800110de02243d1811703ea1302000c03301aa0004001c70b0e5a0292000c003006600341a2801d0056206400080231b6a150c4394001806600341a2801d000600ac40c861900ee01ec00088711106139401d872b0dca0b2401688610e0e2142016c03301960d8c428877b107a045c6ae8a20800300cc0068345003a000c015881900f601e401a85d100a21cac3728001005a15e42a84039822e1f0a000c07700f621cc00088590e0e212201ac07b00f2154a016c033001a0d1405e402b80f601e401a4003805a17d40158819014e1cac3848033001a01e400183350c363b3401f86388007000c03d807910ee00d626f8552800700cc0068345003a045c00185d91d320adc2bc81d7098201ec03c8034805b00ac40c80a70e561c24019800d068a007403d807910de137c2ab85548057029c395800d022e020c019800d068a007474e8033001a0d1400e82c90d4e1034372811700ee01ec015849308e611b4047402b806600341a285d900390096199800c803f0234006401786661e22006c033001a007c01e80d5002e00944f587e8802f00cc01e80d5005a00e400680170056028c01d804310fd00f600b80330036007c018402d802e007c01e802d006500f601e80248087034402140258066003401d80dd0072007c0128872807b077400b8033001a00e414c804280730134019800d002e007c438802b0076220c03983b2803f045c0268049002e00cc29f804f07b6018c00f80d501ba02ec15683b109620f1440c81d100bd007e00b83db009e0fa42b6853f044e00dc01c807b00f209143a3803d075e007c65740638a7e00cc03d807503920c941d883c518c1015608b87ca809b00cc006804d00a216cc0038033001a0134310852f1032045c3db84411d9d013601986010c061f9401985ff1032087400b40398066013401c8007022e17d47628d3a809b003400b803301ba18842ff821d1031010e21c8818807300e43a380168073005c01c856d00f601d403c853f006e013c1138043007a007c62883b5195d00f60068033002e0acc156803d01f1010e1ed804f006614fc2b680d5039202ec27382ad03a204dc1e288190756017a01cc033002e00b60158030804b1ddc06880151d262062006c0170e561c24016800d004a000439586e5006601dc03d866f0e8e00ac0428858804b00cc438801b03f9003608b872b009200dc37284b7001a00040968ed1005d00362fa856d0c7200cc25b8025001a035403d8075007214fc63040398ada0f1c1e58371054a3ba2006c4f70132003403d807500f231340218c25079600e4656402581c60092024c7d50f4a0cec0fa877a806b137c2aa402f80ee01ec017402d802e00b401a403f8dca00fc241885e807f01dc03d846b0826213201ac72b006a00fc019802b00e60124437804d012a03b2026c771022e0cec3e54049806a1cac01f8117009201c450f4049806a1cac01f81f500e23b4a01fc03300561c2403d80791baa154c69f8db50bae20642bc8ebd10e6045c3ee85750bea1b9403b807b08d6219c19d8cd10f0500d6019802b0e561c2403d8079007e375469f8db5103215e401a8ebd10e500d601480350f121dac03f4035867a0ce401a403f807e1e8c08b81d8807f00cc015803f0f3e1cac372807700f603ac3cd8d8d15a21e5201fc339022e00cc01587cb067a00d63b58754805f1eec6c687c2805b1cac3848017006a36740178339022e00b2017c72b0e12005c01a8d9d0dca01dc03d803f005e01940d4885f1b1a20ec0dd8ed910d100be00b872b0df600d43848d9d007e00bc032813c805f00cc06e807300ee01ec03a85f9009a0c04160828505e207c40ee8e2109fa206426a86190be200bc6428c5702ee0122017c6190bf203c412f802e807f00cc00d87a2806b045c3958035007e00b439580350bea1b94031806506723b34034886909760152034c0650dca01dc03d84691b82217a031c07300ca0ecc43f403f8e1200cc03c861b1b6a150c40c40358e12019443780231b6a155c439401781023b6c00b8090804700cc03d8079179a00ea00bc0350e561c243728023002e200c019807300ee01ec16486690b0a06a440080ab04a21fec6ce88191b1a1ffc3fa806d0d4d00d6019802301ba188430087f88047020476d8033003a008c3ff825506761d6a011c0330fbe180c00e8017100601dc03d80230a62188439586e500961fec23584130ff1005e019803f00061ffc00281170f6600fc034875b006a159419c878d002e369201ac03f00061ffc25c803310023674385872d007600d201fc033013602cc031803e81672004053872b0e123674059409b8066026c40080d5014602ce3ff80690eb602a60fa8012814f00cc06a80a5802a1892051ce671bfe367204dc033013600fe3ff8005007e19a43c6409b810201a43ad82551db5019e08b878880ab01dc03d885f0e0e2132019c09b00aa019c08b803281370cec03380550345) (ReplayFast.packedGroup 5 0x45c00180010be6011c2c74003804e00060008003022e00142b2856b0ace001c0328f06800b002c00186690012000c0058255000a0002005c1170002002c2fe800900063c1c00d803103d2139c10c800d0672260c0078981092e00446a78d2300a60fdc00c897c8023002400181171e0e000400d8031043206b2007c0090006045c7838001003605f4018400d8012045c78380030002006c01885f519a2002c00481171e0e000c000801b006208640ce8d4f09ce28640f48a1705ee014c1fb80191425002e08b80090006002c783825501ee0ccc02c400b8012000c000800b144a0ce400d8041131d002608b80010006163c09582530036037c0184003822e003c0068f250002045c007800d0256000c04b858f0b0a092c004872b0e121de413b806e801f0004001809709ee034c08b80f706660ce402c8243131d00360008003012e002439587090df6035400684d91d1a399c1b981dd048202b2006c0010006025c00481a905922cac38f8010800700c408b8003006e004c09540039d5200c2000c00f17e200a451180b5001a01bc00a8b39002e034c0188b5900022d4400984d90e06025402e8d63054e3bdc74181f904960084001821d13862a42001c493092e37245974001802e034c5ac8031001a01bc00a8b390052288c411881f187e0d1412e825300fa15ac04581dd000600045a540178052288c00b8b5104aa30fa00bc0150a8e02a200acd6b0052288c1538c3e801b003c5f8833b077a23ba002c0050061002e069803701a6045c090400981ba189400a80510c0202bc06e80510012045c31280150bfe18042a68a3a801303743128d730516045c06e8d7300a218045218339135e189400a82630491000600080568007094c09c4001801a0cd401980030e56002402886010f32002433480008013000c39580010066002400586030c4214bc40c8023002e01843c84017904e00340058003003a008c3a080010c7e15e40828016803b008c0048033001a002c001872b0c06188429788190a621d04000879f00c203a443d887280130024005c00d022e0072004c0030e821cac35c8001006600343018621003e0cfc31f86b50af20024288802505da041419a80668013000c395803319e21ae4000854700160024050809d013e162438886850d36084c175843b025d009601980030e56180c31086b9087214441768054803f00cc001872b003e206421c8031000201c476781170f6d007e0068001068a007c441811700c2118a00fc001001a1cf435d8086803b0ccc3d64003822e007c01280030dca00040068033022e007450c805b00961efc02287c2803b098c00040038006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22494 : (runProg 6 (evenMask 217) (s22494,get4 s22494 0) p22494).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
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
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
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
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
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
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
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
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h64 h76 h84 h93 h95 h100 h102 h107 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u38 := (R u102 Z1924 102)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s22494 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4455,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z906 84),(R Z5343 u107 107),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u102 Z2059 102),Z6222,(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4722,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1146 7),Z5437,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u126 Z2380 126),Z7275,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3422⟩,⟨⟨Z450,Z5020,Z450,Z450⟩,⟨Z1421,Z5650,Z1421,Z1421⟩,Z2592,Z3782⟩,⟨⟨(R Z704 u94 94),(R (R Z5250 u36 36) u100 100),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u102 Z1755 102),(R Z5793 u107 107),(R u102 Z1755 102),(R u102 Z1755 102)⟩,Z2830,Z4118⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4506 u36 36) u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z997 84),(R (R Z5360 u36 36) u100 100),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z2131 u107 107),Z6761,(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u7 Z310 7),Z4936,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u84 Z1213 84),(R Z5479 u107 107),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2415,(R Z7593 u28 28),Z2415,Z2415⟩,Z3503⟩,⟨⟨Z483,Z5043,Z483,Z483⟩,⟨(R u84 Z1438 84),(R (R (R Z5678 u36 36) u100 100) u107 107),(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2662,Z3835⟩,⟨⟨Z762,Z5276,Z762,Z762⟩,⟨(R u102 Z1898 102),Z5833,(R u102 Z1898 102),(R u102 Z1898 102)⟩,Z2864,Z4237⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4586,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1017 84),(R Z5388 u107 107),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2202,Z6930,Z2202,Z2202⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z334,(R Z4957 u107 107),Z334,Z334⟩,⟨(R u121 Z1265 121),(R (R Z5596 u36 36) u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2472,(R Z7744 u28 28),Z2472,Z2472⟩,Z3642⟩,⟨⟨(R u76 Z584 76),Z5200,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1571,(R (R Z5695 u36 36) u100 100),Z1571,Z1571⟩,(R u84 Z2707 84),Z3882⟩,⟨⟨(R u76 Z801 76),Z5293,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u102 Z1961 102),Z5861,(R u102 Z1961 102),(R u102 Z1961 102)⟩,Z2910,Z4282⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4639,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u30 Z1078 30),Z5404,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2295,Z7025,Z2295,Z2295⟩,Z3341⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4993 u36 36) u100 100) u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1338,Z5628,Z1338,Z1338⟩,⟨(R u57 Z2521 57),Z7827,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3719⟩,⟨⟨(R u93 Z635 93),Z5219,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u65 Z1689 65),(R Z5759 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2769 u125 125),(R (R Z4076 u36 36) u100 100)⟩,⟨⟨Z882,Z5310,Z882,Z882⟩,⟨(R u7 Z1996 7),Z6030,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2952 121),(R (R Z4322 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4467,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z910,Z5347,Z910,Z910⟩,⟨Z2076,Z6386,Z2076,Z2076⟩,(R u57 Z3031 57)⟩,⟨⟨(R u102 Z286 102),Z4922,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u71 Z1161 71),(R (R Z5448 u36 36) u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u126 (R u102 Z2388 102) 126),(R Z7458 u95 95),(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,Z3428⟩,⟨⟨Z465,(R Z5027 u107 107),Z465,Z465⟩,⟨(R u76 Z1426 76),(R (R Z5665 u36 36) u100 100),(R u76 Z1426 76),(R u76 Z1426 76)⟩,Z2611,Z3803⟩,⟨⟨(R u7 Z716 7),(R (R Z5254 u36 36) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1762 u100 100),(R Z5812 u107 107),(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2848,Z4191⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4512 u36 36) u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1002 84),Z5375,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6841 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3117⟩,⟨⟨(R u71 Z321 71),Z4942,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1220 84),Z5499,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2441,Z7627,Z2441,Z2441⟩,Z3524⟩,⟨⟨Z491,Z5048,Z491,Z491⟩,⟨(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),(R (R Z5682 u36 36) u100 100),(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125)⟩,Z2666,Z3858⟩,⟨⟨(R Z780 u12 12),(R Z5281 u107 107),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u102 Z1903 102),Z5838,(R u102 Z1903 102),(R u102 Z1903 102)⟩,Z2873,Z4251⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4599 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1022 84),Z5392,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z2212,Z6967,Z2212,Z2212⟩,(R (R (R Z3261 u95 95) u125 125) u128 128)⟩,⟨⟨(R u7 Z339 7),(R (R Z4979 u36 36) u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5610,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7753 u28 28),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3651⟩,⟨⟨(R u76 Z589 76),Z5204,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1614,(R (R Z5699 u36 36) u100 100),Z1614,Z1614⟩,Z2731,Z3899⟩,⟨⟨(R u1 Z814 1),Z5297,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 Z1966 102),Z5870,(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R Z2926 u128 128),Z4290⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4659,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1088,Z5409,Z1088,Z1088⟩,⟨(R (R Z2319 u46 46) u61 61),Z7050,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3355⟩,⟨⟨(R u1 Z398 1),(R (R Z4997 u36 36) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1358,Z5632,Z1358,Z1358⟩,⟨(R u121 Z2541 121),Z7850,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3738⟩,⟨⟨Z652,Z5237,Z652,Z652⟩,⟨(R u65 Z1698 65),Z5767,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u126 (R u102 Z2806 102) 126),Z4091⟩,⟨⟨(R Z888 u20 20),(R (R Z5315 u36 36) u100 100),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u71 Z2013 71),(R Z6066 u95 95),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z2957 121),Z4347⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4486 u36 36) u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z938 u20 20),Z5351,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u57 Z2089 57),(R Z6562 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u102 Z291 102),(R Z4928 u107 107),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u71 Z1174 71),(R (R Z5452 u36 36) u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u126 (R u102 Z2394 102) 126),Z7483,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,Z3471⟩,⟨⟨Z472,Z5033,Z472,Z472⟩,⟨(R u76 Z1430 76),(R (R Z5670 u36 36) u100 100),(R u76 Z1430 76),(R u76 Z1430 76)⟩,Z2620,Z3821⟩,⟨⟨(R u7 Z725 7),(R Z5268 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1814 u100 100),Z5822,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2855,(R (R Z4207 u36 36) u100 100)⟩⟩,⟨⟨⟨Z35,Z4562,Z35,Z35⟩,⟨(R u84 Z1008 84),Z5380,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2183,Z6878,Z2183,Z2183⟩,(R Z3123 u128 128)⟩,⟨⟨(R u71 Z326 71),Z4946,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1225 84),(R (R Z5588 u36 36) u100 100),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2450 u107 107),(R Z7693 u28 28),(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3550⟩,⟨⟨(R u76 Z522 76),Z5054,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R (R u93 Z1499 93) u95 95) u125 125),(R (R Z5686 u36 36) u100 100),(R (R (R u93 Z1499 93) u95 95) u125 125),(R (R (R u93 Z1499 93) u95 95) u125 125)⟩,Z2677,Z3862⟩,⟨⟨(R u76 Z790 76),Z5285,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u102 Z1951 102),Z5842,(R u102 Z1951 102),(R u102 Z1951 102)⟩,Z2877,Z4262⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4611 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1054 93),Z5396,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2245,Z6980,Z2245,Z2245⟩,Z3319⟩,⟨⟨(R u7 Z343 7),Z4984,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5615,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z2505 u128 128),(R Z7762 u28 28),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3691⟩,⟨⟨(R u76 Z595 76),Z5209,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R Z5703 u36 36) u100 100),(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R (R Z1655 u94 94) u95 95) u128 128)⟩,(R (R Z2743 u54 54) u61 61),Z4057⟩,⟨⟨(R u65 Z840 65),Z5301,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u102 Z1974 102),Z5970,(R u102 Z1974 102),(R u102 Z1974 102)⟩,(R u57 Z2939 57),Z4299⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z4683,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1108,Z5413,Z1108,Z1108⟩,⟨Z2330,Z7155,Z2330,Z2330⟩,Z3373⟩,⟨⟨(R u65 Z421 65),(R (R Z5001 u36 36) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1365 u28 28),Z5640,(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u121 Z2548 121),Z3759⟩,⟨⟨(R u30 Z664 30),Z5241,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u65 Z1704 65),Z5775,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u126 Z2813 126),Z4099⟩,⟨⟨Z895,Z5320,Z895,Z895⟩,⟨(R u71 Z2021 71),Z6118,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R u121 Z2964 121) u125 125),(R (R Z4423 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4495 u36 36) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z948 84),(R (R Z5356 u36 36) u100 100),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u121 Z2117 121),Z6694,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z302 7),Z4932,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1205 u20 20),(R Z5475 u107 107),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2406,(R Z7529 u28 28),Z2406,Z2406⟩,Z3495⟩,⟨⟨(R u76 Z479 76),Z5038,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u84 (R u76 Z1434 76) 84),(R (R (R Z5674 u36 36) u100 100) u107 107),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,Z2635,Z3829⟩,⟨⟨(R u71 Z742 71),Z5272,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1885,Z5827,Z1885,Z1885⟩,Z2859,(R Z4219 u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4574,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1013 84),(R Z5384 u107 107),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z2194,Z6925,Z2194,Z2194⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R u71 Z330 71),Z4950,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1235,(R (R Z5592 u36 36) u100 100),Z1235,Z1235⟩,⟨Z2454,Z7731,Z2454,Z2454⟩,Z3574⟩,⟨⟨(R u76 Z575 76),Z5195,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5691 u36 36) u100 100),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,Z2697,Z3868⟩,⟨⟨(R u76 Z797 76),Z5289,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u102 Z1956 102),Z5855,(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R (R Z2899 u54 54) u64 64),Z4274⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4627,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u93 Z1067 93),Z5400,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u76 Z2281 76),(R Z6997 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3328⟩,⟨⟨(R u71 Z363 71),Z4988,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5619 u107 107),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u57 Z2512 57),(R Z7766 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3710⟩,⟨⟨Z599,Z5214,Z599,Z599⟩,⟨(R u1 Z1663 1),(R (R Z5707 u36 36) u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2758,Z4070⟩,⟨⟨(R u65 Z856 65),Z5305,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1984 7),Z6002,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z2946 57),Z4307⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4714,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1128 u94 94),Z5417,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2344 u125 125),(R Z7253 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3388⟩,⟨⟨(R u65 Z428 65),Z5015,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1390 u95 95),Z5645,(R Z1390 u95 95),(R Z1390 u95 95)⟩,Z2570,Z3775⟩,⟨⟨(R Z699 u94 94),Z5245,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5784,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,Z2825,Z4110⟩,⟨⟨(R u84 Z902 84),Z5325,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z2050,Z6142,Z2050,Z2050⟩,(R u126 (R u121 Z2998 121) 126),(R Z4435 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4459,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z907,Z5344,Z907,Z907⟩,⟨(R u102 Z2070 102),Z6326,(R u102 Z2070 102),(R u102 Z2070 102)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4727,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1148 7),Z5439,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z7287,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,Z3424⟩,⟨⟨Z459,(R Z5021 u107 107),Z459,Z459⟩,⟨(R u84 Z1422 84),Z5651,(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2607,Z3784⟩,⟨⟨(R u7 Z710 7),(R (R Z5251 u36 36) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u102 Z1756 102),(R Z5799 u107 107),(R u102 Z1756 102),(R u102 Z1756 102)⟩,Z2836,Z4119⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4508 u36 36) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z998 84),(R (R Z5361 u36 36) u100 100),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2151,Z6815,Z2151,Z2151⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u7 Z317 7),Z4937,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1215 84),(R Z5480 u107 107),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2430,(R Z7594 u28 28),Z2430,Z2430⟩,Z3505⟩,⟨⟨Z484,Z5044,Z484,Z484⟩,⟨(R u76 Z1439 76),(R (R (R Z5679 u36 36) u100 100) u107 107),(R u76 Z1439 76),(R u76 Z1439 76)⟩,Z2663,Z3837⟩,⟨⟨Z773,(R Z5277 u107 107),Z773,Z773⟩,⟨(R u102 Z1899 102),Z5834,(R u102 Z1899 102),(R u102 Z1899 102)⟩,Z2865,Z4239⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4587,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1018 84),(R Z5389 u107 107),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z2204,Z6931,Z2204,Z2204⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u7 Z335 7),Z4960,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R (R Z5597 u36 36) u100 100),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7749 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3645⟩,⟨⟨(R u76 Z585 76),Z5201,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1572,(R (R Z5696 u36 36) u100 100),Z1572,Z1572⟩,(R u84 Z2710 84),Z3883⟩,⟨⟨(R u76 Z803 76),Z5294,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u102 Z1962 102),Z5862,(R u102 Z1962 102),(R u102 Z1962 102)⟩,Z2916,Z4283⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4642,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1079,Z5405,Z1079,Z1079⟩,⟨Z2306,Z7027,Z2306,Z2306⟩,Z3351⟩,⟨⟨(R u71 Z370 71),(R (R Z4994 u36 36) u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1339 u94 94),Z5629,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u57 Z2525 57),Z7838,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3733⟩,⟨⟨(R u93 Z641 93),Z5220,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u65 Z1692 65),Z5762,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2770 u125 125),Z4082⟩,⟨⟨Z883,Z5311,Z883,Z883⟩,⟨(R u71 Z2007 71),Z6034,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z2953 121),(R Z4334 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4474 u36 36) u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z915,Z5348,Z915,Z915⟩,⟨(R Z2081 u100 100),Z6438,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u57 Z3033 57)⟩,⟨⟨Z287,Z4924,Z287,Z287⟩,⟨(R u71 Z1165 71),(R (R Z5449 u36 36) u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u126 Z2390 126),Z7463,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3443⟩,⟨⟨(R u76 Z467 76),Z5029,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1427,(R (R Z5666 u36 36) u100 100),Z1427,Z1427⟩,Z2612,Z3805⟩,⟨⟨(R u7 Z719 7),(R (R Z5255 u36 36) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1787 u36 36),Z5817,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2852,Z4202⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4554 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1003 84),Z5376,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z2164,(R Z6844 u28 28),Z2164,Z2164⟩,(R Z3118 u128 128)⟩,⟨⟨(R u71 Z322 71),(R Z4943 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1221 84),Z5502,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2443,Z7630,Z2443,Z2443⟩,Z3545⟩,⟨⟨Z493,Z5051,Z493,Z493⟩,⟨(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),(R (R Z5683 u36 36) u100 100),(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125)⟩,Z2667,Z3859⟩,⟨⟨(R u76 Z785 76),(R Z5282 u107 107),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u102 Z1905 102),Z5839,(R u102 Z1905 102),(R u102 Z1905 102)⟩,Z2874,Z4254⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4602 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,Z5393,Z1023,Z1023⟩,⟨Z2213,(R Z6972 u28 28),Z2213,Z2213⟩,(R (R Z3263 u95 95) u125 125)⟩,⟨⟨(R u7 Z340 7),Z4981,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1276 121),Z5611,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2501 u128 128),(R Z7755 u28 28),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3661⟩,⟨⟨(R u76 Z591 76),Z5205,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u30 Z1620 30),(R (R Z5700 u36 36) u100 100),(R u30 Z1620 30),(R u30 Z1620 30)⟩,Z2738,Z3943⟩,⟨⟨(R u1 Z817 1),Z5298,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u102 Z1968 102),Z5871,(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R Z2928 u128 128),Z4291⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z4666,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨Z1103,Z5410,Z1103,Z1103⟩,⟨(R (R Z2320 u46 46) u61 61),Z7077,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3357⟩,⟨⟨(R u1 Z402 1),(R (R Z4998 u36 36) u100 100),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1362 u28 28),Z5634,(R Z1362 u28 28),(R Z1362 u28 28)⟩,(R u121 Z2542 121),Z3739⟩,⟨⟨Z653,(R Z5238 u107 107),Z653,Z653⟩,⟨(R u65 Z1700 65),Z5768,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u126 Z2807 126),Z4094⟩,⟨⟨(R u84 Z891 84),Z5317,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u71 Z2016 71),Z6090,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2961 121),Z4350⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4490 u36 36) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z940 u20 20),(R (R Z5353 u36 36) u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u57 Z2095 57),(R Z6578 u95 95),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u102 Z292 102),Z4929,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1182,(R (R Z5453 u36 36) u100 100),Z1182,Z1182⟩,⟨Z2401,Z7484,Z2401,Z2401⟩,Z3472⟩,⟨⟨Z476,Z5034,Z476,Z476⟩,⟨(R u84 Z1431 84),(R (R Z5671 u36 36) u100 100),(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2623,Z3823⟩,⟨⟨(R u71 Z733 71),Z5269,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1815 u100 100) u107 107),Z5823,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,Z2856,Z4213⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4563,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1009 84),Z5381,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z2185,Z6879,Z2185,Z2185⟩,(R u126 Z3204 126)⟩,⟨⟨(R u71 Z327 71),Z4947,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1226 84),(R (R (R Z5589 u36 36) u100 100) u107 107),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2451,(R Z7696 u28 28),Z2451,Z2451⟩,Z3564⟩,⟨⟨(R u76 Z525 76),Z5055,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R Z5687 u36 36) u100 100),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,Z2693,Z3863⟩,⟨⟨Z794,Z5286,Z794,Z794⟩,⟨(R u102 Z1952 102),Z5847,(R u102 Z1952 102),(R u102 Z1952 102)⟩,Z2878,Z4263⟩⟩,⟨⟨⟨Z88,(R Z4612 u107 107),Z88,Z88⟩,⟨(R u93 Z1058 93),Z5397,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2248,Z6987,Z2248,Z2248⟩,Z3321⟩,⟨⟨(R u7 Z344 7),Z4985,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1288,Z5616,Z1288,Z1288⟩,⟨(R Z2506 u128 128),(R Z7763 u28 28),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3696⟩,⟨⟨(R u76 Z596 76),(R (R Z5210 u36 36) u100 100),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R Z5704 u36 36) u100 100),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,(R (R Z2744 u54 54) u61 61),Z4058⟩,⟨⟨(R u65 Z843 65),Z5302,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1975 102),Z5978,(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R u57 Z2940 57),Z4301⟩⟩,⟨⟨⟨Z194,Z4691,Z194,Z194⟩,⟨(R Z1124 u94 94),Z5414,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2334,Z7164,Z2334,Z2334⟩,Z3375⟩,⟨⟨(R u65 Z422 65),(R Z5012 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1366 u28 28),Z5641,(R Z1366 u28 28),(R Z1366 u28 28)⟩,(R u121 Z2550 121),Z3760⟩,⟨⟨Z679,Z5242,Z679,Z679⟩,⟨Z1712,Z5776,Z1712,Z1712⟩,(R u126 (R u102 Z2815 102) 126),Z4102⟩,⟨⟨Z897,Z5321,Z897,Z897⟩,⟨(R u71 Z2022 71),Z6126,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4424 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4498 u36 36) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z952 84),(R (R Z5357 u36 36) u100 100),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u121 Z2119 121),Z6706,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R Z3069 u107 107)⟩,⟨⟨(R u7 Z304 7),Z4933,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1207 u20 20),(R Z5476 u107 107),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2407,Z7584,Z2407,Z2407⟩,Z3498⟩,⟨⟨(R u76 Z480 76),Z5039,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u84 Z1435 84),(R (R (R Z5675 u36 36) u100 100) u107 107),(R u84 Z1435 84),(R u84 Z1435 84)⟩,Z2644,Z3830⟩,⟨⟨(R u71 Z746 71),Z5273,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1888,Z5830,Z1888,Z1888⟩,Z2860,Z4223⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4575,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1014 84),(R Z5385 u107 107),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z2196,Z6927,Z2196,Z2196⟩,Z3231⟩,⟨⟨(R u71 Z331 71),Z4951,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1239 57),(R (R Z5593 u36 36) u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2459,(R (R Z7737 u28 28) u95 95),Z2459,Z2459⟩,Z3579⟩,⟨⟨(R u76 Z579 76),(R (R Z5196 u36 36) u100 100),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5692 u36 36) u100 100),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,(R u84 Z2699 84),Z3875⟩,⟨⟨Z798,Z5290,Z798,Z798⟩,⟨(R u102 Z1957 102),Z5858,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R (R Z2900 u54 54) u64 64),Z4275⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4630,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1072,Z5401,Z1072,Z1072⟩,⟨(R u76 Z2284 76),(R Z6999 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3335⟩,⟨⟨(R u71 Z364 71),Z4989,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1322,(R Z5623 u107 107),Z1322,Z1322⟩,⟨(R u57 Z2515 57),(R Z7767 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3712⟩,⟨⟨(R Z620 u29 29),Z5215,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u1 Z1666 1),(R Z5753 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2761,Z4071⟩,⟨⟨Z859,Z5306,Z859,Z859⟩,⟨(R u7 Z1986 7),Z6006,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4310⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4715,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1129,(R (R Z5431 u36 36) u100 100),Z1129,Z1129⟩,⟨(R Z2345 u125 125),(R Z7254 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3390⟩,⟨⟨(R u65 Z430 65),Z5017,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1391,Z5647,Z1391,Z1391⟩,(R (R Z2581 u54 54) u58 58),Z3776⟩,⟨⟨(R Z701 u94 94),Z5246,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u102 Z1743 102),Z5786,(R u102 Z1743 102),(R u102 Z1743 102)⟩,Z2826,Z4111⟩,⟨⟨(R u84 Z903 84),Z5326,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6146,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,Z3018,Z4439⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4463,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z908,Z5345,Z908,Z908⟩,⟨(R u102 Z2071 102),Z6330,(R u102 Z2071 102),(R u102 Z2071 102)⟩,(R u57 Z3029 57)⟩,⟨⟨Z268,Z4730,Z268,Z268⟩,⟨(R u7 Z1149 7),(R (R (R Z5445 u36 36) u100 100) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u126 Z2384 126),(R Z7356 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3425⟩,⟨⟨Z460,(R Z5023 u107 107),Z460,Z460⟩,⟨(R u76 Z1423 76),Z5652,(R u76 Z1423 76),(R u76 Z1423 76)⟩,Z2608,Z3787⟩,⟨⟨(R u7 Z713 7),(R (R Z5252 u36 36) u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u102 Z1757 102),(R Z5802 u107 107),(R u102 Z1757 102),(R u102 Z1757 102)⟩,Z2839,Z4189⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4510 u36 36) u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z999 84),(R (R Z5362 u36 36) u100 100),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6823,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z319 71),Z4939,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1217,Z5482,Z1217,Z1217⟩,⟨Z2435,(R Z7595 u28 28),Z2435,Z2435⟩,Z3506⟩,⟨⟨Z485,Z5046,Z485,Z485⟩,⟨(R u84 (R u76 Z1440 76) 84),(R (R Z5680 u36 36) u100 100),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,Z2664,Z3840⟩,⟨⟨Z774,(R Z5278 u107 107),Z774,Z774⟩,⟨(R u102 Z1900 102),Z5835,(R u102 Z1900 102),(R u102 Z1900 102)⟩,Z2869,Z4243⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4590 u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1020 84),Z5390,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z2207,Z6955,Z2207,Z2207⟩,(R (R (R Z3259 u95 95) u125 125) u128 128)⟩,⟨⟨(R u7 Z337 7),Z4962,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1270 121),(R Z5608 u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7750 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3647⟩,⟨⟨(R u76 Z586 76),Z5202,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1606,(R (R Z5697 u36 36) u100 100),Z1606,Z1606⟩,(R Z2713 u100 100),Z3884⟩,⟨⟨Z804,Z5295,Z804,Z804⟩,⟨(R u102 Z1963 102),Z5865,(R u102 Z1963 102),(R u102 Z1963 102)⟩,Z2920,Z4286⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4646,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u30 Z1081 30),Z5406,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7033,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3352⟩,⟨⟨(R u1 Z389 1),(R (R Z4995 u36 36) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1340 u94 94),Z5630,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u121 Z2535 121),Z7844,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3735⟩,⟨⟨(R u93 Z644 93),Z5221,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u65 Z1694 65),Z5765,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u126 Z2800 126),Z4083⟩,⟨⟨(R Z885 u20 20),Z5312,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u71 Z2010 71),Z6038,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z2955 121),(R Z4335 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4478 u36 36) u100 100) u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z917,Z5349,Z917,Z917⟩,⟨Z2083,Z6510,Z2083,Z2083⟩,(R u57 Z3034 57)⟩,⟨⟨(R u102 Z288 102),(R (R Z4925 u36 36) u100 100),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u71 Z1167 71),(R (R Z5450 u36 36) u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u126 (R u102 Z2391 102) 126),Z7464,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,Z3446⟩,⟨⟨(R u76 Z469 76),Z5030,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R (R Z5668 u36 36) u100 100),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,Z2613,Z3806⟩,⟨⟨(R u7 Z720 7),(R (R Z5256 u36 36) u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1788 u36 36),Z5819,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2853,Z4203⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4558,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1005 84),Z5378,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z2177,(R Z6846 u28 28),Z2177,Z2177⟩,(R Z3119 u128 128)⟩,⟨⟨(R u71 Z324 71),Z4944,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1222,Z5503,Z1222,Z1222⟩,⟨(R Z2448 u107 107),Z7661,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3546⟩,⟨⟨(R Z514 u12 12),Z5052,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),(R (R Z5684 u36 36) u100 100),(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125)⟩,Z2668,Z3860⟩,⟨⟨Z787,(R Z5283 u107 107),Z787,Z787⟩,⟨Z1914,Z5840,Z1914,Z1914⟩,Z2875,Z4255⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4607 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1044 u29 29),Z5394,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2242,Z6976,Z2242,Z2242⟩,Z3317⟩,⟨⟨(R u7 Z341 7),(R Z4982 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1277 121),Z5613,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2503 u128 128),(R Z7759 u28 28),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3665⟩,⟨⟨(R u76 Z593 76),Z5206,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R Z1653 u94 94) u95 95),(R (R Z5701 u36 36) u100 100),(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,(R (R Z2740 u54 54) u61 61),Z4054⟩,⟨⟨(R u1 Z825 1),Z5299,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u102 Z1971 102),Z5958,(R u102 Z1971 102),(R u102 Z1971 102)⟩,(R Z2929 u128 128),Z4297⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z4670,(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨Z1105,Z5411,Z1105,Z1105⟩,⟨(R Z2321 u61 61),Z7079,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3359⟩,⟨⟨(R u65 Z415 65),(R (R Z4999 u36 36) u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1363 u28 28),Z5636,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u121 Z2544 121),Z3756⟩,⟨⟨(R u30 Z655 30),Z5239,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u65 Z1701 65),Z5771,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u126 Z2809 126),Z4095⟩,⟨⟨(R u84 Z892 84),(R Z5318 u107 107),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u71 Z2018 71),Z6098,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2962 121),(R (R Z4421 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4492 u36 36) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z943,(R (R (R Z5354 u36 36) u100 100) u107 107),Z943,Z943⟩,⟨(R u57 Z2099 57),Z6674,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u102 Z293 102),Z4930,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1197,Z5469,Z1197,Z1197⟩,⟨Z2402,Z7508,Z2402,Z2402⟩,Z3489⟩,⟨⟨(R u76 Z477 76),Z5035,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u76 Z1432 76),(R (R (R Z5672 u36 36) u100 100) u107 107),(R u76 Z1432 76),(R u76 Z1432 76)⟩,Z2629,Z3826⟩,⟨⟨(R u71 Z736 71),Z5270,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1817 u107 107),Z5824,(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z2857,Z4215⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4567,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1011 84),(R Z5382 u107 107),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z2187,Z6901,Z2187,Z2187⟩,(R u126 Z3205 126)⟩,⟨⟨(R u71 Z328 71),Z4948,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1227 84),(R (R Z5590 u36 36) u100 100),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2452 u107 107),Z7714,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3568⟩,⟨⟨(R Z545 u107 107),Z5056,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5689 u36 36) u100 100),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,Z2694,Z3864⟩,⟨⟨(R u76 Z795 76),Z5287,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u102 Z1954 102),Z5848,(R u102 Z1954 102),(R u102 Z1954 102)⟩,Z2884,(R (R Z4266 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4614 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u93 Z1060 93),Z5398,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z2254,Z6988,Z2254,Z2254⟩,Z3323⟩,⟨⟨(R u71 Z361 71),Z4986,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u30 Z1293 30),(R Z5617 u107 107),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2507,(R Z7764 u28 28),Z2507,Z2507⟩,Z3707⟩,⟨⟨(R u76 Z597 76),Z5212,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5705 u36 36) u100 100),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,(R Z2745 u61 61),Z4059⟩,⟨⟨(R u65 Z849 65),Z5303,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1976 102),Z5986,(R u102 Z1976 102),(R u102 Z1976 102)⟩,(R u57 Z2941 57),Z4303⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4702,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1126 u94 94),Z5415,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2336,Z7167,Z2336,Z2336⟩,Z3382⟩,⟨⟨(R u65 Z424 65),Z5013,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1388 u95 95),Z5642,(R Z1388 u95 95),(R Z1388 u95 95)⟩,(R u121 Z2551 121),Z3762⟩,⟨⟨Z680,Z5243,Z680,Z680⟩,⟨Z1720,Z5778,Z1720,Z1720⟩,(R u126 Z2816 126),Z4106⟩,⟨⟨Z899,Z5323,Z899,Z899⟩,⟨(R u71 Z2023 71),(R Z6134 u95 95),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 (R u121 Z2996 121) 126),Z4431⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4502 u36 36) u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z958,(R (R Z5358 u36 36) u100 100),Z958,Z958⟩,⟨(R u121 Z2126 121),Z6715,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3071⟩,⟨⟨(R u7 Z308 7),Z4934,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z1209 84),(R Z5477 u107 107),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2411,(R Z7590 u28 28),Z2411,Z2411⟩,Z3500⟩,⟨⟨(R u76 Z481 76),Z5040,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u76 Z1436 76),(R (R (R Z5676 u36 36) u100 100) u107 107),(R u76 Z1436 76),(R u76 Z1436 76)⟩,Z2645,Z3831⟩,⟨⟨(R Z754 u95 95),Z5274,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R Z1894 u38 38),Z5831,(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z2862,Z4225⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4579,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1015 84),(R Z5386 u107 107),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z2198,Z6928,Z2198,Z2198⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u71 Z332 71),Z4953,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1250 57),(R (R Z5594 u36 36) u100 100),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2461,(R (R Z7738 u28 28) u95 95),Z2461,Z2461⟩,Z3613⟩,⟨⟨(R u76 Z581 76),Z5198,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5693 u36 36) u100 100),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,(R u84 Z2701 84),Z3880⟩,⟨⟨Z799,Z5291,Z799,Z799⟩,⟨(R u102 Z1959 102),Z5859,(R u102 Z1959 102),(R u102 Z1959 102)⟩,(R (R Z2904 u54 54) u64 64),(R Z4278 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4634,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1076,Z5402,Z1076,Z1076⟩,⟨(R u76 Z2287 76),Z7016,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3337⟩,⟨⟨(R u71 Z367 71),Z4990,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1336 u94 94),Z5625,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u57 Z2516 57),Z7809,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3713⟩,⟨⟨(R u93 Z628 93),Z5216,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u1 Z1672 1),(R Z5755 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2766 u125 125),(R (R Z4074 u36 36) u100 100)⟩,⟨⟨Z864,Z5308,Z864,Z864⟩,⟨(R u7 Z1990 7),Z6010,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2949 121),Z4311⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4718,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1132 7),Z5433,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2346 u125 125),(R Z7255 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3415⟩,⟨⟨(R u65 Z431 65),Z5018,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1392 u95 95),Z5648,(R Z1392 u95 95),(R Z1392 u95 95)⟩,(R (R Z2582 u54 54) u58 58),Z3778⟩,⟨⟨(R Z702 u94 94),(R (R Z5248 u36 36) u100 100),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u102 Z1744 102),Z5788,(R u102 Z1744 102),(R u102 Z1744 102)⟩,Z2827,Z4114⟩,⟨⟨(R u84 Z904 84),(R (R Z5340 u36 36) u100 100),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z2056 u36 36) u38 38),Z6150,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,(R u57 Z3019 57),Z4443⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4466,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z909,Z5346,Z909,Z909⟩,⟨(R u102 Z2072 102),Z6334,(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R u57 Z3030 57)⟩,⟨⟨(R Z270 u38 38),Z4921,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u71 Z1158 71),(R (R Z5447 u36 36) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u126 Z2386 126),Z7392,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3427⟩,⟨⟨(R Z461 u12 12),(R Z5025 u107 107),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u84 Z1425 84),(R (R (R Z5663 u36 36) u100 100) u107 107),(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2610,Z3801⟩,⟨⟨(R u7 Z714 7),(R (R Z5253 u36 36) u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1758,(R Z5808 u107 107),Z1758,Z1758⟩,Z2840,Z4190⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4511 u36 36) u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1001 84),Z5374,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6835,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3105⟩,⟨⟨(R u71 Z320 71),(R (R Z4940 u36 36) u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1219 84),Z5490,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2437,(R Z7596 u28 28),Z2437,Z2437⟩,Z3519⟩,⟨⟨Z486,Z5047,Z486,Z486⟩,⟨(R u93 Z1490 93),(R (R Z5681 u36 36) u100 100),(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2665,Z3854⟩,⟨⟨(R Z779 u12 12),(R Z5279 u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u102 Z1902 102),Z5836,(R u102 Z1902 102),(R u102 Z1902 102)⟩,Z2872,Z4246⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4594 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1021 84),Z5391,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z2210,Z6965,Z2210,Z2210⟩,(R (R (R Z3260 u95 95) u125 125) u128 128)⟩,⟨⟨(R u7 Z338 7),Z4963,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1271 121),Z5609,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7751 u28 28),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3649⟩,⟨⟨(R u76 Z588 76),Z5203,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u30 Z1608 30),(R (R Z5698 u36 36) u100 100),(R u30 Z1608 30),(R u30 Z1608 30)⟩,Z2719,Z3885⟩,⟨⟨Z808,Z5296,Z808,Z808⟩,⟨(R u102 Z1965 102),Z5869,(R u102 Z1965 102),(R u102 Z1965 102)⟩,(R Z2925 u128 128),Z4287⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4647,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u30 Z1087 30),Z5407,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7035,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3353⟩,⟨⟨(R u1 Z392 1),(R (R Z4996 u36 36) u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1341,Z5631,Z1341,Z1341⟩,⟨(R u121 Z2538 121),Z7849,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3737⟩,⟨⟨Z647,(R (R Z5235 u36 36) u100 100),Z647,Z647⟩,⟨(R u65 Z1695 65),Z5766,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u126 Z2803 126),(R Z4086 u107 107)⟩,⟨⟨(R Z887 u20 20),Z5314,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u71 Z2012 71),Z6050,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z2956 121),Z4338⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4482 u36 36) u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z932,Z5350,Z932,Z932⟩,⟨(R u57 Z2086 57),(R Z6554 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u102 Z289 102),Z4927,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u71 Z1171 71),(R (R Z5451 u36 36) u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u126 Z2393 126),Z7465,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3469⟩,⟨⟨(R u76 Z470 76),Z5032,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u84 Z1429 84),(R (R Z5669 u36 36) u100 100),(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2619,Z3808⟩,⟨⟨(R u7 Z722 7),(R (R Z5257 u36 36) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1813 u100 100) u107 107),Z5820,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,Z2854,(R (R Z4206 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4559,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1006 84),Z5379,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2180,Z6866,Z2180,Z2180⟩,(R Z3120 u128 128)⟩,⟨⟨(R u71 Z325 71),Z4945,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1223,Z5505,Z1223,Z1223⟩,⟨(R Z2449 u107 107),Z7676,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3547⟩,⟨⟨(R Z515 u12 12),Z5053,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z5685 u36 36) u100 100),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,Z2671,Z3861⟩,⟨⟨Z788,(R Z5284 u107 107),Z788,Z788⟩,⟨Z1923,Z5841,Z1923,Z1923⟩,Z2876,Z4261⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4610 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1051 93),Z5395,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2243,Z6978,Z2243,Z2243⟩,Z3318⟩,⟨⟨(R u7 Z342 7),Z4983,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5614,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R Z2504 u128 128),(R Z7760 u28 28),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3689⟩,⟨⟨(R u76 Z594 76),Z5207,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R Z5702 u36 36) u100 100),(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩,(R (R Z2741 u54 54) u61 61),Z4055⟩,⟨⟨(R u1 Z827 1),Z5300,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u102 Z1972 102),Z5962,(R u102 Z1972 102),(R u102 Z1972 102)⟩,(R Z2930 u128 128),Z4298⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z4679,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1106,Z5412,Z1106,Z1106⟩,⟨Z2325,(R Z7135 u28 28),Z2325,Z2325⟩,Z3372⟩,⟨⟨(R u65 Z418 65),(R (R Z5000 u36 36) u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1364 u28 28),Z5639,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u121 Z2547 121),Z3758⟩,⟨⟨(R u30 Z658 30),Z5240,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u65 Z1703 65),Z5772,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u126 (R u102 Z2812 102) 126),Z4098⟩,⟨⟨(R u84 Z894 84),Z5319,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u71 Z2019 71),Z6110,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2963 121),(R (R Z4422 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4494 u36 36) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z945 84),(R (R Z5355 u36 36) u100 100),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u121 Z2115 121),Z6690,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z3057 121)⟩,⟨⟨Z294,Z4931,Z294,Z294⟩,⟨(R Z1203 u20 20),(R Z5473 u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2404,(R Z7527 u28 28),Z2404,Z2404⟩,Z3491⟩,⟨⟨(R u76 Z478 76),Z5036,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1433,(R (R (R Z5673 u36 36) u100 100) u107 107),Z1433,Z1433⟩,Z2632,Z3827⟩,⟨⟨(R u71 Z740 71),Z5271,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1871,Z5825,Z1871,Z1871⟩,Z2858,(R Z4218 u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4570,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1012 84),(R Z5383 u107 107),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z2188,Z6924,Z2188,Z2188⟩,(R u126 Z3207 126)⟩,⟨⟨(R u71 Z329 71),Z4949,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1228,(R (R Z5591 u36 36) u100 100),Z1228,Z1228⟩,⟨(R Z2453 u107 107),Z7729,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3572⟩,⟨⟨(R u76 Z573 76),Z5193,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z5690 u36 36) u100 100),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,(R u84 Z2696 84),Z3866⟩,⟨⟨(R u76 Z796 76),Z5288,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u102 Z1955 102),Z5849,(R u102 Z1955 102),(R u102 Z1955 102)⟩,Z2888,(R (R Z4267 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4618 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u93 Z1064 93),Z5399,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2280,(R Z6995 u28 28),Z2280,Z2280⟩,Z3326⟩,⟨⟨(R u71 Z362 71),Z4987,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u30 Z1305 30),(R Z5618 u107 107),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u57 Z2509 57),(R Z7765 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3708⟩,⟨⟨(R u76 Z598 76),(R Z5213 u107 107),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1659,(R (R Z5706 u36 36) u100 100),Z1659,Z1659⟩,Z2749,Z4062⟩,⟨⟨(R u65 Z854 65),Z5304,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1981 7),(R Z5994 u95 95),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z2945 57),Z4306⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4711,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1127 u94 94),Z5416,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2342 u125 125),(R Z7250 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3384⟩,⟨⟨(R u65 Z427 65),Z5014,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1389 u95 95),Z5643,(R Z1389 u95 95),(R Z1389 u95 95)⟩,Z2560,Z3763⟩,⟨⟨Z683,Z5244,Z683,Z683⟩,⟨Z1732,Z5783,Z1732,Z1732⟩,(R u126 (R u102 Z2818 102) 126),Z4107⟩,⟨⟨(R u84 Z901 84),Z5324,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z2030,Z6138,Z2030,Z2030⟩,(R u126 (R u121 Z2997 121) 126),(R Z4434 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4505 u36 36) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z969,(R (R Z5359 u36 36) u100 100),Z969,Z969⟩,⟨(R u121 Z2128 121),Z6727,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R u7 Z309 7),Z4935,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1210,(R Z5478 u107 107),Z1210,Z1210⟩,⟨Z2413,(R Z7592 u28 28),Z2413,Z2413⟩,Z3501⟩,⟨⟨(R u76 Z482 76),Z5041,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R (R (R Z5677 u36 36) u100 100) u107 107),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,Z2661,Z3833⟩,⟨⟨Z758,Z5275,Z758,Z758⟩,⟨(R Z1896 u38 38),Z5832,(R Z1896 u38 38),(R Z1896 u38 38)⟩,Z2863,Z4231⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4582,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1016 84),(R Z5387 u107 107),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2200,Z6929,Z2200,Z2200⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u71 Z333 71),Z4956,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1251 57),(R (R Z5595 u36 36) u100 100),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2463,(R (R Z7739 u28 28) u95 95),Z2463,Z2463⟩,Z3633⟩,⟨⟨(R u76 Z583 76),(R Z5199 u107 107),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1560,(R (R Z5694 u36 36) u100 100),Z1560,Z1560⟩,(R u84 Z2705 84),Z3881⟩,⟨⟨Z800,Z5292,Z800,Z800⟩,⟨(R u102 Z1960 102),Z5860,(R u102 Z1960 102),(R u102 Z1960 102)⟩,Z2908,(R Z4279 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4635,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1077,Z5403,Z1077,Z1077⟩,⟨(R (R Z2289 u100 100) u107 107),Z7018,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,Z3339⟩,⟨⟨(R u71 Z368 71),(R (R Z4992 u36 36) u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1337 u94 94),Z5626,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u57 Z2518 57),Z7812,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3716⟩,⟨⟨(R u93 Z631 93),Z5218,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u1 Z1675 1),(R Z5758 u107 107),(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R Z2767 u125 125),(R (R Z4075 u36 36) u100 100)⟩,⟨⟨Z871,Z5309,Z871,Z871⟩,⟨(R u7 Z1995 7),Z6014,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2951 121),Z4319⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4719,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5434 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u126 Z2377 126),(R Z7262 u95 95),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3417⟩,⟨⟨Z440,Z5019,Z440,Z440⟩,⟨(R Z1393 u95 95),Z5649,(R Z1393 u95 95),(R Z1393 u95 95)⟩,(R (R Z2586 u54 54) u58 58),Z3780⟩,⟨⟨(R Z703 u94 94),(R (R (R Z5249 u36 36) u100 100) u107 107),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1746,(R Z5790 u107 107),Z1746,Z1746⟩,Z2829,Z4115⟩,⟨⟨(R u84 Z905 84),Z5342,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u102 Z2058 102),Z6158,(R u102 Z2058 102),(R u102 Z2058 102)⟩,(R u57 Z3020 57),Z4447⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22494 ok22494)
