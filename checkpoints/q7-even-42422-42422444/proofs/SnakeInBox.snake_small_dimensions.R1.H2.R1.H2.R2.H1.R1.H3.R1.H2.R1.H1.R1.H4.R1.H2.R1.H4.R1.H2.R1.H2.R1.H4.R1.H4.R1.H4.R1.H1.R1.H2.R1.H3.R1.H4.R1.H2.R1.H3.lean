import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s37013 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490139) (lf 7969714098252183502870) (lf 90117)) (node (lf 12013887651) (lf 9150395794262824747036) (lf 12013887651) (lf 12013887651)) (node (lf 1777873) (lf 8486529193584326639668) (lf 1777873) (lf 1777873)) (node (lf 13355938164155175485482) (lf 1130488178797658132) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 94568470126724) (lf 1144000075715018763) (lf 7674593220167616217120) (lf 94568470126724)) (node (lf 1417261) (lf 1053936877918584872) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 8634112154473037873206) (lf 1728595) (lf 1728595)) (node (lf 2007251) (lf 1130534359092019232) (lf 2007251) (lf 2007251))) (node (node (lf 10256632912558071889926) (lf 981902372551442443) (lf 7969885257028256448574) (lf 10256632912558071889926)) (node (lf 3691307031) (lf 1117012562409111592) (lf 3691307031) (lf 3691307031)) (node (lf 14564384921) (lf 8412679184486756958292) (lf 14564384921) (lf 14564384921)) (node (lf 141304358756543) (lf 7453115184498247565320) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 120409073885339) (lf 7896026202248525037592) (lf 120409073885339) (lf 120409073885339)) (node (lf 175926021586976) (lf 8855419034664868462636) (lf 175926021586976) (lf 175926021586976)) (node (lf 1843297) (lf 8855464099248444571744) (lf 1843297) (lf 1843297)) (node (lf 3244321) (lf 7969714092754625363980) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597587) (lf 3457387) (lf 8191210135125922136086) (lf 1597587)) (node (lf 1026919682631049378) (lf 8855274910680699322396) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 120410282221763) (lf 8043618185729653817398) (lf 120410282221763) (lf 120410282221763)) (node (lf 827437) (lf 1103503964429336596) (lf 827437) (lf 827437))) (node (node (lf 5435957261) (lf 981879282806915083) (lf 7969885240535582031904) (lf 5435957261)) (node (lf 96768634421388) (lf 837769590141796392) (lf 96768634421388) (lf 96768634421388)) (node (lf 48933972254741) (lf 8634031091878768312378) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007221) (lf 1130514568285077542) (lf 2007221) (lf 2007221))) (node (node (lf 18143619768341) (lf 1035953265466703883) (lf 8191264204709729747014) (lf 18143619768341)) (node (lf 450601) (lf 1080992560946429992) (lf 450601) (lf 450601)) (node (lf 1558297154224275482) (lf 9371972926716181774420) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3187075) (lf 8191075019440519381000) (lf 3187075) (lf 3187075))) (node (node (lf 88521223397525) (lf 9150539907251877609496) (lf 88521223397525) (lf 88521223397525)) (node (lf 55531042086981) (lf 9372026947921477763116) (lf 55531042086981) (lf 55531042086981)) (node (lf 9445746396616225063072) (lf 9372026978707803340900) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3244337) (lf 7453340366678639755276) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11074084997) (lf 3424633) (lf 6494019610548032061466) (lf 11074084997)) (node (lf 15436406946) (lf 8265123215508996046876) (lf 15436406946) (lf 15436406946)) (node (lf 121510062301387) (lf 9371864823832450269238) (lf 121510062301387) (lf 121510062301387)) (node (lf 140203907735783) (lf 1130522263792844822) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7748434236364146507923) (lf 837769590141796363) (lf 8191210143922015158310) (lf 7748434236364146507923)) (node (lf 7583703081) (lf 1053944574500093992) (lf 7583703081) (lf 7583703081)) (node (lf 48934106488855) (lf 9371954898024021098554) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114783975) (lf 1130514568956166192) (lf 17114783975) (lf 17114783975))) (node (node (lf 5972893705) (lf 8633778871607937433624) (lf 5972893705) (lf 5972893705)) (node (lf 34638576050203) (lf 8412535047308448284716) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832853197) (lf 9150593984532266614870) (lf 14832853197) (lf 14832853197)) (node (lf 3178765) (lf 6124985642184786214924) (lf 3178765) (lf 3178765))) (node (node (lf 1564833) (lf 9150611964845915668504) (lf 1564833) (lf 1564833)) (node (lf 117111747289221) (lf 7822338320538517733428) (lf 117111747289221) (lf 117111747289221)) (node (lf 6778560549) (lf 1130494775062216712) (lf 6778560549) (lf 6778560549)) (node (lf 3408193) (lf 5903633724897170210836) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9740061028098951421958) (lf 981868287690473483) (lf 7305793443383040573466) (lf 9740061028098951421958)) (node (lf 58827026571307) (lf 8855491083462813499420) (lf 58827026571307) (lf 58827026571307)) (node (lf 6375989323) (lf 8486484158687564480566) (lf 6375989323) (lf 6375989323)) (node (lf 141303419363537) (lf 1130493677161185312) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 117108525703317) (lf 1116994970222805003) (lf 7969885246033140170794) (lf 117108525703317)) (node (lf 12282388627) (lf 1053958868151468072) (lf 12282388627) (lf 12282388627)) (node (lf 48934106603545) (lf 9371927886321861476428) (lf 48934106603545) (lf 48934106603545)) (node (lf 2056379) (lf 1130514570432561222) (lf 2056379) (lf 2056379))) (node (node (lf 972865490711134344) (lf 1143997876691861528) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4228341807) (lf 9371864818334892130348) (lf 4228341807) (lf 4228341807)) (node (lf 69825364451415) (lf 8855446081551400173658) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277079) (lf 8781325796003048243212) (lf 3277079) (lf 3277079))) (node (node (lf 10805813401) (lf 6641602571436743295004) (lf 10805813401) (lf 10805813401)) (node (lf 14027382981) (lf 8634040095779488186420) (lf 14027382981) (lf 14027382981)) (node (lf 16175128805) (lf 1103469879031496716) (lf 16175128805) (lf 16175128805)) (node (lf 3178833) (lf 8781442893991406600212) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 548871) (lf 3342687) (lf 7674593214670058078230) (lf 548871)) (node (lf 55528357437477) (lf 7822239228152575868956) (lf 55528357437477) (lf 55528357437477)) (node (lf 972891882010476680) (lf 9371972909123995729972) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 1126030764498763978) (lf 1103473178103300116) (lf 1126030764498763978) (lf 1126030764498763978))) (node (node (lf 918828892453707908) (lf 102258474024971) (lf 7969786161343779700768) (lf 918828892453707908)) (node (lf 24741897609229) (lf 819754091852234792) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430150867) (lf 8855491097756464660534) (lf 14430150867) (lf 14430150867)) (node (lf 2023635) (lf 1130507971080994852) (lf 2023635) (lf 2023635))) (node (node (lf 10256777044238822162438) (lf 1080981565829988363) (lf 8191327250706466537534) (lf 10256777044238822162438)) (node (lf 100617327796375) (lf 1080987063388209192) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709622493337) (lf 8265123246295321624660) (lf 123709622493337) (lf 123709622493337)) (node (lf 9445881521099734106302) (lf 7010429355525432049672) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 120409073868947) (lf 9150404799263056248856) (lf 120409073868947) (lf 120409073868947)) (node (lf 5033746499) (lf 9150593961442522431532) (lf 5033746499) (lf 5033746499)) (node (lf 53332287299617) (lf 9371981940512506298464) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309861) (lf 7453232280287582666764) (lf 3309861) (lf 3309861)))) (node (node (node (lf 872488965) (lf 3211631) (lf 8781623039076013375510) (lf 872488965)) (node (lf 1368103) (lf 9150503880653881835548) (lf 1368103) (lf 1368103)) (node (lf 119860459299010) (lf 8633913996089433210934) (lf 119860459299010) (lf 119860459299010)) (node (lf 69826572574827) (lf 1130488178931875862) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 3288604689) (lf 819754091852234763) (lf 8781587015776552484896) (lf 3288604689)) (node (lf 7449485359) (lf 981884780365135912) (lf 7449485359) (lf 7449485359)) (node (lf 1531272257522401300) (lf 8634040099078023069754) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 8121147479) (lf 1130534359494672422) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214797335) (lf 1080990361923141643) (lf 8781587036667273412678) (lf 2214797335)) (node (lf 8120623145) (lf 1144046255204073512) (lf 8120623145) (lf 8120623145)) (node (lf 122610379350171) (lf 9150639019429028773972) (lf 122610379350171) (lf 122610379350171)) (node (lf 3252619) (lf 7969741112153366380552) (lf 3252619) (lf 3252619))) (node (node (lf 121506572230805) (lf 9150548914451132366872) (lf 121506572230805) (lf 121506572230805)) (node (lf 14295802051) (lf 8264961099116549947444) (lf 14295802051) (lf 14295802051)) (node (lf 15504023779) (lf 9372063008604333998182) (lf 15504023779) (lf 15504023779)) (node (lf 3506485) (lf 7453376395475658784780) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13221601413) (lf 3219847) (lf 7674611231267590848538) (lf 13221601413)) (node (lf 26940786663461) (lf 9371927859933582409756) (lf 26940786663461) (lf 26940786663461)) (node (lf 121509793849485) (lf 8634031089679745056822) (lf 121509793849485) (lf 121509793849485)) (node (lf 131957436268774) (lf 1130493676758532122) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 46731190542357) (lf 1008906378532012043) (lf 7969930279830390702118) (lf 46731190542357)) (node (lf 16107577516) (lf 954875276826345512) (lf 16107577516) (lf 16107577516)) (node (lf 103367511432038939215151126) (lf 9371972912422530613306) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577781943) (lf 1130511271360757822) (lf 16577781943) (lf 16577781943))) (node (node (lf 119307280507029) (lf 810731499300388888) (lf 119307280507029) (lf 119307280507029)) (node (lf 1414162721943142426) (lf 9150404810258172526636) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101304989) (lf 9150611998930776129622) (lf 15101304989) (lf 15101304989)) (node (lf 3293453) (lf 7231790286609372577804) (lf 3293453) (lf 3293453))) (node (node (lf 1826971) (lf 9150666008041444212760) (lf 1826971) (lf 1826971)) (node (lf 1630279) (lf 8855355988668131672116) (lf 1630279) (lf 1630279)) (node (lf 1099004218327990436) (lf 1103490769484300296) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3195205) (lf 6051252713483388846100) (lf 3195205) (lf 3195205)))) (node (node (node (lf 352267) (lf 85764591550475) (lf 7674737332057157451802) (lf 352267)) (node (lf 90068884478223274941366282) (lf 9372026939125384740892) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449862223) (lf 9371927874227233570870) (lf 7449862223) (lf 7449862223)) (node (lf 17248952497) (lf 1130500274231050272) (lf 17248952497) (lf 17248952497))) (node (node (lf 99516339626117) (lf 1008918473160097803) (lf 7969849220534656024624) (lf 99516339626117)) (node (lf 1482805) (lf 981902372551442472) (lf 1482805) (lf 1482805)) (node (lf 66526963769429) (lf 9150593979034708475980) (lf 66526963769429) (lf 66526963769429)) (node (lf 2105565) (lf 1130517869235929162) (lf 2105565) (lf 2105565))) (node (node (lf 50029725442067) (lf 8264916047727113371672) (lf 50029725442067) (lf 50029725442067)) (node (lf 69823216705591) (lf 8634031084182186917932) (lf 69823216705591) (lf 69823216705591)) (node (lf 12913288357932668993614) (lf 8855464095949909688410) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3162395) (lf 6493947545257412608012) (lf 3162395) (lf 3162395))) (node (node (lf 123156108116120) (lf 8043555121041219354652) (lf 123156108116120) (lf 123156108116120)) (node (lf 14564335815) (lf 8265123228703135580212) (lf 14564335815) (lf 14564335815)) (node (lf 1974503) (lf 1130496974353940492) (lf 1974503) (lf 1974503)) (node (lf 3375445) (lf 7674755343157132083220) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 286739) (lf 3490145) (lf 6494019608349008805910) (lf 286739)) (node (lf 99517413499043) (lf 8633895967397272535068) (lf 99517413499043) (lf 99517413499043)) (node (lf 58829040083011) (lf 8855491096656953032756) (lf 58829040083011) (lf 58829040083011)) (node (lf 925803) (lf 1130500273425743892) (lf 925803) (lf 925803))) (node (node (lf 647185) (lf 126450682626059) (lf 7969849211738563002400) (lf 647185)) (node (lf 97318390292645) (lf 981883680853491752) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698602707) (lf 9372026953419035902006) (lf 14698602707) (lf 14698602707)) (node (lf 2056371) (lf 1130517866685792292) (lf 2056371) (lf 2056371))) (node (node (lf 14429659287) (lf 1053962166686400519) (lf 8781541999571487998020) (lf 14429659287)) (node (lf 1107989974220161190) (lf 1053967664244621352) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16711950553) (lf 9150566961834990714964) (lf 16711950553) (lf 16711950553)) (node (lf 17249067257) (lf 7010438362724686807048) (lf 17249067257) (lf 17249067257))) (node (node (lf 18143888236557) (lf 8633995044390051610648) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235326147) (lf 9150611975841031946284) (lf 15235326147) (lf 15235326147)) (node (lf 1585320401054597152) (lf 9150666047623862812768) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3195179) (lf 7453250294686092181516) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1409392645) (lf 3359091) (lf 7305631313796454940698) (lf 1409392645)) (node (lf 56628540203047) (lf 9150539909450900865052) (lf 56628540203047) (lf 56628540203047)) (node (lf 128657491845314) (lf 7822338321638029361206) (lf 128657491845314) (lf 128657491845314)) (node (lf 69826438324303) (lf 1130494776001740822) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1543675923) (lf 963869282075574283) (lf 7674593222366639472676) (lf 1543675923)) (node (lf 4228243495) (lf 1053942375476805672) (lf 4228243495) (lf 4228243495)) (node (lf 9003002018649834406084) (lf 8486484160886587736122) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523800631) (lf 1130512369530224682) (lf 8523800631) (lf 8523800631))) (node (node (lf 5972893719) (lf 1144042956669141003) (lf 8191291228506517274698) (lf 5972893719)) (node (lf 991285) (lf 8412526040109193527340) (lf 991285) (lf 991285)) (node (lf 120410684874907) (lf 8412697199984778100822) (lf 120410684874907) (lf 120410684874907)) (node (lf 3350935) (lf 7674737322161552801800) (lf 3350935) (lf 3350935))) (node (node (lf 121506840682637) (lf 9371927857734559154200) (lf 121506840682637) (lf 121506840682637)) (node (lf 125908377182403) (lf 8855256909476329340980) (lf 125908377182403) (lf 125908377182403)) (node (lf 15772475619) (lf 9372063014101892137072) (lf 15772475619) (lf 15772475619)) (node (lf 3391803) (lf 7969903243938975268876) (lf 3391803) (lf 3391803)))) (node (node (node (lf 73735) (lf 3408255) (lf 7305703371390492999706) (lf 73735)) (node (lf 26940786663433) (lf 9150593952646429409308) (lf 26940786663433) (lf 26940786663433)) (node (lf 990906280989769868) (lf 8412679167994082541622) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1974385) (lf 1130507970409906202) (lf 1974385) (lf 1974385))) (node (node (lf 86321931657363) (lf 918836583665713163) (lf 7969786166841337839658) (lf 86321931657363)) (node (lf 3959857203) (lf 1035940071326973992) (lf 3959857203) (lf 3959857203)) (node (lf 8191327264458147414166) (lf 8855491099955487916090) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 206716307161176) (lf 1130517868430622782) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 88520954912905) (lf 954846689523728408) (lf 88520954912905) (lf 88520954912905)) (node (lf 102816351084699) (lf 9150422824656682041388) (lf 102816351084699) (lf 102816351084699)) (node (lf 8265136760400524181660) (lf 8855491115348650704982) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3244303) (lf 7969660049559096819724) (lf 3244303) (lf 3244303))) (node (node (lf 999903581619568790) (lf 954848888546983964) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 12027736550504384708614) (lf 8412670159695316156468) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13208400242012121219110) (lf 1130522262853320712) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3227975) (lf 7305631310497920057364) (lf 3227975) (lf 3227975)))) (node (node (node (lf 80999653353768227677749252) (lf 954848888546885643) (lf 7969930273233320935450) (lf 80999653353768227677749252)) (node (lf 129204227498147) (lf 837764092583575592) (lf 129204227498147) (lf 129204227498147)) (node (lf 12396644407632502292496) (lf 8855446061760190873654) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 974931) (lf 1130512368859136032) (lf 974931) (lf 974931))) (node (node (lf 6641530511650192507012) (lf 1144026463994478603) (lf 7969885249331675054128) (lf 6641530511650192507012)) (node (lf 99517816152213) (lf 1053959967663112232) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709622509781) (lf 9371981929517390020684) (lf 123709622509781) (lf 123709622509781)) (node (lf 69826975227967) (lf 1130522267685158992) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 10404368996933625331722) (lf 6715425574329711493144) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 140200551866551) (lf 8043744281021662281772) (lf 140200551866551) (lf 140200551866551)) (node (lf 140202833862871) (lf 9371981937213971415130) (lf 140202833862871) (lf 140202833862871)) (node (lf 3375389) (lf 7453178237092054122508) (lf 3375389) (lf 3375389))) (node (node (lf 2886000675) (lf 6862999529118679597084) (lf 2886000675) (lf 2886000675)) (node (lf 14564253833) (lf 9150566944242804670516) (lf 14564253833) (lf 14564253833)) (node (lf 2040037) (lf 1130512367516958732) (lf 2040037) (lf 2040037)) (node (lf 3490133) (lf 8781623037976501747732) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1204357) (lf 3424615) (lf 8781442895090918227990) (lf 1204357)) (node (lf 125906229502117) (lf 7527109337371195686940) (lf 125906229502117) (lf 125906229502117)) (node (lf 99739700883462732043010058) (lf 9372026952319524274228) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 925797) (lf 1130512368053829652) (lf 925797) (lf 925797))) (node (node (lf 9961593105863934033926) (lf 837764092583575563) (lf 7674728328156437577760) (lf 9961593105863934033926)) (node (lf 792728653582860428) (lf 1053941275965161512) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698569875) (lf 8633995063081749282874) (lf 14698569875) (lf 14698569875)) (node (lf 9224480056518695862450) (lf 1130500274633703462) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 118209782145171) (lf 1026943867054456843) (lf 8781587035567761784900) (lf 118209782145171)) (node (lf 9076653868811560468630) (lf 1053968763756265512) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9150593986187843240088) (lf 9150593983432754987092) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 17249018081) (lf 7969687068957837836296) (lf 17249018081) (lf 17249018081))) (node (node (lf 1279039888305635348) (lf 8265096191712208519192) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 14161633475) (lf 8855491092258906521644) (lf 14161633475) (lf 14161633475)) (node (lf 8302034753247350751392) (lf 8855491123045232099428) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3326251) (lf 7969786150348663422988) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630683653) (lf 3539315) (lf 8191075029336124031002) (lf 4630683653)) (node (lf 88859811120685952419553286) (lf 8634040082585348653084) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 42336231399437) (lf 8486421108292781178934) (lf 42336231399437) (lf 42336231399437)) (node (lf 110621361578709332567638062) (lf 1130512368188047382) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10403094675) (lf 1053941275965161483) (lf 7969849213937586257956) (lf 10403094675)) (node (lf 3288719401) (lf 963872580610506792) (lf 3288719401) (lf 3288719401)) (node (lf 9003002018649834291348) (lf 8412724206189379584058) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 17114800375) (lf 1130525563669954602) (lf 17114800375) (lf 17114800375))) (node (node (lf 5972893717) (lf 6346382606463792283672) (lf 8781623070961850581072) (lf 5972893717)) (node (lf 991257) (lf 9371756731943835041836) (lf 991257) (lf 991257)) (node (lf 9224362949183415074970) (lf 9371927891819419615318) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211529) (lf 5534689831825006821388) (lf 3211529) (lf 3211529))) (node (node (lf 990878240020267148) (lf 9150593950447406153752) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15369674949) (lf 8412553066105004310580) (lf 15369674949) (lf 15369674949)) (node (lf 15772442787) (lf 1130485978969063432) (lf 15772442787) (lf 15772442787)) (node (lf 3522875) (lf 8191291194421656813580) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1122313) (lf 702645106632753163) (lf 8191147086930162090010) (lf 1122313)) (node (lf 2751766537) (lf 8855464061865049227292) (lf 2751766537) (lf 2751766537)) (node (lf 5436465223) (lf 9150548930943806783542) (lf 5436465223) (lf 5436465223)) (node (lf 7583965233) (lf 1130517866014703642) (lf 7583965233) (lf 7583965233))) (node (node (lf 117108525670547) (lf 1026922976333217803) (lf 8191210146121038413866) (lf 117108525670547)) (node (lf 12148170915) (lf 1144026463994478632) (lf 12148170915) (lf 12148170915)) (node (lf 9076798001593970114710) (lf 9372062984415078187066) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410315284696) (lf 1130534361105285182) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 720660063086346376) (lf 1035911484024356888) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1126002723126591642) (lf 8412634126500250615852) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 69825498701915) (lf 9372026971011221946454) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178773) (lf 6272568601973985820684) (lf 3178773) (lf 3178773))) (node (node (lf 53328528777233) (lf 1053928081825529884) (lf 53328528777233) (lf 53328528777233)) (node (lf 15503777987) (lf 8043744285419708792884) (lf 15503777987) (lf 15503777987)) (node (lf 16577781927) (lf 1103463281961631756) (lf 16577781927) (lf 16577781927)) (node (lf 3162443) (lf 8781370836397368541204) (lf 3162443) (lf 3162443)))) (node (node (node (lf 95118293049477) (lf 1026906483658555403) (lf 8781623041275036631066) (lf 95118293049477)) (node (lf 128654404575394) (lf 981879282806915112) (lf 128654404575394) (lf 128654404575394)) (node (lf 16174948557) (lf 8634103147273783115830) (lf 16174948557) (lf 16174948557)) (node (lf 1666396739890462770) (lf 1103500666699710496) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 7822230220957683957892) (lf 1026937269984591883) (lf 8781587024572645507120) (lf 7822230220957683957892)) (node (lf 134152566636692) (lf 1008926169741606952) (lf 134152566636692) (lf 134152566636692)) (node (lf 15101272279) (lf 9150666036628746534988) (lf 15101272279) (lf 15101272279)) (node (lf 1720444884563509310) (lf 1130534362850115672) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 12550643867) (lf 8633886957998994522136) (lf 12550643867) (lf 12550643867)) (node (lf 516145) (lf 8855401020266358947884) (lf 516145) (lf 516145)) (node (lf 14967070935) (lf 9150666044325327929434) (lf 14967070935) (lf 14967070935)) (node (lf 3490077) (lf 8781343810401557757964) (lf 3490077) (lf 3490077))) (node (node (lf 15235063971) (lf 8264952078723155656732) (lf 15235063971) (lf 15235063971)) (node (lf 14027366537) (lf 8634085131775761973300) (lf 14027366537) (lf 14027366537)) (node (lf 7449960523) (lf 1103503963892465676) (lf 7449960523) (lf 7449960523)) (node (lf 3490135) (lf 7010483406417541988374) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 155653) (lf 3539291) (lf 8191075027137100775446) (lf 155653)) (node (lf 15235113123) (lf 9371756723147742019612) (lf 15235113123) (lf 15235113123)) (node (lf 14564335753) (lf 8634103146174271488052) (lf 14564335753) (lf 14564335753)) (node (lf 131407411962059) (lf 1103469879568367636) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 112160656171140) (lf 94560953106443) (lf 7969741125347505913888) (lf 112160656171140)) (node (lf 26941055131685) (lf 1080958476085461032) (lf 26941055131685) (lf 26941055131685)) (node (lf 5839167571) (lf 8855473083357955145782) (lf 5839167571) (lf 5839167571)) (node (lf 2007219) (lf 1130494776941264932) (lf 2007219) (lf 2007219))) (node (node (lf 10256777027746147745798) (lf 1008923970718318603) (lf 8191246185913173721150) (lf 10256777027746147745798)) (node (lf 7986405415) (lf 1026943867054456872) (lf 7986405415) (lf 7986405415)) (node (lf 136903762043033) (lf 8634040113371674230868) (lf 136903762043033) (lf 136903762043033)) (node (lf 140204310388927) (lf 7969624018563054534664) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 12550627475) (lf 8412535036313332006936) (lf 12550627475) (lf 12550627475)) (node (lf 1597507) (lf 9150566939844758159404) (lf 1597507) (lf 1597507)) (node (lf 53332690018385) (lf 9150612004428334268512) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277089) (lf 8191075021639542636556) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597603) (lf 3506539) (lf 8781505945485701529622) (lf 1597603)) (node (lf 1026915284114751620) (lf 9150422815860589019164) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 129206375243971) (lf 8264979114614571089974) (lf 129206375243971) (lf 129206375243971)) (node (lf 630829) (lf 1130525562193559572) (lf 630829) (lf 630829))) (node (node (lf 2214731785) (lf 1008900880973791243) (lf 7674755349754201849888) (lf 2214731785)) (node (lf 3288719403) (lf 918834384642424872) (lf 3288719403) (lf 3288719403)) (node (lf 1531272257522516036) (lf 9150539925943575281722) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2023543) (lf 1103496269055787046) (lf 2023543) (lf 2023543))) (node (node (lf 13745439023113) (lf 1053967664244621323) (lf 8781560015069509140550) (lf 13745439023113)) (node (lf 450585) (lf 1117021358502264872) (lf 450585) (lf 450585)) (node (lf 1558297154224209946) (lf 8634112170965712289876) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3195139) (lf 7674584199774221926408) (lf 3195139) (lf 3195139))) (node (node (lf 88521223397517) (lf 8043744270026546003992) (lf 88521223397517) (lf 88521223397517)) (node (lf 11953868503918561476612) (lf 9372062976718496792620) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 6913040483) (lf 9372063007504822370404) (lf 6913040483) (lf 6913040483)) (node (lf 3375413) (lf 7969849200743446724620) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221568645) (lf 3449251) (lf 7010528444612839030810) (lf 13221568645)) (node (lf 126456052375714) (lf 8412697168098940895260) (lf 126456052375714) (lf 126456052375714)) (node (lf 114912724082829) (lf 7896161326730020814902) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203773485287) (lf 1130525562327777302) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1220629) (lf 918834384642424843) (lf 8781505954281794551846) (lf 1220629)) (node (lf 91882494582086001678942224) (lf 1080966172666970152) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 52232641372183) (lf 8634103149472806371386) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114783959) (lf 1130517867491098672) (lf 17114783959) (lf 17114783959))) (node (node (lf 84628054144109948558278664) (lf 8855139800492854706200) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1414164371814629418) (lf 8486322023603420708908) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14832853149) (lf 9371954913417183887446) (lf 14832853149) (lf 14832853149)) (node (lf 3195149) (lf 6272559594774731063308) (lf 3195149) (lf 3195149))) (node (node (lf 1826977) (lf 8855491081263790243864) (lf 1826977) (lf 1826977)) (node (lf 125907840311429) (lf 7896125296833490157620) (lf 125907840311429) (lf 125907840311429)) (node (lf 1603336999258325028) (lf 1130496974085505032) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3506497) (lf 7010438369321756573716) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10201669764) (lf 1008889885857349643) (lf 7674728324857902694426) (lf 10201669764)) (node (lf 58827831877675) (lf 9150638988642703196188) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731147) (lf 8634058111277509328950) (lf 7449731147) (lf 7449731147)) (node (lf 141303419363505) (lf 1103473178908606496) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 99516071190661) (lf 1144016568389681163) (lf 8781541985277836836906) (lf 99516071190661)) (node (lf 12550824099) (lf 1080980466318344232) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769431) (lf 8412724216084984234060) (lf 66526963769431) (lf 66526963769431)) (node (lf 2105595) (lf 1130517868967493702) (lf 2105595) (lf 2105595))) (node (node (lf 972865490711117960) (lf 6641602569237720039448) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 8523341883) (lf 7896161321232462676012) (lf 8523341883) (lf 8523341883)) (node (lf 69825364451407) (lf 9150593986731289870426) (lf 69825364451407) (lf 69825364451407)) (node (lf 3293463) (lf 5903651734897633214476) (lf 3293463) (lf 3293463))) (node (node (lf 15100813469) (lf 7527046286976412385308) (lf 15100813469) (lf 15100813469)) (node (lf 14564253893) (lf 8855401024664405458996) (lf 14564253893) (lf 14564253893)) (node (lf 16711999717) (lf 1130491476795719692) (lf 16711999717) (lf 16711999717)) (node (lf 3211601) (lf 7969849205141493235732) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 155659) (lf 3375457) (lf 7969741119849947774998) (lf 155659)) (node (lf 55528894308389) (lf 8043600157037493141532) (lf 55528894308389) (lf 55528894308389)) (node (lf 1663051) (lf 8634112153373526245428) (lf 1663051) (lf 1663051)) (node (lf 1126030764498763946) (lf 1130494775867523092) (lf 1126030764498763946) (lf 1126030764498763946))) (node (node (lf 139275) (lf 119852807553035) (lf 8191147090228696973344) (lf 139275)) (node (lf 3020251173) (lf 918833285130780712) (lf 3020251173) (lf 3020251173)) (node (lf 14698586323) (lf 9150639002936354357302) (lf 14698586323) (lf 14698586323)) (node (lf 2023603) (lf 1130511269615927332) (lf 2023603) (lf 2023603))) (node (node (lf 100615582834835) (lf 1144031961552699403) (lf 8781623061066245931070) (lf 100615582834835)) (node (lf 105015642742935) (lf 1117015860944044072) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711885013) (lf 8412697198885266473044) (lf 16711885013) (lf 16711885013)) (node (lf 9445881521099733975230) (lf 7674512142180183867400) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 981886983818403986) (lf 9371765728147973521432) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 13356277955) (lf 9371954890327439704108) (lf 13356277955) (lf 13356277955)) (node (lf 1585320401457315920) (lf 8855491120846208843872) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3227943) (lf 8191102043237306908684) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1409359877) (lf 3285391) (lf 6272613645666841002010) (lf 1409359877)) (node (lf 30239321546787) (lf 9371864809538799108124) (lf 30239321546787) (lf 30239321546787)) (node (lf 128656552321218) (lf 8855274924974350483510) (lf 128656552321218) (lf 128656552321218)) (node (lf 69826572574823) (lf 1103469879702585366) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5436088337) (lf 837768490630152203) (lf 8191327234213792120864) (lf 5436088337)) (node (lf 3154468903) (lf 1008906378532012072) (lf 3154468903) (lf 3154468903)) (node (lf 119311307530389) (lf 9150548933142830039098) (lf 119311307530389) (lf 119311307530389)) (node (lf 8121147447) (lf 1130500274902138922) (lf 8121147447) (lf 8121147447))) (node (node (lf 48930482233367) (lf 1117019159478976523) (lf 8781623065464292442182) (lf 48930482233367)) (node (lf 8120623129) (lf 1144050653250650152) (lf 8120623129) (lf 8120623129)) (node (lf 121510733439179) (lf 9371999948313946046548) (lf 121510733439179) (lf 121510733439179)) (node (lf 3285391) (lf 7674638242969750470664) (lf 3285391) (lf 3285391))) (node (node (lf 121506572230797) (lf 9371909843336049639448) (lf 121506572230797) (lf 121506572230797)) (node (lf 15369543875) (lf 8412535051706494795828) (lf 15369543875) (lf 15369543875)) (node (lf 15772459235) (lf 9150666053121420951658) (lf 15772459235) (lf 15772459235)) (node (lf 3178809) (lf 7674737324360576057356) (lf 3178809) (lf 3178809)))) (node (node (node (lf 11074183301) (lf 3416479) (lf 7969759136447480545306) (lf 11074183301)) (node (lf 2751782949) (lf 8412724189696705167388) (lf 2751782949) (lf 2751782949)) (node (lf 114912724033677) (lf 8855392018564662329398) (lf 114912724033677) (lf 114912724033677)) (node (lf 139654084813034) (lf 1130494776270176282) (lf 139654084813034) (lf 139654084813034))) (node (node (lf 46732801155093) (lf 1026920777309929483) (lf 8191327237512327004198) (lf 46732801155093)) (node (lf 1966257) (lf 981896874993221672) (lf 1966257) (lf 1966257)) (node (lf 122610110881991) (lf 8634112156672061128762) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577650871) (lf 1130512370872401982) (lf 16577650871) (lf 16577650871))) (node (node (lf 88520954929289) (lf 819738698689347608) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015911276715) (lf 9371765739143089799212) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832804045) (lf 9371972927815693402198) (lf 14832804045) (lf 14832804045)) (node (lf 3326221) (lf 7305577262904345001996) (lf 3326221) (lf 3326221))) (node (node (lf 1564823) (lf 9372062965723380514840) (lf 1564823) (lf 1564823)) (node (lf 56630687883331) (lf 9150503893848021368884) (lf 56630687883331) (lf 56630687883331)) (node (lf 1892455) (lf 1130512367248523272) (lf 1892455) (lf 1892455)) (node (lf 3227973) (lf 6125039689778361270292) (lf 3227973) (lf 3227973)))) (node (node (node (lf 614411) (lf 810733698323546123) (lf 7969885237237047148570) (lf 614411)) (node (lf 90068884532267570048622602) (lf 9372062967922403770396) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1712209) (lf 8412724203990356328502) (lf 1712209) (lf 1712209)) (node (lf 16174948529) (lf 1103486373048336416) (lf 16174948529) (lf 16174948529))) (node (node (lf 117108525670533) (lf 1026932871938015243) (lf 8191210149419573297200) (lf 117108525670533)) (node (lf 3557187605) (lf 1008923970718318632) (lf 3557187605) (lf 3557187605)) (node (lf 53332287332377) (lf 8634103159368411021388) (lf 53332287332377) (lf 53332287332377)) (node (lf 2007261) (lf 1130522267282505802) (lf 2007261) (lf 2007261))) (node (node (lf 50031738724379) (lf 8412490000317058220056) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823216705583) (lf 8855392013067104190508) (lf 69823216705583) (lf 69823216705583)) (node (lf 12913288357382577635406) (lf 9150612001129799385178) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3195163) (lf 7010456379322219577356) (lf 3195163) (lf 3195163))) (node (node (lf 1335331) (lf 8633850931400998748188) (lf 1335331) (lf 1335331)) (node (lf 1712327) (lf 8412697181293080428596) (lf 1712327) (lf 1712327)) (node (lf 2040039) (lf 1130500272888872972) (lf 2040039) (lf 2040039)) (node (lf 3391829) (lf 7969930269934786052116) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 548883) (lf 3514795) (lf 7453277321781414592534) (lf 548883)) (node (lf 125905692565667) (lf 8855256896282189807644) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979623499) (lf 9150639001836842729524) (lf 58829979623499) (lf 58829979623499)) (node (lf 876645) (lf 1103486372243030036) (lf 876645) (lf 876645))) (node (node (lf 385035) (lf 136347495235595) (lf 8191210140623480274976) (lf 385035)) (node (lf 97318390292621) (lf 1008905279020367912) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430134467) (lf 9372062982216054931510) (lf 14430134467) (lf 14430134467)) (node (lf 1859795) (lf 1130525563267301412) (lf 1859795) (lf 1859795))) (node (node (lf 118209782161559) (lf 1053962166686400523) (lf 7969903274725300846660) (lf 118209782161559)) (node (lf 1107989974220161174) (lf 1080989262411497512) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101272217) (lf 8412724220483030745172) (lf 15101272217) (lf 15101272217)) (node (lf 17249067249) (lf 7674521149379438624776) (lf 17249067249) (lf 17249067249))) (node (node (lf 15944730714125) (lf 9150503878454858579992) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624729795) (lf 9371972904725949218860) (lf 13624729795) (lf 13624729795)) (node (lf 123710025179345) (lf 9372026976508780085344) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244331) (lf 7969759128750899150860) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483134469) (lf 3391859) (lf 7453205266386399789082) (lf 2483134469)) (node (lf 88858040197222780681601030) (lf 8043744272225569259548) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1679437) (lf 7896125297933001785398) (lf 1679437) (lf 1679437)) (node (lf 69826438324271) (lf 1130496975025029142) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1812111379) (lf 981883680853491723) (lf 7969741127546529169444) (lf 1812111379)) (node (lf 7449468967) (lf 1080963973643681832) (lf 7449468967) (lf 7449468967)) (node (lf 9003002018649834406036) (lf 8634058113476532584506) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986798679) (lf 1130514568553513002) (lf 7986798679) (lf 7986798679))) (node (node (lf 18143619751945) (lf 1144046255204073483) (lf 8781587038866296668234) (lf 18143619751945)) (node (lf 8120606761) (lf 8633886968994110799916) (lf 8120606761) (lf 8120606761)) (node (lf 9224371956933029675210) (lf 8634058128869695373398) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3449251) (lf 7969930263337716285448) (lf 3449251) (lf 3449251))) (node (node (lf 720662262378037388) (lf 8412724187497681911832) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14295867589) (lf 9150404814656219037748) (lf 14295867589) (lf 14295867589)) (node (lf 15504007363) (lf 1130480481410842632) (lf 15504007363) (lf 15504007363)) (node (lf 3440955) (lf 8191264172823892541452) (lf 3440955) (lf 3440955)))) (node (node (node (lf 188423) (lf 3441023) (lf 7453277323980437848090) (lf 188423)) (node (lf 2751782921) (lf 9371954881531346681884) (lf 2751782921) (lf 2751782921)) (node (lf 990904631520952460) (lf 8486466144289054965814) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7584211025) (lf 1130511268944838682) (lf 7584211025) (lf 7584211025))) (node (node (lf 99516071190675) (lf 954865381221548043) (lf 7453340383171314171946) (lf 99516071190675)) (node (lf 3959873587) (lf 1053954470104891432) (lf 3959873587) (lf 3959873587)) (node (lf 9076798002144061571222) (lf 9150639005135377612858) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17249018103) (lf 1130522266477199422) (lf 17249018103) (lf 17249018103))) (node (node (lf 119307817394325) (lf 963853888912687128) (lf 119307817394325) (lf 119307817394325)) (node (lf 1126004372998078634) (lf 7896125292435443646508) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1826911) (lf 9150639020528540401750) (lf 1826911) (lf 1826911)) (node (lf 3260687) (lf 8191020978444014092300) (lf 3260687) (lf 3260687))) (node (node (lf 1318945) (lf 963856087935942684) (lf 1318945) (lf 1318945)) (node (lf 12027736550504854511622) (lf 8634031088580233429044) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15504007335) (lf 1103503963624030216) (lf 15504007335) (lf 15504007335)) (node (lf 3260743) (lf 7674566191972782178324) (lf 3260743) (lf 3260743)))) (node (node (node (lf 81000833945388945089052676) (lf 963856087935844363) (lf 8191291202118238208026) (lf 81000833945388945089052676)) (node (lf 129205167038635) (lf 918828887084204072) (lf 129205167038635) (lf 129205167038635)) (node (lf 12396716465226540220432) (lf 9150593966940080570422) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 974899) (lf 1130514567882424352) (lf 974899) (lf 974899))) (node (node (lf 7822122132367603810436) (lf 963886874261880843) (lf 8191246178216592326704) (lf 7822122132367603810436)) (node (lf 134152566751396) (lf 1080981565829988392) (lf 134152566751396) (lf 134152566751396)) (node (lf 14564384981) (lf 8855491109851092566092) (lf 14564384981) (lf 14564384981)) (node (lf 69826438225983) (lf 1130525566220091472) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10404369013426366930954) (lf 7896017195049270280216) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 17114325179) (lf 8265105209906579554348) (lf 17114325179) (lf 17114325179)) (node (lf 15101321431) (lf 8855491117547673960538) (lf 15101321431) (lf 15101321431)) (node (lf 3391773) (lf 7674539165976971395084) (lf 3391773) (lf 3391773))) (node (node (lf 11208532131) (lf 7822230220953321111580) (lf 11208532131) (lf 11208532131)) (node (lf 1630345) (lf 9371927873127721943092) (lf 1630345) (lf 1630345)) (node (lf 2040049) (lf 1130514566540247052) (lf 2040049) (lf 2040049)) (node (lf 3539285) (lf 8781650059574266019860) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1335429) (lf 3457383) (lf 7231979443291280621590) (lf 1335429)) (node (lf 125905692565637) (lf 8043618171436002656284) (lf 125905692565637) (lf 125905692565637)) (node (lf 99740291179273090748661770) (lf 9372062981116543303732) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 925773) (lf 1130514567077117972) (lf 925773) (lf 925773))) (node (node (lf 1140957193) (lf 918828887084204043) (lf 7969876233336327274528) (lf 1140957193)) (node (lf 96768634470564) (lf 1080962874132037672) (lf 96768634470564) (lf 96768634470564)) (node (lf 8043744303020015894674) (lf 9150503897146556252218) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2040053) (lf 1130507971215212582) (lf 2040053) (lf 2040053))) (node (node (lf 14429905047) (lf 1053965465221333003) (lf 8191327254005001420868) (lf 14429905047)) (node (lf 450613) (lf 1080990361923141672) (lf 450613) (lf 450613)) (node (lf 1794139) (lf 8634103163766457532500) (lf 1794139) (lf 1794139)) (node (lf 17248952545) (lf 7010483398720960593928) (lf 17248952545) (lf 17248952545))) (node (node (lf 1279039888305635340) (lf 8412670144302153367576) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 15235375299) (lf 9150638997438796218412) (lf 15235375299) (lf 15235375299)) (node (lf 9445746397716005191840) (lf 9150639028225121796196) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3375405) (lf 8191147079233580695564) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4630814725) (lf 3252619) (lf 7453223280784909303834) (lf 4630814725)) (node (lf 88859811120685952352403462) (lf 8855401011470265925660) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436448837) (lf 8633995060882726027318) (lf 5436448837) (lf 5436448837)) (node (lf 110621361578709332299202606) (lf 1130514567211335702) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 12013707411) (lf 1080962874132037639) (lf 7674638259462424887334) (lf 12013707411)) (node (lf 3288703017) (lf 1008908577555300392) (lf 3288703017) (lf 3288703017)) (node (lf 1761367) (lf 8634085135074296856634) (lf 1761367) (lf 1761367)) (node (lf 16712130791) (lf 1130534359763107882) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214797321) (lf 6715317487938654404632) (lf 8781650092559614853200) (lf 2214797321)) (node (lf 8120508441) (lf 7527091331768779194412) (lf 8120508441) (lf 8120508441)) (node (lf 9224371956382669815962) (lf 8412724221582542372950) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227913) (lf 5682263784414951669772) (lf 3227913) (lf 3227913))) (node (node (lf 990879889489035404) (lf 9371954879332323426328) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 14295801989) (lf 8633913994989921583156) (lf 14295801989) (lf 14295801989)) (node (lf 8634112179769926238370) (lf 1130488177992351752) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3277119) (lf 8781587004781436207116) (lf 3277119) (lf 3277119)))) (node (node (node (lf 79790579942186610048679940) (lf 83565568262155) (lf 7453340374375221149722) (lf 79790579942186610048679940)) (node (lf 3288670217) (lf 9150611967044938924060) (lf 3288670217) (lf 3288670217)) (node (lf 6376005711) (lf 9371909859828724056118) (lf 6376005711) (lf 6376005711)) (node (lf 17248952559) (lf 1130522264061280282) (lf 17248952559) (lf 17248952559))) (node (node (lf 117110136283283) (lf 1053944574500093959) (lf 8781505956480817807402) (lf 117110136283283)) (node (lf 12148170899) (lf 963886874261880872) (lf 12148170899) (lf 12148170899)) (node (lf 1777753) (lf 9150539935839179931724) (lf 1777753) (lf 1777753)) (node (lf 2089211) (lf 1130512371275055172) (lf 2089211) (lf 2089211))) (node (node (lf 7969714099905612644488) (lf 1053925882802274328) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 9224227823600260169882) (lf 8633995055385167888428) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332690001999) (lf 9372062999808240975958) (lf 53332690001999) (lf 53332690001999)) (node (lf 3162391) (lf 7010438364923710062604) (lf 3162391) (lf 3162391))) (node (node (lf 6509830173) (lf 1080949679992406044) (lf 6509830173) (lf 6509830173)) (node (lf 15503909063) (lf 8265105214304626065460) (lf 15503909063) (lf 15503909063)) (node (lf 15503777959) (lf 1130484879725854732) (lf 15503777959) (lf 15503777959)) (node (lf 3195211) (lf 7969741118750436147220) (lf 3195211) (lf 3195211)))) (node (node (node (lf 112710479093893) (lf 1053928081825431563) (lf 8781650062872800903194) (lf 112710479093893)) (node (lf 128655344107691) (lf 1008900880973791272) (lf 128655344107691) (lf 128655344107691)) (node (lf 132506252353741) (lf 8855464076158700388406) (lf 132506252353741) (lf 132506252353741)) (node (lf 2023669) (lf 1130522264463933472) (lf 2023669) (lf 2023669))) (node (node (lf 7822230220957885309060) (lf 1053958868151468043) (lf 8191327243009885143088) (lf 7822230220957885309060)) (node (lf 1499191) (lf 1026940568519524392) (lf 1499191) (lf 1499191)) (node (lf 136904298930391) (lf 9372062994310682837068) (lf 136904298930391) (lf 136904298930391)) (node (lf 141304358953199) (lf 1130534363252768862) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 14698127515) (lf 8855247886883911794712) (lf 14698127515) (lf 14698127515)) (node (lf 516129) (lf 9150548925446248644652) (lf 516129) (lf 516129)) (node (lf 17114587355) (lf 9372026973210245202010) (lf 17114587355) (lf 17114587355)) (node (lf 3522845) (lf 7231844329804901122060) (lf 3522845) (lf 3522845))) (node (node (lf 11476983971) (lf 8412526031313100505116) (lf 11476983971) (lf 11476983971)) (node (lf 1777861) (lf 8855446060660679245876) (lf 1777861) (lf 1777861)) (node (lf 7449960491) (lf 1130525561656688652) (lf 7449960491) (lf 7449960491)) (node (lf 3359067) (lf 7231844335302459260950) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 286725) (lf 3277151) (lf 8781370837496880168982) (lf 286725)) (node (lf 8338730055520019054755) (lf 6863008536317934354460) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1712265) (lf 8855464075059188760628) (lf 1712265) (lf 1712265)) (node (lf 131407411765419) (lf 1130491477332590612) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 112161729912964) (lf 98959536488459) (lf 7010528447911373914144) (lf 112161729912964)) (node (lf 26941055131661) (lf 1116987273641295912) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107603027) (lf 9150620988537844842550) (lf 6107603027) (lf 6107603027)) (node (lf 2056439) (lf 1130496975964553252) (lf 2056439) (lf 2056439))) (node (node (lf 84023517546404981246148614) (lf 1026938369496236043) (lf 7969930293024530235454) (lf 84023517546404981246148614)) (node (lf 34638307581975) (lf 1035951066443415592) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101272277) (lf 8855401042256591503444) (lf 15101272277) (lf 15101272277)) (node (lf 140203773386943) (lf 5534689829625983565832) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 14698111123) (lf 8633895965198249279512) (lf 14698111123) (lf 14698111123)) (node (lf 4765294659) (lf 8634085127377715462188) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018337) (lf 9371972933313251541088) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326241) (lf 8781370831999322030092) (lf 3326241) (lf 3326241)))) (node (node (node (lf 106663500726404) (lf 3539307) (lf 7674755344256643710998) (lf 106663500726404)) (node (lf 1026919682161262724) (lf 9371783744745506291740) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 129207314784459) (lf 8412553067204515938358) (lf 129207314784459) (lf 129207314784459)) (node (lf 1957999) (lf 1103512760522489876) (lf 1957999) (lf 1957999))) (node (node (lf 3288473609) (lf 1080958476085461003) (lf 8781559994178788212768) (lf 3288473609)) (node (lf 3288719399) (lf 954863182198259752) (lf 3288719399) (lf 3288719399)) (node (lf 1531272257522515988) (lf 8043744288718243676218) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 8523817079) (lf 1130517866820010022) (lf 8523817079) (lf 8523817079))) (node (node (lf 1677910037) (lf 1080989262411497483) (lf 7969930297422576746566) (lf 1677910037)) (node (lf 991287) (lf 1144042956669141032) (lf 991287) (lf 991287)) (node (lf 1558295504352788506) (lf 8855473099850629562452) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3219847) (lf 7969732104954111623176) (lf 3219847) (lf 3219847))) (node (node (lf 121506840682651) (lf 8265105198911463276568) (lf 121506840682651) (lf 121506840682651)) (node (lf 11953940561512599404548) (lf 6863008549512073887796) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7181475939) (lf 8855491124144743727206) (lf 7181475939) (lf 7181475939)) (node (lf 3391797) (lf 8191210129628363997196) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10000375941) (lf 3506553) (lf 7305676349792728727578) (lf 10000375941)) (node (lf 15436529831) (lf 8486484144393913319452) (lf 15436529831) (lf 15436529831)) (node (lf 121509793849541) (lf 8265096208204882935862) (lf 121509793849541) (lf 121509793849541)) (node (lf 1144046262788374758) (lf 1130534358420930582) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 46732801122323) (lf 963870381587218443) (lf 7674728331454972461094) (lf 46732801122323)) (node (lf 1450156) (lf 1116994970222805032) (lf 1450156) (lf 1450156)) (node (lf 65427317907479) (lf 8855464078357723643962) (lf 65427317907479) (lf 65427317907479)) (node (lf 17114783927) (lf 1130525564072607792) (lf 17114783927) (lf 17114783927))) (node (node (lf 88520954929301) (lf 9150287705672744402968) (lf 88520954929301) (lf 88520954929301)) (node (lf 1414164371814629402) (lf 8633895976193365557292) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101305045) (lf 8634103164865969160278) (lf 15101305045) (lf 15101305045)) (node (lf 3244301) (lf 6493920523659648335884) (lf 3244301) (lf 3244301))) (node (node (lf 1269911) (lf 9150638986443679940632) (lf 1269911) (lf 1269911)) (node (lf 125908377182341) (lf 8412634130898297126964) (lf 125908377182341) (lf 125908377182341)) (node (lf 125909316706469) (lf 1130500272620437512) (lf 125909316706469) (lf 125909316706469)) (node (lf 3522881) (lf 7674521155976508391444) (lf 3522881) (lf 3522881)))) (node (node (node (lf 106507) (lf 1080947480969019403) (lf 8781532969282489057306) (lf 106507)) (node (lf 58827831894059) (lf 9371999917527620468764) (lf 58827831894059) (lf 58827831894059)) (node (lf 6375989319) (lf 8855419040162426601526) (lf 6375989319) (lf 6375989319)) (node (lf 132507191877809) (lf 1130494776672829472) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 117108257235077) (lf 954875276826345483) (lf 7969930282029413957674) (lf 117108257235077)) (node (lf 12550824083) (lf 1117009263874179112) (lf 12550824083) (lf 12550824083)) (node (lf 53332287348761) (lf 8634085144969901506636) (lf 53332287348761) (lf 53332287348761)) (node (lf 2056413) (lf 1130525565549002822) (lf 2056413) (lf 2056413))) (node (node (lf 1269787) (lf 7527046284777389129752) (lf 1269787) (lf 1269787)) (node (lf 4228309039) (lf 8265096202707324796972) (lf 4228309039) (lf 4228309039)) (node (lf 12913153249393756520526) (lf 9371954915616207143002) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3326231) (lf 6125012663782550487052) (lf 3326231) (lf 3326231))) (node (node (lf 15100813465) (lf 7822194192156302082076) (lf 15100813465) (lf 15100813465)) (node (lf 1630405) (lf 9150548929844295155764) (lf 1630405) (lf 1630405)) (node (lf 1892581) (lf 1130493675819008012) (lf 1892581) (lf 1892581)) (node (lf 3244369) (lf 8781505944386189901844) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 286731) (lf 3408225) (lf 8191102048734865047574) (lf 286731)) (node (lf 88253503491431971867082756) (lf 8412535038512355262492) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 50033081294923) (lf 8855473082258443518004) (lf 50033081294923) (lf 50033081294923)) (node (lf 1126030764498567338) (lf 1130496974890811412) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 139271) (lf 123151745089547) (lf 8781442900588476366880) (lf 139271)) (node (lf 26941055082509) (lf 954862082686615592) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916739) (lf 9371999931821271629878) (lf 14295916739) (lf 14295916739)) (node (lf 2056419) (lf 1130512369127571492) (lf 2056419) (lf 2056419))) (node (node (lf 118207768879251) (lf 1008926169741606923) (lf 8781650082664010203198) (lf 118207768879251)) (node (lf 135802505322663) (lf 1144037459110920232) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564368537) (lf 8634058127770183745620) (lf 14564368537) (lf 14564368537)) (node (lf 9445881521099197104318) (lf 7969660047360073564168) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1286173) (lf 8633913979596758794264) (lf 1286173) (lf 1286173)) (node (lf 13624713411) (lf 8634103141776224976940) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401457315872) (lf 9150639026026098540640) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3260711) (lf 7010528436916257636364) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483101701) (lf 3309935) (lf 6493974574551758274586) (lf 2483101701)) (node (lf 56628003282983) (lf 8412670146501176623132) (lf 56628003282983) (lf 56628003282983)) (node (lf 128657491853515) (lf 9150422830154240180278) (lf 128657491853515) (lf 128657491853515)) (node (lf 69826438324327) (lf 1130491477466808342) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 5436219409) (lf 918833285130780683) (lf 8781623044573571514400) (lf 5436219409)) (node (lf 4228243499) (lf 1026920777309929512) (lf 4228243499) (lf 4228243499)) (node (lf 119311307415701) (lf 9371909862027747311674) (lf 119311307415701) (lf 119311307415701)) (node (lf 8523800679) (lf 1130507971483648042) (lf 8523800679) (lf 8523800679))) (node (node (lf 1677910025) (lf 1080992560946429963) (lf 8781650087062056714310) (lf 1677910025)) (node (lf 434217) (lf 7527082324569524437036) (lf 434217) (lf 434217)) (node (lf 121510733373595) (lf 9150666041026793046100) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293443) (lf 7969786148149640167432) (lf 3293443) (lf 3293443))) (node (node (lf 88521223348365) (lf 8265123213309972791320) (lf 88521223348365) (lf 88521223348365)) (node (lf 117111747289283) (lf 8486322028001467220020) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369789635) (lf 9372026982006338224234) (lf 15369789635) (lf 15369789635)) (node (lf 3277113) (lf 8191246158425383026700) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13221666949) (lf 3359103) (lf 8191120065332397817882) (lf 13221666949)) (node (lf 22542605918217) (lf 8634085118581622439964) (lf 22542605918217) (lf 22542605918217)) (node (lf 990906280989769924) (lf 9150539923744552026166) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 139654084813030) (lf 1130496975293464602) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 46732801187861) (lf 1080963973643681803) (lf 8781623047872106397734) (lf 46732801187861)) (node (lf 16107577516) (lf 1008918473160097832) (lf 16107577516) (lf 16107577516)) (node (lf 122609976631495) (lf 8855473085556978401338) (lf 122609976631495) (lf 122609976631495)) (node (lf 9372063017957162926262) (lf 1130514569895690302) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 119307817394327) (lf 837753097467265048) (lf 119307817394327) (lf 119307817394327)) (node (lf 105015911276699) (lf 7527109346167288709164) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832803997) (lf 9150621006130030886998) (lf 14832803997) (lf 14832803997)) (node (lf 3162383) (lf 7453151215494289850380) (lf 3162383) (lf 3162383))) (node (node (lf 1826967) (lf 774704900767809564) (lf 1826967) (lf 1826967)) (node (lf 12027664488512300269574) (lf 7896161325630509187124) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 61029808136231) (lf 1130514566271811592) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162439) (lf 6493974571253223391252) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1155085) (lf 819740897712504843) (lf 8781541976481743814682) (lf 1155085)) (node (lf 90068884532267569981440010) (lf 810742494416699432) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 62128917192781) (lf 8486511180285328752694) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419117745) (lf 1130507970812559392) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 117110136348821) (lf 1053954470104891403) (lf 8781505959779352690736) (lf 117110136348821)) (node (lf 3557072917) (lf 1026938369496236072) (lf 3557072917) (lf 3557072917)) (node (lf 66526426865689) (lf 8855464088253328293964) (lf 66526426865689) (lf 66526426865689)) (node (lf 140754267570396) (lf 1130525565817438282) (lf 140754267570396) (lf 140754267570396))) (node (node (lf 50031738707987) (lf 8855211858086892765208) (lf 50031738707987) (lf 50031738707987)) (node (lf 11732696719070832541742) (lf 9150539918246993887276) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 123710025195735) (lf 9371972930014716657754) (lf 123710025195735) (lf 123710025195735)) (node (lf 3244315) (lf 7231817308207136849932) (lf 3244315) (lf 3244315))) (node (node (lf 2617548835) (lf 9150359765465805717532) (lf 2617548835) (lf 2617548835)) (node (lf 14027382921) (lf 8634058110177997701172) (lf 14027382921) (lf 14027382921)) (node (lf 16712081637) (lf 1130507969470382092) (lf 16712081637) (lf 16712081637)) (node (lf 3424597) (lf 8191291198819703324692) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 548899) (lf 3539297) (lf 7674638250666331865110) (lf 548899)) (node (lf 125906229436579) (lf 9150404801462079504412) (lf 125906229436579) (lf 125906229436579)) (node (lf 58829979639883) (lf 9371999930721760002100) (lf 58829979639883) (lf 58829979639883)) (node (lf 876621) (lf 1130507970007253012) (lf 876621) (lf 876621))) (node (node (lf 647179) (lf 139646432772107) (lf 8781505950983259668512) (lf 647179)) (node (lf 95119232770189) (lf 1026919677798285352) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430134419) (lf 8043699252721969889338) (lf 14430134419) (lf 14430134419)) (node (lf 1859763) (lf 1130534359360454692) (lf 1859763) (lf 1859763))) (node (node (lf 12282159251) (lf 1080983764853276683) (lf 7969930296323065118788) (lf 12282159251)) (node (lf 1107986125593821334) (lf 1117018059967332392) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 136904298930329) (lf 8634085149367948017748) (lf 136904298930329) (lf 136904298930329)) (node (lf 17249067233) (lf 7969669054559328321544) (lf 17249067233) (lf 17249067233))) (node (node (lf 18143888187405) (lf 9371864807339775852568) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161600707) (lf 8634112148975479734316) (lf 14161600707) (lf 14161600707)) (node (lf 123709622460577) (lf 9372063005305799114848) (lf 123709622460577) (lf 123709622460577)) (node (lf 3260715) (lf 8191120057635816423436) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4630618117) (lf 3424627) (lf 7674566195271317061658) (lf 4630618117)) (node (lf 88859811084653856798556166) (lf 8265105201110486532124) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388921925) (lf 8043699250522946633782) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826438291535) (lf 1130500273559961622) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1812127763) (lf 1008905279020367883) (lf 7969759141945038684196) (lf 1812127763)) (node (lf 7449600047) (lf 1116992771199516712) (lf 7449600047) (lf 7449600047)) (node (lf 9002984002601856041108) (lf 8855419042361449857082) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986798647) (lf 1130517867088445482) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214797333) (lf 1144050653250650123) (lf 8781623067663315697738) (lf 2214797333)) (node (lf 335897) (lf 8855247897879028072492) (lf 335897) (lf 335897)) (node (lf 9224371956933029675162) (lf 8855419057754612645974) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3383707) (lf 8191327221019652587528) (lf 3383707) (lf 3383707))) (node (node (lf 990879889489084564) (lf 8634085116382599184408) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15369609413) (lf 9371765743541136310324) (lf 15369609413) (lf 15369609413)) (node (lf 15504007331) (lf 1103463281693196296) (lf 15504007331) (lf 15504007331)) (node (lf 3473723) (lf 8781559983183671934988) (lf 3473723) (lf 3473723)))) (node (node (node (lf 319495) (lf 3506559) (lf 7674638252865355120666) (lf 319495)) (node (lf 3288670245) (lf 8486529180390187106332) (lf 3288670245) (lf 3288670245)) (node (lf 990906280989720716) (lf 8634040096878999814198) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 7584210993) (lf 1130512368456482842) (lf 7584210993) (lf 7584210993))) (node (node (lf 117108257235091) (lf 963872580610506763) (lf 7674701312056231444522) (lf 117108257235091)) (node (lf 12282405043) (lf 1080976068271767592) (lf 12282405043) (lf 12282405043)) (node (lf 9076770979996205891734) (lf 9371999934020294885434) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141303956299993) (lf 1103503967247908926) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 119307280490633) (lf 1008889885857480728) (lf 119307280490633) (lf 119307280490633)) (node (lf 1126004372998078618) (lf 8043699245025388494892) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332690034775) (lf 9371999949413457674326) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293455) (lf 8781316788803793485836) (lf 3293455) (lf 3293455))) (node (node (lf 2214830105) (lf 1008892084880736284) (lf 2214830105) (lf 2214830105)) (node (lf 98531217821735768159698950) (lf 8855392017465150701620) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911047) (lf 1130525561388253192) (lf 16040911047) (lf 16040911047)) (node (lf 3293511) (lf 7969714097152671875092) (lf 3293511) (lf 3293511)))) (node (node (node (lf 81000834017446539126980612) (lf 981870486713761803) (lf 8781587012478017601562) (lf 81000834017446539126980612)) (node (lf 129205167022243) (lf 954857684640038952) (lf 129205167022243) (lf 129205167022243)) (node (lf 12396716473473078771728) (lf 9371954895824997842998) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 811091) (lf 1103496268653133856) (lf 811091) (lf 811091))) (node (node (lf 7822230220957885309074) (lf 981901273039798283) (lf 8781541988576371720240) (lf 7822230220957885309074)) (node (lf 134152566751380) (lf 1117010363385823272) (lf 134152566751380) (lf 134152566751380)) (node (lf 136903762043093) (lf 9150639015030982262860) (lf 136903762043093) (lf 136903762043093)) (node (lf 1720444884563640414) (lf 1130534362313244752) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10404369013426299748362) (lf 8043591147639215128600) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 17114325175) (lf 8412679162496524402732) (lf 17114325175) (lf 17114325175)) (node (lf 17114603743) (lf 9150639022727563657306) (lf 17114603743) (lf 17114603743)) (node (lf 3440925) (lf 7969687071156861091852) (lf 3440925) (lf 3440925))) (node (node (lf 11476967587) (lf 7896017197248293535772) (lf 11476967587) (lf 11476967587)) (node (lf 14564335813) (lf 8412724202890844700724) (lf 14564335813) (lf 14564335813)) (node (lf 136355549855972) (lf 1103496267310956556) (lf 136355549855972) (lf 136355549855972)) (node (lf 3359063) (lf 6272613643467817746454) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1597573) (lf 3391851) (lf 7305766419586253045782) (lf 1597573)) (node (lf 125906229436549) (lf 8412553052910864777244) (lf 125906229436549) (lf 125906229436549)) (node (lf 99740291233317385855918090) (lf 7527109351664846848054) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 925741) (lf 1103496267847827476) (lf 925741) (lf 925741))) (node (node (lf 2214731789) (lf 963864884028997643) (lf 8191237162221244547104) (lf 2214731789)) (node (lf 96768634470540) (lf 1116991671687872552) (lf 96768634470540) (lf 96768634470540)) (node (lf 1744981) (lf 9371864826031473524794) (lf 1744981) (lf 1744981)) (node (lf 2007269) (lf 1130511269750145062) (lf 2007269) (lf 2007269))) (node (node (lf 963870386017198226) (lf 1080987063388209163) (lf 8781623064364780814404) (lf 963870386017198226)) (node (lf 3691421721) (lf 1117019159478976552) (lf 3691421721) (lf 3691421721)) (node (lf 52232909840411) (lf 8855464092651374805076) (lf 52232909840411) (lf 52232909840411)) (node (lf 1157564758855909600) (lf 7674566185375712411656) (lf 1157564758855909600) (lf 1157564758855909600))) (node (node (lf 1279038238836817932) (lf 8634031073187070640152) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8338874188302428700867) (lf 9371999926323713490988) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9445746397716005126304) (lf 9371999957110039068772) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3506477) (lf 8781442889593360089100) (lf 3506477) (lf 3506477)))) (node (node (node (lf 9463472261) (lf 3375481) (lf 7453232287984164061210) (lf 9463472261)) (node (lf 127005875298467) (lf 9150548916650155622428) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388872717) (lf 8855355989767643299894) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192090855) (lf 1103496267982045206) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 14161191059) (lf 1080962874132037643) (lf 7969786164642314584102) (lf 14161191059)) (node (lf 62125695672361) (lf 1026922976333217832) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232775721031) (lf 8855446063959214129210) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712130775) (lf 1130507971886301232) (lf 16712130775) (lf 16712130775))) (node (node (lf 48930482233353) (lf 8264843990133075312664) (lf 8781650096957661364312) (lf 48930482233353)) (node (lf 11511308763640348606488) (lf 7822239236948668891180) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 15101305051) (lf 8634085150467459645526) (lf 15101305051) (lf 15101305051)) (node (lf 3260681) (lf 5903624713299868942348) (lf 3260681) (lf 3260681))) (node (node (lf 1319067) (lf 8634103130781108699160) (lf 1319067) (lf 1319067)) (node (lf 15369543813) (lf 8855274923874838855732) (lf 15369543813) (lf 15369543813)) (node (lf 1876069) (lf 1130491476527284232) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 8781623033578455236620) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9739988966106397196292) (lf 819738698689216523) (lf 7674701303260138422298) (lf 9739988966106397196292)) (node (lf 1400875) (lf 9371972895929856196636) (lf 1400875) (lf 1400875)) (node (lf 7449747535) (lf 8265123229802647207990) (lf 7449747535) (lf 7449747535)) (node (lf 16175194321) (lf 1130525562596212762) (lf 16175194321) (lf 16175194321))) (node (node (lf 86321931657349) (lf 1053944574500093963) (lf 7305793452179133595690) (lf 86321931657349)) (node (lf 12550856883) (lf 1008922871206674472) (lf 12550856883) (lf 12550856883)) (node (lf 53332287348821) (lf 9150548943038434689100) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056427) (lf 1130517868833275972) (lf 2056427) (lf 2056427))) (node (node (lf 972865490711134356) (lf 1080947480969150488) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1564735) (lf 8855355984270085161004) (lf 1564735) (lf 1564735)) (node (lf 69825498701911) (lf 8412724223781565628506) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211543) (lf 7453160222693544607756) (lf 3211543) (lf 3211543))) (node (node (lf 6509830169) (lf 1116978477548240924) (lf 6509830169) (lf 6509830169)) (node (lf 127008023044291) (lf 8412679166894570913844) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407143297191) (lf 1130485979237498892) (lf 131407143297191) (lf 131407143297191)) (node (lf 3244363) (lf 7010528441314304147476) (lf 3244363) (lf 3244363)))) (node (node (node (lf 112711552835717) (lf 1080949679992307723) (lf 8191093047033168429088) (lf 112711552835717)) (node (lf 1053944578930204834) (lf 1026915279751708712) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 16175079633) (lf 9150611981338590085174) (lf 16175079633) (lf 16175079633)) (node (lf 2056437) (lf 1103503965234642976) (lf 2056437) (lf 2056437))) (node (node (lf 1237015) (lf 1080980466318344203) (lf 8781623053369664536624) (lf 1237015)) (node (lf 4228309031) (lf 1053962166686400552) (lf 4228309031) (lf 4228309031)) (node (lf 123709622509721) (lf 8043744303011894837332) (lf 123709622509721) (lf 123709622509721)) (node (lf 141304358887647) (lf 5460866824533992112136) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 102814874558611) (lf 9150395792063801491480) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228259873) (lf 9371909854331165917228) (lf 4228259873) (lf 4228259873)) (node (lf 17114587351) (lf 9372063002007264231514) (lf 17114587351) (lf 17114587351)) (node (lf 3178785) (lf 7453205258689818394636) (lf 3178785) (lf 3178785))) (node (node (lf 12013854883) (lf 8633886960198017777692) (lf 12013854883) (lf 12013854883)) (node (lf 14564237449) (lf 9150593965840568942644) (lf 14564237449) (lf 14564237449)) (node (lf 7181262891) (lf 1130534357749841932) (lf 7181262891) (lf 7181262891)) (node (lf 3391835) (lf 7305631311597431685142) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 548869) (lf 3318163) (lf 7010510428015306260502) (lf 548869)) (node (lf 1351717) (lf 7527091322972686172188) (lf 1351717) (lf 1351717)) (node (lf 1777801) (lf 9150611980239078457396) (lf 1777801) (lf 1777801)) (node (lf 129207851638955) (lf 1130493676355878932) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 112161730035853) (lf 100059182333963) (lf 7305703374689027883040) (lf 112161730035853)) (node (lf 3288703019) (lf 1144008871808172072) (lf 3288703019) (lf 3288703019)) (node (lf 6107619411) (lf 9371981917422762115126) (lf 6107619411) (lf 6107619411)) (node (lf 2023651) (lf 1130500274499485732) (lf 2023651) (lf 2023651))) (node (node (lf 10256777044238889312262) (lf 1053959967663112203) (lf 8191291221909447508030) (lf 10256777044238889312262)) (node (lf 105015642841255) (lf 1053965465221333032) (lf 105015642841255) (lf 105015642841255)) (node (lf 136904298930389) (lf 9150548947436481200212) (lf 136904298930389) (lf 136904298930389)) (node (lf 9445881521099734106334) (lf 5903624711100845686792) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 14698373275) (lf 8855256894083166552088) (lf 14698373275) (lf 14698373275)) (node (lf 5033730115) (lf 8855446056262632734764) (lf 5033730115) (lf 5033730115)) (node (lf 53332689952801) (lf 8634112177562782056544) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227941) (lf 7969732107153134878732) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1089541) (lf 3162479) (lf 7969903249436533407766) (lf 1089541)) (node (lf 1026919682631049348) (lf 8633995046589074866204) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 129207314768067) (lf 8486340043499488362550) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129856929895) (lf 1130534358286712852) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 5435957257) (lf 1144008871808172043) (lf 8191291205416773091360) (lf 5435957257)) (node (lf 4228259887) (lf 963870381587218472) (lf 4228259887) (lf 4228259887)) (node (lf 1531270608053633044) (lf 8265105217603160948794) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8121147495) (lf 1130525563401519142) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143619768329) (lf 1144039658134208523) (lf 8191291226307494019142) (lf 18143619768329)) (node (lf 3691323417) (lf 1117024657037197352) (lf 3691323417) (lf 3691323417)) (node (lf 12765570287405265141786) (lf 8855491114249139077204) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3227907) (lf 7674593206973476683784) (lf 3227907) (lf 3227907))) (node (node (lf 86322065875085) (lf 8412679151501408124952) (lf 86322065875085) (lf 86322065875085)) (node (lf 13758931139) (lf 8043600170231632674868) (lf 13758931139) (lf 13758931139)) (node (lf 7181492323) (lf 9150666050922397696102) (lf 7181492323) (lf 7181492323)) (node (lf 3424565) (lf 8191237151226128269324) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074117765) (lf 3187075) (lf 7453250302382673575962) (lf 11074117765)) (node (lf 126456052375714) (lf 8634058096983858167836) (lf 126456052375714) (lf 126456052375714)) (node (lf 112713566560397) (lf 8412670160794827784246) (lf 112713566560397) (lf 112713566560397)) (node (lf 1144046262788374758) (lf 1130491477735243802) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 29139004497941) (lf 981884780365135883) (lf 7674737338654227218470) (lf 29139004497941)) (node (lf 16107577516) (lf 1144016568389681192) (lf 16107577516) (lf 16107577516)) (node (lf 103367511432038939215151174) (lf 9150611983537613340730) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577781975) (lf 1130534360165761072) (lf 16577781975) (lf 16577781975))) (node (node (lf 84122774184073) (lf 774702701744554008) (lf 84122774184073) (lf 84122774184073)) (node (lf 1414164371814563866) (lf 8855256905078282829868) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15101305037) (lf 8855464093750886432854) (lf 15101305037) (lf 15101305037)) (node (lf 3260685) (lf 7010429357724455305228) (lf 3260685) (lf 3260685))) (node (node (lf 1564827) (lf 9371999915328597213208) (lf 1564827) (lf 1564827)) (node (lf 8412670172895966150788) (lf 8633995059783214399540) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369543845) (lf 1130507969201946632) (lf 15369543845) (lf 15369543845)) (node (lf 3547567) (lf 7969669061156398088212) (lf 3547567) (lf 3547567)))) (node (node (node (lf 221195) (lf 1143997876691730443) (lf 7453376403172240179226) (lf 221195)) (node (lf 90067113590792198824411146) (lf 9150666010240467468316) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731143) (lf 9150566945342316298294) (lf 7449731143) (lf 7449731143)) (node (lf 17248952529) (lf 1130496975696117792) (lf 17248952529) (lf 17248952529))) (node (node (lf 117110136316053) (lf 981896874993221643) (lf 7453340386469849055280) (lf 117110136316053)) (node (lf 6863008549520194945170) (lf 1144030862041055272) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 66526426882073) (lf 8855446073854818779212) (lf 66526426882073) (lf 66526426882073)) (node (lf 2105589) (lf 1130534361642156102) (lf 2105589) (lf 2105589))) (node (node (lf 32437539397651) (lf 7822194189957278826520) (lf 32437539397651) (lf 32437539397651)) (node (lf 8523341879) (lf 8412670155297269645356) (lf 8523341879) (lf 8523341879)) (node (lf 12913288357932669026382) (lf 8634103167064992415834) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3408153) (lf 6272586616372495335436) (lf 3408153) (lf 3408153))) (node (node (lf 123705863938201) (lf 7895981168451274506268) (lf 123705863938201) (lf 123705863938201)) (node (lf 13356277897) (lf 9371909858729212428340) (lf 13356277897) (lf 13356277897)) (node (lf 16712081639) (lf 1130494775330652172) (lf 16712081639) (lf 16712081639)) (node (lf 3342673) (lf 7969885233938512265236) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 548875) (lf 3440993) (lf 8781397859094644441110) (lf 548875)) (node (lf 88255274378863047984037892) (lf 8486322014807327686684) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 50032947060803) (lf 9150620987438333214772) (lf 50032947060803) (lf 50032947060803)) (node (lf 1126029114627145898) (lf 1103478675661520916) (lf 1126029114627145898) (lf 1126029114627145898))) (node (node (lf 385041) (lf 125351036780555) (lf 7674701306558673305632) (lf 385041)) (node (lf 11068262641749675245580) (lf 963869282075574312) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14295916691) (lf 9150666024534118629430) (lf 14295916691) (lf 14295916691)) (node (lf 2056403) (lf 1130514568150859812) (lf 2056403) (lf 2056403))) (node (node (lf 12282175639) (lf 1026940568519524363) (lf 7674737355146901635140) (lf 12282175639)) (node (lf 855784546461073558) (lf 1035953265466703912) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 136903762026649) (lf 8855419056655101018196) (lf 136903762026649) (lf 136903762026649)) (node (lf 9408965512754617893054) (lf 5903633718300100444168) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 18143888236565) (lf 9371783742546483036184) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161584323) (lf 8855464070661142249516) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401457250336) (lf 9371999954911015813216) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3309863) (lf 7305676342096147333132) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630585349) (lf 3482023) (lf 7010483408616565243930) (lf 4630585349)) (node (lf 56628540153895) (lf 8634031075386093895708) (lf 56628540153895) (lf 56628540153895)) (node (lf 1053962173263995074) (lf 9371783759039157452854) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 61030076833871) (lf 1130493676490096662) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1204243) (lf 954862082686615563) (lf 8781650066171335786528) (lf 1204243)) (node (lf 7449468971) (lf 1035927976698888232) (lf 7449468971) (lf 7449468971)) (node (lf 121510330671253) (lf 8265123232001670463546) (lf 121510330671253) (lf 121510330671253)) (node (lf 8523800663) (lf 1130511270018580522) (lf 8523800663) (lf 8523800663))) (node (node (lf 48929945346057) (lf 1117021358502264843) (lf 7969930299621600002122) (lf 48929945346057)) (node (lf 434201) (lf 7822230229749414133804) (lf 434201) (lf 434201)) (node (lf 122610245066955) (lf 9372062998708729348180) (lf 122610245066955) (lf 122610245066955)) (node (lf 3318163) (lf 7969849198544423469064) (lf 3318163) (lf 3318163))) (node (node (lf 121506840682645) (lf 8634058094784834912280) (lf 121506840682645) (lf 121506840682645)) (node (lf 125907840311491) (lf 8633895980591412068404) (lf 125907840311491) (lf 125907840311491)) (node (lf 15369789603) (lf 9372063010803357253738) (lf 15369789603) (lf 15369789603)) (node (lf 3359035) (lf 8781541968785162420236) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221798021) (lf 3383707) (lf 8781415875692177211418) (lf 13221798021)) (node (lf 3288670247) (lf 8855446047466539712540) (lf 3288670247) (lf 3288670247)) (node (lf 936861435992506508) (lf 8265105215404137693238) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 139654017663206) (lf 1130500273828397082) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 83417800140907063963435012) (lf 1144014369366392843) (lf 7305703380186586021930) (lf 83417800140907063963435012)) (node (lf 1466419) (lf 1026932871938015272) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571270) (lf 9371981919621785370682) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2039929) (lf 1103496270666399806) (lf 2039929) (lf 2039929))) (node (node (lf 119307280507017) (lf 918817891967893528) (lf 119307280507017) (lf 119307280507017)) (node (lf 105015911211163) (lf 8043618180232095678508) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832738461) (lf 9371981935014948159574) (lf 14832738461) (lf 14832738461)) (node (lf 3211535) (lf 7674512144379207122956) (lf 3211535) (lf 3211535))) (node (node (lf 1827007) (lf 819740897712603164) (lf 1827007) (lf 1827007)) (node (lf 12027736546106338197510) (lf 8265096207105371308084) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13208400242012121219142) (lf 1130517864806744072) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3211591) (lf 7010483405318030360596) (lf 3211591) (lf 3211591)))) (node (node (node (lf 42334217805837) (lf 837755296490422283) (lf 7674755346455666966554) (lf 42334217805837)) (node (lf 102815948431523) (lf 819749693805658152) (lf 102815948431523) (lf 102815948431523)) (node (lf 62127843418129) (lf 8634085132875273601078) (lf 62127843418129) (lf 62127843418129)) (node (lf 1153054011731607728) (lf 1130511269347491872) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 117110136283269) (lf 1080976068271767563) (lf 7674737344151785357360) (lf 117110136283269)) (node (lf 1387137825643986964) (lf 1035945568885194792) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526963769369) (lf 9150611993433217990732) (lf 66526963769369) (lf 66526963769369)) (node (lf 2089087) (lf 1130534361910591562) (lf 2089087) (lf 2089087))) (node (node (lf 10404224881745549475850) (lf 9150359763266782461976) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 12819325111) (lf 9371900847131911159852) (lf 12819325111) (lf 12819325111)) (node (lf 140202833862875) (lf 8634112174264247173210) (lf 140202833862875) (lf 140202833862875)) (node (lf 3277083) (lf 7305604284502109274124) (lf 3277083) (lf 3277083))) (node (node (lf 2885984291) (lf 6715425576528734748700) (lf 2885984291) (lf 2885984291)) (node (lf 1777863) (lf 8855419039062914973748) (lf 1777863) (lf 1777863)) (node (lf 1974501) (lf 1130511268005314572) (lf 1974501) (lf 1974501)) (node (lf 3473749) (lf 8191327227616722354196) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391845) (lf 7969786155846221561878) (lf 77978150488493595035746308)) (node (lf 99517413499013) (lf 9371765730346996776988) (lf 99517413499013) (lf 99517413499013)) (node (lf 58829979607107) (lf 9150666023434607001652) (lf 58829979607107) (lf 58829979607107)) (node (lf 876589) (lf 1130511268542185492) (lf 876589) (lf 876589))) (node (node (lf 647215) (lf 819749693805658123) (lf 7453367399271520305184) (lf 647215)) (node (lf 97318390243469) (lf 1035926877187244072) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569923) (lf 8486421110491804434490) (lf 14698569923) (lf 14698569923)) (node (lf 1728691) (lf 1130496976098770982) (lf 1728691) (lf 1728691))) (node (node (lf 14429642899) (lf 1144034160575987723) (lf 8191291225207982391364) (lf 14429642899)) (node (lf 1107989974220062870) (lf 1144039658134208552) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16711884953) (lf 8855446078252865290324) (lf 16711884953) (lf 16711884953)) (node (lf 17249018097) (lf 8191029983444245594120) (lf 17249018097) (lf 17249018097))) (node (node (lf 10477894764999764770828) (lf 7896161310237346398232) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 15235342531) (lf 9150620983040286703660) (lf 15235342531) (lf 15235342531)) (node (lf 9445746397716005191888) (lf 8855473108646722584676) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3309867) (lf 7305703363693911605260) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483200005) (lf 3506547) (lf 7969714100451206758426) (lf 2483200005)) (node (lf 88859811120682653817520134) (lf 8412679153700431380508) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535388921869) (lf 8412634131997808754742) (lf 44535388921869) (lf 44535388921869)) (node (lf 110620845065368920025317422) (lf 1130507970141470742) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10134659219) (lf 1026919677798285323) (lf 7969786163542802956324) (lf 10134659219)) (node (lf 1450033) (lf 1144014369366392872) (lf 1450033) (lf 1450033)) (node (lf 9003002017000365523092) (lf 9371927876426256826426) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986667575) (lf 1130522265135022122) (lf 7986667575) (lf 7986667575))) (node (node (lf 1677893641) (lf 702645107438092312) (lf 8191327260602071187536) (lf 1677893641)) (node (lf 991273) (lf 9150395803058917769260) (lf 991273) (lf 991273)) (node (lf 9224371956933029609626) (lf 9150566962934502342742) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178761) (lf 8781623031379431981064) (lf 3178761) (lf 3178761))) (node (node (lf 990879889489084556) (lf 8855446045267516456984) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 13758931077) (lf 8264979113515059462196) (lf 13758931077) (lf 13758931077)) (node (lf 15772442819) (lf 1103464381204840456) (lf 15772442819) (lf 15772442819)) (node (lf 3506491) (lf 7969930265536739541004) (lf 3506491) (lf 3506491)))) (node (node (node (lf 581639) (lf 3539327) (lf 7969786158045244817434) (lf 581639)) (node (lf 26940786647049) (lf 8634103132980131954716) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436465227) (lf 8855401025763917086774) (lf 5436465227) (lf 5436465227)) (node (lf 62129856716849) (lf 1130514567479771162) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 99516339626131) (lf 981886979388424203) (lf 7969849217236121141290) (lf 99516339626131)) (node (lf 12550840499) (lf 1117004865827602472) (lf 12550840499) (lf 12550840499)) (node (lf 9076798002144061472918) (lf 9150666026733141884986) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17249018073) (lf 1130525565012131902) (lf 17249018073) (lf 17249018073))) (node (node (lf 119307817394313) (lf 1026904284635398168) (lf 119307817394313) (lf 119307817394313)) (node (lf 1126004372998013082) (lf 8265060173910305767468) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 53332690034767) (lf 9150666042126304673878) (lf 53332690034767) (lf 53332690034767)) (node (lf 3326223) (lf 5682272791614206427148) (lf 3326223) (lf 3326223))) (node (node (lf 53328528777241) (lf 1026906483658653724) (lf 53328528777241) (lf 53328528777241)) (node (lf 14430036163) (lf 9150539922645040398388) (lf 14430036163) (lf 14430036163)) (node (lf 16040911015) (lf 1130534357481406472) (lf 16040911015) (lf 16040911015)) (node (lf 3342663) (lf 8191075026037589147668) (lf 3342663) (lf 3342663)))) (node (node (node (lf 81000834017453136196747268) (lf 1008892084880637963) (lf 8191327230915257237530) (lf 81000834017453136196747268)) (node (lf 102266125508770) (lf 963864884028997672) (lf 102266125508770) (lf 102266125508770)) (node (lf 15101206733) (lf 8486529194683838267446) (lf 15101206733) (lf 15101206733)) (node (lf 679987) (lf 1130517866417356832) (lf 679987) (lf 679987))) (node (node (lf 7822230218758660702340) (lf 1008922871206674443) (lf 7969930285327948841008) (lf 7822230218758660702340)) (node (lf 1098977826827436180) (lf 1144031961552699432) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 119311441764505) (lf 9371999943915899535436) (lf 119311441764505) (lf 119311441764505)) (node (lf 1720444884563640382) (lf 1103503968992739416) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10537361555) (lf 8412526029114077249560) (lf 10537361555) (lf 10537361555)) (node (lf 139650796044470) (lf 8634040091381441675308) (lf 139650796044470) (lf 139650796044470)) (node (lf 140202699612375) (lf 9371999951612480929882) (lf 140202699612375) (lf 140202699612375)) (node (lf 3473693) (lf 8191048000041778364428) (lf 3473693) (lf 3473693))) (node (node (lf 12013838499) (lf 8043591149838238384156) (lf 12013838499) (lf 12013838499)) (node (lf 1712325) (lf 8486511179185817124916) (lf 1712325) (lf 1712325)) (node (lf 7449960547) (lf 1130517865075179532) (lf 7449960547) (lf 7449960547)) (node (lf 3424599) (lf 6493974572352735019030) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1335443) (lf 3441003) (lf 7969849206241004863510) (lf 1335443)) (node (lf 810742502000967812) (lf 8633913981795782049820) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 99740291233317385788735498) (lf 7896044233139708969014) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 827469) (lf 1130517865612050452) (lf 827469) (lf 827469))) (node (node (lf 3288473613) (lf 981879282806915079) (lf 8781532972581023940640) (lf 3288473613)) (node (lf 95119165653132) (lf 1144013269854748712) (lf 95119165653132) (lf 95119165653132)) (node (lf 46734814781461) (lf 8412670162993851039802) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007253) (lf 1130512369261789222) (lf 2007253) (lf 2007253))) (node (node (lf 1253401) (lf 1144037459110920203) (lf 7674755370644922777670) (lf 1253401)) (node (lf 8120623157) (lf 1144040757645852712) (lf 8120623157) (lf 8120623157)) (node (lf 1558297154224275530) (lf 9150611997831264501844) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162371) (lf 7969714090555602108424) (lf 3162371) (lf 3162371))) (node (node (lf 1279039888305586188) (lf 8855392002071987912728) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1613893) (lf 9150666019036560490540) (lf 1613893) (lf 1613893)) (node (lf 9445746397715736690848) (lf 9150666049822886068324) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3178801) (lf 7305766414088694906892) (lf 3178801) (lf 3178801)))) (node (node (node (lf 10000343173) (lf 3408249) (lf 7969741122048971030554) (lf 10000343173)) (node (lf 12215181474) (lf 9371909845535072895004) (lf 12215181474) (lf 12215181474)) (node (lf 114912724082885) (lf 9150503894947532996662) (lf 114912724082885) (lf 114912724082885)) (node (lf 140203907735787) (lf 1130517865746268182) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14161207443) (lf 1144013269854748683) (lf 7969849215037097885734) (lf 14161207443)) (node (lf 7583703085) (lf 1035930175722176552) (lf 7583703085) (lf 7583703085)) (node (lf 52232775720983) (lf 9150593969139103825978) (lf 52232775720983) (lf 52232775720983)) (node (lf 16712130743) (lf 1130512369932877872) (lf 16712130743) (lf 16712130743))) (node (node (lf 5972959257) (lf 8412417942723020161048) (lf 5972959257) (lf 5972959257)) (node (lf 1531963) (lf 8043600165833586163756) (lf 1531963) (lf 1531963)) (node (lf 14832853205) (lf 8855446079352376918102) (lf 14832853205) (lf 14832853205)) (node (lf 3293449) (lf 6051198665889813790732) (lf 3293449) (lf 3293449))) (node (node (lf 1319063) (lf 8855464059666025971736) (lf 1319063) (lf 1319063)) (node (lf 125908377247941) (lf 9150422829054728552500) (lf 125908377247941) (lf 125908377247941)) (node (lf 6778806341) (lf 1130493675550572552) (lf 6778806341) (lf 6778806341)) (node (lf 3375425) (lf 8781650055176219508748) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9740061023700435124228) (lf 954846689523597323) (lf 7969849208440028119066) (lf 9740061023700435124228)) (node (lf 32438747504683) (lf 9371981903129110954012) (lf 32438747504683) (lf 32438747504683)) (node (lf 5302214727) (lf 8412697182392592056374) (lf 5302214727) (lf 5302214727)) (node (lf 16175194289) (lf 1130534358689366042) (lf 16175194289) (lf 16175194289))) (node (node (lf 99516339658901) (lf 1080966172666970123) (lf 7674737340853250474026) (lf 99516339658901)) (node (lf 12282388643) (lf 1026937269984591912) (lf 12282388643) (lf 12282388643)) (node (lf 66526426882133) (lf 9150566957436944203852) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056411) (lf 1130534361507938372) (lf 2056411) (lf 2056411))) (node (node (lf 972861642219094152) (lf 1116976278524985368) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4228341815) (lf 9150503889449974857772) (lf 4228341815) (lf 4228341815)) (node (lf 52232909938767) (lf 8634085152666482901082) (lf 52232909938767) (lf 52232909938767)) (node (lf 3227927) (lf 8191029985643268849676) (lf 3227927) (lf 3227927))) (node (node (lf 10625756950164750401552) (lf 1144000075715117084) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 126458200121538) (lf 8486466143189543338036) (lf 126458200121538) (lf 126458200121538)) (node (lf 9076870067985174806694) (lf 1130488178260787212) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260747) (lf 7010555462912068419604) (lf 3260747) (lf 3260747)))) (node (node (node (lf 112711552966797) (lf 1116978477548142603) (lf 7010510433512864399392) (lf 112711552966797)) (node (lf 128655344099490) (lf 1035922479140667432) (lf 128655344099490) (lf 128655344099490)) (node (lf 131956429430988) (lf 9371972910223507357750) (lf 131956429430988) (lf 131956429430988)) (node (lf 2007267) (lf 1130525562998865952) (lf 2007267) (lf 2007267))) (node (node (lf 47832447000599) (lf 1144030862041055243) (lf 7969876249829001691198) (lf 47832447000599)) (node (lf 4228309015) (lf 1080983764853276712) (lf 4228309015) (lf 4228309015)) (node (lf 16711885015) (lf 8265105231896812109908) (lf 16711885015) (lf 16711885015)) (node (lf 141304358887615) (lf 5682227753418909384712) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 120407060603027) (lf 6863008534118911098904) (lf 120407060603027) (lf 120407060603027)) (node (lf 401441) (lf 8634058105779951190060) (lf 401441) (lf 401441)) (node (lf 1144037465621479638) (lf 8634103170363527299168) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3211553) (lf 7674566187574735667212) (lf 3211553) (lf 3211553))) (node (node (lf 15235080355) (lf 8855247889082935050268) (lf 15235080355) (lf 15235080355)) (node (lf 1613961) (lf 9371954894725486215220) (lf 1613961) (lf 1613961)) (node (lf 61030076604459) (lf 1130485979774369812) (lf 61030076604459) (lf 61030076604459)) (node (lf 3440987) (lf 7674566193072293806102) (lf 3440987) (lf 3440987)))))))
set_option maxRecDepth 524288 in
private def p37013 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14745bf489f913e38ca53fc01b0ed20a6c11391d9061608f453f91ff157e38cc042843300461b7c36e8431038e1da400d8081031a073c0e0889ea3ff006c37186dd0db62c64592862b164247fc3374abf8dc21b6c1318ac70c5a2afa53fc6dd0db62a04543862d14fd227e7338eab1c9a3ae475980a90552019c05a800988d2147400447698dc21b7476f42278dc21b7444f822723b61da414d8edf83f609fa3b4c6e10db60ddc44f8769044e3a541498ebb03de476c17d830b1c8a014c0e08e8102524834080875d0e4a1c8c034920b1dea4844909803b005a3b7c1fc8dd6a4271b7c36e8017070610bc777838707123b7c1f08ee6a42307bc034844b08863b7c777803b070e005a905c2fb23b60c2c722805303823a04094920d02021d7c39487512416227c3b482931d7601a437286e30dc21b7423580ab039e3bec2ce91e70b0e026458382651575483e2e583d4a41b02d40e38e5ea4171a4433e822723b60bcc0e08e811d2a1a3c346868504b2375c20283ff07e6101c77a91690b923b9c77c858923b20c2c72284d509822f6c1058d3aa3b71b8436d81cb23b547ee17d83768edf0bec0948100844f07047408769113e0a5c11347699bfa227c0e08e81013a019437287691d760a7c3b781cf0396071c77d8e451cbe06dc0c891fb023e049c090920aa3f702d402991e70dba1b6c8fd809905563aa411f82fb02021d6c3ae87210e4a1df43b581df02e205bc2ac826514c9482e7138dd70096018a3b7cdfd113e070474081c71cbe06443b48ebb053e07cc75482ab00aa008c04e80650dbe1b740e781cb08623bec7228eef23ce02d428e876e8ed337f444f920903823a0404e806505021b8436f86dd052209fc74a80230066071c72f819100e21d043908769039e072c2188efb1c8a3bbc05a851d02e1482637086dd053a481e150920583ea09fa44fc1c1113d480e42387cc8fbf116402b80990e9a1d4439087290fc21f44238855507991dbe0b880990ed61cae424874e801305c43b5876f0e4a1cac3a787df0132002420c5201880a375a44fc89f23ee3aec0348e81039e072c0e38efb1c8a397c8f3812923d602d412f809d014602ac6fe8dd71dea00f404284330886112c7778edf0a3a0e1c0b8841904c31dbc41587de84bf02d402980690dc21b7c36e86db23f6026412f826119aa05bc65987690ab21c843be81dea3f702d402991faa3ff11e404251fd816a02648fdc74d0e9e1d4439087250e521df43b5875f03be05c42aa8102a3f31d845bec82b0f1927a6080805b13cf1d6c4238736913f227c4f38b7c913f1b7c44f91f71d761b743478685039e072c0e381c11df6391472f80b513d23bbc8c38ee709b2130c5b851dba3b60dda5bec6df0dba1b6c3478685039e072c0e38efb1c8a397c28e8eef230e3b9c26c84c316f947de37086dd04f547d60558ef496e7110c216472f8e5e1e3a4f3c6e50dc61b7c36e868f0d0a073c0e581c703823bec72f8e810ac2156428e91eb1dde461c21684d913ce2dcc0db84430b3947ce428881d909620728f8c78f01321cbc3aa422786fe3b1a110c2210036089a8f7c1f1046547b604c879f169f211c3a649e99cbe3a048f591e700ce1b9437086df0dba14745bf8b4f04ca27a40b881b7036a1dac3b78045010a1c9439584330e9e1f7c20c8099070e02ac76f844b1de947ae0c6818f0322389c6fe91e9808a02028f3c6df0dba119423091e59dce461c77751e383e608fa8f0c1f304812e863088ba0a3bf1a9437b914fa29e1b428eec611173d476e34886850629476637086db06ed475e36e86db0c9d475638986410e11474e34f83b30a9612c28e8c69f09ea1b620ffc1fd03fe1a628e7c1d70b1947361a286770a41472e0898314a39305ac0cc51c78d4a1be23d2c84b0f49203e06f87f58d42471a399c80f0e66472239ac7f50e6a20f436851c990821b428e3c2d505e9471635f91aaa3870fcc26a51c1865a2cc28dfd17f004946f639a87bea3771634241880f23731fb425251b7808e088a8dac6b10df146ce06f91b18d360b5c17a51af8d3e122427b854d01c212ca8d6c69f05ae039c17a51ab8d361b6241ac8350cf146a63ba87ed90861fb23fdc7fb109e1dc28d3c6db0d721c228d2c80110261eda8d1c7e92343213c3fd519f8ff6213c41e519d8a42466e33c87ff108620d28ccc84f0fe9465e370835506ae0b8c13c47a790861e9a2ddc01f004216ea8cac54b077e11328c9c541084a11328c8c58b1082210c407518f83ee07d41ac518d86b2462e0fa8278a3130e4c2145187872610c21acc6e106b146163e9918390561d828c0c2d705e545fe0fb81f90d3145f636e8430a2f71ae435e857ea2f302f424d51778a8e11428bac0b701e545ce2a38454a2e31a6c35c86d8a2df1b6c36e86e119a945b642387e0a2d7034c26bc2110049134626b868909a145a637186e50b41459e6e6851d1ba945961f084d0a2c70e3421f8428a2c3124c24a86970d020bcc8afc21d042a00928aec68f0d02456e2a786eca2b307ec13b48179096205a8abc68f0d0245562a386eca2a71a5c34481c522a3071c189514f907a4536427884c9a0b341468b84df1a7d341627184e91a09452e246848f0049452610c8a9aa28f0b4c1af8342a28b07ec12351438aaa121c28f5141864a0cdc55584e3154d44fe19283371565) (ReplayFast.packedGroup 6 0x2bc40e08e509083210c42051d98eaa026257ece51038a38da578c6dd0dc22b0436d8b2506c64a0457881c71c8d2bc694086dd2516256c942928323b2214442587fd0dbe1b7457e86db164a4a1c0898af1090e1584290528ba50a4a0408f813502764a1c0e28e01251348746dd5287838e38a23fcc7f910262152942c6dd250a04a44ad47eb90961faa942d2810dbe1b7457e86db164a1b9437181c7039e4a1472e52838dbe1b7457e86db164a1b9437192831646471c2a992858ab215845838af109fa166a941c6db0dba2c9433e86850dc61b64281851515e249c458352819cda39440e286dd0dc22b0436d8b250d221a14940926706262ac2940c6dd0db62c9471b86df15fa19f434886850dc61ee43e3885702520c4c4ad8ab1236a0c942b08b2315e2140c36c527da4fa39b293fc4311d9949f61bf8ebca4f709fc7565275862646f636e86e1237a49d48b7527980aa1b7437091ef0466486c72651bd86be1b6c36e836319191ebe8de87aea4ef1214252527586ce30a2939c33119a549b69368e50a4e31abc2ae86f8a4df3b342318ed8a4db0de472752698dbe1b84934526b8dbe1b84014802b1bda3854934c0b9034e062a933c2d306d20d12426c84f109a471a932ce4d0bfe395a0a5c14b00c5459e8b38dbaa4c70a8c1528e96a4a711942309252a4c349849318ddb031e377a931c19503223802930ce051c8e064c6f1525f8c9e17a4325463580aa1d4c3c680990c6a08ea395c0990e561e4292ec6df0dba3acc8c38eb0a4b71b7c36e842d249210cc0148072a4b320ec3c5525790761cea92ac6df0dba118c23392539d42461c74f525180a602649058108a49f213c3d7524d871a1152925c3011901492636f86dd230e10b46f884431dc5491e05480a51b79491625f8d32a4873a842e68ee0a48321243a151eda3da0b0a91fc6df0dba392c72b85cd230e395291ec047010148ee4248790a473064404c8073246f1d344238740a46b00f404052338dc21b7436d8ccf0c52332a918c6e5007a00fc0dc522f88c6119c770473181321cc43ab522d8ea20262915c099079e1d44914c83b0fa1489e3c788070fa9488e02a80571d3d486e0f5827e96e71b7c36e8b72a42f0e2426183d4a42b17341e752098dbe1b7423184671d82461c75f47258bfe0e2428e841e8e43461c7724009801248248fb82270e4a37a40e08720a41b1d7c0804729816a071c72647219d56027c03282a90dc21b6c73383770616073c0e38e331d721c847264725844e002490486e10db601a4157921b03820ddc17d830b039e071c911921708d2027c142920d00a60abc03480990ea21ca43af921502021c9405a8e5ca42b047c09281291c0a487490a472580a61b7c36e8101020e004405a84c30e4a489672a91871cad488e6f18ddd1bf6377c0548053025211a4910c0b523fd487e02d80030201486e11380091bd6070490d521d807e018a90dc2af00d21b8436d8e6906ee027418581cf038e38d47628e4f0e4304a42348191169d002600482270dc21b6c0e781cb038e07041bb82fb0e4148669058098a42b014c7238dbd016a029409691ffa3fe02628fec83b0ebd1c86390876903e609048fe85db0bd21a3c34284d9242a485c90c84c3241948661bf8e70a42f0dfc73f52158dba1b6c5788af70c522bca905c75f10761d42390c76903e6011c12091fd2416018c202811f0bca101c112815d01be020c219872124270dfc72347218e4248361bf8e2c8e43014c05a81010eb61c843f0837f1cfe39ec73b84690b0602b4238520b84b60dfc6de51ff8ea6460c08051fd84be39a47278eab1c6a3b141578053016a04a423481010ebe1ca43a88099014602ac6e284051d852e4e2618d329673096c6dd42618bfe38ea12fc06700d23932105c1ad23d10236423875a801300243b4829b044e1b94348868f0d1a19f40e781cb038e07041308069055e47f4046824105e647fc01e8063010a020408f818d036a034401283a707b217241ce84430bd2482c105828304be39a40558ec284171b7436d8b9304162ce459986291669097e1418e691c6a3b14234825e97271b7436d8b8d172618a45c7520b84aa393a8fece871c5e39247308e93015211a48fe8129169d47f60c6818f01020114703408d844e1da413082af00d207040e381cb039e0a6c36f86dd011a39a47278e351d8a11a455f8dc5007a0214040818d02522d3c0558ec308863b042ff851d15f92d3e02991fc957f014c01680a3024e29fe02d889f81321dbe5a78736811b089c3b4826103de07040e381cb039e0a6c141808d0dc21b6c1bb82fb0edd023636f86dd011a02a405687251cee2dcc739476f855e01a436f86dd06fe391c7168e7f016a014c2348725013239cc3a891870e5239c43af84c3021109860e081c70396073c37086db1d5639347198eb91cce0aa403380b500a611a405480990ea21ca43af876f06ed00263b4829b044e1b7c36e801b0046071c53f81cf0382021404084310866063400481cb113d00260e38069055e2afc00482551c9e3b1476080b508d214742ff841d04c205c2392c2af00d21b7c36e84630bfe2dfc13487910e4a1d3c04c80a91c8e147473f40099d0e39247308e931d1e02d40548008a3ff095412c8dc4957f1da414d81c700461b7c36e81cf039610c471a8e2f1c5238ec72182830bfe)) (q (ReplayFast.packedGroup 6 0xac411580510db61b74962882b0ea61e341198239001a172c04c864f259711a48f352c5a49a4b0c11581c5038e1a44342822906321b6c96292cf156e06f436d86dd0de64a9c74052c5a49a4b0c11581c5038e1a44342822906324b52961c22b038a071c348868504520c640de81c900a21b7c36d86e124d639b476b80a3024e016c39b873b0e7a211c41d882b0eb61e049678101020e31a4057855d259949360b287d9038e093496182cb037a0934962822b038a071c348868504520c640b287d903920144965806903e24acc41592d525b217fc92692d325b74a4c74952d9837a072496b92cf0cbe3bea96bc65f1d014b5636f86db0dc231a41b18c20a49b01440de824d258a05943ec81c9045607140e386910d0a08a418c82cb25964acc41581f100d21b9436f86dd0bfe4b4c776842d086219ac92652d3856208ac0e281c70d221a141148319037a014436f86db0dba11a4379809918d21d4441d878b0476173496792d19ce6461c73852cf8f061d8402886df0dc2049c0808107015e1554966c18b031a077a965c6e50db61b8c96392cb1cf64b3475c52cb8dca1b6c3718e930cbe19ac74a92cb1d214b3632f866b1d763ad4965c59d0de6161c63a52c990561eea963ce671cf63982962c0a30136029c7308de31cee0a5c95cc66b058d08ae0b287d9038e08ac18292b904a2093475e92c39d1239ec75686e50dbe1b7416592930cbe19ac76c85ff1d9a4b06216924d086108ae0de81c7038a38b471b822b06fa4ad2115c1c50392390c95d81c71c6e0ac40de8e2d014605943ec80510dbe1b6c36e86e1257e02643a688470e8204cc6ee802904562b046ff80b903160634039807108660a0421691f71c7638cc21b85ff1c7e4a14722422b838a04cc6ee80290392390c95d81c71c6e0ac40de8e2d0146014495f80990e9e2124391874d108e1cdc3a081650fb21b7c370805b045610440c5818d00e24a0614082c4882307140de8e2d0dbe1b7401080af017210c400b8dff1c7610440ca8072826707140e48e432576071c71b82b1037a38b40518051257e02643a688470e6e49a46ff802b0266016c1268e2f250248f295fc06900ca38cc95ed2a91bb94aee36f86dd08c2119471d91871c714ae60de81c700a21b7c36e86e1060a49ac73680a3024e016c39b8739108e21243a6875b0e864adc04982a505563af475691f7255209fc1408ded003e01c40c6818aa56f071c0de8e6d024e028c0e48ed700a21b7c36e92b71c2a02c408184c31d96461c766806b08c2026295bc1c7037a39b405181c91dae014436f86e124d202e46f6818b00ca063404c846108b6119492d8ecca56b3af41828e34a50307149408e2ea5670aac0f880690db61b743a9878d013208ec2e5862f0c9e479c77d52b1816a01a41a0830502de484c8fe876c8c8f197c3234e878dba1b8474392051d554abe9578e5e9cf707d473d52af86823aea3e5c83b0f954ab60fa829c8faf1ef43eb52ab8cbe0b2a954c6dd0dc20a4c13d52558db61b7492a8ea9254f197c3255237a46e0262952c84925471d3c04c516d813245b423852a1813211d48b6d16d0e994a7e05181bd1cc94a7675583411d7939ee36e86e1052209f2560c1231581390673d8e40a5370d040b7528f80a2026c9474e11805200ac7038ddb247a3842947c07100ba4a2692b8744a42702d408051518682099a700c4870aaa148269ec5551b091d263aa87490132116c230846524b639ca59cc8510f63212c3d84ac1826638b23ecc797038a2bc4348868522a11e5e3ec87971c0234f494447d98fb2393c3cb8e011582484c0a88b38a4271f649098e4e9a7b2b043ec825b1c9d1f663cb8e0115e21a4434287d9007e018c0aa81471a7a0c4a3ecc7d91b7526363b0882b0fa60f4a413c83b0fa20f3a3ecc8270fb24a3c4c652978d221a14188528f866a2b023a5c7e70f7a1d2a3ecc82700a22bc417d86df0db61b740e08e47252e028c0e581cf1c523974093805d0e6e211c3ad87d9020e0404261800b002639548c38e5708c2107c2b08555138e144c6c7498d8f2e380457886910d0a39444c681490625263636d86dd0dc22632413c8271a7b396c37286850dc61b7434781c11c8e072c0e78e291cba134c2cd8d3c904f396c7288051252e4a3c413814100b9209e39d883b0fca1cdc423882705961944335865f1cb2397c15a845d0c7211d43798589253339740e18e46a51f029c94782caa52f00a40168ddf252b3924949c29705894a3e3358e588f2f2b041968796a47b0a5c91e479781861a4433e82f50f2e2b0436e928f066e304a948c5130a0215fa947c6df0dba2fb436d8c150cfa1a1437186d90a0614545f0857f0ac239723cbc0c30cfa1a4494782f50f2d1cc639887e6a51f0cb4560498d938e0d8c4c6528da51a031c0658a2ea51b267406689408f2f1b744bc8137027236ec2038e5a8e5b1e5c00b88070e594a2e72186f31c891dbe04c876f00b94a1e00c803d0376062a73dce7b1c5a04f46dc4e7b825e04ac6de4e419c8239ec0938dd09a7b12fc2c28d3c95e346f457852858cca192a941c3db09b14a0637281bd058a0a5c0dd4c6390a21ff642587fc95e32b0437086db06ee19f436f86850dc61b7419b8321066a322c6468c63130a1b64281851518aa15fc2b08ed695832bc40de86db0dba2c943708ac106c6) (q (ReplayFast.packedGroup 6 0x1e543c18251049a0d8495482c505964a4c1408e8503e20aac32f8269013208ec3178e9486c31b6c36e8e8703e20aac04c823b2412172c3278ec68267074c05786e5036e04cc3b780670dca074c05781b700a2049c3b792130eb6211c39b876110561e343c1824d04a21d7c41d876d016a06341b0817102de14746538e871d8a09740e7929c994f4aa49498e931d0a073c9588e888f07049c05180510db61b744f4805b054a0aac1598005005a3a1c11b92a90b96193c75d476f824e028c057874713d20a941558e4f255239323a3c0af04a209343a34361831a049c05180af00a21b7c36d86dd06c220ac3b087832426041c0ef8e57097616048c3857f1caa130c72e4361824e028c39e836106c91d1e94a8e4e86c31d4c37281d3015e06dc05180510dbe1b74370802f06c2461c2168b73088e01fc76d8edd04f6116475782ab01310d860168e8f0e8e09441b04747824e028c4f482b123b63b321b2c05100b90d869498ec082671b940e980af036e063409380a301fa014436f86dd1c96019c05a92130eb61d843af8847105620ec39b87530eda05bc0b881331d4210b422392bf1d3904ce03386910d0a147475381cf06323a6c8de8361082a0262057c6df0d221a1436e86e1038a071c0e481bd026649341b280af06324a7c74d8ea71cca382c3b78e9723ee09fc140801f0046062c218818d1d4201ac1be92d51d324b3c954882b1bce1d1c03840afa49a06f40e481c50dbe1b6c36e876925d22b04057846108d2116c23291e70c9e192c2ee8ee325a63b82560c6e50dbe1a1437186dd0d1e01a4032806b1cce37a4759925d230e2dcc26184d90b3a3ad42c38902815f4ba43b48365249a06f40e481c7038a01445608ead1cce028c0938ca701321d44057883b00064832653c7691cce1b9434286db0dc61b74370868f056a0a9c75d8eab0c9e192c33285dd0b3a3ad426c8eb10b0e130c6a1836b194d02be92681bd0ed2399c09380a3038e3ab4974836500a21b7c370874d0ea2211c41d87410ebe0404057837d03163aac0c682c524d20a040384ac1a49a04b49238365249a071c0288ac1000649ac08082ad24312b0692392e906ca49340e380510dbe1b743708ac10316007c01080af086204043b0882b0ea61f4c04c82ad055e09047668ed90b96177490b8ecaa48f06f402c80a3248e026c96e8e68958306f402c92eb1582071c97592ed031a4ba41b2924d02ca1f640de805101321d343a8875324d2211c41d882b251e1df43af87bb050a098c0838e691d7a077c2ae836ca5db0ab41518ebca5d70634974924d02ca1f640de81c9038e071402886e50d0a1b6c37186dd0dc21a3c97592dd24d2026415682af04ca39b476c864f0c9619942ee859d1da2136476585870986329a934c365249a06f40e381c500a21b7c34886850db61d343a88753108e20ec415877d0ebe040408380b124d24b3c0ef855d062631a2934cde324d2381296ec1650fb206f436d86dd0146029c73b8de316e64b7473952eb831a4a0494752e9837a07240e38ed725cf0dec73f4365a49a07240e3836505fe3b5a972c6db0dba117c2318ee51df64ade2ee864e8e8717fc7764365826606f40e380510dbe1b7437092b7253e3a6c73292531c161dbc74b91f704fe0a0400f8023031610c40c68ea100d60d94424874300e2379c95492e386fa3a621b2c74f06ca02623b7c1331c16494c92681bd1cca049c0e38e9b253e014403482ad0edd382e014802b1bce49a470552df80a24afe017805ca4a71b7c36e9252a56f49340de86df0db61b743708769256e0254230846908b611948f3925d0c9e192c2ee8ee11ce23b8c2189249024e199401080291d7e062c142818d251d4ade3b4924d038e4afc3e687d10fa6211c41d882b0e821d443b092df1d5a4adc15782291db14b8615a8ebaa5bf0bfc92652dd8bfe4a1474052d985fe3b32969c47908594afe17d924d038e014495f82ff048d483e02886df0dba3a3c8c384311d1a0e0c26183cc848f1b7c36e8ecd230e10c476580230706130c9078246a57f1da492681650fb2071c95f85ff259b0bfc75652bf85f64afc92652c385fe3b6295fc051048a172c90b82290bb63b9a926c1c5038e38dc0de921b86f638b23a4c5cb048110462c3847484571bcc31d8651059508a636d86dd0bae193a099c1650fb206f40e481c7038a014436f86910d0a1b6c36e86e104520c6411587491c5a38dc72180a305624aec92692bf026602646ee874d0e9e1d440148847109220ec3a087230f16486c1268e2f1cf638cc0f884110476062c2e5818d0c9e01c472282630de630ba90dc6dd0dc247bc119921b1c6549360e281c70e9238dc0de8e2d06fa38d23a4c1bd00b249343a48ac18146491c7344749a49a08ac0e281c70d221a14114831902ca1f640de81c900a21d24128824d1d7a3b147348e87256620ac96792d48e9308ac0de81c9038a014436f86e125860ac44f48ac1024e381473f92690172378c0c58065031a4b143c788070e914b1636e86e123de08cc90d8e6693d3014490f88070f1e08cc008800513d1493611581bd0392014436e86e1249a4b0c15892cd258a39fc093921f100e1e3c8f7823324363ae290fc0510e7e1d8c90f52cda49a4b0c158822b037a0144051809b1bc649a49548e051cce048c05891ef23f20402962d24d2586) (ReplayFast.packedGroup 6 0x38c415588331c864aec3c680af1c52019c02886df0db61b745be8e3b0a3a17fc6bb86f31c6e070471680a301321d3c42487910fb6329e134862308392df63c680510dbe1b748c384311c720e0c2e683cf0faa201c3c782530469209e1c1882695431b6c36e92a69067009c0e681cf1c6e070c90d478d8dba1b840f581f104fe38ca395c6df0dba118c23392d08aaf09fc7334027804e02bc2ab87830e5639440e08e468f07070c0e78e6c8e571e0c12980fd004e155c2af87830d221a1439583191cda0c043c64795909620cc33c478d9db602d403380510dbe1b6c36e878d04661e3c40387550ec6484c084812f09863b4c76591871d9a118428e809918d2029c2ae8ed10b2a31723c6c6e50dbe1b6c36e86e1054a0aac1598ebd1d5a3b6413f92a90c96008c6f6866508623b442288ecd086e2a8a395c0b50f06009c02886e50dbe1b6c36e86e103820ddc17d872b1ce614743c682a505560acc7348e671d024aa43258de30cca39dc228843715951e3602880b50e5639cc230806701fa0164962878f100e1d543b18099242604240538e41098639dc1f48e708e571b7c36e86e1230e10c47388023098609fc0848e670ec20aac5be91ee8abf3b5c0e08e7e8aaf1e0c01380fd015e1a44342835d060a0c6496a91bd0aae4a642af872b0db61b8455b874786c62a82395c06705620144128824d1d8a3a4c16282cb1cf64a4c32f82810cd63ae46fd8efb1de607c41a0809b08ba1cac133455f80ce0c1415880fd00a201640e1855f1c82484c3b0882b0f1a1e549628251049a39a496382c503e20d042c9c28104cd157e0e180b500ce014436f86db0abe39c43a38e770b2615fc25d81090ec220ac3c692c504a239a444fc66b05951d1e0e180510dbe1b6c0538459013249443a687510976211c41d857f0fc21e2c2c092c508ea094432882cb1cd1157e0e1806700a21b7c36d86dd230e132c739857f082a104c2c085931cee029c8b64557a37a0c1496a82b106ba03f405786850db61b74370868f0aa607442ab855f0de60d8c2b08e5f183e4a0c327455f815e014436f86db0dba233c65384bf098615542af8e5b1caa31d48c3889f0b2a395c04c84130ea2310441d91770f161d1c93c4ca78db6233c2a980fd015e014437286df0d0a1b743478c5b09a613648c38e5708c2104c620889f013249443a8801110761e2c119874708a60f84228489f815e029c1f48e588aaf0d7407e80af0aa6074496a86df0d0a1b6c36e868f00ce02d428e889f06c605ac50b81e318ea15542ab8c5b24a2134c26c80a7230e0fa4774489f8aa603f434286db0dc21a3c61785590ac2308c60f84f909a51e0e01380fd015e1b7c34886850db61b74370868f1c9639940e081c306323a6c753877f0a3a3a848c384311d3e136401184c304fe3a5c1a08c1f06ce32b23bfc6df0db61b8496a835f06ce32da38fc28123d108de028824d005a016a099c0b500ce1dbc0b74027824e028c07e80af00a21b6c370813305f60ddc11b83051ca2019c3bf8edb0f063b4438f8027005200b40178ded1d123b24041923d088e4ad47668251054a115c44f80608e3f02bc72880b500ce074c07e81d1024e028c02886e50dbe1b6c37186dd00ba1cdc423871f0eb6005c0818383097610c42bf8ecd0b420e1c1c48ec907c63b2a3c1c0af1ca202d403381d301fa074409380a300a21b7c36d86dd0f06017439b88470e3e1d6c00b8103070612ec218857f1d9a16046534783804e00a40178ded0f063b22653c0af1ca2019c051805100ba1cdc39d884710761c7c3c0801703be0e1c6538ec89db71b7437081eb03e249ea653c18f032238546f680450f07112c041477f824e028c0c6878303be1e0441d873b0efd1e0e0e980af0dc21b6c17d8377060a394405a80fd03a2049c02886df0b0215fc25d81030eb6211c39b877f8dca074c05781b7031a1b8436d82fb06ee0c1472880fd03a2154c09380a300a20174030802d04a2329c95a476f8dbe1b6c3b6876b107621243af877f02060d860ef82b9897616042bf42378dc21b6c09982fb06ee0bfc74d4133824e028c0578051026608dc725806724261d6c3b0884710561d0439b875306c2026415c8e830c6b00b412c805a8573028c02882b900b6009c0148de7247a020474c829524c50ae60578e4b00ce028c15c8e99247a0b146f382810c5f00a431a4361a4a63a9c0e78e9b06fa495474c4237815e1b9436f86dd0ede1e0c1b08e4f0fb208dc7248e7b059619ac32f8e5f2582499211bc127014602bc02886db0dba09340f689e9243e0acc4038e5f0f1e08da1b0c7830ede049c051805100ce484c3ad8761108e20ac39b87530f1a18bc6f583610052093402d4783824e028c12882a513d118be028812724261d84415878d0eb6211c39b87410ede028c36d86dd0f0618bc4f4805b056600140168d43046f08dc705c5cb0c9d18be0518051049a0b1416582811c1618bc159865f1a85382e03386dd0dc207ac002827f1bd218d60c880708c5f1d4c03380990f1a1b7c36d86dd0dc208ec2e5864f1a8618bc31a8d7719aa05ac5324d439d7639ec74a478380a2049c909876110561e543c6875300ce028c36d86dd03e20aac04c823b0b960b14327828104d2099c959862f0682073c76c476f824e028c028876f00ce484c3ad8761108e20ac39b87530f1a)))) (q (q (ReplayFast.packedGroup 6 0x1d5676b81cd1c6d1cc63a680988aaf2dcc766406180a2018211bd2ed054e3ab2013c755039606fc0138e651d364b8c3aa81bf004e399405180af1c96019c3cf805110663a9c92980990e9a211c3f086dd0db608dc32586510cca10447524027846e1d540df8833004e155c73f8aa106fa3b122abc79f0db61b7411b864f0b961d540df80af00a21b7c37087df0aae391c05187311c8209fc01181eb08621e3c0358e569c83097c72681f10f1d1cc636f86dd08c2119491245578fbe1e7c36d86dd046e193c2e5864b0eaa06fc02886df00ce1cc42ab8af90f1e118423292d095f302940538e690cca39da2abc6dd0dc207ac0f885568e63028c013823715422be41be873095f31b6c36e864f08ca0df42ea8ebe8fbf1b7436d82370c9618943aa81bf04a22be455080a30cba1cc422d8ec28e6302bc11b8ca700ce1d540df86250dba1b6c3258af90f3e014439887de994f2a847274af9a5ae39a23efc6dd0db608dc3258651154219742088ec2804f1e7c36d86dd046e193c2e58755037e072c419802700a22bf47368edb1dae019c05188270f1e09443ef48278dbe1b7423084651d9a461c765479f846e1d540e5879f05620a943efcaa11d791e7e11b875503963a6c1538aa11d3108de3aa81cb046e18be31782b3056a3a6a317cea905623b6211bcaf90eaa06fc0e58833015e014436e86e10c5e3aa472f8e811db23bec8f3806701321d3442387370f3e3aec13f81f51d2a04ec11b479f815e397c033805123ce02643a788490f221dac36f86dd068207c4133828123d605bc0b98013000614747779187085a3b9c21992391bfa2dcc3ef8ef48c5f2be43aa81cb106602bc36f86dd0c5e3a9c76b8e5d0f3e3ae41a0882708c6119c390c7211dd9209e3cf8eb903e202bc72e806700a21b7c36e80990e9e1d44424883b0f221f4413685ff1dda461c2188ee5070648523cfc0af1cba019c02886df0dba1b8413f802303ea10c47498eed049a00b423187408c5f2be43aa81bf03960144234862f194e209c03380990ea220ec3e88e410f3e39949718e9a8f3f476c3cf8251049a3a1a8edc1cb037e1b7437081eb03da3b6c13f8e8722db0df4733479f88d2014403380990ea620ac402875110761e2c3a688470f3e072c0df878f0466173417d91db22da39cc28e877ea3b7172c23486dd0dc23b347658ead1d7a147413f827b00460a041ef82c3097618ac2b5516d86fa1dfc76ec51d1d81209e3aa81cb037e02bc4134ca78eaa072c0df862f015e329c413ce511c8e0df4727462f88d22be405780510dbe1b7431787d91c963b7412f8e4d24ca02642ff918708621d4491f88271ca93b760578051255239ec6ef8e4900ca00a4126874181321d34423873700bd18be2348af90eaa06fc0e580510dba1b8403380990e9a1d443a98847107620ac39b87d10f1620146538e410c5e39947368e731cce4b1c379851d04fe093411b856b003e4b1408f84bb05f60472317c46915f2014403380990ea220ec3e88ca71c821d4c41588050e9a211c39b87410eaa06fc0e580af0dba1b8476e916d241a1bcc8ed851d1d6609ec95482810c5e37ca906c0670dba1b84756827b25520a043178deca3b72be43aa81bf0ace16142c391db1d6247c675b83e91d69476e05786e50dbe1b6c9548e7b036e29240eb8191046e37928b6c6e50dbe1b6c74d8ea11d2e1bcc28e92a9036e379c0c88a489dbb11a457c805100ce02643a8883b0fa2329c720874f10921f6c3aa81cb0d1a1a141e485df1dba3a8428e83890bf2107a76ec46900a2019c04c875110761e2c3a688470e821b7437085cd1d3a09fc13d92a91cf607ac1408235049a18bc6f24e9d8dbe1b6c7568eb30de614746b84e4180a21b7c36e86e1081610c4011838304fe3a5c90a925c994f11a457c805100ce02643a8883b0fa21d3c42487db0f221d3442387410eaa06fc0e586df0d1a1a1436e8ca7230e10b421885df08660e0c720838d08d62dcc76e8e9d22da37c40c8925a9d3b019c74e8de7005e0644039516d80a2485276ec0511db9390636f86dd0eaa072c0df846900a2019c04c874f10921e443ed8ca708620e0c8c3875110761f447208edd9cca48547384e4190661d540df86e30dca167436e86df039611a4028806701321d3c42487910fb6329c21684330e9a211c3f087410db61b8472086f30682333c66081db0b0e496c2e68ea49c833b442c38470994f019c2348e411d363b6c766851d0bfe329a720c6db0dba1b8437983410bf633523c6c6df0dba1b843c68e6c96fb17fc6594af98eaa06fc0e58833015e1b7c36e86e10146029404d80a71c8e39b473f8e811cd2378c73b92a916e6399c3c6ce73068217fc28e8cb28eab20cc01380af00a21b743708e291c62390c033878d25761d54719827f004607d4717824d15f239141598b7d0f1e029404d92bd1c692df6342868f0b96173471c83df07de134a57cc027015e38a44198e430dbe1b7437087551c6609fc01184311c76147471881f51c5e093495d878d00ce014437286db0dc6193c32585cb1dba1e3c15882a51c6e38d40e086651c5a38fc2ce858715f11e3e8f882348eab009c4198e43257638c43c680af1c52019c02886db0dba0aac5be8e450c9e192c2e58e41046a1e3c403875501323b7605280a71c6a199471f4e4184a22a8471a4b7d804e) (ReplayFast.packedGroup 6 0x82c71782891bb9389e0e181bf004e1da405780510dbe1b749578341241a38cc75c8eb3098610c41c183cc8ad7097c36f86db0dc215ac65b8175016a4a2a2b5d2af068238cc75c86f3098615aa6f7c18d015e009c3b4825f23ce014476192090132385c38f81c3037e49343a9882b0f761d4441d87d10e9e21243c8876b046e05ac9358def1c4e48fc91792790502099c90781ef1c5d49e637286df0dba0204043801d009210c4226522f8d1e1a141e484d90db61b849178dfd0e42377291fc769241248f48f1922f1bfa0bec379836c9c4f1a3c34283c909b21b6c370806d032648bc71387211bfd37be01380af0ed2097c11b91e71d86482402880991c2e1c7c0df81c324d648fc926875110761f443a788490f220d7437286df0dba498c94e9279252a49ec907828123d237bc9348450a41f02bc013876904be099c13581ef1d2a3a4c2ff920ea53b009c11b8ec306ba02bc3b4825f23ce014490480991c2e1c7c0df926300da4a0e14f82c4a4d71a3c34283c909b21b6c3708ebb1c661c8475c52638d221a1470fc31323c5385e8f38ec3004e1b7c36e921f0e931d24218471fa49a02bc013876904be479c0288ec3241202643a9882b100a1d4441d875f0e3e387c75d8eb51cce385c0998eb90de6161c2b34e1f8e3e02bc013876904be479c0288ec3241202643a788490f221dac1a08e119c2205ba70bc71f249a02bc013876904be479c0288ec3241202643a8883b0ebe1d3442387e10dbe1b7475a8e6702663ae428e85871d6611c4702c43308591c7e05780270ed2097c8f380511d86482404c874f10921e443b58237031a1c7c70292611c3e0d0491f8175002202cc1338e170502491e02480809c3f399c0c78e0c9c0b1c7c05780270ed2097c8f380511d86482404c874f10921e443b58e05068205d4708c011248d38160c6924d015e009c3b4825f23ce0144761920901321d3442387e10e6e08dc75a8e67032237a491e804501063a14219802d08e2075c02e471f831a02bc013876904be479c0288ec3241202643a788490f2208dc15b816b24c649ac7028005005a38447428de50e3e099a702d24d015e009c3b4825f23ce0144761920901321d3442387370dca1b8c70f859d039a4a749418e2d1c0a048c02e5283831e4a0c6ff529da49a1b8c3728e1f0b3a07342c080270ed202bc12f8ec32412479c02880990e9e21243c8816b046e498c935818d0e9a211c3f09279252a4a0c73b8de3010610cc2385283815e009c3b4825f23ce0144761920901321d344238737024e017270fc0270ed202bc12f8ec32412479c02880990e9e21243c8816b046e1d4441d926324d605a40c6875f0dbe1b6c70f81cd0afe12ec941929d1c5a38140918102a53b063c93f8dfea50702bc013876904be4a5493f8de31cce4a0c73052959c6637747179283a3d2164e0f78592a4ff01440938102a4d706447338e6103de0a241334e1f846e3b0c8f380af004e1da412f805124120264926816b24c605a40c6874f10921e44391835d0dca19f436f86dd0d1e0744935818f0322387c05b927924fe49ec94184b1075a10c4012845103d647a400b82810712099c7595283816e19f434882f301f1387e36d86e11c3e389c71185870de6330293fc67d0d2202dc0a4927905e603c293dc6df0dba10b40418df30a3a37ea93cc0270ed23b0c90491e7046e02bc12f804d008a37a491f8deea4d7009c3b48ec324120d748f38237015e097c36f86dd1d02399c73f923f0f1a39bc934c38d0861498e013925b83e6495612092538bd20b2a923c2670502491a926c89f046d491e1628236a47f014404c875110761f443a788490f220e141e785cb048207ac9408266a45f390c7118dfb016a064c0b752258d1e154c34283c909b21b7c36d86e1196e32b428e84c31c75487e0138769015e1f663ec92651cbd107e2ff841e826702bc01387691c9a01440e68e33024e484c1af8132a42b1b7c36d86f30a3a2922906c1bf038638cc75c84c30de614742b55209855a4b823a4c75110761f441c1802300a21d241e751e79d860f240138769015e0144233846508b21e7c72f8ebb044e3bec77a8b731db2070c0e68dfd06823a04722819123b7049c0994ec38452009a71ac5872541263609681028abf1e0c2af472ba4ae1f9211bc027015e014436d86dd046e393c3958ebd0382072c0e780091cd238d4762864f1cba049c05a85cb1d7e1194261898d02051cae01382370e5648241148ec68e57009c3b482371d560ab40578e4f0682097c02886df0dba02643a788490ed61e443ed872b1d7e461c76084171cba3b1c2ff8e8784d6188c20d4e5d8db61b7495b4417855a0d04009801502ea105c136472b815e08dc72780270ed23aac1a082291d8e1cac720c37b1cd120ce05a82ff02011cae1e486850db61b8434781bf038638d426c8ec50e43130c3798cac846f009c1148236850f118c390423780a202bc013837f00121da411b8379050d1c8636f86dd0e5611a423381c30e41209e8c38eec850f1da412f87831cda394476c8ead1dae06fc4138e37013202d43a788490f221f6c12385ff0a3a107c00a828704d1091e41380990ea220ec3e886df0dba3b34123918705f63b2c26192508fbf009c3b48ead015e097c02886df0dba00b40f7801704d20e0c2ff927e8f3f48bc773845f1ddd)) (q (ReplayFast.packedGroup 6 0x5b41308169230e39749378341081a0d84143440d9c8a118c71d436180a2476a0b4c1cd039e02cc05780270ed2097c0288e711c7205a405a81270edd09863b48eb11cba17f20b7c16f055a0abc7658e5d1db105be3b48ead1d623974904416d80de091c0e681cf016602bc013876904be014436f86dd01321d3c424876b0f2205a48c38e5d026605b40b78011016a09b41308e4482db091c03781330ea220ec3af874d108e1df40e785530dbe1b6c0b6834106c239b2099c75110761d7c0e780270ed23ab40998e6682d338e47588ecb016a4a6a037c247039a01bc7618169050f0a1c7404169804e1da405985fd012e05ac0c68237015e097c028818f032205a422e8463249238ec70d8df3024e48f48f48e8f050200b40f782670f2620ec39d805c82d3064404b816902d61b74370856b23d637f422b8415081a0a0414b8ef5193209ac74a92110f261c9e41d87268bfb49742318eba80df091c0e780270ed23b0c0378087a41238ba037c247039e0734761816b031a02cc11b80af004e1da412f80510dbe1b7404c874d0e9e1d44423884910761cdc3b587910fb61d7c3b08593230e17f474087831ce6105c2ff841b04d610cc0378281010e378a2fec16b031a07340e780b3046e02bc013876904be01440c781910fbe049c90985fd0bf6049c05780270ed2097c028826d000a01722fec2fb1db215ac2fe91bc8fbf37fc6ee923d2529164e0c68e71031e064470c8df1247a47a42c98e8c8ec302bc013876904be014404c875110761d7c7338e33024e4b349094247816608dc05780270ed2097c02886db0dc2059c3a4824703a23b0c11382af01321d4441d875f0ec2390c7138e7e8ec31d8401387690166059c057824703a23b0c11382af046e1d2412f86df0dba147441391871ce61f7c71d4827816602bc013876904be39c471c87df824e2d3a3b0c0af004e1da412f823701661d240288167048e07447618227055e02643a788490f221b7c36e818d02d61f7c3b08ee48fbf05ac0c680af004e1da412f823701661d240288167048e07447618227055e02643a8883b0ebe1f443a788490f221b7c36e851d0fbe461c7398e3b031e064470d8df3247a47a4140920e8fbf14740b4816b0dca1b6c37186e11ce238e4770927f032249242aa856108d616746604247804e08dc05987490ed2059c057825f00a2072c1058341055a0264123874f10921dac3c88e108e931b7c36e874925963b9497288268e931b6c36e864b1cba1994772845b1dc5091e0c680270ed202cc0b381cb04160ab41a080af04be014436f86dd01321d343a7884710921f843c882470e923b9477d87619cfe461c0c781911dda388c6fd85ff23d20a04135474984161b7c36e851d0ad60dec73891870f1915ae36f86dd23c9091e0598237004e1b6c36e864b1cba19443328ee51ce21044771420b8dbe1b747658ed7230e14747664167a4ba147475c40b3815e009c3b4825f00a23b0c8f380b31cbe393470b82af013102ce0598ec3004e1da436f86dd0dc226340b3820b196615ac0e78ead1db2091c392c5ff1d9915ae36f898d02ce1b74370820b19661b6c65b87251d8602bc0e882270c5a18a465885e91969082e4c681670e4a02cc028820b0ad6073c3c191db1c6d15ae4c6872523ce3b0c05780270ed2097c02881d1044e15ac04c82af0ec202d4719456b841626342b580b50e91082e4c6872523ce3b0c0b4820b039e1d843ef498d8e4a02cc76183c9004e1da436f86850dba1a3c0e981c10386157c7568ed9048e38dc26c84c31d9a17fc28e8d3282cf059c39280b323ce3b0c05780270ed2097c028920d245e02648fd83c90dbe1a1436d86dd0d1e13640e8898d044d48be39280af004e1da412f80510e9a1d3c42388490e6e1dac0b88003016a38b409d805ca41b059c39280b323ce3b0c05780270ed2097c028816d0ad602643b091fb839e38be75682af1db11d860138769015e014436f86dd03a2089c1578e671c663ae4261851d24fe3acc3b0843110560e0c3e983cc8ad702cc36f86db0e9a1d44423883b0efa1d7c2b58553039e1e0c1b0c755024e0d8493f456b8ea220ec3af8725016602bc02886db0dc207442b587491c4f049c6f7d1fb24251d2639291e7004e1b7c36e8e430a3a1d2471d47258166479c76180af004e1da412f805101fa072c3aa8ead1db20abc04c874f10921f6c12387251d99091e05780270ed2097c8f3805101663b0c76c8ead055e026436f86dd0e91059e0598ec3079202bc013876904be014436f86850dba1a3c0b581671bde074c0df81c10386157c71b84d91d5a3b6426182af1a6617fc1234def8416073c761820b044e072c1e480270ed21b7c34286db0dba1a3c26c87df131b0abc7198eb9098634cc3198d388fbf082c0e58237004e063405991e7015e1da412f805101321d343a8884710761cdc3af856b032218d493f84c31bf648f4749871f84b22afa31ac0511bba04ec91e86351c5d15ae028855f1c5a130c4c6420b831a02cc8f38ec3046e02bc013876904be01447568ed91cda0abc0c78191013238546f6874f247a47a44248e8905021c8c3c887de8167479c76180af004e1da412f805106ba482404c874f0ea21d4c424883b10561dac3c887d1100a385c38f81bf038615ac6f78e2702de49ac00880b3016a099c6ff828124c6) (q (ReplayFast.packedGroup 6 0x1b7c34286dd0d1e0d0471b8ed91d9a17fc11b84d3248a3b4a11bc06f0382005405380b3031e0d0476883e91d95063e0138015014a029c0598169026601bc0e181c1037e1da436f86db1d5a3ac47198eb91d763ad4379818f1a7212fc123418f804e005405380b30ed201bc0e181bf1d6a3ac40b9c6850d1e05be1f484d282d31b6c36e864b1cba3afc3328ee28267005404d80a70166492403781c3038206fc05280270ed21a1436d86e10d1e082c0b3816f068204cc13081691dda1bcc0b984d31dd612fc65641738166005404d80a7249205a477483e91dc105a6059806f0386009c00a80a50136029c09982610ed2059c0e0820b037e1a4434285ff24e904ce36d86dd0c9639740998ee2816701bc0e181c1037e0054053809b004e1da436f86850db61b74370868f0792136476180b302d205c41a08cb3194a32dc11b85ff0de605cc0c78e42846f3bec2618e4482e31a3c34283c909b21b7c36e8ed71c6e3b647688ded09862dcc3928d3282d31a3c34283c909b21b7c36d8ead1c663ae475d84c30de634e2059cec30d1e01bc0e18685037e0f2426c81c1002a029c04d80a5004e1da40b4816f02e20d040c781730a3a02cc762418f831e08dc6fd8b731de508de36d86e10e41063e6fe8b731de905ce7778eed0de64892059c0270ed2005404d80a700de070c0b481c102e20d040df816f016a3b0c04780af04be0e2428e8efb1bf617fc05992da82e33b5c7688ded0a3a155a0b7c2871bba2dcc71f41699d7237a475a851d16e63aca099c6651bd63b145b98edc80df0054053809b0146009c3b480590dbe1b747338de31cee2dcc739806f1d0217fc0b48e7102660d740e5855f1c5a147409689af07d20582099c0150146026c6f180a71cee2dcc73980270ed2399c0378e810bfe1b7c36e86e11cda04cc1a08387196639bc207844b193105a600a80a30136378c0538e7716e639cc01387691cce01bc74085ff0dbe1a1436e868f07920e24099835d0396073c2af8e2d09b214745c94133802a028c04d8de3014e39dc5b98e73004e1da4733806f1d0217fc04780af04be1a443428e6d0f1a0d0473f81cd1c5a02d40598e1f1cc102ce028802d03de1cb4136406f802a028c36d86dd15f2192a00ac027015e1b7c36e80b3002a39548c38e5d243d00560598237015e009c3b4825f00a201bc09981bf0382070c0b7874901321d3c424876b0f221f6c0b88e5d0dba1b7c0b8918702e605a420b80b502ea0d0476685ff083e107400a862304d105a672281691db105ce36f86db0dba3ab492e8eb91d761bcc2fc8d7682e338e47588ecb02d302d41a08174826701bc05980af004e1da412f80510dbe1b6c36e86e1031e073c0e6816f1d86099c0b49187026605c43b588490e9e0264206926f068232dc65983610c623a020b8c17102e602d41a08e368267009c05981cf02de02bc3b4825f00a217f4099809884cf3b0c0c781cd039e01bc05980af004e1da412f80510dbe1b6c36e86e10bf6099c2c99187081a49bc05a8341196e32cc0ba86310eda3a0441d81270ebe4b0c90945939dce39c43cf845d03224922133c5fb1d86009c059818f039e05bc0e6806f046e02bc3b4825f00a21b7c36e80990e9a1d3c42388490e6e1dac3c887db04ce164c8c38417016a05d41a08e6d1d9a049c3a1841e882f38dc71d8417083d164e76583410b2517ee76180270166063c0e7816f039a1da42fe8760831f01bc05980af004e1da412f80510db61b84761818f02de072c11382af1cce38cc39481270bf605c43b6883b0ebe37ba2fdc0270ed2063c76180b302de089c1578e67039638cc093823700a21b6c370818d032237a491e8e85005a096402d8737108e1d6c6f7418f9d86009c11b80b30e9201bc057876904be014436f86dd01321d3c424876b0fb6063c0e582270bf605c400980b51c7238cc8c3841f1c7517ee36e86df0e76461c11b85fb015e009c3b4825f00a202643a788490fb61d34423873700de18d47168e73025a1d5c20f46358dba1b7c8c3818d015e009c3b4825f00a202643a788490fb61d34423873700de08dc0c88635024e1d5c20f8df3247a1c7c747475780a21d0e003805c8e7706340598237015e009c3b4825f1ce238e40c88df1247a1c7c74645fb831a02bc013876904be399c71981911bd248f438f8e84831f1d4c41588050e9e21243ed87910ed6097c36f86dd031e05cc0b880130bf60d047658ed9230e107c76645fb8ea620ac4028ead1d62399c75c8ebb0de6159c2c3858523e1091e1f48eb6831f1b7c36e818d048e099c2fd8ecb1cda461c0c781911d9a38546f685ff008a107421980828bf71b7c36d86dd0dc20d042c98cb71966461c379874284cf3a0476c91eb06820a040ba801104cd091e7568e671d723aec37981db0acd05b63ab809880df02cc11b80af004e1da412f80510dbe1b7403781bf0382070c105816f02ce1d2404c874f0ea62124415876b0f221f6c3dd816d048e461c13083410e763bb437985fb22dd1cee1a0856b8bfe105c74342879c86147471d42619df614742b542478ed2059c1a08ee71dca38e437982ff06d905b605780270ed2097c059806f038205bc028823703861d2404c874d108e1f8436f86db0dba192c72e86510cca3b94771851d08e63814770406f8166009c36f86dd048e073c0e6806f02de) (ReplayFast.packedGroup 6 0x2d413385ff1d5a18d473d8e890066005c39188490e9e1f3c04c9217013a157a133c2471c6e1a4434283191d362a8411b8ecb0b9a1a342ef86dd2495091e74d8aa1046e3b2c2e686850d1a177c37286df01fa06fc3aa8e6d0a3a1db42ff8ead0c6a4aa40c881b7148905ce3428aa10d1a177c34886db0dc2091c7508eef24860a1c5508eef24861a1434685df0dca1b7c36d81bf039a3bb437981731ae20d040b58eb314be4aa40db4247848e2a84342868d0bbe488c03386e50d221b74370840f0632099c0e185570bf2097473d92a904f609fc0db828103d61d245038e9f1c6239943328e83071202d40c88033013a005c3938070940f005418284051b711d2600a8749080a37023a4c4050e9126be36f86e1184e31840b58a0e8e9300546e58db31b7a17340c88a0e8bf3101420e4557802a4802133c2471542099a207c24715420734133c4050e91091e3428aa10d1a177c34886db0dc2091c7508eef2486099c143c3191c760c146138363190d099e77486e50db61b8c0df81cd1ce6167477685870de63622123caa10c5e1a1434685df0f3e488c033869104ce0c6414381c3081e01b495485570bf2091c3328ea519323992123c305048e0d0471945f98dba1b842fc84178682105a20ec0151b860d0420e4557802a1b9436f86dd0dc2375c7548e45255e0c146148cb71841103e342868d0bbe1e7c91186e50db611440db840f135e3a946f38e65086e155c0c88a0706d228aa4d7c6e508a2333464a8c80881f1b847548e451dea37f42078305086e0d0460e42878d221a14133831915421a342ef92230dca1b743708b93135e4aa413d827f08a20a1c14081eb186a0bfc61d4267954218bc3cf922300ce1a4434281bf039a1d2413389af1cf60c443bf851d1d263bcc73f92a919c237ea4d7c9af1d71103e0338ef5081e350c7408ce1886e02840199238996700546eb84631b8201546594ccd8dca114436d83051c7e377471c84370aae17341b48cf098774aa412e86db0dba320464a866518763a92640c6df0dba32046304c958db61b742e68ee31be230ee21b8c3b0c5a3102640cc81082630e261ac0671c8a3bd42078d431dce02d461a4a058db61b8450b836314091d26342868d0bbe005436f86db1b82375c6e591670e92375261ac389006610dc0508075002e1c9e3938744850f1b9422886df0db61b841438e3f1bba10dc64a8ce106d230d2659c0151b82373c6df8db3056200cc21b80a1193b48dc03a420b802a371c1e4820b19651cee666873b0e863272666c51d050e0c147534ccb86ce2812123c6dd0dc20c1471c8e450f1a091a65bc413183a0ffc226441d802a1b743708dc11b7210746eb4b9386821a4434283190efe14745c98efa996b1b7c36d8eb902ce1e0e3798c688bf33aec34686850dba3ac42ef87830bf23202659c3ed19633b5c73686e50dbe1b8c36e859d1da2161c6af4c979df61b943718c96994b11f42d0426786821b6c36e86e1194a17fc66a86f304cd329637286e31df614742028c978b3a325c77a4c9d85fa3aa264cc0ab254a103264bc6df0dc20d043a18caf0b0e3a025c9c5ff04cd2df677480ab1ce52dce76880ab1cd92d3e00a8dbd0156373a57cc51d0ec126be75d868d0d0a3ac42ef87831d39263605584051d69209e0a380628efb1df415682ab1d351df63be8eac82670bec3bf81330a3a0bf475347df88be397476547bb8cae11ca3c6c78d1c891e3e7608eab0bfe3b1a3c6c5ff1c651e0e75d85cd1d2d1df61588e968edf480c39b476d9d3608dc36f868d0d0a1b742ef8ecb0b9a35ba3b0d2970efd1d2637985cd1ae11d0e36f86db0dc20d043798cb68e771b7c36e86e11dca3ae477d918706822df4776441f8712107a323c6df0db61b7469983d30c5a34e21b5c6db0dba175c323426588d61b9437181d30b0e167436f86db0dba1b846578d651abe09941b58eac8e5b0aac8f747298db61b749424725832248522fec6db0dba17f2390c8490fb51c7e129805101321d34423873700be00143c746659d2e4aa46f346359bda4aa475645fd8b96191a2fdc0992416040a02ec0990e9a1d44423883b0e6e1f4402e80070799165636f917c8ad7194436d86dd0dc23354315856a8b272c6c590862d165115ae37092331999155e372806d086e114436d86dd0dc2326464e862d192d107618284178bfe30a2207cebb255237f2206c76b0f221f6c206426980ce09a2206c341055a019c2b5436188ea0ae41e6426d860a27a2134c0b5060a4942133cea71df61a3434286dd0dc23b942ef82478b9a332a11bc2271db1063e1bc8ec082e73bbc34686850db61b842ef9243199d04ce17e8ea0816702643a688470fc211ca057c37d1ce501be2f4864e804f1b8436e827f00461b7c21840158db61b740578015014a026c05380271c9e377c72c8b73250a487a013c015014e026c05280270dbe1b74370806f0382070c0599249026605a40c781731dae3bb477d834116f905ce0c78133002a026c05380b3249201bc0e086df0db61b743708237196632dc0b986f30e4905ce36d81330dc21b7c11b8cb7004e005405280a7016605a403781bf1c8a3bd40b98ca5097e157477c8595195d05ce013806f037e005405280a7016605a477a8ee7038605ca11bc18f004e005405280a7016605a4099809b249201bc0e181c1037e))))) (q (q (q (ReplayFast.packedGroup 6 0x542028dc6800b0244002927c81230014057800502661014048416983e6088a0b3c3790bf1024600b80050dc604cc3b4809102ce0d040b481710dca1b7c34886850db6018c0f781750b4215fc0e683db062609120f7c7690dc6059c0b886e50dbe1a1436d868f00c605d42d0857f09aa044c2fc828706fe3a020bac6df0db64a420b8c16704ce091c76241698dca1b7c36e86e1007e00f4918804324c2114c50d8a1f08262862048c229002d001644f80911d9a005c3b48ead000a08dc2ff80151b8e39b437286e30dba3b4420383ff1da616842268ec90b1210d46724091913e05c40488169002e001477787691d66021c12f82cb1dd22df422e81ef013105a602981cd1c7502460028171002e1da412f816902ea082c44f80910ed2021c37286df0d0a1b6c371868f0596194413585ff081a21244148637050e172c120801b00c6101c2d0857f0226470a135d1f51d01082e3b4898d1ccd05d644f80170ed2097c0b8800502d2021c0ba8341059607bc1f986dd0dc21e7c04c805711b617fc77341ef8e9e21243c882c5050245440f585e90481063e1ed84d482eb1da40438ebb1d6a118c0ba83f31d6105d636f86db00ae0e2404c874d0ea2211c41d87e10fa20b2c328836082d31da404380150dba1b846eb8dc308c617fc1a088db081a21243a787cf01322d3c0b48dcb0cd600543b48dc3068217fc36e86e119a2176c2b5416988c60e2433586e10dba236c36d8cd519a218ac1e74005802e005436d86dd0e523974325864f0ca2172c0028dc71d9a39b43ef8ed116e63b2c02b8389079e1f3442387e108ea11cc2c484351da60ff47644005802e1b6c36e81710c9e172c32586511cba1ca43b4825f0dbe00147598ee916fa3b84156805708b202643a68751108e20ec3f087d108ea0ae41e94005802e1b6c36e81710c9e172c32586511cba1ca43b4825f031e082c162828107da0ab4207800502d239dc73880a10712378c1e792930f9e398442481ef0f2245420b4c2ad05021ca472e820b0db61b7432785cb056e02ac04e816908320e240f791510f321f5c1e7400586820ab4140820b0ca202643a6874f108e21243f0876b0f2209ac8a88011000a07bc0ba8413193a11cc20cce91052e37da207ce5d00a6015c0e68e3887db082c3b48e671d6a3ac4055805707120f3c3e688470fc211d42398589086a3adc1fe8eae84cb099473b80a11bc50996055809d1bed082e22f84571dc5063e00a8dc3169e373c6e582ad08ae015c1c4922a82e3005c3b4825f002a1b7c34286dd0d1e063c6e38ecd1d5a39b476b84610a3a099411b80870bfe2444658820b08d63b2c20f87dd0fb620ec42487d10e9e026404e8ded02e200f4031814f1da6133c25e864684cb3b5c23080151b8e39b43b487291cba3b445b98ecb04ca161c02b838901321d3c3a9884910561f6c40284190aca10d426184bd1d9238dc7698043029e018a0c7c18f04c30dec739418f802e1da495592e70a3a063c3a1837b1d01063e1bd8e66802f063c00b926c831f005c0c78261038600546e38ebd1d3610141278ed7054a01540338ed1081e1d4441d878b037e38dc1808edb046509860c7801724f9063e13081c3031d05ce36d817306c631020c7c017031e005c1f64417802a370c8b387431ba9098600b80af002e107436e86e104c2073420b827b0aae18d41bc8e688c6b0df4348868506321b6c3708e991d8e4ad48de86150c6a3074617807f0c5218b461585e9135d18d63bf86db02d60d8c502807f1881105e348868506321b7437085f906fa39947338e811c5a0c1420b45f98f1e46f22afc24923d9155e36e86e1240e09ea1f6c37907d902be0578ec0883b1b7436d925e881f02b422d809887f31d4c04c4261802e0fb4130876087db2be476242618a3a091e1be8e7e826700540998dc482cf45b4755413386fa36f200bc0150d221a1436d86dd0dc21a3c00b8e511cae36ec725806b00aa0ac409987d91cbe39ec954827b08c639246ef82810066059c64e80a1013a396494c8e470aa61bcc0df8403063238a472d84d3060a12fc62d4167802a36ec21c84371ca60fe472c4133856e329a00bc133002a371c1f980168267005c00a813307e63732099caa10c5e005c37286910d0a04cc18c81670386098473d92a9036e091c1f68067002a1b7c36e8dc11b72375c6de8dbf1b66015418284630066064404e8a112472104c50542478dc21b74130827b05024aa473d8aa1048e005a130c6910d0a04cc18c8aa104c2005a143c5ff237909861f9841c82cf1a44342813306322a8400b83c90dba1b840b38e7b255209ec140824707da005436f86db1b8236e46eb91671baa0c143c1424780ce0fcc659416782ce0d0439d824682cf3aec74b8e33060a32d2099caa1002e06fc0e6813307da059a123c6df0dba1b846148c210bfe09820b3c0150dca375c8b38dd51b7a1d0c6e192a9036e1c946d94133839a06fc550862f002e0f24372929702ce4aa422881b70266091a0b3c0670dba1b840b3834104ce3bec73f8ef308c617fc20680ab10921d3c46d809884cf14743a18c96848f1dfc0b9816b1409059e37186e50b3a1b7c36d86e11d6a399c0b38eb90b0e31746b28369195d05ce36f86dd0dc230a461084131839005e033922315421e7c31781731d9a3a6c11b8ecb1db60e242e682471c6e) (ReplayFast.packedGroup 6 0x20d635286d090671864494483181d60bca417c5af0b5a0092416c4e30da120ae2118024905313a425284a301860e7c413c1bb08aa074c2358590904319ec376481b8d021bb240cd24f068d204e07682f6902303340ce48098db61bb2403c8030c5e1f62402c7b70c121f62400c3490fef493c3b847f184e612c23f3c69d0dd91f7e13982468fb70b441a447d980ce01943e8c1db03351f3624285248f931b0c20f47c78a820d823e2c04901050db61a0836c8f7b10b4218838d22e51ee692087ce8f5b1a8434e82248f3f16c4143409f813e10e401a87248f3315240dd4797805e0f3c3b7c76f06c91e467be843d212d1e3e01e80828f1b0bfc080459f8a2616662cf86e90b311e2e18281008f13028401a843d00e904862dc81208f0f1e1c22d8465223d1e1e898845922411e0e35086ec872f15343764395872e0e5434c4403880605723bfc2d504c91df633186ec8ef7006403147798c7e0ae23b9c40702b91db62a586ec8cdb19b4376476b81e603ec05d82648ec313cc24491d28ebf0e141e6475b8b560fb211cc30102ea47e411c472b8e5611c23acc2d106851d5633386ec8ea745fc11147518d361bb23a7c4c302111d3631a85348c73159431c4749870a0f3a3a1c6c3082d0e4618084b923f205d21c7c391071e1a6239dc05b13ce05d2398c71122e11cb638a91548e53054490e4317824e05d2187c30f0d160c5a393d227079d08ae234822a8e4b019464e472381c645aa387c06922a1104622d84108e1b154c5604269856209a2385c065251d1c26932879680bf014402f405b80a2016a119c055046501d6032807480ef019403b43d180ae0f421e7c057079d01c60328070883701ac20d43cd80ae0f321eac05707a90f4e02b83d28477015411d423580aa08d211cc0550471042602981088207014c081410580a60412083c053020d01ce03280728e0f210c41a46d99086206233ec8430fed19e642587728ccb20ec3c34647908e1cc231bc7c70f8918d63e387b88c5f1f1c3bd460f90262042306c8131001182e40987f08c13204c3bc45fd905e20822fcc82f10351476427851c8b931ef4404456b8f7a1f9a2b2c8071059155e40387888a7720ac402453990561eb229bc8490f9114d641c86788a6720dc33c451d906219e225cc0550e5904060298100896f00f403144b58d7a4742259c6db23a90bde35082f689631b74305441f8db61c3a20ec6db0e19106636d870886ab1b841aa44178db61c1a20ac6db0e15103e34f84b2881b1b7c29a43ed8dba183a1b5c6df0a6d0d8636f853886b71b7c29943578d3a17221a9c69f09710be634f84b485eb1a7c25842f38d3e12da15cc6dd0c190a1e36e860884d71a8417a42678d420be2132c6a105e50986370835a84bf1b841ab42478dc20d4a11bc6df0a7508a63509180802b00546eb420b802a37520f7c0151ba105ce00a8dce82e300546e54167802a37120aac0151b8504ce00a8dc0824316dc01240cf8e3a1bb2057c30113d102660208062812300fc413401788f21132002c005037a005c93e801706f2390201bc0b10242040200bc017000a07143488685019d005e00281bd002d00ce36e86e104fd005e00280171d9a00546e381331cda3a6c0b28afd038a1a4434283190dca19f436f86e30dba1b84347806300664aa413f801f031607240dd8ed702aa3b4c36c859b09a60c048a0858518e500ce00a8dc70266018c08f806b02ca2bf474d81c501221a44342831915e21df475685ff046e1ca47688b7308ae02643a8883b0ebe1e2c18080330201005e00281c50d221a1418c801702664aac317816515e2018c08f80af23ee4aa414082cb080a194401b8260815f00140e286910d0a0c64955816515e20714165816708f202ba099c03f0265059e00b816515e2071437283ff089a02be057826082671b9436f86e1250d02be3bf878d082605cc1828e970bfe3aa201bc06b04ca1dfc04884150826486c04c80370e9a000c4238c9d0fc211cc6fb409180a60154718403781321d343a8884710761f843af847302020c14752403380aa1b6c36e80111c1608ea00bc16515e2071400a86df0db637046e68dbd1b720154158806b060a005c6eb84630bfe370c8fb8e7b25520a046df8db3013a00cc64e8413039231a43798dd4802f01ac02a80150dba1b843948dcf169e115c04c875110761e2c2fe823b03d607c413f8dc2800b00149368005002e1da41b587d8800b00dc00b8005015e3af43b48ead1d9a1a4434286dd037e0c4c04382370bfe0244744829b050609545404091846e1b8c75e80151b8e19f434286dd008207cc03182430bd202440ab8ed10db2195c89f8daa815f00546e387690d221a1405782c5053e00f40a580cf8626494c1224037806e001400b87690d221a140df831302ce1a443428313010f175c1224037800a005c3b4825f0d221a140998087006e033c05782c505020a7c01e814b00c6047c189823f03d645443c9883b0ebe05c41438e3b25b205d6029921282e339140298832819f1da400a8dd70386105a01bc005002e1da400a867d0dbe1a4434286e11b8602bc7428171007a052c0318e33023e054402980b5259a484c17983131c1a1d6c01b82ed108e2e945d3875902d6033a0b8c017000a00543b48dc3015e4a0a099c36b002d02be34886850082478c0a583128123)) (q (ReplayFast.packedGroup 6 0x9410086d30e393a7e373816504ba1c5c012820104de1a8c0e281bd1d3e470c368883f0f6247443098bb9125230228e8cbbb125230528e1cc070c26304a74fc4db1d3e46f40ad83f3224146f627484dd17c93bde3378e5c9cf339e42c38ef69fdb071c7f691a70cb6192a54cc337153146e6609832995320ca45d751a78e2639727f6c6ed0cf6105492f4ee189423fb42c28fd29d3f13a4275897c9cbb397460186111809397630c86131821370e3708e5c8eaf029c3ab40af84a602ba427c491109d362622d8d8886db13dc6e142ad855a0db2727c3391c9d38a62a08e28841b00b41064dbd88ce36f25d2c48717491c3e156870e882302ac208470d81fa1c32385c0290e1528ae2a28a2a9caf14fc7704e4d8a9e3a7a01bc053006d009e033806b1cae01a40138e4ca33b1b7c370818b00421b7421881c70009460616b82468cff174c33f44fb8e3213ea71fc7131c7d45f638891a6908f10b421580230732211c13e5171830245be206869706b145b603380690fb545ae236858aa2cf1a2c1234ee183023b828a8c2dd0621453e27982f4a26317ac41951218a02134202ec05d0002003c3b7511b83e6090a860c9e706c9426e34b8314a12f0b5c1aa500f870a0f42729c6050c9107c60f88e529e1f076c7e74f078aee03ea782c71508293bee02580f89df33be477d861b0c3233aa77dcef91b32187c6794ef98c2218543098cec9de72da430e8d269ddf3a2478a81251e193bb62a2840e9b531acc35486af1b5104e6744813102723c12775c0cd193101c601480709dd3162423a4ee783da0ac41194ee583ea088a770c48b08193b762da80249db71a948a786f49db307ec13c4071813601c402d4ed784021a64303827e9da304ec051805a9d9b16dc21182869d9715244c64d1984e60a6a33fc6870cfe1a3434981ff83fe0902270c4e109ca139c68c42358b9a08d2764c54f03753b1e2a582f29d8b12142514ec38fd620342c84ec18e261bb275fc4c302053af636583189d771a4c1794eb78c560d9c6b84eb38d2e3ac634584d89b871b2c6e14eaf8fa648a48c1922d0016040a756c6930d0e1352755c6a122b53aa62d483569d4f0ac41364ea58d4a1bd2750c425050d3a7e03f845485db0bb42e14e9d86be076c0668fce9d37030c74cc1d302b13a5e0178365074a14dc39c4e958906128a3cbc3850f2d0936124824d1e593a4e0988f0e9d2304a47824e8d9e1e04947834e89827604dc0968fc09d0f08ec8fc81089d0718dc42b4e8185220b1273dc5430dd939ce10c8c3504c939c68cc880a9cdf17b411247ad8f5a0a7a3abc73d0fa61d5c1e640af825a02ba736c27f1cd30b741aa4235856608d2733c0f701e2153417a4e65888e39861c684289cbf07fc11f4e5d8102456c0424e5b892639561cd86989ca70aac11d4e4f866a0cbc54e46038c061a62725c339130d180e301839b0855391e11e83109337391c4cd893f019628b24cdc0c7019a266a723c97713f603245e84e4585a605ac8ce4e438a4239063fd819a9c7f190471dc6c1082d38e635386d09c6f1b2c34c4e318a16474a717c5490b3938b68f986f49c5310942294e278d96133a711c2db01b60bda70fc5590a3d386e09d81410b21386603f829c9c2f0eac1de80249c2b01240444e1180521c92706c50f2355382e81182fd201d38160648de289671b042594dffa0420c048604dfd81fe400c09d8f169bf713fc6174df78a2246aa27dc4fb185d37c623b85a08a6714cc30584a29bdf153c2284ded8a1a103a6f5c6250ded379e363818e9bc7120c27084a49bbf00a402d4ddd8a061c446174dd78a0630ba6eac5590a41374682f909103223e8a6e7c49106c1373638388529b9707ec1204dc793ce04026e2c0490109370e089848905ea0f9426a42018402080c34c4dc1a286138c2aa8dbf8ffa20342c64dbd8b9a0f4a6ddc54101f5083612681ed041936e607182669b6704bc0834d898b0615a26bbcd770b06162484e4d77a236161c84d4d718d5a1bda6b7c2911acb07d413b4d43804232dc8a580f2909b213441e4cf187ae00923b7c76f079933967a8812f1e713386631852099ab17fc20d4071a51201c2058c0b1016a3cea2fdc0530bf533360278024996f16cc65ac6c90d3118c690c81068ac7158c31886f49967153c03f81ba99630bfc8054caf890613742524c9989063262653c55d194b49c464ec58d0c1e215264cc4dd24e212943f68852992f0d9c8da4c9581be09aa640c0e704d531a6345826a9257151417a40fb8922103207ac0fb003203d2490c679101922461d98352906731a44908891125617cc4194c69912217c44954c618916474a62ec48b05e930ee34d87170dd930d634a8356985f1af48d54c298a7e122c2074c218aba49c41bd858c983b0ecc1794ba58ac2149a5c9c48b05e52df610c82f6904f01fc4134b7385ae09aa5a7c11315fb1b2c26c4af985aa286a578c6cb06252b0624482f895430ee41a94a5f8e363292522c489081d224619b88909457141417a4a1f877e0d5a50dc6cb02260c4a505c2190451281e1398358940b137c4f4c4a5135f182c42286d0931b1c6c376492986c60d1a488c541084a0d6a46dc543108d213e36581130a02134a425c80d0b152126365811309ee134a423c1810819210e2ac85229077019c03587cd1073121441bd1b90ffd) (q (ReplayFast.packedGroup 6 0x1c5c16587c887c724f45fc83e30c222fea1f1cbf9176e0974389871717fe2ff41b186a5068e18d442b83e30ded24f6400893d0c2647b438b8630927b35fc30c8d8b0e2e06161988d8c80bb00c40c285410dbe061c3f3805c8f93097432587c9127a1f6c3db86090c22293c68b8d93019a0d8c0cc837f1fbd24f63088cbc8f9334545268d8f1976362c06683631fbe19547f24667876a0d5a1f1c62d0bc22fda02ec1c70a821b7c02e847907c518c61988d8280bb017440043e3a3da06566bf86191b15017622a89f112763b7c0e28433050206f43768dc900c601749468613133504e6029863080ef032c066893c80bb376470480551b6900c60c2842100620f8c0c381c513e23b7c0e3893b1bea01dc0ca84790bca1f2472983df0be206f4202840102b604e402e8eef251a18444cf419597a6199c062c61117a901de6fa818713e224ec0e381c507c610fc03b84790bca394c2f881bd0e3a107c34386c506ae0a44202840102b60654062405d880a10047868ff11ea23f6c7f18fc71fde3f547f3805101360ac40938469098601723e4c3eb0802134203bcdf5030e27c449d81c71dbe07141f1816504ba102c23c85e51ca637842f88e2b083e1f240de86c5237a101420080769c57184460c8bbd181a18b42d38601104a18d4933830f176137860e28165177630446058e2b182613a435386d1107e1ec46f04e2b93fa1c440de8c1503b60d8c31590949beb061c0e38df507c538761988d289beb27c449d847923ce11ac72e8df51dbe07143098e03019a38743088d9f063e0c3c63d4e1d8c261c440de864b03b63f647eb8fcf0de638463088da09beb05948ea80cd1bea3fb42748a209beb475438881bd1bea076c7e786191987330c1b18d9c9beb36b466883631e1d37861a482d3061e2eba6e9c61314d32b7c1998d1e8dab18446cf43e38a8211541f186d5076a37848f34a03865a2b7a36ac3e30a8211541da86d4934f19a42e382a08dab27c449d81c5073e14c40b286df037a37d46e98a690daa1c743618a03134e05bc70149a782de475236ac6d50d7a1afc0ae89a7251a3f0418d832f09ba2602534c39f0e2e38443098a691b9205bc727893e9c230e7c5348dc902de393c4a049a78c26266c7e084eb09ba269a6face5d1bc327c433482a103ea08926e9c6e714ad37260ae83fd02b129a626d84e909d605744e0861313890f8e13781890a82115421083b7004905be06683e28063061c4f8803102de29a26dbcc47064a347a534c5410dbe11e43f391e682df061c4f88031127605ba510c0cd0ea12516500832513dd05be29885410dbe11e40de882102dd1d460ed8591124206620b7c1c7083a1d443f3816e818b28ec062416f838a05bc0e38e5d140610044a28a211411295e100827e82df05bc26c441d883a10543608e52947703340ed8fcd06f23f3a4a2c945144303340ed8fd49413380c30c8a56940713a426e8d490c26354a4f8c01b04fd265e35c8414928b29a45108a3b06c61574884493b817203e23f9cbb1064a305a3a2c66f0bc2193a018c1850a8211540c386df086600c209cc13913421c2e271899687c712a43f9862f03b606620cac4eb1ddd031649d831f128901de0ad8e9c8063071c0e282810dda1a6c341867b13e201dc13f801f03f603e418c81bd1bc237d40188e11032a28c418f8a0880ef071c0e2828104fe007c0fd80f9037a37846fa803101960334062870b00ee1d148fe8a031cf20f8c1fe8dc91ba63afc6db4a039d463b3c3c58e3c93e3071c376867b082a0a0433d8683038e071413f801f03f603e418c81bd1bea37840188e11032a280c4f889ef06d23b3c2c38ed49c2339d473e8e6b1c56398c050845b00a60ac43924e0f876e1152701c6111bf3184c52c4df59c4238742c38e029bc337d46fc85871bc136d67108e1d1c2638246da845b01420ac470841858a6205942a084210dbe097403682950526111c221807d030a383c37381871dae32e640091eb1dee479440887710c26493c3ed8cb8a3db18443098d809c1f1b7c376869d030e200470791eb9a26184c68a4e0f82ca1a7412e8ef71c1e03348f2c6131495383e0e3827f003e06f407c8e031c260df47074ef7949a3bdc65d480197ea184c5fc4185852a01b429886df030a061c400869d1daf0d5c34a86871dad327e59c86f69003059412e865923ca184c5168801193d479e68e91da9cf339e42c185891cf947966508a2f10030b4440087d09a3b18443098d1ca3b7349c7f5c6191a3519665e8861317a5061614a81850cb13f067ea8feb0b0e3fba74fc5f10e3906161ab8203030a009274eceef12fa0c944b8465985260a5474f81850502071c07c8e9d1f8207140de802503f6476c30886130cb229628edd1d50cb303340ed82a71fa619647e651d594ae18645304fc1838e0a043288717038a06f401281fb1f82184c15391c38662296a7e0c2a70abf0cc453142a7819a076c7e98fd71f823f347e58fc91f9e116c02982a7015a157a77bc0cd05a220040ce4e9d838e1b7c37686830cf63bdc0c381c5037a00940fd8319238618443098c7b14b23a7466251c38d36469e1988fed9b5618646cd4ef7838e3b8633d841500df01bc3374e9f8a621b7c0c28e9e9aef136c77085830b1235dc2508fd69dc33b8488b858521313a7e14980f91fda3bdc37391a71d3e) (ReplayFast.packedGroup 6 0x39e68d0880a9cc7398c2184e759c86184c3658beb18122fd45d58e6b8ab2076c1b390929c87184c5f58bf5180e390c5ee4e63854209bc2f78e2a9c87076c6e04e3d866e2a4a715c01d0449351623d87bc854f00c42188021037a07141a7835102ca007407c838d07360e64370840b050201b414a844308920d5c6a38d551c060a9c6a287171abf184c7088d211a2628b46af8d0a9c23384440891c29c231dc48d087cd066235aa701c71b0b390a9e6aa8d450dce1c5c34c82a71a1a28bc68a8d2b1abf1f443fd8842854f19442af82a70bb2372a153c811054e1dc46af91a10f9936de3fd88109aab1c4c41084149a8f3514389871b1aaa19643098beb181227ec6a38bf49aab2f4c5f689fd17f230546a3c48503b615647214d459dc21bb2691c61317e91d363418354806315043a680309a030cb45894cc5865a2c423edc613198d1d3603f874d02f61f6a652ca99182528760bd8a1c99430cb45704a1d8e9a01fc2a087db837206dc20680bd13e21d660f080f68e9b01fc2a084a7830206dc206869703820d52018c54104ba00c420680fb0d021a4c2fb84a710021d3406287591c7a34723accca11a4e34ac1b187590c6a215c3e486191a46179468d40c5818a2f4a3a6c54101f6103434086930bee20043a68a1d0fb61c4471e8dd28fb728742a0840d0d12105c72986111a3a178c3ed4a1d943a1c4470e4a1d8a8210346938689082e394c30c8d1b0bc63872400c5410dbe3b043a688011a2e1c5c6e98ca504fd26be3098d0090031b7c2a0825d194234ac68183630eb218d442b9271131a34523a6ce3d0cb1129e01885f70a82103424c86930d02120407d86df094e26bc400874d1c7a28725dbc5a70c5a180250ec6ed1c26184c38c8d47134e18441b18cc4934f184c708474d8a821b7c1f1827f03ea0d5c22389a70dd90f8e68b871b0e2e184c3188717143a0f8c12e8bb7019a17a43a64bb78662326452ec363198d28761988d488e9b297450e83630e9920064008bb699a307d41ab48018842345c38d88010cf60094652c1f506ae111c4d348018c2630244008bb913f62f7452ac55d09ba0d8c0ed8ca4935f17dc2a0840d0d261a0436f8cd11d8226bc3888e3d1c251d3650e8a5505a21d642d386b30e99334636f8541081a1a0434985f71d822ede71e8e5c935f1b7c2a0881b0819129e01885f70a82103424c869301f6108412e89af176e302c66184a70e32380c0fa8667234d129e2a0803101f6103424086930bee26bc5db8c0b04ba330c71e825d094d182e30588451069330e38d87171ae236dc93983630eb218d442b92710309302e3408d16894f129c605819523aa033464c8cba9817330c60583630c323342654c4dd019a076c7618cae894f32a46aa8363094d2ede4d786930d022eda65ec4770a22165a5dbcd170e261c445db4bbb839605725dbce3d234d1e9e30c8d7e894f351451c8ca9019a0b441a187b30f4e1fb417785c1094d26be24c8693090210845dd89fd17c238ac60a86af176e2fe48ab871b0e3232f46098e5d03ea137c1ab839f135e128a5dbcbe109ba30545f0855d06c6076c64e8bb69c57126434986810842345c3898e5d0cf638ac0124e3d84fe38ae0fa86669a2f150436f86ec8bef150420684990d2e1a4c34080fb0dbe09bc1aa86ed0bee345c38d87190842380c012867b1c270cc436ac6130da9380e012867b234d36de1988d529a2f09bc6db84211c06384c68b8d1c9c27349c012867b1fd5380e6db8e0306ba10847098d171a8f184c8f68d471c5603343088a589c5732647084d478c2618446a34e13804a19ec709836f1c4b0c6c6374e1386ba4754066836f1c25388602784549c27315464c831b1919380e1b887110842380c68b86130662382618d8c7c9c070cc46fac31b191536de389871708420d74012867b06de37243098db71bc30f8c318833114b63bac6a44dc99b6a34a41928c489b6b35c40c283311b6928461928a109b6b298c7758d529ae30cc46d745f78a82103413784990d2617dc2108cbc9a2f19ec0124cbd804a19ec72e4bb7982a49c45f045f78dbe150420686810dda1a5c1aa826f09321a4c07d84210e361c4c38b85f70842184c012836f0cf6267e6038325175519ee1e1865584360d5a2fbc35d17f227f45e98c1517c200940e081db1932157403e903903263e0a018c16500620174373871b0e2a1c643258187038a27c40e3893b0cf6195430881650c9607140e389f11276195429886df133e295c2fb87db866234b22fbc25d06621a8c66b8a6705a21f6c1b180cd0f663f942fb862d0e0e369c18d84830d921b1c62c499f866236c232acedf197a24f470e833114c6334c06683631fca19541658fde927b0cc46d5467b84ba397449e8611133d0f8e1988da280bb2edc0c389f112761b7c2a081c51dbe01740e383e30c9619ec3764c558636315265ec31b061e323233dc6830cf60c6434e8cbd0c26380c7088d17019a347265ec69d23aa32ec65e8d17019a3faa68bce211c261bcc7124cbd99a232246938369019a384a65dcd9d181718646d64bb78a821b7c02e87e71cb9267e60b899b866e2a6a49ecbbb182a474460883630c6a215c3e485e518151f263158d7087c7150420e805d88f606f42ce403182ca00c402e8187038a27c476f81c712760f8c3e4833106360c3c63947c98e22)))) (q (q (ReplayFast.packedGroup 6 0x2a64059861104ba30645f7848503b20cdc8a48835107e1fac40e84a3176e0e7c7548c0c83b3136c26f84ed17c6269c4bd40b38c2230645fd8bef11761a94274855918de18343fe8855101a3a942b1858d0b1618cc0ec80b295332a6437d49a789a211dc0df859e8e5b071418946fb982e184460946538df6194c39683310c2234b2396c6fb06621cb241cc67709491cb6329872d0c22299a396c6530df6184406686e10d3a1cb42058d911af2269c41c86c31aae2f868a191a3195d20e641c841e934f0dc418d8c8e9073179472946fb8ca61bec4d3840b0dc21a7439688390d861b1468781db0c222fbc6e08be2907320e420f837117c1343e1928ba897c30c943088bb090731a743708e53086216a430883990d320b741928bb08df7184460b46538dc21a743968be11c3a1b8434e872d17c2157c370869d0e5a2f8419886e10d3a1cb45f080cd107236346ba8d0f1976347434586870d861bec1aa867b1aa624ec2aa8ca90ca63fca68ec41f0d3a1b8472984310b520e6434c82dd1be9343e20e8cbb86e237d25f0c69d0dc2102c5fc8c1313fa076c5f086c30862396c532c2dd0651291e4ec816f14b128263088e13141120e649e8c10832b39740ca8d1d23da18446fc80cd0daa184c2748da1107235a20cad1db032a32ec6878a4714ca0a9c5314d0f819a18647f68d67106e367265dcdad1ae6349c6d5883798de1214274883694b3397470991a69413184c60249a78c2227fa3fdc16506a91e9e38c86e9144209bc2058d0f08aa01b43d38e5d23da34744d386110c2629646b480cd0ff51e9e72e91db197634943d38db518de200c3178a09019a38b60ed819e9b6b18646b34d2594c2362c6b98d270ff7076c63787fb033d343e22383b71a4520e641c8c6e9a1b18446868d251a1e1ab45db85591c59365e3088d929b1f15646378c631a571ab431586f493b300c40b78d2b13b2110c650c5f1086200741378ca09a671af427f84ce9943089444f82a093b31ba4218838d08aa461c510864b08620e6c1378399071a008400e80f900da0a54149835713b131561b7831293b31c6434d86e10dae1b4c267869905ba276411f85df1b1e39724ecc23f0bbe397469989d9194203340ed8c55195e46a40cf4d2b806205bc34d86e10dda11246954d8fa3da269c3098d1d0c2235a46cb8a590ab218b40668ff29a4f29840668d269b0f0cb418d8ab29aef0cb418d8ab69a67361c5838d15149a363c6c5862b058203347f049d9865a2762695c431003a09bc2f88d23844a348616582a09a270ac40574d0d8c5218b46924cfd8ab2157467e4a218d361c44218839907362882685c32d162931be2428e1e854f121470f84e9054d312624a8698975f0fec2cb4a4397da2fe46098c15090a13a470f91a3094528ee549833717f928e624a811915f91c961988d74854f1a9474e416f806210c41cd838d02de0a9c14883570be61c9451d836f147128ee1378e6d14733514309831b065a2ab2510c6b914411d16218838d052627da153c16f006210c41c6839b07321b84153869d06ae0a5451686e9088219bc3a28a210d161c0c1aa4a218dc22882516c75508a90a9e13780310862007411282a694431a641a5841493f307040df8eb106a927de23c84548dcf0c6c62446318dc20dcc6aa42a78dc209bc0188431003a0a9c0b78399230e102c150806d088611243a686e703a607040df83551cda1a2c26c89f5128a184c31889af8c2627e46858d1f1b8226ba4a2ce1d030a1dd63ba89f68dcf102c018918708620e641cd838d0042007407c816f0dc209bc15382a1088611243a6843303a20d741a5837306de072c03786e70c2618c453486511aee39f42ec91448dcf061470e865108661b9c6b88945142328445314945819a076c73a8c991fae45142ac86c71a6501be510806f0d32348c4a28e4303b6184c3638beb1812193c60085590c5a42ba510cbed13fa2fe46018c150ab2076c83e85c12139074613786e11cda35540e88a371442184c5168d131b0a360c63583670672378408889b2945b28ec5168d0b1a4239ac6234a21944234546c68d8f18de0d9c19c8db5022226d2510ca211a5631246868e6b145d28de51b899f8c26267a51bcbed13fa2fe45d78e6b18291d36370871b1c061bb40e0874c93f3184c3ba8a4314b6370451b4775819a067c3ba87ed195e0cc418d8c5893ef291c5318dc1147127d65f089f51c8627e24facbe11c8627dc5008dc113e92f865f68bf9182637045f04e7da38639d606681db1fae3f447e68fcb1fa6116c02b82a51cdf02b40594d7789b237826a2c32d06622c8a373c69900df1b9c0374a3b9476470a510ca3b0abd1c966528613180e1bae19b8a94854f30ec2248e6f054105be0188431071a0e6c1cc86e1230e102c140816506a20d3c0de82a705260a446a283570be627cc23c803b86ae10cc22a86eb0d3205bc6e9816f0d46008400e80f90c2618c46bb865f0076290c52d8e9d0f9905be010801d01f2387432f855f030a00ee0668d7703b628840b78f3d1fa23f5c7ec8fcf1f92028401d805708ca0ad439249f38042007407c838d07360e64205847908aa1bac34c86a31cfa3b0c73a89f713e627e47518a009d872f4c5f68bf918263a8e3e68d771d3b467c3684e7d8d8a1b0c8dc8e4312890a9e01882a71cc51d1622a86e90e89) (ReplayFast.packedGroup 6 0x71c0e583590d1613646e4441d8dc230ec218838d0732461c205824704be1a0c34581c500ba136422a818500da1dd40ed8a1087c706543708c3b00620f8c1b7899f23710f8e31886e11876091c12f82dd037a28da1d1c32d13b907460e3824680bb1b8402e4195806215040c3916e80ef374c70e405d888619b414e403b8c262f42018c03b0ff600ec3ac803080772874018c03100761fea018c05d0a821b7c018803b00ee06540e8869d1319065603b819503a30e8c1f181d10e890f8e308887c83a3019c03288110ee21844927916d11bd065634e825d0bda3b040ca81d111ee234c438880522d907460e8833110fd0746033806510221dc4927916d066223820cac067117e22ac0ca836310321dc20cac86b0fb222d203bc06700ca22e443d88fb11ba01be40887f722d90176018806f00ee150438d805d22ae1032037c03100de01de03b86130c22249203bc92d0c32248a037c031007615040378077081a03ec24086810d2620040ca83e303a10656018825d1172330c605407784ba019c0328cb913e224ec0de81c7032a074403b861311f101de3098879124e01dc46c41d18c2622da0cac931117221ec47d88dd00ef076c06683631f9d01be2a0871300de302c206406f8dbe15040e38d54807700c4370803b0a8e34940ca806f08f601da0cac03b0bee151c370869d0dda1c6c20580311a4a06542b183a2832b019c0328913117221ec47d80c59b6e1f32037c03b0a8e1b84692803100de01dc01d85470e9901be01d85470dc23494018806f00ef28240e888b880df00ec2a381bd1c0500ee3708031081610cc2fb803b0b7a1a74037843f0882110c2188021003a03e42028a2d0ca61114062807719423bda062c08b001e019c0328f6d1e763bfc74b80cb018e21c203bc69d088210fc22186e1145a0974205834f0bca0654419406f80761a742fb91870062019c032840b018a01bc32984450f96192c7bc841d0e3a3bdc77080770c5223fc49a86fb0f4d107603280671ef23dbc2f1841c8f9701bc329803b0d3a1b842248e9f0dd9194e01d85f71442194a20ec06700ca107441947a7922e2204066883a883b372c2e68f64818b00ec2fb803108160d3c03787a70dd2107422285f11dee1d141a7825d018a17944194195832a031630880c48f4f01bc01d869d0bee1b8437687a70ca61c723d3c5f100751d1630888fc888b22e41d1c6111179065647b8d0d11fd031649980c5122901be2f7803b8bee00ec22184791942296201dc06f0bee2964510864b0d3600ec8c3803100ce01943d38ee1089201dc7b98f790cae0b2c7b4406f807617dc8c380310ca201bc03bc08b001e000404a806700ca10cc22484451ede3dcc7bb8f6d08e61f9491492570f960f341d184bd09863dd47ab819501ea07a479d8f630b0e01dc45a4195811600040338065023e053c1b28efe80df00ec2fb86e10062019c032840b18761d14218839907360e343188455052a06541a581c106de357c03741d1866224ba0cac4310042007407c86e1187607441378e6d08620e648c380650816074c4fc89f5128a184c4d78918807717dc137834f1c8600ec52c87a7032a1124691419588163b8420e869b032900ee2fb8e751a8e11242fb81bd1c860d3c1a8826f0dc200c40338281004a398c14885f307360e642228449230e102c01d89f29a8f17dc1a786e10062019c032840b18763554218838d08aa0a4c6a38d5f9abe3bde48d8913126221ec47d892f019a20da2fbc1870bed3bbe2a5843f05ea123424584309dc31b843764ed78db61b0c34c4ed583b607544d94ecf8d8e177a761c48d0861307660e87fb1d3b3074721854b04de3a7403f8ea9095a3ac62008e4c9d53452c17a840f071a036606c8024895b0e34256802502fa06e24e3c339138d3a8e36b86ec9d3b09bc60e8e43229630747218e7d9c2639d601084309cd7072c1aa494183b62502399c7330b1934c62ae8d309b7f076c6df4e5b8662366a721c01d086120c62a583c110613076245854b081a05ec2a5848b081a061c4f88e130172307270fc711132d384e2a583b323a60bcc28680f09bf346941a4484b8ffa212a687c8551a5503de010801d01ed2a366878d2881670cdc5464031806202cc3fd4dc1865a2caa059c0b300621d626dac32518f536861968b169b2f0ed472647598a9e01fc3ac4d6983ce0cbc4e24d258d361c643764a47948e163268ec4930049343e3098d1e97db044c8904baf8c26368a319c331090a153c3708c3b081636346d785591c3e1ffc30687fd0fda21544068c97191618cc54cc58d094a291e0e980c3196518ce26d84eb09ba27143198d528eb310c4010801d02f21d62521c6b106ce1bda3acc1b90eb206da4eccbaf1c9925e63708979134f1a7403f854f1459207e5f6881f17a520a62a7882892f30ebc2184829907e21143f5860f105122ee242854f18de1ffc3fe87ed101a20a2413c1e7067225e240fcc13182a153c5fc8a4309d231bc41b839f0ffa030c4068826903b46943e640b3806202cc3fdc27f0e0f008c218416f892a0092059c0b302de27642b1c3310ac51bee2748d968c67044c268456383b218446a241d9865a2c9a062c4850b4e1ab45db881f10461c1c30682cf0ff61f32059c16f03b202cc06241d993fe18444fe40b3881605bc4ec8031148e194c37d91870866)) (q (ReplayFast.packedGroup 6 0x17bc3348c13180618845998e9d065119a601d803101e219a41988c1d087e37d2334c5ef007600c40788dc8865310fc19444ad8ab234c2078c69f0a9603c201dc5f3007503c638b8ee080bb122c718403b80621a7c370898d00761c1c650403b80621a7c2a589a70e0e207c0788bfd0062152c34f803b1dc23a7402e86691c3101762a5869f00ba2fc460d855914023b0c93481db05ea0bcc22a84db018601b42c68921033d00ee383803b01e300c4078869f0e261b843b640f18062207c76180f10f46207c38386130dc200c44a2807f1c86152c34f840b1ad6368c6c185591d3a017414f8e4d095a0b8c8bf918f048e1a8c0b2835d0df2318c42147a38c26238220ec9f5048d0bbe36485b50d3103c6309881f0e0e00c44708e9d1d8610fc704854b24d20bcc21f80c305ea1a7c02e845500da3b8472186e108161784334829b040e10c4010839b01e213dc3668699059e107417787a30f5245348d0860913fa27dc65c851f090e35324feca6b1c5a36524fbc5610ab23502470c707103e23845084707903e1c1c21649a78e263b82383c81f0e0e00c440f854b134e390c4fe807f095a27da4fec031103e390c8a58e7c93e30cdc54749d984f20d624d3c331103e2f024c6c545131925e60e38358928b0efc4d344ad895a3aa241dc5611a75209e34a8246903f00c4245853f030e1032373c61519d101de30a89448077185c59b403180ee00ec5e98031103e10c41cc839b0dcd207e03b803b1a5200ec03b833117a51b9e40c86e6807717cc01d48198d361b8416e86bf0d311eb64ec8278888b121c5b1403b80ee00ec222883b066225e430b8b6c888b184c2224563a32220d2222c07714d200ee03b803b103225e430b8b2e807700ec03bc5ef0be6111438986590ac6330c03b91b91cb6287422285630e2619643d64631890634da2b1c5ef088a1c4c32c8cc300ee24d4309861713e101de03b8630888b17cc50484450ac600c45f0871b103e304c5318d691c5d207e0188be10e360cc44fe88271c5d158e22280310ac6238440f49d98b5e334240fc40b1816207c6db82a71afe18845c2481f96fe18846b3463386622e6a2b1c0310ac625e4216456380621114319840b0ac6359c6ce8d9b054e35fa392cd45194918ce018840b088a28244ec881f230e18cc39245638816158c392818519d60a9c37d49d98abe27f247bc331180522ee370915a888b17cc22240778a9e01da222c0311176111434e871b1dc2151c2164445806222ec5f0844511ee151c70184310f7a00740f18080900b0ce44ba444591761c6c22289d91009111645d871b088a27662a3847b13b201da45dc5ef117532e631686ad0de925e603b803112f122ee45d89350662343245dc8bb066232e2662c32d160122ee66284451176184c60348bb8062102c03b807f1a8e22ec71e4d47866e2a42662ccc51a170cc46e04cc58c26302260ac337153d28262f78a08981735c460a4be188f610b2504cc0b0062351c3708a091b9210c41cc91870816342c6628621019a2dfc5c28be106362ddc5a284ff1c4d342e685842c9b930cc46dbcb9b0c42366a6afcb7f106e2e126aac6211665351e018818d00ee10b2691c61f180533ae30f8cf698170634661807700622384605818d198601dc6754d0d8c262842685c547187533ae30985f31421302e1988c0a998700c42164cb98c26342a650c5ef0f9527e62a389f898170634018842d00ee2f0649a88e191c210c25b4c47d0b3d2cc62ae86f48bf30cc450a45cf8bf2173a545c61316d100c62f7803094b315040c0840d0d261a5c8c6835506ae111c0e081b694771b2418a4a1d8c422e6a508c617172100c60188a11143a3314310832d150120e641c82ee946f1b2c08984d294431154036819e943b00c450e8a108b3b11ec2ce4a1d8c26185c1968a7c942324d4504cb330c42300a4fcc47b0b2d27d676c9150926b184c49a49f38d72105a4f8c31b168124be47b892e935f150c8b8499f873239524a2c61716bd2386011801d11c124ee30b8615165924d630b8b30925f24bc310861f16b524be5c6862319d523f65cd862319e923de30a86130c2e2d62470c39b071a22e610f8356916b2ccc3118bc690ff011c041483b8662185466d48198c2a2f02402c3310f95110651d8331088120061d18a008c6f18bc31b81db06b2091c0b2835d0fa20e0403682b705391fde37d8d9a8f9718543098cee8f5b0cc419440318bde00c23d3c32d15ad1dd619b8a8a8eb31c6c29e8ee08e9b12640c4840c8cb30dc43628414806317cc01845f78aba46ea018c5f70062196430983310df7187c67a46598bee00c432c8e5a8cdb360c26e8d488cb30cc430a8cee8ca71b8416e8cb68bef00c42228c030ac7187c5e34449872610aa222c6150c262f12018c541006245c403b4441865a2c2a20ec31b18cd065654e8321176501de2f78031032a01dc224829f083a071c218918f1c55107612382e31c8608921f1d167082901de018807708f6158c70140778dc230ec1f180770cb10f8e018819508620e34222845500da0e6431886e11876461c20583e3088210722b1c1bd0382097a222c01d0046110c3d6805c888311041ae81c703960d6434584d90c263782220c25f02ca184c708441d806210fc0ca841c887f0b741b78246883b10c41cc86310dc230ec8c3841d06ba) (q (ReplayFast.packedGroup 6 0x2012334cb6113ea19a4370854f01b203aa334cb6113ea1b842a780d90cd22d844fa80f50e22033c16b86e10a9e0364380881f0c22185c0cc8b79231a0bdc19c80df12d92de6370854f01b213a416b869d02ca1ffc5c68b788fff12143ff8e009743124c8af4b9d83ea08a25ccc32315552e5e05f811c972b1b0420c4b8da2c23b5a5c3ce710b192e162498ed6970332544da4b618bde27d407a8b610d9e1c72534c49307ae0e723ffca690ffd2d8e16b8c9496c317c42f7881e933b0cd44ce4b5b8c2a33e25a2c4930d312a3e2ac848505ae13a453487ff10a61e8c8e3816506ba425a534c7ed145a1292530c2d714b346341144a2d818609aa4f5c7ff0fda3b124e1c55d1a5525d6312864892e717c406748b5876a1132067c0cf116a033c1988076927717945cb48b5927622d245cc4850a411eb60898ebc8b531a742d48cb48f4712146ea41998b5e16b44cb40cf819e1b842a780d9103e0ed406787ad03321e8a418c3af06ad201677986110c2e2daa3d1c84b0e9b0c9419b8a888e03153c00e807b07861d42067c0f50e3a0ed4067421f837e4592078c32d12bd033e2a7869d0dc205e4516807b0f5a0d6434a82e3117100ee470824680630ee42f88a1d0dc2153406780d90062395c380821e80631b842a680cf01b2087c3b0854d0076270c3d180308077153417a8831007500c6067874d108e1b842a680d90062120434b848d091e03c44e18751023a0d4c4f584070802068c226840b14b220144b9897d176637f45f2497392e61aa4368883f107a1ff48cc914309922e9c07f8974900b20145f8855517c920164b98555100925ce19c897294b300c43348bf8943b0b5c504c0ed04d5033e2f880ce93fb27f45f9855517cd27f62ae855917b127d62f7821e819f15342f780ce93d70d544ecc1c10369270e2a686930d2e123450f918d034e1d424d3c4891dad265e470802502fa276249ec5551aad248649091070b12424a490c5850b06423a47ed091220a161c88448e185c60b94012441d85ba0dc4362841c806317c447080310e9a0cc418d8c3f0c2a322a470c0310e9a03d4388884b866220de18d832d15691d4621884528e9b05e41cd4701830203d4380919681e31a5c3498a1f0392463201dc03b0802465201dc03b01e2287a06cc69d1d8100c60188e5703020d32018c03101b21d343a888370c2a185c5b04837973a188c67b474d8e9a185c5d047a98912453a373c5551096450a10fc8e10c2a185c3088b5c830b014c91040d98772061401882e9066223f440f80d901d703ac6b98617170103ae30887a881b3153434e86e10dda20dc07586e70ab203641ab86d7043e0bd4171918f03ea12040b281a7048e1484229835d0c1a238442a86150c2e49c45a9481f903e185c8ee48fd8a9a1b8461d875100ef01dc47e484f8dae42b2423c54d01c214341a947a389b60d4a06cc54d0d2616bc2d680d905e506163d181850cd120de36b83528f4706142af46e7891213d417a418580621d442a681850dc230ec19886e6830b1b842a68c3b03091d462a6869d0dc21d548ca4031806207241a6c1cf232d00c6174803081eb1a7445d403181ea00c43a887a3069a184430a8b5c8f4700c42a680cf8d3a1b8406747518c2e03d21a6c54d0d3a1b841df86ed0dae3bbc17a835308aa069c1a646698c2e18445c3460382ca149207ac03101ea0ca21cdc2dd06e20d520ccc2dd06e2091a07ac03111c20ed401880f507360cc465d831b19160b743d6824681eb19a43a880310c060664779874d06621e8c30e8b9b0bc619145ca862b13d603340ed831b0bee2d145bb884f01ea07a47ec47a394c2349c0ed831b191217dc6a8884f065e270a2fbc4dd0bed19a619886688ea300c430181990816157c779874d0ea21e8c30e8b7f1736156463785e30c1a343c5ca47a38be236aa3a8cef30ea218744f580cd1abd1d4669388371ae5180e018860307361d4430e86328ea30e6c49e46038c06150c4d78a59108d180e018819911c2157c34e86e10a9e1bb4779874d0c061c723a6cdad0c3a2e72301c5e30816180c30e8b7f1b1e2e52301c5e3081635cc6d2855918de1ab430688550df2325c1ae8c8905ba1afc20e455f9b1618745c2434d8d261a5c8c68356833300c419487a3033224841dc80311cae14fc245840d02ca1a7c17982f50186136c3a6834d0abe0cc46d58cf508da1d421a6c6e10e221ae44cb8649069a180a3a6c53f09160bd426d82f3018600c472b840d02ca1d341cd855f0ea211ac22a80451c25248619889a6833300c419483b9006223843d1848b066206647188dae83331e8c245853f05e6030c17a80311cae1034198892102ca066430e8e311735066626d8dab14c2066427a850f0c5e35444e1881513e715748e741999b562984287819903ae270a490c48b1b1a38c44908d8a8f4700c419887a30651269e6c687110cb238923d1c7a3077e25161c6842e8f471e8c470c8e11243186c30e8b5a91c333cc3118b98903f36ac30e8b9a8737178c1cd47a98c3a2dfa3d1c54b1d860bd43d1861d0a162e6a3d1c50b1b551c1e33e87fe8cd317c46c646498e2227ca1cdc7110d72192420b43298652187430c8b8c865336643108b9881e310c4011821e80770e6c2184031807600c40788bc70bde348a078c031007617bc19885f30fed00c601d803101e2) (ReplayFast.packedGroup 6 0x38be2848eec9c5b11f433748098e2a2022712c339191533d60ed858c96b72d6c6d5861b19e92d6e3088b5a909b213441a4e1d8ab246d26b9cd371ae5384e0858314946f044c51b869715e13846344868b018126b64d690e906fe42426d4c36312fd358e0e081c7036d33f64fb8cfd1ac506ce0e081b29a630b745ec4b458d962d1265acda9196903c607883311a6135de10e8d769c13070484b47a78f4e2f2a637ccc517e127ae4f58c6e9c0707cc5ec4cb785aa32da6fec2cf04d537de2b680fa9beb18f425846738ce61be2624c6c718910a361908b488513073c1aa4285850a43447cc8289216d0a161428283051a3e4a142cf87050a42d265cc363068905fe0bf8cb89be3124471b4def83ea09f23c3c38d0049118623087869bdb008c0e38de18b2a00126eac3990851374e34b826a9b930c540e58310998716ac6614ba18d3a36b434e8d731741303e58e832d181d37061208bd89b6f33641af8c929b5b0b5471b4da5884211324a6c3411299344619b833912c118c619b8325156d0c7e18f86311a2136760bd840c9aef457c6b38d769b3332fc2ae8caa9b1f2adc1af8ac68e8f0d9c3a34d8b97ca35fe1968af481670cc405940bf862a02fc34c4d7781ae09aa6b9c6cb189135c61988a6c9ad3035c0124d6785b20b6c0124d3785be34da6afc1cd02c133862488ce09987330c2584d3785c200924f8c33113e133f62ae8d36934b33f44d24b3986c61be459c83469aab388c17b82d90049342e0bd81e1036930566858c149aa31b2c24a82e10d31353e5548559155535160f081ba9a7701fc6f74d3582260c3a684c0df04cd327e34b8310983f0d8c64f834693630d8c1b38c1e935b0de41bd908886870d8c1a1498f86be263a4d2ccff0ac234224b9c973135a15844d249ab936215544d5497d92fa0de41bf909292fb43ac1bd908a81e325f472780f09a63393c19b89489a4f349c190832312bd349e4c483351569348e19c8325066e252a68dcae5065a2f5a687c36706c630b2544c8db15120c8c4a44d0d8a92349267bc0bb017a1a6250ec6a51439305660a8c1a99e7153c2294ce18a860d6a54fcd77153d334652c8c3b0a8610a2661c5e50bde193265dc3630f9132e624c840c996b1a9c6a741958e9a065207ac27301ea06042a1916f194b073c12f40f58b5609cc1f680f508520e3421f8357043232942f88194906f0c845d84195906e065207ac5ab04e612c407a8e190cc60b2a652c5ab04e60fb4214838d06ae08643a6843f84e610fa3a6c3310e99307660e826497f3125c21547bd8f7a45da5f9c4d5039a133a5f0c18106c125f6727897c971b1a2c8d54a8f864a2cea52fc51314bd1bd635787f90de9287635786b118b128463578561090e338437a49c78e3214446f849358e3223de28a91aa900b1afc383c7191bed18ce1b9817906a911162888730883b1214222434d8c422cda18fc485090e341a018c9c700620c7c40286331b050c7e0188805138e24d46cd88f7143a00c440289c7126a366c20e8d9d1a360c7c6b38a8f11ed0c7e18f82dd126a271c01888051b361c1c47b431f806220144e389351b3610746ce8d1b18f20d346b38a8f063d0d3649a89c7006231e44028d9b069a1a5c383831f863e300a504c1f5236d24d650889c700622e345048a11138e00c430b833912d60cc44078934941328444e3803117c2282401889c714222f8401889c7142210743838325188e317c5478c7e971b0b7416b8be09423271c40280311421271e4e38331171929960708dec938f184c4e382d7100a29946094b818d8e2dfe34c8b3d8b663b7200bc3b3002d271e5f98331138d0bbe1778024938f271c3098bf917e60ce45c04a8b875a0bca3fcc7f909910cae4b3832b1679271e54589c70c263552545c33117e5271e5048bf3138e2dfc5454ca189e629120ccc48703312dfe3838a8f0c2618845bf4c9d864a2aa260ed18d034209aa605c3251549271e5f9841d100a271c3098c0a938f30744078613138d3076309832519192fce0188805171a2f1a5ecc6cb23952f4e2498cb68c6718cc1988bf48c670b5c0188c95067226ca20ecbd30c662f64018841d17cf0c945a04bd997a618cc5ec4be1864a0cc45d54bd98062185c192841d18f12f4e3198031100a2f1e5c886171b352e6e1928b46971b2014599c6210c262e6a319cb8d100a1884309863316652a2e3108a8a978313b426f89a4971b1a840188b8d0e2622ec4974b8d80620ca20ccc6b701fe15540cc852096f30cb45814b778d5e121c2b08ce10df12d862b08ba518c6325a570c4f51489298664e86f894b3153c61d43298652184430b8613171d268e7418380932f15642ae8d3492e715642ae89a291b70cbc18d832d12950d360c0834d11b5201601885f3100a0ca43088617171d20162f980310c260ca23ffc71109691c1e0c08a588cd3145c39845d1845e17422afc3b3108d066638384c881d7267c21840cf8046126a018c97300620604530403180622d844fa80f50e2219a40678d2901b30cdc57040cf96c227d4370854f01b203ac33486e116c227d42a780d90abe066427480ce83332d844fa80f50e221b842a780d9103d033e3348b6113ea03d438880cf05ae1b842a780d90e021a740cc8229231a08540b289970ffe2e146a8861d16ed19a63348b6113ea00c4370854f01b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4f40df8f3c880704ec79e81bf025a3ce21eacf39037e04ec79e423b88ce117411d8f4a845708ac7a242ff89860f4a156c2ad1e85052e31282fb047e3f1c12281f31e863cfc03482af05fe100c0a58efc85ff0bfc7a34139856a119c09c84c31ea6072479d80b100ce1dba09cc727027201a40078f4307aa172c6e54317862e3cea743c291058d39be05a806705fe1dba55fd1e306de35ba201c1c1039e3cf455f8f528297006c082806302963d2c1f88bba8297006c03181fb1e863d5415785cb08ce052c1e9840303963ce2201c11f020a3cf407e87270156100c7a7414b8396052c79c43df8bae12ec01183df1e96052e261814a9c6b15ac3b2430b820a3cf418583c883db096479f410587e63d2c0f68f5507d23a4c0828eee87d34aac7a2423b87d23d3a008c053060a38d4916925124b2004411d4e35801600347434ccd8cae39ba23ac4071df9104622d8e3487930dec7a342838822186c238425586f63cf2119c38f1999052e0e78f52820b052c7a0840707fe3d447a482a50262093c18084051e9e3af43e987d523061cbc08280110465052e15b81ed1eaa0f242eb8dcb048209148f084071e86006c16f8f3f05323d44031814b05063ce412a84c114ee13440e78a1a83db06fc79c81ed08ea3d120f6ce9308ce0ffc7a4875f0fa6460c0f6811f020e0bfc0e08f4683db0ffc04c80631e7e006c92a83c91e82092c0f6447587fe3d247498467080e3d44202875f1e9e48a432b80ad0fca11d42c181c31ea53a4e7498eef837e3ce2749c4c11b6f101c7a84da9814e017a667c10f062533262028f4e84db3ce4672826c984f09943fa804b01e53096667835f190d2e2e63f835f19912dbe1b3836318492cbe1b38363184d263e4c7898b9b52262a4f2c9e51e3e04b480049e582823a4a4f0cd0f1b6d25a65d18b8b09d22dba4b3d1710315258e4b48eee9273046c065c6cb09a5031e49c80c713ca032c4f040c7818e0324597493992ce24e406689629b3b150c6ce457d8e2615f27f4c54f08993d367a68fe908723d3a7a6c43d086a3d328d1c69d0d4207cc11247358e6a13228cfc4dd1a35465e26081069dd311647745195821e05627abc61f15ad1f8e02280f8883710d47ab85ff0fc61c8420d5191809a03e27abc4351ead461e6e591e1053d2afe2348abea2ef061c84b45fb8bf61c9c738c013079937fe7388dfea2e307441ac516f83ca1662748c1e50b3532b64ea8cac9d1b0d8c1b38c2293ab07740ea89d4995b25540ed893698b732b41af8c5a9d133a247488e8ca2cf15240f38a5ea2cb120c26f84a4a2c31b3c0785157a34a14920c8c19103bd2246285889085cf008c01082e69d77152c1df8ebb143d454624b87c692f30a4c4bc514f9c620ecc24687508313008413982e50eb60d640c484288cab0f1432a514984e6441e041829ea20b16bc1098a1e8e8715dc3a150eb84522dcc025909c8cff372c33f84b0a1a30a4c91a4d7f866235fa85ac69b0d420652603c619182d112e22587c49377029c96f49ab865a301a4b9c973135626ea857c5b10961427613982750445174635a85d0a11f16c4845c64309610e5e34f83969cbf177c72f83070d3141f61cc852f086140e667b80248f8f1f1c806c1c906b53fce13783589fe30b641324fef8a960efc17a4d739ae600922bec6c30afa1052144c1c905112dae53a82c116d53fae2448fe78d96044c26a47f98d5e1fe437c4fe589061abc938855d09ba1fe27f0c50906a537866f0838d0009212624488489fbf09cc0e4825e9beb16c46fa4fdb8cbe394a7ecc0b9017a10327ebc54d05e53f5631e879e993f1a2464f42358a960d4a0f6cf491e823d2c23381ed070a08d27e9c129027604fc78a4fd18bae09027e6c20104ed1e368fe878c87130e2422f83ce9ddb1414776434585a60d12748c13503a63a247484fcb80d2019c7b34fc988ba119c7d549218e32168247ec92111f93f1e0fd823e836b06fc0da4fc187260f7a7ccc46908ba162a7c9c4250f8d3e1e29e856f081902de05b811c9f071b1c1ed85de9eeb044c0b04f6d81ce099a7b4c5550b193d5e22b84729e1f359c01280d304d53c3624184df0c16129277fc2d51c07380c6e04ef781ce143417c4ef381da1fd26e6cdcd0df12d9636f8543187525a65b2896909d2259a777cb6d171213ac4b74b6589de13b45b24cb78d4232da76ec54b08a93b66213835a9d8b125426a47d185a61f441af8771249e0d125dac44308fd14868d28520953f2a7c1968321176906c60d886ec8f7702b43dd474180a21d02761c4650ebd3af622c84c10ebd080e13d827704060a1a757c6050c953aa62d584b09d3f18fc2584e9d8a1e1cc274dc5b10fe13a5e3e9918302053a0e741835d061d3a0e6538e9b193138060b58e0094cb15345324e7d8a1a30a273ac0a70b2139c617f82fd201939b641f8e638fd63a5272dc2732301395e3f88273104d395633182a09c9f17741204e438fea089265ec547197911862a9846099e701fc67949c78a8e271a5f0c54317c1005e2a580169c7b18143fd4df78a7a37da0bfc54302fd317629f8c5c9c4b1afc49a4d438046350a115c2b504551dbe02991fe8e4f014c75742358b9a1c9c11a4757824e1d5c8c1927f0026000c3b74985930a11147124985930a23dc71b8c8a91ef1c5447b4e37866e2ac247bc6b911ed) (ReplayFast.packedGroup 6 0xf3202ac4c10bf5001e07e815c800704547a7800308b63bba001c1151e9e021c0828f3d000e3d1c0e581c7039e3ce40588f530b0e04a40018f51097e040c3b2856b0505000e0018474800f041412a4003820a3cf408a8f4f010e000c7a0800700ce00040058f3b038a071c79c8f47024e43043c54007820a3cf408a8f4f010e001c7a580031e8201547aa85d507ca3d2403082b105560a947a38f431e8a073c0f68fdb1ea64b7c7a685870e55018608a8f4f010e0184001871f1e81015608a8f4f010e001c7a580031e82015420182b3245a495c96f81ea820b04547a7808700063d0408281bf03823bf479c8d131e8d021e05380ab029501860038f4b00c20fcc77e40618272000c7a082b1046208b47a381ed00c2021a09cc0071e9604e40a781eb87ca3d220a7cce500063d0402a802f25be07ac39b822f011a191c033800b1e7604040e28f388273001c1f78f4a800f04547a780031e82015422c81391e72072c0e281cd037e3d1c79d8f531e7a0ac40338587015648b41fc864724524b243f081fd1dfa10442388651029e12f47a880071eaa08ac2e5864d0dde0fec7a4802f1e9a1d04729822f055908ae1e7838507f63d22003c1151e9e07f477e80031e82015409c8f39037e3cf40558459038a3cec03381cb1e8e0ac491692572452100c2e68365000e0f3a0a7c0031e8204e479c81cb1e8e0ac40e28f3b00ce04547a781bf1e7a02ac0e68f5300aa1044328845907f214ec91692290b0e053c2b441fd822a3d3c22c81391e72071479d806700063d0402a81bf1e7a02ac0e58f4705620fe429d922d245207347a984110ca2101c7a884bd1b12053e1e98dbd0dde172c3268f54827304547a7845900063d0409c8f51029e3cf405581fd09863d4c0e781c91e8e3cec05882b1060a019c3b7812708e907f608a8f4f029e3cf422c80ab0eae3bf409c8db6829f04547a7845900063d0408281bd0386070477e8f3b1ea63d1c05384c304d104e608a8f4f08b2000c7a084c102723cf408281bd03823bf479d8f47014e09a209cc1151e9e1164055858902721d942b584710c363ba209cc12b00063d048cb8139029d045608a84051df9045608a8f47039e3d4c0f681cb1e72071c05881c11e7a028c1fb83eb1e923d2c01790c11d7d045608a8f39037e095208ac40300063d0418282b103fa045479e80a3015d07f60018f410ec61cbc12980031e820c147538ee70972029479f8f431e8a0a4495c41ed8382072c79e81271e7107ae67280031e82015453f80671e7607140e3826d1e8d053e1828f4682973cf40828efc8273072c0e381cf1e7202c475f8f52822b06fc0de8f3902ea3cea043c1c10396071c79e83171e71000e4a680871e72053c7aa81150296000a08acf39020a3cf431d811505f607b479c405b8bb60902001cf39010e3bf4201805b0146000c7a881391b6601868c1873d00c1053e79c814f13ce07ac0968efc83d73ce408281291e79053e79c801b029e0b1c08a414f9e723bf40a78efd1e72074c09380031ea2056c1f4414f825a016e79e81c11e8e070c7a981bd1e76016c120823f13ce172c17d8f5502ea11a415a87631cde1594052822a80b73cf40e08f47037a02c479d81eb03e607ec79f8f4305161c3c3c6879280073bf404380a3024e000c7aa89e703e63cfc016805b0e6e02341e481c707be02c408140039dfa049c05180870476052c0a78001000600b43b78f3f05520abc1e48f45157e3d0a0a7c127010e052c051814f00b6002c6e3414f8806014404380a302961cec53f8f3b056a071c7a341399ea212fc7774115810e08fc7e3801b03fa0fcc0318f4b022a04143b941159e86072c0e281cd0222053c7a38f3b04c23d4c7a88341097a2ae2043c1391e72072c0e681bf1e8e3d4c79e8309022a0c2c122823f0036018c0a78f51010e16147aa84690de60ffc2ed8f491d263d2a185c309022a04e41858f38861304e479c81bf1e7a0c2477e813f1b6d0c261ea8139861204e477e812d02291d3e3b287d707a50c2611f801b0612047c03184031df90c2608a83f3048a175c7a581151f8e3d0c0348f5508ce0abc0828f3d080e10147a88f4f098202ac2fd41398612172c0828f3d0bae176c7aa8f4b027218ee0958db682730ffc7a482fb020a3cf46648467070a02ac09c83cf1e8e1f4c0e381cf230602c43a78f5286130904122801b058f0bec031811f03db101c1ff83f3080a3d447a48f4b1e9e465c8c28ebc822b3bf408a91e103d9045677e80510b96175c2ed85d91eaa3d2c2338e4f1e72072c0e281cd037e3d1c79d8f531e7a0ad4379806701461e5c95191d91e9248ec2b2863b0ca2045411f8fc703d63d0c3878281057a0b1c7a241159bb6376411e8259061204541198f3e9c9f175c7aa85db1e96119c7618e4f1ddd3b0e77e823f03e607b2727cf4b0986172c17d8ec293cf09047278f4b047e0bec2e589e71ea611944a68f3909863b0a7e8d185020d25360e581bf12993bbe7a989e7839e070c4a6c3c91e790fa677e81f31e7e00b41f4894d1e8e07040e581c7039e3cf479c80b11ea6028c25f805b13ce040a4a6cefd03e60fa40fd8f4303fa0d747778f3d037a3cec130894c9ddf0d741e443e99e7e095c1f44ec3820e1d943eb82fe810f3b0c08780869d87018c00d8fd09d2712f476185690a761f4a672cf5119ca)) (q (ReplayFast.packedGroup 6 0xcdc50a4f21939e0c944ee4cb7873232da774cee902010646878908720a23e5c2c481909e2f137c2748aea9e17323c1908b2688b3116422e845722453c1e00790f4926f0cdc49b4efd964e0afc5424efb8cae3412777c4670e9d3ba6260874e9da309647684ee78e2e30ba2cbc5a10386165a761c7151e0a07042cd4ebd9df646441ab4ea78b562792682cd051b22355c26e8d2c9d2716e413884b09cf3003c82b4e6f825a04947844e659f8604dc7884ccb84e60a723afc75f0f731ee43c44a258bea0fbc3984a179996285c5124d8597fe15845ed483b90763612727c5b70b72343a3b6c69f0ed9389e01f90389be312442694ddf972218645cf4ccd88ba3332672c3a719c9376e5558ab509d22a926ecc06900ca3e3a25ec4bd097e40726e3c451248e11326e2cdc519de188c5c84dc58c42187c5af4b3396662f1a6dfc50d04d131862868c609b7b1ab42ac86f88a43469442140bb8a02044c0ae8521003e125405d818f1b810e2e24482ad09ee33fc687838b05e936de2749276917336fc45c478d86c61e326d9c3b5022919ce401860d0c6a21543394dad86be0d1249cc573127136a61ed8cfe9b4b184430a8bc89b3b0d8c0b591c90ee2453492786728a43044c0ae8f75007e03e21a2c16b090a14841a2478d82d61e326c4d1891baa13524f7d0570cae41e22fcc5f913dd332e50b8cca9afb026c6ef4cb9891224aa339c673197135ee1af8344942f0d8c1af8a16982f18645e44b8b959e186456a46eb86621baa5b7c1d9182d26ae4d58b1492f725ec30c897692f725ec4ae832f153525ee196833512f51dd6198877482330ed408c4a4d892215dc78386c3038a134a4dacc7b0c2632224a0c941149a07544da4943936e076c4a1497792ee2a54197895692ef0cd4196897694af2dbc5c547438c7e1d0a341c68b0d061a4434b8a568eaf1d5c1b04d6186d249c26acc3692369347650e86b71925344e67e8d7c9a1f03540728024831f1b1c0c742ff88ca0bfa007c0ab001d2cc63578b30884310848a847bb88ba1eea5b5c50d16d51d7e22c875e89731c4c25c4a09852a2822545c54b151522462a588908e0b1c143254d0b8dba343267fc4f71fd532d63678cb4997b1c6465e4cf180ca3f2a05fc2e1017d307616b8c1c99cb15046d24cd58d4236b2664c6df1be132d63528cb498ab348c6934c358a86342a609c04b237d064604e819098231a2484d48b58a8e11dc45a49f98e3627e2601c40507fe39324a0c1dd12812f0607382ac95431534070850d15412e8630c83a4971b122c5324b6b81ca0eec17c4205847a08125b3cb6718222e34609861916d52e36367872496eb151c404472d8d8a0e6c16e83710e5917462d185d096d717c4601421f843e24aa4c6c69f1319182e3058e948b3b1c6c2a3859c96cf17cc3924b07960e0cdc6c647f38fe60c6c1988c8e883f150421083af08a50d6e78780e30fe902c62bd80b106d60d6c0e38689083d02c637480b0957f15e46ce4ab98c861e7a522c6c506ea0c424f2c64d050d26862a582f4843f165c10f859a83ff07fc18a4969971a09924b1c16b068924ee16a8ba08f7f1efc49d84dd09d618644b489630be225aa4b4c5f116e9258e4f2861912c617c48e0496392c61dfc4c785e31dfd258e2f88321168124ee3df85f112751efe3df84e9066e29d249dc61916cd1efe4f38b370b022db426e8b7b12c62684522896915722d2457c880f06ba27b40ed83810f7e453430c87c912762e42522c4dd16f62ae45228b4895730c845424a4586ea2be24f3c32d150926864d089e709d20b0454249e7858227962f889b98c3229f24d4c491122126863288b6a931f0f543fa877f01c605a24c5c4dd194d253612a86931f251f861b192708f5f088495682248f2f04841f647938b461acc29a41198b56095408a8e29008e0a5404040cb8196389c08c8cf08f1b471c3c5c8510f621ff48e64757a01a062a0fec46303f91d2600d801f01e51d0607480d716791cfe36084148e77014412882a514fd1cae2de85f48e4f02f468e42ef85aa32dc177471f905e08641ab470fa14610e47bf428b851630d417b470b8e3611d20c7c501031d191e6878c928c7b163473c851e8c770fb4732829e8bf70d7c8a387af070115ae67e8d948ad3008c13b4565884a1de22abc5b904a914ee00f8019044513b6139829e89c31c6c8aa44b98c7e106223ac6dd0dd911a608782dd18a9100e31e8e9a87f3359c17b43e985aa09945788217023200921efc04b0082057a1eac2d517b10f2627083c909da13bc67f43c989c20f246a043cd88ee45ca1e4c4e109d6341a1a0c3411f8a04dc7894341824a04b478543178aaa3562185cd61132e35ea184c3091372268426e89a886130c245e08998861313a43854305860a400c0968f20860b04ec0948f16858f1a2434b8312856b3f4c4f242ad89ee2912145c3b1078a12bc6aa428385b6035c5be426d8dbe15043c14269876608d2130c27307d9095621283ec8477085c07782f684631ba40408452845f1a543438310845b262c1b3898e8367071c0d9422b8886021400e842a83fb0e1c66a41ed888e37120f5c2d705ed053e0178da88297155c39f400f88b204ac260814b001e17ea0a5c12b0982018209cc4590e9104562d58356820b0bec3b740b1882e1a1c143408788ba0ad491640618e4e) (q (ReplayFast.packedGroup 6 0x89406f80e702d2175c2e985e90bd6172c8f182fb060e0c342028729001e154c2cf83f3028e03f4890811f080e0ffc8d180091cbe0e648a987230706014c3c784331e9a041c3ae87650e421f5c17f8013223e018488781fd21bd014e0f985e5044a039c2eb85d30bd217ac2e582fb0aa6167c07e9121023e468c7a7805307a6004c1c3805708de3414783405388c217940b482810b96047c0298061013e118c05a84c30205015622b81f3008200d412085e502d2175c2e985e923c60c1c18691a30ed22824743839906de040201ac14701fa01040f991e10bca08941ad823e8027004c05687ba8027116c029818520da39e481890450cae01a4208400f83e60904007803508660fcc20284570132047c2038729028e03f41ff8041234607cc2e585d90bca174c11280df05e21e3c02a845d02de02ac20d81050d32004c8a991e2802700d4219800f0082468c1ff814708ae1ca42038099023e10141f985cb0bb2174c0f985e5044a037c178878f00aa117407e816f083602ac7788053030a10d40b6876f0fae004c1e79067086e3dba21ac06500d63dc20c2c067030904163b4919d0e12009c8f180b50209106e22b81f30082179411282f10ba617648d183991e7e3d220b7c41b0f2205bc1cc8f3f0db645a42bf8e7e87331a641cc8e26883710dc21a8f7a80ab10cc02a8e772132429c34c80a90e1d015602a8fab1f923ee47db84c1020602d40e48f7280ab019404e841b222a443c2338054883701942198439168a449c771911f01521a62007c03508660fcc2028099080e115c394814707fe01048d181f323c217642f285d30bae089406f82f10f1e003c77a913b22323eec34c8439226602a62978dd4801f02a420d800f223a10f47de441ba22210f47d740a9a13e10f47c2403587e6101422b8099080e1ca40a383ff03e6010401a925b23c6106c1208061823e07cc2f285d7044a3bd489c9129215243e488c8f4b098202a41c2913308be018220dc03524b60fcc22b8099080e1ca40a3804103e609041e9c2fb023e03f48d181f30b9617642f285d30bae0894178835b00121a647a5915308b2106c05683d3226a448c00790a48837390c87e43d380d6014c0b6876f0fae02d41c4906c82030a1c7a2403587e6115c04c84070e52051c1ff804103e647842ec85e50bd2174c1128101006a0b2c17891a303e608fc1c3c45d0b96189408f80fd05f60d6c00486991e96454c3a7838707a60e2409c84c122250e1e3e7906720c20e1c22e8e79208a419c8308657015a106a3e7c45d00a6019c05a8ccd0ede1eee0559086806b117422b81f300821794112809902d20a042e985e90bb2172c31283f3080a047c2038729028e03f402983ff23461da47438fc71412389c17d835b1e960a1c2278383038e3b7c1b88f430b021d3c1e7803500ce02d4666876f01423e5a01ace7920ce41847b780ad00691d3e3e9922923061f940ba87bb1cf1040622b81f3008247842f2822505e2026406f80d30ba6176431283f3080a047c203814701fa0ffc8d181010ed23f1c1ad8f4b050e0dbc76f446388c6443a04fd06320aa3dcc04f906e8203172c31281f3215e040479f896682033a5c0809071209241a48318e590982119c34c83d320fa1f3c3a7906e820302d475690df221e3b8c34c907d223e07f43ee91fd02023bc617d91e29d5b119c08184c11de244548728699070a41f41e7912f0f9e1d3e39081fc82071d3c0814e97a24e44dc88b90730982403c05a8e969cf3414473c902c960f05ac5bb474b864a29ba238d13f164d118e02990ef1f56447c1548463013d115e0f98b0704810f2636584d51d5a1a3c34b83c8874b1d7429b83a480eb0aec1608b9e806b00d422b843708e21d2c03a4f4f80d201940358f909e0f02840558f809ae7452c1794b45870a015a1e4cb451ae50c261e483089c873c1c8464b07808217940f985d70bd6390c7e390af160d3d367a684c11a0a12fc87991270cae44b27a6c0531e9e130c89b9077227a3d3487d4f4fa24a41ac89590f11e9b019c6664f479e8e130c25f91009e8f440c2609108960f2c1c79d4f418ebe0c941908af4960f2c1c19283210c262c8a583cb071df7184c6454b07866e184c558475f954e0cdc62c45ff89821d7a2c4c6271649015e02b846724550d6e364835a828f07cc0a3824085f3343c17c435b85aa0c4a0a3d1e3028e07cc02085e5044a02642ec82d50626390c073872902d2175c2f585e9080e10147a08f47052e0a541ad816f001242bc65b85ff1df640547fb90170b122c1a77dc37f1ffe400477d90048bff3d347a785ff06fe40122ffc5ff204e3bec8124f4f86fe3fd27a6d011203217fc8094f47a3c607cc02085e5044a101404c83ff1e8e113c22a86e51e9732dc1ad4f4783e601048d18099080a17642f285d3044a051c8f18e430e523d0416a8f4706b63cfc65b8f498dba10b27a3d1e3028e07cc02085e5044a02642ec82d5062605a42eb85e90f3e3d0c1b882cb1e8b3b7c14e4f438bae07cc02085e5044a203c72180e70bb20b5418985d30bd617a48d182cb0e3a00243768f3f0aa13d0616a8313039e167a79fc6df0d32126624c8f3e82df063c249816e9e7f125c012414783e601042f28099028e390c11f4f3d8c323cee79d8c7d066e2ab279dc32506422c5279ccc8f06be335a790cf210642) (ReplayFast.packedGroup 6 0x10d638a8df08697019c21a429f86961a0a019c033053d35de8ce803d8dca00f401f81ba94ff014453f473b814a1cea177c6a105dd309e16a8c2699a3152c8a740118562004263cc59519a12e166bb8e96936b26d430c861118f1292e4a08613127f3b5449f81dd14951dae026876a88570e9c1e643c7885634121c7c38f009a0f1a2d9c5b317091cfe1b982890e7d3b7e1dd83a9145a452c7764ed98c522cc2761c92d0c262492627c2db1c2d310e6218c4f1889310e27484e318852f6e27484df17b53ad62798ac09a7328b413543538776012c1a9483ba4ee459469c44ad895a20ea756c1cb0829313e26f8c4e9d4b061c752836b0d2e0a22752c18706c13a660f2859e984b0c9455547e5842e038c0f5411785ae1f945b940c185ca125408b818301812cbe5978c248223044414491208d571a9c355413981da04e4135853387760ea46b343a1874214ca74bc26504ce03a46b34e91839e072c2684e879ace0bfc1354e7d9cfa071c8c64e7d85ae08a48c5824698a7039c73e46ab8d521aac6294e159c2a0a6a73fcd051851392e1928e4a89af1a7c26b4e799a1e0ab237bc6a50ded104e16984129cef14f43c14da586623692667c375199d3966214875a9c8b33dc0794e438d3a2dd26d2cda516cd390634a81fe9c4f452c7134e3b81724632717c5ad0b5e28b2117c6870d2a1a34349869d03fe072c1174ca59e2e3292713cd0f1c5d354634e86dd0b563542117c5af048208ba1b7c10f06de0c3a70ac87f0539384e021815e9277457c2d6893a9c1b034c8af4df98aba33d26f8c6c506ea15d420a470f8dc21c3a4fec50d185227f462e47f9890615743fc48b982d622e23fcc7f91932298406180fd1d312f7e1988bde9b0b14f43764d69829226b26aec023003a088a41dc83b1ab92afe2488abe9a87080c15c4d05891614fc3ab80b906c1333634f86df09161a624e9c1db13a532e67318850994b2b6c2718adc97d3043c1874b95934a3a925c9c01d1a8528b60778a2c9703152c1e0840f05ea0eb468743c18a9612348a58d0f07820d4a5bfc1e502c12a2e0e5816094a7037469b4a4182d237223c6c5610f1928d605c818a945b036c01247818a261c543c044118a7a10424fec3a91a1d27be1708e1293b30d8c2ae8a6092cf05ac2be482785aa1fd43f2c72304c91f762498b808faf108c118478b86d238742ac816b0f15087e2448545043d13c62788cb8843f13c410f456d8ada37c23e9c71b08f6151c2d047cf884e0a1a3ddc07f0a9e06da3dcc71d1d551e462a3878288c3153c2304127a03e3cbc09390908827098c20944598c7e11623c4c555090e3912209c413090e05ac6fc85248f0315d4748445b9c82149222cc45b08b106660b5819889af12245c0448f8d822dfa0fec2f303fa123c246821709ad1de67b6826b042e084434b8a8b1e1d06ee0dd81b88ecb141c398475d80fe35123a7c2cb053506d60e281b48e43071c4ec44178c7e1c4c3f882730d2a1a1c1ac81c9082d1c3e35084e08e1304843f846038b4614ca058c63f084a02c22b2c63f084a080c2b245ff889208da2ecc6a108e90abe03f82ae8afb155445c452f859e28b2237c69505b209dc74f44678c7e12e4231c1cf082d118603f8cf30372102c301445f80fe0a7a22dc6db040637547e644598ef20e6474f40cf803e033a1e7c5ab0d3a3a8432d83ce88af073c488443d84e6209c1304089811238540238114886f126476c80248837048434c44118ade3b0a1e9c6431d350f3e2a086ec873316dc21443898c8638ea1c3c56f0e2a166a1adc57709a506ee0de81ba861b452c183c3ad13410bfe0748d6885e301fc2a782af99660aa60de81b883fb07f417b42a38a8a2022083c25b020d0a5e29e870a84af14fc5c942278a3610a20fec69705e506467a39020830b01fc150416f86ce262a0b6c7151729051e38d8782827303b46e98fd6820f093c79341059d421a4c488410384ae3ca2080cf47203d02b613a8358813f09cc65240978d7e3832047c54d06a501861ba857c80af13f48b74055948228d42b08a5280a7305467e8331006b27f46c28be880270024002400f808207cc1ff814701fa115c2038099023e10141f9800f012e47848f185cb0bb217942f485d30bae0bec0b4822501be0d6c01a81c700260a5c14a878f0e4600242198383196e014c02a84c11fa20f3a02ac05521ea0abc867405585460aa48714053812e023c029805521e20a8c87040538fa648a48c187e502ea27bc2394013808207cc22b809907e6003c8f091e30bb2174c2eb85e5044a051c07e835b038e101c08f84050bd200d40b4828105f6172c04b872907fe004c0298057225644747de87b900a9015e02b80b502ea3ba43ae91111f5e49043c44057a0da41942ff8f7880a7025c15782a900ae018404f84c100a5027e8288e872089018605a81751dd21d748fe92410f0206447438f8f0f12437202bc05702ea1d948fe87d70f0201540c88e8721c1015e82b8e872095015609c83892225014e7778106806b0bec2e58097234600d472f915300ae0abc15480551d0e43bc87b805320a9015e83a913900a644a202ad0e52092437c029c0b51dd100d63b48227055e3ad2009c09923c2478c0f980410bca089420283ff1e961b9422a841a801f07cc12085e90596015404c845703e6010401a82410bca)))) (q (q (ReplayFast.packedGroup 6 0xa1a5abcb0116162bd42aa8b5688272c0459189dd15ea2ad4562841315ad2d7e1908c8a96af2c0457289dd156a36b45624b55851a2a1249ecd79171e24f46c84b5395e62bfc8a18b08969b187454249e3989a0c84572420d8a7608324b2ccf916be186c5cf41998c3a186c4b2861d0c36278c5a98b3b16ae2d340cc8b549f5718747cbc61b14e53e065518d269e730dcc8bb4edd84e645c26efc4911dad1b5636a8fec9b4f377c30e8edc9b3f153c689807b0375333e3628cce9a7b258c3c9c6190f25258e6b58d491a7a15546c147939b4e355c66b8d2d1b3e323c4b184830f25258e5338cd71e72323c4b18d789a7b3e0469e4f8f88ce09ea6cdccef0c2a366a52eca5d1b45119e38984669f03331c1af8c7c9d5b3ab40124f7f9aca0fb27bdc6c51e460c4a7b8ce59071a1d6a2ddc42907d9136624a85ba89971b0c2bb849106b6105426c81c709951e4e16986350f250e862d1848307413b7676e8b489edb1c4c23a4ddf9bbe27225c7cf39171d0e66258839905713c8e0e684149e37071c0e484149b0309dc011842899f3188c30e8cf899cf452402284ec88c7441c1f6801d085110662318418846f360430f8ce68247071c11b40038246000a4d3c6a10762269a186c0ef061a28b2756c4991e4515a60908569004937de0e381cf08191f3e09087cf004934166828a2c93df0b5406989ef05ed36d61d3844e93df042c4f7800f02bd17fe36e81210bfe1a6401191788bff1b740908025133e17fa2b6c0e70fe913e63658df7038a13e42b64be781861fd25cdd159211d29365f38db5173525366bd894d228d0d6e2bb86c3149a0d6c3748eac9b6b18645f3cbe70c3a36d25cdc62117353a363128ecc8faf03bc3eb8a2c98b73a3462d4edd864625ba4a6c25d02ca253237dc7cb0df5265623c83b31db909e613c9170827b187c4ca412f80fe10aa095c12f027a04ac788412f9e3604bc7fc49cb938a272431489ca9e133db4784813b1f9d3db609b81351e353d567aa813502523f0a7aacfcf024a3fe27a9c0ef12550f1609f81311ff10ec61e283b09ea302140dd4e6f9ff20c0483f4e659cde399273dc6890d0e0e72660c6df1cf531d62db85698ad22d7262dccc106be31d24d8c9b118b53d3e144916e9e47109c1ce411187ae044276fc1c115153a5e84a837f21d90e4e1c989e4937f186430f8cf892db2a8c59945ff84ee0fb2265c4cb0bfd103e287840f0dd246aa4b5c9bf12da18644b54239a06e420c80082392111377e1918c8e8ad715ac6ef4b5996b239ae30d861919dd24ae76f8505229624aa6c2c6df1b0905060a0901f025a3cba0a0c13102823c426b3cd67027604a47884d679ff204b478d4d1385ae359c2b48d128faf1b741d687d70ed935b6010853f084e1d5a69fc1c51cd534162138d049a7b34fc68f4d138d2a2d746b34cfd88420092676c1c5037a05825d7cd3d1ad9094613b8250971f34b46478a671af20d1466b4b71975e36ba5aec42307d92d6667c861f1b3d27a64f4861d0c3618645ac49e993d22e3c3118cec93d3187c3108b5c8ad718743108d9e883b33f42b58d130aaa356a195c6ab065627a4241841d16e131265cf86171b5526fe30e8621137d133e74b8211042e3a1a18bc6e50dbe1b740028de1062d0966267825904a642c20a4c14909b1133e791824b1e4d05260a484ce8fbb1b742d88c490fba0092796ce6113c934e63098cb18c222c4a026c04d071a2d166b38d3884730a9411c420d9dca09320a5c14b0419094632684b0849b04842584103820609347928251216d040e85e8103216516b6025917f0d32304c2d6822284b7096c12782531e59096e794825b21790bf65a2830105fa407a5a2ccb1217d26f62e68b4485670aac15982b121b526464de861f13210c5e22a842c81e7008400e80f2809f0a448c5404d809a013c133430b862e0c2a6c9caa501fe2b6a69fca5b198e31f41a28d6a932f030c8d8430b9a7e364c2b0830a862f265c18b830a9e9b0994135804b22e939ce40f883116b51dae73982190ed6099a7a5c6df0a861f9a71bc5450e3611f42cb47bd88f61ef2551c325154638da7a4c6290c5a320a6cbc4771b2d3d1e19b8aaa9547348c551874d1e8e20c419283370c2e29ba7a3c6cf0c263cea551c325066e18545514f458c3e2a8a7a1c0e71b7d1de60738778901314f440443878a7a0e1a1adc4910d860d6a75dc4e90b210efe75d83bf220a086c6b9483184320fe407180d30e3e0ebc77443f984320bdc1fc869510610fe610c82f707f21a5433d4bdb8a962f021e1c2190785268627b8489134115c627e857108fa45ba1e1c2650d2a0b6c16c8357075e0f0c0124bcf8a2617941da88b508ee0f347e0923508112f365ed8bcd09c62f3a78bcef11a1d3c1e10c8e7304ca0eac1de8d669e0b44141e08fee9deb08441fc4ef185c609bc8b8428384320a0c5be869505b2385c1ab4df184320ee46f841478dbe14f40a34eef962218645904eed88f2365a774cd6704c93b8e48e87d910f9293e0ea8a4e9dab0b2c0c243b18762359a768c6891e093aae72687871a7516ee2dd8ed69c5f1c4c36d8eaa8b3b074c2ce4e238db61c4c3c14a1f943e38bc75d4a4f83ba293a6f8ce230e3e0d5c34a823a99a301746684d1d8dc239ea2b9c6a91a39015e2b98056805b00b476847438e261d0a210c5410841) (ReplayFast.packedGroup 6 0x44fc19b861d0e95013602680a91c7e073c25940a982da02a4026846f0daa16c43218ea116b102a6026816d0152040c49e85e50c32258a081c16d009a040c0c5851c815301340b686db0e2a1e440548b5a82db01342f2875681531b6c38a87910d821a842d8864307122ae46c2816d0152462472f418b8d8216c43218ab909623a4c7e385df07ca0fbc1ec8c5d145a09a48c44103809a17a40268239103e062c081804d04721b0435085b10c862e6c2ef85e507b20fcc1f7828d1d423edc166825b06421e4a146c5b10d821b6c84582771f9a007c24d42398bca29320fec61d1371062e02686c1031607f4289841083fb1b0438a81fd04f62a8c1668f1b074215d4790828d057a0c844c28c2d0472319a2bacb9f19ae299c6d58d7904c605ac15d9040831707f47c04103809a17a40c58103103d11be2f2804c87430b345428b23158a277477e8b010473098c0b590408317013408185b1211609dc0fa82d908de0bda081caa3009a1b040818f8f1be9040e02686430d8216c45cd85df0742172c16683e507de0fcc62e908b04ee07d400f82d903160bdc11c9141020508e607380b703d232b427382b504710e8655181fd8e2a15d41c44199962201de30f8ad2809b07f40268aa30dfa1c4c0cc8077189a31646168c73142a2dd41d0826d12cd0e8655185ef178d01de02681fd0dfa1c4c0cc878915460e841368a0500ee184c4b1407780ee01340fe86fd03320e843b5c8310ed50e8655185ef07421f6c669478995462c8c5ab826d0c2a2b5a0cccaa30332051c18f85350b4f28142f7861316a514d65518b23163a2ad456289dd1602169c169816b0a6a18d46bd41fd80ee2024711853f0db62634389876d03fa01346f88b8f0f121f2c5024789958a1e2458a4809809a07f403b851d9be21b52121c24322363fc20fecaa3009b1a8402681fd10121bf405885ef0a3a3f5c1d08bc798fa14be30f8c3e874306641698f3b06422c7457a8ae51f8a0e8456b451d8dfa07f402680b10bde1a84404832518862f1c61886ab0da2187c41f883d187230cc3f585a309064594297851c9863187c6184bc7988630dc6358a0d18ee31446238e39107e21143f5860f1d2a10ec0ed8eba8f272dd4626466d8cda347a37ec0771e0e17d211dc4250a823e4c1b586930dfa3a820fec04d00ee07f411d8f070f2634f25bacfcb18b11e4e03b823b1e0e1d5e79d84638c3244fa11dc1fd009a01dc3898e230c7e15441d8847904750a8e10c8db283fb118c0fe804d0eae0ec415147578f262d4a35bcfeb12a5118e0fe86a116ea1adc1d884628d6f07f43508b750546118e19284630c3e186461e446398f6186c61b42a3854601da1d8c68b08cd0a8e31f871508fa08ee33784670d0e3a7c148826483fb1a8403b8b75043216ac231827104320454627821904c9013611d869705b60b6403b82a30a7e34143ab804d03f90a8e11d82cf00ee0ec435082a30d6e06645c78fd716a62f1c62c8c67190a28542438e010b46466a5e3c3210f13066455a8789160108ee03b8bc7091635b411d8265181708445a24bc78d6e32046934789963a2bd44ee85a30f112e3e6d68b0a96a72c544b6c32118f9255630f8b8a8d6f1a8415183251e8e0cdc3558aa9139e2a9c0ed84e30aaa1cca1d8c219076209920ccc19918b21acc64241998d6a1adc6a6407780ee06644b6446f81ce349a0ccc19900ee11bc2fa4077833201dc5a9821d1a262a8c2f7895496a71a54333495598922d322b2c4ef1a4d01de03b819908de2554277c33708250ec61d881148957354c6c684dd1a5106660cc84ab09de2d4c5c78565178e33e25c7c4ab033213bc6e28b5395461594547c3371e76287e1928f4489df17d4255c1990bde12ac2778119103d13be4b284ab9546046454744139f562a0c3118ad4850f0ee408a419989de1a840cc84ab1fa60a1c5518fcf082528165518b5e8957066413586a101ce0cac5c78f8086570a1c03b4199833229342b5419984d60cac069819909562a8c73944ab98ea457c6d9419992ca13bc0cc8fc88657369c135819909de0c240618e4b0c3a0caa0ccc5f504d612ac0cc8a1f042a0c320ccc26b09de039c4b2833709ce066472544ab84d6039c07780db0956287c10a85691f0112ae13584ab09b613bc1dc80e70db61a847c085ab022a3dfc34c840b0d462594368883f0ffa0cdc0cc8b5289df13bc13586db0d42315407182651dca088c0fc8a0509c23a7c4974a0589de17d22ffc337181513be2ff8bcf09dd17fe2ff8077954601da2ffc7150d4236142f785ff12ab2554146895506423f424aacad70c462a122ffc4ef04d6034c35080e301ce17fc35180c3066e255453a8a7914ee121450249558c3a44fa277ce431f021c543508d850b5609ac35082651efe0a8c0798d811cb1139e27384ef09c6254a273caeb09ce25527e9cb8f1fa53fae26f8950978f2f1c1908fdb8c422d227e9caa319f23f3e7908f411f9e3f4a7ebcac5064230b27e9c9e3064230b4639896792ce319a7e8c623187d312662483210c3a2d227e7c9e306423f2e26e8c7296ab18745aa4a8fa27e187430d8a8e9f930cdc5ab8fab227d104e2098a84969b2d345934fc5994a2c2c57a84dd15c93ede7ab8b149b5b0c846394cf995462c8c30b8a84971f1c4c31f847908b30b1433742878c7e11643438e9f1b02)) (q (ReplayFast.packedGroup 6 0x105c1d58d370bde16ac119869d099a332479644cd8966132e05984df13e112ce08a839f046612ae36780b313e2182c60a449b8d261a34720449587fe0d5a247c2df1c2d11be1fd8356878f39fc6148c5d071a0f1a102c2df0409104e2378333082511be2378b350c462f22237c61b0c3a2cb2227c4051abd106e21289e4883309cc31d4049a2920124276441784661d3220acdcb0e9d0f4e2a08fd884673c1c3bf823286331b3c0268d1084671b3c1198db315450a3631c8762846708cc54742798c3e18845394233866e17bc209422f89ca27ca111c3211925060e53e8623159d052619b8a6e81b725448b2895281531b7420d404d81b609e471783d3009a1b1436d814901523b540b4c0d705aa1a8410882ff046632dc679414981b609e4717804d07a60b5436d86a102d216cc0a480a905fe08f4117893b03060ca20b4c3d3009a036c36282d50db605a405480d701d20b1411e8dc882d3036c02683d305aa1a840b480d701da088a0b4c04d01b609e42a786c505aa099c0da828d0376011c1ba8169063109e61e985e904f20f4c02680db0db608bc10c821101520bfc65b8ab91df1104619b895684f3036c026827907a60b5420a822f015203a4208441585aa1b6c2d4849717090a362f283d284f30f4c06d804d05aa1b6c35082790b66105471f864101521d0417f823d0519052602683d301b61b1416a86db0032035c24a814904cd10561e985e513d109e602682d501b610541e986a10152035c111c0e904f2033c11785e504451056076854d072a204a208c16914890f4e117804d0d8a0b541d0d1e11b910e560dd80471ea10e26138863a86571aa439a407580ea3bf2177cd391ddd05262d48148858b126417742859f8a0a147cb8a8281b7036c02682d5199d0a3666a84cd1d9d060e2d886431f05036e02680db0e260b541ba8f7a81b702a402686c505aa1b6c35080db030608bc0258e451e9a174c51d41838152036c3a48241009a1b1416a8dc881b71a8436d804d05aa02a40c18b9301b603bc605822e81b702a4077804d0d8a0b5406d8a41045d060e2fa80db809a02a406d82d50db61a840c18b930519060e05480db009a1b1416a86db0d42060c34c848d051b457c117c77f0099060e117804c82931a843a940a98fea013602682d722e20a340c186c3009a0b5c36d86a104de0cac05487e506aa1c9c1ca8289029102a602680a9051b013416b917103061b0c02686db05ae1a841148b73009607d43938ee50d3216b42d58e3a8507139c4af8af509ca2c2a13cc6db091d08c636d8ec08307013479c804d03060b5c319418386560134141818304620b5c8b8827915460a341148a0905223e04391870f0db61c4c3b686a105ae11e41d3866f089e267c38182c4851b013416b917104620a321aac0d301c60092118c5ef0307013416b832b22e23f1c14186db0d4208c41c486c106aa0f4c77883a1009628247c080d30e462cf41ca85df03061cfa1c4c2310be90d56118804d05ae45c4146c279173a104213cd0eb009908c62f28283051a0d5402682d7065645c411481f504f2012c6938f0f075e108c118837307110d56026832b05060a3416b9171045207d413c86ab1c861f5c061833706a90e2684b81c923d2105422783eb1cf50d567e286d1107e1fac1c4861d15c62bfc6db8b0883071ba436d86ff01d60d54229818304650b1620b835502ca0b1454684190c26360c52d8d490afa35aa20cca631aea354c2be8d8c858b12ac309866c8507013416b8283058a1c4c39f42c5809a0a0c16283d315462d6a208c2d704f10a0e02682d705060cac07384111c46154423e85131e9d1046141832b058a013477887e501a600942fa83ab0e3d0fbe1658e14858b0a0c02683b10656039c1628551082208a2162c04d05ae45c41628b9d04f10b161d882c507dd104616b86a11eda39f21f7c63f0e2638b21d8c4ef12c90e86114804c871329dc8b28a7486572dcc026428b85ae45c2141c04d05ae45c414180a9009a0b5c1148b7322e2012c2f78ee48507013416b91710aca02a61398f80809b02a40268c5501be30d2134ccbf1946137465541f9846e186c67140a9809a02a471781f904d22a8c7db896d0c3e0c8461f4269809a315406f80a9076209aa0fcc0a90e26013462a80df03f22df410c868b05b20ec413f829b0cbe10620fcc0a9009a38bc350832a8153013462a80df04d2153c3ae80a903f215aa134c1f916b202a62f281f901523cf478540a9809a315413481f9015239ca134c5f5009a315406f828312ca07e60268c5501be2a8c0fc826b01be153c3ae8d9e83f307e45474239866e287a0fcc04d18aa037c14184ee83171f2c3fb410392aa040c58940a9854631d45c2404d809a1b0c054871304d202a42f480a9009a08e40c58aa303f22f6c4f185a715462c7455a8b010d6a121429a41f98152013411c857103f2154471141f9809a08e427b80e715822f04244818b0d420a2c5b585330752355426c802503f23b5a145c28b0b8a269a134c577082a1d0c0e381cb1b76132a11ccf81031702a402686c308cd02a60c58f0b031602a411c828d04d21b5215ec32119090a366f8876a84d302a411c818b054618645a94239831608e4735418ba27e0cdc0c542399e0e02a20c5c0a91e0e0c940b6c6191559040e30d8b8a815302a47858b550153) (q (ReplayFast.packedGroup 6 0x1b142334017802a17a4367850d0d3e00542998dbf0a960ecc8e98479002e1a2434b8fc10812024418989f108820a141ae84e30da220f48a692710462305202dc6130e4900562de86cf0bea039400a81fb0fea1dfc10b821100b61a841ed872700ee04f431c83c9039a032a09ec77f0422085c3fa872705aa1a843ee83db0d92309c0798f4d14720fa46f38a3b0e0a0fec20085d31cbe1654372844c80ef1dfc108821705aa1a843ee85bd0c26264419d807680b70f6c36484f30912046c26a4015802a1dfc0fd401581ca16f436785f50d9207ec35082d5042e08443fa8015061214640b98dc900b6174c00781ef0d3212040b486cf061214640f780d701860b5402686a10d9216f41c7840908d604f416286cf061220d4422860f107e1fac252857d134a0cec2b18998827b04f419d827882e70b5435086c91e9a309c51d80bd0ba6003c0f78698802b07ec3fa821105aa1b3c02686a101ca16f42fa86c91de637242eb85d3001e33342bf82c70a960ecc516830d1726100400a820b02e611541858657247a059a163c61f0a6907ee8b080e58b7a1b3c2fa80e507b614040898fe703273a4416340e581ca1dfc2de86cf01ca0ccc34080418bea1b242868dbf0082474c1e08f17032607ec138849e866703942b242f385de0ccc72e40e58b7a1b3c2fa82f301ca1a043fa82d50e4616f436785f50d06175c76686130c320cdc590468189be1b3c4f8844101661aa424186d1107e21143f5860f0d0201fc41440e58b7a1b3c2fa82f30a1a36fc8e980e701ca1a5c11283ef847a1a0a179c6cf05e614cc026871d0fea034c1088217101e0b5435086c9167a3cfc2a886ed0d061da41f74683821e28ea2e1c61f091d0bce2b685bd05e50a7e69a8bd906ba34dc14f8e8d23bd127e08786830629114e7668024875b152c02183ad08460a54229437586ea2fa2175c7eb0f4a205c2e1883905d6127c3ca468d838234d2340c5df0c2618641988be317f627fc5b38bd51d2a076c1cf85911ed211ac8c98bee830b34ec211807f030a133c03dc07b0f5d19be21183a71fd119b6090860a80f7153c03d8e208c87153c03d8e0e8c8309c422f45d1809a1ee211dc54f0dba08ec40d85d08477060411d44378a8605fc21b457d95ba2b8c56d857d159118ee21183a70b6e29a21c9c3d9072518e61fd8eb08c671a14410460b9d9a12c413a80248bbf32941998bcc8ba310945f045b58a9e1094752446383760a546ea83ec8473008c71541498d9e0524318804d0e9908162128e7e82930c941028aa30b7a1d342b98d230472118c2da86210ef205222dac6cf0b6a0cdc6a787471099118e3a68aa30dba08e43c8871b08c5168628485a08b8b05ac3d14205847210843678aa30b8a1d346918779092217fc7a08f0d0186081413382171e1d17161928621029116d619b8dda89db076c636403b84e63464276804300fa23844bc803a892310942a084911b9e16ce0e489108b631c6c2d845a98b522bfa2d8c541084a345c34087c68b5b18643108b3488af1094130843d0d26115a2d4c78b158511ee23d8547084a371a2d3c55d146515f62ae916a8a0b141471b457585ae3b722b9d0eb051515c67868ade8acb15c42b280890dd5104619c84108ae3159404486cf0efe3cea266c4cd09fa1a5c49c451d8a3a03c22b2c5330efe08e229ac339066e253a299c61f0ee914766d481fe89f30ce449b44cd9436070405d44398c561742217c6190fe50c1e349840c85e709f41998102846f186411b427d882e301430d8bc484c716f437d420580363bd20c9c5b50409031e25d8572808716dc5ae4041891a0c1a01ec8f7009900ce031803d096e010400d80330d2200fc17b86e50d1e010c1798e07018e1b74370827d1d0a3a2c36f801d0ea210bc7478de5087235dc7248193144e098c50c44b38d5e1fe2255c54f0eb90f3e36e83ce891f1dd43d344178c3e305a1f1c2731fbe0f8a12bc27322920124673801d04ae104c34a81d1140d104e214826083ff1a7c24486cb022633fc5b581ff077b0f5c69b42798c3e2b620c1c27903050dc6173899e850f33fc2ed8bd88113179411986cf01e20a1c5508088850f08cc143811506e10a1e11986cf01e2123c143841704660eac1de85ef082a104c265448f84661b3c07883bd07560a1c1cf8417046617bc05984151a6e2f6414289f11cda1b42209cd3717b10a1e11985ef0825022611985ef1b4a0a1c04442f9891213dc17c4089846602241b8c5ef1b4902261198089099608cc059823301120a142f78115073e1b4441f87eb1d2a0cc45f1861b1785022608a84171aa216ac04484ab091e0dc2255c233022a0e7c25586cf0bde022420b84cd096512ae26584aa89b334546fc8a2e899b04542d58d5109f20dc2247cd510b561a742478dde896735442d581150dba1a7438e87e70aa2123c66443718712385a142c6a90d4e2f7a044c9f504661b3c07885ab022a105c1198089099a1b141b88495077a0eac1fd8d37050a007c75e81cb02bd0a162d5869d04ee3cfc7b8408989b202242d581150dba105c34e84b30d8a12e41de83ab1a6e1a6428e8c9f1b960b341fd86cf066e0a1228ecd370b561a7466487ad1b9616ea259c5ab022a105c119849507ca0fec2598d5102262fb475e81c302b512ce26c84b309bf0cdc65244d9882e10d4266c115077a) (ReplayFast.packedGroup 6 0x1e5472e84171d2a32bc167839f018608c45f784610f4627fc0b2816b140e2ef21d3c32d03f70eb41db83c1093a16f430f861915aa07ec57980bb01ca3b520fdc6ad0b4613740fd82ec86771864606428586520e9c19682850be6145c39882eb8c323062142c3a70be60a1430c833a850b1afc19485f30a2e1cc48d583a7065a1b8c2f581ff050a00d46308416850b17cc30c841705d636fc2af805d177a030c4ff828517dd0e9e2f983a70783186454d43a78d7e0ca428b91ab0dc617ac2f983a703fe0f021d3c5eb0be60e9c1d6c61916350e9e19485f3074e0eb41e0c61915c50eb628b87310be60eb41dbc61916510eb635985a30a2e17cc2de855d0c320eb41758ac2875b0b441b18dcd0902474c08143a78c322bca175c6bf08d107ee17585c103f50e761968be286770cb45ea43298d7e0ca4067877f04220b542f5832a865316f42f9897a86331ab43578aee819f0e7435f833b0a2e46ac37185f30d3616f418c898f13de1dfc3fa8d5d01c60d546098ee5019e0ca42ab89e8873b0cec2f9856d06330c6419685ac867717cc19d833506310e3e30c8b08867716f44b5417385aa05cc199c2d50efe1fd40748a40865709046e443198c32188454143158ab22bda189c39308460e72188c42319e50c3665c8b3085f3187c5e542f399e6108c52984aa85db20344288c20858f102c37342c5802a0a1a14fc10f16fd0a1e2de856a850b076c6ce42018402441a126cc1b17fa2f943f08bbe8473306c5f28b7717e102ae309895a802b02ac00a8339066e18844a340db86720cdc06d40ab815600542de898f047107ee40b87eb094612a433a82ec815708e440781fb002a093405586130c321884367804d066e2a1c53b8a83139a2a04387847b14e21e3453c40ab8156203c367804d002a137c36888450c1e188413cc337150e29dc53d8df91399093611c8f4303f508e600a83310c420cdc5364231884a2794349820b8b663e4a0fdc0150b7a0cdc0c140ab8d9e013405541ef80860a54215419384220eb45a2413d8dbe0b12097c271086d046e1988337152d02f60688d448177140405d80e5082a1a3202bc84909ee073c0e18d35001e3dd2020c54d01c2211c5c68a6507761a4c8a584630711005e08d8314802b015c2f4805700821dfc10882170fea005c00a892b0c3e14d4004812f1d0d002636482d50d42309c7a680bd14760c4c2eb85db0ba6397c165800881fb1b7465b879e80af010400b877f04221fd416a86cf002a16f42fa871b1ea6090402b8f4d058e0c54342879080af0b542a486331b9101068b08017802e00542de804109fa044c0c783db0325010636785f508fa015a00bc0410bd2005400b804100c31dfc108824117d211f40e78e98808300542de86cf0a2617d400b87f5104e0f64020854708ee0e9c204844d0e5245a465b4041802e16f436785f5104e3be416a86dd196e1a0c2eb879e802f27c400b84cb008217a44f880170996010405984830d52005436785bd0da2187c41f848f0a8e1e0460a806101fa0bcc23b86c9027a391c03084770d9204f418983110216175c229413d86ba21342a981c10b3d03f634b82cf0d2a34dc3ca83d9074e16941ce84230e49018603e83b7079901060598483002a1b3c2de85f50a26010460a861f091e27e42a9884d1db60cac1ae862501fa0c3c33f805a808310d400a4017802a16f400b85e90d9e0184020856480c31514284823906a6389c69b83ee802f005436785bd0a0a17d200ac0150bd2005400b87f505aa09941088061027a032c16a826504221fd4025819901ae0b1c23c8eaa83331b2c16a817384ca3d340a2d1e10629032e279848905aa099402586a1168a032c1eb81cd079104f600a85e9002e0b541328061002a04f410887f500960b1c23c814502d3035c75541458d9e0c2418c8835107e1fac16a8c271e9a0514426835d04820c3a0a2c0c30aa60f4c09189a4827b005c0308319027a20d441f867905aa09943098ef309f21fd40258211168a030c00a82c7132a0eb40368941033d04f619b84e680c3005c16a8265002a01842f48efe80c300542f4806081571a94354833715ed018600b88270fea039c40780c30d9e013400a8cb500c211e467284df0da2184c41f883d108a1fac8a6860f0156048c5ca86251d9a13646814123a4ee459419b8ae8815720ec19b8ae680c3005c3fa80e7101e1b3c02680d305aa0994108804b0b7a137c3098061027a09341488123048202aa091c5bd0c2604f4126829123c2048a09ec3370331048e1ae8cb509be1b4441e914d06de385413f87cf0c3e0cdc5688ad9159636f456640618d9e005c0268cb50fea039c26f86d1107a453416a82650c26209c40782110096005432d865f04820184055c30f028a35a2030c6250d9e0134108835d23ae1bdc3c18ceb0aa2109c24c81cf0245005e36780f1002a16f400b85330bd202ac280847900c2039436784410166305427486a5027a01fc22f8643230e0a7a09ec5010176074c3998553038228da072c11304720f7c69b8e028157044c27b8cff01560a1c1ee82df1a6e0be46878e12815707fc372836c802f00542f486cf002e14cc21985df002a194417d89f1088202cc14284830da220fc41e88450fd646643078caf01ca30542ae8edb0b1a162c2648f99006e02ac71a847281cb0054367807780b6))))) (q (q (q (ReplayFast.packedGroup 6 0x4ce286854b05ea327c0e58c10821f0cc44cd40e1866e35c2067c08d006d032e3568a608153279c59b4015802600542f880778be601da00ac5f10026005203bcd01180901d65bc8bf480c3280c5e840339b423022011cbdd065a2bb200ac1fd0c3a4702009c023002600cc00a877f05aa144c341800f053d005601180330026033c00a80e100ea018403b82630e36151c319810e80c3209c0f78061137d01d607080230066004c067804d0d42076407180750c9e16f42fa871b08fa116203ac5bd1dca14ec6ae86dd0e560a5c27084290f2d00ce0678015027a1b740098023019e1a8400a803309c2059c7ab4033819e005430c80dc8027008c03a87f50efe085c10880330e4e004c413811315f23bfc1ee81cf15f9004e00985e9004601d43bf8211042e1fd401987270d960b5406786a1002a032c0cc80d7015204f2065c02300ea1dfc10887f5019600ce01985e9002500ce01180750efe1fd40618013019e013416a80150066203c41380e702d23b74309813282d3184c30f813302d2108467d8cdd19b607ec674416982d228a467d8cdf19b633a41568c9a82d3108c7668043052a19746da41339b5e34a46a981fb1b1900ce01180750efe084410b87f50186004c16a80cf009a00541958685006603f4099816902cf187c0b341698d42153c3aa81688267008c3fa80c30efe084416a832b0d12085c00a80cf0046013407e83090a3216f4309861f02ce04cc525899d1aa636bc2fb8d8c8267033c011804d002a0904105857f083a432c03182531e6900ce01180750efe0b5406780151de600cc026813316162cac4ee8af50c260b445914033809a00cc099c2170c26187c0b381930265059e19a899280b7016c5424075804616f403a898f019e008c03a880f002a15b4026816716e6030c310815482cf18844f68b8917462dec5b68a5516a105565c48ba316f607ec5b6413d8c260932099c335138903f65858b2b15ca07ec57a4075819e005403a862100b501d63108a8480b70cd44b74033995a2c2c595831905062bd44ec8ac48027008c06780150b7a016c03a8033050e0b5435087f501ae1dfc02586cb099e124c0548383042212ec17d872b0b962f4c1ee8653027a09fc04c815502e20f443ea872f03e204cc2eb80130596059a009c2b71c3210b400940dd964e0cd44e440758226263c413877f0926063c77f403380b6008c01987f50efe084403a80cb001101d63bf82110fea032c0cc403380b6008c16a80cf002a16f403a82cd03b21cac07082070a76012c61384d70066059a02dc02305aa033c02680150b7a016c4078ef30efe1fd406b85190612012c06182cf058a133c10885f501ba04f42bf841d0bae03f489e8b71139618a411c42c586661b242fa405b819e008c02680150fea030c02d80e70c320b3a02dc07700460b1406780150efe085c3fa805b00110b3e6d88d911a5a07ec6ab424d938a08e619a8b2283b31fd401140e18efe008a06ec6c91b9101de067872a80b716f44df81930da9008e067802303b20b3c2e1847d0e36144c2a3859680af18443924023819e076403b80cf00ae0bac0ec82cf002a093406e82dd01c2016c16e8d31080609cc5038dc123c2060401140e180b6281c3ef816503020d7411c40dd819e016c067801500ae093416780e105d6076406e82f881c300540678057182a2efc1b1824d05d61104167861f179601fc0708be517ae07ec4c580c303a63b22126c0cf182a005402b82eb059e280412682dd05be1b2c23442df88822f9402d82d184e61f7c31b835d04bb215c938424d819e016c00a80cf0882015c60a824d177e280412e8bd7055a0cec5f842ad86c615642e2816b0ce5097636e8015019e110402b8c150a3a09365df83631402076c5f2824d0d5e15744c5885114c22f5c3fe86130c3e136c7008b67179608145f84057819e076403b8057019e016a02bc057019e305417581d9059e005412e82dd080609cc50387df02ca06041ae8cc516ee35fc6988dc123c2008e01185b908be104a12ec057019e0bac0ec82cf04ba170c06ec07f0a9e358c0898af11a6a0b7c17082f3048212ac7ea80dd0f0d097602b80cf182a11040ec82cf002a35fc357832d158a0ca416888510f620d0c12e8df5163a168c3ca8483090e2b945c68b0081c303841784057819e0bac02b843f00b5015e067805b002a033c1d18c150882015c30f848f055a35fc248832d158a2b9458081db019a15646ce42ad865a2b1457283631dd5015e06782cf05d63054220861f091e152c1a6849100ae0ab44d0838b1c9e0e221a6c015019e0e8c6bf832d0aba1abc562832903b60d8c4288a610ffa136c700820516010cee24885c285d7033c00a82eb06990ca63f08ac485d7033c00a862113cd076600a80cf180e033c00a861903b10b1606782c4859f033c07842c79c9a34ec1cf840b13d508961d98e4d19e611ac16340cf8d7e1c1c067417385aa05cc19582110efd07ce20a81f306a60892067c6bf0652033c2f581458efe043e0878144850b137457341fb99320dec2fb414585aa0512067c5f3019e07ec30c8bfa83f70cb41c740cf819e0ca428b85f30bd61cc414281fb0676033c19485170be617ac39883a7050907ee1d382eb03f60e9c2d1849d0b7a1ab430c82cf0176039476a861f17910b3e2de839d0906137417687eb0ffa) (ReplayFast.packedGroup 6 0x281c34a826081b7285455a80db08f234ec0c286631d26108c17882ff065a2eca06dc54f0bb2065205fc621017d03666b2875a807316ac2f785e513c900de24186ad0aba1374598830d0dea214442988550fd619f43078caf098e163401c803707960e9205fc5ef18f902ee8ce8c6702d63942002c377000902ce34e9154815343ac110408d811a480c26184651ce23afa051c02f06ca26ec051908080ef12b45d7405b8382070c70f40538256049a019c4bd0321008e3a38d8e80370a242cc8017837a382200ac7190f21004e4cf8428801f005416a800f002e006c347826b00461794009402395f20f5411e81cf06aa0f745a7401b802e1794007801505aa1a8400b8bd30036004e00980168037209c4c74017802a003c36582d5002e47843bf400f8036179400d801500a600cc00a801b05aa1a0c00a803300ee039c061802301521dfc007829f01ce030c28980a880a717ac026401f913e3862009c0130bd6007a019c013003e008e2f5801b80360054011880f1de600cc19b83390d6d00ce3bf880f05aa1fd41d086a301863bcc05f401b802a008c407801b0bde0054011880f0efe0b541d086bf003600d402d4023804617bc00a8023006a014c27780230bde005401180350066014c4b2407587263ab2029c077002a02cc011821d042a030c019804d006a01d405d8cb501b2034c5e7835509be1b4441f88450fd6183c029824106dd03660268cb5076a030c01a80d923d20f3206cc309017f1b4441f87eb01b502ee03a802300ee00540618033009a00d405d8bcf0bde055430e82ce817700d42f7805b80b6187406e407580460054059821d042a00cc02682d51256152c19585ef0e3a18ca029c5690842048c06c861704f100d610c877e806717c4011c01505aa004c011804d00a601d401987f5018602a401a8337028e013452d8d491ad602ec3878edd1b3502ee6d18a5d160e331a019c075002a008c026801300ee030c01a833700260054011804d00ea01dc061805301521c6c01986a10c4633bc2a38475166502ce3bf80148153004c05483371b46352468f81fb1b0502a65768b03162e07ec56f40778fea005203ac0150ada006a030c1db1345014e01185f4806b2bb458b8571162900ce53e83371721008e00a801b0d7e051200dc0130036007e2088b15066a270200dc2d50d7e0e843bf40158026005400d80231c4a00cc00f8d9722ce07c200fc023003600540098e250066179400f803509e2133201ac5ef076a00d200fc01b0046389400f848f00a6053202bc171017628aa029c01b0046389400985ef006500d63e285c71a41007e00d80231c4a007c00980331c86006c0118e25002600cc28980151e0a02cc24185ef116a102c23b80530aa600d42cf4053982a043c08d8d2b10a21ff430887250b56106c28f80be806b006c0f2802280671bac4d540238152006e00d803302261b2c00a80230d3a1794280849b006a05c41ab8dc10436076201ac5010bde179408985c707ca3f9c20a8c108037006c2f280228037008c00a85f1006a05c402982410036123c2f885ef0299006e1ae80230be200cc00d8aa10166015c00f8441002a300c25983751829014e0118015006a05c4019824117d100d601185f10bde081c087403381e217c4011c01b002a004c01186eb12ee26ac28185f30bd6039476a818e8047004c01186eb0bd626aa011c01b002a004c375807512ee008c01a89ab0a2e1cc403b80331386157442888550fd6183c30d80530abe018426e8a47195d014e567832d178900d6587832d1801006e01a85ef0035007e4f88d8a8037005401a80530036007c2d7821302e217942f8849508de0ee41da83f7088203c408780f9091e057c23682cb0f8a044c14c8dcb0215014e01a85e500a502ce0598d1a817f059c637405383de00d434e80530d96044c6e0850109361a5c34882e11fce07fc1f98ebd02bd014e0f780350be207cc02b820b00a5015e22085df233e362a029c0350be2046c0878c150c5602fc02b814d0b56123c20d857f00a6193489e40bf83de02fc105c24106e907c60f8810e8217022412c8d8b1a3620046548a9c817f00d42f884db029a101c24780bf0d12042a0a6c61b021d042e01a801503de17c4220810f03e6081c02b8115043609042d5811b182a18ac20d831300a6009476d810b1b163a0c68d40bf806a07bc2f881f300ae09042d586dd0d3a053405f8ebd2329015e02b810e840f17c41da81f083e707bc01a85f1021e00542868f0503e3186c247411b8236303a087c10f16dd05360a6824103820c3a0f7c0f10be200d20ecc3bd079106663b98158832715642d341718b5e084c1ab40bb8d2619548a54035802600d437585f3135500d600a8013006a1bac4bb89ab1bae1ba41b685eb017500d600986eb006a004c4d54035802625dc28b85eb0e6200d40b88231031d04ce63089fd0916006c8bf8200806b1afc00989770a2e1cc4099806108d201d401184dd03262fac4fd803511722ee20c9cda1065a275c06681fa82671afc00989770a2e46ac37485eb002a07cc00989770266063e081832d04f904ce1d9813282e30bbc1968e5c82d31a6c36d871122b5059e1988d4681c315142d040a9900a03c200ac013002a1bac2f7801501c218740874015802a004c4d585ef002a02a430e8b6e827b16ac08a84251efd)) (q (ReplayFast.packedGroup 6 0x26f2043c3370322044c4f0837b0bd6420c59783f3255642842e690ac80a30cd402780ab0322044c07e837b045a05440df80df06f605440de889f00a2092c1298f251e3248f495580a11e050146190833521923ca481f900b014e0144033817523fa4aac04390cc8143019c19083350562094c79b8f151e66117405a80a10edd054684182531e3d03f685f82531e5d013e055918104522dcc02580fd009e0a4484e85ef0599049e12d81118e5226b207ec0ab212e06f44d640ab8322044c1bb812704522dcc0f280ab01fa096c0a88091032a04442f485e51e7605240ec824f06fe420a0ecd0bd202e0c0407c4111832a04440898377024e08a40c881e501fa2dcc05580d30096077c2f78f3b029204ac0f881d90c9e427414541f18c4a18b45af87090419077e32681df06420cdc642862b191d0656088811306ee049c5b981910452079407e825b015605442f585f30c9a077c2f58b7301a60b5c64a822900960c847a481f1032a271c0f9866d191107ce160862b09da42220cac2d7064208a40ca82191dba3be20f8ca130c56283a0cac195187a188c5a341958c562d0c3118c38822302ac0898377024e2dcc0c8822901fa034c0258631044617ac2f983770222193409087090c160c845a586231881044632581df064232446438627191903f6093811306ee03f43188b2b02222ca4145861103de2c92088c1130c6217cc59540fd8396044c1bb812705ae45c4093811306ee2dcc05582d7235a030c114804b038207d40e78f0f022206542f985ef16d23cec0a480fc832b044c1bb8127045202ac0e0816105ae2dcc02581f51e1e04440e791ad018607c40ca81f3154603f4202916e83e71794875419583e2044c1bb8127045202ac0e082d716e6012c0fa8f0f0222079437090b50c9a1b340ca899f030a3a9c87541f182260ddc0938229038207942f5864d032a06140f7c5f121d506160c285928157044c1bb8127045207945b9804b0322018c072801703960ad412d894b03e202ac2f5895d12c219344ac862b03dd02ae2f68957213a02aa0f8c12702260a2c1bb41efa19a0c0481441e59d020a2a093c1190be604642f88127022604640c881ef012217ac32681e502262a7c0c881e303e218ac8669029060205b20f7c1c103de2eec54441f1952e0c6c55741ef823207bc0c881e583ca077a0f7c1130bd619320f2c32d02262a7c0f2862b02320c842f58bac83cb361c41b41e39b0e2a6a0efc2cb03b3433412790fc8377151c6924195a1fa0dfc8564127839607040b08126832306448f181951fe208fa0c8c5eb0489044e3988112824f0ad446d8126831f003c622832115b904063538100830b18ac3148b1882e7181413d401980320b94503808082e31a2c49a41678f0a077a0aac32d001e0c844b8409f830209cc04f414d801e17fa097c2a1053601e409741238d7e471428b817281e3293c4a140d189020d8418f401f8d3a01fc0688cb30f7602e40c780f11176456c0e38ded062e09fc00f40f181e2117c10c817081e303c437180d119661eec05c818f00fe1a740a68123075e107c679899f06a21fea0a6c0d119661eec05c818f02aa1c044178357075e0094137814c82ab03440bd87ba81e31a1c0788666829b1fec0a640f19dda03c40688cb30f7602e40c7807f02460ebc20f8cf30ff603440bc87ba81e30b2c70c40d182aa06140c7869d0dba16ac67b80d11dda059c2a784750da603c20c7c18f0b5619ec09186410049063e1d78310830b153c03f82a882ab05540b880df07f105c62f8811882cf086476a415583c63bb40aa86db02d2174407841559dda05342a7807f0d3a17c41e1871d22b63d2c8ae81c10b2a1c046f08021037618e4733414d876a33ca0a2c5451fc1027e04f89ae82572c7400782bc822b003c79d404196262c0c57680411db22cc44e18b110c4a2c3c74d8abd1ac2003c556404190aa183c429884116262bb43578b03022a275c020882d1629045642a860f10a219e42ae822f19ea076c4ab84dd0b1e2b7c235846d159e36fc1d9854b01862882020cb1316062bb42ae8115159e45ac27284dd12ae2b7c020812a822b2c0c5768169162e053456f84dd028a0454589847916ca0b1c57d414582d22c5c2ae81450fd2453459892710fc218941ae8e571579053602e855f15f6255c2728224828b01fc24184dd195e3a54061839f196638a467981d315f6102c31e411582d22c5c2ae807f1622334476c8adf10a2215424184dd0fd6183c54c41018d6a1ab4649403380660402003c0c303a6001a07ac0e71ba6103a024c5ab01ea09cc08a841904aa012209fc219046504f60078376825732c4588412792e20c844a441238436084c012411b801e1d3208cc00f0329044e026819481b7036c085c11f01cb003c62a40db83a6047c007813f026a018c01f8f551fc613fc065c77b023902fe018827a815307d413b80cb017e17bc054407780ee12b46a540cb8bde08843508ee5008e012c2a487990e1630746f740bf806237ba058c0e5191e0f3c63e8fdb01ca323c05f80b1192628540858c73084a3f5464284570922191c62c81db0aba032c4c584db040a313205fc18d01ca323c2f780db017d042e07285b1191d02fe05f8b4881cb03942128039021628541da823b084a33cc09e410b831a046207cc619191d039630c8c7c81bb) (q (ReplayFast.packedGroup 6 0xee42448b6b025a1a7c10085650d7a062a060c3a91cf203541d4848916d646bc3b084af220e0494060827e820f0f9489040d5825a0ea42448b6b09e61a7c06a917f004a343c086810702bd0356279813b021a035470881c9224206f41f3815a82771af41d4848916d600941088118826f00944708ff2825b1d8400786e10dba1b6c36f86e50f52251400241259d6a0eec012410787ce0ff476240c7943a031c6ad40ff9ebe13047d640a383ee07d40e8918e809b12ec02a855d0099028625b8099054101060208b16811b0e6c0e48658809b1554524402f809a11140268669009a17ac017405b866a0c844c3402f83b2077c00781e3011a00bc19a8321130605d430c8986805f01343888dfb0a16136c040802f025204946c9805b06462a9a02dc04d195e1fac406858d0aa625d4051402f89b6013438886b90142142c1fd8407010200bc07f80c300b63a2207fc08103ba013438881751bf60164040814303fe1d9a017c081027604dc09680ff02ea0164026802f00b63fea017c46d029e00bc1c287390a6e2e8207fc17500b202040268a250e2237ec7fe81ff101a16342a981c11c3d028e26280ff0986378c5578aad0fde168c2e7408d809a07640ba81e30a16101c20083fb0e22003c35c8dfb0142289412281df09b6041c2a98e1f011a016404083410186028c2c88e1b02523c4a051c80d0fd607e465781f2811b07040f881eb1e4e431c86290090276023405141eb84a63c4c79883010252130c4c04107809a07640ba81e30a16101c2008711001e1ae46fd80a1048a077c26d81eb020e016404083410b16030c40681ff8fd607cc6f181f98c322b7a0f9c61915d907c678e8253210107ae0ba804d001e091438886b901420764200840705963cac85d901504a604b404041e38be201320efc04d0be2077c0ba8335136618644db41df83be003c55541df864602020ecc731009905d62f9804c82df0d8c5bb4139827202020aac5470d361c6423a4139801e0c844bf41178636013a082cae10dd212d2040c11712ae04142f9808112bd045e2f880e4820b186402cc00702c22a6a003c00f156601640078ab302aa2c9c01e8b090a2e1cc4594810515e6001c5718139235a314c2d489da800f0d9c0b78c99000e3f9201ec00f156600f41928b26807b003c01e81e280b30c8c4ae403d80b22ca401e811680b3003c5598367064625740ba80590a2a2bfc56184fb15e62ddc0b2816115360b5c84b8e09151610147a7419f801e17e2058c32d0161015e1dc8056832b003c7904191801e18c20c4c00f109505662db839280b3003c0f1817515fe05644ed816b001e2acc01e8b2909f601645794175801e11c429e86df1a4905860078d8682b3056408bc95d0646045a0acc54903ce05640aa8b2682b31c640a84155801e44fa0a8c5151242113c2cd4117801e2aca082c5f10be62c4c082861f15a904162f985eb163613ec58483670dde045c4288a43192e36f4312810b0aa6041457f411789f60bec2f981e30646257458485f116261ec43108a8302a2276c177863b022e2b0c3c5894d15fd05466fd86e901be0aba091cdcd10a216fc73140098012048a0a5c16b22ae24a2093c441024e17ac5fb41278882049c5ff85f317f6003c5d48eb710a61b642f88bf508722a4a093c4410cd2013c00783231751044e11b81f880b30da45bb404980b20122088c10f05d202c4593410b8b2606142c440fd8a960efa07cc00f18460c8455d40bb81f202ec288838681f302ec1c3851301c902ee2b781bd03823b447c340b583ce0392051c737014502c619080a4808b011402381ea815f0cd454440ab82b20392053c6a10d360462052c00f1766029463e800f1e0e2d2430e85ef191d02960078bb3021626243108b49014a30b416b8edd1df5029600780f9001e14bc19f800f009a0ddc4f080a5142a324c3508779189a029c639814701761382053c00f055a029c63340a581be12ac05240a781623bea052c00f0a5d02860e58f22813b02dc5cb8ec68113003c19a8aa4810f02c463340818d9e0392038c5771c3d018e6d9808880b316ac130821304360624213802480a302043a8404f82aa252201fc35d1cb6295a016c04f01560644089803f00463b4c85f80591e5e01440df809d028243a4031802c80a3044c027803f004602ac02c8f2f0322424409d802d01be035c072894b135a014417e40598226013c01f802301560644394809121220bf406d894b01be00b605581910226013c01f8023217e00b479787290122021c84882fd203e273c0ed8aab00b228d40a382ca80b3417c6e8839121a2435a016c0ab0322044c027803f004642fc01690e9013a26b2016c113009e00fc01180c30156064415b802d03a606fc0de82fd203e417c4e781750702460c3e0873d0cf235f40cf402d80b202ac0c88113009e00fc01190bf05d2424401680710d9e348c7908161038a3742038c03f0226013c01180ab05d2064485f9091005a3e8c6be873d0a7201c417e833c80e3044c01180ab1f4607146e8928100e100b691e91e921720a040a5802c813b029415281bf015e407a043c0ab0221018e06f81af01ca30ec1654051823a3b9c165403f81560644093804f015606440288729007e018c06f8087217e424412590b91ade48f41f983ff2556435c7d1910121fe442c1598069013a) (ReplayFast.packedGroup 6 0x145c1f881a912e6000c780401f80d6004c032800101ee0d2c0e28f5d040a3ecc6f9854f02d229642288cf31ac63e8400f8fb50c9a01e400683e109863ea203cc5cb00d601947ae808b012a12ec0088f890bba0fd4268401f800201ac03280131be6296407b81690a9e358c7d0809f003e08147d986f30225004e10280f702de000403c8cf1002607860e38e1e802733c403280691bd2071c7c6801303c23862009c06900ca33c40e28f591f2a37a48c480131bb2130c00641e194b20b2a0dcc6f302ef238c0acc35f01ff003c4674079840a03dc0b78e3d0c92000403380650ff61b7474980790a9e3b346b180ff1eee3de43dd81b91ed61bcc0f082ff03fd03fe36e8a591d9a3a4c00081bd02ee3b24012804b1da901e6102864901ee05bc00080651baa4624730820b038a071c009820d001a083c7d380ff00f20484405858b02b210ec478415982b217cc0be420f801a01941038faf09863d82106c0651f4a3e7c7ad84c31206242c2ac89008417081432480f702de000403380651eee3de46998207027a3daa103c6f3001a247c2aa8916840b03dc0b7800100ce0194034917b0392070c0e681cf06963d9c3dd8e3d22fa15fc27f8d8881ef05bc0008205040e153c033806500d205e47b387bb037209cc0e081e10862425c66880f6840b00040b78205085a09cc0bc8cf0840f05e41a5420580020d2c0358065037a3df40348f91069e0dec7d0416f800205bc2a18181036e070c2a184a683ff02bc433416f8dbe150c61d816f02d2007c000817b0a86019c032806906963d9c2128eaf1ac63de47b581f70de61bc40ff8629013d07fe0338069167223720fbc9270c2624c20b7c69b02de1c44660416f8dbe150c61d800100ce01940bd8d631ed6027c30d81fe813f24cc1b188de80f3247c1b180f8801b242c1b188d480031a6c04f87111982000404f8711005e01e4013807f001a0e5c0fb816f0403187c473416f80ce01ac0b787cc83ef187c472416f82de187c456416f900618d48b6861f11a10036000809f0e2200bc03c802700ce01ac2f888d9121e22dc8b687b7072e18343e688f88003027c388807900fe0a0434d808b001a0004049806700d601a41cd80dd1a3a10b48238295052605bc81d85e320a616f48a2903d0492083c33287a103320b0a0f8c61b11d905be03c809f01ba17cc03f8ef881bb09cc1b9825e813f17cc04f40d580ce01ac034890d01f2063c40e8928813f01e403f809f01aa05bc06e81590c3623a20acc06700d601a430d815881bb01e404f80d500fe03741028a0705ba0b5c097c8c90636049a06ec06700d2066406e8273176a412412f81c1039e40ac2c3904c81ab019c035891d126624540be88430ab2183442a8c97119a0b747348a0706ba3b0c6de80a18bc620ca04fc079014201fc23f812f1266019c034809f11be24a431a88570fc22afc484409f80f2028403f847f025e23bc04f80d4825f150c03f806700d601a40f881f7040241bc824905d052a0a4c0e78df7025e2fe2100c06700d211b447888d1125218d442b87c9226107de03f81f708da07fe478836311a107de033806920920a4c1bc905483e3027c0ccc61b03fd028603f80a080f305ec0f887170e2201fc033806b00d201e4050817d0c3623c40acc8d102b2239a0bec06700d601a449988df122a056629089288243019c034924f0242245c49488d68243493c8d0806700d601a4421852511c619dc1a440a191d2186c48e4079814201e40be82070242098206ac615125902860f887170e2201fc0508205085a080422481c900ce01a40c085310c3624cc46f8d3312520d8c484863504b9028605081f103921b8c03c869b01aa14c421b86d322fd035606a81f10e22028414a8cc30e2e01fc0bc815902df24cc30d88f082b31b8c0e4801300ce056446c890f02de2412009c1c523121a6c35e8eb30025056638b91310d5a019c03481f70c3e157459c88d08227186449340d583e21c44050829519861c5c03f8112814307c410381c90346069c03c807f0142035421b842881431c4438b8bb502b20e340e2820b05261b5c0cc80a10811082e38b874e81ab01fc0bd80d4840f07c438b807f0402186c49686130be22492102c91b0c222472100c8ef03ff184447641f183561a6c23a81f10dd907e668581f11a1907de4828619121107ce7c58fbf0b9a3eb20f8c0271bda1b840de827f03d7009c0e280691c661c340e48eb883c720cc033806500d23d9c1a591591ca63d947bc85cd07d63dba0efc8970d622ce20ecc8c1064222220c5d19d004d05d6057885e8193019c0328811033a0324027415b815e21820a7c06700d61f348a188f282932324193888c8287003c460413b801e21b2099c02f023504b60078148824b049c0178b0c815f003c08f80ae800b1b84002410d8b720e22083c37307c5030608380c101c9041e08384f309121af41f28bf2820f03043d486e91bf60392060c0c10f521ba425a84891dee0462060c76107520304092853f01aa12bc2448b6b09e60094086815d075212245b587610182049429f80d5004a04340e1810681ab16e406a412581820ea434f8475024a39e432d8e92824b328406083a909e61d847278e7904e204941ad85ba824b03041d491af025a1d8434f82711d2616ec09986c70c99035613885ba818346bc3b080c101aa)))) (q (q (ReplayFast.packedGroup 6 0x9d400580d701d2024c00690331ec620ac042400d83ba0522005c72103661ba40228dc2800b000c00080310b6a2d94002889b0c362292002cb650c3a188c4774003801e002c001800100ce01ac032800506ee003444c88e311820d9c82d8fa10356004446f82bf0592439a008c69b0e2e1f9c52c8475125d0036000800300160ddc002869b00ce01ac032800d114e233c1af905b1f4206ac30e89330e2e1f9c23a81f6801b0004001800b06ee019c035806912520d8c31a90d310ae00346ac86f900221ab430e88330bce2332006c06700d224a431a88570f6e18340358553001a232442187e1118e3384462400d80ce01a4494863510ae290c31282028017003c006800b0aa60004033806b00d200440ec892916721edc33886b10c1a149c30e88c716ca2332009c61d11990046033806903be2262006c001001a000c00581c9123e003c47188a7004e1a6c033806506ee233c1af8f6b0c3a24cc38b80a9036240bc0ee88670636342445f400d8006002c0e4806700d20034471800f06ee233c1af9042801b000c00581c900ce01a4006800f06ee23041b39042801b019c0348363027a410a005c0690026002c001801102ee0032008c0690026002c0018011001e0ddc460836721b10046001800b00d2004c1b1800d827a4362005c0111066004c000800b001a37d448d86130bc22462005c00300260044419801f00160194034800f0bce0ddc7c681a3176a42142c390d4803f004c005808b003d0046009800b003e022c005808f0022069c00981a300060004034800f06ee42147ee837700d204d4049850321ae3b9c2c2800c812721741908080811f002c009801f00060194034808b027a3e32045c367001e0d8c460401f8006007c0018001011d007e471806500d2071c0ac8f8c8023172c009800b0006000403280691f82007c008808b1216023c6ec84c3038a3d62047c8a70356068c0f5861d187624ca045c06700d215743568c1f11a9007e009800b0006007c0d18093037201a4842808f21aa161c0454093800604f200fc06500d206e40e38f8c8027002c0008013003e17cc16481a3038e25f200fc001000605cc009801f0be6002c0e380651f4a3efc7dc809f0cae0b347cd401f802600040b9808f0002456403285eb07d607cc41940138016004c2f98001000600340bd817d0be217ac419862b0225004e0008173001647dc001869b0022004c04981ab0346023c376801f0b0e161427f91388127002c00980650002000c0088173012606f47c2409382e601942c284ff1f79004e0328001000600440b98093012a06f47c280bf002619ac1bf8f9c817f02fc2ae861d113902fe30e88a6812b05cc8fb869b00ca3eec2c185871f7a3e140d28ea281270004001801102e647dc34d81ab0346023c376801f0b0e161436b9138803f42a42c1884e802724cc2ae89088017000400581730002002c05f80030002019c032806900263ddc83d808b011e41cc04982c920b2195c499817d11be150c07d8b390d5e2422009c01f0025023e2f98bb4803f00042f98bb50bd6078a009c0270006000434d806700ca004c7b9808b0126007c164905506fe40d40d681b103da1b5c0479071057e1efa049c71708b1022e000808a8027002c30380010006024c009808b801a17b404540138026116400fc93302fa15742a1801e81271ba438b800d002624cc0be855d003f03ec484401388da187444d88a71d421564450400b8002019c0348cf1209a004c00f80932092025400586d72096160c006c00d1145002e00f8ea900021a6c0054095803e3aa4000869b0e2e002e005808a8127110c1cc84b10a860c1a005ccf1004e019c034800a8117228c3108918803f01a4033904f0006007c48f891b0c5218b448e80798bce20ca00fc06700d233c4000822b2092009c34d85870b0640ac82586d70361004e0338069209a33c4001800100261c5c5da90490c4a019c03480110b061b5c82540138c4a33c4013800300021a6c0338069036240ac0088587209219745da401180ce01a448f80f91146307c35688330bce003630e891c8017161c0d8902a8007000434d818d0116025403380690dde1b6c01786b90006002c0068e1f0c9205cc678904d001e0dc40e0902b002208ac21890490a36161c2b381271192172418e8166802333c403380690c7e2ed416490492082161c45182bf12390036005800300021c4435c869b001a073c009800f0021004e0348067208633c436d84b903620b24009902a80231b6c017857b0021004e1be9040802303ac1738430801b09ec30281cf22f9002e0e481e080071c4436d869b0006002c000806700d601a4823827b1a8601ac0338069208e0004388827b00061b6c34d863f03620b24819837f20a5002e0d586ec80070d2c00181c91c3d000e0e3834a800300041028013069607840008013069601940358003038e3e82001c06b0026019400080031f6a007c0b780f7069607147ae82051f66002c04a8093040e1bcc25d88e311e20d7c084861b0c2a0a32001c00100260d2c0e2820500d601940e38fa10006003427f84d0801b12ec0358065069607147ae800d0be61932006c08b012a01ac03285cb0bba00447c4400380020194035801301ee0d2c0e38fa102de07147ae82051f66003426184bf1f523ec42ea834b00ca01ac6f9864d1876) (q (ReplayFast.packedGroup 6 0x2434001806700d6019424e87cd01aa200c3178811033a265c093400d80060034024801100ae013c02280030e321a6c23a854509f623ca022c0570bde019c035806500d21f342428803029618bc31a8811033a030c022861b012615d445e4057800617bc38c8009122a222c02b85470c36239a02bc0090002062c3c1832d11650126004804900ae243a037c31b118d015e00480030002062c0dd820080930034001871900221a6c033806b00ca01a4024861f08ea151447c87cd090a200c0a5862f0c362364408819d132e023a027c06700d62e9430688550ac2121c03280690296325c5bb8a1108b60d7431281d51cae230471281388093019c03280690092200c3178635033a24a40618045800600040c5806700ca06ec02288d1102246c4456404980ce01ac3e6804580061c6434d8001031611d40dd854511c90036001871900220024033806b00ca003441288230c5e18340228049009e148c2a986130336185430889250b3a23aa027c0090c26243a024c00900061c6400688230c1a01142f780490c222452024c5ef0012000c38c800d10461834022806700d61f3402b8744808b019c03589130f9a2e9429188fb120e154c10f400d800601ac034800d008a18445db80791d850116001869b0002062c4918619125a187c27088ec801b000c38c8001031617bc006892d016607c2006c00300d601a400640118002004443d86110c2621f42f78878802300040058877008a18340078010808b000c38c8009000221d4033806b0f9a2e9443884b510e50046000886d001621dc004800303161edc42a8045148609cc31281bb0731002e00480010016220443a80110275002e0058049009e22fa024c0090016019c03587d90ee2468442188b30636003c4634035970208d4051810c8017002c004806700d61f643b891a10242210c4458049006a243c2b986131225012619088c680170ba4004800300ce01ac03289170fb2076c3b8845b234204842408485090e148c16b80271216154c35e84f51a7e134a004c00b001203fc004800b06422252004c06f0012000c34d802f0e2222ac770804911520c84442406f8636002c07f80090286000c388869b1dc2150402488c30c3617cc4664049873614a432c4013863621b2004c00100160024440802f10d60c6c09d400980160cfc001869b0002062c00980090a7e012448f87190a0e013c45f801508ea0f1a027c31b01fd012601780bb024e0c6c00788c88013004c0338065001200bc05d812700de063a004c0130016000c0338065123e23fc38c853d09f6242c00487b30f6e1fb43048e050336219c0e98150801314f40018719001600040c5806722da35ec45f88cf028e1f9c71280090fe9004e005800300ce019403487d90fa21dc4927916d068e0d74009802701fe1f643178815005e387c03885531162137467a402791fe00bc45740138016000c07f87d90c5e205401787111c3e01c445485531162025c67a84e5009d002e009800b0006019c034801f0fb21dc48a6924f1252009c042808b0c3e012404f809511b1027e009800b0006019c034801f0fb21dc49278929004e02148a6808b0c3e17b4024c8df0092249204ac69b0e2e3b8420188330d5a025434a82dd0fe21894521861f11950256139809481171a6c46888ef04e61c5c770840310661ab40458695012b281c3ef852d06ba37ac15c408b8fe20984312852b148620644614085804e019c0348013003e1f643b8924f1252002c00180010316150422b8c3b11bd009e03380690026007c3ec8771249e24a4377800b0ca2186c30c802708ae23642d585e50835009e468804911d5007e0008869001e0c8443640138016000c000818b0026115c024802711d2187c48c40138016000c00980f90be6237c0aa861b11a1004e009806700d224a431a8857197620cc2f580028027000c000818b003e021400988bd1cee2472042c0030026247419788651c4a0c6c46640138be6000a005c0030026002c2f9892c8017002c0098003010a022c049871700ce01a449488ab0c2a09b4468409380ce01a449488de8117002c042916d065a2222042c013010a01ac03487b50f6e17f43048613176e20cc049808b011d024e00185e3124a1f640a38918811f22f42f788b68117000c2f38160810b000c000887b10fa184c2f688788027184400940458002019c034892910dd004e005800300ce01a446e89290c6a215c65d91308017002c0cc8012804f14f469240138016000c009892d11da187c2f689228027000c34d80130c2a23a43ac88ee803f1c5c38c891c8027000c035806900262edc89840138002160400188250c5e17cc771400b8a8200040c58003187634940058003000201ac034892d1dc61ddc30985fd124a00365db80a08017000c30886190be2248a002c54501c214240a2844b22c6166c0e4834a80030004001c0b1112500060fc800f0016001400f800d0e62003c005800100063b9c09780130022229c30e89328027004c44b4003801a1cc4007800b0006000434d8027008a225c30e8623119a230c38b88ba808b004418d88be80230d9c008402780ce01ac48f88c916c2240a00fc8c7063622ca008c06700d6210c6318e1c801b003c0058517001a045c42e400d815e002e007800302f2000c8d982d7000200c434d806700d6019484b8e0906b2) (ReplayFast.packedGroup 6 0x1d438e855100a5008600786cf025a0454551806300e22dcc10a802f0b5617bc2f28250801701c40078aa3025a1b3c08a80630b560394001818d154204cc0a681910236087410a8b8501be2d8c0058021075617bc06c8075081601541ca82a70a923092038c12d0d9e045409f811880df152c6b9406b822a0ba407281e70a92186452f810e80d3029c2704067814e1df2030c0a722b501760538eca80b7029c45d4053814e1bb2028c00317320202013c06100b617cc2858067197a003c1d98761000a027444880ed00ba38c424685f100a200bc51a802700a601dc30c830a80a70ddc0f48053045a285c4d881d709ca42aa029c1e900a5009e017837703d203e462d802700a7424c49f861901e1009e02a8973004e014c0b580db205d019e02d8061005e142c02e854b0ec215fc38c84770b2d018602d85f30be2003c030800300b2019630c8a9480c3000c02c831b02d9016e0728dbf01ce0462028c0ef0a9628b40228ef100a1015e2a080548047000c011405580ae0c6c02a4057801e000c554405580aa015c2f9800300c22bec30c800680af016c02b40619e0e016c03085f1170618746bc406180b617b402b405b801e000c64e405780062c0202ac0031521011613a82e303a20112027c00300b1013603f86df0dba1ef2024c559090a3732022c2e3015900fe0bc80dc807300bc08c4037810e322a01ac0030101009e0268055032628fa00fc00315dd0006000873a802b000453f401383d20ad2008c0111dd208447874011842e36e2006c36905a61ac4241855d24e21374091400386420cb400183370149002e119821d027e003c55181951a263252004c4230071000e007800b001a003c2f9800b002217c463d85eb190600240178c91002a18845a385a30d5a004c62b80031426184c267863b1911000e00785f3001600442f88c7b0bd6320c004802f192200543108b470b461ab40098c57003e000c13287230c7626d2001c009003e034c07185f30016003c00a8c71005e32440028c4b00220b6416b80031855007e00785f3001600442f88c7b001200bc6488005002a18845a38c71189646c4135826718560b6c16c821700070ab467e8002802b002400889350d0a0052009c00f000a312c241802f192231c40fd84dd01860bb46fe8794802317c4005800f0be631ec30f8c3c801b17cc02d400b8012003c30d800b0c3230dc30e8f071675002e2f8800d001e0024017861b0ca2002c00285eb0c3231dc62382c10c56004449a8c6b0c3a00dc4da8b4118a218ec01f84cf0f92018450640118c56001462386850d7a314401b801518d500360078009005e17c430c8c7e8017003c30c833513050026196800f02362ecc2f98bb10c3217c45d5400581ea039c6344003866e02c42f98321001e000c62f861918c9000e190800f065a2e9c19b80b10bda319430e8f07167d0006007800300020cdc4434003864a00060008003000a003c44b40058006000419088828007007c0008003000a00240e981db03aa223442d85150c3a01642f787d303050026001800500120afc02c86210bda223a004c00f000a221c00f800300ce0194034831b110a00bc44a83670bf60e0444487c1236219e40618196800b003c00180050412187419088cb0bda2332002c2bb003e0194034828f0012075419680048013007c3ce860900ce01940cd4005801e001419088a8800b003c0028321119a17bc31088ca800b00bc00f82bb00ca01a4147879d0c121f643cd914d001e000c190837b119e232442e87c9126a1aec4194001800600040358009000a00bc388800b001a1ffc008887510ee21ac4399143100618d48b6886f011a004a008c005000600343ff800b0e2200bc0048011004e24343ec8771249e45b446b808d00dd009e002802f0012002c001800d0ffe0044033806b00ca009c481848708b6075474e8862804f1c44033806b00ca1f640ed877108b6493c243916d11aa023418d88c48023019c03580651166049c45881db090e116a006c00b000a00bc37780090002019c0358065001a22cc4358127004e12140ed845a801b00140178009001a00d40ba802f0022056a01ac00f001a002c0048035008a0044037404591ea063c403814e806b00146ee80028023019c035806501890036002800300120004033806b10ea21c43e688030c6a45b443780130e220232005c003000a1d9400180050e221bbc033806b00d2002c3bb87710bfa4684927800d0f9a148c29280270aa619d48b6864911a61894083860111f50036002802f001222cc8b688d706361cb4463400b800a00bc000806700ca002c006819b0192075442f400d805e02bc42c400b800a23dc00140058012000c000806700d60194005800d122e220448f800511fe1f34242880308b618bc0ea8811033a219c45f80c302e209aa002c0030016003448f871900022204004891700ce01ac03284b51216121c292845b1006074c0ea862f10ce06740618004801b002c004800300ce01ac008800d121a01140c780350ee246845d289030d7a003c464831b024e0c8c07a8862806b002c0068009002201140c7890d0006019c032819d018600d407c836316ee041448140358006002c006801100ce0194004819b03aa218c0ce80c3008a063c28780491232184c30f891b006a23a2024c0fd11d2186c2f6891c808b))) (q (ReplayFast.packedGroup 6 0x145c17e40418012000c0128081000a006c006803b1cde00240068003004a0204002803b0602006c01781c31bfe12fc57b85f30bd6001c326801f0c56430a01dcaa7155613745524033801200340e18003004a020400d826b1ba6057c34591ab037a0fcc3748055006600846ff8aa680731864020402980522aaa012c00300360034017811f00a200940948131006f0c8c014caa7194e2ada012c11f0036009406d8ff90e52026413340258012006c006811f000639946b38f1103d206340d781a1035a070c7ad90210052026c010805f00aa043439c80ff18f24904003861b00e5008e0f780088037003c0178023001217c41ae918121d6006c001802f06ce2c5c3098b2480370d748c090eb00062ac43098aac801b002438c8039001a0d7428891ab0d0a1a2c01b909723022dcc05c81f5009624ac0128d0d01e6006c2028cec806f003c01b800d8012003449a86850e321e0c00480030be617c42a38102806b00bc07d80fd163d0036004800f007200bc01a81cb06ee02642888017001900d60078009007213ec01a803b008700fc06581bf1e1100ee05b803a807f0264732403b8a2200b40a08729078900e600487190a2225a201bc02f0045009e08e80b705b60bda010c02f00420c54575402185d215542b08124803b0a24268401985ae34fa006c2b50069002604980270011002e31d8010801300fc004800301da17bc08a861f010d002601f803b008604543098071008a00dc00c8043022a18840048097014e02b400580850152003403c4009808604543108019015a002c04280a7008a002405481150c4201ac059861300e20234066857300ed002602181150c420064022870f00110066022800b0086045430980710dba006400e80a50042023c0348019018a0294357809501f2039c07781db14c203342fb80d917ce01da010c09508f2013469d80f901ce0b1c085401d808a002c02181150c2601c40078039003a008402380630176022c033800d00a5011e23c866f099d008601c801d008a010c08a861300e201dc07b802101c900e60228043022a184c03880378dba01a200ec0450032003c06c800b018e11e40218115003a00dc0c7809d0aba076c53080031f8900de0638483006e028404f84dd05a600e406b83448073184c038810b01ba3f541cf860301d500de3098b07006e003400180b0803b006406c80c70086045430980710192028c05f875f055a0b4c02b810b003a3f5403680eb0fa2168c0b280d1021a154c6e640218a9e01fc05e8020801700fc02780390016000c057400b8086045430980710dba011c034800f0072006406c85e901d6040402481070015012603d80eb00920b4c03a4049808604542d1800301620124030404780860454310805a804311e436e80211a76190c7268e930f0d011601f80ec808700fc2f780ec807f00fc32880c0807f186408a861100e2186c0c48077054603d201dc02f0072043a00ec05708a10066078800f00de00fc08980d504e6045400c8d191c2a011c022804311c2009450380b916e610ba00cc06f003a00fc06a801904e60a2c4bc923d03820b9401d81cb0fc61e3c055406f80de035200ec03f01aa01bc139824705c60b9421e825f0212007403e882a803b020c00e8226803309cc76e869507da0064037c2cb1995006603784230031035608980d481bb015c085844c8183000c07440b581c217bc05a802701820372070c0c1004e0ec405ac0c10be217cc01389e88127000c04380030c3e186c08a81190bde001a035c5ef00d501d6001807480d70454310806a80f3003c049406b807e016e0018078807f044c08a861300b600fc038405b82f2016c05a805b0a9206dc02d811301c20b5c03540e18226016c1ac829504ca01ae0358076807b00f402a80ff026d016e089805b01e2038202dc05b02221c72089ca0b0231044602d871701e1035e06b80a10aaa028a02ac40d00a904361b580548217109402a4109830e0152083c57900a904160c0805481ff125c02a405d8a860152026c04d00b9034e00180d281fb172c08540fb8dde0612066c0cd0bed03de18d819e811b076c059407b8006023201cc5f300710026004807a80ef000c03b406f90fe095a00cc04500fa111c012806f01720062078c0f10516046207ac003010d03c613980710bde184c08a4071800601c2004c00913cd00de004803681df00246cc40c78012031a076c009022103ae004812a81a3002406840e980122d32073c00904d103860048b5881bb00246e240d98012278206bc00913ed035600486d481a7002419e40c98012341a062c009195502fe0048d408177002452840b3801227b2058c009161502be0048b2a815b00245b640a980122e22053c009174502960048cd8814700246ad40a18012365204fc009192502760048d2e812f00245a840958012328a049c0091691023e0048a22811b0024562408b801229aa043c00915ad02160048b7a80f7002459b407980122a1203bc009153901d60048ab480e300245914067801228f2031c009142901860048ae480a70024518403d82fe0152010c07f00c2153c72a866100ce01ea005c9a900a900263678119025a1b3c08a8003001217bc01e861d00e2000c007874a8013003c551812d0d9e04540318215043a00bc00586dd0b5603940108e0d01a6039c1d580090bde) (q (ReplayFast.packedGroup 5 0xc00085f300b217c403240058012000c00780050be205b2002c009000617cc02c4001801e002400085f10006001404085031dce01640fe82ef0016040a002c009005e00141bb8001016a000c00d800d023e001c02884eb002227540f484ff21210046004800109fe0024006811f00a2000405a800709d600bc0028377003600b461782670dd206d401f40058012000405a8003001a2dcc27f802d000a46cc040805109d6001e1918088800b002400084ff05ae2dcc001800d000a001c0408d3f0025001e00485eb0be608a4001801b005e07940039097230206f40118645006a3a5a003c00916e6000400284ff1dbd001600484ff05ae02441f9801c80030014004802f00020ddc16b8229001a073c001801b09b6145c69f808100a2005c04c83050042001c6568036800f08a45b9804b05ae003402e8105007a0d640118030800b00bc00083770452000c00c80050102005c04c82b4800b002400180010be60164006802f06ee2dcc01680050c3217c45768adf09ba2c0a000c0090006006c0068001002a17cc0038517002217c40e681bf11fa18645814011880a002400a85f3005e007c28b8001004a19340b180e3001a11fc6af8003038a006c0088ee912d2099476686e90d2e00d402a8021221900960df80008023002400a80030be2003401785f30a2e001c00f8001038a425c0b182cb08fe037c3268025000607f4008829d1d9a4812012c02f000600e48f4401f8bd6002200ac0010006006c04080b70086009a000c009000217ac12140018012000c0128081003600a401580090002074c0148003004a0204002801b001a00bc26d815d0186037c2f985eb000e011c5828b0d0c56193481140018012006c012800301020014014801f00022b6c00a802b8a2e407a00ac01b1f86136c250815f07fe406a000c009005e006c0128003010200140149007008a007c5b98fc300023fe465384db006500067fc800301022adc5638af715ce0c0c26e8483203e055c788802b00022e1c26440018ab600041c085fb0f860aac3078e750029007e00480450052006c7fc8003004a0204002800d005e054c01681c30076408400f828515ed007e004802f0aba17cc2f580070c9a010400f4045801200a4001800d005e2aac58685f30bd6001c3268b05008318ac70540298052002400180250102001400d800d005e0ba40e980410602011426d815d0186037c2f985eb000e011c5828b0d0c5619348614045808a0022023c047009232644e9404983b62742023c02f03b6277a020c003154e2aac55b80d3154a1eac0678c9880530034001801b005e010401480090082011600180250102) (ReplayFast.packedGroup 0 0x480050636)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37013 : (runProg 6 (evenMask 217) (s37013,get4 s37013 0) p37013).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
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
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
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
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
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
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h54 h64 h79 h84 h94 h96 h100 h116
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have good : Claims4 f s37013 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3739,Z7198,(R u1 Z4 1)⟩,⟨(R u65 Z854 65),Z4950,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u116 (R u100 Z1861 100) 116),Z5403,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R Z2745 u61 61),Z6108,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z4119,Z7418,(R (R Z294 u69 69) u72 72)⟩,⟨Z1076,(R Z5069 u84 84),Z1076,Z1076⟩,⟨Z2083,Z5499,Z2083,Z2083⟩,⟨(R u121 Z2952 121),Z6348,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z514 u15 15),Z4591,Z7778,(R Z514 u15 15)⟩,⟨(R u28 Z1349 28),(R Z5170 u84 84),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u100 Z2277 100),Z5755,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3247,Z6725,Z3247,Z3247⟩⟩,⟨⟨Z635,Z4804,Z635,Z635⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5289,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2454,Z5840,Z2454,Z2454⟩,⟨Z3471,Z6942,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3806,Z7262,(R u65 Z32 65)⟩,⟨(R Z912 u84 84),Z4976,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1902,Z5423,Z1902,Z1902⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6158,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u7 Z338 7),Z4223,Z7470,(R u7 Z338 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5088 u84 84),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2151,Z5547,Z2151,Z2151⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6428,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z547,Z4675,Z7820,Z547⟩,⟨(R u32 (R u28 Z1399 28) 32),(R Z5187 u84 84),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5778,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3318,Z6790,Z3318,Z3318⟩⟩,⟨⟨Z679,Z4866,Z679,Z679⟩,⟨Z1729,Z5311,Z1729,Z1729⟩,⟨Z2506,Z5861,Z2506,Z2506⟩,⟨Z3547,Z7003,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3860,Z7332,(R u65 Z64 65)⟩,⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z5029,(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z1952,Z5463,Z1952,Z1952⟩,⟨Z2856,Z6220,Z2856,Z2856⟩⟩,⟨⟨Z436,Z4315,Z7602,Z436⟩,⟨(R u32 Z1200 32),(R Z5111 u84 84),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2198,Z5571,Z2198,Z2198⟩,⟨(R u121 Z3055 121),Z6512,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u28 Z566 28),Z4747,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1461,Z5216,Z1461,Z1461⟩,⟨(R u126 Z2382 126),Z5800,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3372,Z6888,Z3372,Z3372⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z4892,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨Z1756,Z5363,Z1756,Z1756⟩,⟨(R u54 Z2579 54),Z5980,(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3615,Z7038,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4019,Z7370,(R Z166 u36 36)⟩,⟨Z1027,Z5051,Z1027,Z1027⟩,⟨(R u7 Z1992 7),Z5483,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2912,Z6296,Z2912,Z2912⟩⟩,⟨⟨Z479,Z4415,Z7669,Z479⟩,⟨(R u121 Z1277 121),(R Z5153 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2246,Z5731,Z2246,Z2246⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6632,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z597 u92 92),(R Z4767 u84 84),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u32 Z1555 32),Z5267,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2413,Z5820,Z2413,Z2413⟩,⟨Z3427,Z6916,Z3427,Z3427⟩⟩,⟨⟨(R u79 Z785 79),Z4921,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u100 Z1845 100),Z5386,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u116 Z2693 116),Z6042,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3689,Z7127,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3757,Z7222,(R u1 Z11 1)⟩,⟨Z877,Z4956,Z877,Z877⟩,⟨(R u100 Z1866 100),Z5407,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R Z2766 u118 118),Z6118,(R Z2766 u118 118),(R Z2766 u118 118)⟩⟩,⟨⟨(R Z298 u69 69),(R Z4135 u84 84),Z7440,(R Z298 u69 69)⟩,⟨Z1082,(R Z5073 u84 84),Z1082,Z1082⟩,⟨(R u121 Z2112 121),Z5503,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2956 121),Z6368,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z519 u15 15),Z4611,Z7791,(R Z519 u15 15)⟩,⟨Z1381,(R Z5175 u84 84),Z1381,Z1381⟩,⟨Z2281,Z5761,Z2281,Z2281⟩,⟨Z3259,Z6739,Z3259,Z3259⟩⟩,⟨⟨Z644,Z4811,Z644,Z644⟩,⟨(R u1 Z1672 1),Z5296,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2472,Z5846,Z2472,Z2472⟩,⟨Z3495,Z6965,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3820,Z7289,(R u1 Z36 1)⟩,⟨Z917,Z5010,Z917,Z917⟩,⟨(R (R Z1919 u69 69) u103 103),Z5427,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨Z2827,Z6172,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z342 7),Z4255,Z7482,(R u7 Z342 7)⟩,⟨(R u7 Z1139 7),(R Z5094 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5555,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z3021 57),Z6448,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u28 Z552 28),Z4699,Z7826,(R u28 Z552 28)⟩,⟨(R u28 Z1403 28),(R Z5191 u84 84),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2325,Z5784,Z2325,Z2325⟩,⟨Z3322,Z6814,Z3322,Z3322⟩⟩,⟨⟨Z685,Z4874,Z685,Z685⟩,⟨(R u100 Z1740 100),Z5320,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u121 Z2535 121),Z5868,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3569,Z7016,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,Z7338,(R u65 Z68 65)⟩,⟨Z971,Z5035,Z971,Z971⟩,⟨Z1959,Z5469,Z1959,Z1959⟩,⟨(R (R Z2874 u87 87) u103 103),Z6240,(R (R Z2874 u87 87) u103 103),(R (R Z2874 u87 87) u103 103)⟩⟩,⟨⟨Z453,Z4343,Z7623,Z453⟩,⟨(R (R (R Z1232 u72 72) u87 87) u96 96),(R Z5138 u84 84),(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,⟨Z2212,Z5576,Z2212,Z2212⟩,⟨(R u121 Z3059 121),Z6572,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z576,(R Z4752 u84 84),Z576,Z576⟩,⟨(R (R Z1472 u30 30) u61 61),Z5220,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2390 126),Z5805,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3378,Z6893,Z3378,Z3378⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z4901,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1765,Z5370,Z1765,Z1765⟩,⟨(R Z2611 u118 118),Z6002,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3633,Z7068,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4051 u84 84),Z7378,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1046,Z5055,Z1046,Z1046⟩,⟨(R u7 Z1997 7),Z5487,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u116 Z2922 116),Z6308,(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨Z483,Z4527,Z7701,Z483⟩,⟨Z1288,(R Z5157 u84 84),Z1288,Z1288⟩,⟨Z2254,Z5736,Z2254,Z2254⟩,⟨(R u126 Z3202 126),Z6656,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z606,Z4777,Z606,Z606⟩,⟨Z1566,Z5273,Z1566,Z1566⟩,⟨(R Z2426 u15 15),Z5825,(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3441,Z6921,Z3441,Z3441⟩⟩,⟨⟨(R (R Z810 u72 72) u96 96),Z4929,(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨(R u100 Z1849 100),Z5390,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u116 (R u100 Z2698 100) 116),Z6056,(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩,⟨Z3707,Z7158,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3762,Z7227,(R u1 Z15 1)⟩,⟨Z895,Z4962,Z895,Z895⟩,⟨Z1877,Z5412,Z1877,Z1877⟩,⟨(R u62 (R u54 Z2774 54) 62),Z6128,(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4171 u84 84),Z7457,(R u7 Z306 7)⟩,⟨Z1103,(R Z5080 u84 84),Z1103,Z1103⟩,⟨(R u121 Z2121 121),Z5507,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2960 121),Z6384,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u79 Z526 79),Z4633,Z7802,(R u79 Z526 79)⟩,⟨(R Z1389 u92 92),(R Z5179 u84 84),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u100 Z2285 100),Z5766,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u126 Z3291 126),Z6755,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z654,Z4855,Z654,Z654⟩,⟨(R u65 Z1695 65),Z5301,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2480 u46 46) u64 64),Z5850,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3519,Z6976,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3833,Z7300,(R u1 Z40 1)⟩,⟨Z935,Z5019,Z935,Z935⟩,⟨(R (R Z1923 u69 69) u103 103),Z5454,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨Z2839,Z6184,Z2839,Z2839⟩⟩,⟨⟨(R u1 Z389 1),Z4279,Z7496,(R u1 Z389 1)⟩,⟨(R u7 Z1146 7),(R Z5098 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2183,Z5561,Z2183,Z2183⟩,⟨(R u57 Z3031 57),Z6468,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u28 Z556 28),Z4719,Z7834,(R u28 Z556 28)⟩,⟨(R u32 (R u28 Z1407 28) 32),Z5202,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨Z2339,Z5790,Z2339,Z2339⟩,⟨Z3328,Z6864,Z3328,Z3328⟩⟩,⟨⟨Z693,Z4882,Z693,Z693⟩,⟨Z1746,Z5324,Z1746,Z1746⟩,⟨(R u121 Z2544 121),Z5872,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3591,Z7023,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3882,Z7346,(R u7 (R u1 Z89 1) 7)⟩,⟨Z976,Z5040,Z976,Z976⟩,⟨(R Z1974 u118 118),Z5475,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2878,Z6260,Z2878,Z2878⟩⟩,⟨⟨Z467,Z4379,Z7639,Z467⟩,⟨(R u57 Z1242 57),(R Z5143 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2237,Z5581,Z2237,Z2237⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6584,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z583,(R Z4758 u84 84),Z583,Z583⟩,⟨Z1490,Z5233,Z1490,Z1490⟩,⟨Z2396,Z5811,Z2396,Z2396⟩,⟨Z3385,Z6897,Z3385,Z3385⟩⟩,⟨⟨(R u79 Z754 79),(R Z4911 u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1789 u36 36),Z5376,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2635 u52 52),Z6016,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3645,Z7075,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z268,Z4083,Z7388,Z268⟩,⟨Z1056,(R Z5059 u84 84),Z1056,Z1056⟩,⟨(R Z2052 u36 36),Z5491,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u57 Z2940 57),Z6324,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z487,Z4551,Z7714,Z487⟩,⟨Z1322,(R Z5161 u84 84),Z1322,Z1322⟩,⟨Z2269,Z5746,Z2269,Z2269⟩,⟨Z3229,Z6676,Z3229,Z3229⟩⟩,⟨⟨(R Z621 u15 15),Z4784,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1592,Z5277,Z1592,Z1592⟩,⟨Z2433,Z5831,Z2433,Z2433⟩,⟨Z3451,Z6926,Z3451,Z3451⟩⟩,⟨⟨(R u1 Z823 1),Z4938,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1853 100),Z5395,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u116 (R u100 Z2706 100) 116),Z6076,(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩,⟨Z3713,Z7169,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3787,Z7247,(R u65 Z21 65)⟩,⟨Z908,Z4968,Z908,Z908⟩,⟨Z1893,Z5416,Z1893,Z1893⟩,⟨(R u62 (R u54 Z2783 54) 62),Z6144,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z4199,Z7463,(R (R u7 Z317 7) u15 15)⟩,⟨(R Z1123 u94 94),(R Z5084 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2128 121),Z5538,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2964 121),Z6408,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z535,Z4651,Z7811,Z535⟩,⟨Z1393,(R Z5183 u84 84),Z1393,Z1393⟩,⟨Z2291,Z5772,Z2291,Z2291⟩,⟨(R u126 Z3302 126),Z6775,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4861,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1703 65),Z5307,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2502,Z5857,Z2502,Z2502⟩,⟨Z3525,Z6988,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3841,Z7304,(R u1 Z44 1)⟩,⟨Z942,Z5025,Z942,Z942⟩,⟨Z1931,Z5459,Z1931,Z1931⟩,⟨Z2849,Z6208,Z2849,Z2849⟩⟩,⟨⟨(R u65 Z418 65),Z4299,Z7535,(R u65 Z418 65)⟩,⟨(R u32 Z1187 32),(R Z5106 u84 84),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2188,Z5566,Z2188,Z2188⟩,⟨(R u121 Z3045 121),Z6484,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u28 Z562 28),Z4734,Z7845,(R u28 Z562 28)⟩,⟨(R u32 (R u28 Z1413 28) 32),Z5207,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨Z2346,Z5795,Z2346,Z2346⟩,⟨Z3352,Z6884,Z3352,Z3352⟩⟩,⟨⟨(R Z703 u94 94),Z4887,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u100 Z1752 100),Z5334,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u121 Z2551 121),Z5964,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3596,Z7028,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z141,Z3975,Z7350,Z141⟩,⟨(R u28 Z984 28),Z5044,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u7 Z1984 7),Z5479,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u54 Z2894 54),Z6276,(R u54 Z2894 54),(R u54 Z2894 54)⟩⟩,⟨⟨Z473,Z4399,Z7657,Z473⟩,⟨(R u121 Z1270 121),(R Z5147 u84 84),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2241,Z5586,Z2241,Z2241⟩,⟨(R Z3120 u92 92),Z6600,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R Z593 u92 92),(R Z4763 u84 84),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R Z1498 u94 94),Z5262,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2404,Z5815,Z2404,Z2404⟩,⟨Z3412,Z6905,Z3412,Z3412⟩⟩,⟨⟨Z773,(R Z4917 u84 84),Z773,Z773⟩,⟨(R u100 Z1794 100),Z5382,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u116 Z2648 116),Z6030,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3661,Z7081,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z290,Z4099,Z7394,Z290⟩,⟨(R (R Z1072 u69 69) u87 87),(R Z5065 u84 84),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R u100 Z2068 100),Z5495,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6334,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z491,Z4567,Z7726,Z491⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5165 u84 84),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u100 Z2273 100),Z5750,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6700,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u79 Z628 79),Z4795,(R u79 Z628 79),(R u79 Z628 79)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5282,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R u79 Z2440 79),Z5835,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3456,Z6931,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z847 65),Z4945,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1857 100),Z5399,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u54 Z2722 54),Z6090,(R u54 Z2722 54),(R u54 Z2722 54)⟩,⟨Z3722,Z7193,Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3741,Z7199,(R u1 Z5 1)⟩,⟨(R u65 Z856 65),Z4951,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1862 100),Z5404,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2757,Z6110,Z2757,Z2757⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R Z4123 u84 84),Z7419,(R (R Z295 u69 69) u72 72)⟩,⟨Z1077,(R Z5070 u84 84),Z1077,Z1077⟩,⟨(R u57 Z2086 57),Z5500,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2953 121),Z6352,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z515 u15 15),Z4595,Z7779,(R Z515 u15 15)⟩,⟨(R u28 Z1350 28),(R Z5172 u84 84),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2278,Z5757,Z2278,Z2278⟩,⟨Z3255,Z6727,Z3255,Z3255⟩⟩,⟨⟨(R u79 Z637 79),Z4807,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1659,Z5290,Z1659,Z1659⟩,⟨Z2459,Z5841,Z2459,Z2459⟩,⟨Z3472,Z6943,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3808,Z7264,(R u65 Z33 65)⟩,⟨(R Z913 u84 84),Z4977,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1903,Z5424,Z1903,Z1903⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6160,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u7 Z339 7),Z4227,Z7474,(R u7 Z339 7)⟩,⟨(R u7 Z1132 7),(R Z5091 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5549,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3018,Z6430,Z3018,Z3018⟩⟩,⟨⟨Z548,Z4679,Z7822,Z548⟩,⟨(R u32 (R u28 Z1400 28) 32),(R Z5188 u84 84),(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5779,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3319,Z6801,Z3319,Z3319⟩⟩,⟨⟨Z680,Z4868,Z680,Z680⟩,⟨(R Z1734 u36 36),Z5312,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u57 Z2509 57),Z5862,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3563,Z7005,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3861,Z7334,(R u65 Z65 65)⟩,⟨(R (R Z967 u67 67) u84 84),Z5030,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1954,Z5464,Z1954,Z1954⟩,⟨Z2862,Z6224,Z2862,Z2862⟩⟩,⟨⟨Z440,Z4327,Z7604,Z440⟩,⟨Z1205,(R Z5112 u84 84),Z1205,Z1205⟩,⟨Z2207,Z5573,Z2207,Z2207⟩,⟨(R u121 Z3056 121),Z6516,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z568,Z4748,Z568,Z568⟩,⟨(R (R Z1469 u30 30) u61 61),Z5217,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2384 126),Z5801,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3373,Z6889,Z3373,Z3373⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z4898,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨Z1757,Z5364,Z1757,Z1757⟩,⟨(R (R Z2584 u52 52) u58 58),Z5984,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3618,Z7044,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u72 72) u84 84),Z4023,Z7372,(R (R (R Z188 u67 67) u72 72) u84 84)⟩,⟨Z1032,Z5052,Z1032,Z1032⟩,⟨(R u7 Z1993 7),Z5484,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2913,Z6298,Z2913,Z2913⟩⟩,⟨⟨Z480,Z4419,Z7672,Z480⟩,⟨(R u121 Z1279 121),(R Z5154 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2248,Z5732,Z2248,Z2248⟩,⟨(R u126 Z3195 126),Z6636,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z598 u92 92),Z4768,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u32 Z1557 32),Z5268,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2415,Z5821,Z2415,Z2415⟩,⟨Z3428,Z6917,Z3428,Z3428⟩⟩,⟨⟨(R u79 Z788 79),Z4926,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u100 Z1846 100),Z5387,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u116 Z2694 116),Z6044,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3690,Z7141,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3758,Z7223,(R u1 Z12 1)⟩,⟨Z879,Z4958,Z879,Z879⟩,⟨Z1871,Z5408,Z1871,Z1871⟩,⟨(R Z2767 u118 118),Z6120,(R Z2767 u118 118),(R Z2767 u118 118)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4159 u84 84),Z7441,(R u7 Z302 7)⟩,⟨(R u54 Z1083 54),(R Z5077 u84 84),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u121 Z2115 121),Z5504,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2957 121),Z6372,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z522,Z4619,Z7793,Z522⟩,⟨Z1384,(R Z5176 u84 84),Z1384,Z1384⟩,⟨(R u100 Z2282 100),Z5762,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3260,Z6743,Z3260,Z3260⟩⟩,⟨⟨(R Z650 u69 69),Z4812,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u65 Z1689 65),Z5297,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2475 u46 46) u64 64),Z5847,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3501,Z6968,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3823,Z7295,(R u1 Z37 1)⟩,⟨Z919,Z5011,Z919,Z919⟩,⟨(R (R Z1920 u69 69) u103 103),Z5428,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨Z2830,Z6174,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z343 7),Z4259,Z7483,(R u7 Z343 7)⟩,⟨(R u7 Z1141 7),(R Z5095 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2166,Z5557,Z2166,Z2166⟩,⟨(R u57 Z3022 57),Z6452,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z553,Z4703,Z7829,Z553⟩,⟨(R u28 Z1404 28),(R Z5192 u84 84),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2326,Z5785,Z2326,Z2326⟩,⟨Z3324,Z6834,Z3324,Z3324⟩⟩,⟨⟨Z687,Z4875,Z687,Z687⟩,⟨(R u100 Z1741 100),Z5321,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u121 Z2538 121),Z5869,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3581,Z7017,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3875,Z7339,(R u65 Z69 65)⟩,⟨(R u28 Z972 28),Z5036,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1963,Z5470,Z1963,Z1963⟩,⟨(R (R Z2875 u87 87) u103 103),Z6244,(R (R Z2875 u87 87) u103 103),(R (R Z2875 u87 87) u103 103)⟩⟩,⟨⟨Z456,Z4347,Z7627,Z456⟩,⟨(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96),(R Z5140 u84 84),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96)⟩,⟨Z2220,Z5577,Z2220,Z2220⟩,⟨(R u121 Z3060 121),Z6576,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z577,(R Z4753 u84 84),Z577,Z577⟩,⟨Z1484,Z5221,Z1484,Z1484⟩,⟨(R u126 Z2391 126),Z5806,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3380,Z6894,Z3380,Z3380⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z4903,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1779,Z5371,Z1779,Z1779⟩,⟨Z2613,Z6004,Z2613,Z2613⟩,⟨Z3635,Z7069,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4059,Z7379,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1047,Z5056,Z1047,Z1047⟩,⟨Z2030,Z5488,Z2030,Z2030⟩,⟨(R u116 Z2923 116),Z6314,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z484,Z4531,Z7702,Z484⟩,⟨(R u28 Z1291 28),(R Z5158 u84 84),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2255,Z5739,Z2255,Z2255⟩,⟨(R u126 Z3205 126),Z6660,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z609,Z4778,Z609,Z609⟩,⟨Z1568,Z5274,Z1568,Z1568⟩,⟨(R Z2427 u15 15),Z5826,(R Z2427 u15 15),(R Z2427 u15 15)⟩,⟨Z3443,Z6923,Z3443,Z3443⟩⟩,⟨⟨Z811,Z4933,Z811,Z811⟩,⟨(R u116 (R u100 Z1850 100) 116),Z5391,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u116 (R u100 Z2700 100) 116),Z6060,(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩,⟨Z3708,Z7163,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3763,Z7242,(R u1 Z16 1)⟩,⟨Z897,Z4963,Z897,Z897⟩,⟨Z1879,Z5413,Z1879,Z1879⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6134,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4183 u84 84),Z7458,(R u7 Z309 7)⟩,⟨Z1105,(R Z5081 u84 84),Z1105,Z1105⟩,⟨(R u121 Z2123 121),Z5508,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2961 121),Z6392,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z529,Z4635,Z7804,Z529⟩,⟨(R Z1390 u92 92),(R Z5180 u84 84),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u100 Z2286 100),Z5768,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R u126 Z3292 126),Z6759,(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨Z657,Z4857,Z657,Z657⟩,⟨(R u65 Z1698 65),Z5302,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2485,Z5851,Z2485,Z2485⟩,⟨Z3521,Z6978,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3835,Z7301,(R u1 Z41 1)⟩,⟨Z938,Z5021,Z938,Z938⟩,⟨Z1924,Z5455,Z1924,Z1924⟩,⟨Z2840,Z6188,Z2840,Z2840⟩⟩,⟨⟨(R u1 Z392 1),Z4283,Z7497,(R u1 Z392 1)⟩,⟨(R u7 Z1148 7),(R Z5099 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2185,Z5562,Z2185,Z2185⟩,⟨(R u57 Z3032 57),Z6472,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z557,Z4727,Z7836,Z557⟩,⟨(R u28 Z1409 28),Z5204,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2342,Z5792,Z2342,Z2342⟩,⟨Z3333,Z6874,Z3333,Z3333⟩⟩,⟨⟨(R Z699 u94 94),Z4883,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u100 Z1749 100),Z5325,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u121 Z2547 121),Z5956,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3593,Z7024,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3883,Z7347,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u28 Z978 28),Z5041,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z1975 u118 118),Z5476,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u54 Z2881 54),Z6264,(R u54 Z2881 54),(R u54 Z2881 54)⟩⟩,⟨⟨Z469,Z4383,Z7654,Z469⟩,⟨(R u57 Z1248 57),(R Z5144 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2238,Z5582,Z2238,Z2238⟩,⟨(R u116 Z3102 116),Z6588,(R u116 Z3102 116),(R u116 Z3102 116)⟩⟩,⟨⟨Z585,(R Z4759 u84 84),Z585,Z585⟩,⟨(R Z1495 u94 94),Z5259,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2401,Z5812,Z2401,Z2401⟩,⟨Z3386,Z6898,Z3386,Z3386⟩⟩,⟨⟨Z758,(R Z4912 u84 84),Z758,Z758⟩,⟨(R Z1790 u36 36),Z5378,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u116 Z2643 116),Z6018,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3647,Z7077,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z269,Z4087,Z7389,Z269⟩,⟨Z1058,(R Z5062 u84 84),Z1058,Z1058⟩,⟨(R Z2053 u36 36),Z5492,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u57 Z2941 57),Z6328,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z488,Z4555,Z7715,Z488⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5162 u84 84),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u100 Z2270 100),Z5747,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3231,Z6680,Z3231,Z3231⟩⟩,⟨⟨(R Z623 u15 15),Z4790,(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u79 Z1595 79),Z5278,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u79 Z2434 79),Z5832,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3452,Z6927,Z3452,Z3452⟩⟩,⟨⟨(R u65 Z840 65),Z4942,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z5396,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u116 (R u100 Z2709 100) 116),Z6080,(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩,⟨Z3715,Z7171,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3789,Z7257,(R u65 Z22 65)⟩,⟨Z909,Z4971,Z909,Z909⟩,⟨Z1894,Z5417,Z1894,Z1894⟩,⟨(R u62 (R u54 Z2786 54) 62),Z6148,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨(R u7 Z335 7),Z4211,Z7464,(R u7 Z335 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5085 u84 84),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2131,Z5540,Z2131,Z2131⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6416,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u79 Z538 79),Z4659,Z7812,(R u79 Z538 79)⟩,⟨(R u32 (R u28 Z1395 28) 32),(R Z5184 u84 84),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2295,Z5775,Z2295,Z2295⟩,⟨(R u126 Z3304 126),Z6784,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4862,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1704 65),Z5308,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2503,Z5858,Z2503,Z2503⟩,⟨Z3527,Z6989,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3854,Z7314,(R u1 Z45 1)⟩,⟨Z943,Z5026,Z943,Z943⟩,⟨(R u54 Z1936 54),Z5460,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨Z2850,Z6212,Z2850,Z2850⟩⟩,⟨⟨(R u65 Z421 65),Z4301,Z7583,(R u65 Z421 65)⟩,⟨(R u32 Z1193 32),(R Z5108 u84 84),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2189,Z5568,Z2189,Z2189⟩,⟨(R u121 Z3046 121),Z6492,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u28 Z563 28),Z4736,Z7847,(R u28 Z563 28)⟩,⟨(R u28 Z1414 28),Z5211,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2347,Z5796,Z2347,Z2347⟩,⟨Z3353,Z6885,Z3353,Z3353⟩⟩,⟨⟨(R Z704 u94 94),Z4888,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u100 Z1753 100),Z5336,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2556,Z5968,Z2556,Z2556⟩,⟨Z3610,Z7030,Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z162,(R Z3979 u84 84),Z7364,Z162⟩,⟨(R u28 Z987 28),Z5045,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u7 Z1986 7),Z5480,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u116 Z2909 116),Z6280,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨Z476,Z4405,Z7659,Z476⟩,⟨(R u121 Z1271 121),(R Z5148 u84 84),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2242,Z5715,Z2242,Z2242⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6604,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z594,(R Z4764 u84 84),Z594,Z594⟩,⟨Z1499,Z5264,Z1499,Z1499⟩,⟨Z2406,Z5816,Z2406,Z2406⟩,⟨Z3422,Z6908,Z3422,Z3422⟩⟩,⟨⟨(R u32 Z774 32),(R Z4918 u84 84),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u100 Z1799 100),Z5383,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u116 Z2649 116),Z6032,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3663,Z7103,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z291,Z4107,Z7396,Z291⟩,⟨(R (R Z1073 u69 69) u87 87),(R Z5066 u84 84),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨Z2070,Z5496,Z2070,Z2070⟩,⟨(R u121 Z2949 121),Z6336,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z492,Z4575,Z7727,Z492⟩,⟨Z1341,(R Z5166 u84 84),Z1341,Z1341⟩,⟨Z2274,Z5752,Z2274,Z2274⟩,⟨Z3242,Z6708,Z3242,Z3242⟩⟩,⟨⟨(R u79 Z629 79),Z4796,(R u79 Z629 79),(R u79 Z629 79)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5283,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨(R u79 Z2443 79),Z5836,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3458,Z6938,Z3458,Z3458⟩⟩,⟨⟨(R u65 Z849 65),Z4946,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u116 (R u100 Z1858 100) 116),Z5400,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u54 Z2723 54),Z6092,(R u54 Z2723 54),(R u54 Z2723 54)⟩,⟨Z3733,Z7194,Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3754,Z7201,(R u1 Z6 1)⟩,⟨Z859,Z4952,Z859,Z859⟩,⟨(R u116 (R u100 Z1863 100) 116),Z5405,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨Z2761,Z6112,Z2761,Z2761⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R Z4127 u84 84),Z7425,(R (R Z296 u69 69) u72 72)⟩,⟨Z1079,(R Z5071 u84 84),Z1079,Z1079⟩,⟨(R u57 Z2089 57),Z5501,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2954 121),Z6356,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z517,Z4599,Z7787,Z517⟩,⟨Z1358,(R Z5173 u84 84),Z1358,Z1358⟩,⟨(R u100 Z2279 100),Z5758,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3257,Z6731,Z3257,Z3257⟩⟩,⟨⟨(R u79 Z638 79),Z4809,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u1 Z1663 1),Z5294,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2461,Z5842,Z2461,Z2461⟩,⟨Z3475,Z6945,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3809,Z7278,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z914 u84 84),Z4978,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1905,Z5425,Z1905,Z1905⟩,⟨Z2825,Z6166,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z340 7),Z4243,Z7478,(R u7 Z340 7)⟩,⟨(R u7 Z1135 7),(R Z5092 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5551,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z3019 57),Z6432,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u28 Z549 28),Z4683,Z7823,(R u28 Z549 28)⟩,⟨(R u32 (R u28 Z1401 28) 32),(R Z5189 u84 84),(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5780,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3320,Z6802,Z3320,Z3320⟩⟩,⟨⟨Z682,Z4869,Z682,Z682⟩,⟨(R Z1735 u36 36),Z5313,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u57 Z2512 57),Z5863,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3564,Z7006,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3863,Z7336,(R u65 Z66 65)⟩,⟨(R (R (R Z968 u67 67) u84 84) u87 87),Z5031,(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z1955,Z5466,Z1955,Z1955⟩,⟨(R Z2872 u103 103),Z6232,(R Z2872 u103 103),(R Z2872 u103 103)⟩⟩,⟨⟨Z450,Z4335,Z7607,Z450⟩,⟨(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96),(R Z5113 u84 84),(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96),(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96)⟩,⟨Z2208,Z5574,Z2208,Z2208⟩,⟨(R u121 Z3057 121),Z6524,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z573,Z4749,Z573,Z573⟩,⟨(R (R Z1470 u30 30) u61 61),Z5218,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2386 126),Z5803,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3375,Z6890,Z3375,Z3375⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z4899,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1758,Z5367,Z1758,Z1758⟩,⟨Z2596,Z5988,Z2596,Z2596⟩,⟨Z3619,Z7048,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4039,Z7376,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1038,Z5053,Z1038,Z1038⟩,⟨(R u7 Z1995 7),Z5485,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2914,Z6300,Z2914,Z2914⟩⟩,⟨⟨Z481,Z4515,Z7678,Z481⟩,⟨(R u121 Z1280 121),(R Z5155 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2249,Z5734,Z2249,Z2249⟩,⟨(R u126 Z3198 126),Z6644,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z599,Z4773,Z599,Z599⟩,⟨(R u32 Z1558 32),Z5270,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R Z2423 u15 15),Z5822,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3430,Z6919,Z3430,Z3430⟩⟩,⟨⟨(R u79 Z791 79),Z4927,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u116 (R u100 Z1847 100) 116),Z5388,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u116 (R u100 Z2695 100) 116),Z6048,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩,⟨Z3691,Z7144,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3759,Z7224,(R u1 Z13 1)⟩,⟨Z885,Z4960,Z885,Z885⟩,⟨Z1873,Z5409,Z1873,Z1873⟩,⟨(R Z2769 u118 118),Z6124,(R Z2769 u118 118),(R Z2769 u118 118)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4163 u84 84),Z7443,(R u7 Z303 7)⟩,⟨Z1088,(R Z5078 u84 84),Z1088,Z1088⟩,⟨(R u121 Z2117 121),Z5505,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2958 121),Z6376,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z523,Z4623,Z7795,Z523⟩,⟨Z1385,(R Z5177 u84 84),Z1385,Z1385⟩,⟨(R u100 Z2283 100),Z5764,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3261,Z6744,Z3261,Z3261⟩⟩,⟨⟨Z652,Z4822,Z652,Z652⟩,⟨(R u65 Z1692 65),Z5299,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2477 u46 46) u64 64),Z5848,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3503,Z6973,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3824,Z7296,(R u1 Z38 1)⟩,⟨Z924,Z5015,Z924,Z924⟩,⟨(R (R Z1921 u69 69) u103 103),Z5429,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨Z2836,Z6176,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z344 7),Z4271,Z7485,(R u7 Z344 7)⟩,⟨(R u7 Z1143 7),(R Z5096 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2177,Z5558,Z2177,Z2177⟩,⟨(R u57 Z3029 57),Z6460,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u28 Z554 28),Z4711,Z7831,(R u28 Z554 28)⟩,⟨(R u32 (R u28 Z1405 28) 32),Z5197,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2330,Z5786,Z2330,Z2330⟩,⟨Z3325,Z6835,Z3325,Z3325⟩⟩,⟨⟨Z689,Z4876,Z689,Z689⟩,⟨Z1743,Z5322,Z1743,Z1743⟩,⟨(R u121 Z2541 121),Z5870,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3585,Z7019,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3880,Z7340,(R u65 Z70 65)⟩,⟨Z973,Z5038,Z973,Z973⟩,⟨(R Z1971 u118 118),Z5471,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R Z2876 u87 87) u103 103),Z6248,(R (R Z2876 u87 87) u103 103),(R (R Z2876 u87 87) u103 103)⟩⟩,⟨⟨Z459,Z4359,Z7629,Z459⟩,⟨(R (R (R Z1234 u72 72) u84 84) u96 96),(R Z5141 u84 84),(R (R (R Z1234 u72 72) u84 84) u96 96),(R (R (R Z1234 u72 72) u84 84) u96 96)⟩,⟨Z2226,Z5578,Z2226,Z2226⟩,⟨Z3069,Z6580,Z3069,Z3069⟩⟩,⟨⟨Z579,(R Z4754 u84 84),Z579,Z579⟩,⟨Z1485,Z5224,Z1485,Z1485⟩,⟨(R u126 Z2393 126),Z5809,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3382,Z6895,Z3382,Z3382⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R Z4904 u84 84),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R Z1787 u36 36),Z5373,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2632,Z6008,Z2632,Z2632⟩,⟨Z3642,Z7071,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z247,Z4063,Z7382,Z247⟩,⟨Z1049,(R Z5057 u84 84),Z1049,Z1049⟩,⟨Z2044,Z5489,Z2044,Z2044⟩,⟨Z2924,Z6316,Z2924,Z2924⟩⟩,⟨⟨Z485,Z4539,Z7704,Z485⟩,⟨(R u28 Z1302 28),(R Z5159 u84 84),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2258,Z5740,Z2258,Z2258⟩,⟨(R u126 (R (R Z3210 u94 94) u118 118) 126),Z6664,(R u126 (R (R Z3210 u94 94) u118 118) 126),(R u126 (R (R Z3210 u94 94) u118 118) 126)⟩⟩,⟨⟨Z618,Z4781,Z618,Z618⟩,⟨(R Z1579 u15 15),Z5275,(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨Z2428,Z5827,Z2428,Z2428⟩,⟨Z3445,Z6924,Z3445,Z3445⟩⟩,⟨⟨(R u1 Z814 1),Z4935,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1851 100),Z5393,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u116 Z2703 116),Z6068,(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3710,Z7164,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3764,Z7243,(R u1 Z17 1)⟩,⟨Z899,Z4964,Z899,Z899⟩,⟨Z1885,Z5414,Z1885,Z1885⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6136,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4187 u84 84),Z7460,(R u7 Z310 7)⟩,⟨Z1108,(R Z5082 u84 84),Z1108,Z1108⟩,⟨(R u121 Z2125 121),Z5534,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2962 121),Z6400,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u79 Z531 79),Z4639,Z7808,(R u79 Z531 79)⟩,⟨(R Z1391 u92 92),(R Z5181 u84 84),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2287,Z5770,Z2287,Z2287⟩,⟨(R u126 Z3293 126),Z6760,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z663,Z4858,Z663,Z663⟩,⟨(R u65 Z1700 65),Z5303,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2498,Z5852,Z2498,Z2498⟩,⟨Z3522,Z6979,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3837,Z7302,(R u1 Z42 1)⟩,⟨Z940,Z5022,Z940,Z940⟩,⟨Z1925,Z5456,Z1925,Z1925⟩,⟨Z2842,Z6192,Z2842,Z2842⟩⟩,⟨⟨(R u1 Z398 1),Z4287,Z7508,(R u1 Z398 1)⟩,⟨(R u7 Z1149 7),(R Z5100 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2186,Z5563,Z2186,Z2186⟩,⟨(R u57 Z3033 57),Z6476,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u28 Z558 28),Z4731,Z7839,(R u28 Z558 28)⟩,⟨(R u32 (R u28 Z1411 28) 32),Z5205,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨Z2344,Z5793,Z2344,Z2344⟩,⟨Z3341,Z6878,Z3341,Z3341⟩⟩,⟨⟨(R Z701 u94 94),Z4885,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u100 Z1750 100),Z5326,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u121 Z2548 121),Z5958,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3594,Z7026,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3885,Z7348,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 Z981 28),Z5042,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R Z1976 u118 118),Z5477,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u54 Z2882 54),Z6268,(R u54 Z2882 54),(R u54 Z2882 54)⟩⟩,⟨⟨Z470,Z4387,Z7655,Z470⟩,⟨(R u121 Z1265 121),(R Z5145 u84 84),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2239,Z5583,Z2239,Z2239⟩,⟨Z3103,Z6590,Z3103,Z3103⟩⟩,⟨⟨Z587,(R Z4761 u84 84),Z587,Z587⟩,⟨(R Z1496 u94 94),Z5260,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2402,Z5813,Z2402,Z2402⟩,⟨Z3388,Z6900,Z3388,Z3388⟩⟩,⟨⟨(R u32 Z770 32),(R Z4914 u84 84),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1791,Z5379,Z1791,Z1791⟩,⟨(R u116 Z2645 116),Z6020,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3649,Z7078,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z270,Z4091,Z7391,Z270⟩,⟨Z1067,(R Z5063 u84 84),Z1067,Z1067⟩,⟨(R Z2055 u36 36),Z5493,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u57 Z2945 57),Z6330,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z489,Z4559,Z7717,Z489⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5163 u84 84),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2271,Z5748,Z2271,Z2271⟩,⟨(R (R Z3232 u61 61) u64 64),Z6688,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z625 u15 15),Z4791,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u79 Z1598 79),Z5279,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u79 Z2437 79),Z5833,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3454,Z6928,Z3454,Z3454⟩⟩,⟨⟨(R u65 Z843 65),Z4943,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1855 100),Z5397,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6082,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,⟨Z3716,Z7190,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3803,Z7258,(R u65 Z23 65)⟩,⟨Z910,Z4973,Z910,Z910⟩,⟨Z1895,Z5420,Z1895,Z1895⟩,⟨(R u62 (R u54 Z2787 54) 62),Z6150,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨(R u7 Z336 7),Z4219,Z7465,(R u7 Z336 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5086 u84 84),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2136,Z5541,Z2136,Z2136⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6420,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z543 u67 67),Z4663,Z7814,(R Z543 u67 67)⟩,⟨(R u28 Z1397 28),(R Z5185 u84 84),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2310,Z5776,Z2310,Z2310⟩,⟨(R Z3315 u96 96),Z6788,(R Z3315 u96 96),(R Z3315 u96 96)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4864,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1706,Z5309,Z1706,Z1706⟩,⟨Z2504,Z5859,Z2504,Z2504⟩,⟨Z3533,Z6991,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3858,Z7326,(R u65 Z62 65)⟩,⟨Z958,Z5027,Z958,Z958⟩,⟨Z1937,Z5461,Z1937,Z1937⟩,⟨Z2852,Z6214,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z422 65),Z4303,Z7584,(R u65 Z422 65)⟩,⟨Z1195,(R Z5109 u84 84),Z1195,Z1195⟩,⟨Z2194,Z5569,Z2194,Z2194⟩,⟨(R u121 Z3047 121),Z6500,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z564,Z4744,Z7850,Z564⟩,⟨(R u28 Z1418 28),Z5212,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u126 Z2377 126),Z5798,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3355,Z6886,Z3355,Z3355⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z4890,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R u100 Z1754 100),Z5337,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2560,Z5972,Z2560,Z2560⟩,⟨Z3613,Z7033,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3991,Z7365,(R Z163 u36 36)⟩,⟨Z1023,Z5046,Z1023,Z1023⟩,⟨(R u7 Z1987 7),Z5481,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u116 Z2910 116),Z6284,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z477,Z4407,Z7660,Z477⟩,⟨(R u121 Z1274 121),(R Z5150 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2243,Z5723,Z2243,Z2243⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6612,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R Z595 u92 92),(R Z4765 u84 84),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1553,Z5265,Z1553,Z1553⟩,⟨Z2407,Z5817,Z2407,Z2407⟩,⟨Z3424,Z6911,Z3424,Z3424⟩⟩,⟨⟨(R u32 Z777 32),(R Z4919 u84 84),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1805,Z5384,Z1805,Z1805⟩,⟨Z2658,Z6036,Z2658,Z2658⟩,⟨Z3665,Z7109,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z292,Z4111,Z7408,Z292⟩,⟨(R Z1074 u69 69),(R Z5067 u84 84),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u100 Z2073 100),Z5497,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u121 Z2950 121),Z6338,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z493,Z4579,Z7729,Z493⟩,⟨(R u28 Z1346 28),(R Z5168 u84 84),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2275,Z5753,Z2275,Z2275⟩,⟨Z3245,Z6713,Z3245,Z3245⟩⟩,⟨⟨Z631,Z4797,Z631,Z631⟩,⟨(R u32 Z1614 32),Z5284,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u79 Z2446 79),Z5837,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3469,Z6940,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z851 65),Z4948,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1859 100),Z5401,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u54 Z2729 54),Z6100,(R u54 Z2729 54),(R u54 Z2729 54)⟩,⟨Z3735,Z7195,Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3756,Z7218,(R u1 Z7 1)⟩,⟨Z864,Z4955,Z864,Z864⟩,⟨(R u116 (R u100 Z1864 100) 116),Z5406,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨Z2764,Z6116,Z2764,Z2764⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R Z4131 u84 84),Z7437,(R (R Z297 u69 69) u72 72)⟩,⟨(R u54 Z1080 54),(R Z5072 u84 84),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u57 Z2095 57),Z5502,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2955 121),Z6360,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z518 u15 15),Z4607,Z7788,(R Z518 u15 15)⟩,⟨Z1378,(R Z5174 u84 84),Z1378,Z1378⟩,⟨Z2280,Z5759,Z2280,Z2280⟩,⟨Z3258,Z6733,Z3258,Z3258⟩⟩,⟨⟨(R u79 Z641 79),Z4810,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u1 Z1666 1),Z5295,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2463,Z5843,Z2463,Z2463⟩,⟨Z3491,Z6955,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z35,Z3818,Z7279,Z35⟩,⟨(R Z916 u84 84),Z5008,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1914,Z5426,Z1914,Z1914⟩,⟨Z2826,Z6168,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z341 7),Z4251,Z7480,(R u7 Z341 7)⟩,⟨(R u7 Z1137 7),(R Z5093 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5552,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3020 57),Z6440,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z551,Z4691,Z7824,Z551⟩,⟨(R u28 Z1402 28),(R Z5190 u84 84),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R Z2321 u61 61),Z5783,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3321,Z6813,Z3321,Z3321⟩⟩,⟨⟨Z683,Z4870,Z683,Z683⟩,⟨(R u100 Z1739 100),Z5319,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u57 Z2518 57),Z5866,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3566,Z7013,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3866,Z7337,(R u65 Z67 65)⟩,⟨(R (R Z969 u67 67) u87 87),Z5032,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1957,Z5467,Z1957,Z1957⟩,⟨(R Z2873 u87 87),Z6236,(R Z2873 u87 87),(R Z2873 u87 87)⟩⟩,⟨⟨Z452,Z4339,Z7613,Z452⟩,⟨(R (R (R Z1231 u72 72) u84 84) u87 87),(R Z5114 u84 84),(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R (R Z1231 u72 72) u84 84) u87 87)⟩,⟨Z2210,Z5575,Z2210,Z2210⟩,⟨(R u121 Z3058 121),Z6532,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z574,(R Z4751 u84 84),Z574,Z574⟩,⟨(R (R Z1471 u30 30) u61 61),Z5219,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u126 Z2388 126),Z5804,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3376,Z6892,Z3376,Z3376⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z4900,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1763,Z5369,Z1763,Z1763⟩,⟨(R u116 Z2602 116),Z5996,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3620,Z7049,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4047,Z7377,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1044,Z5054,Z1044,Z1044⟩,⟨(R u7 Z1996 7),Z5486,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u116 Z2921 116),Z6304,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨Z482,Z4523,Z7699,Z482⟩,⟨Z1282,(R Z5156 u84 84),Z1282,Z1282⟩,⟨Z2252,Z5735,Z2252,Z2252⟩,⟨(R u126 Z3200 126),Z6652,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z605,Z4774,Z605,Z605⟩,⟨(R u32 Z1560 32),Z5271,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R Z2425 u15 15),Z5824,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3433,Z6920,Z3433,Z3433⟩⟩,⟨⟨Z797,Z4928,Z797,Z797⟩,⟨(R u100 Z1848 100),Z5389,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u116 Z2697 116),Z6052,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3696,Z7154,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3760,Z7226,(R u1 Z14 1)⟩,⟨Z887,Z4961,Z887,Z887⟩,⟨Z1876,Z5410,Z1876,Z1876⟩,⟨(R Z2770 u118 118),Z6126,(R Z2770 u118 118),(R Z2770 u118 118)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4167 u84 84),Z7456,(R u7 Z305 7)⟩,⟨(R Z1097 u30 30),(R Z5079 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u121 Z2119 121),Z5506,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2959 121),Z6380,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u79 Z525 79),Z4627,Z7798,(R u79 Z525 79)⟩,⟨(R Z1388 u92 92),(R Z5178 u84 84),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2284,Z5765,Z2284,Z2284⟩,⟨Z3263,Z6749,Z3263,Z3263⟩⟩,⟨⟨Z653,Z4825,Z653,Z653⟩,⟨(R u65 Z1694 65),Z5300,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2478 u46 46) u64 64),Z5849,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3505,Z6975,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3830,Z7298,(R u1 Z39 1)⟩,⟨Z926,Z5017,Z926,Z926⟩,⟨(R Z1922 u69 69),Z5430,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2837,Z6180,Z2837,Z2837⟩⟩,⟨⟨Z387,Z4275,Z7487,Z387⟩,⟨(R u7 Z1145 7),(R Z5097 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2180,Z5559,Z2180,Z2180⟩,⟨(R u57 Z3030 57),Z6464,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z555,Z4715,Z7833,Z555⟩,⟨(R u32 (R u28 Z1406 28) 32),Z5198,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨Z2332,Z5788,Z2332,Z2332⟩,⟨Z3326,Z6852,Z3326,Z3326⟩⟩,⟨⟨Z691,Z4879,Z691,Z691⟩,⟨Z1744,Z5323,Z1744,Z1744⟩,⟨(R u121 Z2542 121),Z5871,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3589,Z7021,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3881,Z7342,(R u65 Z71 65)⟩,⟨(R u28 Z975 28),Z5039,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R Z1973 u118 118),Z5474,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R Z2877 u87 87) u103 103),Z6252,(R (R Z2877 u87 87) u103 103),(R (R Z2877 u87 87) u103 103)⟩⟩,⟨⟨Z461,Z4367,Z7636,Z461⟩,⟨Z1235,(R Z5142 u84 84),Z1235,Z1235⟩,⟨Z2236,Z5580,Z2236,Z2236⟩,⟨Z3071,Z6582,Z3071,Z3071⟩⟩,⟨⟨Z581,(R Z4757 u84 84),Z581,Z581⟩,⟨Z1487,Z5227,Z1487,Z1487⟩,⟨(R u126 Z2394 126),Z5810,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3384,Z6896,Z3384,Z3384⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R Z4906 u84 84),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R Z1788 u36 36),Z5375,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2634 u52 52),Z6012,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3644,Z7073,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z267,Z4067,Z7383,Z267⟩,⟨Z1054,(R Z5058 u84 84),Z1054,Z1054⟩,⟨Z2046,Z5490,Z2046,Z2046⟩,⟨(R Z2928 u118 118),Z6320,(R Z2928 u118 118),(R Z2928 u118 118)⟩⟩,⟨⟨Z486,Z4543,Z7713,Z486⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5160 u84 84),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2261,Z5741,Z2261,Z2261⟩,⟨Z3211,Z6672,Z3211,Z3211⟩⟩,⟨⟨(R Z620 u15 15),Z4782,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u79 Z1591 79),Z5276,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2430,Z5828,Z2430,Z2430⟩,⟨Z3446,Z6925,Z3446,Z3446⟩⟩,⟨⟨(R u1 Z817 1),Z4937,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u116 (R u100 Z1852 100) 116),Z5394,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u116 (R u100 Z2704 100) 116),Z6072,(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩,⟨Z3712,Z7167,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3776,Z7244,(R u1 Z18 1)⟩,⟨Z907,Z4965,Z907,Z907⟩,⟨Z1888,Z5415,Z1888,Z1888⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6140,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u7 Z316 7),Z4195,Z7462,(R u7 Z316 7)⟩,⟨Z1114,(R Z5083 u84 84),Z1114,Z1114⟩,⟨(R u121 Z2126 121),Z5537,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2963 121),Z6404,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u79 Z532 79),Z4647,Z7809,(R u79 Z532 79)⟩,⟨(R Z1392 u92 92),(R Z5182 u84 84),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u100 Z2288 100),Z5771,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R u126 Z3301 126),Z6761,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R Z673 u30 30),Z4859,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u65 Z1701 65),Z5305,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2501,Z5854,Z2501,Z2501⟩,⟨Z3524,Z6985,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3840,Z7303,(R u1 Z43 1)⟩,⟨Z941,Z5023,Z941,Z941⟩,⟨Z1928,Z5458,Z1928,Z1928⟩,⟨Z2848,Z6200,Z2848,Z2848⟩⟩,⟨⟨(R u65 Z415 65),Z4291,Z7518,(R u65 Z415 65)⟩,⟨Z1182,(R Z5101 u84 84),Z1182,Z1182⟩,⟨Z2187,Z5565,Z2187,Z2187⟩,⟨(R u57 Z3034 57),Z6480,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u28 Z560 28),(R Z4733 u84 84),Z7843,(R u28 Z560 28)⟩,⟨(R u32 (R u28 Z1412 28) 32),Z5206,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨Z2345,Z5794,Z2345,Z2345⟩,⟨Z3351,Z6880,Z3351,Z3351⟩⟩,⟨⟨(R Z702 u94 94),Z4886,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u100 Z1751 100),Z5333,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u121 Z2550 121),Z5962,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3595,Z7027,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3886,Z7349,(R u7 (R u1 Z101 1) 7)⟩,⟨Z982,Z5043,Z982,Z982⟩,⟨(R u7 Z1981 7),Z5478,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2888,Z6272,Z2888,Z2888⟩⟩,⟨⟨Z472,Z4391,Z7656,Z472⟩,⟨(R u121 Z1268 121),(R Z5146 u84 84),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2240,Z5584,Z2240,Z2240⟩,⟨(R u116 Z3114 116),Z6592,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨Z590,(R Z4762 u84 84),Z590,Z590⟩,⟨(R Z1497 u94 94),Z5261,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2403,Z5814,Z2403,Z2403⟩,⟨Z3390,Z6901,Z3390,Z3390⟩⟩,⟨⟨Z771,(R Z4915 u84 84),Z771,Z771⟩,⟨(R u100 Z1793 100),Z5380,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u116 Z2646 116),Z6028,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3651,Z7079,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z272,Z4095,Z7392,Z272⟩,⟨(R (R Z1070 u69 69) u87 87),(R Z5064 u84 84),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u100 Z2067 100),Z5494,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u57 Z2947 57),Z6332,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z490,Z4563,Z7723,Z490⟩,⟨(R Z1339 u94 94),(R Z5164 u84 84),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2272,Z5749,Z2272,Z2272⟩,⟨(R (R Z3233 u61 61) u64 64),Z6690,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u79 Z626 79),Z4793,(R u79 Z626 79),(R u79 Z626 79)⟩,⟨(R (R Z1601 u87 87) u96 96),Z5281,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2439,Z5834,Z2439,Z2439⟩,⟨Z3455,Z6929,Z3455,Z3455⟩⟩,⟨⟨(R u65 Z845 65),Z4944,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u116 (R u100 Z1856 100) 116),Z5398,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R u54 Z2720 54),Z6084,(R u54 Z2720 54),(R u54 Z2720 54)⟩,⟨Z3719,Z7191,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3805,Z7261,(R u65 Z31 65)⟩,⟨(R Z911 u84 84),Z4975,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1897,Z5422,Z1897,Z1897⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6152,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u7 Z337 7),Z4221,Z7467,(R u7 Z337 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5087 u84 84),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2145,Z5545,Z2145,Z2145⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6424,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z546,Z4671,Z7818,Z546⟩,⟨(R u28 Z1398 28),(R Z5186 u84 84),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5777,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3317,Z6789,Z3317,Z3317⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4865,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1712,Z5310,Z1712,Z1712⟩,⟨Z2505,Z5860,Z2505,Z2505⟩,⟨Z3545,Z7002,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3859,Z7328,(R u65 Z63 65)⟩,⟨(R (R (R Z964 u67 67) u84 84) u87 87),Z5028,(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z1951,Z5462,Z1951,Z1951⟩,⟨Z2853,Z6216,Z2853,Z2853⟩⟩,⟨⟨(R u65 Z428 65),Z4311,Z7601,(R u65 Z428 65)⟩,⟨(R u32 Z1197 32),(R Z5110 u84 84),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2196,Z5570,Z2196,Z2196⟩,⟨(R u121 Z3048 121),Z6508,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u28 Z565 28),Z4745,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1447,Z5214,Z1447,Z1447⟩,⟨(R u126 Z2380 126),Z5799,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3357,Z6887,Z3357,Z3357⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z4891,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1755,Z5338,Z1755,Z1755⟩,⟨(R u54 Z2566 54),Z5976,(R u54 Z2566 54),(R u54 Z2566 54)⟩,⟨Z3614,Z7035,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4011,Z7366,(R Z164 u36 36)⟩,⟨Z1025,Z5050,Z1025,Z1025⟩,⟨(R u7 Z1990 7),Z5482,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u116 Z2911 116),Z6292,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z478,Z4411,Z7668,Z478⟩,⟨(R u121 Z1276 121),(R Z5151 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2245,Z5730,Z2245,Z2245⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6628,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z596 u92 92),(R Z4766 u84 84),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u32 Z1554 32),Z5266,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2412,Z5819,Z2412,Z2412⟩,⟨Z3425,Z6914,Z3425,Z3425⟩⟩,⟨⟨(R Z780 u15 15),(R Z4920 u84 84),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R (R Z1817 u67 67) u103 103),Z5385,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2665,Z6040,Z2665,Z2665⟩,⟨Z3666,Z7119,Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z293,Z4115,Z7414,Z293⟩,⟨(R (R Z1075 u69 69) u87 87),(R Z5068 u84 84),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R (R Z2080 u72 72) u103 103),Z5498,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u121 Z2951 121),Z6340,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z503,Z4587,Z7772,Z503⟩,⟨(R u28 Z1347 28),(R Z5169 u84 84),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u100 Z2276 100),Z5754,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3246,Z6715,Z3246,Z3246⟩⟩,⟨⟨Z632,Z4799,Z632,Z632⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5288,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R Z2448 u103 103),Z5839,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3470,Z6941,Z3470,Z3470⟩⟩,⟨⟨(R u65 Z853 65),Z4949,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u116 (R u100 Z1860 100) 116),Z5402,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨Z2735,Z6104,Z2735,Z2735⟩,⟨Z3737,Z7197,Z3737,Z3737⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37013 ok37013)
