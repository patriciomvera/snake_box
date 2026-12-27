import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1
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
private def s29410 : Store4 := (node (node (node (node (node (node (lf 1161964990027153412) (lf 1035945571099918422) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 16040452267) (lf 8634085131775761973300) (lf 16040452267) (lf 16040452267)) (node (lf 12618104422856248672278) (lf 6789167505832317108232) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3318163) (lf 999906875724562464) (lf 3318163) (lf 3318163))) (node (node (lf 401417) (lf 8412634115505134338072) (lf 401417) (lf 401417)) (node (lf 12416639129) (lf 8265105217603160948794) (lf 12416639129) (lf 12416639129)) (node (lf 14967070935) (lf 7453178237092054122508) (lf 14967070935) (lf 14967070935)) (node (lf 3359063) (lf 8560199085085080240196) (lf 3359063) (lf 3359063))) (node (node (lf 12416393367) (lf 1053928081825792028) (lf 12416393367) (lf 12416393367)) (node (lf 1613893) (lf 9150566961834990714964) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 747678904554356756) (lf 1908841) (lf 1908841)) (lf 83571943997464)) (node (node (lf 125905692565667) (lf 8486457131592242069548) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388872717) (lf 6789032397843495747592) (lf 44535388872717) (lf 44535388872717)) (node (lf 15973810384) (lf 7453313350578433622038) (lf 15973810384) (lf 15973810384)) (lf 1116991672695062580))) (node (node (node (lf 7158066364012550996100) (lf 1053967666459263076) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550856883) (lf 954863182198407222) (lf 12550856883) (lf 12550856883)) (node (lf 16711868569) (lf 8191183105831576469512) (lf 16711868569) (lf 16711868569)) (node (lf 3227941) (lf 7674728330355460833316) (lf 3227941) (lf 3227941))) (node (node (lf 46731190542357) (lf 8634085116382599184408) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015911276715) (lf 1026932871938015304) (lf 105015911276715) (lf 105015911276715)) (node (lf 1859683) (lf 7231871351402665394188) (lf 1859683) (lf 1859683)) (lf 3391845)) (node (node (lf 8043618171440365453450) (lf 8486511165991677591580) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1026937276495052932) (lf 9150621006130030886998) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2040041) (lf 6789149498030877360148) (lf 2040041) (lf 2040041)) (lf 1116976279532273688)) (node (node (lf 12416508041) (lf 9150638997438796218412) (lf 12416508041) (lf 12416508041)) (node (lf 8707854109071898132620) (lf 7453151213295266594824) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1859795) (lf 855768595756744730) (lf 1859795) (lf 1859795)) (lf 963872584167505978))) (node (node (node (lf 1122313) (lf 8412490000317058220056) (lf 1122313) (lf 1122313)) (node (lf 9002857885867424759956) (lf 9150539923744552026166) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1558297154224209946) (lf 8560289124092278980616) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3522869) (lf 7305793452179133595690) (lf 3522869) (lf 3522869))) (node (node (lf 7822230220957683957892) (lf 810733699665920028) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12685058205) (lf 1117010363385823304) (lf 12685058205) (lf 12685058205)) (node (lf 1603338648727339044) (lf 7305793435686459179020) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3539307)) (node (node (lf 990878240020267148) (lf 819749695013699628) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 57729796874311) (lf 9150621013826612281444) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906726117) (lf 8781478922788425629716) (lf 15906726117) (lf 15906726117)) (lf 1116978478823964700)) (node (node (lf 1342130966965346338) (lf 9150422829054728552500) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 123709085573325) (lf 8781325793804024987656) (lf 123709085573325) (lf 123709085573325)) (node (lf 16712130791) (lf 7453313352777456877594) (lf 16712130791) (lf 16712130791)) (lf 123154631229512))) (node (node (node (lf 918828892453707914) (lf 8633895965198249279512) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 105015642742935) (lf 9150620988537844842550) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101305037) (lf 6051207673089068548108) (lf 15101305037) (lf 15101305037)) (node (lf 3342663) (lf 7305793459875714990136) (lf 3342663) (lf 3342663))) (node (node (lf 18143619768329) (lf 8486322014807327686684) (lf 18143619768329) (lf 18143619768329)) (node (lf 12752224440) (lf 8486457149184428113996) (lf 12752224440) (lf 12752224440)) (node (lf 61029808365607) (lf 7674521155976508391444) (lf 61029808365607) (lf 61029808365607)) (lf 3449251)) (node (node (lf 2885984291) (lf 1008900880974020652) (lf 2885984291) (lf 2885984291)) (node (lf 120410416455883) (lf 1103489670777962516) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040911055) (lf 82466593570838) (lf 16040911055) (lf 16040911055)) (lf 1053936880133685292)) (node (node (lf 1351106279510458404) (lf 8265096207105371308084) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14698569923) (lf 6125057697579801018376) (lf 14698569923) (lf 14698569923)) (node (lf 2007229) (lf 107756703318048) (lf 2007229) (lf 2007229)) (lf 1026932874555457612)))) (node (node (node (node (lf 1335429) (lf 1008926172627337306) (lf 1335429) (lf 1335429)) (node (lf 1466419) (lf 9150611980239078457396) (lf 1466419) (lf 1466419)) (node (lf 14430134423) (lf 8560054936911655288840) (lf 14430134423) (lf 14430134423)) (node (lf 3383707) (lf 999907975236206624) (lf 3383707) (lf 3383707))) (node (node (lf 663601) (lf 8412670144302153367576) (lf 663601) (lf 663601)) (node (lf 16711622837) (lf 8412724206189379584058) (lf 16711622837) (lf 16711622837)) (node (lf 14967038159) (lf 76969035431948) (lf 14967038159) (lf 14967038159)) (node (lf 3490135) (lf 8560226107782356140102) (lf 3490135) (lf 3490135))) (node (node (lf 12416393353) (lf 9150503880653881835548) (lf 12416393353) (lf 12416393353)) (node (lf 55531042054213) (lf 9150593983432754987092) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500738633) (lf 855765297221861396) (lf 66527500738633) (lf 66527500738633)) (lf 954846692946640920)) (node (node (lf 15369412773) (lf 8486466138791496826924) (lf 15369412773) (lf 15369412773)) (node (lf 1495239061920055308) (lf 8559919828922833928200) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 974899) (lf 7674728322658879438870) (lf 974899) (lf 974899)) (lf 100064886849590))) (node (node (node (lf 11074084997) (lf 1117019160754192486) (lf 11074084997) (lf 11074084997)) (node (lf 1482805) (lf 1026920777310076982) (lf 1482805) (lf 1482805)) (node (lf 16711950489) (lf 7453367386077380771848) (lf 16711950489) (lf 16711950489)) (node (lf 3326247) (lf 7453250308979743342630) (lf 3326247) (lf 3326247))) (node (node (lf 117108257235091) (lf 9150611964845915668504) (lf 117108257235091) (lf 117108257235091)) (node (lf 855787295844221082) (lf 963886874261880904) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15504023779) (lf 7231889365801174908940) (lf 15504023779) (lf 15504023779)) (lf 3539301)) (node (node (lf 18143888236557) (lf 9150611967044938924060) (lf 18143888236557) (lf 18143888236557)) (node (lf 56630687899719) (lf 9150593986731289870426) (lf 56630687899719) (lf 56630687899719)) (node (lf 1630363545429098538) (lf 6789167512429386874900) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 819740903416971292)) (node (node (lf 15637880997) (lf 7896026217641687826484) (lf 15637880997) (lf 15637880997)) (node (lf 14027448519) (lf 8781316786604770230280) (lf 14027448519) (lf 14027448519)) (node (lf 2040053) (lf 6272631660065350516762) (lf 2040053) (lf 2040053)) (lf 1026922978950807610))) (node (node (node (lf 1155211) (lf 810731500642664472) (lf 1155211) (lf 1155211)) (node (lf 34638441930775) (lf 8634040096878999814198) (lf 34638441930775) (lf 34638441930775)) (node (lf 122610245066907) (lf 6051198665889813790732) (lf 122610245066907) (lf 122610245066907)) (node (lf 3359035) (lf 7674755355251759988778) (lf 3359035) (lf 3359035))) (node (node (lf 1252030384833749010) (lf 8264952078723155656732) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 12819325111) (lf 1053962166686400584) (lf 12819325111) (lf 12819325111)) (node (lf 128108474425509) (lf 8781541968785162420236) (lf 128108474425509) (lf 128108474425509)) (lf 3342703)) (node (node (lf 990895282651824268) (lf 8043600165833586163756) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 44535120437257) (lf 1103464381204840456) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941709) (lf 8560172037099036901396) (lf 1941709) (lf 1941709)) (lf 94567060275244)) (node (node (lf 129205167038635) (lf 981883680853655604) (lf 129205167038635) (lf 129205167038635)) (node (lf 123159329751244) (lf 738665108095631368) (lf 123159329751244) (lf 123159329751244)) (node (lf 2023639) (lf 8560181047596826542106) (lf 2023639) (lf 2023639)) (lf 126453166161992))) (node (node (node (lf 1695883) (lf 8412553050711841521688) (lf 1695883) (lf 1695883)) (node (lf 9076653869361651826838) (lf 963872580610621498) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832738461) (lf 7231799293808627335180) (lf 14832738461) (lf 14832738461)) (node (lf 3293515) (lf 8781532985775163473976) (lf 3293515) (lf 3293515))) (node (node (lf 31338296188949) (lf 8264979100320919928860) (lf 31338296188949) (lf 31338296188949)) (node (lf 1540280) (lf 8486484170782192386124) (lf 1540280) (lf 1540280)) (node (lf 108203214782563847118798886) (lf 6051225691885624573972) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3187075)) (node (node (lf 12013838499) (lf 1116987273641525292) (lf 12013838499) (lf 12013838499)) (node (lf 129207314784459) (lf 134703462531104) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040943847) (lf 909809593067241494) (lf 16040943847) (lf 16040943847)) (lf 98965106786356)) (node (node (lf 95119232770189) (lf 9150539922645040398388) (lf 95119232770189) (lf 95119232770189)) (node (lf 186922681647172) (lf 7305649318299359805448) (lf 186922681647172) (lf 186922681647172)) (node (lf 134156258083004) (lf 122052099309600) (lf 134156258083004) (lf 134156258083004)) (lf 981901276059746388)))) (node (node (node (node (lf 1335431) (lf 1026943869403299936) (lf 1335431) (lf 1335431)) (node (lf 3557187603) (lf 837769591081353270) (lf 3557187603) (lf 3557187603)) (node (lf 14430036119) (lf 909801896485978120) (lf 14430036119) (lf 14430036119)) (node (lf 3408153) (lf 1071967769371164704) (lf 3408153) (lf 3408153))) (node (node (lf 10403094675) (lf 8486466127796380549144) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 8486529196882861523002) (lf 1531963) (lf 1531963)) (node (lf 6510338129) (lf 891789696731185164) (lf 6510338129) (lf 6510338129)) (lf 3473755)) (node (node (lf 120407194837147) (lf 8634031075386093895708) (lf 120407194837147) (lf 120407194837147)) (node (lf 125908377182403) (lf 9150639019429028773972) (lf 125908377182403) (lf 125908377182403)) (node (lf 136904835916005) (lf 999880487445200916) (lf 136904835916005) (lf 136904835916005)) (lf 981868290979348504)) (node (node (lf 1368103) (lf 8412724198492798189612) (lf 1368103) (lf 1368103)) (node (lf 121509793849541) (lf 6051198663690790535176) (lf 121509793849541) (lf 121509793849541)) (node (lf 1666396739890462770) (lf 8191246163922941165590) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1008906381418037302))) (node (node (node (lf 13221601413) (lf 702645109585575960) (lf 13221601413) (lf 13221601413)) (node (lf 1387139475112869908) (lf 7822338321638029361206) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 136353804877976) (lf 8781532959386884407304) (lf 136353804877976) (lf 136353804877976)) (node (lf 3440941) (lf 828755793683021866) (lf 3440941) (lf 3440941))) (node (node (lf 99516071190661) (lf 6715389547731715719196) (lf 99516071190661) (lf 99516071190661)) (node (lf 1548475) (lf 1035944469373550664) (lf 1548475) (lf 1548475)) (node (lf 15772475619) (lf 909804095509233676) (lf 15772475619) (lf 15772475619)) (lf 3457383)) (node (node (lf 1279039888305635340) (lf 6715425585324827770924) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 963883583311200390) (lf 9150639022727563657306) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 131407411962027) (lf 891794094777827348) (lf 131407411962027) (lf 131407411962027)) (lf 918820095219302428)) (node (node (lf 127555698213028) (lf 8633895980591412068404) (lf 127555698213028) (lf 127555698213028)) (node (lf 14966972619) (lf 675614714117668872) (lf 14966972619) (lf 14966972619)) (node (lf 2023543) (lf 6789167515727921758234) (lf 2023543) (lf 2023543)) (lf 112159246352456))) (node (node (node (lf 1155085) (lf 8486313005409049673752) (lf 1155085) (lf 1155085)) (node (lf 93696104730989123407855654) (lf 9150566945342316298294) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 999920078253801626) (lf 6789068428839538032652) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3506491) (lf 1044936275599491120) (lf 3506491) (lf 3506491))) (node (node (lf 7895918115861830975622) (lf 9150395794262824747036) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564855) (lf 1053965465221333064) (lf 1564855) (lf 1564855)) (node (lf 9003056068993060733092) (lf 675621310113693716) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3424627)) (node (node (lf 12819095703) (lf 837764093523214380) (lf 12819095703) (lf 12819095703)) (node (lf 12101424440460528091144) (lf 1103483072902791176) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 15906480301) (lf 8560199058696801173524) (lf 15906480301) (lf 15906480301)) (lf 963864887317676076)) (node (node (lf 8633913991695816810634) (lf 1053941275965325364) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 6107619411) (lf 828737101985218568) (lf 6107619411) (lf 6107619411)) (node (lf 2039929) (lf 909817289648668704) (lf 2039929) (lf 2039929)) (lf 136348770959432))) (node (node (node (lf 1433759) (lf 981868287690866712) (lf 1433759) (lf 1433759)) (node (lf 66524279136309) (lf 1035930175722291258) (lf 66524279136309) (lf 66524279136309)) (node (lf 192420978090070) (lf 693631310576697356) (lf 192420978090070) (lf 192420978090070)) (node (lf 3457357) (lf 8560181064089500958776) (lf 3457357) (lf 3457357))) (node (node (lf 10330428896601853558792) (lf 9150422815860589019164) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 13624713411) (lf 8634085144969901506636) (lf 13624713411) (lf 13624713411)) (node (lf 131407143526567) (lf 6789095454835348815892) (lf 131407143526567) (lf 131407143526567)) (lf 702645113813434392)) (node (node (lf 15235080355) (lf 8412634126500250615852) (lf 15235080355) (lf 15235080355)) (node (lf 8634004080183119200394) (lf 5460866824533992112136) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040911023) (lf 738672805482364950) (lf 16040911023) (lf 16040911023)) (lf 981883684142137396)) (node (node (lf 846771849111306380) (lf 9150548929844295155764) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14295916693) (lf 747672308155727880) (lf 14295916693) (lf 14295916693)) (node (lf 16510730462) (lf 909828284765110304) (lf 16510730462) (lf 16510730462)) (lf 1026937272333533268)))) (node (node (node (node (lf 1597579) (lf 1053965467436007520) (lf 1597579) (lf 1597579)) (node (lf 12282405043) (lf 8486340043499488362550) (lf 12282405043) (lf 12282405043)) (node (lf 16711868629) (lf 7231952413996934955016) (lf 16711868629) (lf 16711868629)) (node (lf 3440925) (lf 8560054952304818077732) (lf 3440925) (lf 3440925))) (node (node (lf 12013756563) (lf 8486484142194890063896) (lf 12013756563) (lf 12013756563)) (node (lf 1414162721943142426) (lf 954875276826345544) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123710025212113) (lf 7231862344203410636812) (lf 123710025212113) (lf 123710025212113)) (lf 3342687)) (node (node (lf 120409073868947) (lf 8412697168098940895260) (lf 120409073868947) (lf 120409073868947)) (node (lf 125908377182341) (lf 8634085150467459645526) (lf 125908377182341) (lf 125908377182341)) (node (lf 16712016103) (lf 738671705970737172) (lf 16712016103) (lf 16712016103)) (lf 1026904287253135384)) (node (node (lf 8486322024707295297670) (lf 8486529189186280128556) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121510062301325) (lf 6789068426640514777096) (lf 121510062301325) (lf 121510062301325)) (node (lf 2007219) (lf 747682203089240090) (lf 2007219) (lf 2007219)) (lf 102263641669690))) (node (node (node (lf 1122439) (lf 9150287705672744402968) (lf 1122439) (lf 1122439)) (node (lf 103916265447589) (lf 9150503894947532996662) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232909840411) (lf 8560181037701221892104) (lf 52232909840411) (lf 52232909840411)) (node (lf 3391797) (lf 7305739408983605051434) (lf 3391797) (lf 3391797))) (node (node (lf 6641530511650192507012) (lf 8486276978811053899804) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1548469) (lf 1008923970718318664) (lf 1548469) (lf 1548469)) (node (lf 1876069) (lf 7453313345080875483148) (lf 1876069) (lf 1876069)) (lf 3391851)) (node (node (lf 103914386186389) (lf 8486313016404165951532) (lf 103914386186389) (lf 103914386186389)) (node (lf 8486466157489704943750) (lf 8634112177562782056544) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1071986469458493610) (lf 7305739396888977145876) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 1008892087766876188)) (node (node (lf 127555698196616) (lf 8264979113515059462196) (lf 127555698196616) (lf 127555698196616)) (node (lf 16040845519) (lf 7453160220494521352200) (lf 16040845519) (lf 16040845519)) (node (lf 7986798679) (lf 909811792090628122) (lf 7986798679) (lf 7986798679)) (lf 117656804573256))) (node (node (node (lf 112711552966797) (lf 7527091320773662916632) (lf 112711552966797) (lf 112711552966797)) (node (lf 101717107957911) (lf 8486529194683838267446) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832853205) (lf 8559955859918876213260) (lf 14832853205) (lf 14832853205)) (node (lf 3350935) (lf 936856480001851440) (lf 3350935) (lf 3350935))) (node (node (lf 1253401) (lf 7822239228152575868956) (lf 1253401) (lf 1253401)) (node (lf 12819325103) (lf 1117018059967332424) (lf 12819325103) (lf 12819325103)) (node (lf 65428391796839) (lf 6789077440436839301140) (lf 65428391796839) (lf 65428391796839)) (lf 3252619)) (node (node (lf 2214830105) (lf 918828887084433452) (lf 2214830105) (lf 2214830105)) (node (lf 58829040083011) (lf 1103466581033435156) (lf 58829040083011) (lf 58829040083011)) (node (lf 1958123) (lf 6051225692985136201750) (lf 1958123) (lf 1958123)) (lf 1008900883859898412)) (node (node (lf 26941055131685) (lf 8265060178308352278580) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916739) (lf 936823494652723208) (lf 14295916739) (lf 14295916739)) (node (lf 16712016057) (lf 828755793682972704) (lf 16712016057) (lf 16712016057)) (lf 981896878281670732))) (node (node (node (lf 106505) (lf 1053925882802536472) (lf 106505) (lf 106505)) (node (lf 12416639157) (lf 8486421110491804434490) (lf 12416639157) (lf 12416639157)) (node (lf 123710025195679) (lf 693631311650439180) (lf 123710025195679) (lf 123710025195679)) (node (lf 3424597) (lf 8560226100085774745656) (lf 3424597) (lf 3424597))) (node (node (lf 101715094462613) (lf 981870486714122268) (lf 101715094462613) (lf 101715094462613)) (node (lf 14161600707) (lf 9150621000632472748108) (lf 14161600707) (lf 14161600707)) (node (lf 8781695141208057757862) (lf 7674539170375017906196) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 810731504870522904)) (node (node (lf 55528894341157) (lf 7896161321232462676012) (lf 55528894341157) (lf 55528894341157)) (node (lf 1679437) (lf 6051162634893771505672) (lf 1679437) (lf 1679437)) (node (lf 15906709713) (lf 909809593067372566) (lf 15906709713) (lf 15906709713)) (lf 1035926879402246196)) (node (node (lf 8707709974640019669132) (lf 8634058110177997701172) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 9003002017000365523092) (lf 7453232278088559411208) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 135255903944894) (lf 909831583300042784) (lf 135255903944894) (lf 135255903944894)) (lf 981902375571374166))))) (node (node (node (node (node (lf 1106053) (lf 1053959969877868630) (lf 1106053) (lf 1106053)) (node (lf 12819226791) (lf 9150593965840568942644) (lf 12819226791) (lf 12819226791)) (node (lf 12618104419007622332438) (lf 7231889363602151653384) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3326211) (lf 1044942872669356064) (lf 3326211) (lf 3326211))) (node (node (lf 663561) (lf 8486421091800106762264) (lf 663561) (lf 663561)) (node (lf 1515701) (lf 9150548933142830039098) (lf 1515701) (lf 1515701)) (node (lf 122610245099679) (lf 8559982881516640485388) (lf 122610245099679) (lf 122610245099679)) (node (lf 3408215) (lf 8560289157077627813956) (lf 3408215) (lf 3408215))) (node (node (lf 101715094446217) (lf 1116978477548503068) (lf 101715094446217) (lf 101715094446217)) (node (lf 55530505150531) (lf 8412724220483030745172) (lf 55530505150531) (lf 55530505150531)) (node (lf 66527500755045) (lf 765693303332274196) (lf 66527500755045) (lf 66527500755045)) (lf 83572212432920)) (node (node (lf 12148121765) (lf 8634031084182186917932) (lf 12148121765) (lf 12148121765)) (node (lf 1495239061920104516) (lf 7231754255613330292744) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 15839592656) (lf 7674674279463350894614) (lf 15839592656) (lf 15839592656)) (lf 1116991672963498036))) (node (node (node (lf 2483200005) (lf 1117018060974129252) (lf 2483200005) (lf 2483200005)) (node (lf 12550824099) (lf 963870381587365942) (lf 12550824099) (lf 12550824099)) (node (lf 16711950549) (lf 8560117987306438590472) (lf 16711950549) (lf 16711950549)) (node (lf 3227943) (lf 7674737337554715590692) (lf 3227943) (lf 3227943))) (node (node (lf 46732801155093) (lf 9150593950447406153752) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015911211163) (lf 1035940071326974024) (lf 105015911211163) (lf 105015911211163)) (node (lf 6913040483) (lf 7305658327697637818380) (lf 6913040483) (lf 6913040483)) (lf 3424613)) (node (node (lf 8043618172539877081226) (lf 8634085118581622439964) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8412670172895966150788) (lf 9150639020528540401750) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925227) (lf 7453232284685629177876) (lf 1925227) (lf 1925227)) (lf 1116976279800709144)) (node (node (lf 15637880999) (lf 819754093060210740) (lf 15637880999) (lf 15637880999)) (node (lf 8707854107422429315212) (lf 7674512142180183867400) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859763) (lf 891797393312579610) (lf 1859763) (lf 1859763)) (lf 981886982677020730))) (node (node (node (lf 40133852209157) (lf 8486276976612030644248) (lf 40133852209157) (lf 40133852209157)) (node (lf 9002857885867424645268) (lf 8265105215404137693238) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1558295504352788506) (lf 5534689831825006821388) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3359031) (lf 7674728333653995716650) (lf 3359031) (lf 3359031))) (node (node (lf 7822230220957885309060) (lf 7527082315773431414812) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12684992669) (lf 1008926169741606984) (lf 12684992669) (lf 12684992669)) (node (lf 13134550210374361710628) (lf 7674728317161321299980) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3244399)) (node (node (lf 990895282651873428) (lf 7527091331768779194412) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 44535120453641) (lf 9150639028225121796196) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906726093) (lf 7305793440084505690132) (lf 15906726093) (lf 15906726093)) (lf 810742500255236140)) (node (node (lf 102816082665643) (lf 918833285130944564) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027448525) (lf 693629111553441800) (lf 14027448525) (lf 14027448525)) (node (lf 16712130775) (lf 7674674281662374150170) (lf 16712130775) (lf 16712130775)) (lf 125353386082376))) (node (node (node (lf 7527046286980775231620) (lf 9150404799263056248856) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 135802505322663) (lf 9150639002936354357302) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101304989) (lf 6272568601973985820684) (lf 15101304989) (lf 15101304989)) (node (lf 3375433) (lf 7453367412465659838520) (lf 3375433) (lf 3375433))) (node (node (lf 31338296188951) (lf 8633895967397272535068) (lf 31338296188951) (lf 31338296188951)) (node (lf 12752224440) (lf 9150539935839179931724) (lf 12752224440) (lf 12752224440)) (node (lf 56631493189671) (lf 8191029990041315360788) (lf 56631493189671) (lf 56631493189671)) (lf 3473785)) (node (node (lf 2886000675) (lf 1026915279751938092) (lf 2886000675) (lf 2886000675)) (node (lf 129206509478091) (lf 1103490770289606676) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040911023) (lf 828744798566613014) (lf 16040911023) (lf 16040911023)) (lf 1116987274648551468)) (node (node (lf 1351106279510458380) (lf 8412670159695316156468) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14698569875) (lf 6272631650169745866760) (lf 14698569875) (lf 14698569875)) (node (lf 1941725) (lf 108856349163552) (lf 1941725) (lf 1941725)) (lf 1053954472319729740)))) (node (node (node (node (lf 1597573) (lf 1026940571136852058) (lf 1597573) (lf 1597573)) (node (lf 3691421747) (lf 8634112153373526245428) (lf 3691421747) (lf 3691421747)) (node (lf 14967038151) (lf 828737101985349640) (lf 14967038151) (lf 14967038151)) (node (lf 3277079) (lf 1044943972181000224) (lf 3277079) (lf 3277079))) (node (node (lf 1543675923) (lf 8486457120597125791768) (lf 1543675923) (lf 1543675923)) (node (lf 1515673) (lf 8486511182484352008250) (lf 1515673) (lf 1515673)) (node (lf 14967038111) (lf 828739301008474124) (lf 14967038111) (lf 14967038111)) (node (lf 3359067) (lf 8560289158177139441734) (lf 3359067) (lf 3359067))) (node (node (lf 828746454143238280) (lf 8265096193911231774748) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 55531042086981) (lf 8486529211176512684116) (lf 55531042086981) (lf 55531042086981)) (node (lf 1621361843598311524) (lf 891794094777696276) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 954846693215076376)) (node (node (lf 15369281669) (lf 9150548925446248644652) (lf 15369281669) (lf 15369281669)) (node (lf 114912724082885) (lf 5534689829625983565832) (lf 114912724082885) (lf 114912724082885)) (node (lf 811091) (lf 8560172038198548529174) (lf 811091) (lf 811091)) (lf 918834388870463542))) (node (node (node (lf 13221568645) (lf 1117021359777448042) (lf 13221568645) (lf 13221568645)) (node (lf 29140480991253) (lf 1035927976699035702) (lf 29140480991253) (lf 29140480991253)) (node (lf 136354475983060) (lf 7674728314962298044424) (lf 136354475983060) (lf 136354475983060)) (node (lf 3195179) (lf 909818389160394790) (lf 3195179) (lf 3195179))) (node (node (lf 99516339626131) (lf 8634112137980363456536) (lf 99516339626131) (lf 99516339626131)) (node (lf 855787295844155546) (lf 981901273039798344) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15772459235) (lf 7305676342096147333132) (lf 15772459235) (lf 15772459235)) (lf 3359079)) (node (node (lf 15944730714125) (lf 8634112140179386712092) (lf 15944730714125) (lf 15944730714125)) (node (lf 1468220762355195970) (lf 8486529214475047567450) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1630363545428901930) (lf 7453250299084138692628) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 837755301926486044)) (node (node (lf 15637717129) (lf 8264961099116549947444) (lf 15637717129) (lf 15637717129)) (node (lf 14966989007) (lf 675614713043927048) (lf 14966989007) (lf 14966989007)) (node (lf 2007269) (lf 738675004505620506) (lf 2007269) (lf 2007269)) (lf 1035930178205564986))) (node (node (node (lf 1269899) (lf 7527082313574408159256) (lf 1269899) (lf 1269899)) (node (lf 31339772698647) (lf 9150548930943806783542) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610245001371) (lf 6124985642184786214924) (lf 122610245001371) (lf 122610245001371)) (node (lf 3391803) (lf 8560199070791429079082) (lf 3391803) (lf 3391803))) (node (node (lf 1252047977019793426) (lf 8412526031313100505116) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 12819325103) (lf 1117012562409111624) (lf 12819325103) (lf 12819325103)) (node (lf 128108474179749) (lf 8560199054298754662412) (lf 128108474179749) (lf 128108474179749)) (lf 3482023)) (node (node (lf 10671579287) (lf 8264961094718503436332) (lf 10671579287) (lf 10671579287)) (node (lf 57729259970569) (lf 134699301470216) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941677) (lf 7674737328758622568468) (lf 1941677) (lf 1941677)) (lf 918828891312324652)) (node (node (lf 102816082649251) (lf 1008905279020531764) (lf 102816082649251) (lf 102816082649251)) (node (lf 1728595) (lf 747672307484590088) (lf 1728595) (lf 1728595)) (node (lf 2023607) (lf 765702099425329184) (lf 2023607) (lf 2023607)) (lf 128651921014856))) (node (node (node (lf 1302663) (lf 9150422813661565763608) (lf 1302663) (lf 1302663)) (node (lf 9076653868811560468630) (lf 981886979388538938) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 7305586270103599759372) (lf 1826911) (lf 1826911)) (node (lf 3375437) (lf 7453376419664914595896) (lf 3375437) (lf 3375437))) (node (node (lf 31337759285257) (lf 8412553052910864777244) (lf 31337759285257) (lf 31337759285257)) (node (lf 1597507) (lf 9150566957436944203852) (lf 1597507) (lf 1597507)) (node (lf 108203214755541699262988326) (lf 6125012668180596998164) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3219847)) (node (node (lf 15235063971) (lf 7896125292435443646508) (lf 15235063971) (lf 15235063971)) (node (lf 120410416439491) (lf 1103490773510832196) (lf 120410416439491) (lf 120410416439491)) (node (lf 16040943823) (lf 936831191234117654) (lf 16040943823) (lf 16040943823)) (lf 918833289358835764)) (node (node (lf 103915460059277) (lf 8265105214304626065460) (lf 103915460059277) (lf 103915460059277)) (node (lf 186922681647124) (lf 7674584199774221926408) (lf 186922681647124) (lf 186922681647124)) (node (lf 16577847519) (lf 127550328537120) (lf 16577847519) (lf 16577847519)) (lf 981901276328181844)))) (node (node (node (node (lf 1597575) (lf 1026943869671735392) (lf 1597575) (lf 1597575)) (node (lf 3959873587) (lf 7527109351664846848054) (lf 3959873587) (lf 3959873587)) (node (lf 16577650839) (lf 936823494652854280) (lf 16577650839) (lf 16577650839)) (node (lf 3424537) (lf 1044957166320730144) (lf 3424537) (lf 3424537))) (node (node (lf 10403111059) (lf 8634040080386325397528) (lf 10403111059) (lf 10403111059)) (node (lf 34638576050203) (lf 9150611983537613340730) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332689952801) (lf 909804095509102604) (lf 53332689952801) (lf 53332689952801)) (lf 3490139)) (node (node (lf 120407060603027) (lf 9150539909450900865052) (lf 120407060603027) (lf 120407060603027)) (node (lf 125908377247941) (lf 8486484176279750525014) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257893) (lf 1044916484389994516) (lf 15638257893) (lf 15638257893)) (lf 1008889888475185176)) (node (node (lf 161631833481250) (lf 8486511174787770613804) (lf 161631833481250) (lf 161631833481250)) (node (lf 121509793849485) (lf 6124985639985762959368) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023669) (lf 8560181045397803286550) (lf 2023669) (lf 2023669)) (lf 1053942377423388726))) (node (node (node (lf 11074183301) (lf 8264843990133075312664) (lf 11074183301) (lf 11074183301)) (node (lf 11363446580124630417428) (lf 8265060179407863906358) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 136354475983000) (lf 7453376393276635529224) (lf 136354475983000) (lf 136354475983000)) (node (lf 3457325) (lf 891806189405732906) (lf 3457325) (lf 3457325))) (node (node (lf 117108257235077) (lf 774704902646890524) (lf 117108257235077) (lf 117108257235077)) (node (lf 12685107381) (lf 1053958868151468104) (lf 12685107381) (lf 12685107381)) (node (lf 15772442819) (lf 1044912086343614476) (lf 15772442819) (lf 15772442819)) (lf 3178857)) (node (node (lf 1279038238836817932) (lf 810742495758942252) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1035941177349128326) (lf 8486529217773582450784) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407411765419) (lf 909808493555744788) (lf 131407411765419) (lf 131407411765419)) (lf 954848892238331932)) (node (node (lf 127554490237064) (lf 9150404814656219037748) (lf 127554490237064) (lf 127554490237064)) (node (lf 16040714443) (lf 6789077433839769534472) (lf 16040714443) (lf 16040714443)) (node (lf 8121147495) (lf 7453250302382673575962) (lf 8121147495) (lf 8121147495)) (lf 112159514787912))) (node (node (node (lf 5167620109) (lf 8633886957998994522136) (lf 5167620109) (lf 5167620109)) (node (lf 93696104730989123407855638) (lf 8412724203990356328502) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 990912328639266970) (lf 7010429357724455305228) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3522875) (lf 891817184522125360) (lf 3522875) (lf 3522875))) (node (node (lf 7896026202252887867526) (lf 6863008536317934354460) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564847) (lf 1117015860944044104) (lf 1564847) (lf 1564847)) (node (lf 9003074083391570215076) (lf 6124994653782087483412) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3473779)) (node (node (lf 14966579351) (lf 7822257251347178405932) (lf 14966579351) (lf 14966579351)) (node (lf 12101532530700077006856) (lf 1103490769484300296) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1957999) (lf 8560226080294565445652) (lf 1957999) (lf 1957999)) (lf 963864887586111532)) (node (node (lf 8633913990596238000266) (lf 1116991671688036404) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6107586579) (lf 882780298318970888) (lf 6107586579) (lf 6107586579)) (node (lf 8121032761) (lf 909818389160312864) (lf 8121032761) (lf 8121032761)) (lf 954875280248963148))) (node (node (node (lf 1695903) (lf 1008889885857742872) (lf 1695903) (lf 1695903)) (node (lf 66524279136281) (lf 1053944574500208698) (lf 66524279136281) (lf 66524279136281)) (node (lf 123710025195735) (lf 6051225687487578062860) (lf 123710025195735) (lf 123710025195735)) (node (lf 3490125) (lf 8781541992974418231352) (lf 3490125) (lf 3490125))) (node (node (lf 10330428900450345598984) (lf 918820090991411228) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 14161584323) (lf 8486529206778466173004) (lf 14161584323) (lf 14161584323)) (node (lf 135805726941351) (lf 7010456383720266088468) (lf 135805726941351) (lf 135805726941351)) (lf 702645114081869848)) (node (node (lf 12013887651) (lf 8486421102795223040044) (lf 12013887651) (lf 12013887651)) (node (lf 8634058124478226456714) (lf 5534653800828964536328) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16040960233) (lf 765694403246637078) (lf 16040960233) (lf 16040960233)) (lf 1008905281637974068)) (node (node (lf 1062952877763674276) (lf 8265123228703135580212) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14832804037) (lf 6789149491433807593480) (lf 14832804037) (lf 14832804037)) (node (lf 16510730430) (lf 936849882931986464) (lf 16510730430) (lf 16510730430)) (lf 1035944471588290644)))) (node (node (node (node (lf 1335443) (lf 1117015861950873696) (lf 1335443) (lf 1335443)) (node (lf 12550840499) (lf 8633913996089433210934) (lf 12550840499) (lf 12550840499)) (node (lf 14430150809) (lf 7305739390291907379208) (lf 14430150809) (lf 14430150809)) (node (lf 3473693) (lf 909817289648767012) (lf 3473693) (lf 3473693))) (node (node (lf 14161240211) (lf 9150566928849641881624) (lf 14161240211) (lf 14161240211)) (node (lf 105016045559979) (lf 963882476215304264) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101321425) (lf 7453223273088327909388) (lf 15101321425) (lf 15101321425)) (lf 3440993)) (node (node (lf 6862900449933387776138) (lf 8486484144393913319452) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1026937276964839618) (lf 8486529212276024311894) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16712016101) (lf 7305649324896429572116) (lf 16712016101) (lf 16712016101)) (lf 1035911486239457304)) (node (node (lf 12416508069) (lf 9150611975841031946284) (lf 12416508069) (lf 12416508069)) (node (lf 130306155323533) (lf 7010429355525432049672) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023651) (lf 765696601867157530) (lf 2023651) (lf 2023651)) (lf 102263910105146))) (node (node (node (lf 1237127) (lf 6715389545532692463640) (lf 1237127) (lf 1237127)) (node (lf 103916265447573) (lf 8265096208204882935862) (lf 103916265447573) (lf 103916265447573)) (node (lf 50033349713947) (lf 8781541966586139164680) (lf 50033349713947) (lf 50033349713947)) (node (lf 3424565) (lf 7453313361573549899818) (lf 3424565) (lf 3424565))) (node (node (lf 7822122132367603810436) (lf 8633850931400998748188) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1548461) (lf 1026938369496236104) (lf 1548461) (lf 1548461)) (node (lf 57731139264581) (lf 7674674273965792755724) (lf 57731139264581) (lf 57731139264581)) (lf 3441003)) (node (node (lf 103914386137229) (lf 8633886968994110799916) (lf 103914386137229) (lf 103914386137229)) (node (lf 44535120453701) (lf 9150621011627589025888) (lf 44535120453701) (lf 44535120453701)) (node (lf 1062978719843958954) (lf 7453313349478921994260) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 1026906486276390940)) (node (node (lf 1400875) (lf 8412553066105004310580) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 7674521149379438624776) (lf 1712209) (lf 1712209)) (node (lf 7986798647) (lf 1044919782925008922) (lf 7986798647) (lf 7986798647)) (lf 119855827861576))) (node (node (node (lf 774704907278172292) (lf 8264961083723387158552) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 105015777091735) (lf 8634103147273783115830) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832853197) (lf 8781316788803793485836) (lf 14832853197) (lf 14832853197)) (node (lf 3547567) (lf 936857579513495600) (lf 3547567) (lf 3547567))) (node (node (lf 18143619768341) (lf 7896026204447548293148) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819325087) (lf 1053968763756265544) (lf 12819325087) (lf 12819325087)) (node (lf 61029942616135) (lf 7231799298206673846292) (lf 61029942616135) (lf 61029942616135)) (lf 3375481)) (node (node (lf 53328528777241) (lf 954857684640268332) (lf 53328528777241) (lf 53328528777241)) (node (lf 58829979623499) (lf 1103472078591655956) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040943823) (lf 6272586621870053474326) (lf 16040943823) (lf 16040943823)) (lf 1026915282100977708)) (node (node (lf 26941055131661) (lf 8486421107193269551156) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916691) (lf 999873890375434248) (lf 14295916691) (lf 14295916691)) (node (lf 1121531563521933496) (lf 909820588183601184) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 1008918475777507404))) (node (node (node (lf 270349) (lf 1116976278525247512) (lf 270349) (lf 270349)) (node (lf 1515703) (lf 9150503897146556252218) (lf 1515703) (lf 1515703)) (node (lf 15101321431) (lf 6789095450437302304780) (lf 15101321431) (lf 15101321431)) (node (lf 3473749) (lf 7674737355146901635140) (lf 3473749) (lf 3473749))) (node (node (lf 10268893333) (lf 1008892084880998428) (lf 10268893333) (lf 10268893333)) (node (lf 15235342531) (lf 9150639015030982262860) (lf 15235342531) (lf 15235342531)) (node (lf 9076843046387410583718) (lf 8559982885914686996500) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 810731505138958360)) (node (node (lf 10773132750418740527108) (lf 8043735273822407524396) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 44535388921925) (lf 6124949611188743929864) (lf 44535388921925) (lf 44535388921925)) (node (lf 130857723298000) (lf 1044917583901753366) (lf 130857723298000) (lf 130857723298000)) (lf 1035926879670681652)) (node (node (lf 1062952877763625100) (lf 9150566944242804670516) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1761367) (lf 7674593206973476683784) (lf 1761367) (lf 1761367)) (node (lf 991329) (lf 1044939574134423584) (lf 991329) (lf 991329)) (lf 981902375839809622))))) (node (node (node (node (node (lf 1138821) (lf 1117010364661170262) (lf 1138821) (lf 1138821)) (node (lf 16040452263) (lf 8486529193584326639668) (lf 16040452263) (lf 16040452263)) (node (lf 12618104422856248573974) (lf 7305676339897124077576) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3416479) (lf 909835981346619424) (lf 3416479) (lf 3416479))) (node (node (lf 401441) (lf 9150503878454858579992) (lf 401441) (lf 401441)) (node (lf 12416622745) (lf 8265123232001670463546) (lf 12416622745) (lf 12416622745)) (node (lf 14967070927) (lf 738667307118886924) (lf 14967070927) (lf 14967070927)) (node (lf 3424599) (lf 8560199086184591867974) (lf 3424599) (lf 3424599))) (node (node (lf 10268876937) (lf 8265060165114212745244) (lf 10268876937) (lf 10268876937)) (node (lf 46734412161093) (lf 8486511196778003169364) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731273498697) (lf 81367081943060) (lf 57731273498697) (lf 57731273498697)) (lf 918817895927611416)) (node (node (lf 11611185285) (lf 9150539918246993887276) (lf 11611185285) (lf 11611185285)) (node (lf 1495239061920104460) (lf 7305541231908302716936) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 974947) (lf 8560117995003019984918) (lf 974947) (lf 974947)) (lf 837769595577647158))) (node (node (node (lf 9463472261) (lf 1117018061242564708) (lf 9463472261) (lf 9463472261)) (node (lf 12550824083) (lf 981884780365283382) (lf 12550824083) (lf 12550824083)) (node (lf 15101239449) (lf 8781478916191355863048) (lf 15101239449) (lf 15101239449)) (node (lf 3260711) (lf 7231889380094826070054) (lf 3260711) (lf 3260711))) (node (node (lf 46732801187861) (lf 8486529178191163850776) (lf 46732801187861) (lf 46732801187861)) (node (lf 102816351084699) (lf 1053954470104891464) (lf 102816351084699) (lf 102816351084699)) (node (lf 7181475939) (lf 8560036924712169029644) (lf 7181475939) (lf 7181475939)) (lf 3457381)) (node (node (lf 1286173) (lf 8486529180390187106332) (lf 1286173) (lf 1286173)) (node (lf 1026937276964839556) (lf 8412724223781565628506) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 61030076604459) (lf 8781397857995132813332) (lf 61030076604459) (lf 61030076604459)) (lf 774704907143184412)) (node (node (lf 15637733513) (lf 7527091336166825705524) (lf 15637733513) (lf 15637733513)) (node (lf 8707854109071898083468) (lf 8191020976244990836744) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1728691) (lf 909811792090497050) (lf 1728691) (lf 1728691)) (lf 1008908580172857402))) (node (node (node (lf 4899151881) (lf 8633850929201975492632) (lf 4899151881) (lf 4899151881)) (node (lf 1499191) (lf 8412679167994082541622) (lf 1499191) (lf 1499191)) (node (lf 121510733373595) (lf 5682263784414951669772) (lf 121510733373595) (lf 121510733373595)) (node (lf 3408183) (lf 8781532978078582079530) (lf 3408183) (lf 3408183))) (node (node (lf 1237015) (lf 7822230220953321111580) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 1026940568519524424) (lf 1564735) (lf 1564735)) (node (lf 1603336999258325028) (lf 8560172032700990390284) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3285391)) (node (node (lf 990895282651873420) (lf 7822239236948668891180) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 57729259986953) (lf 9150639029324633423974) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726061) (lf 7674728321559367811092) (lf 15906726061) (lf 15906726061)) (lf 819749699509993516)) (node (node (lf 129204361732267) (lf 954862082686779444) (lf 129204361732267) (lf 129204361732267)) (node (lf 15101206735) (lf 6789095448238279049224) (lf 15101206735) (lf 15101206735)) (node (lf 16712130743) (lf 7674728324857902694426) (lf 16712130743) (lf 16712130743)) (lf 125353654517832))) (node (node (node (lf 1302667) (lf 837753098406936600) (lf 1302667) (lf 1302667)) (node (lf 135802505322647) (lf 918836583665827898) (lf 135802505322647) (lf 135802505322647)) (node (lf 14832804045) (lf 675616913140924428) (lf 14832804045) (lf 14832804045)) (node (lf 3457353) (lf 7674728341350577111096) (lf 3457353) (lf 3457353))) (node (node (lf 31337759301641) (lf 9150404801462079504412) (lf 31337759301641) (lf 31337759301641)) (node (lf 1556668) (lf 8486466156383682871372) (lf 1556668) (lf 1556668)) (node (lf 61029808136231) (lf 8559964871516177481748) (lf 61029808136231) (lf 61029808136231)) (lf 3506553)) (node (node (lf 11208532131) (lf 1035922479140896812) (lf 11208532131) (lf 11208532131)) (node (lf 120410282221763) (lf 1103509461987557396) (lf 120410282221763) (lf 120410282221763)) (node (lf 1958095) (lf 882787994900365334) (lf 1958095) (lf 1958095)) (lf 1116987274916986924)) (node (node (lf 1351104630041640972) (lf 8486457135990288580660) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8043744303020015894674) (lf 738665108900970504) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1941693) (lf 111055640854560) (lf 1941693) (lf 1941693)) (lf 1117004867103031372)))) (node (node (node (node (lf 1138823) (lf 1053962168901124186) (lf 1138823) (lf 1138823)) (node (lf 3959857203) (lf 9150620987438333214772) (lf 3959857203) (lf 3959857203)) (node (lf 14967038103) (lf 882780298319101960) (lf 14967038103) (lf 14967038103)) (node (lf 3293463) (lf 936859778536783904) (lf 3293463) (lf 3293463))) (node (node (lf 1812127763) (lf 9150539907251877609496) (lf 1812127763) (lf 1812127763)) (node (lf 2039993) (lf 8634085135074296856634) (lf 2039993) (lf 2039993)) (node (lf 8265145767599913156766) (lf 855760899175350284) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3391835) (lf 8560289160376162697290) (lf 3391835) (lf 3391835))) (node (node (lf 1269787) (lf 8412670146501176623132) (lf 1269787) (lf 1269787)) (node (lf 55530505150469) (lf 9150611997831264501844) (lf 55530505150469) (lf 55530505150469)) (node (lf 1621353597059760200) (lf 909808493555613716) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 963853892201398296)) (node (node (lf 125906229502117) (lf 8265123224305089069100) (lf 125906229502117) (lf 125906229502117)) (node (lf 121510062301387) (lf 5682263782215928414216) (lf 121510062301387) (lf 121510062301387)) (node (lf 811059) (lf 7453376400973216923670) (lf 811059) (lf 811059)) (lf 981884783653765174))) (node (node (node (lf 10000375941) (lf 6641530511643681980440) (lf 10000375941) (lf 10000375941)) (node (lf 31339638464533) (lf 1053942375476953142) (lf 31339638464533) (lf 31339638464533)) (node (lf 123159665344664) (lf 8191237149027105013768) (lf 123159665344664) (lf 123159665344664)) (node (lf 3244331) (lf 7674674288259443916838) (lf 3244331) (lf 3244331))) (node (node (lf 117108525670547) (lf 9150620972045170425880) (lf 117108525670547) (lf 117108525670547)) (node (lf 846779546229620890) (lf 1008922871206674504) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15369789635) (lf 7453250294686092181516) (lf 15369789635) (lf 15369789635)) (lf 3408231)) (node (node (lf 18143888187405) (lf 9150620974244193681436) (lf 18143888187405) (lf 18143888187405)) (node (lf 1468229558448218178) (lf 9150612001129799385178) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 1630361895557480490) (lf 828743699055116308) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 85770967253020)) (node (node (lf 15637880969) (lf 8412535051706494795828) (lf 15637880969) (lf 15637880969)) (node (lf 16040730831) (lf 6124994647185017716744) (lf 16040730831) (lf 16040730831)) (node (lf 2007253) (lf 6272640667264605274138) (lf 2007253) (lf 2007253)) (lf 1053944576715079738))) (node (node (node (lf 1400971) (lf 8264952076524132401176) (lf 1400971) (lf 1400971)) (node (lf 34638307581975) (lf 8265123229802647207990) (lf 34638307581975) (lf 34638307581975)) (node (lf 999920078253867210) (lf 6272559594774731063308) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3440955) (lf 891813885987192880) (lf 3440955) (lf 3440955))) (node (node (lf 118208171548823) (lf 8486313007608072929308) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819325087) (lf 1026943867054456904) (lf 12819325087) (lf 12819325087)) (node (lf 9003074085041039229124) (lf 8560226075896518934540) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3359091)) (node (node (lf 12819095707) (lf 8486322023603420708908) (lf 12819095707) (lf 12819095707)) (node (lf 57729796874249) (lf 1103473177297993736) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676941) (lf 8191246162823429537812) (lf 15906676941) (lf 15906676941)) (lf 954857688062918700)) (node (node (lf 6862972516324592599178) (lf 1026919677798449204) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5839167571) (lf 765686706262507528) (lf 5839167571) (lf 5839167571)) (node (lf 16577781975) (lf 90163174998048) (lf 16577781975) (lf 16577781975)) (lf 128652189450312))) (node (node (node (lf 1433735) (lf 918817891968155672) (lf 1433735) (lf 1433735)) (node (lf 1515577) (lf 1008908577555415098) (lf 1515577) (lf 1515577)) (node (lf 53332690034775) (lf 7674521151578461880332) (lf 53332690034775) (lf 53332690034775)) (node (lf 3391821) (lf 7674737348549831868472) (lf 3391821) (lf 3391821))) (node (node (lf 31338296188937) (lf 8486340029205837201436) (lf 31338296188937) (lf 31338296188937)) (node (lf 5033746499) (lf 8412724216084984234060) (lf 5033746499) (lf 5033746499)) (node (lf 131407277777095) (lf 6272586620770541846548) (lf 131407277777095) (lf 131407277777095)) (lf 3416479)) (node (node (lf 11476983971) (lf 8043699245025388494892) (lf 11476983971) (lf 11476983971)) (node (lf 129207314800843) (lf 1103496271203270726) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943791) (lf 1044917583901622294) (lf 16040943791) (lf 16040943791)) (lf 954862086377865268)) (node (node (lf 103915460010125) (lf 8486466143189543338036) (lf 103915460010125) (lf 103915460010125)) (node (lf 1531270608053633044) (lf 8560027915313891016712) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16577847487) (lf 882806686598234144) (lf 16577847487) (lf 16577847487)) (lf 1008922873824018516)))) (node (node (node (node (lf 1204363) (lf 1035951068658057312) (lf 1204363) (lf 1204363)) (node (lf 3959840803) (lf 8264979114614571089974) (lf 3959840803) (lf 3959840803)) (node (lf 9076798001593970114710) (lf 1044909887320358920) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3490073) (lf 6789167521225479897124) (lf 3490073) (lf 3490073))) (node (node (lf 12013723795) (lf 9150548914451132366872) (lf 12013723795) (lf 12013723795)) (node (lf 1414164371814629418) (lf 9150620990736868098106) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1585320401457250336) (lf 999876089398689804) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3244383)) (node (node (lf 120409073885339) (lf 8265105201110486532124) (lf 120409073885339) (lf 120409073885339)) (node (lf 117111747289221) (lf 9150566962934502342742) (lf 117111747289221) (lf 117111747289221)) (node (lf 16712016103) (lf 1071938082556870676) (lf 16712016103) (lf 16712016103)) (lf 1008889888743620632)) (node (node (lf 161635054706722) (lf 8634085127377715462188) (lf 161635054706722) (lf 161635054706722)) (node (lf 121510062301381) (lf 6272559592575707807752) (lf 121510062301381) (lf 121510062301381)) (node (lf 2007267) (lf 8560199059796312801302) (lf 2007267) (lf 2007267)) (lf 1053942377691824182))) (node (node (node (lf 13221666949) (lf 8412417942723020161048) (lf 13221666949) (lf 13221666949)) (node (lf 1387137825643986964) (lf 8486421108292781178934) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 136354475966616) (lf 7674737322161552801800) (lf 136354475966616) (lf 136354475966616)) (node (lf 3522861) (lf 909820588183650346) (lf 3522861) (lf 3522861))) (node (node (lf 117108525670533) (lf 8264916049926136627228) (lf 117108525670533) (lf 117108525670533)) (node (lf 12685107373) (lf 1117009263874179144) (lf 12685107373) (lf 12685107373)) (node (lf 15772442787) (lf 7231952416195958210572) (lf 15772442787) (lf 15772442787)) (lf 3309929)) (node (node (lf 1279039888305586188) (lf 8264952087519248678956) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1035945575395639430) (lf 8634103170363527299168) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1071986469458690250) (lf 1071938082557001748) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 963856091493089308)) (node (node (lf 1044936279761125512) (lf 837768491569725492) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 14966972615) (lf 7231799291609604079624) (lf 14966972615) (lf 14966972615)) (node (lf 8121147479) (lf 7674611231267590848538) (lf 8121147479) (lf 8121147479)) (lf 116557292929096))) (node (node (node (lf 42333143932933) (lf 9150395792063801491480) (lf 42333143932933) (lf 42333143932933)) (node (lf 93696104703966975552176150) (lf 8486511180285328752694) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 999919527894007962) (lf 7305577262904345001996) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211583) (lf 909831583300042800) (lf 3211583) (lf 3211583))) (node (node (lf 7896026205551489900678) (lf 819740898920677404) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1564831) (lf 1035953265466703944) (lf 1564831) (lf 1564831)) (node (lf 9003074085041038983332) (lf 6272568606372032331796) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3506547)) (node (node (lf 14966841503) (lf 8264979109117012951084) (lf 14966841503) (lf 14966841503)) (node (lf 1663051) (lf 1103503963624030216) (lf 1663051) (lf 1663051)) (node (lf 201218077835366) (lf 8560289130689348747284) (lf 201218077835366) (lf 201218077835366)) (lf 981879286095626284)) (node (node (lf 8633913991695749628042) (lf 7896125296833490157620) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14430150867) (lf 891787497707929608) (lf 14430150867) (lf 14430150867)) (node (lf 1693419988264484920) (lf 1044926379994693664) (lf 1693419988264484920) (lf 1693419988264484920)) (lf 954875280517398604))) (node (node (node (lf 1695919) (lf 1026904284635660312) (lf 1695919) (lf 1695919)) (node (lf 66524279119897) (lf 1116994970222919738) (lf 66524279119897) (lf 66524279119897)) (node (lf 123710025195727) (lf 6125012663782550487052) (lf 123710025195727) (lf 123710025195727)) (node (lf 3375445) (lf 7674755362948341383224) (lf 3375445) (lf 3375445))) (node (node (lf 10330428900450345582600) (lf 954848888547246108) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 15235326147) (lf 9150611993433217990732) (lf 15235326147) (lf 15235326147)) (node (lf 9076870068535266394310) (lf 7305604288900155785236) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 774702707851493400)) (node (node (lf 15235113123) (lf 8633995055385167888428) (lf 15235113123) (lf 15235113123)) (node (lf 8634058123378647646346) (lf 5682227753418909384712) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040960209) (lf 6789167513528898502678) (lf 16040960209) (lf 16040960209)) (lf 1008905281906409524)) (node (node (lf 1062944631225090188) (lf 8412697181293080428596) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14832803989) (lf 7231871349203642138632) (lf 14832803989) (lf 14832803989)) (node (lf 16510599358) (lf 999900278654697504) (lf 16510599358) (lf 16510599358)) (lf 1053958870366240852)))) (node (node (node (node (lf 1597587) (lf 1117015862219309152) (lf 1597587) (lf 1597587)) (node (lf 12148170915) (lf 9150422830154240180278) (lf 12148170915) (lf 12148170915)) (node (lf 16711950551) (lf 7453313342881852227592) (lf 16711950551) (lf 16711950551)) (node (lf 3490077) (lf 1044925280483147812) (lf 3490077) (lf 3490077))) (node (node (lf 1220629) (lf 8412724187497681911832) (lf 1220629) (lf 1220629)) (node (lf 105016045559963) (lf 981896874993221704) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101305041) (lf 8560027917512914272268) (lf 15101305041) (lf 15101305041)) (lf 3514795)) (node (node (lf 8043492070650799079562) (lf 9150566931048665137180) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 954875284410613892) (lf 9150611998930776129622) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1908965) (lf 6272640663966070390804) (lf 1908965) (lf 1908965)) (lf 1035911486507892760)) (node (node (lf 11208532105) (lf 8634112148975479734316) (lf 11208532105) (lf 11208532105)) (node (lf 130305886822541) (lf 7231790284410349322248) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023635) (lf 84665616826394) (lf 2023635) (lf 2023635)) (lf 918836587893719098))) (node (node (node (lf 1368199) (lf 774702703623634968) (lf 1368199) (lf 1368199)) (node (lf 101716973625493) (lf 8486457137089800208438) (lf 101716973625493) (lf 101716973625493)) (node (lf 1558297154224275530) (lf 8191291192222633558024) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3473717) (lf 8560118005998136262698) (lf 3473717) (lf 3473717))) (node (node (lf 7822230220957885309074) (lf 9150359765465805717532) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1548445) (lf 1035945568885194824) (lf 1548445) (lf 1548445)) (node (lf 57731139018789) (lf 8560117989505461846028) (lf 57731139018789) (lf 57731139018789)) (lf 3457387)) (node (node (lf 121506572181645) (lf 9150395803058917769260) (lf 121506572181645) (lf 121506572181645)) (node (lf 57729259987013) (lf 9150639026026098540640) (lf 57729259987013) (lf 57729259987013)) (node (lf 1071985919098699946) (lf 7674674278363839266836) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 1035913685262712860)) (node (node (lf 58827831877675) (lf 8486340042399976734772) (lf 58827831877675) (lf 58827831877675)) (node (lf 53331750395977) (lf 8191029983444245594120) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986667575) (lf 7231952423892539605018) (lf 7986667575) (lf 7986667575)) (lf 119856096297032))) (node (node (node (lf 918820095354028164) (lf 8412535036313332006936) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 105015642841255) (lf 9150611981338590085174) (lf 105015642841255) (lf 105015642841255)) (node (lf 14832853149) (lf 5682272791614206427148) (lf 14832853149) (lf 14832853149)) (node (lf 3162439) (lf 1044946171204288560) (lf 3162439) (lf 3162439))) (node (node (lf 13745439023113) (lf 8264961085922410414108) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819292319) (lf 1117019159478976584) (lf 12819292319) (lf 12819292319)) (node (lf 61029942616103) (lf 7305586274501646270484) (lf 61029942616103) (lf 61029942616103)) (lf 3408249)) (node (node (lf 6509830173) (lf 963864884029227052) (lf 6509830173) (lf 6509830173)) (node (lf 1486246156249423938) (lf 134700106907668) (lf 1486246156249423938) (lf 1486246156249423938)) (node (lf 16040943791) (lf 6789095455934860443670) (lf 16040943791) (lf 16040943791)) (lf 1026915282369413164)) (node (node (lf 24741897609229) (lf 8633995059783214399540) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698602707) (lf 1044909887320227848) (lf 14698602707) (lf 14698602707)) (node (lf 2007277) (lf 101158828245024) (lf 2007277) (lf 2007277)) (lf 1008918476045942860))) (node (node (node (lf 401421) (lf 7896125281440327368728) (lf 401421) (lf 401421)) (node (lf 12416639129) (lf 8265096210403906191418) (lf 12416639129) (lf 12416639129)) (node (lf 15101321423) (lf 7010456379322219577356) (lf 15101321423) (lf 15101321423)) (node (lf 3490133) (lf 8560181070686570725444) (lf 3490133) (lf 3490133))) (node (node (lf 101715094462601) (lf 1026906483658915868) (lf 101715094462601) (lf 101715094462601)) (node (lf 14161633475) (lf 8265105231896812109908) (lf 14161633475) (lf 14161633475)) (node (lf 9076870068535266164902) (lf 8781343814799604269076) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 819738704125280280)) (node (node (lf 11611185315) (lf 8265096202707324796972) (lf 11611185315) (lf 11611185315)) (node (lf 44535388921869) (lf 6272523563778688778248) (lf 44535388921869) (lf 44535388921869)) (node (lf 15973843176) (lf 7231952421693516349462) (lf 15973843176) (lf 15973843176)) (lf 1053941277911760948)) (node (node (lf 11745452199) (lf 8412724202890844700724) (lf 11745452199) (lf 11745452199)) (node (lf 52232641372183) (lf 8560036922513145774088) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227907) (lf 891820483057057824) (lf 3227907) (lf 3227907)) (lf 1008923973335646294))))) (node (node (node (node (node (lf 1204357) (lf 1008926172358901850) (lf 1204357) (lf 1204357)) (node (lf 16040583343) (lf 8634103146174271488052) (lf 16040583343) (lf 16040583343)) (node (lf 14430134471) (lf 7453250292487068925960) (lf 14430134471) (lf 14430134471)) (node (lf 3514795) (lf 936857579513495584) (lf 3514795) (lf 3514795))) (node (node (lf 663585) (lf 8265096191712208519192) (lf 663585) (lf 663585)) (node (lf 16711622837) (lf 9150566947541339553850) (lf 16711622837) (lf 16711622837)) (node (lf 14967070879) (lf 765688905285763084) (lf 14967070879) (lf 14967070879)) (node (lf 3473751) (lf 8191291226307494019142) (lf 3473751) (lf 3473751))) (node (node (lf 12416393365) (lf 8486421093999130017820) (lf 12416393365) (lf 12416393365)) (node (lf 55530505183301) (lf 8634085149367948017748) (lf 55530505183301) (lf 55530505183301)) (node (lf 66527500755017) (lf 828743699054985236) (lf 66527500755017) (lf 66527500755017)) (lf 918817896196046872)) (node (node (lf 15369347237) (lf 8265105209906579554348) (lf 15369347237) (lf 15369347237)) (node (lf 1495237412451287052) (lf 7453115184498247565320) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 974931) (lf 7305793441184017317910) (lf 974931) (lf 974931)) (lf 100064618414134))) (node (node (node (lf 10000343173) (lf 1117019160485757030) (lf 10000343173) (lf 10000343173)) (node (lf 6863008549520194945170) (lf 1008906378532159542) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16711852185) (lf 7305793433487435923464) (lf 16711852185) (lf 16711852185)) (node (lf 3309863) (lf 7305676356389798494246) (lf 3309863) (lf 3309863))) (node (node (lf 99516071190675) (lf 8634103130781108699160) (lf 99516071190675) (lf 99516071190675)) (node (lf 855787295844221098) (lf 1117004865827602504) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 7181492323) (lf 6789167508031340363788) (lf 7181492323) (lf 7181492323)) (lf 3506533)) (node (node (lf 18143888236565) (lf 8634103132980131954716) (lf 18143888236565) (lf 18143888236565)) (node (lf 1630279) (lf 8486511200076538052698) (lf 1630279) (lf 1630279)) (node (lf 1630363545429098570) (lf 765693303735009300) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 810733704162213916)) (node (node (lf 12416491657) (lf 7822239241346715402292) (lf 12416491657) (lf 12416491657)) (node (lf 14027448523) (lf 8559955857719852957704) (lf 14027448523) (lf 14027448523)) (node (lf 1108019663920054450) (lf 1044919782924877850) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 1008908580441292858))) (node (node (node (lf 83572078723204) (lf 9150359763266782461976) (lf 83572078723204) (lf 83572078723204)) (node (lf 34638441930791) (lf 8486466144289054965814) (lf 34638441930791) (lf 34638441930791)) (node (lf 122610245066955) (lf 666609712812425228) (lf 122610245066955) (lf 122610245066955)) (node (lf 3424567) (lf 8560181056392919564330) (lf 3424567) (lf 3424567))) (node (node (lf 47832447000599) (lf 7896017197248293535772) (lf 47832447000599) (lf 47832447000599)) (node (lf 174826577150006) (lf 1035947767908483144) (lf 174826577150006) (lf 174826577150006)) (node (lf 1603338648727093284) (lf 8560181039900245147660) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3309935)) (node (node (lf 8117414155484147122316) (lf 7896026213243641315372) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 57729796874309) (lf 1103463281693196296) (lf 57729796874309) (lf 57729796874309)) (node (lf 1941733) (lf 8191237155624174780436) (lf 1941733) (lf 1941733)) (lf 837764098019508268)) (node (node (lf 102815948431523) (lf 963869282075738164) (lf 102815948431523) (lf 102815948431523)) (node (lf 15101206733) (lf 8559982879317617229832) (lf 15101206733) (lf 15101206733)) (node (lf 2023655) (lf 8560172040397571784730) (lf 2023655) (lf 2023655)) (lf 126452897726536))) (node (node (node (lf 1433739) (lf 8264979098121896673304) (lf 1433739) (lf 1433739)) (node (lf 7010591510958326464662) (lf 954865381221662778) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832803997) (lf 6789077436038792790028) (lf 14832803997) (lf 14832803997)) (node (lf 3490121) (lf 8560172056890246201400) (lf 3490121) (lf 3490121))) (node (node (lf 18143619751945) (lf 837755297430192156) (lf 18143619751945) (lf 18143619751945)) (node (lf 1556664) (lf 9150548943038434689100) (lf 1556664) (lf 1556664)) (node (lf 108203214782563847118798918) (lf 693635708623208468) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3539321)) (node (node (lf 11476967587) (lf 1053936877918814252) (lf 11476967587) (lf 11476967587)) (node (lf 129206375243971) (lf 16442064928) (lf 129206375243971) (lf 129206375243971)) (node (lf 1958063) (lf 891795194289324054) (lf 1958063) (lf 1958063)) (lf 837768496066019380)) (node (node (lf 103915460059301) (lf 8634031088580233429044) (lf 103915460059301) (lf 103915460059301)) (node (lf 46734814781461) (lf 7231862342004387381256) (lf 46734814781461) (lf 46734814781461)) (node (lf 1810621) (lf 114354578391072) (lf 1810621) (lf 1810621)) (lf 963886877550231636)))) (node (node (node (node (lf 1204359) (lf 1117012563684425818) (lf 1204359) (lf 1204359)) (node (lf 3557187619) (lf 9150639001836842729524) (lf 3557187619) (lf 3557187619)) (node (lf 16577650887) (lf 891787497708060680) (lf 16577650887) (lf 16577650887)) (node (lf 3326231) (lf 1044946171204288544) (lf 3326231) (lf 3326231))) (node (node (lf 10134659219) (lf 8043744270026546003992) (lf 10134659219) (lf 10134659219)) (node (lf 16711622809) (lf 9150593969139103825978) (lf 16711622809) (lf 16711622809)) (node (lf 1843297) (lf 882782497342226444) (lf 1843297) (lf 1843297)) (lf 3440987)) (node (node (lf 50031738724379) (lf 8486457122796149047324) (lf 50031738724379) (lf 50031738724379)) (node (lf 125907840311491) (lf 9150621005030519259220) (lf 125907840311491) (lf 125907840311491)) (node (lf 15638257893) (lf 936830091722489876) (lf 15638257893) (lf 15638257893)) (lf 981868290710913048)) (node (node (lf 8412526040113556504708) (lf 9150566939844758159404) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912724082829) (lf 666607513789169672) (lf 114912724082829) (lf 114912724082829)) (node (lf 679987) (lf 7674737329858134196246) (lf 679987) (lf 679987)) (lf 1008906381149601846))) (node (node (node (lf 11074117765) (lf 6715317487938654404632) (lf 11074117765) (lf 11074117765)) (node (lf 1387139475112869924) (lf 1116992771199664182) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1117015867253227672) (lf 8560172030501967134728) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 3375405) (lf 7305793449980110340134) (lf 3375405) (lf 3375405))) (node (node (lf 117108525703317) (lf 9150638986443679940632) (lf 117108525703317) (lf 117108525703317)) (node (lf 855786745484361882) (lf 1026937269984591944) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15369789603) (lf 8560054939110678544396) (lf 15369789603) (lf 15369789603)) (lf 3424615)) (node (node (lf 1279039888305635348) (lf 9150638988642703196188) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1468229559387742274) (lf 9150621008329054142554) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 131407411962059) (lf 882786895388868628) (lf 131407411962059) (lf 131407411962059)) (lf 85771235688476)) (node (node (lf 101166211170440) (lf 8486322028001467220020) (lf 101166211170440) (lf 101166211170440)) (node (lf 13893198023) (lf 6272568599774962565128) (lf 13893198023) (lf 13893198023)) (node (lf 2007221) (lf 765696602269892634) (lf 2007221) (lf 2007221)) (lf 1116994971498381370))) (node (node (node (lf 1663115) (lf 8412526029114077249560) (lf 1663115) (lf 1663115)) (node (lf 93694038668630720082395158) (lf 8634058111277509328950) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 999920078253867162) (lf 666609713886167052) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3473723) (lf 909828284765110320) (lf 3473723) (lf 3473723))) (node (node (lf 6715326495144419672198) (lf 8633886960198017777692) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1564859) (lf 1035951066443415624) (lf 1564859) (lf 1564859)) (node (lf 9003074085041039229092) (lf 5682272796012252938260) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3391859)) (node (node (lf 14966579355) (lf 9150404810258172526636) (lf 14966579355) (lf 14966579355)) (node (lf 12101532530700077023300) (lf 134699301601288) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 15906676909) (lf 8560181044298291658772) (lf 15906676909) (lf 15906676909)) (lf 954857688331354156)) (node (node (lf 8633859947400709554314) (lf 1035926877187407924) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6107603027) (lf 74770012176392) (lf 6107603027) (lf 6107603027)) (node (lf 16577781943) (lf 855774093314916384) (lf 16577781943) (lf 16577781943)) (lf 136348502523976))) (node (node (node (lf 1695879) (lf 954846689523990552) (lf 1695879) (lf 1695879)) (node (lf 31339772813337) (lf 1026922976333332538) (lf 31339772813337) (lf 31339772813337)) (node (lf 1576312652513886294) (lf 8559964867118130970636) (lf 1576312652513886294) (lf 1576312652513886294)) (node (lf 3440973) (lf 8191246182614638837816) (lf 3440973) (lf 3440973))) (node (node (lf 10330428900450345598996) (lf 8633913981795782049820) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 13356277955) (lf 8486511192379956658252) (lf 13356277955) (lf 13356277955)) (node (lf 131407143526599) (lf 693635709696950292) (lf 131407143526599) (lf 131407143526599)) (lf 3383707)) (node (node (lf 12013854883) (lf 8265060173910305767468) (lf 12013854883) (lf 12013854883)) (node (lf 8043708269824413548682) (lf 1103503967784779846) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040911055) (lf 6272631657866327261206) (lf 16040911055) (lf 16040911055)) (lf 981883683873701940)) (node (node (lf 130303739076749) (lf 8634040095779488186420) (lf 130303739076749) (lf 130303739076749)) (node (lf 186922681532436) (lf 8781388844198808289288) (lf 186922681532436) (lf 186922681532436)) (node (lf 16040845503) (lf 891813885987192864) (lf 16040845503) (lf 16040845503)) (lf 1008922874092453972)))) (node (node (node (node (lf 1335435) (lf 1035951068926492768) (lf 1335435) (lf 1335435)) (node (lf 3959840787) (lf 8412553067204515938358) (lf 3959840787) (lf 3959840787)) (node (lf 15101255893) (lf 1071931485487235080) (lf 15101255893) (lf 15101255893)) (node (lf 3391773) (lf 7453250307880231714852) (lf 3391773) (lf 3391773))) (node (node (lf 14161207443) (lf 8412697165899917639704) (lf 14161207443) (lf 14161207443)) (node (lf 1414164371814629402) (lf 9150639005135377612858) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101321437) (lf 1044912086343483404) (lf 15101321437) (lf 15101321437)) (lf 3318163)) (node (node (lf 120409073901723) (lf 9150548916650155622428) (lf 120409073901723) (lf 120409073901723)) (node (lf 125907840311429) (lf 8412724221582542372950) (lf 125907840311429) (lf 125907840311429)) (node (lf 1908967) (lf 6272631656766815633428) (lf 1908967) (lf 1908967)) (lf 1026904286984699928)) (node (node (lf 15503646887) (lf 9150593961442522431532) (lf 15503646887) (lf 15503646887)) (node (lf 114912724033677) (lf 666607514862911496) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007251) (lf 738675003700281370) (lf 2007251) (lf 2007251)) (lf 1116992772475125814))) (node (node (node (lf 13221798021) (lf 8486204919017992585240) (lf 13221798021) (lf 13221798021)) (node (lf 1387139475112755220) (lf 8633995060882726027318) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1794139) (lf 8191246156226359771144) (lf 1794139) (lf 1794139)) (node (lf 3375413) (lf 1044928579018031146) (lf 3375413) (lf 3375413))) (node (node (lf 117110136348821) (lf 8412490002516081475612) (lf 117110136348821) (lf 117110136348821)) (node (lf 12685107357) (lf 981902372551442504) (lf 12685107357) (lf 12685107357)) (node (lf 8634112179769926238370) (lf 7305739392490930634764) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3359083)) (node (node (lf 86322065875085) (lf 8412526040109193527340) (lf 86322065875085) (lf 86322065875085)) (node (lf 1035945575865442438) (lf 9150612004428334268512) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1071986469458690218) (lf 7231952420594004721684) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 981870490002604060)) (node (node (lf 127555698213000) (lf 7527109350565335220276) (lf 127555698213000) (lf 127555698213000)) (node (lf 16040714439) (lf 7305586267904576503816) (lf 16040714439) (lf 16040714439)) (node (lf 8121147447) (lf 8560054946807259938842) (lf 8121147447) (lf 8121147447)) (lf 116557561364552))) (node (node (node (lf 42334217805837) (lf 819738699897421848) (lf 42334217805837) (lf 42334217805837)) (node (lf 93696104730989123407757334) (lf 8634085132875273601078) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101305051) (lf 7453151215494289850380) (lf 15101305051) (lf 15101305051)) (node (lf 3244351) (lf 891820483057057840) (lf 3244351) (lf 3244351))) (node (node (lf 7896026205551422750854) (lf 7527091322972686172188) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819325111) (lf 1053967664244621384) (lf 12819325111) (lf 12819325111)) (node (lf 1892455) (lf 675621311187435540) (lf 1892455) (lf 1892455)) (lf 3539315)) (node (node (lf 999903581552459926) (lf 9150422824656682041388) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 50032947060803) (lf 1103492968776024076) (lf 50032947060803) (lf 50032947060803)) (node (lf 16040943847) (lf 693636808134836246) (lf 16040943847) (lf 16040943847)) (lf 1008900883591462956)) (node (node (lf 1417261) (lf 8043699249423435006004) (lf 1417261) (lf 1417261)) (node (lf 14698586323) (lf 909801896485847048) (lf 14698586323) (lf 14698586323)) (node (lf 16712130745) (lf 93461709930528) (lf 16712130745) (lf 16712130745)) (lf 963882479503720524))) (node (node (node (lf 927837191354269830) (lf 1035911484024619032) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 12416639157) (lf 8265060181606887161914) (lf 12416639157) (lf 12416639157)) (node (lf 15101321435) (lf 6272586616372495335436) (lf 15101321435) (lf 15101321435)) (node (lf 3391829) (lf 8560199078488010473528) (lf 3391829) (lf 3391829))) (node (node (lf 84122774184073) (lf 963856087936204828) (lf 84122774184073) (lf 84122774184073)) (node (lf 13624729795) (lf 8634112166567665778764) (lf 13624729795) (lf 13624729795)) (node (lf 9076870068535266394278) (lf 7453178241490100633620) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 774702708119928856)) (node (node (lf 1351717) (lf 9150503889449974857772) (lf 1351717) (lf 1351717)) (node (lf 8634058124478159274122) (lf 630578716770140168) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040927441) (lf 7453250300183650320406) (lf 16040927441) (lf 16040927441)) (lf 1026919680415924276)) (node (node (lf 1062952877763674252) (lf 8486484157588052852788) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14295802005) (lf 7305658325498614562824) (lf 14295802005) (lf 14295802005)) (node (lf 15973728446) (lf 1044936275599491104) (lf 15973728446) (lf 15973728446)) (lf 1117009265149542484)))) (node (node (node (node (lf 1597603) (lf 1035953267681312868) (lf 1597603) (lf 1597603)) (node (lf 12148170899) (lf 918834384642572342) (lf 12148170899) (lf 12148170899)) (node (lf 15101255833) (lf 7674674271766769500168) (lf 15101255833) (lf 15101255833)) (node (lf 3522845) (lf 7305793448880598712356) (lf 3522845) (lf 3522845))) (node (node (lf 29139004497941) (lf 8486511163792654336024) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916399583387) (lf 1008918473160097864) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709958095056) (lf 6272640659568023879692) (lf 123709958095056) (lf 123709958095056)) (lf 3375461)) (node (node (lf 8043618172539944263818) (lf 8412724189696705167388) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1026932878448541828) (lf 8634112172065223917654) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16712016101) (lf 747678905225494548) (lf 16712016101) (lf 16712016101)) (lf 1053925885017407512)) (node (node (lf 15637733541) (lf 9150620983040286703660) (lf 15637733541) (lf 15637733541)) (node (lf 8707854109071898132676) (lf 7305577260705321746440) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2023603) (lf 828746997589868570) (lf 2023603) (lf 2023603)) (lf 954865384912748602))) (node (node (node (lf 1630343) (lf 8264916047727113371672) (lf 1630343) (lf 1630343)) (node (lf 9002857885867424759972) (lf 8634031089679745056822) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1558297154224275482) (lf 8560226073697495678984) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3506485) (lf 7305766430581369323562) (lf 3506485) (lf 3506485))) (node (node (lf 7822230218758660702340) (lf 6715425576528734748700) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12685058221) (lf 1053959967663112264) (lf 12685058221) (lf 12685058221)) (node (lf 1603338648727339076) (lf 8560145011103226118156) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3506539)) (node (node (lf 846763051944411276) (lf 6863008545114027376684) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 40136939708425) (lf 8634112179761805312100) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941739) (lf 8560117993903508357140) (lf 1941739) (lf 1941739)) (lf 1053928084040663068)) (node (node (lf 1342130966025822242) (lf 8633913994989921583156) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 6510223433) (lf 8559964864919107715080) (lf 6510223433) (lf 6510223433)) (node (lf 2040055) (lf 7305739400187512029210) (lf 2040055) (lf 2040055)) (lf 123154362794056))) (node (node (node (lf 918828891447050372) (lf 8486322012608304431128) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105015642841239) (lf 8634112154473037873206) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101305045) (lf 675616912067182604) (lf 15101305045) (lf 15101305045)) (node (lf 3293511) (lf 7674701319752812838968) (lf 3293511) (lf 3293511))) (node (node (lf 31337759301653) (lf 8412535038512355262492) (lf 31337759301653) (lf 31337759301653)) (node (lf 12819341497) (lf 1117021358502264904) (lf 12819341497) (lf 12819341497)) (node (lf 57731273252903) (lf 7453160227091591118868) (lf 57731273252903) (lf 57731273252903)) (lf 3424633)) (node (node (lf 2617548835) (lf 981879282807144492) (lf 2617548835) (lf 2617548835)) (node (lf 113813212455107) (lf 1103483073708097556) (lf 113813212455107) (lf 113813212455107)) (node (lf 1958119) (lf 765694402843901974) (lf 1958119) (lf 1958119)) (lf 1053936879865249836)) (node (node (lf 26941055082509) (lf 9150503893848021368884) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134419) (lf 1071931485487104008) (lf 14430134419) (lf 14430134419)) (node (lf 2007261) (lf 104457765781536) (lf 2007261) (lf 2007261)) (lf 1026932874287022156))) (node (node (node (lf 270345) (lf 8265060162915189489688) (lf 270345) (lf 270345)) (node (lf 16711622839) (lf 9150539925943575281722) (lf 16711622839) (lf 16711622839)) (node (lf 15101321375) (lf 7305604284502109274124) (lf 15101321375) (lf 15101321375)) (node (lf 3539285) (lf 8781541999571487998020) (lf 3539285) (lf 3539285))) (node (node (lf 10268893321) (lf 1035913683047874588) (lf 10268893321) (lf 10268893321)) (node (lf 15235375299) (lf 9150548947436481200212) (lf 15235375299) (lf 15235375299)) (node (lf 9076870067985174806694) (lf 738671705165398036) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 837753102903230488)) (node (node (lf 15369281699) (lf 8412670155297269645356) (lf 15369281699) (lf 15369281699)) (node (lf 42336231399437) (lf 630578717843881992) (lf 42336231399437) (lf 42336231399437)) (node (lf 15973843152) (lf 7305739397988488773654) (lf 15973843152) (lf 15973843152)) (lf 1053941278180196404)) (node (node (lf 12819226795) (lf 8486511179185817124916) (lf 12819226795) (lf 12819226795)) (node (lf 12618104422856248672326) (lf 765686706665242632) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3252619) (lf 936856480001851424) (lf 3252619) (lf 3252619)) (lf 1026938371845161046))))))
set_option maxRecDepth 524288 in
private def p29410 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1da066c1ab1c1e00e426b84df09ba381470883a9040e3ae40d3833700ee37c406686ec8047058c0ec81bf0c5a3cc40c982451bf237c430580231ad234340a880f703e937e60848c068ddf17242f841f5811e033a0f8c1f50bca07c2376c60b1ad11b860a88d690c16069c6f846d9857a050a305c24b1e5a182c7a346d789960c8236ac3ff0d131a2436946d1872e017a365c02d00b51b262a281f685eb0bd417985a68c4307bc6fc417b8b9211ec2f841618c8618da011c1d90046058411681bf02f6188431646c788ce09a615e8144805300a475c426784ce167c13446af804e3ae2351c6e10da11a7637086ae8d0b1b8434246478dc2191a309c6e10c2519b637086a28cb71bb433646178dda185a2fec6d90bf9188636c86208ca7196c32946418cb6190231ac65b0c69187e32d861e8d271a7434946898d3a1a2233ec69d0cf919ce34e86728ccf1a74333461d8d3a187235ec6cb0d791ac636586b08ce31b2c33846658d961992352c6cb0d49180e37786028d6f1bbc35b46ab8dde1aaa32cc6590d911a6632c86988d2f1a5c36346b58d2e1ad22c8c6d70b211b4e36a85908d9b1b4c2c846038d9a1642000c603000117f62fe80009e7707fc2ac82cf03a93b7e0268ede9db3013476c41e7809a079a75ac03f1d690dbe027836e80c70124031405f8092017a267c5ab099d0dc6027837086eb013c1ba4199807a06620eac04d03a9073602681cc839f01340e741d1809a0742753c04d1d4d074e02681d2866700fc19940cf8076033a06ac03b01a9035e01d80d680bb012402e405b8092016a030c04900c1034e01d80d281a300ec06844cd8b56133226ac5ab09a913462d584d089a716ac26943f98b5a0fe2120c5af0481090e2d78242847f16bc11f45db8b52176a74dc04b1d350476025811c8237012c08d41218096048219ac03f06690cde01f8336866300fc1984ec585ee3b1274bc03d1d2d37e60f685e8980f009475c4047808e37e2163cf5d010201f45c34047808e0b1c375cc1100fe379232ac081180d18ce25980208c57150c2f446238d9618ca163c047010202145eb41c1857607ca07ec54d0bd1011e31180fd1b7238ac0238141996201ec6f240479c6a058c14981c10c561bac32a80471c9e091c16340fd81fa188a09fc1410bce04fa07ec0fd1e753d8e7b18129024e315a7b1cc930256343279dc0851cab01f464940fd85ce011e012803b01fa011a311c6231bf339540428df88c47188c6dc8e2b1c6a35e41268f3a8c473d7c3118f529ec315441cf4f53810a376a311c623010a3692311c1630526070431686d90c4602147a98d689ebf02146e94f5d982201e46584339807e0ce279dc29302c6070479d862c9eb715642fb46578cae0b1a754c04d1d513d660158eb89eaf00e420f80469eab0eac03b46579e76195a7a9c24d1e593d460d482e09e9f1b3c3564373809e0dca1bbc04f06ed3d361d5857e9e970eec2bf46cf8dda1b3c2c84f4982ce07ea163c293058d198632c86609e4b3c9479c4f47811a03227a2c3d108da10fa325c6ed0c953d0e16286c28d1b1bb434646df8dc21b7a33bc6ed0ced3d0610682309e7f083414b4f3d840215f279dc6d90c463cb279cc20d045d3cde13682e89e6b09ec170425b8076054412d80ce8d8708343614f3382aa01da798c6d90c451b0e1178f1b052d192637786488bff188c2ff86c30aa93cbe2608ef98b223be434f46e98092009402d419582c60652197c2ed07fa0cba362c04f074e01da32ec19f0af91896374865c823f012c08f460b8c161b143124ef98dde1b3274ece9d1df21aea761c04d1e5d189e0278ec28c03180431346b98dda1ae2797c1ff03a13cb60b181929d9b062476641238096048a795c55f0be53c6e78d86489e5305bc0b885a69e4f043c0974f258dba18e637686389e4316bc7904f238b720ca41ff4f218432090278fc16b0041190e37786429e3b02bc0a14f1b8dde18da78cc3cf07d53c5e06382528da31b442c84f158c3219e637086789e2710fc302c68d0c0a1a0c2004f11851a1a2e2df86158b5214842ed46078c0e1852304c6090d1610f2787c5d90b013c3621f82971e171a4c34e86509e130fa421e8f078cea3c16377868a9e0717941724f01821e0a6277fc5ef05c93bf621f8efb8b221a3c77cc6e10da13bde33a86818dde1a0277ac49b0b053bce15482ab0446073a778c2311ddf18fc303867d07d53bb614682e89dd73b842d34ee984623b9e30c863b8dc218ea772c2b105c93b8e1e8843e9dc3006c00e84b69dbf05d410081ce9dbb16f406384009d5b16547564edb857a17a276cc1ff03993b5e1e683e89dab001c00e831c9da70aa41568ed1809a059c0ff81ce83cf059c0f381cc9d9f0b3c1544ebb85ee3aea766c5af05060ae411f4ecb856a0ab2764c2bb0bd13b1e034806f004105ae0b4816b0b4d3b1601f83af06613b0e1d883769d830ee403b4ebf88c20e8275ec46107493aee02783af06dd3ade02782f11d6d3ae601c80469d6f0e2c1d3836e9d6b0ea41984eb38aa2165c758c469058617a2757c5971d5b0af4755c4690bd13aa610081d09d4f05b40e64ea58dba1a8637686a09d47165c2a88ea188c217a274fc35b08853a7625285909d37026c08e4e9987b20f6c0104e9782da07f40cc4e9588da3a4e1e8843c9d230ef4747c329069d) (ReplayFast.packedGroup 6 0x14e029874105061e0c8098c791b5e1d92708ce11027d36be0278049009a012c6d58179104a1bb441581bd18ee077c6d74dab809201340258c731b52076c6d5501385061e0c3cb821304da013c002804d002e05dc79c86370c920a648088765031e06f4376882aa0230af47f8c049009a4042646c3d708a531e6024804d03e1014e029812500920054002804d00960a2c141872301721e0c04f8c4519de076c676405385161d94024804d03e21c8c3b282bb024a012400a8005009a012c0c181f701721e0c2a8809f0fca014c62244219b3209346678d57025a317207dc2830f0503de0328015019e0a2c7f880fb191a019400a80d7019e10843a09003101e043c809804b009a012463b804f000a0ba463c85e505760ae43b281d9037a31cc07b882aa0273fc46468065002a035c06784210f2e084c80980fb0e82400c407810f052e194430e807b025e4064052841b0fed4066032801501ae033c2108783202f0ae4174501588d617d26ccc04900963664675812d18e9404e162801500ca035c20684130be9401e15d9006a023152c0fb500f837a0a64294900d8d7a193a7ffc6a5097d32366468fff058a179c172500b809201340258c771b3604b46764fff81f6005403280cf01ae3ffc2fd841f0e7140262f385e3200f012402681f69fff3fc47ff8c8ca00b043c4064fff802a019406b90030bc6180402485e30bce01340fb801500ca035c027804b1ffe1e343a28795021e06f46d9835b0f1617ec23087909fff031410985b71ffe191479b8252a007013c025900187ba120422a4fff809e192c14b82950bf6043c7fd81bd10323d4c4064ffb809e1d547a987588c03013c02686009feb17ec40c4da18bf61d62684c18303f131f6024804b18a631f2646c01500ca033c06b841f01f63fe47f8801500ca033c0808c8d01ae104c20d841f081a0b9c16285f1021e15642af8ff5042616dc14b864d0bf61fbc40c8817079e129c3514c8d802a019406780d7083e3fdc7fd4c5398a634240958c8c98fb31f46d04ffd8092012c6cf8c7b025a33c27d1c5af1f453fee2fd88089ff317ec39c4ff7809e012c1ee845281f7005403280fb019d3fd62fd879082c316dc1098271046205841294ff3857a0b8a07dc049009603ec09f4ff1802a019406780d708421ebc20f8cf29fdf179c1744fed8ab215fa679c5fb0f4d31f6679812d18f9314e093812918a53fae018805e9fd305cc0ba85a69fcf017c161805c9fcb0dc41bb8fe388b63efa7f0c07d010a2dda7efc14d0546046a7eec3b7066d3f6e0b381cc9fb3129426247df9fb21ec418487de9fb30c2c18287c289df14f42a1836e84af0edc2f8424f849e162412b42fb88160bec2f884ef06653f5e01980be9fab01347e9c1ff00ed3f462a185369f9f052c04980d69f9b0ed419b4fbb875e3eea7e5c2a31db13f2620b831c9f8f0b2411082a69f8b128c2604fc3879a0faa797c4a31e5d3f0622f85e89f7f0f7422740c38122046a05ec0c3000e02f27decf1502653eee17b83329f7312fc33686ba864b151c2c1431b8636002c1924fb785e20c727dac59b099d3e1628d8f849f6719041174fb18d2219c41c34faf86d23d4a10dc21b05593eb633b86a1097e3eae2c583e89f530f5c1fc4fa7857206241214fa58cf20fa2179c5a1099e133401b82f306393e8e15c85e89f430ae41204f9f8626134a7cecf1b1e813e6e22d836908993e66347867907d53e5e05a83f89f2b12bc25680209f270f5c2264f91856a17a27c7c3c7093d3e362b3856500ed3e2e2b380769f13188c3274f87814a04ca14ec29d0bd13e1625584ce9f0719c43484f81841a0a627bfc6df0d753df67aa857e9ef712942964f798a363dde14685da9eeb152c7644f73879e110a7b8c45b08a53d3e7a784e89edf00c402e4f6d86e60ddc1788ebc9ed712c429a4f6988c605225c3c07b170d3d9e012805c9ecb052c049811a9ebf15441d1444988923a6a7aec5c90be53d4e1ee845708e61132376c5410dd9026e08d811f01361132319c4b50c653d1e25b85a69e6317942bd4f2d88ce17a2760c2fb05f2169a72ac461073d032612680c89c9f0bd418e4e2b87520cca708c0bf08ce0512707c6a30d1e10f2706c47d1bcb15942f84219843208fa208c2ef08223ad26dcc5c908f617d26bcc5430a7534ce2b585f09a1b14fc2f44c1189561332306c53f0c03156429c40c98116032430686011e591bae03a83c88c170b3403b45ff82aa34320c9c55b00ed03fe2a485e88047008c0c98e4f01fe17fc60880ed1bc917fe06c8e4f1bca03a43578d3281ff064c07f86ea832b17fc0ca40ff832637947158e351b72008c727860b1af201ec658802501fe3ae26fcc0071d71064e0c98f529be3063c6e8c51d036d35a6132825f0b4d34361038ec08ddb12ac29d46558a7e14ea0a0c2ef08160ed419840238caa050404280228dc3083414a40238caa008c03e8c808047008c6ed46559bf2195437546598af217a232acdf90326195209ec13d07320172316c2ef063918a600f831e83eb15341cf4193810a064a0dfc5e50b05064e0118da482c7006c0c740f78a7612ac25a818e8047020401140cd88ca17a2023c6030c6d008e72a802301b2301c5eb402380fa324c0448f5f008e01245eb8e0d007200940118dd1019a065431486590aaa384410383ad0dc2)) (q (ReplayFast.packedGroup 6 0x362228cc067002e066428c878b8b82176a210c015000a0b8c21082b90182109c05c451980ce005c28c81988e53014c345460182ba014c345879682bb014c0ae85fb1ab2180439487910f1633fc3c6478b821e0124026804b0e961e540de8c7700ae19543c5460181ee014c0ae85fb0faa3564300873908be3702300cc8d0b5a356463a860108ca35743a58c828c03356430085e898eb323429f8549190606f463a8db69907019c0248017009640143f18057190518062f282b9195218043a588188c03019c0248017009633bc30080571b7a320e6418c7a8c0318043f14ca9809a012c0de8c751952337c1388db119de40d266fccef0ed532a6404810f1b591f5607b805302ba17ec6ac804f002a0014026804b1b4238a43ea8cdf0e9620640de8dad021e20242298597195217a415c80c10eea02941388d289953012400c8005009a151c2a4881306461f7418580571951337e02980f7205a33bc3a58db719be40140de8c749b6f013402590351b6e1f8c0de8db09b6f09c480b876a99bf019c0248017009636da3eac0670092005c02587ef19de40b43ea87eb00ae043c66f4c8398ba174c0cc8517190533b6027804d0dda012400c800519d938a602980f71b821ce2676c54319d93706677902d0e621cdc6e0874b0e7d3706033804f009a005c0de835b1c7635dc2e9824b1c96357c7144da180a63fba6aec1bd00ce013400b804b18ea40d46d04c7580ce0124026801700ae35746534c5d98f631741258c749b7b18048024db780ae337e66f8c5d0ba6092c6418d5f18e936b6033804d002e012c0de8da19b62356c2e9824b1b6e36b46afc51703313576631824b193e06642e98517195d356615e82e89a071b4c678c67d07d131f633e86d298e7151c2f4474b8a7e18023a2c5570af905763a2805302ba1d2c13890170e851d2e63e87250bf631cc3a54c519a0e33c40948c508e9717ec3ac874b19be043c3aa8cff88ae40b266fc04f00920064002804b18f637041bf831d1b7931ce3ac865588c233ba0aec74500a603dc0ae8c8d0eaa012c37b827318fa1c940878d5d018e1d4c20b87250dee012c3ac815b1b3d05762128da080a703dc136828d00a6057463987a10e8a0a2c1418cff19be119c32a4cdf8e861bdc1098015000a0134025874f017e028c11886370c7e190c33e8f1719be0faa67fc2830e860a2c37b821304da340c3a78cff2025340e63e8655991a1d54141874305161bdc02587250caa027c0878ccf018e1d4c2fd84170eb133fe027804b07960f3c229875499df15248184ced86420e8a674c5ad0bd1337e1e787530bf63fea63ec6fb1b4110868058c7d0526108263cc6a50c7931ce0ae87a10e8d314e0c381f08f430aec7f8479f8416027c1184715841608c232ac015000a0a2c14180b882bb0a3402980f702ba19543c246fb857a0124025902a8cab16dc136804f002a0014026828b05061bfc3b3820b04a602e4395809f046218dc31f86810cfa17ec3d386550f3e32343d184170f42031c1e8840119aa337c21c8cee8cab013c1f58fc3079e1e847a987a282bb0a2c141815d04a70af463c415d802a0a2c002828301720a34029826d01ee013c026804b02ba1ca439386f30b6e084c37d8715037a0a4c39f86ed0e7605e479c86370c86094c12885fb018e064439c873500463d4c39b843b0c06128432a47158de6005400280b9009a1c546818cd501c2031c5ca87351eae3fe238ac6f3000a013438a8d5f01ba3ae45e6471581b6039c75c8bae8df7013c026804b0df61bb439f81bd1ab633b406d8d9a8df71c9c0eb8005002e012c0c7873b02f233a46cb80db1ab1057600a828b000a0a0c05c81d701ee013c024804d002e012c80581bd02ba33bc81c8c5d18e2036c38f86fb0dda063c38c817918e50576146805305160a0c0ae8015000a02e480581bd00920a4c0878c5305be33fc38a877099ff013c0258ff708a61144646903310060f2c23587f50f2a3bdc38f4715821e005400280b9201606f40eb804f0092013400b90050e221bb404f818f101605e467f81291891057600a80050172402c0de80f70bc605743008ff482bb005400280b9201601240258cef0e16117c81c8c5d18e2036c0ae8714a073076c0968d9c99df01240258c4503b633ba210c0490096108463e4d57825a355a7fad00508ae3fd281bc2c505c940d6398810f0fb140ce027804d0096114c22885a11dfe14f2818c04f00920f1c1d0502f894a1302816c04f009611dc228500b809a402c81681290256340a816d00b009201346268127190d4016802873ea057118c0a25029894a409e0de8528a0430d6c21e4f1784263c5a646c04f00961db622c8c8c8e1740843b686fb014a1c2a3b6c0a1013e1db2810c6f30e4e028c3994f178b7a031c78b8252a007333c621812919a13c5e66a8293199d03ee2de8f1680a709b43d7879700a640843a0810f101e409c22c87f701f6084c05282310c7e19f47e190031009409e3d7805320421d04087880f0f2e084c136804f00963fdc2288453100a11ac1e583d70fee3bdc39182850f06029411890258c7e408e33e8fc29def16f406380a108023bdc1f55021857a0a2c1418c78a03f151c2a4853f104a1f94415901d894a06f480dc35b0a5940661e7901381463bc2708c2311b5f190433f4c7980920054002804b1c21) (ReplayFast.packedGroup 6 0x36aa81cc3690a6940d62fd8720a067004c00185490a8e0c7a818c10707ee10d2734c5c71cd140b616f85e8a05701bc0098ffca03f01ac007811d1aea048a80bc51d0641404e2fd88268f031d8c3c0817910452f0e5ba8b8d971e2dc40948b8c96eb2dd45bb812b17852dd6096812716e940160bc84c69ffb152429f83709ff7364c0708e0a9fef16fc2ed4e73856e39ca7fac54709993f1e25184be9f730aec1744fb7807e3edc1a183491a853ede01f8039173e0cec5ce4fb38b8a09fe13f85da9f4f153c2f44f57808e08ba683c1f91f8933465cc80e317152e6e06d8bb28ef3003c00180bb058202fa075c0eb01da03840738cd881d703ac68380e519a103ae06e80eb1ac5195e01d8039171600f45c9806d00d6003c00882bb05620af416f81cd02362e6c5ca8b8d049a195a39ec7791c821cf2795c23b1e2f0af405c4efd80de15241e44ef7851a18525dec03b00722ef45ed80db17490a1e14380be9d5717142ed4e7388ba04540a14dfb849a37ea734c03f007a157c27e4e45856617a2720c2c11d5538a61678ee49c4b11742f44dc1a04a3d026dec0a31b4236de6d78f4084d700f401d82d7044209aa6dac03f007600e46bf8c1b01c237ba6d8c71b0e020ca43864dad851e1a2a6d5c03f007a36a625484fa8d1316e43448f2284cf00f401d82d104cd36860518fc29b330ad415446979d8e0cca334c3b7066515562e585f286bb0d742aa86970cd135d615b8eaa9abf0bfc2d34d5b89ca0656292819499e704e40614ced876614bc17f837099d31af43484cdf8d6e18da486c2b11f8d12ee31b86410c061b9c25d85d49113337c444883501462432444c09f014a222266fc84f119602844f1483b9076015c4174cdb8426043c77e4cd5856217a2641c55f0b8e17c2119c30907de19ec33f86a50c8213142c6823298eb0c24634c4a5097d161e2c385891de1310e231849e975f172c16885f490070f742268fbb08291fee1838509097d1fae1848fac87cf162c1f384c48fab17942f187ab828a050c016805e8f370da41d147918a0a128c25f83830f1b19cc3534785899e133401b8fb68ea719c41c4474f894a3ee42934735894a1a7c35b85268e670b0c2a8805903ed1ca601880628c0339a4612833f1ce5146625284c103f33ecc354418d809201342a7818d03f112460c181f088431e84011c421002e019c01181990f2205762f280f78abe15f2011c42100a6008c39487af0f0a1d1c0278049009a06c40bb80f70dda151c0c487ad0afa1d9c2a9820b04e208bc31e86bd0abe1eac25385290922141c3cd40f780a6008c39487af0f0a1d1c07b815c892332f40ed8e508843014c01187290f5e1e143a380f700ce005c28e851703320576679879b0f52012400c80050df61954395879d063e015c1838c68804703dc30084910df6057420e80230ea61c940248015000a012c211842901761d3c37b80a1018e400a011c053083a1bec07b80230e6a108439f81bd002a00140268423085202ec3798eb9018e33546ba80eb175d108620e8735009e006400a8005009a1bb439d842308521ccc05d86f30e5e3ae419080c70612336c5da80eb1af9008e02985190df603dc011810f002a0014211842901761f52011c0530a32107437d80f7009e0134025842118ea06f40118803084610a4027804d0dda03dc0248019000a0c843f5846108ae12743fd87d90e22031c3c647eb99da03dc0248015000a10a405d902d0ff61fac3ec871100ae02840638c4290071074027804b101a200c646845708a2114c3fa846b07963bdc214871e98eb00540028c7508be10a405d900a88430b1428c86fb084131d620e8213052a193433c902d0ff6108c21487eb0e2231760508fc282bb124437d860102ba014c3b287410caa03dc033804f0092013400b804b0fca015c63a81bd105633fc407810f18ba066425885690a7931d6024804d009631dc0878cff101d1246300821302ba014c07b804f009201343948765092216b4646880f18ea1f943a5882b037a0d6c6bb8cad1c76092402b82950e82193c15e84670bd21af480f4c75991a203c3b2804f000a013400b846518ea20ac3768543104a33a415e82b90e821e0c0c7810f02f236aa63ac765037a1194646880f0b5a1d940278049000a013400b804b0a9217a41d182bd05720c4c3a08783031e209408781791b5112460ae87290fee31d466f881d0eca180402980f7009e01242a48c830742116c234880f0e82043c2488ccf8e9620aa248c213009a012c0de8db51b62356c24882491e19320e2a487f70eca1f446678c829abb0b146abc5c71e5533be16285f299071524027804d0afa33bc33d86a50d7a320c41586ed0a76155c41284a110520c2428284be9907154c0de8c8299df337c027804907d20fac1808309013a0e8c4128fa708d21e0c052874099bf013c02583cb079e3dc44074ccf8eca019c027804d002e15dc29c882b037a357c3e887f700d20064002804d0a2e14744148333104a0c841848e451c8213947124c7582ba1ca463a8764995319b43264ca1857208fa641c529094e157c4144c758fca1fdc40e806900920064002804d0fa20c741e483bd060a390c66181db1cb131b62e1861498d331a465a824b19411f56025804918ba36647fe824b1aae333a3c8c05305d11e363c68c6d06f631a23c6c37d06fe))) (q (q (ReplayFast.packedGroup 6 0x19dc07a8343067e130c2728435209e1c4a272c41b0fd9130e40d8507007640c408384350e2616b41fa84e5098636240708dfe8987003c00186590a3a08ec40887730172128c3ab84c289cb40c401d876301c2380a07ac3bf0fb6338440a8f111036141c411803901ea343c6118c2f020e0cec21a8c3f07ea3caa07ac3bf1e22206c67088150a0e16cc2ea86e50c0e1b7431c87db104600f401c800f0006309408384350e2616b41fa80f51b460cec2728bfb0cb208ec3b980b91e820adc3d244e5867613946da8039010a305a6dac0390aee2d7a6d1cf111036205428385b30baa1b8c332808706a530961df8f111036338440a85070b66175436e86770fb6208c01e803917e613946128577183e0cec60c83f70fdb0fbc3f64d2598460cf460c4d0f903600e481883f7184640ec2154ce18a2e39a23edc8230fb63c4401f8039086a041c68747db877e3c4440d87db0a0233823edcda310460fd42d683bf007e1f6c0838cf28fb700fc01d87130fb6204428e8ffa8fb71c4c6da8713007e00ec7fd8f111036003c00181a90a2e20542d984a30baa1b7437186a10d621fec27387db0aa615242bf85e9077608ec692877301721d5e0bc82c30ead368e41183f50b5a368c1df8f11007e00e460d8c27020e416440883070fb615245b15059807e00e440d8c1b020e10cc81d851d187140ee283903a9b473c44411803f007240c4687cda31835208e411803f00722e7c68780831a95414e28e831e9a1f00fc4118d4d0936343a78bc03f19ea342c09f905318a9343e1df88231a1e14041dd806f0792147428b8811102a3c4440d85b30baa1b8c36d86650d020d3c18083090fda11941fc83cb07aa3c8c3fe4d0f807e35346a7849b1e22206c670c5071cd22052411c06f1e2e0d0c19f834519c2354c6a48d550936208a670cf17067e0efc82c8ce10ebe0bb2670c3430076338469e828b0e26038468750599e2e0d0c82c45138a260c8282cd05900fe344282cc49b1a39414e09486f0a077142440a903b10213c5e01c8d409ba300e40448b9689fb175430186da877f00e424784fd077e35065c78bef807202145cb4b5380f62dc2309c81f104d0efe2478f1109fa0efc01f80390c26306c01c803f16a6123c61a8efd020e10d45f0c3f516c7003c00185e91f463c5a309cb6309fa0efc6a0861317de414c77e90571ba22f8282bc55320ab14042be5053877e13f45b18d410c262fbc01e803917f637462728dd097df3c4401c8bef206210d41fa8f2b187e404e19e8c2a9e573bf42d68e41801e000c6c5cf2b0bd12fbe01c8d8b007215dc0d48bee97c300f401c8bfd03522f826e8c6131a820efc27e8b631ba2154c788803f007a13e48094dd1807234846c5c1a917d53486037800f00060f2477e8d350b5a119469046139e220efc27e8d3b0c25350678883bf09fa184c0838d3b807202146054b6389fa0efc7888b630c2700e424a869b0c2603d481a810717a12d8e0bb803d00722d8c0d94d378952133a40fc5070a12207a5b1c4fd16c63c446a08107086a16b41fa86591a6e34ea6a0c177007a00e40d74d3b801e000c78b4d3782ee00f401c823b035d34d60078003017e02ec68dc5af1c812d8e01c83bf16bf021460944fd877e2d7c27e8b631a360cfc03f8f11020e10d41fa85ad2062003c0018d211bfd346e7888107086a0fd468d803f1c0e34be7888107086a0fd42d6800f0006348268dc5ad1e22003c0018d21007e00ec68d8d8e9a4b3c44083843507ea16b401f800f0006388c690cf2b0cb12d8e73484fd16be2d8c690834b1a4a3c4401f90311bf934961a58f11007e00ec81881071b0e038439085070e35348601f803b1b263c440838e0b1a37038481a4b63867e0d145b18c5980fe380a5b1c4fd16be3c448184763a062362a27ec3bf00de1d8c27e833f068a354c6a4882387921e061cb807918b113f63b18b5f077e3c44037803f1a96353c1e4834b1a8613f4734901289fb1414283882306260a2c21a44f989fa166c27c476396be0efc788806f007e34846a583c91dfa00fc6a58d311a3605dc2fd87810bce0e6462a81fb03be1d8a3c0c03f1a9617ec5b186590a3a0aec7d187809a3700fc68d4d21877e3482691c5511d91348619f875f1a3f0bb468ec07f1a1d1d7e00980030b5a16ac1908b6085db01bc1e485771dfa0bb41aec0811a5d0bb61bc838b072e0e5432c82b106ba0aec176435d807a347c62582bb007a3494691806d0022073429c8d1d03b614943af42ed85da020469a42ed80720b1c272806d00220bb41ae85230a4a073c03c8c4c96bf0efc037806d007e00f40088dd11a7a34e45af8d2107920cfc1a283791a6e34fc1c583950aee34ec32c8d4105da13941ae85230a4a34a40ea82b5039d3746788803b1ba203646da833f086a413e1fb8ded9afa03846f64dd19e22413c6e89034a09f3c4421583f7209d4146828834b067e39c2828ce61068a399a827d049007e0cfc679504d9cda0cfc7324dd1883637446d1504b80fe37ca36bc01300061b5a6e8c33f007a00e4009800320923744190504980fe37b2823c13b00b5368e01f8cf380fe37ba09cc06b001e000c09c8cf30566030268dc1a91a3531fe63f8da30256324263fc12d024e31fa822c58f0b120ffa821cf11086541060708dfca07f16ac639503d9e2240d281dc50f0b9a) (ReplayFast.packedGroup 6 0x183a1dfc0850bca01b401c8011172e30345f28b7f020e08ec3078b55056e0efc0e68496877f1d441c8841709a61d34184875a850f04e404680f5007e00f401d8039001e000c5fb8bf3175a2e4c5fa83fd020e0cec19e8bfb17fa1274143823b0ef22d540d480b9082e1fb415b87510df22fc2143c039007a2d3432c413982720efc2498287093a01fc272460f801e000c06084250171139601f800f0006342c6f78b69020e362a143c493050e0d2c09c803f00fe1394705803f1a5e342a272c139007e37ba249c3bf050e0d2c1a48139011a00fc7368d4b16be3a2408385d916c6003c00183f50176118c21a43bf850e0d2c1a4813909260efc01f8d4b0af2353a249c2870692023401f904d0af241421dfc287069604e401f83bf07e701fc70543bf8bb2041c07a85790bc611ac01f803b093e0bb621a83f308650a1e09c808d01ea00fc7308d43050e39ec1a682ed1bfa00fc7308e7d0bb2350c083803b1b0e11ac07083bf07f610c41fa849e877f11ac00780030e1a105c62180ba85db00fc73d81070076361c3ed849301c21c4a143c03f011a04e47308d43020e00ec6c382871a42410401f8e7d020e0e5439085d71eed0a1e01f808d027239846a181070076361c00780031bfa038417683950e42108c14343958a02141c284871b0e2e151c1aec4a909990bb60468139007e12747308d43020e2dac3b18e7c82730cfc0469049011a0cfc09c810706b904e6046833f06860d1409c82ed078e0efa176c2ed072a348462c42ed8ebe35141768d48898711bc34c860e827304e426184e5008a145c6d844e5811a0cfc1ae8107067e023482444c386860cfc046806f007e0d742618107083e0f2482644c3827206d41df43f387e2172420a43bf86860cfc046839580fe37fa0dac7d300de0f2424e8417077d04e61a2833f18b2023607a806f0076004c001808d036a04e418e83f7072a0fcc1a1834519ca354c1fe83c91f92109438680e11a250fce0098003063a0fdc1f983ff2066195c2f443958026000c8298139811a04e41ca84c3007213941e38ba289cb0e5403c84e5072e3472272c081189d130e1ca81b507fe0c0426183451a3e130c3c08d52898700e45d1839716e200e403e8b96872b06d41a18dd0836b00fc0da83951a9600fc01c8083173d0e561ca808c872300fc01d85a10b3610520dac08d036a0e441cac3f7020e13921c8c49d007e00e41ff90330bd201ac01d8013001e000c5cf8cdd1a1603841e38fe7063a31542128f170e0a0af4378811b00ae0ad437a41b5811a01bc1e48139007200fc5cf80811a6104e608384c2811b0ffc18080f5007e004c0018391011a40cc1ca831d06420e2c3fc8d39036a04e42f441b5807200fc735846b007a36fc22884390fd214740da817703120fbc3b7867f0c8208da3fcc08d072a1fe40098003063a0e5c01c8fe118151fe61a287f9010239423fcc0130006405c1cac3f700722e640408d2c811b00fc01c808d07ee2e6469c83431a79023601c808d2096307a046c0f5072a0e4401c834317322f44249803900762ecc1fe87fd07fe17a4272813901b22f1404680cb0daf183c34c8470872b00e401f8cf318350e461ff80f5007e004c00185e307e60c74230839508b60e4480f87f90dae39b47358dbf0872201c2498dee8ff300e42f1801300060fcc18e83ff08b6407c1c8839508c2307c60e8bc50872201c2498bd08daf178c009800307e60c741ff845b203e0e4423483950bce03d4235803f0076003c1a183451a7a360c73a8dc31cf203041fe84390dae08fc3fc85a50b3e10525afcb6d06922daa5aac00f00060afc16180b8904731e426344e58026000c272481588c20c72408c0031fce017c3f8c54b0bd11fb600190468f4b0aec0fd46f980da00e400881d7039a1be45bc81d916f91be60ed81df17c5125e0ee8bfe87ff004c00185ad0b560c8207ac0f5104600fc01c801300060ffc24b849b093a308461b81070f4a310419e86f88f4b00e40838b550ec715e45b144c387ee1fb224bc3ff104600e400980030986125c61e8c210676041c37cc7a51859125e41180f507fe130c37c8039092e1d8c19d87f1020e021c5e847f18072004c00188110fe21e9460c4811807a00e400980030f4a2fd23f6c7ed1a691fc63f887d31c811fc601c87ed185e1fc46018573205630c46ad8c288fe301b4008854b0a7e073a3f6c3f70ff91f4e00780030b5e16b405f476387fe00e45ec803916bd1d5e3ef87d3060e1fc237cc0390026000c1a0833d18561d5c60f44c387fe00fc01c84c3186909ae2e5826a89870ffc01c803f010e2f521ffc0f5104600fc01d876306920d2c19f84c30b5a105c212842308be1be47438d8f1c0e0384390870d0b6a175436d868107fe0f4423b870e8df300fc01d849b1d1639bc6c88e0901c21c8438685b50baa1b7436d86390d0241142bc85e9047608c437c44c3867e0d2c1a4803f0fda126c24e8e8b1cde2dbc26147ed807e01fc703476381ea208c3b1849b00fe1fb23fec01300060c842a6831c8fdb00fc00980030fb61d5c6f983431bdd1f6e6fe83431bfd1d8e009800300fe38043b187a587ee139619084e506391d8e0838df48eaf0fdc190831d020e13962a68d348987041c1dfc7790cb103d641183bf00763c4440d87db19c2205419485070b661ff42ea86dd0d42)) (q (ReplayFast.packedGroup 6 0x13b62558541099d1396277853689a312047df44c3806603021cdc9cd155e029447e4395961e0c2c57c436788ae0a1e1eb844e83db13b433441eb8a8612cc1b38534836b118c16187f082cb05940cc4195839207ca09cc03100b502360468139007600e40ca833f175602145d84195807600e40468139032a2eac5da8087177607ac03d8b72832b00ec1a18195007601fc6b281eb00f2317a0cac07f1ad504ee23283f8811b023409c833f036a01fc0408de0811b06d41fa808d072204e401c80030276036c1ca8287093612745ed8b4b17a60cf45e7860f032a17a40f680391fc10a1e04681b50276036c143439587360e54219439b80721764307833d17a50e5604e806f1e2210d41ea83f908ca0f24143413b836a0fd4046813b20860e547888434872b02740358039001e000c1ea83f908ce119422c86f1023a01745ba413b836a0fd41c8813900720e5439085d9083a04ec386849b07fa30b419e8c40872b0fd40da8139011a027401f803d0ba20e546d8843108be0fe42ce85a10abe13fa1cac3f5036a0e54046808b0272105c384839b0dba19dc268833b09ba0fec24780390e1e11cc61684c3019513461fa81b5072a0e6c3718665082e1c241a983050e0a0efe23083c708f6127a1cdc5d50b6e36e416886fc836b0fd41c8808d060213440da85010bb20e6c06d8721077e0d4c33286e3206a175438985b30b6a1c6c38683ff88f6320a1dfc07f073706d4009800309ca144c1c881b50bb20fd404684d107fe1c842808301077e0d4c33286e3206a175438985b507350efe046813909a20ffc1df86010736126c1fe80811bd11806046839107ea13440da83ff0bb21802272c391036a176428084d106020fd409c808d0026000c1ff87211b621c6c1fd85b30baa1b7437186770cca0d4c300839b1f920efc384838b1ea61c3c26ec3cf07d10ffe01c80dd17b207ac7f08bce836b13441fa83910272023404e806f007a00e426e84e501ba183c0da8f111cd22f2c5ec84df104e207c18983c9082e126c40083fd177906d61ff801300060c8418e87fd0c2612a46d581b50bae10c2309c03d0072183c30984df1795184e3f980a301421cf2307c03917b9139678883f50026000c272831d0ffa173421a44e587ea1394300d0350e25137626e808d01b60fd481e44dd811a036c1fa871309ba13943fe85cd878e160a272c3f50272105c7348db089bb0fd409c801300060c7c7e48db10b8e36aa268c08702720d0c01c8089179d125e24e85e889270a6c0f341eb87fe07aa1fac28b07210efe1a180811bcd0e6e20b84250e190e4601c83911a762f420f5d03300de000c1cb83c91fce07ac2f4439180fe02046ee40cb87fa032a09cc03f0722378c0408138872301fc09c434788b60e820f6c3c71fcd07ae009800308be205209cc039007e2f540428c0e81fb133407ac5a107f10236037803f0072023409c80fd01ea0f2477e81eb092e07b45cf810717c234d20f6c03903da2f4c0428c0c83db0d1c24b806f07923bf401c833d174e041c5ee8d3507ea17a40f684d0868f00e46978d4085db10d4219823988ca0f541fc41eb80de03f407a83c90272023401f803d0072000c5a88b9918362fcc69285770c02302c03e8b81027a0e3c32c8c1d0fda356c0f58c0081eb04e4046803f007203d460d8c190676307a07ac08d027208e427280fd01ea11ac01f803b020e17641764287807e00e411dcbd317b20cec5ea4239807e00e409d8c27186a0d1c61c413b8cae30bc19d8c3e81fb04e404680f5007e00e407e813b17aa00e45e98039179e00e45c78107067a2f7437c8497032a17a40f68fe0832b11ac2f28492827703f409c803917a103f609c808d007e00e407e8b511732306c60c833b183e127403d8b8104761fb409d82bf0c1d03f61438139011a03d401f8039092e1be407e8c27173e065461c823908d60efa11dc39b0bd107b65aa87ec832b00e401f8347186a065411c85e8832b01b401f8039002214fc2a585752056073c61d8c33180a13740ca40fd811a04e437c80f5050e11ac01f803d03da1bd424f80fd082e0e4411d850109be0ff4400857509f10e4609c8497011a1be407a86f508d6127c1c8839b873620421c8c391027200e4268c07b17110e4607a846b011a04e437c849f03da125c32c40fd81ea11ac04681390df21bd424f803901fa2e7438b839b16a503f6143808d01ea11ac0078003020e02fc11e80fd0a02137c14484310722134430981b5807e00f42e684fa81fb041c09c80f5007600e407e83fb07fa10c42ec8bbe81fb041c07a846b011a04e437c86f5093e07b401c80fd08621d3461781b5073601ec5c1474d811a04e407a846b0df21bd424f83c70e2f151c3ab46f9801e000c24e845f08c6139408380ba8deb03d4046813903da125c2f446578682404a272c0391f6e2e8a24bc039001e000c2d785ad168e041c05f40fd8072003c00185a90bb210742148423174e30bc3f380bb06120c1423187ff01fa1f5a249c5dd0bc60efe32c849e847700ec01c8b49176a0cec19e8bbb177e127432c41ed807600e411d81ed04722e2a11dc039067a2e7411cc23b057a183a0f6c3fd00da00e400883bf047207b40d48ba71712041c307877916aa0adc20b8c15039a1d440ed8c0883db00e40f687ed03522e9a1dfc3fd08d60efc5f7823b0276) (ReplayFast.packedGroup 6 0x3c6e0bc85189e2f18e43084efd87621232779cce90a4d3bc61f6880718d13ba6105826f20313b7e0bc8edd8a0a3f12767c35b07053b2e0bc8c1a8d331a640004d4187a211b46a08f449d67201c2634ea786163372752c20b079e3bc2744c30517b53a1e1478ff69cfb00b405f4e7b81462f6a73cc20b0b720f346814e6f80ea0804736cf5d091a17da69dcd3b1d2939ae1d883729cd30d54180839e9cc33c1421f4e518bb6170c2164e418cf213723e5c08d0f9538462cf85da9807028c6014e0984da0b141714d5f859e357a700c3b106e137fe1828ed68f3719d42d9879a9beb154c2f84b5f8a8e2d7a6f9c46b0be137be2a384d49bd317246a94de7856e378e16782e49bc31b742ea4ddd879e0c141de835b07d20e0c6e8c6710cf5370e15b82e29b7f0f3c74f4db58012007c18e4db1805606ca0c5c51d031613526d5c5b70b6628f2380c08d0e011da604687688447088c1534da3941e277c1ad89fa935316dc2da89a89a5b34b41fc4d91858a0b9a6c7c2a9055601341114d8b809601341554d8987aa20ca111c223044a00826afc2ab055201342cf8d5e96a72d4c6a94893859e0b8a43ec89306b621f26b5c2c50be9205640a83a29abf0b3c77982ab1ab708042f94a438b6a16dc52143b9891a0ee42f94531854e14c42d34d53859e17d26a5c27104ea21825d9c5471765352617883708f1709c413a885a89f714443c543b789f613dc1db83309a8b16ac2a68d7485ff0bfc2664d438c721a0a6a0c68f0d0a3b7269ec2f106e934ee342868e83f316240fc4d39819e105269ac15b025d34c62a58f909a5f015c6794d2d815e10ca692c2ad055207fc0e74d2184e209d442e4d1f8b5a15242328cd49a3b168c1534d15841609bc1174c3d8c7619b411a8c3d0989343e1838adc99e7082c04f826f1dd204ca35fc6c10d7e187c3398cf299fb3a942ea417f895e05fc267429d853a17d22fec5470952143c2664211842217f2679c057070e04cc61ec301013a0fe2616c45907ae00dc01983f8976b151c5da4bef8a8e2fba4bcc3d112f10b6e2a5857e855f1b6c2ea422184420aba036c2db059e30b42fb806d1879337666e8c6899e30f34670c30918ea337667886a698b70c2c6154c59879e30fe1e68b14987b0ecc1b94c2d85620b3c2fb83930766159c616837680db15240364c3786161c3261ac51709e930c605183ea985f00dc190436586163eb2036c36500da1cca616c01f039d1d6e00d81ce85b71d6c2f182db059e40ac02785f707663e2a35ac26f0465197e35a865e985702945b88fd896df2dbc3534c2985160ba2613c19709f10b6e08b82db089e30962ce85f49843082c2dd8602983f16cc4d74c1d811a1ed260dc20b045d30662d58cd4982f14742c14c0b814620c2601ce111b4130062e984c084ff1714290827e97fb0e1c3c684c48eb70ac43ad4bfb805e018a5fbc5531e952fd61058271045d2fce17e8d5e97df146c2bd4be186122a7a5edc23116de18fa5ecc057070d2f162cb85e8977b0ac411082c905512eee2ce844e976b0bfc1788bb38a3a13325d1c5010b012e76046872c971300bc02e4b6b84162daa5c0c3bb07092dd663c823496e31a9c35486410cfa2dc411a4b73830e07ca5b8c58f07d92dbe33e83ee96db17ec4f04b6b82ee08ba5b4ccfd1a2a04a462d4b5f8952143c2674185874e06125aac3bd0e111d6e167875b0bea11145a9c59f0df11f5e28a87d696a30e9c1b8476f814a1dba310c30b1dad180617b83af06e10d960368365056a01b422d8f910b320b3c15343938c0217d21b2c2b503e607dc1b283930c420ddc2cc801d1d960a9c0a6811c969b0b1439e4b498aee17c2419c5c90b4d209e0568020902b0ddc1d383a4862b119418a8f968ff31aec3368c68838f024405c406d80da071a3f3cf0b0531071e0e388150ff2200415d857f06ca0e3c0fd87e71ea11fe603880730ff10f9e00e800b017d08b61f783e9045a0f9a40fcf1b0dc12056400857c90230fb4403c67d0d4d20061d982010ff11ffe2e384fe8ffb0bfc17884cc8ff3075400f83768fe7052c049811c8fe31b7431c86770462163c1f547e786ee004c7ea435d8a220d723ebc5c11eed1c361e78f731e0e0fa2309c5930bd1071e0e382b50386013c1b283770026184c3eb81fb0e1a0e342bf8f3b0b060ad47a847d786ca013c1c9870d80ee3b2416685991b310d961e18185876615fa036c70d00da116c3eb406d809e0d943f380590586044c7a4818500d91fb67c087e99e363ce23f3c45b022a1f5e759844e8f37129c30147918d461aec296478186123b5a386c70d08b61e04227406d83aa01b401047818b2e116c764477984e21c523b7c6410e291d8e35186ba8e1b013c1b0870d0e791d7e2838b328eb717a42c985f48ea3028c05288328ca7194c14c474d9e2a04ba0fec51d09a905b60b681fd03a91cf615d82e48e4316fc2fa471b8a3a133a38bc5fb10a906160c281fa8e1f0f347d286ba8e1b07fc7ef814d001e01da207c5ab0bd10bee20782fa8e130c1c3c841958a8a0652382c45b0f351bf62a38f848df30ac4767449383fe124a0c6c2bf031911260a78448827b00b409e45318a623b7a37ac1fd1d4d1bc61b9837107ae0bc41fc4657820e06ba309c2a305c9183e1dc820100ed18062cf82a68aab05e40f24513851a3fda277c2d10aa9)))) (q (q (q (ReplayFast.packedGroup 6 0x28fc22f8417093e292423583d1145a085434783d10b6a10fc086810f11c60af40a1809d016e26c46a58f410c82296c37342158b6a1b7c3428f2314be296c2af90c90ba9015650d835107d2293c346848f079e087c5248db908f60b1424f8c4308c2238c51b80a1021e28b41f583050cea19fc3868f050c92187c1ab843f052e04cc2388217042a015434c43e988ae42d210fc3e908fe10dc1e6868d0f260fac6d0809d014226c447182b908c6050c091821f20811e4e23581f514c616d450d86750cfa3c1421f810f11c60af417282bd0dca07d453183510bde0ba41368ba30ba90fa61e681f514c616d43468351093e310c2f185e711c6028486083ea83eb0d4434685a90b7e108c20e8a2d147e29241e681f5093e310c6a9872108ae11841f488e314360b1416a8a4f146e19d433f80a1021e047c1828f050c92187c7b98133052e0df41048cf91b8a00d472741f586a228b42118a3f083a29241e681f50d0611ac79187d714bd0d9e01a8ed501750d461a883c7146d0d463ca83c506a236e43c990b686a30f141bc83bb0d1a03643ca8793149228b48678f8d0aee157c23f8a5f066e0ca42dc83670b7e176c2118a3f079a0c146ff867b0cea199434083510806038406e8dfd1a160a2476a902686cf1a345248a2d01b2298c52d8e8b1c1610c41b3908f1b26038406d8c390d5e353a1b3ce8b1b920d9c527837308723a12868c18303f5433e1e287950f26126c85b85f68ae3171c2b885f290c30f44087843e8d1b2184145868d078a1e543c990cda16e0b9a287c55f0a1e15f252dc5010a12141c52d8a5f2197151c07b50c3814a3d02798c2bf0bd11a36430868d02f62924861849f08ee10942148a4f147e298c51683d10b6a07d436e8f31219309b4862c2e90bca15fa798c5d50a023cc461450c3a186218285ec03506391a3685e842914c507d633b868d07d2127c2358477149e137421e8301060a0c241aa8a3703ea296a1f4c46107d20c1451b50bda18a36e45248425147e0f3451685b50abe297c28382e704da0a142ea89b10dba1b6c33b86811e4611ac62188e3217a0faa863c47f093d43162f7849f2187178c2f3845f08c228b4214841f147e28dc5318a49060a16d476b90c18cfa1b94174858304da14042ea4f279e4e3b9c7a050bf8be608046ad82ab0132047238dc5470e3542f604f80a510c2109451f50bb86c2113278ac3cf01420fac78a8f26a1730b8485bc2d505a601da85ac477093d224e158889289ff14dc37a84fea167012402783a2a163012c0278452862f3eec715839e8317151c18b818a862312b418884cca15f06f437050ad89aa133c256831c9763039c06d8bb0a157151c18c818aa1530af483944f389e6169a853c2bd1ed142961e783eca1470f5c1ed8122a14312bc0c084cea13f151c234840ea04f00d405f4e17894e409a055c2c1029205140558e16973706f40f0447388e63efa5ccc0eb17a22e6c5cc509d99be14a284dc2b720e5426632086e78dce1752718c3bb1d1d0f6618883d907f1386e2ab85369c2f012c0104c9b9936386c0ed8e169c2b38c470a81df194d41d60aa82a88f0b0dc425687848227044c83a5097976a0dc284ac1bd0529052e0a580d0a12700dc266509182ce074a847c14b0126033a846c14d0245422e0de87eca1130dd425682f109a541e60f982e503fe075272dd0871279396617e836e9827304c72c833f1cb53b1e22e83e302263b1c824ce0108a53b1e22e9079089e0dc40898ec6987f412461f8b00822304442274097812e169a843c9c1037a283a842c53b0aba0732841c21d043e0082368c0310da1420612c85a6a0ff0f7483c5013a0263c8a1e4c3ab079141f683e858298732efc1fe8c38a0fb0f241d6857ca0f715142f44f5f88d23d7a83cc45d089941de106820b142941d61f1844ea0e7118c2f4460b88ba3352165c2cb0c153db62a284631d913afe1f0837086bf3afc7b6835f0c4d208e411822ea0e333f43fd506f860231a2836c4a50ff541ae7e78142a0d302343a45067822a114a832c99f02f22832831c4a50a4d41860db802903611f3e04687cea0bf129425d50518616414282ecf371f05416e14182e8a0b30b3c6dc5053878e15242bf4fc9894a05e41058fc899bb0f3466e505186122a9a827c1791f054136185904c99bb0c242828cdca09b0c2454e504b9f1a17c24bcc3cf12f141261e783d115fd356e16c8d5b054d411e1e0807699d333a474f4d219a4226b4139884e9a87082c6a14f839f0608ba822c5fb141d2dd60bc8b751fb111062938ce9088107e60fc84c0897716dc25d4df588d637d27c2c66d0c7608dc117809d0b1a3e141fc504385923cd2820c283048140f62358355087940ee2818ef91f8940d613682e0a0630a2c170502b8b0a130280fc4890be11fe63fc8f488977082c13886031a0612ec36d822f097a17527abc20b04e23d5a80bc5530a5135d62a48d74a0271a0436d4ffb86aa3dea7f0cdaf07d9398673086369e270f447894f8398f23f625f0c30b17c13a567c183829a8716f41e88e948c13182434f44018462350c2004fdf98fa0fb2119c0a304653f26301869f205d3ede1848d029f5b082c13780a304613e961e58c3c9f2f082c2de86a29f17199c3534e959df63a520b1c03302c53e1618084c49e9312942944f2b82f2079481786350d51) (ReplayFast.packedGroup 6 0x173a020c50100ce01042e781970923086c024804d0922008a0cbc279032e06da2e7c067008214045f287a10b9e019c89787a10eca1e0c0268be5121a1ebc106827b0082001400b8501105206e40bb818f2246378c4158553094e06f4168900f0a520b8435d86c1057a18ec31a8741046a04ac0f245cf800a005c2e781971b522922629c05707112f965f2828b05d2312615d82b100452f96033912f0f06019400a80050e46033c12987410172027c024804b200603840408d0496ff129c5bec3d11841203624b85828f4711ac77145138f4606f4406419d837a1e8c1ad879c80cf420c033819d059e144a5bccc7f18a9144e02490ed004513e65be84f916f207645bf44f983b607745f2419d80ce01240268c2718a6008a033c0670a2631244128049009a012c28091351052171c2af8c3509f2168c0ce857d03e217941568022989b0ac46144c498a023a1c5f8c0051d712f8e024804d189a31240ec8c4e96f7115c229451385a214047d988251aae44d44144221809a012c16b822089eb14047d9406780ce2f8c27a827f105113d603384f50a0a09fc3e844f584fe2092033cbe309ea140403384df0a2620a2033c067002e06640248b7b00fa2fc287ac10105d130ee2108c27809a012c5ff4be397c6355a029c04d009609ec0298bff85620aaa5f1cbe30a02157c61342b38c923cfa10dc04d00960acc10d4be3859e10825becb7d17c6077c5ff4c338b8e12c487a44f58a0244c43eb85c70abe0134602804f186630ec27a8525096220aa898d131225e44de41291358a0a1f42899c3dd08a944c6414912f8a02144a896c01f003a089a895c54d099944a61e8835b1f2e1aec2934d6388ce0d4615e903e81eb119418980f506a117662ec8d62a24f0b0c172512586c211d42265123809a013c3764181895e06041a8512189021bba88fc5e105d144761b18534a2370b3c1688420a23317ec4d55117887227ea88ac3890f1a131a889c58d045d4446879889ea21f3be425f4f6f955a029447d4397872e3dba886c4a31841442e0528902a21312246f2510790aa05e445451059226028c4685103819e006c0cc51018ace15f2220c35b088143fe10690fd837a0a6287dc53f17450a9615284490a613cb62d682c31e5943e617e844706ed0b8e15d82e2a1ef0b1414a4cef8aa633ba87ac56909e918a60048628a1e743cc3eb88a2a1e7143c44e90ef0a7e2284252854910fe43c441f855f1aae43cc326866d0ff621ca879c2c509de0b3c42d886704264252878c54b21df145c07b50ed830e153c3d2450f8a8e143a875c5c9091617d283ac14f20e943a62e3856909ed24e649c89bd037a282a870c5ad08b217a2810c45708c60472012c02500bd18261e784a5061612fc1ad86089b3f0f44810468d89621a3263dd0e118f604ac6cf50e78a9a1352872c46707f139561e38e54a1c7155c7b550e1825a31ea86fc20103a943760dd810d05260aac53f43a987520cda685c51d09d933d685b85f499d70c1c25f4c8b8b1e100a62acceb18a9312e6458c4a99d7342c0948cf4991733ac0948d0098f7322c0938c7aa1b704b40958da6a1b320943b281790f05435e00d80b8a1ab0534151809a9aab35541fe8d4ea1a73fa476c50cf8b6e16d45114d49874e3522864c057108d430608d90b5800e0c7a66bc213052d054e0a980d499a303a46684bb199ae2ec45cb50a18a2e1602668c0eb19a1420e13d906785a20b9a18fc01d063d0bd600f801d044e0bd282dc5ef0afd052e2548511099d024e049814aa083009c05f4df99bf2034a1d7c3af05ee0ce2813c2f11c01378e2a38de299f3150467c501585760b820e0c54b03813ed615d90309f3f0da47b84f7388ae11dc22740f981f23d7e04780d29e43054406a4ecd814a1c522c2c45909a107e62c281f89c2308140b24df1841609c46014971857a30a2144c037031d06262808ecd12ee06244b882890bb617044b9850512b108fe29f857c83130a240c48e11047e17946f84ecd8a023c844b9850312e206242a384cf0b463b32790cedb12e214244ac4f0ba106008405382409db706245af42e385a20b8a745c3b106dd3a162f282e89c3709b4449455b83761b820c2c1850ab614d26f8cfb50bb5378e28e857c84330ae40c482189b9309dc790421984ee08623c9c4a50d4a1af43c984c09b8b120483f4da19e1610fa6a5c1d1039a05d429a4cd781ce038466b4cf9895614da5d1c5590af900e601e8039000600446f881ae94bf156429b428788b20a1a52dd0250e29293e16290149493063c0d945d98bb235b251fc10d1e7d286e29983709037043c7a2478f88ce3b6a3b9c5e505c11c4e2e4803f00761a661ee8698851f0a3c3c7827b04cd1a662408414851f1a64147881b04e209cc3b9871310030ae461440f381ba036c5ee4087841a180a041c083010e03ca3dfc3fb08650a3e3df87130a4200f401c828f036d1efe290803d00721efc3b98289036d1efe34c826d04de3aac3c747958d421ae47e287939e9205dc386c1bb03e51c162a5857c8dcf01740fd4699811a1efa346c53f1c351a1602c8f5e88e70ae482d447188ba419a1abc53310010d462a68f9e832b0ad40ca421f8a861c1210bc45708e5044e22e8112842b153c85041f5878e155c1b8405580aa0ac46f1805586a20fa452781f514c61a3406c8a1b00aa)) (q (ReplayFast.packedGroup 6 0x1c462338d2c8e1741ac08547078a12131a381c545039214ea37fc3691af11bde06c80bd17311bce15e82e489e713cc71b81dd1c3913ce0ef81db1c310e3e1c7806085030a0417344138956134a080c10101a2033c204841321010dde1bb837108b6113a278c4f109e51b562f8859b0a691b1e7f481d48d8317442194697829e17d232fc45f07f114ce6238085189d139622384e521f1035e0a880d68a1b151c2674097812a025a196c50d0659111610083b30a660dc41b9801f088a075469881ce8a1b197c286468d871635222e7cf9d1e7d144e14d82c31db112462a487d4881701dc7c68f4d1bc9101e63d8c5084f309e40ee81d918c909e663081db1ae1044622e811084a737b407680e51ac9030601a80c0843720dc48780a3119908664d5894b02f2294a0cec399079106366b68dfb1ba906261e78f990879050604c811a81d714fc2ae857c81d3043c78640df9f460af405e40bb81d62e646688b8f01be2eaa055cb5f033206ca002c0050516419c3d08c3b059e008a033c4a500cb16dc7ab4053879e01267778234808315340a0400d879e02841f5400588e6094c0298041009a001400680490e4e402c3d0874300ca1d9c0de877f22461a343bb85030ef501961678c268093001400682b91b921242002c4730092019c0298041002a001402680b90eee02ac281868d0ef501260338053002a00148918049017202aa024c0650a8e448c0338041031a03a40248ff90a8e02ea024c21b009e012c02481890ec21bdc3a3835b021e36940ad80bb0eb1012610d804f0092067410c805704f21bfc3d6835b1926056c05d87a684f30124025810f037a31c438f815b01761b1a10cc79d037a1f8a0cec21b009a012c0ce879d0e0e043c6cd815b01761f720cec04f009201340258057195a31dc1ad810f0f5903a610d8049009a1c4439b87d90eaa015c2898c8702b6202405dc45f1f450196891806700a6005400280bb0156086c0c680650e6e1d54289900a80cb014c0338005002a02ec055821b00ca013c026819d0de61cac398873f0e4a0d6c0de8d2b1bb6036c0748d771c7609e4067419d84360124025900b08161a5c0ce87f50fc61eb43b080a100ae043c622419d843606741ad818881571dc4393876b0efe0d6c205406780ce195402987750bf60102033c0410caa17ec02087c10a0e142440b8edb1025014e1148041002a00142038c8d0b9e049405c840b00a61a5c2a481410e3214243814053880e001400a82290b9e049405c840b00d2012400c804b013e1b0432a841706623ae45bc805300ce0d145c6406784320d6c3d9405380820134029850900ce1a343e64053800a101c00a82290b9e049405c86c11d72010413a8065082e03445cc845f0caa16b43d0805301560b7c63946c18b9e01042038005002a08a409280b90d8217ec363c041009a2064891868d1026140c40b46c1813e0104205900b191a0124025852516d217ec40487a106b6157c3ac87dd102e06f42a481411a3e140c3d4469780820134388870706b61c7c89186968817013c024804b1ec6102c6d2812d1901173e20380410b9e012402582750d8e1bca2e7c407008201940248015000a012c2e786c1027e1bcc2fd873908be105c81f8eb901a2312413d8b988d83101c1148049002a001402586c70171173e203804900961b1c3608040880f08a40208049002a001402580bf027e101c2e786c18e76142439746978e321a34281871c8b9f013c026860d080e01042e884350452001400a80bf0092012c09f870b0816173c02085d10caa012c3e684310f66085c1ad87bc8b9f01042e8804b0a1210d421888210caa085c3f0835b1015101e02085010ba2101a205c04f0092012c7b18cf6880f151c2d58325086a125c24d8baf1891086664687bc8283119418990b28157001400a80b9002e063c3bb87190e761f843ae809f00ae2f8a033c0410a12140c3e44041808208642e780670282101c407400d991a00340248019002a001400b80bb015602fa203cc8d009e012c217840708161152055c45d015505063d085cf02821d0415e869700460b4402982e08d2f1d040068019000a012c15b82cf1b1d05062e78ccf0b9e019c3918219103a056c34b804100920134025835b0fca05046cd86c104361ebc0de8765057e154468446c1824a1c8c00a800500961e0c05c809f19cd0506391881d02b601940928697086e01a400a80050872043c3d7821b0f0602e404f81411a211a5e092804f00920054002804b1b4a043c7b187af043602e2033c067008201a400c841b06610506205848c80cf01040338019002a001400b8c830d2d019e0a0806684430d6c779843c8283010411081410bf9088623585cf0e9620ac3fb8041064e2094252855f0816201436083cd04421eba360c327100a0f3436084ef0f2d1b062de82130da9088610d82210f061e5c10585bd0da9173e0208019002a001400b87d70d2d13d60ee81db1a31086602080690032086420e8330843319543f287a10eca0134033868d105601040278049000a005c37d874100ae0864407835b195a2d5c0de87af043613d422f8cd50a8e43640c78c9a89eb1e0c3a0804f0092005400287f70182029462b421980d2006402582170661065e2a88eb080cf010400c8005002e005434b40418b9e019c27a8219008244dc41440678922) (ReplayFast.packedGroup 6 0x1b2250dc3b31435183e026860e95c32a8c570830915e534b679285d4819b16b40664d2b859e346615882a69a1301b45f144f589ea14ca648c94f127a09bc423474382f220621d0c07f00f232421cfc2d10e8504e61d08139073d341e05283cd06163f7a67bc7370de12da61e8810f16d133a623b8c8283e317940f84ce799a2128c77c4cd18a0a128c6754bf787a211b434446678a0a0ca42dc85e50d3e1a9c3558667184e2fdc74741f1830e147468581f10af9333e2518fb6998f36bc78c421582b63c520f8c2c30bca061c28e81fd140208540f847458a2e1d12650c6791e31327684c8f4089db061c6f7857d042a13b450081f1872e07c237ad0c31dce1bd264dc10f079e325e6d08cd699273c9c5804c7f9b6e3c6263dc2c50b9d0ace33a82c5056531e663c91050142027c4f44c79911a20e4052885498ef344c0798d6c98e70504775811a98e30c2438e4c65a16a0fe20fec18703f9318e676844c98c336bc11a4c5787ba120426885c90bea20cc0a6814098ab10344014c51860a1c72206c40d1eca3efa627c3dd090244842c285c917c63d9420a88030ad2180260bc5592241205e2cf85990b4a1b1a12bc48904ad02ce40b8452815302a40598020848712c41214a018a8e305a0c2c53f030927e600d8a008f5301c44fc47718b2a1ea224cc4610ee1067624c819c988f115c8924c458a923952608c27b05c52fbe25890e894bf14fc52f4be58a961e925f1c4591f252d8e2a08c10941f17248844a0b8a7e438a16cc2d9217d281e2a590788ac314fc84241f58ac207d2500c0071d8d27e61698e6e8fa71f4c5b149ef8562357a177c2ef05f20fe2398c44b0e61279e0198f1e93bb112c31347a98b36168c3d446878946140c34349d19f163a42413c54b1e590c562a6831306223fd42d084af21ca0c5441349b18abe13ba467cf11030641145004853890a37923fdc5c11b52066c69b46878d0e3b5a3bfc10d08a51df610980fa885315447c841838306233c4f341838852214c0c18c8314161dfc4ee89d10efa283c20e89ef079a37fc2dc83290cea1a0420180c704fe26c2214c4290ff524ee15e8eec919f108c3fdc77d141d1dfe0c185148efb024c0c1877d0efe233c3fd82bd188617a41e2859319e9233e0c1851513ba27446418a0b0a0e16cc5d789b10bce117c22b89e713f20c1426e867d0dca17541398c2910a51fee0c1851513a2320c5058507119e27740c18c83141627443be877f093e0f1485b8db90bee1cf44f783a90aee24ec030832900ae331a049c547140e15244ee89d10306320c50584a30ff61a9437186a70cfa16cc28485d50126279c5d78dff136227bc139841f10a5024e212818308be127c0c18baf1362105c4f78853018e09cc6418a0b08be16b43be877f078e0f141d489d1216e141c19485f70aea15dc7e08ec91ce2364c15e80f90126233c0308b788d6316b47e0451588c23e3a0c1c49b030615fc358850108ee11ec2af89f913de282c1e88515141e11ac5f1901313a11ac60c185828a2b107428a46879ffe19ea28ac1830a2a27bc21189e7079a274424d846b141616e41948f230d061a1c33b86b117ca2fbc3c08a0697cb282c4e8849b0306154c6138be5140d309e251850509cd2f9628d8582937f0bc47fe418388ee27e423d89ef07a215244ee8547140e17942f1846b0efa1dfc17282e9058a0b4c16882cf0bde09b40c189b1137e160478782130b7a140450785d50dba1b6c78686770c860434087862101f6233c4f38f1d10a52f8e23d89ef0b6a175413690c5175717bc1734b738a9e0aec5b9480b814a0fba37ac0a5025d1b562608c79172917e624386d508a211340a6859d0bf114f603b84850ad614f436ac5e30da914f6228844d013616746a9448389060442121c5691ed614f42a286f4844f025411341f183f607c415a90de830711fc7aa413d83060afc12181fb027a1c6213cc80b04f2318a5ccc15b018e1eca05fc03507ee3b5405f4b978a3614325cac20d04692e460d78b8d840606625b4c35b19d2149a5abc02502152926168874693cb17ec4b0490f8aa64482209c5410825222e10986ce90a305e4350863922261302116c309045920de2068152896f1cdc25b8ee1001202e2411c20d1045087e25586ff0a9a104c10f802f03d2016a410d0b721d63e3240ec5c708fa15be2b785f09033140c6834817823604840a7844c9017014413c8d6f03be35ca404cec106611fde4e689c30616271210dc21b0fee028405288508fef222c04f89e48feb156427747e3850a32823f0c5c70be91f765ca8b9703b22e420a3c033005e051a3ecc529201a0a523ebc2bb0a9643823eac09102391f2664b837f1c051f06016805c8f67027c13780ef1e2e1c523d6c51b1f651ea676083348f3b11b41e88d3b1e451e5e7bf85d48ef715647ae447988f204423bbc54320711dc62c98d228cb30da430645158a2a03da1ccc3990cb112462a584908ed740842f447678a923a823b0c5590be5064e2ae81928ebb0c2c25f475983760a523aac2c302851d1e15c874384ee0b8239fc47b175d1cee2a585828e6f007400580b889e713cc6598c9d03b232ba398c14f1df91cbe2d58fa68e5706f470a4727857a0ac408d472586b63a546cf471f841a05e487f81bd0aaa04ac11a471d814a36dc1f747198b5e3cc22adc6490ab5))) (q (q (ReplayFast.packedGroup 6 0x62635186030d761a7c7a4902f037606f40bb81c112b1057e5538aa30b662a8425183cf0ab214fc3fa8a1f04261a8c326815f08d6336c70788f306aa0af429a859520e617ec54f415f8fea287c10985591eb617c4162859b0eb2297a000c0030ed6062400085c70abe320c6ab84ef05aa0b4c3cc815f15921ef45558acb209a289425282130b6e0e0c2808302870717ec8878ac3079a0ffc55b415f990611ac2af84ef02be2acc55a8a2106b6129410985b71c1e0f4455483ff0c8d057e6ab82d305aa320c2af815f0a020014186432b842616dc351430d80060c0e7aa858082bf000c6ab82d305aa157c64185c70c121f347aa90a08003000c0c480010f7a2aac565904d158e1a1c55b8a0f104100060c4838309b22acc55a8ab10a0616cc00084ef1442084c3d884a506b61a8c36686bb0d4a14b480e8fc50376256c0bb81c080032acc252835b0aa61d3c8318303061a1aec336869d1f8a139c274815f0e7e0f441e980010cc20caa39fc757044113661e7873f15be2b7425287490a021ee42a984d909de1c14517896904261d8c80e47b9894a0d6c110906308d61aec5d78a2f042616ec3514749894a0f3c1858c690c121a7c2d885cb0c06084c517473f879e0c2c39f850315b612943a4855309de28ac10985b71a051d261ad830b20c6390435d473f879e3a9c1858adb094616cc343910f0bf62afc1098ad10e7e28b21c1c55907062ad43a487b187a22aa40bd86468e931fd45108ab51562128c6d5888b0dba0faa323c5fb155913de001874b0a7e15642bf828b078a43321f5c5030baa09c423989c487071fd429f855906160f3c1c18add145e128c10985bb20aa443a1c1c7f50a7e156482a83cf06160fac51582130b6e443c2fd84a1159e14d40bd8355157a188433d8675186e19c4782810f07063a4c3a488fe87d70c2c25185b30d0e443c2fd8213144e05ec5114189958a2abc56c83cf03122b5c1ad83eb15aa171c2af8c831aae13bc23582c5145210f410985b70d1e1b7c32386a309421ec428084f70322174c12847b18b6e17541368c9b1ab223f21f5c35b079e2b6425385b30f62154c2778a2904261b3435186030d7a1a3c33a852d1d3e0fac0de810d021e02744b188fd0bf634c456647b186b60884293846b0d762ebc3518213145106260c48ac48f3312c45058ebb1869062656c8729000614fc2ac8aaf0f8a15fc1e290b70ec23d6c2cd846b0a6a11cc37983550736062209ec28302791d3e1ad874e8487145c12147878b361d823b5ca6f14ce29ac53a830b079e1dac539835b0f0e29c4641846b1e111e1e18586870a0629a42e486088ed7299c1e7855909ba19d478285fb14da05ec534868714e2320c81e8a0a8ed3140407b47578d4611ac1098baf144118261ad830b0c1237d43a7424398662fbc75d8242888f167472c84471a651d261dd846b18851cc656185fb15951cb656c87298bf62b32393c5fb14d91c4e7c38ca10c311c067418e810872371a319c9d3138a273c3fb89cd0d0e271a151c0031f3e3e6c1b4853f054617fc29c41c983923474381452f80c61ca401683f88923018c394802f082511ee22d83690dfe43542284445956a414456c440d88ae11dc2d0859b089a14bc13b43f5909205e443a4393918205e447e4391800618ca147d10b156909de23b85f084d70db429e42678e6214d2076c4b31d1503966a985930b3a0b3c2fb82b107262d4c08c811708ae11343b585490889038e21885c91f7e423c40140df8bca037a04bc5c9090244842068569100502362a48ebc80df0a8c08f406b812e034201fcbbf01da35b201ec0e501c62f7201dc45f086100e62a480cc80273c1440d4011867e381a007c1bd0ff1000e001826d1f7211cc01c4003801e000c0468f110f9e17ec14780110f7216d4009876907220fd4380806f007a307422f803b0fa602e42a5853f0a8e41a43e587c3092205e46f3810d21161e6201ec08d1be236f43c3826b0f3100ee046806b007e00f400780030b5a00ec396826705761c9c15882df00b61e645bc8c4b1aae327426f87c684cf02342d6803b0e5a000c35887670a961ec402e8d6520d100ee001803a80df000c04e80a3013e30745ce85ad00770af485381b508f5004e78887cf0bf60a3c008808d05060ae41338787002630a43804013811a16bc15c87670f621ee4037803b0026000c06c80c70862117c358871920663ff402f8d7d1b020dfc633426784ee099a200c0c70416100223dc76700bd004678887cf0bf60a3c046806f00d6004c007801107fe1c4c82c8db902f611ec20b87c70f76048c3cc82c505a23cec2a98559183a16cc1e787870f963f9410984a71a061f6418081bd188a1d245b987569b43027436a47df88b23ea209fc05f027d1ed616180590aa207ea3abc7df0eae1ed238cc54b0e31366e0868f729b271a7c35486490c6a190438f40e987a203a26c7c485050d35e602b83bd060e0e2240bc1ff102d2d5e0a181491f9e2d5a6bbc213041a26aa07ec54d0626119407e4821904242dc7ae42d785ae1d826b9cb35037a2a226b8c16d03e535be781857c9acb015c2994447888e0ec472c4d5f9bd632cc0948dba854f0ad41534d4986b6062269dce9907f1134e2d383e309a534c6231875489a70f8401040c1898603042694c41820e0fdc05e4c3998723102364c2b50392) (ReplayFast.packedGroup 6 0xda432c87771a96166c0ff8760820308740008101155e2ad432380030f6e11dc22b8c83175e0fa45588a21078a128c10990b719ea139c2fb859d0b262acc2a985751ee63b24086900f12b50406000811104d60fd41ee85c90902283c89085f519060b541f585df18e611541bb8ced0c02007420a81011fdd0fd6304826b02220874396843f048a0b445248d570c6608341fa85fb17c22ae4343873e8c13000c088800108ee33fc22b8c8307d20fac1e290b709ff0b9c145843084d70444000874b182e09ac21584e780061d2c23b90b71eb50446000845d057a139c1ee85c90902320c5d781130222200c87a80ce89cf0004268839b057a08742738303087f13fc5608adf087e28bc1e684a50cfa084c2de86d289ff17ec5f08ab915a2289c52183cd094a084c68144e787361cb2268c003057a11743a58d0d0b26214c85b87608737000c15e845d08ee33fc621839b0bd20f1485b8f0284d7000c03a807304d510fe553862115810fd65538ac115ba240c2dc84a31a0d0fae2e48c5485bb000c2e585f505ba412a1cdc00319fe11dc2cb859308f2412a1c8c5af058234321b2c10d09a10cc66aa8ce48567026c228428f86ca3782142c64b147e050a10ecf11000229d410e8727048311dc28a421d800229bc53a8a650e4e299c1858a7508ee115c6418baf14e21a1c534841f01c500067888000842b05dc5f240b1800619541e3854908fe3e342bf40a7879e028c6308c308003000415980a71556299c5578ab512b6191c2a48461057e3e8c47a89c5021e05e4058826d04e2419c51040b1841a20643618d5d1561029e19887310e660cc400082b307d6029c147800105660fac3998331014e0e6c3b185fb016107ae052827118fd02c64b0858d1395029e1e78a4907ea2b644b4890315a628bc0878215042621ec0538adf094a06f480782990aa6193432886a30d2616c46f9843e814f000c1428a4900460ae42ac81eb043a1f8c12080b1014e3c2c1c8816714bd0fd652487290ec6043c1e7835f042616dc2fd896107ea2b4425281bd0656193414c43f5821e0f3c10e83f51e3219d43248603053212ee25081bb14bd0fd604e80a11f420a14439421d8b3e168c10e87611db2297a1afc5fb144d0cc600082b307d61ccc2a484611f460cc4562895f11f227240bc80a5172a18fc33e8fc3077e2ada198c0010a9211847d1873305660fac198828f95b225a44e9828f02f2139a198c3cf000215242308fa305660fac399839b0c120d7c3ab84bb04e212842518c7f014a1d2447f855903d6171c1ff881d066213fa1afc3c70a921fd41688baf07ea24041af8d57116606f402888ff0a063caa3abc9410b1a2352304c54908c23e8c1cd83cf11820fd44d185b70a2a11ac64d8cdb058a128c6ab89ce87eb043c2a484611f460f1c3fa8baf09de0d7c5d5805104fa18241fa439b939a0e6c63f826d04e2419c514473380020afc39880010a920af415983eb1a361ccc4e9897110f63ba41818a2e8e670afc2a482bd1a361ccc2fd8961139605e410687570e7e289c40c82d120691d5e1e785b7097609c42518d2d0ed22b3a39fcacf1362289a399c2bf0e510fae5378a6b14ea25441f588e70b1a26d42d782b90ece1c9a2c6c179014a3c6433d867f0d4a190411a82370b1a30021f5c727057f15241e38c4320b61bca159c00105662ad43238aaf071a2acc55a82bb0a920f1c16d873b0aa6157c2808ab10f2616cc18186e307d62882159c00107321ccc1598acb11f21a74562838d15922b2c15d8549078e118416d873b1f46154c28089c90f260294181863d0ef22892159c2b31206043c15f89d3014a3c6463f867504da192480a8661858a3cfa15fc2bb0b5e1dac3b3887b042a2b4a159c73f05761d5c15f8763021e17ec4e580a518fe09b4159438d80061e842a485590cc215fc76483c3071a42dc3c38534857f1d5c1e782bb073e0afc3b1876b0bf6289c5688873042616dc2528c7d00191dae1428fb88ec717ec47d4757879e0aec2a483c708c2149416d873b1f46154c2af8501060630a43a48757014a31fc3acc27504e2215a3abc9cf1346233c42485b30f2a09cc6f047499202230482f88d48e7f2b643948ad9079e15241e384610a4a0b6c7d18ad70abe27341cd8ad5041a1e6c78c4733800229ac1e78a750e4e29d453782bb0a9211842928fa314e626d425283030976284234ec5fb15851986001874b0ab2164c2ca87610be2297c0c281551fa50e660cb85930f6a1ccc0b3839903ab075486f81ff0be50e6600182c3032e3fc439985950b2615643b08185038a3ccc2f842bf857e16bc2a4855921f615fc1cc90d08c1300340508fbc8a4b0f1c2a48fec87eb20f4424883107ea0294273ccc717291366051826f18fd0f4e0dd85368567272c7b78f1905660b821c1cec509fd0c0e1688f3480033c44000418980063df20afc1ff1a96111c86940ed8c1a03b452f400180022a745538a6515322a841e7830302be157c6418d57048613bc23582c5154a287c25285b71c1e1a8c32681890a021c1484a895883131294351864d07a606220afc303079e2a845538aa30946140c2d9815f154a1a8c36986030312193433e86db0aa613bc50f83830be217cc23582c51c1e0f4e29282948707167c2e48a9b1f86175404e826d04e23e844e143038426083450f8a491385)) (q (ReplayFast.packedGroup 6 0x9c440c878f158d0e0e29f85590b8e12c41c18a0a8f1f0f5c23b8f731eb604347a146e588be16b46868f7513920f5c23b8f73038a10947ad8f6500c2270c42482df00ae09cc0638c668c2f105c86789a3144a05e423b8c83084a28ac3dd85031a590e4e460839311aa23e41068271103211dc64188fe80cf105c86785ad08be3dd449988b312be25041388477190610944b2883d0a06027c64e4065a10603dc049808308e600042d6845f1eea105c867878f0f6e0194033810f0c2e0f444e38abf02f209c48454617821e084c3e68591119e2b6c27bc17904e22062033c8c111ee0e4c48083d100cd019604180f70002105c049847308be16b47ba878f0f6e084c86787b9021e01941e889c702f209c440c86e50d85019608782130f9a13dc03284bb84e609c442440658426185c0bc806509761fb230bc617139d1ee629f8559118223dc1c9827107a2019440c84a10f7a23fa3dbd0cf13462354511820d02f20f443e68a2b094640ea3c7d0cf126622cc4ae8941041a0f4413887cd12ca128c2818c21055d1da60de83d708ee3dcc5f1810d06aa0a648068f7a8e3f1f3435f8591894a06f42c846bf90f22b6c13986178946140c27e439f837a1e42041c093000216b422f8f7501ee25444738083136a05e41cf8a6b08ee320c5d7842514e228443dc8605841620621cfc9b50002105c53485ad08be3dd407b843707a218142f2861721060e7a30bc95102f215643fa8a11041609c4032881909421ef453846059eea3434181839e810700042d6845f1eea254420b8a690b6a0ae44008a490ece34343db8865142229945398057010629ac1eb84771ee6320c0868a710a06175436e861702b204c2041c0c70b6a0f441ad808314e2320c23586050879024e00085ad08be3dd420b80f7057e0e6c21282bd016e0c7c6868757073e024c10686bf12be21c455b8a2502f209d476588190c6e2b1c32187688d7f083486786bf02f21c7c1388ecb103218f431b86bd0c861e3c252901d00ca0f4454d478f90f22afc56d87699aba03ea38fca23143e28b41e88e9d20391afe10690cf107a25744ac8967128209d41e884a506b63e5c44587910d1e1914221829301f5024e4e389331386272404989a307a24074252832b0d750e7e534895114d626d45398a1107a205e4033431f8b5a1e3a07bc0f70e5109f613e906681ef0e7c4e68a6f00020c7c47e842501ed100614582e681ef00042d6845f1eea258c20b8abb0b6a21d413a809f1e82327431e86370a021af432484010bca03dc56a857d21f6154c70b8ad68803000420b8abb08be08342d687671a1a2a8456b81bd21fe0f6c0868ac51b1e040218fc001082e2aec2da845f14de0e7c4e6820d0b5a0afc1cd8827084a0af45508ac512c621d468683d104ea2b5c0de835b0f22129c56a855f190613bc235831f14520274200439f8e5229bc1cf8213057200042d6845f082e1d9c686871915762a8456b8963037a02dc47e83db158a0f5c23b8f7319062f8c0868ad506aa129c35f852c87b70d6c1e8810f0fce110a05bc45f0e3216b415c8767073602dc38f81430b3a0f6c3b447cf884a21ea1dac3b510111f360878c831aae11ac1628f0c8f9725848278ad08f8f17ec56746e59aba2af2329cffb17c5020e1ad85b50a06175436e86e50cb6181c04183848b23194c2c847338b9212042fa43918a0243ea160c5ad08ce02dc16083910bd2379c2a4873308660f541fc90b50e92050a0afc15f01d90e7e15c839f14511f160de88ce8f87043c7304795821a043c3ca8aca8f7b438c2e383828f77268c13a88568f73219413a89b48f6f2194139839f14211ec625085288f370f44886479587ae3dca3c9c1bd1ef50fae24083ea87031b1c0fb437d891201da1bdc79307020df41bd8cb48703398c1c08cb88f2732ec73a837f1cc91dae16880230a791da6846812308fe17d22b7c5c9091215ba3abc2bd06051d2684690eb02451cce05b84670866371489083b30de11cc653a839d0d851cb609182688e3f429c7f590e4863f11fc18f46c585a601da32cc179104510062de8400873b0e744e9431f88ce16b42f4831f2146050a1cec17912d10c7e23383f91ed2050c1ce8031063e048a32ac21d1815000671480008c13283c30443b9859e0ee46a945318bf6272a224c449023a089429840e588ee0392141c2831125000e0018d3a8c1f000c3074647800642e2269c00309a518ce00189e68153000c054431580060c520c9c0030325182600188208bff000c362440b8006102a2fcc0031f2915d60018cf48447000c111453d800642da273c0031f190b2e00182ca88ab000c823443f80063f521fac0031ea90dde00185fe80ef000c03b402180060082171c0031d3109ae2a580f6843b0294050884883ff11dc7cd40019e220002080c4771ee63afc2284001800204040ff8ab50482191a0ffc0010202116c13581ff0002040413581c508b615247d18241043a0ddc1fa8ac115be240c4e983cd094a08340528dc11f8609b433d86750cfe188c32486030c821c7c2de896905c628ba1fac5fb15722b444e583cd0b6a12941068f6f20461b4a1bbc00102020904396426b800604042a4800108b60af475785e92162164c429882100020404120842a83ff120464183ea838b000c2ac874b06d2196408885f9038a14f2088c5490ab2) (ReplayFast.packedGroup 6 0x1d7e12c8e4e8e8f023c05c80330e611d0e700806c8e7f2e240fb4731800a140426a84cf063217e2187c30f1fe91ca638f85828e4f00142808311062603f426684af01511c7e1e180768443129c11047198a121d7a388c4570bd11b9615890428d7f001428085e5037e15f41d6807680bf001c02f46538ba210c220ac3d5082918ce14383b10c19120e1ee84828c5f1dcc2be461b9a9614e230bc7df21820a1a306c3d708b21646059809108a5130683f8f65226512ee2f2857c87730f1403b439d8c660fe21c9c0371b610db6239818e86d7055403b412181220482168c7c31e810b0623a844d188e310c1b5836d16a10ae616287d880930f340528048854b09b47dc42858fd21b82141c3cf1fc23d02133c5490b9904be097807b026509164b8887282c3084c06380fb02c2191404e8284842b06ec0e0415f858a1bca098c15700ed00067888000816f33dc7004067859e1d846a983b9029e1cf44f740658ec20b4c16a853f0815011e2ac853f02be1d82000c0010b5a019402382b1059e347c553806712d204f46f3890300ae025c4f7810d016e274c07b8a2f19e640c443d40f7859e0ac42e58baf01ee13ba05bc283008d025e2ac853f0ef61d847ad859f0b36099c15440678126011e0328ad9000229d40238ad3016e25a40338903026217942f382b913a60e741068097042a2b7c25281bd1b261304280857d0aa6403c7a4810f0d762b2c1eb8c3c842b240c53a87d10fea07145178acb021e1824560846d07a209141628c96812f29d4106890312d22a9c02b82c115be156410a8acb07ae025c1c18add094630f4318866f0aaa06ec306857f06aa2e0210ac7f5145e29d421b8214826301940338903016e25a40238ad314ea2b640008039154e04c44e9839d05822b7c3fa82a5145d0b061068057094a06f40f281830c5e0a6435b810d021e14b456583550ed90a9601c8a750a7e43845658215848603b456e8ac1094616ec23683d119b504c603280b712d2019c4818aa700ae011c5698a7515b200044008a4910f60854517815b1596043c6a081311582186c07686bd203a2b7a033c065016e25a40238a7515b200042d68467057a0c7c01c8d0d154e2b7c03389d3073a0a943ab8a2e854b06f40c186e1058a355c56e846704260a6408685bb054a2b2c1eb85851b1e114c4df8710854b06f4252901d06b61aec7d2879083071294326864f0cda188c35e84c50aaa0dfc29640b780ca011c56980010fae209c6088a2f0e7a29d45658903021e0b1466b86510d261f445658f450c122b02023c06514ea2b6400085ad08be105c8418f75158228bc4b48213008e240c3ca80b70572274c1ce81831aae2b74251824515960f5c23b8c3d1eb6193487f8ade848b355c56e84a3042616f41e88cdb0b2211ac7ad8ade8307274c2d6845f1eea0b14398826f0f9d02de3ca84171582117c2d687671a1a2a9c56f81bd07b60a64565864f08ee1af4329404780ca29d48418a2f0426000420b8ac10b7a16b422f8f7515b20e6c21282bd016e2b2c43d8d0d13a60e741e8826f15be3ce4252804681ef0a94486406580ca000468f82cf1aae03dc09e8183048a379c3b185fb12c22a7c56789cb00ae128c281817909821aa4449863504da079440c81bb041234aa122c28300c9060e00080650e5204f616782b10b5a117c78185e8824b3a6c08e87d518c903de0328093859e1cf2032c0f700ca024c12287f505a230443a387570ec617ec53689610e7e272c56884a30a0605e46c984c08127024c03280f70002060c09287270bf604f20cec3550efd04f64b08ac31aee289c4e5839302f20f5c22c8271021a3e140ce858508a61aec1c183550f262b42092c065012604f409280010572200401c869d042b11646278432830700043eb869c827b024c03280f700020b0409e835f0e4e1d8c2d68467057a34342fd82131586272c1c983d704e204343e5858506021c4209ec7d7104e23e2049c06501ee024c09e82450fea13bc2a98c110306292408785fb12c21cfc4e58ad10946083480741838eae1d8a09ec09300ca03dc09e8183042a043c1af85fb0727084c4b089cb04e205e40ce8d5d0d850856032876301ee01940498183027a0d7c4b884bb00020af401c85ad08ce34342fd896115a22a7c4e5901d19be3b2a0cec961159e1d0c4e54183827a024c03280f70002209c3b1810f06be020c2a590ef0976084c2fd8873159e272c679881900a2085209ec421086e019400082b9100204f44f2835f033a03dc049880100ca060c35f810f042616dc1e8871e833b14fc06680ed03390e062fd8872833b1efc30b40ed8ab216b42e483d50ef617c486980ec8307060c000413d8572024c03280010b5a152c38c835f04260b0409e83930b8e157c6418d570f9a0b6c16983cb033a0e021c9c2b90002152c066813d08420194049835f0582200407b83930d7f182430bc5fb15710e4e08782130b6e0f4435f84a50bf61a8c54f868f1d3d04f62a58559027a0b6a160c00100ca060e40082c10ec5024e032872681070a2c7dc406790020b02032c0f70126020c23980652106000403383930c2e084c3728183042605e4138822f103218dc32487690b8e157c6ab8277058a42bc564476995b62b1c87f83d71b35060e0c1876913911b962d6845f1eea105c1c1878f0dca271a3c7c21302f2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x273205bc13d015614041338530815702ac0538d63072502ae28080ab072e0e4a055c1610726029c1af80b704e204f4841823912ce24040558aa484731404053813d0726058405b835f08be082c2a382390b5a129c1ed872709fe44042f484171bc61afc4ae85530aca11fc894909717c6257a393c39302c202dc105835f0472129c1ed80a708be151c09e85ad0a0244042f484171bc61afc47b85530aca11fc894909717c623e227fc39302c202dc105835f014e08e425383db04e2420c055c0570a8e117c18c842501561ac21edc0a708be151c09e85ad0a0223cc4ac91010bd209dc6f186bf14ca154c2b2847f201e425c0878be315390d7e09e835f0bf62b421afc161072608e4031c0a70a02151c188813d061a420c2fd88fb12c22a7c8808de300ae42ac0bf8e2903a20664334806314da06f465584df193d02de09e8161014e0e4c2808547062216b48418005145a250446a8a1f215605fc02b806300420d7c22f842510ae027c2998091016e28941ba835b1902043c2f482b114210d7e841813d06bd0e4e09e8000847304f418688ff12ca058455180572106000451585fb0ea62b3a0b0c13d000214041338238827b029c18685090a0e04f45028d630a12141c5028501072e141c46681610a0e276c4678509140a140484189af072609dc6f18417137a24e42b2832513da084c84b849b07b62f8c4fb43938a0e1ec20b0c5070a02099c3d8413d814e0e4c6b18393014e13fc2128509061a420c69085070a121094452908314b2119c15e86f3058a105c09e8b1b02c22a4227fc0a70726358c3bc4393814e0e4c27f871988be152c2d68ec889ff0c3427f87ba87270c3405383930e321c9c138850104ce151c22f83190a0e16b484184250e7e26744958af700ae02ac2f4473f814e151c22f850102fe0c4413385ad061a1cfc45c89070bd244040e7875304ee1afc476832508fe06f45a88be312360d6c03d8dda8e7f029c280842504e2099c18684170e7e1d4c02b88431312031c03d87b28ea7029c22f85470b5a17a418c842504e2420c055c5470a0244040bf86bf064a0b5423f83bb1d7217d4055859b02ee3fd460d83010ea618f239fc5470a02440422f85ad0bd20c442128973110609dc35f879f14f20c9423f863716a219245f190ff021e2ba2393c54708be0c64280826700c60c4428385ad21060014470894d02fe0084212885f013e28d402b85330e8e02442f491010d7e0b5423f81568e330e4c11c850109db151c83e4239861a151c05385d10a020c4c39387310866166c11c4393861a142428389252106296459f89990bf61c6410580a7082e2c6c0cb8af300ae04f454881bd07b62cac21280b7114a043467941978a02099a053c197014e13b41c9873e8a1b0b0c28089cf0a0614344e6439385860e4a39fc2c30a020004286d03f08d2152c83e44ed832e029c2808001072f152c27641eb88ae07aa122c73f03e507f60528bda832f029c186819703fa152c00285010b060f1429e86f283fb152c2838509072e09140fe8b0a872f152c283850903fa2812122c54b048a07f60f881fd030e28041cb81fa848b141c284908314b209c41058244832f029c286854b0a021de42d5819720f91de618687ba8a1b0c343dd80a709ff152c28084ec8727118c81f800084ef001428082b1064a0f1416582e4848b141c2848501124a02945ed8267060a2b82053ce29014d07ae2cd8276814f07ac28085d10002029c002824483d707ac2838509014e0c342e880050a022814122c325078a182429e84fe83d7029c0f5824508c6141c284830d07260d445854393861a118c4b882bd207e141c2848a91114a0e6c26c8b2a848b118c2838509061a420c1a88a5883d70c3405382450a0e14242e880050a0207ac5858325078a18243b584fe83d7082c13882670726151c19283c50f0a14340f589070ed60c14200821b17b507ae138871d0efe07ac1828ae91ea62b92286c8ed14f202947444393924a2a446288af2848b141c8418501143228f4470820d014a099c51a83050ba62f6a053c0a70a62029c000850d072617ec5568a6d048a0af426c903f08ba2b0a286c0a700020c341c9827104161f1c2fd8ad11ede258453684a7046206f431e86bd202e378a1c9d08306bd029e283830d0ef21eec3d8850121060c3428387bd0416151c0bf9101033217ec58282bd12e20e4c81f889f02ee11740538b26872714346f785471d5a0e4c85647798a0e0c343bc87b18bf627fa3bcc30d0f76141c84185010f7a09c46f185530bf62c1459c8a8b132624840de871d014a1de4180863d1fea1af43d847bfa20206623dec5fb14a91eee2fd8718815f0a2c05744498aa203320a7c2b10b8e0b3c4f780e51aa617cc0a784488f7312a439840af88ce0af420d80af16ad1ede0de805719591e562fd8a5288eb0f242c040b788be0f5c143845308ea02da186c0050a02157c6ab8c8305aa0b4c1864793817a14ca3c8c53d1b711e3e22b80b28eff430c05290248edb140413547698146352213bc5a108ee318c13b476385861cba217c5d1085d105623e8076873b00bc0198148862f120422c8802847314042a6823908ca0e7418883170e8e105424086cb10291cc6189912a873b119c280854d01fa439c056839c8633001c18c8731073b140418885ab000a13342d0859b0739) (ReplayFast.packedGroup 6 0x1e662ab87988e8f1d1c05e43178b920c5a07bc0f71779060e0bc818280cb1d2c03247e38fc62d424dec5b7223126d65dd85f092ff1bec15e897f188526be78d88191671268e0de89b88c0b295c3028b389313084c251847889fb16dc3ca4479879a13f2160c6fb08c60b0423c461788be0f5c4ad8617131126662d685450ff526561838000809f44b45f9404b8096013c22840dd81ba359a23dc47b09023422373c3cd010d111e2238534815b168405690e480bf017c37347ab88c60af43d5498992b61f7a4a8d08312a1260676182e48e5b12045d746e788c61b9c39646bf857a3892012c0250d7d07463d481d0847708ec32647f1926a18bc4dc47cd85861f322c3c0a50b0e1fc42ea472781261c9a4bfc3c5100525ee2408de892f317ec4a549738ab233e24b3c5fb126925962d985b714a9025e15882cf012d258e1808e3092bf257c24d83c50aee258629e85f692bf15fc86384e692b71cdc19149599ba22f624a8c7b10a3a151c5af910102fe0664476828b0361253622b844e92832b8c02b89848bf32c745968b431b3e2bd2269c5f909a51ffe53d835b150d0ed62af8c83076a1ffa49cc89b06b62212499cfbb0cd214e2495caf5165a0d6c5a141898a9617bc0c4491b8bf622d20b5c16b1e8d044e2e48dc50902044a432c97f12f626044bc8864921b2b8c1ad8b10920f14fc7f649019fd207522b8c2d30ae123fe087889a8ddb0d5437648fd8bf628ea47dc5fb15dd1f1e3e38a4b0b7229823e3c5bb0b7a2c82246c48d0be1000e3e3800291f3015c575481585aa046a3f4cc13102a1fa2419c3dd106523de7e18b1491e731641f646559ce2195473348ed9eb206ca3c7c59106e2380403980c3089d185e30b90b50f1d111642184448de30ef41ad87088c031bc45a1453b8a7614d42b68fda8227180408947bd87aa31921efc3df0f79239e2628fd909462d12470c35b1b191f4e0cc8b8d0fa523362998b7701ba317a45ccb79068a2f0a459c009033112ce5a4849e86df14dc29c84b306dd1a5e08f814d0d2d22962e88434913f2ec46828bcf01ba358243ac2131e0121ce27a8d168f0f1e1c52f44e9894613a223dc45907d5011e2ac85c9182e011a206c559008f011c2f841ff88ee10340ff847b18492196251888a90bf06a487d47db8e3e15fa36fc543019908ee36f85d4802308ec3ed83490021204656f8aa706b62b2a3aec30b10221d7223cc47900ed205e03a819881e7205c0798ba690af3f741d4857a8ac314147e343339f760ccc00f856090a731a47e388aa906f423c41b82868de32a4c0de899a8c2f34f481386170de121260ee89a0804b00940a4456189661582421c843161a0c141848af490870c1c1848ae28f5f1d940de87ae907b10b4636843486670ccc3348fbb00ea186a2b0c53f0ac214d22b5c5c90ad6407a41dcf19161d00f601e8c231bee03846c2483186b6226a1ecca3b14a60f6452b424d9b06397c1268e2c90430cfc711481d8bf628ca40dc5fb13290d9e1fb8366902f31dc07380e119c920561a483431cad20265f68c1503b23022079c0f3177d200e29e82e4900311941d147fb88be3b223fbc201039900fe169840a807b00f401f433b97d22fac19d8be68e6b1cd481747e9981a0cec60747e797220b821a6c7e706920d3466247e7999a0d2c66145a78a9a0332080c45702010fc628283d986122dbc63a418186123acc3c040f587e2169a001c00301e902c61e380b1093d000e020831308ca15341ec8815005e000c0c0805a8fc7007408d47d58d421ae46348e6920c50bc61eb87c305e2114a3e9c2050be51a1e18486868f9f21446f0458b8b160fb213bc3cf04ed1f362a785ab1c490a862cf90df054217ca2e6c5470a3a17323e5c4a5221d1f1e18987de8f870f5c82482868b1308bc2c485d4816b189c03640ad816a02b42fc47bd9dc220ca1b2c45b06c90df6245837c8cab1abc19f8c22843b087432a88c0827f3f3c7af813e8f77015c0de8cae8f6314746f7479f8bf627f23c2c2ef06691dae1e5813a85f70ca4723425784ae0bea1cbc51d072d0ec6167876a85fb0ec417e477984de1e7a037c14d00dd02361e3808c83930ad40e442578b92095a3a9c01d13f10c3e256830e85430a8440b473f858a437216cc07105b11c9e15d8a0689cb14443fd42fd85fa139218ac0410629088e6c582228c67152c35843238c1a0dc403980c30c6500d601a83228c2f01cc30b470b818e322c07d44899eba122429e46e788c6429c04882688d7f0af4145870a8c5f084c87e45a580e21232298c3ab075a17c2286c5b50b6e291227fc5b70b66296208bc117090611442d290748907045c22943db9ae206ca0bec00902fa1b9a1cfc06d08a10e4e253900e86bf0b54379430da1d6139c7ae427786b602da101c5b7183d02ae2d980aa836f06e40db8165040a080c317411389060f740898d3884730d5489941f1907621620b0c5fb11b904f61678d56816f084c1cf40ab8b6a16dc52340a79ba20e1a031c473027a029c18685010156273c28189cd0a8e018c0f886b10a1a0e5a031c30d015604f44e78503139a029c6b180ab027a230446780a7061a273c28189cd0a02151c18884a70b5a02dc4e1806308be17a4880841704ee378c19286bf138e26d42a98b5108fe2da45f189c880c702ac09e80b7119e0c344e7850300c6)) (q (ReplayFast.packedGroup 6 0x1d142fd851915e1078e07681e5103903b61dc828f03ca003c0bb82a101da09b40f182711f72313446b8a371286284c117cd93205d03b607682a1051e07940078177045e003c0bb8a370a32083409e8a1285431d14076c28f03ca003c0bb82a103c609c46268a351426128c36a842501d90a8614781e5001e05dc1178a350b660a82147c1e5051e135e2fd89d8851f079427b84d7051e200c031428f89ee07944d2828f04e61fa4425428f89ee07940078177051e1b74350902f0e8a233a27bc1e5001e05dc4ed850309463f1434f86a50dc619244d285b711860a3c139884b189a10044db82c50426335c301810d021e0f2c7b989d6851f26942db85d483cb0ee4147858903ca09d4138883f09ee0aec2fd8c2910b513de41f827104da224c00085fb09ee252a0f2c83f03ca0aec2fd89ab04e630a442641e5907e09b400781771126000418387070d4e1aa433986350bf624d44dc805718a60eec0f289070f8920fe1368fb9024a030a2c4c83f001e05dc00083070e0e1aa435286410dc61622144c629051120fe147800f10b217ec41f89ff0e8a145c6ab90f1119e0b3c7688bfb126a1eec4dc483f8bf626ac2db883e90b300040078177060e1c1c35286e30baa080c1ff89a8907f05dc150ccfd1f890a3e1dc883f051e0a841388275105e10940b042a1907e0a3c00781770542058410588590a3217ec4914859801e05dc41f828f0542058410588190bf61d1449042a1801e05dc150822f841616dc84c822e854305dc20b88db0b6a216442f88e2851f003c0bb828f04e209d446c8161105e0c2c20f84c711b62284353428f801e05dc15081610b6e17ec147890a8543231460d863d0d4a0a8426348c591b20c2c41184c711a61a9c82c867d0c42236a41fc3b9107e22fc139882d118a109443f48c5801e05dc46285fb06162324263841f0d4e231c450c67d0c4120fe45f85b7001e05dc41f88cf10bf33f4817483f917e16dc41f885f10ff17ec464485f801e21664cc853f0ab2217c4e482e6907f0a3c46244478b42111a2b1c55902f50fb618583ec89fb027c2da8c9c866705e469640ed91ae0294518401192da0f444b5400f92a2003c00880ed13621fa427e883e81db216413e895110b2020c00780110ac617ec23984ff0516224c48f89fd1322294c544907704e217542c386dd1606192c0768d73052a0b1420040ed95da247c4c880571666000429f833301da018465b8329162d216684189510022003c27f883e90a7015c1ad8cca907f0ee4239879f9a421e7c2ea86dd0c7217ec4af44f7860e20fa007c951001e1424000400f8bf6003a0f1c27104ea2162007c00f21e2078c0078c11002225944a881c117ca3a5c7b38093035e41dc000826d0516175436e86a10c7208c427b8cd110fe027c48244f79242027c88841e3801e3044008896508e627644ff84a3182225440e08be51d2e3d9c0d7800104da41c2007c3b90bf6003c3f481e3001e0a2c008889309ee25bc5778a7702f209f4106881904e228ca27bc9510002004413e830712ca41dc27b883f1326252c668827119f920fe0bc8057200a445435483bb0c82241c5fa8a571b26285227bc8dd124213dc45a41e38022003c239895113b223240f189ff0fd3157c28b84bb1851078e239893500ae0a2c449800113720c1c66886a70d5219cc31a8c530776241c46781bd0112078a007c5fb001e259c00890f304ea00444d88d570e8a145c1678ec300c213cc45a89551296027c2db8c9c801f17ec4b3801112a2260437284ef0fea154c000800f060e25bc43f87e91209003e0078995107e22844338d9310a5265613a87e9013e264c4aa85b31939003e49188e9001e22d24c0c9650f16175436e863910a222d441f87791295259e2398011132a157c6ab87450a2e12ec1678061130213cc4b349958bf6420c008847313fe16cc4ec884d12a226ac13985d50dba1a84668800092bf227448f877914a5200e23989db0e8b14fc3a247e982f209d404f8851046e1b7431e85d50d4a40aa393c96f1dbe2bba2b1c50100c614fc83e43db82f2015c64c4011a10600420f6c4170155009e75c8f59004e1f7a092c12105cd030e1738e851391004600885170186152c3d082bb17ca020c39d8705180e0f142ab856300ee0b9416683da818700442af812480232544061854b03820aec5f280831d2e301c0d986b100020c6c0ab85590aee1c9c00f81ed0fd2021400841578f420b6c1e280f98a7a1cf2061c0c312a2174409280f90242100207cc56512be200c21880f9024315941d840f988be159c61d82e505ce0ac40df849b09ce17d42ce899507f203e40908156932b18a40cc88ec92bf15cc4ca845f0d6231244af49958aca10c4401c3b11b7104963298125185210042f289c88ca712ec2c083c507620b92092c9510186194c22f8995139a11fc23e849b024a15fc4f785e50842200a4e6c45f0bee27242bc849e939315fc1e283b0932b1d2c48383c509362582329c17b0ca50ee628080e3a1f6018a061cce912a2174467f80c308020fa416982d50771030e072847708e6115c06185590c2e038a061c0e508ee115c2fb817b136a0b5408d80c3216a1f7c21842a189722652058c461016105ce0b982a085e3116417847c388b21f0a4dfc5ad1b110bf62d082fc81bf179c06f470b8b7a1c2a076cc1701d9) (ReplayFast.packedGroup 6 0x20a440287d105f61ebc415453b92522a4c596892b0c02043c6d94509830e2542281cdff060a2562140cd6905010be67e683af066a0be422644f791f2263a27ac6e917f606e2187cadd16422c3c6ff8af881fb1534255841306d214ea054c0a9095e1cc2054c30f015203f226bc5110bb5131e5b884c6890b3b9c09a4479925e02945884475961e02944964405930a029445e43d98a6613d40ef8d2685df1cdc17743b9917a027c42340d1821e27ea035c06b1dc203421c1c30713a23342117c179045d0d8e017805a866705dc6d0432b9c3e38841a1833a85af016c40042af8b960b5c20642a18066063a125c2bd1e6d08660de818321fd048e2a18469056e2f1409141ed88e600461dc801104da356400941e587ae03b624290ba8023004c07685ad0022078e23482bd01fd0496167912682470da423840ed81da004c15f801080bf1eac02f8122802312e409285ad00260af441384671a1a00446f3800103c6320c28b855f08e9078e0f185b70baa1b7435081ed10a2079483685fb0e4d07b6467906d09ad078e25c85fb043226ac50a894b1aee26ba0c4c2d505a614f4205859b030904962e88013002204864b884348023004c4b882bd0ba212e423186f30736379c1628001024a16b441384171a1a0484329851703da175436e86db0d42190c0c481e3041621440f284a520da004436741e5933a33444ba41e3919e41b44db884b0efa27520c4c05520da40bc4a181791349049637982d505a61bec4b88125031225fa092c12102f610c2076c01312e22292009c1250ba611cc0928e1b01da079423285ad024a004c13885b7097215242108ec901620a8446784a50bf624d44dc81bd0002078c2a490ef13fe26e42d684651d9224d40de84a507ae0fac19989eb0d061ab41948c2709d6154c125857f080a0f0c2358960854303b4092842105410796092826d01da152421081e5202a0b4c16a82a38e3e139c2bf41e5824a004c13880ed0162079446784b90bf600044f08935137233841848cf1037a0f3c4f587f9121e27ca0f2c125002609c40f280ed097210841c68609070617ec00089e113d61a1c4ff40138026386c09241c58a86064c88e40138a06049407680130b5a11946918023038a0a862a4826d00ca15642cd853506c60a3e29e82e6838b17ec25c8a571356285446e8219045e252a009c0130a06071425c85fb149a295c51d83cf19c20002009c503038a03b400985fb149a26ac46e858d1475004e210838d129624fc4a28931116225240528f190c1219d40098946838b140c07684b9038a17ec4d588dd147602941ec800083f31d2c2ac81c50eee16842cd82a30ec104960928509027b12e4000412588e603b409285ad08ca348c09280ed1a3e0a3c0fc813d0c6a0a842db8978854304f414781f90c6a008c0768125054217ec2a490ef0656182427b82ae86570f5c2ea8c9d0dba0274350906f02750a862fd8954851f04940768d1f03f226f4011813d03f2049425280ed22320a842fd89b908f2078e4f981e30c9a0cac1e8828e88f30a842fd846507ae3784199c64b0d721fc40cec19d1ef50a862fd89a3126907e607681250b5a07e42a887fa83f304941998417054216d42db81f9128d0a86092813d054203b2199c0ed027a049420b89a9054311941e385490afe154c3ea8de0824b049404982a1027a0ccc23c88fd041617ec78d897c88f3161c302433385422db415091190b6e17ec2ea86dd0fd6272a150c12501da058615882cf0ece164c6a98eff0be5049609e80ed024a154415d8503054205842db820b066617ec28c81770b0e1fbc53e81f30376182457e84fd0baa221c36e8fb50c9643da199c3330bf6242a199c20b0b6e12942fd84790e72182448a41618542140c19981608543140c09e84a5223216dc2fd87750541049609e81250b12181431a85fb0b0e25f231acf1b0bf641da302c16104163c6c48d4589827a049401184a5223216dc2fd82a193c226e46bb8479051f18244f5412581da008c2e88549078e15fc092856505161e44218413d81da04f42a8828f0b5a1194764428f827a024c09e82a1051e140c2fd87a1160e248c546877f0c122c62281c0b101d908560bb8214854304f4467828f871a03b209ec13d051e0a84281881b10a207e46f0450381da347c2a480650ab216742cd85b10a6a1f3c2bf838b027602742fd8c9d12a913de4c9894b130e1e6c4c642a1851e03b409e84250a4a01542db85d50dba18e44288715108a027c45d41f982f207e2147c0ed027a347c46781e5038a01942ac859b0b623f440dd85d50dba192c2fd81e3919226ac4dc887513e504f60f1828f0542025c40d81790bf604f430242a1812e233a147c28f03ca015428188bb0b0e260a147c0ed0a4a233a0f1c1e3051e0a8427b85fb0b0e2c1a27bc02309720ccc2db84f70a0618241c185870baa254c43286dc8a0716dc3e744f7838a03b2199c58711f90a860f18023119e44642db8609070617ec4f089b913d626244ff428f90fe05842db85fb116a0ccc47441e383c6079446780550b6e175436e863910a23b344c141e58a4a03b20f1c0ed0972000429288cf122222ec47783090cb107261b487030392168415140ed897211cc076401d803a0472076c0ed03ca078c28180630e8a23ea0f1c0ed051e0794007817703c6082c138881911f6))) (q (q (ReplayFast.packedGroup 6 0x28348418a61041603045a090650a4a2be4075805702422a540878cf307b9048623980c11682419450680250562048457c86df161e11d48418a61185222b435a8adc82430ac423980c1168241948418a61141a082c01280eb0b5a117c68640eb86f22c3c23a8395046a2dc431f84c50cfa162a060c473141a0094496899f0b56151c10b8b45095603ac1588cd50a9a117c57c849108ea015c29980c1044a024437c40eb81d62cbc012892d210629842398a0d133e2a54087812115f2015c67988ad084a2cbc4968a95021e283458784750e2504860758b2f004a24b40878217168a0484590908314c211cc506820b133e0f6413788ad084a2c3c23a80491e3219d433f86490c3e0a640ee8f86842f03ac597908314c211cc5068025125a267c10b8a95021e18bc326863b0cf21de44568425161e11d478c4217933e151c0908b21004a24b40758b2f0b560ac466a854d08be2be4587835b0a062b72090c41f01d62cbc2398a0d004a24b48418a61115a027c3bc863f0cfa105c41d40eb88e62834012892d133e420c530812101d6085c7d7810d083e2be469788ac81d716ac22b81210a823354255836b01d61bfa1b5caf906d6267c012908314c211cc506812103ff2c840ff83dd884a22b20ffc92d0ef218fc33e8c5d161e0f5c0ff8f7315f2043469741218b9a048422b8473141a0094496899f15f2015c0c1847506d63d4c1ee8061176a1e3c299436b961e420c5308473141a082c012892d16421f1c1e68add060a01246818177057f128438d4183933e24b457c805708ae28341eb852f084a22b44ad809f0a65048622b82b1207d00961d58121057e04844cf908314c2110c5a080250c763b2c13788ad084a060a012c443098e2c841b584c9161e08a45a0906515f2420c530820b0242118c15e86210cfe19047d68235115a027401244c98242118c15e85ad1a190dae326899f168a0dac6f38a94898f110c5a0822920ca048426384c9161e13e48418a611f5a107c45644f98c7a18fc352867d1f561312264c4170241131e20b839488870484187c46306a1060e33c841f061d048609084c9168104868418a610886267c2638b451bce2a540de8473141a082c0908af9057a41941ca81831f06132e70486e08993110c58784c7168a2cec0908af9057a16ac2a38e25165e377456e44c788862c3c2398a0d210629842688b2f1dd225c44564443857a16b42338d0d133e048457c8473141a119c5a28de7152a057c8418a61041606f414a818306a22d02090c121080b11a415e85ad01fd06764cf81bd141a082c1eb84a520ca30f432686bb033a18ba1ecc92d07b20c04189871d161d0f664968413043e05dc5978f39021e0f4431b87ed1e0a06ec3768442875711cc506436b841a06f40af829484f311cc4e9425b911207b463c424f96022bac1828aca841302942634203a10634820cdc3ab06d503560cd827b01aa07b44a8820281ab09ec146828b0342066c0d184730412093c06a41db87b221ca0ecc00921ad035649e88551d2e035413c81d901c2096c27c41d9927a3a5c0ec8dcd1bae377c0ee8c890d9604dc5ff84051b39076649e8e9703b2372c0ef825b190d076649e8e9703b607646428dcf0d9604dc5ff8d97080b0a4c4e04279818a227c04080c5113e1f7406d8bcd03b22f2206ac93d01aa101413c8198880b0024379805a84f308146b740d59d2e09e42028071040a3d7406a44058332440c00d90eb01a5096e37986ca849f09ec74b819b03810826146847304f63a5c0cd8209038224f2104c28b04f62e3400d825b051a11cc42a8e970342066c0d184051012093c104440584f62e340b8819b0e3611cc1468a0d040614144e9424f880a03844044203851a11cc1018a08841302046bd420383460684104827b03da0a34145819b04da080c20242098346038a101ce97032211cc127820312a2213c4d681c1126e202407085d50db6190c104424f94120c940e08def0da213cc49e420984aa093c1048213058a34644dd440597ba02046f543b7880a24f21cec2bd213d0db68418759210628bc137887a82ab055421f42b7903e3d02113c4a90a2217040cd83b682d318e433b8226827b04f423989c6827b04f48418a22827b0adc09e8abb02d22af42dd8e2914d20db44ae8f111582378c2a98559157e018c25381bd0f2e14a21b6c13d0a122aea17fc09f02b63c9a15bc13d157609b48418a2304e22b0428f8ff6844f08c42c78c30839b06f484e8f4081d714740758d0a830b0a347dc41698abe04f46f18aba829305a4113414796a21a3417f412391722f0c0408d5e81fb05240a28091208100be302851d02ce03f42898fcb005e1814091814708ce06a44b8883c81fb181407e82011fb60adc7a840fd86da14fc2bf8605035203f401786eb1b863f6a07ec46901fa048c15e839c81fb11a4017836d0c0a059c2d584cb207e13246ba855901fa124c0c281cd0ef616942fb402f8c0a14740918033005e429a302d0fb06d9174e3348e2b0af50db66f3909081d7059c0e680eb21210cf62e9833d06962f52091c16706d903f609183690d0a03f22edc1790bb515362d5854c8bb711cc4d945d39bfa0d145e9454d8a9a3a82177c2ef0669163612980e1067e35fa016c02d05ad162688388468673197c21842fb8036001c0c7406980d2006419c8005009a) (ReplayFast.packedGroup 6 0x10fc156404b88b6012c0e4845b056a15245e2844c83930724036421d86aa085e1dd8708818709b47dc821d08e6085c0128a090186233c252908301b232443c189b304da0bbc44989c11cb6084c79b85e505ce0b1416a82d3212a1f6432685530cda15fc668871f05c1085e28b82168187030c15fc7450049030e13682bf0ab2030a15fc55908e6280c10e8a090f060364136889308e6241c29f82ef05ce0b54169871f0c360b841aa8b54843b147410bc4730f0609b4103c2e905ce3a1425d82d5040e17b4205420382ba026410b820304de09cc2398a028407420c451878b08e621320aec26d02ba073674290ee82bb420c10b8473039a07d41368fb91922224c50e90fb14c629742ed89b302ba00941b68edd0a0a364c06082bd043d07d684181ed1a4107360e6809909d9073604c908304da062c75c81b70f7220f20aed08304da057484180990bf6216a0dcd08303da218a0aecff710c502660ae824b013209b40e68ff7107102661368ff7013207340ae82671109026615281cd02ba09b404c8ff7108d02661bc81cd02ba092c136805708e613d410b8225013222a4239885500ae0de443d830703723d6401483da837311cc0dc82890016105c6628b83068a0d3475a8cc08133092c2398057039a09b41bc84f5044a117c2d6815d0e46420c2a383251bc642ac0bf8cd506221fdc171802110d63ae483081b709e21d142fe81f5013222bc17888310f6d0736239824b2106004c1018267001e432c0e6415d8496420c0ae841d043e11cc79b82bb058209d4139835d017a087413382bf001d0d7620b815c8583420c0ae841d1e6e0aec2398c910496087c136826705c2015c27a82c085df0db44e942e1a106277c1378a388583105c112cc790f2504a68478f5f21b633ec0948d1282bb0894136815d05d10afe49889a517f63592112c24b2106089423982bf002609d44d68951039b00a40e642bf842e10c41258217043e11cc84182251366027c525802504da117c51782ef06520afc6a7850514ba06dc8558eb8857f420c13686af036d092667284df19a5089610b827304de11cc4e9826f04e6085c23989f1018e0094125821f065210c422f82ef08e6420c1368fb9036e32441338c071bf2277c02b8c6a843f087c137827308e6234210fd08311ca09d423988be843b028404f89a6842f09b47fb40fd8be2017c2ce82c0819f301c07e4095819e02541ef41cd84da063e84181b68297245c19489028017007c005818e806f17041ae814b09ae139401b862c80230734008818512f907360e68b09002225f40f68509160507360088c1112f9004600887f50ab23c446f18b0903da2c0a008cf11161200447148a7c802311cc4f0820d160e06f414881d700c6004458190830a1e378c28e8a3b160a154c7548271094e073471e87d905160b14443809f0de6242a10ac165040a19720ffc4890ddd032e15d872e8117022c1fe86d70195079e43e888e833b2d942f441839d5212ea075c71f068d03061068179205e06f428c869f04da192487b82e08023420c0084049843a21bc47a809f138900960248a95059e1cf40124049818200941cb804881830eac0128b4d004a01242a7831f161e0aec2d5907316761f34597839d15f22b741828ddd168a13744b9855b0ce9012601280490a8a20a4032c1890e7901261d58b4500ca2c3c02486bb210629841098b41004a2b7418480c11f721c1413685531f0608547a440c196822b74184908314c2140463a86a70d5219f43208fad115a25c4405892c80930eac31d8025210629847d6804880cb0eac01287d7165e152c18f892d021e01945a68f3e80cb24b4012908314c2193431d87790093020c4564025a10629844cf8025125a01240758af90a92347c54a821308e628340ce8b4103062cbc0878065168a12941179057201d019602480eb15f2347c54a8025125a420c5308473033a2d040608b3b141a060c597810f20ca084c2a488290c1201942ac8b210f8e166c29b846d07a206ec7898f0d04921fb20cec19d00a201240758af91a3e152423280c1004a0c4c1d285a703fe087c5b184130aee33e43d481e683ff03ac57c819d00a21524024846506260e9440083a7004a030441480030a7a1824219810705cd06762398a0d009203ac57c8025125a030459d908314c220a409088ad033a2d0428e80a8833b11cc506804901d62be468f8a950a92030459d899f004a24b48418a611052060c597810f033a2d1430480650ab22c842cd85371e8a06ec34886230aa906760de862f1f1215520c1c465033a07e45a240eb87560de406080eb1682151c28e907c8243027c3bc815b090903ae0608b3b01d60ef456e40eb84524194687899f004a24b402b8389222a19bc280866d21f6239a024c3ab161e0094496908314c208a4105847501d62c843e38fc3079a012433a817720ca2d0415f860281d720a430440c1804a24b42398a0d01822d0483280eb168a04845878c2b06122b72090c0eb168a11cc0608b41133e420c5308a0d08be048420b8b2103062cbc0ce8d1f1529060e2de83d1032e3f22090c0c1168203ac5a284a508e641944cf8025125a2be402b8121165e0d6c6878bfc82430094075847301ca060a075c47301822d04832899f21062984506820b004a149457c80eb02422cbc20b81fe824300944cf892d08e6)) (q (ReplayFast.packedGroup 6 0x1420e84af095200542118771095a42f42d585a30b36393c0188099007600f403484df09b602b406d8bcb01222f7a056cbc1175a02461028fb3033101a6002859b08e6005421185cd0b56168c7278031095a42f42548019214e086a01ec1e7008600f402e8329115622641ad888280bb2e1403d8bd4808721c443c835b10d900f61d0807f00f232541fe8c5e807703cc0f38c39007601fc709403b80760ff41f9403b80fe1762019c0050b36005421185cd0b56168c7278031027234f401582c6802b151c00284cd0b363bda002c5470b060c3c00a84730032173409c803d008a01a4002809f1b45001609c85cd002a00f4408803b0a8e010c22f831900ba105c1888eb508e6006404c802b012200145e88b8f18820cf2002c03b0086151c2e6845f0632017400c800506ce00ca002c1190076151c00283c5099a166c2ba40918272173400a881100320114239802b0a8e02443a380bf06960d1419e80e11b0d024603c85328087006421881190032005401e81390b9a011423980bd18f20244034803b0132151c2d5848f07f602b407080c91596093c02183451a8e338c2088d4c81932434006867f0c8203241ad89df18fe1de43ff86e514710326006867f0c82233c63f877901732a5c3728a6280872bac59889fb1596093c580846f06b2010c0fe8695041e0842056cc79017a344424b82bb00c208944a084f708721d340064091803200542398c79017a04e42e6803d00d201140158159171d00f62a385cd0272051c00a8473003200ac01e8091082e02f463c8ba081230064218802b0a8e173409c8147007a2f5c01d845f063201745c3408f882e225201ec0150a1e009401d80050a8e173409c8147078a04645d7853d0c121cf442b817f220201840cc803d1c0a137c6e9403d8a8e173409c814700f60204658403b8a8e173409c814700760c3c1cb80611cba01f4665403b8a8e16ac854802b007604e42e68019002a011423985470b5601a40478ba7017a1fec01e408f97ba027409380f30fe62f1a01dc1390b9a006400a804508e600ac08c803b013a039c0798e13061e1fcc0348da7013e445a01dc30f011e344c01d801508e600642e68547017a1f0462084170bfa1f247018857154e0cfc705408f8272173400a830f093a151c2d5903f19aa0aec03480610306023c4bb8afb14f606f40428e36811f023c4d08057010a32ca047c7ff06b61eec4c74069925e24741ad8908807b04e400a85cd00c2151c0a3818b078a006408c85750b3613341b38090807700ac2a385cd0272051c00a8473003202642d58c231bee39dc022803d01ce34fc24e80bf0076023c26a85fd099a426c3b18fd7015a105c0344045927222ba01dc0990e6e02f43e08cbd082e02fc75a8e670caa0dfc553401592a2061c2a380150aca0f142bd4015805617344a885ab0a8e04e403190a917f604645d7850f022e05dc239801901320ec42fa8db90b3e166c2d888571a561334180803b07760b9c62084310baa1b7437186390cb6199400a87f3017203240228352819325440bb8063027a070c1c4812911aa345446040b981ae21e44388ecf10d9005600a80b8807700ec24f40b98b9a25442d585470272018c8548bfb02322ebc28781170032117c358849f18920f1429e85750bee166c70884cd06ce024405c8caf194a31bc0648cbe817301ec0c681f08123344c019c07b0a65005608c85ab0a8e00ac09c806321522544239801901e600f401980bd0172117c00a80910afa440481685650261035e091882d183620ba00cc28b083e10942e6854705e600642cd84cf099a3b5401585470b5611cc85484c301ad00662e68547084a0bcc20f802b0b56073c26784cd03963b5418e84730032130c14580d78216100414080d68033006408c85470b56426c16e82f4839f00ac14584a9031d072e84984ce805717342a385ab039614740e784cf1bde168c2cd802b084a393a0e7c51d034e073c84185470b060f141738c490a7904b66ec8ca7025a34a20e7c5470a3a160c2d58496839714740148f591bdd046628e811883932ed431341c3954e270c53285b51a59062e00287650e8220ac3f28853101d059e01980b88273147487d41198a8e3bd2036c885219220e2026c2cd1dc9012e6f381f9009a116c2a481c300960464005806d027227741588cd50b323b4a08bc167022d04e60258119009a116c2a481c30016347c09c406d88b61524036839f089a165c2ce829c827315246178363074504662a4845b1831013622d804d0b5635140fc871b0f62062c2d085a30b3612bc85884d302323dc43468a00809b1524026845b19aa166469540eb8bb62972026c2b101d60da422d8549027201b4026804b0bd2166469282a920ea072c38f905a838716bc7224139889601b208bcf3d039d03ae025854908b603ac2f4829b053e3dc41eb83e102720d1c1d18117064104e622d804b0a9203ac30585e9053e0a6c02d8139022f002408b8577040243ec0e741179ee216742f940eb8b2e116c24185930b32178402680eb1ab61c7a075c59708e2012c22d85490271012e2a4845b056a012c0e481171fe203ac0f981c30c1e1f6a075c1c90a92116c15a85e91fe2045c02582a7038607a407542a78b320ad47f88549054e0ddc2bf83c30595072602582b50a92116c22583610bd20ad42cc90751b32) (ReplayFast.packedGroup 6 0x3f643d8001000a0e02079c23d02cd010e021874281e31d2c30440ed8a0a0e0a054c04b0221010602080a881d7116c0f240e788b603b2055c0ab0f8d03962e383b481c302941e7810f05a2293c2e740dd813e34d206bd08304da03743c480d681bb09b428e8ff70a3a09c413687d1040d036e2c38010805f036c501802f0a1227f460881ec81b70614017c0131e22280a009c02f002604e40708063119e037401788c901b627fc2d989351c52378435c864b094e16cc01090831aee06f414c86cf0a5a043408783cb06aa3dc44f940e1926a233c031802f119227644a88bfb00ae38a40109091037a147465740dd806227f4136877501af1474103402f81ba00bc84180d6805f25cc017895081bb00c44fe40db8a1e27f44d881ec81af24d46f3802103da27f44d588cf01ae143c4ff40d78b5616dc2538547073a358c35f89d9002209dc4f940c9837a172424091210bea154c16282d5212a1f6432784a10d7a20cc29581410471004e4fe9083002502fe0bc81bd1e7218f431180b58aaa01f45cd40ada05233bc84a40338576410a010c0b50042420c50a8271015a2a3a010c021015a2a3c05f801114da00cc54585070b66175436e863908e626e42c388e9057a0c0c5fa8a148067143c01940bf82ee254401940ad8066147c010828d1b5a3942010c021151e00cc53684731372420c50a85b704e2143c54585070baa1b7431c8b6b12a10086010803380662a3c0188a8880672a2413f80ac804310640108032815b02b40f68a8e815b11cc4dc8521051a3ddc2e18dad085a219c05f80ac816b11cc4dc4033884e219a010ca8114da03643d385470a3609fc1888203142a031c05a8a8b10ae0ca423990ab02fe26e401080c90c6e1de4474846700662dac53b827f0a8e1bf42078a8d0ea60b0c5429089027e2382064c47313722a0450a86430d021c2c162828d015902d627d82271a6d02b60568a81142a031c06c9077045216f45368ff311d21de404f87b30c6e18fc05a86430c0e3d7c1fb873704aa03c4129858d03220d2475a824c817f41dc43380ad142a2a0416280fb0c8a18e43bc8d5911d102d64338a151502031c66c81530e4102b6841826f1429026e4bb870913350266423893d0146261200cc241000a11dc04c809b076211cc1cd80e5003210947ad8616803333fc04d8099076211dc2ba84570b260e6c1f480e51eb6006204dc09908ee039422b807500e60fa41d383c1075a03f4159409988ee039422b80990736026c22680ad074e0fa2056ccff01f1026e2ce83e3102a17d204cc2bb08ee115c7b98451136a165c1f08ea3076601e41b84091a1063242045c0eb129d01e615d907a80d3015c090405d846a420c024c20b10c5010e02580b4807b00f442780311e22215201ec005109a3c4438b403b87ae113c3ef8c2d038d00de3c0880719a100ce28d83148063420c0f6402b877a0e243c68cd080330f1423b81eb0202315c015814d00321c84218401999fe0062015c7e3013500661e2853d0801001628e8004802b2b7c1948b22800b001422b85470b9a006400a8119089900562a387fd002900661eb82f2802b001422b85cd027238045a8849e800b147400280370846151c0028031172e00542e68049008616ac00c81391a7a072c034831d05d600cc01d8301083a17440158119097211cc05f805d007a142c3598625065a0d145d08ba5065e2e2a01ec4df065209246808b9301c200f202ec13d068a2e845c984df0191010e002854700622e5c01b804300933ecc10a4043800a00542a38031039600ac00c841d0b9a04e469e85ab00d2012401b8033007604f41a2804303ce224426f8bf88087001400a85470062072c0158019083a17342d58069009200dc019803b027a0d146da804309be136c05680db17950126019803b0b9a04e400a8d3d0602001400c802b006e01241a283410652010c455889911061c941ad83fd1771010e00280150a8e00c40e58037013a173418e8019005616ac05d84730bae010c10d4049800a00542a38031039600dc04e85cd063a00cc01d8301003200ac09c85ab007a02ec23985d70092010e84d87ad05e900f6021887710de21e425384db0e1e149a019c03b064e151c01881cb0b9a04e400a8d3d0602001420e8019013200ac08c85ab091e00dc0198423007a01a4079805d1872022c02180791d19022e194834311562264441872506b601e61fe8d9480d33b5420e80d31d5617143af405d81e6079c746808b1b2900f676a8d3d1aa234fc2eb8e4f00ba03cc01e405d84b2034a01ec33103cd00de2e68547006d00ee2a380050b9a00ec01bc423006d00ee2a385ab101a151c01881cb0b9a3f9c002802b083a215c1d0805c8067005400c85cd08e602fa018c5cd002a001420e801908463b5401887ad01a500c60198015000a108c2e685ab0b46166c7278031095a42f4254841d0ee212bc00c80990056046409c803b007a14cc0348079174a2e2c1fe80c909be136c5c980911751032658f8b1306b62b92034c53300f22e7a01ec1390b9a04640158019000a107425480150ee2166c21185ab0b46393c0188033007a01a40648bd501b62eda064c0e701b901a609c85cd023200ac00c8005083a12a400a84230ee212b485e85ab0b46166c7278031006600f403480e700f22332034c0330272173408c802b0032)))) (q (q (q (ReplayFast.packedGroup 6 0x11cc0a287c305e22dec4a682f7093603f460381470fae162203cc035008e22bc45484a508c60af402c888508e6011403c814500a22ff4413858880f3011c01a805d1152010c4578473021a04dc03c868f0cda3f645f2858880f3011c02c889b110a22bc74f83d1011d00d602e809d1152118c02c8885008e22bc446830b006a0144134810d0032226c8528f071b7d00d602e805908e60f9c01a88a9110a2234185809d008e01e43a98e7d2082323c03f8b8280f32214023889b008a029c852405d808e22bc4548463057a016444290a702860144086805d104e223400c889b008a0c2c7d88dbe80bb0af42318143021a011c45788a900b22214239803d108e086404640598086123c02388af08e600f402c82bd0f6a211c00280a911510166230804308e600f441c805900f2042c158805d0aa210a422480bd0f4a00cc5ae805110c6082c07a82a5046103d631f861d010a04d202ec047115e01e408582b10a9a22a402c8473007a211c2c4805d0c7a1a940cb811080f30064239805900f2211c01e8839008e22bc44d810f21fe194430e812e81bf0014454407980b2118402184730576154406f80bd00f21c443d28b5d0102301c5a3407985760a4441c889b021e3b245ac811f029a0b92030c3cf1de2018414140599072123c02388af08e600f404e8c79000622a402c810b00f2211c06fc2bb089101662398d1f18f1010e02180f5013a037c0968059214d04b623980430576037c2a880f50d6231e206fc0f5008600140bb804708e600f406f869f0d521924320812d02163ce413690151ab20b1441c8c791e7e185c47f412d81ea010c15d8473025a18cc63c412d81be1a7c782888501ea02740218047115e118c85387551ce607bc086889b1e5a36fc44640f582ee11cc01e80f501be1aa4320805c81eb03d40858043057611244468461000a22a40bb8047115e0f1c025826720a6226c2808553079e1cd4778835506023d8207ac043008e22bc00288a9094a05dc239803d172a1b5431e85010d4a037c1e3873a81bf00144548047115e05dc07a8fd88087010c0858847000a22a42478047115e11cc01e80df00f220e2021c473007a211c0028047115e22a40bb82b10dca218c105804301be31e468f888501364172021c473007a001437288630416002c0238043108e22a44578b750602311407ac09b110901e603c822e81bf123c15e80a99bce042c0608079817e01862808202808f14fc02385590a6a0d540308139115222143a2857f004a085c07e404780f204e445480df114601844428595096200940968047112a03b407e407990f602a42588025057601844428139115201e406f88a30a7e11cc01e830719a200ac34f86a900a2192432086c903ee042c0dd84cb1e7102a60308885027222a406f88a30a7e03f43a2802516aa0d542ac853480f305dc685817700c2221429f8473007a22a42c482bb032a2f940e0810b00a206ec3a28025094601e4446831f21c220e47b38fb9113609ec0878e971f0206cc32685010cda33ac07e40798e8a0094030888501be228c185802b10f50186239807901ea018403cc15100f222a4255851d0e6101e60a885ad08ca01e4239803d0e8a009407e84a31dba1a7c07880a9037222545be889a82a3037c21a412d81be025a07ac38d0b11037e00288a908e600f487d85590fea00642b1850102ae218c44d88950b12082c1e885bd1e5e0afa04dc30710f502366f3810a80d73ce466f901c80c305dc685403b9226324c4f440299126009e06c806b0052241c2908fb900d6023400290830e8a03640148d590a7e0eec2bb83c5078e00ec0d5800f004a3ae4004800f0d5e018400082e71db214e41b78355004e096c0ed809a8077030c035853f0e8a023400280d9005215dc1e283c701be35640d782890936127417482e7092614dc1b785a10076113c7b286f681bf420c74b8537096a02565c682e68053420c3a2823f036e00a42ae8eb9116606c2046c0d900d602340788432811b1d1413f86150a42167472881b70d5e3fbc7ac83f880d702340b185170a3a036488f82e91f720b9c15e806b03b2037c25b82a1035e2e34131825d01e901ae06c80bb02a20254130825f04ca06bc035800b081205aa04ac151012a3c82046c1631e22030c06c81ab180e2f9417482e7057a0b14761808d001e059c357812d080e060c72d810d12ae0ee42e7408d8d5e3d64603808d05d9060e0618e1503b6027c8434167925e22f439588f082c707340c780d917e2081a061c16304de09cc061826d0d15058e06c815d0a42058c13a80d902ba059c28b8024807f0b542a5803e82cf059c06c815d0a3a058c06c826d1ab2087c04f8275210629742518e1b210629740ae8501143a3cdc15d808b0da9058e06c815d0a42058a0b3c0d90a4205720b1c0d902ba030c28e81f482a7054c2d685451d9240240944159883620dc18b41539c52054a00ec223003a0aaa0a9cfb90576112420b85c907aa16b4480854b03e606a483e40d181a227020a3c32b06760d24410413f8902130434c41318bf600ba094c56b0b9215d40ff856d06f9048e1dc893c824300445298ea51649046619a8337003e205a08bc1a90b0103ce0b180f2822340bc23981790079042e085886902223c4443541118bf60014010410b9e2200c443540fd81fa040600085bf1ef1) (ReplayFast.packedGroup 6 0x17d423588270bf60232073c00b1bce002c006800f01c611cc0fa80630b62175436d86430b9207b40af85fb14a62274010877d162d038e4b8800a81bf002c0928398811b00bc5928aed113a2cd43b48010807b1bcc00540318016404427382da801f002c15e86fb06be003c621847d0d8a0b92007c00b0df6126c00785310ae9003e005800f0b2606d2007c00b06be002c009800f005b1bcc167805e801f002c37986fb05a6115420a8c42801b1d5c005c00d0576002c39d8ff10e0a0eb407c400d9c520034841800b0046003c23f86531dfe159c1fa81be801f00b4005800d2106008c30485d108e6145424f800f078a0a241038575051603cc2ce8338805b002c00685e30bce177c406400d801a002c2fd803102590036005800d01c6420c0f6847309fe1e7a006c55f005a00340058652805b002c135400d8fd2355c87886c10ade0ec2005c5170a02002c006808d04fa0a2c44980fd08e6004c145889303da13fc210813100e21e5414582e705aa09c469681770546003a006c00b0a02004c23981f501be09ec0d481ed001e13fc2ea86dd0c9619dc07389ad13ea232c01e800d13c616b401684651a4640b44dd89370426043c14c862f03761e1c46740e788e607d40f684ff0baa1b7431c800f01ce045c0858868822f003c0f6847303ea004c68f81610126047c2fd81208217285c3bc88ea81cf1ae4325863903da13fc23981f5002617441068f4104b616b42328d23205a039c04f88df116e249448c810b124e06f431784a7111610ec296410b81e2149421940e790ba20d444b8841021e18bc14c88a703761e1a06fc4730a0200a48338473007a224c085820d03ea004c0f684ff106a225c08785d50dba192c6c882968017004c239854b0a7e15242b98579001e0a245fd84ef02ee002c08b81ed06ea224c01480df03ea0dec44040df83da13fc280847301ce02366148083080217942f389c90bda0232016cd1f112606a400740138ba200640098481005a17bc039c401086500b600980df0236120408e84ef03da1434039812f003211cc2fd802f0042294c48f8b17005a09c427e81770baa327444e800f0dc602743f48549000219943ef857f12c62cca08dc501047e018a073c5fb005b00b401740df803201cc0098481025e047423980df09de07b42fd802f14a60084008891f162e09c43bf40df8026120400c85ef080210ba06dc53d0be501ce4b88013090200643604013802613445d781ed023a004c097801908e617ec0178a5303f214fc2ac8f5b04e2003c2f882c502ee166c1e980de80272ebc0f6811d003211cc03180130bf600bc4098a530fae09c400880730b0e247a039c54b05761174309803f0be9004e5d7812f004601cc06d810d00c607b408e801908e617ec0098a5313222cd401082710b6e08ec87f40db88ba113c4da84510b3a0ecc2ba4073975e04bc0118473023a039c007800b05f601cc06d402d94a600b40104073823601cc16a82e50aea0dc42f3859d0165039e06d81350aa617dc2f8859d01ce0ec206dc473175e07b408e806300320a1c2fd8013123e036c529413599062ebc09781ed023a0064239810d0bf62ccc4c88b35004235dc1c9412f803225ec2e88c4d0865047608e80190ba210ac2d5872d12f6448439982d5026a04bc22d839d07d612a462b412f825e254209ac5c91b8a400409f814104ae20ca097c5c90b5611cc02783b306e233b450d85410ad220cc49981490d31036e13880da825b0a2c10340458186011208fc5fb00261d44008411d88b2032c00141138e5a044a08ac0111b7a0082088c5b90dcd041e122817d21bd01065888025094e2b8c588901b160100b61388d2c8007000c28e83130a8e001483e40038a8e0c7c09c80050b5617f40018c8d08f611641eb87df19aa16445da832301ce00b428d8433020e0a3a016c547063e04e42d5800308b233543ef83d70b222ed419185fd08f6001402087310866166c7bc40039bc615941d881110a8e0c7c09c85f503920454001802d1001045608880050bea0f2450041118b362eca038c07100ea0b4c2b38e6c806300c440940fd8bf60082003c5c9056237a44f782cf12f6379c16c848b023a1d6c00340f595f625dc0de8a7a81bf00bc14280208153027c2128032814f0a2c019409b93a6035c0004053814a014a047c60d0fbd02362f784b280f30b5439e406d8a921ca202ec0c30465016602c805c80c327ec012891d162a2a1c5808c3f0b720294043867511ed01767888aca80b31a7400280008093020c0194047814605a2022c15d006609c4239803c80872cc44978a9710c22c8a01ac0a51b823f0c50e876f0cfd007600c8b36800f047c08e8007003900ce01987230c1210ca019c00508e6011c02c8035008600cc0368045110a22bc4548589094a026c5fe40338e32037c021889b111a0f3c01a847318f201644428839091e011c457803d094a0c2c1f6875d00c219fc280810b0c82080c0198ecd10c5010e01a805908e6115c00280430b121f5c7ba8c79017a0c6c2228b6080870014454845708e600f401a883900b2221402388af18b622342d686170562335407e8e8505ca0c1c13682c900923e0a01ac00500b22214454809b006a017404e82bd08e600f403c90e10086043408a810b1d0a1bcc1368c7a808701e415e803507ae118c02c8043008e)) (q (ReplayFast.packedGroup 6 0x1645498dbd0dea00ec1b28b1c80cf011c027c469057a038a023c0d9161a11cc50480590146011c6f38a9318fe36f40158b1d224215640894047961a036423980591412266c023861101462bd449480bd00ae056c034853301de297437480c504f602ea025c2b10096347c0528013012e001c03340418082013a07bc041055d03ce02086be81cb010407240e780822402071c04101fd037e020840c81af010438840cf8082053a064c04101ed031e0208f748187010475040b9808206d2054c0410d8d0296020876681370104686408d8082434a03fc041092d01760208f28807700ac0058473018600ec63f8f1511a101660fa80c3006501465048a5d166e2c745cc8928807311cc061402b805624ec01c402b801601740008041007201641618177011a2cb42a581fb00a201fc57583070136145c012802b036a2ca204dc0410a9606d483e405d811a2cb4000805908e627ec01c882716020174057405988e627ec04d8a87041a0234596898f02f201fc5758059060e02947c1882307222cc2052c24b0071026e6f38038811b00e46f38a8700fe2bac01c80591ac611cc58089fb060a08346ac826d1cf602ba03fc04103c600e6841803880c33b74000403980c201fc7888039001624745288b2d1602082c046898f00b20c2415281fc811b02940bc82350c7a18fc352867d00b20c2411681fc810b0c24000403980160104030807f1e222cb404282bb0a963f047888b290a960aec02c815321de00e458a808d004902160428f11131e05e4528820b123a11cc04d8b31084a00cc0618f831e3614041338001060e2baa04dc04108be14fc3a28cd5000200945438505094602a436a40859e22294448e8b29131e05e402c80851662129404d8aeb060e0ef4262878d18a5026e02c85491a3e43bc54380df0049021602c80711652263c0bc820b0ab214fc04b87450c36241c87d8a87004a0d5475b8501094616ec5aa86d51e5e2bac04e876a80c3002c28480031e22203c23981390a1e2cc47148025094e1824030407f88e63c4400589fa8083447c02081090016447c02085df0bc216a42d685af034e301c0678c7900fe06b40d088ed0bba17840fd85df0b5616a40ce8b5b16ba2d8429984bd03be266a03fc0410b5a16bc08180bc8093002c4214041808201240408b66809301fc020cb4f010a2d2a01ac00b08890006080800b1c52000402089688003420c23989d3013629d40eb8035159628bc000850f0272000c0128adf00262ad425385bb01c20f3c05b8903073a204201ac279000200d422e8350806b38a48418a2f0416240c00080d70b5601044b48a750272000c56f8ab5019200d409e40418a12000201bc0371e2212e4000830908e6233c005892f08f20fbc33d867f0d4a190402080c300661fa42b0802480831c7476680b8806f002c7888b108027002c01e84730b7e00c400980051411004e01884730b7e004c4ef85c913e2171c0128041006e274a009c0130a4a00f2018c00b0092004c01e85250b7e00f400c85c90b8e004c29f859b0ab214d41d785cb14be3a5c0188c3f004a0104000844506360ca47178ed71cfe138433a8c2101c600dc51c40558d02190c1058b7d018e09542718402806316fc2e4803d0032171c01285cb0b6200c2009c03d00260f1c2a4857f0bd61452009c5cb0016012400080130b7e171c0128063007a00642e48c3f008216c422280e300aa1414887820b0456060452540e394ba39e458e40138b7e002c2e3802500921724020847313e2004c50440558032002c184850511e63bc433a8c2100a90126002803c808300f4002803d003211cc2df85cb0b8e17242d8800b004a30fc4f48aff14822c34251820b0d9e1b4c36686450d261af40718049162227a41058b010576020c24c803315c6010406180fb0e7e3a7a071c5bf0b8e002c012803d00322c042e58a410b922bfc23989e9161a128c5be869f130a05e476e8ab4809311cc2df85c9007a006400589e90b9629045808b0d0b8e00942518aff16fa18dc2c98f6d12261de402440df8a0a08ba057c971006502360768aea806330fc57f80310279018e25184a7168500f62df85c9085500c65258b1d0416333a009c8cf19ba274a008ca63164611e452d400f82a6001a005c00b0a12002c002800b0006002c71490830a3a008c09688a4801b1474096400b80160d7c007800d00160af400984731bce00c461481ed0bf600bc5928a530042004426c889c806311cc018808d007a004c00681ed001e002c6f381d100c616b418f80af03ea037c07185fb164a2cd4576899106b635cc7258e350af2022472440e388e6013c1ba40df807a018c007800d03da004c23985b10b92171c2fd85d5005e2c945298b35162e2ccc5bf86da811b004c00582bd001e00c46f38469001a008c038871f09ce03fc2ee857e807b002c6f3800b007a11a415e862b0b26150c7568031001e003400980230252064c0e2848c807b00c401e8473001e00340f6800b002617ec0178b2514a6379c4b8840d004222742d684d9002100f6007800d03da002c15e84730b26172407181f50bf600bc44e8b171bce34342338114806300c40468545007a0b4c06f859b0bda17fc29a40df811a1514018803d0a620b4c8038076811b00c4007800d03da002c00980df01c6039c046853105a6404403b408d88e6) (ReplayFast.packedGroup 6 0xf440238a970086043c23586c3175e0b1453187e10b7a0154012404780160054013845f0196268401b8033007624bc23988cf05621b944f7854d14c604346978afa804f002c23988cf007624bc01b8033007200c404f82370c7e19f4588802718ba2a5c82c8b22806f002c23988cf2106298c1058425001600c400c802b08e6233c01d892f00a62c42018c00b007624bc00c802b08e6233c01b8047152e043c20f8b23084a2c4423c80131f8619d478286490cc200c2023cc4d006f002c01980371c522a5a01bc00b08e6233c01d892f013e00e400c802b002a043c7a080270c6e18fc22f86490c3a032c7c0884902650056005803b125e11cc467801d002a05e44d082bb00a2020c00c8037006601640158a97013e043c81b85ce802b002c00e8473119e00ec49780150032420c0158a63041600dc54b810f0096002c00a8019005600ec4978037152e043c23988cf2106298c0198059013e33cc03d8f26806f002c8418a63003200ac00e803b125e11cc46782b1059e416459183d1206200cc3bc8637221a011a00ac00b003a11cc467803b125e2cf401b8051002a2a5c00780c91646298c5cc8c4d00650056005803b167a007423988cf125e083400a802b021e012c02bc00b0066016417f404b80160a2c3f482e7004a00041628edd19520a5a00ac00b0076007401b8057021a161400a87e908650056005803b125e007401b8057009620ac29e800b08e6233c01d892f003a00dc106845907ae00940318c3d0d36015c086858508a60ebc032828708d62cf400080150a0a394c04486d5024e1252032c00b00ae11cc467803b125e007401b83d708b2083402889a1058a0a4c6ab802500c630f4318855502561b5402fc5050001015e0058473119e00ec497801d006e083459e8057058a002c1eb8459003a355c0128063187a186406e84010065015e0058473119e00ec00e803707ae116410686c3052e01643268c3d00c61fa40124051801611cc467803b125e007401b8b3d0576054c6088b2314c62e646148032809704340878d8f0055011e0128093019d009e0058019005611cc467803b125e009c588403b8076209c00580468077002c01d8047962225c4005804f008e11cc4678de7152e08340199019180600ac0898b22807725c40058473119e26846b1801d02f2012c01d80511eba10ca028c00b1bce2a5c0238473119e26844158d63003a05e479c86370c86012c01984ef14c60b143be81ff1645012e0058de7152e011c23988cf1e7218f43528d63003a157c0308024808f002c01c80ae807f3344000403b9bce02e400c82bd014a0d7c02f4031801636e42fa87a3164500b617887de804f004c070401d88e6282401385590a7e1d142bf8025000203c458e802d0b3600c429a831f06aa00ec00e8e29152500ee1e381f9166e1e74015401d804e14fc2398a09005a00c418f89290fea1d142cd8a5f1d2e06ec2ac857f008e14d41c78355004a00040788b1d06520ea41dd8a5d0416266c57a8057070a3324651866b09c2192400e8d91052900b6013853f104a06243b04027805a2d0c01f8473004e01643f48025009600ec2f28473005a009c02c87e9004a2d0c01f8b1d210600041948a09008e266c7148a930c0229740328663094e16f4136820d104a0b1484a87d9040e193432785530a021a8c35e857f079a0f4429683bb161a00ac1aa834f0602023a01dc473005a009c6148058805b011c15e802d08d2038a013c03f008e11cc01389b10abe145c3f4865300a200ca013c929008e38a43008a93168600fc58e899b08e6282401284a7003a009c454827d14ba000419480650c6e3ce48618715161a027401d878502ee393471c81df02da32dc37481ae80cb2c742dc8b43094e192435b811116fa021c317852d161a00ac1e5810d06aa00ec229401d88e60074504404b894e2c742398a0905ce1bcc494801d8516420c0198a5d17321de400e863716fa00aa023ce290a9620940328047168500ee58e845908be00ac59b846d0075011e6088a5d018e11cc5048a93041a00fc58e85230002012c02381c1037605b40ea80e702e605d41e580e5004a129c7cb86890c9a11ac6b58294809711cc50480310b8e116422f802500562cdc2538bf6808f152c15d8825008e01d488081a90c8d011e412854b00f2102a01fc8250c1100ee59b843708e6282401d82cf0126012c6ab80070dca24ac0128b1d14ba018c6a1403b88e628244128a93041a00ec0278929021e00fc0128063008e182458e404787a201a4771403f88e6282410688251aae171c2af82c501b603a45078b1c80772a4c59b843716862bd402380251aae320c2e38e6b007600046ee8b0d02a60744033403b858a11cc504820d104a2c74074803f007624a2023c47314122a4c106843700c6011c58e85f907a201a62dc8efa808f018c21b892b08e62824549820d00e22d0c2e48a0f06e6011c2a984ef14ba16ec70783cb079e02a4586815300cf00ec34b853a808f2bd41108441079e043c586892902a60a4415e802d0136119c22e801301bd00b601d801906be00b201dc03b12e210ca01dcb3716862bd401d831f01e62c340158ddd000100ee6f3860115262cdc2398a090bc6356413686f3058a0adc04e86d912e222a4089803b0f7a1d2201dcb0d00ce24a4050815b008e0364239804b1412))) (q (q (ReplayFast.packedGroup 6 0xfe02584730a3a04b401980451b7a1824013403d801605e401e866d00c100f60bc81bd0c6202d200fc433002f0fe4082865680130074004400f841a082c01d4009807e001c00b8001034a006401280490016128c2398e970012014c02a8015012e16ec109800f0b9201ec08c83291c660204602400f8fa601741e5804c8013012401f8007003e005c00081a30a0211cc00580191d2e06440128023005200cc4b8805f001200f402e83cb00ca05e47e2869f221a00ec117800e80cb0f2c2518041006e083467085bb19ce3d3c3e5804b00e2154c18085f105fa0b5a01ec0010032009425180050b62172401e80650082011c013820d01da2fdc038802b01d60a3a032c001094605e47e2869f0d5613ac194809b1b26022202fc0170346006404a403f80323a5c52f859b096a1f4a00fc017033e068c0d2804900323a5c00284730bca14fc2a585490af2007c000800b00d200bc04b83bd060e1f9c3148e42802f00640128049001611cc00b853f0a961524003803f00d2014c02a80150426017c162909500de193202fc01901aa1dca01fc017003f007c29f85e5009211cc00c8025007e00ec614820b0016001c02dc05900be3c6a01fc049001614fc00385e50032009402f80c0803f15242a585e508e60104038801f1852024200fc20d206e006401280370b760124005819104a21914350803e802f005c002907c802f00648808199002e0194202806d00ce01240058019004a019400085052202066400f85d302e205bc4df801b0012059474b8473003a016c16a857d080213cc2f580d303b2028c198802680cf01240058019004a01940008505220206640b8816f137e02ac74b8a5f000e128c239819100ba15f41e585531e9e13a435686a10d723f147a4801d0116082c04b4065803244040cc801300ba005c00f801b2202160c38f82d5002617d438f830d090e0f92024c0190a8e14740bf87be806b17c42fa8553057100666ab911b0ae2157c641851703361602002c0b100d63c44002800b0092001c01a8019005611cc034807100ca105c0338e29014a420c1e88179094a01d47cb863103c201f42aa40659e2200d403c800500160124003847300d201ac038817900ee01940478c2a80ef3c4401a806b00e211cc0348049000e0014005824b1bce02fc021406b9e220072024cf11003a15642b1853f006a00640158f11000a002c23980490d621494034806701ee01c41e8807502f201ac706876101be0a6c1b7406b9e22171c0128425221a00cc31b8d148093149429f80131746140400c85631e22024c01a8005001611cc034806701ee01c403a81790b7a082c3cc8f2f004900d600c8f1106f201ac0098e0d006a14fc2ac84470ec20dbc00e82cf011900d603580131e220014005801900560de400384a506b6012404980770be211ac21e868f0d2219b433c86710d7a406c000803519a233ac1c38fd9004a07743b684dd009501de78880190056001c1ad80050016154c2af906300ee0092024cf11000e001400583ff02f6000402480250aa6141439a406b803200ac7888005001601ac2a9855f0ab20094003835b20c601de35d806f8cda00fa035c06f0a9601ac70683b10be501ae277806f0a9614fc00280011e22171c01285b10b3e006401580070016129420b847319a21a7c35b8425203601640dd8d2b012e01ac5be83d1010e00ea037c01906f23c44002800b0d6201bc00382bb0562037c12180010b3600942bf821d0a6901be00c802b1e2243bc012835b000a002c0008f4b0e1101ae03d8089004e05e40354049800e05dc00084b908e600640bd83ff082e00ac2a980250a0a01bc1df80490e9e01a40bc807080df00041ff80250a0a05ec2a98417000e12e42a582bb0186012438687f8809b1b3435186bd0c9a02b2016c37906aa0d6c015860d0059007604180b10a12029c01a804d00de3ee400e854b0afe154c02685010a12002c0dd87f9120e001a037c2bb0a9601fc041404d8a960aec04180d7005602e405380010a12002c3d0873b0e0a099c12283c5006a0c6c100807705ca01340378155020e0d5c2ab80250a0a1c02054c3090411020e05380830869029e15d86330106054c219401d83520702005c00b0039029600580f48147002c0914033801600ca050c00b01a1022e005808a8133002c04c409f80160eda04dc00b029500960058024812f002c72d4093801630fa048c00b0121023e00590508113002c541407b801627c203cc00b15c501d60058a3880e3002c4bb40698016277a033c00b15cd0196005890880c7002c45e405580162702029c00b1365014600589e88097002c4c240478016265a021c00b14f5010600589568077002c50e4039801629fa01bc00b129d00c600588f0804f002c4c54015801624f2008c00b11a1003e00588e4800f002c23988cf007600c454b800f1622224c1368015000e032400840158a120052007c0150a12002c0188a971126009c0078b23167a00ec4978473119e03245318b99014d00c6005803100660054415800c8063002c23988cf041a0a4401d8027167a24bc01c809f05fe08c4015863f0c3a34d408690830016009c59e803b125e11cc4678a6317322c8c2e49121090240047f183b300820dc2013c00b08e6233c01d892f003200ac0188037006600e404f82370c6e3c1401384171646) (ReplayFast.packedGroup 4 0x129c02780db0022154c050900e801311cc00e80030016003402a80530426148c04b8005005e008c00c8025094e002403d800117ee03b4194802b00d20f5c22c80eb05f21524027800f21223aa40e9857f003602cc1c5801e801f00147138433051638e4123853d1c7d0036000801d004200dc0028047001e0034001800b001200640128017009e01c40768b5506b6009c0ac802a802f001402380410006002c00c8025094e148c031801700e203b45aa835b005a009c0158f65062d005e00280470006002c00c802508e6152406680310602005c019805700522e6401582df0e66009a00bc4650a0a106c0138bf700560f5c3ef8333002d00c62a480cd0006002c00c80250a0a12fc35486410ef200cc20d8667004d0086007801d001a000c0058019004a00140bc803912e200042828edd0d4e1aa43398641046a027401e8021007600c42dd8fc9079635e40218549019a04ec20d83010cce022201cc01d001a000c005800f08e6006402d8024801b00340028434801b00fc00e8023003200944b88001007200340054039802605e42828edd0d3e192435b8045007202a40184045841a02b201fc01d004611cc00c80250082012c01f800b008a01644b88001013e0fc2022c04b010a08342398045009625c40008c7100c50116025809917b5)) (q (ReplayFast.packedGroup 2 0x340298055002a025c10980030026014401a846b001200ac240807b079a1a240004009803200942dd84a708e60f3c05b8cdb06b60044027806880070074239800d002a015402982130a46025c002802f0046006401284a70006002c0048a0f0b9200d400084810056003c3788068801f11cc02a8019004a) (ReplayFast.packedGroup 1 0xe2921063c4400080070e9614fc00280f1031201ca000c4730032009429184a7003a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29410 : (runProg 6 (evenMask 217) (s29410,get4 s29410 0) p29410).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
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
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  intro h8 h64 h80 h84 h96 h100 h108 h120 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u8 (R u7 Z302 7) 8)
  have u3 := (R u8 (R u7 Z303 7) 8)
  have u15 := (R u8 (R u7 Z304 7) 8)
  have u23 := (R u8 (R u7 Z305 7) 8)
  have u39 := (R u8 (R u7 Z306 7) 8)
  have u72 := (R u8 Z334 8)
  have u20 := (R u84 Z970 84)
  have u88 := (R u120 (R u96 (R u84 Z1226 84) 96) 120)
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s29410 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4602,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u71 Z1171 71),Z5399,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2212 u44 44),Z6819,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3326,(R Z7465 u80 80),Z3326,Z3326⟩⟩,⟨⟨(R u8 (R u7 Z340 7) 8),Z4853,(R u8 (R u7 Z340 7) 8),(R u8 (R u7 Z340 7) 8)⟩,⟨(R u84 Z1428 84),Z5552,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u127 Z2439 127),Z6926,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3716,Z7806,Z3716,Z3716⟩⟩,⟨⟨(R u108 Z582 108),(R Z4998 u100 100),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1712,Z5766,Z1712,Z1712⟩,⟨Z2666,(R Z7069 u80 80),Z2666,Z2666⟩,(R Z4002 u100 100)⟩,⟨⟨Z897,Z5272,Z897,Z897⟩,⟨Z1937,Z6721,Z1937,Z1937⟩,⟨(R (R u120 (R Z2929 u88 88) 120) u128 128),Z7251,(R (R u120 (R Z2929 u88 88) 120) u128 128),(R (R u120 (R Z2929 u88 88) 120) u128 128)⟩,Z4306⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4680,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u121 Z1274 121),(R Z5444 u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 Z2278 108),Z6845,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3491,Z7541,Z3491,Z3491⟩⟩,⟨⟨Z453,Z4885,Z453,Z453⟩,⟨Z1484,(R Z5657 u100 100),Z1484,Z1484⟩,⟨Z2507,Z6963,Z2507,Z2507⟩,Z3776⟩,⟨⟨Z650,Z5037,Z650,Z650⟩,⟨(R Z1762 u100 100),Z5809,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u120 (R u84 Z2710 84) 120),Z7097,(R u120 (R u84 Z2710 84) 120),(R u120 (R u84 Z2710 84) 120)⟩,Z4042⟩,⟨⟨(R u84 Z1004 84),Z5308,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1974,Z6742,Z1974,Z1974⟩,⟨(R u121 Z2961 121),(R Z7298 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4388⟩⟩,⟨⟨⟨Z141,Z4778,Z141,Z141⟩,⟨Z1337,Z5471,Z1337,Z1337⟩,⟨(R (R Z2319 u46 46) u61 61),Z6881,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3570,Z7660,Z3570,Z3570⟩⟩,⟨⟨Z491,(R Z4940 u100 100),Z491,Z491⟩,⟨(R u126 Z1545 126),(R Z5678 u100 100),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7009,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3809⟩,⟨⟨(R Z700 u80 80),(R Z5210 u100 100),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1824,Z5855,Z1824,Z1824⟩,⟨(R u126 Z2803 126),Z7136,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z4116⟩,⟨⟨(R (R Z1049 u5 5) u23 23),Z5338,(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨Z2058,Z6763,Z2058,Z2058⟩,⟨(R u121 Z3046 121),Z7356,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4488 u100 100)⟩⟩,⟨⟨⟨(R Z297 u72 72),Z4809,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1384,Z5501,Z1384,Z1384⟩,⟨(R u126 Z2388 126),Z6903,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3651,Z7741,Z3651,Z3651⟩⟩,⟨⟨Z551,Z4961,Z551,Z551⟩,⟨(R (R u96 (R Z1654 u88 88) 96) u128 128),Z5712,(R (R u96 (R Z1654 u88 88) 96) u128 128),(R (R u96 (R Z1654 u88 88) 96) u128 128)⟩,⟨Z2626,Z7048,Z2626,Z2626⟩,Z3861⟩,⟨⟨(R u1 Z817 1),(R Z5251 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1899,Z6138,Z1899,Z1899⟩,⟨(R u120 Z2857 120),(R (R Z7191 u80 80) u88 88),(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z4240⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z5375,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2126 121),Z6793,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3206 126),(R (R Z7436 u80 80) u88 88),(R u126 Z3206 126),(R u126 Z3206 126)⟩,Z4532⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4624,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1235,Z5406,Z1235,Z1235⟩,⟨(R u108 Z2219 108),Z6827,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3341,(R Z7471 u80 80),Z3341,Z3341⟩⟩,⟨⟨(R u8 (R u7 Z344 7) 8),Z4862,(R u8 (R u7 Z344 7) 8),(R u8 (R u7 Z344 7) 8)⟩,⟨(R u84 Z1435 84),Z5566,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u127 Z2444 127),(R (R Z6935 u80 80) u88 88),(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3722,Z7825,Z3722,Z3722⟩⟩,⟨⟨(R u108 Z592 108),Z5010,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1726,Z5772,Z1726,Z1726⟩,⟨Z2680,(R Z7073 u80 80),Z2680,Z2680⟩,Z4010⟩,⟨⟨(R u84 Z905 84),Z5280,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6729,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z2941 57),Z7267,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4324 u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4704,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1288,(R Z5448 u100 100),Z1288,Z1288⟩,⟨(R u108 Z2287 108),Z6857,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3506,Z7572,Z3506,Z3506⟩⟩,⟨⟨Z470,Z4892,Z470,Z470⟩,⟨(R Z1496 u125 125),(R Z5663 u100 100),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u121 Z2535 121),Z6974,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3783⟩,⟨⟨Z654,Z5045,Z654,Z654⟩,⟨Z1773,Z5821,Z1773,Z1773⟩,⟨(R (R Z2741 u54 54) u61 61),Z7108,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4064⟩,⟨⟨(R u84 Z1011 84),Z5318,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u71 Z2010 71),Z6747,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7308,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4400⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4787 u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1347,Z5477,Z1347,Z1347⟩,⟨Z2334,Z6887,Z2334,Z2334⟩,⟨Z3589,Z7673,Z3589,Z3589⟩⟩,⟨⟨(R (R Z514 u3 3) u15 15),Z4945,(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨(R u96 Z1580 96),(R Z5683 u100 100),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2590,Z7021,Z2590,Z2590⟩,Z3825⟩,⟨⟨(R Z704 u80 80),Z5214,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1831,Z5962,Z1831,Z1831⟩,⟨(R u126 (R u120 Z2812 120) 126),Z7150,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,(R Z4206 u100 100)⟩,⟨⟨Z1058,(R Z5355 u100 100),Z1058,Z1058⟩,⟨(R (R Z2078 u72 72) u100 100),(R Z6779 u80 80),(R (R Z2078 u72 72) u100 100),(R (R Z2078 u72 72) u100 100)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7381,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩,(R Z4496 u100 100)⟩⟩,⟨⟨⟨(R u71 Z326 71),Z4820,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1392,(R Z5523 u100 100),Z1392,Z1392⟩,⟨(R u126 Z2394 126),Z6909,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3668,Z7747,Z3668,Z3668⟩⟩,⟨⟨Z558,Z4972,Z558,Z558⟩,⟨(R (R u96 (R (R Z1658 u80 80) u88 88) 96) u128 128),Z5727,(R (R u96 (R (R Z1658 u80 80) u88 88) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u88 88) 96) u128 128)⟩,⟨Z2635,Z7054,Z2635,Z2635⟩,Z3866⟩,⟨⟨(R u65 Z845 65),(R Z5256 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1905,(R Z6322 u80 80),Z1905,Z1905⟩,⟨(R u127 Z2862 127),(R Z7196 u80 80),(R u127 Z2862 127),(R u127 Z2862 127)⟩,(R Z4266 u100 100)⟩,⟨⟨Z1108,Z5380,Z1108,Z1108⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6799,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R Z7441 u80 80) u88 88),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,Z4558⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4650,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u57 Z1245 57),(R Z5419 u100 100),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 Z2224 108),(R Z6833 u88 88),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3433,(R Z7478 u80 80),Z3433,Z3433⟩⟩,⟨⟨(R u65 Z418 65),Z4871,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1447,Z5572,Z1447,Z1447⟩,⟨(R u64 Z2462 64),(R Z6939 u80 80),(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3738⟩,⟨⟨Z629,Z5017,Z629,Z629⟩,⟨Z1746,Z5784,Z1746,Z1746⟩,⟨Z2694,(R Z7079 u80 80),Z2694,Z2694⟩,Z4020⟩,⟨⟨Z917,Z5292,Z917,Z917⟩,⟨Z1955,Z6734,Z1955,Z1955⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7275,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4344⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4739 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5454,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u108 (R Z2292 u100 100) 108),Z6862,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨Z3530,(R Z7633 u88 88),Z3530,Z3530⟩⟩,⟨⟨Z480,Z4922,Z480,Z480⟩,⟨(R u126 (R u96 Z1530 96) 126),(R Z5667 u100 100),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R u121 Z2544 121),(R Z6986 u88 88),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3789⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5193,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1813 u100 100),Z5833,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2758,(R Z7121 u88 88),Z2758,Z2758⟩,Z4080⟩,⟨⟨(R (R u84 Z1018 84) u88 88),Z5323,(R (R u84 Z1018 84) u88 88),(R (R u84 Z1018 84) u88 88)⟩,⟨(R u71 Z2018 71),(R Z6753 u88 88),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3018,Z7333,Z3018,Z3018⟩,(R Z4470 u100 100)⟩⟩,⟨⟨⟨Z247,Z4794,Z247,Z247⟩,⟨Z1363,Z5486,Z1363,Z1363⟩,⟨(R Z2345 u125 125),Z6891,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3595,(R Z7695 u88 88),Z3595,Z3595⟩⟩,⟨⟨Z541,Z4950,Z541,Z541⟩,⟨(R u127 (R u96 Z1586 96) 127),(R Z5689 u100 100),(R u127 (R u96 Z1586 96) 127),(R u127 (R u96 Z1586 96) 127)⟩,⟨Z2610,(R Z7038 u80 80),Z2610,Z2610⟩,Z3837⟩,⟨⟨(R u71 Z748 71),(R Z5223 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1840 u44 44),Z5990,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u126 Z2818 126),Z7161,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4218⟩,⟨⟨Z1073,(R Z5359 u100 100),Z1073,Z1073⟩,⟨(R u57 Z2095 57),(R Z6783 u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3071,(R Z7405 u80 80),Z3071,Z3071⟩,(R Z4508 u100 100)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z4841 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1398,(R Z5527 u100 100),Z1398,Z1398⟩,⟨(R (R (R Z2426 u15 15) u39 39) u63 63),(R Z6917 u80 80),(R (R (R Z2426 u15 15) u39 39) u63 63),(R (R (R Z2426 u15 15) u39 39) u63 63)⟩,⟨Z3675,Z7752,Z3675,Z3675⟩⟩,⟨⟨(R Z570 u44 44),Z4977,(R Z570 u44 44),(R Z570 u44 44)⟩,⟨(R u65 Z1692 65),Z5734,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2652,Z7058,Z2652,Z2652⟩,Z3974⟩,⟨⟨(R u65 Z853 65),Z5262,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1920,Z6713,Z1920,Z1920⟩,⟨(R u127 Z2869 127),(R Z7204 u88 88),(R u127 Z2869 127),(R u127 Z2869 127)⟩,Z4284⟩,⟨⟨(R Z1123 u88 88),Z5388,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u108 Z2166 108),(R Z6807 u88 88),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z7447 u80 80),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,Z4566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4660,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u121 Z1265 121),Z5426,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 Z2271 108),Z6840,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3454,Z7510,Z3454,Z3454⟩⟩,⟨⟨(R u65 Z430 65),Z4878,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5653 u100 100),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2482,Z6951,Z2482,Z2482⟩,Z3757⟩,⟨⟨Z644,Z5030,Z644,Z644⟩,⟨Z1758,Z5798,Z1758,Z1758⟩,⟨(R u84 Z2701 84),(R Z7084 u88 88),(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z4028⟩,⟨⟨Z969,Z5298,Z969,Z969⟩,⟨Z1965,Z6738,Z1965,Z1965⟩,⟨(R u121 Z2953 121),(R Z7294 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4374 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4749,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1325,Z5462,Z1325,Z1325⟩,⟨Z2310,Z6867,Z2310,Z2310⟩,⟨Z3564,Z7645,Z3564,Z3564⟩⟩,⟨⟨Z487,Z4932,Z487,Z487⟩,⟨(R u126 (R u96 Z1539 96) 126),(R Z5673 u100 100),(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨Z2560,Z6995,Z2560,Z2560⟩,Z3803⟩,⟨⟨Z684,Z5203,Z684,Z684⟩,⟨Z1817,Z5843,Z1817,Z1817⟩,⟨(R Z2769 u125 125),Z7130,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z4096⟩,⟨⟨(R (R u84 Z1022 84) u88 88),Z5333,(R (R u84 Z1022 84) u88 88),(R (R u84 Z1022 84) u88 88)⟩,⟨(R u71 Z2023 71),Z6758,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3032 57),(R Z7347 u88 88),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4478 u100 100)⟩⟩,⟨⟨⟨Z293,Z4802,Z293,Z293⟩,⟨Z1370,Z5494,Z1370,Z1370⟩,⟨(R u126 Z2380 126),Z6899,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3613,(R Z7707 u88 88),Z3613,Z3613⟩⟩,⟨⟨Z546,Z4956,Z546,Z546⟩,⟨(R u127 Z1594 127),(R Z5696 u100 100),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2618,Z7043,Z2618,Z2618⟩,Z3854⟩,⟨⟨(R u8 Z769 8),(R Z5247 u100 100),(R u8 Z769 8),(R u8 Z769 8)⟩,⟨Z1877,Z6106,Z1877,Z1877⟩,⟨(R u127 (R u120 Z2853 120) 127),Z7174,(R u127 (R u120 Z2853 120) 127),(R u127 (R u120 Z2853 120) 127)⟩,Z4228⟩,⟨⟨Z1077,Z5366,Z1077,Z1077⟩,⟨(R u121 Z2117 121),(R Z6788 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u108 Z3117 108),(R Z7424 u80 80),(R u108 Z3117 108),(R u108 Z3117 108)⟩,Z4524⟩⟩,⟨⟨⟨(R u8 (R u7 Z335 7) 8),(R Z4845 u100 100),(R u8 (R u7 Z335 7) 8),(R u8 (R u7 Z335 7) 8)⟩,⟨(R u84 Z1422 84),Z5537,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2431,(R Z6921 u88 88),Z2431,Z2431⟩,⟨Z3710,Z7761,Z3710,Z3710⟩⟩,⟨⟨Z575,(R Z4994 u100 100),Z575,Z575⟩,⟨(R u65 Z1700 65),Z5745,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2662,Z7063,Z2662,Z2662⟩,Z3986⟩,⟨⟨Z882,Z5268,Z882,Z882⟩,⟨Z1924,Z6717,Z1924,Z1924⟩,⟨(R u120 Z2916 120),(R Z7242 u88 88),(R u120 Z2916 120),(R u120 Z2916 120)⟩,Z4294⟩,⟨⟨Z1127,Z5393,Z1127,Z1127⟩,⟨Z2187,Z6812,Z2187,Z2187⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7455 u80 80),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩,Z4590⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4608,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z1172 71),Z5401,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2213 u44 44),Z6821,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3327,(R Z7466 u80 80),Z3327,Z3327⟩⟩,⟨⟨(R u8 (R u7 Z341 7) 8),Z4854,(R u8 (R u7 Z341 7) 8),(R u8 (R u7 Z341 7) 8)⟩,⟨(R u96 (R u84 Z1431 84) 96),Z5557,(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨Z2440,Z6930,Z2440,Z2440⟩,⟨Z3718,Z7815,Z3718,Z3718⟩⟩,⟨⟨Z586,(R Z5000 u100 100),Z586,Z586⟩,⟨Z1718,Z5768,Z1718,Z1718⟩,⟨Z2668,(R Z7070 u80 80),Z2668,Z2668⟩,(R Z4004 u100 100)⟩,⟨⟨(R u84 Z901 84),Z5273,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6723,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R u120 (R Z2930 u88 88) 120) u128 128),Z7252,(R (R u120 (R Z2930 u88 88) 120) u128 128),(R (R u120 (R Z2930 u88 88) 120) u128 128)⟩,Z4308⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4686,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u121 Z1279 121),(R Z5445 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 Z2280 108),Z6846,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3501,Z7547,Z3501,Z3501⟩⟩,⟨⟨Z456,Z4887,Z456,Z456⟩,⟨Z1487,(R Z5658 u100 100),Z1487,Z1487⟩,⟨(R u57 Z2509 57),Z6964,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3778⟩,⟨⟨Z651,Z5038,Z651,Z651⟩,⟨Z1763,Z5812,Z1763,Z1763⟩,⟨Z2719,Z7101,Z2719,Z2719⟩,Z4044⟩,⟨⟨(R u84 Z1005 84),(R Z5315 u100 100),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1975,Z6743,Z1975,Z1975⟩,⟨(R u121 Z2962 121),(R Z7300 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4392⟩⟩,⟨⟨⟨Z156,Z4779,Z156,Z156⟩,⟨Z1340,Z5474,Z1340,Z1340⟩,⟨(R (R Z2320 u46 46) u61 61),Z6884,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3572,Z7662,Z3572,Z3572⟩⟩,⟨⟨Z492,Z4941,Z492,Z492⟩,⟨(R u126 Z1546 126),(R Z5680 u100 100),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2584 u58 58),Z7011,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3821⟩,⟨⟨(R Z701 u80 80),Z5211,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1825,Z5858,Z1825,Z1825⟩,⟨(R u126 Z2806 126),Z7145,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4192⟩,⟨⟨Z1051,(R Z5352 u100 100),Z1051,Z1051⟩,⟨(R u120 Z2059 120),(R Z6764 u80 80),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z3047 121),Z7357,(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4490 u100 100)⟩⟩,⟨⟨⟨Z298,Z4811,Z298,Z298⟩,⟨Z1385,Z5504,Z1385,Z1385⟩,⟨(R u126 Z2390 126),Z6905,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3652,Z7742,Z3652,Z3652⟩⟩,⟨⟨Z552,Z4962,Z552,Z552⟩,⟨(R (R u96 (R Z1655 u80 80) 96) u128 128),Z5715,(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R u96 (R Z1655 u80 80) 96) u128 128)⟩,⟨Z2629,Z7050,Z2629,Z2629⟩,Z3862⟩,⟨⟨(R u1 Z823 1),(R Z5252 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1900,Z6142,Z1900,Z1900⟩,⟨(R u120 Z2858 120),(R Z7192 u80 80),(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z4246⟩,⟨⟨(R (R Z1100 u30 30) u54 54),Z5376,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u121 Z2128 121),Z6794,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3207 126),(R (R Z7437 u80 80) u88 88),(R u126 Z3207 126),(R u126 Z3207 126)⟩,Z4540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4628,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u57 Z1239 57),Z5408,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2220 108),(R Z6829 u88 88),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3427,(R Z7472 u80 80),Z3427,Z3427⟩⟩,⟨⟨(R u1 Z389 1),Z4863,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 (R u84 Z1437 84) 96),Z5567,(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨(R u127 Z2446 127),(R Z6936 u80 80),(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3733,Z7830,Z3733,Z3733⟩⟩,⟨⟨(R Z593 u80 80),Z5014,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1729,Z5774,Z1729,Z1729⟩,⟨(R (R Z2688 u20 20) u56 56),(R Z7075 u80 80),(R (R Z2688 u20 20) u56 56),(R (R Z2688 u20 20) u56 56)⟩,Z4012⟩,⟨⟨(R u84 Z906 84),Z5283,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1951,Z6731,Z1951,Z1951⟩,⟨(R u57 Z2945 57),Z7270,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4328⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4716,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1296,(R Z5449 u100 100),Z1296,Z1296⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6858,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3519,(R Z7582 u88 88),Z3519,Z3519⟩⟩,⟨⟨Z472,Z4894,Z472,Z472⟩,⟨(R Z1497 u125 125),(R Z5664 u100 100),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u121 Z2538 121),Z6975,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3784⟩,⟨⟨Z657,Z5047,Z657,Z657⟩,⟨(R (R Z1787 u3 3) u39 39),Z5823,(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7112,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4068⟩,⟨⟨(R u84 Z1012 84),Z5320,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u71 Z2012 71),(R Z6749 u80 80),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7309 u88 88),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4404⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4788,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1349,Z5479,Z1349,Z1349⟩,⟨Z2336,Z6888,Z2336,Z2336⟩,⟨Z3591,Z7676,Z3591,Z3591⟩⟩,⟨⟨(R (R Z515 u3 3) u15 15),Z4946,(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨(R u96 Z1581 96),(R Z5685 u100 100),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2602,Z7025,Z2602,Z2602⟩,Z3830⟩,⟨⟨(R u71 Z742 71),Z5215,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1834,(R Z5970 u80 80),Z1834,Z1834⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7153,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z4212⟩,⟨⟨Z1060,(R Z5356 u100 100),Z1060,Z1060⟩,⟨Z2083,(R Z6780 u80 80),Z2083,Z2083⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7399 u80 80),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩,(R Z4498 u100 100)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4824,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1393,(R Z5524 u100 100),Z1393,Z1393⟩,⟨Z2401,Z6910,Z2401,Z2401⟩,⟨Z3671,Z7748,Z3671,Z3671⟩⟩,⟨⟨Z560,Z4973,Z560,Z560⟩,⟨Z1659,Z5730,Z1659,Z1659⟩,⟨Z2637,Z7055,Z2637,Z2637⟩,Z3868⟩,⟨⟨(R u65 Z847 65),Z5259,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1908,Z6602,Z1908,Z1908⟩,⟨(R u127 Z2865 127),(R Z7197 u80 80),(R u127 Z2865 127),(R u127 Z2865 127)⟩,Z4272⟩,⟨⟨Z1110,Z5383,Z1110,Z1110⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6801,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u127 Z3254 127),(R (R Z7442 u80 80) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩,Z4560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4652,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u57 Z1248 57),Z5420,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2225 108),(R Z6834 u88 88),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3434,(R Z7486 u80 80),Z3434,Z3434⟩⟩,⟨⟨(R u65 Z424 65),Z4872,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1461,Z5575,Z1461,Z1461⟩,⟨Z2463,(R Z6940 u80 80),Z2463,Z2463⟩,Z3739⟩,⟨⟨Z632,Z5019,Z632,Z632⟩,⟨Z1755,Z5791,Z1755,Z1755⟩,⟨(R u84 Z2696 84),(R Z7080 u80 80),(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z4022⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),Z5293,(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨Z1959,Z6735,Z1959,Z1959⟩,⟨(R u121 Z2949 121),Z7276,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4354⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4744,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1312 u58 58),Z5457,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u108 (R Z2293 u100 100) 108),Z6863,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨Z3531,(R Z7636 u88 88),Z3531,Z3531⟩⟩,⟨⟨Z481,(R Z4925 u100 100),Z481,Z481⟩,⟨(R u126 Z1533 126),(R Z5668 u100 100),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u121 Z2550 121),(R Z6990 u88 88),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3793⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5196 u100 100),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1814 u100 100),Z5838,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2761,(R Z7122 u88 88),Z2761,Z2761⟩,Z4084⟩,⟨⟨(R (R u84 Z1019 84) u88 88),Z5325,(R (R u84 Z1019 84) u88 88),(R (R u84 Z1019 84) u88 88)⟩,⟨(R u71 Z2019 71),Z6754,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3020 57),Z7337,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4472 u100 100)⟩⟩,⟨⟨⟨(R u8 Z262 8),Z4795,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1364,Z5488,Z1364,Z1364⟩,⟨(R Z2346 u125 125),Z6892,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3596,(R Z7698 u88 88),Z3596,Z3596⟩⟩,⟨⟨Z543,Z4952,Z543,Z543⟩,⟨(R u127 (R u96 Z1588 96) 127),(R Z5691 u100 100),(R u127 (R u96 Z1588 96) 127),(R u127 (R u96 Z1588 96) 127)⟩,⟨Z2611,Z7040,Z2611,Z2611⟩,Z3839⟩,⟨⟨(R u71 Z749 71),Z5225,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1844 u44 44),Z6002,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2825,Z7165,Z2825,Z2825⟩,Z4220⟩,⟨⟨Z1074,(R Z5361 u100 100),Z1074,Z1074⟩,⟨(R u57 Z2102 57),(R Z6785 u80 80),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u64 Z3089 64),(R Z7417 u80 80),(R u64 Z3089 64),(R u64 Z3089 64)⟩,Z4514⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z4842 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1404,(R Z5528 u100 100),Z1404,Z1404⟩,⟨Z2428,Z6918,Z2428,Z2428⟩,⟨Z3677,Z7753,Z3677,Z3677⟩⟩,⟨⟨(R Z571 u44 44),(R Z4991 u100 100),(R Z571 u44 44),(R Z571 u44 44)⟩,⟨(R u65 Z1694 65),Z5738,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2657,Z7059,Z2657,Z2657⟩,Z3976⟩,⟨⟨(R u65 Z854 65),Z5263,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1921,Z6714,Z1921,Z1921⟩,⟨(R u120 Z2905 120),(R Z7227 u88 88),(R u120 Z2905 120),(R u120 Z2905 120)⟩,Z4286⟩,⟨⟨(R Z1124 u88 88),Z5390,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R u108 Z2173 108),Z6808,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7448 u80 80),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,Z4570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4666,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 Z1268 121),Z5427,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u108 Z2272 108),Z6841,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3455,(R Z7516 u88 88),Z3455,Z3455⟩⟩,⟨⟨(R u65 Z431 65),Z4881,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1475,(R Z5654 u100 100),Z1475,Z1475⟩,⟨(R u108 Z2485 108),Z6953,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3760⟩,⟨⟨Z646,Z5031,Z646,Z646⟩,⟨(R Z1759 u100 100),Z5802,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u120 Z2703 120),Z7088,(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z4030⟩,⟨⟨(R u84 Z998 84),Z5301,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1966,Z6739,Z1966,Z1966⟩,⟨(R u121 Z2955 121),(R Z7295 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4376 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4769,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1326,Z5466,Z1326,Z1326⟩,⟨Z2313,Z6868,Z2313,Z2313⟩,⟨Z3566,Z7646,Z3566,Z3566⟩⟩,⟨⟨Z488,Z4933,Z488,Z488⟩,⟨(R u126 (R u96 Z1541 96) 126),(R Z5674 u100 100),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨Z2563,Z6996,Z2563,Z2563⟩,Z3805⟩,⟨⟨Z695,Z5204,Z695,Z695⟩,⟨Z1819,Z5845,Z1819,Z1819⟩,⟨(R Z2770 u125 125),Z7131,(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z4100⟩,⟨⟨Z1023,Z5334,Z1023,Z1023⟩,⟨Z2030,Z6759,Z2030,Z2030⟩,⟨(R u57 Z3033 57),(R Z7351 u88 88),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4482 u100 100)⟩⟩,⟨⟨⟨(R Z294 u72 72),Z4806,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1373,Z5495,Z1373,Z1373⟩,⟨(R u126 Z2382 126),Z6900,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3620,(R Z7713 u88 88),Z3620,Z3620⟩⟩,⟨⟨Z547,Z4957,Z547,Z547⟩,⟨(R u127 Z1595 127),(R Z5698 u100 100),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2619,Z7045,Z2619,Z2619⟩,Z3858⟩,⟨⟨Z771,(R Z5248 u100 100),Z771,Z771⟩,⟨Z1879,Z6114,Z1879,Z1879⟩,⟨(R u120 Z2854 120),Z7176,(R u120 Z2854 120),(R u120 Z2854 120)⟩,Z4230⟩,⟨⟨Z1079,Z5368,Z1079,Z1079⟩,⟨(R u121 Z2119 121),(R Z6790 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3119 u128 128),(R Z7428 u80 80),(R Z3119 u128 128),(R Z3119 u128 128)⟩,Z4526⟩⟩,⟨⟨⟨(R u8 (R u7 Z336 7) 8),(R Z4847 u100 100),(R u8 (R u7 Z336 7) 8),(R u8 (R u7 Z336 7) 8)⟩,⟨(R u96 (R u84 Z1425 84) 96),Z5540,(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨(R u127 Z2433 127),Z6922,(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3712,Z7798,Z3712,Z3712⟩⟩,⟨⟨(R u108 Z576 108),(R Z4995 u100 100),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u65 Z1701 65),Z5748,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2663,Z7066,Z2663,Z2663⟩,Z3988⟩,⟨⟨(R Z885 u20 20),Z5269,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1925,Z6718,Z1925,Z1925⟩,⟨(R (R u120 Z2925 120) u128 128),(R Z7246 u88 88),(R (R u120 Z2925 120) u128 128),(R (R u120 Z2925 120) u128 128)⟩,Z4296⟩,⟨⟨(R Z1128 u88 88),Z5395,(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨Z2189,Z6813,Z2189,Z2189⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z7459 u80 80),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩,Z4592⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4616,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z1174 71),Z5403,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2214 u44 44),Z6822,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3331,(R Z7468 u80 80),Z3331,Z3331⟩⟩,⟨⟨(R u8 (R u7 Z342 7) 8),Z4857,(R u8 (R u7 Z342 7) 8),(R u8 (R u7 Z342 7) 8)⟩,⟨(R u96 Z1432 96),Z5559,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u127 Z2441 127),(R Z6932 u80 80),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3719,Z7821,Z3719,Z3719⟩⟩,⟨⟨(R u108 Z587 108),Z5005,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1723,Z5769,Z1723,Z1723⟩,⟨Z2669,(R (R Z7071 u80 80) u88 88),Z2669,Z2669⟩,Z4006⟩,⟨⟨(R u84 Z902 84),Z5275,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6724,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z2939 57),Z7255,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4316⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4688,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u121 Z1280 121),(R Z5446 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 Z2281 108),Z6847,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3503,Z7570,Z3503,Z3503⟩⟩,⟨⟨Z459,Z4889,Z459,Z459⟩,⟨Z1490,(R Z5659 u100 100),Z1490,Z1490⟩,⟨(R u57 Z2512 57),Z6969,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3780⟩,⟨⟨Z652,Z5042,Z652,Z652⟩,⟨(R Z1764 u100 100),Z5817,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2735,Z7106,Z2735,Z2735⟩,Z4056⟩,⟨⟨(R u84 Z1006 84),Z5316,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1976,Z6745,Z1976,Z1976⟩,⟨(R u121 Z2963 121),(R Z7301 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4394⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4780,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1341,Z5475,Z1341,Z1341⟩,⟨Z2330,Z6885,Z2330,Z2330⟩,⟨Z3574,Z7666,Z3574,Z3574⟩⟩,⟨⟨Z493,Z4942,Z493,Z493⟩,⟨Z1553,(R Z5681 u100 100),Z1553,Z1553⟩,⟨(R (R Z2585 u54 54) u58 58),Z7014,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3823⟩,⟨⟨(R Z702 u80 80),Z5212,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1828,Z5864,Z1828,Z1828⟩,⟨(R u126 Z2807 126),Z7147,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4196⟩,⟨⟨Z1053,(R Z5353 u100 100),Z1053,Z1053⟩,⟨(R u120 Z2064 120),Z6769,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 Z3048 121),Z7372,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4492 u100 100)⟩⟩,⟨⟨⟨(R u71 Z324 71),(R Z4814 u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1386,(R Z5521 u100 100),Z1386,Z1386⟩,⟨(R u126 Z2391 126),(R Z6906 u88 88),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3656,Z7743,Z3656,Z3656⟩⟩,⟨⟨Z554,Z4964,Z554,Z554⟩,⟨(R (R u96 (R (R Z1656 u80 80) u88 88) 96) u128 128),Z5720,(R (R u96 (R (R Z1656 u80 80) u88 88) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u88 88) 96) u128 128)⟩,⟨Z2632,Z7051,Z2632,Z2632⟩,Z3863⟩,⟨⟨(R u65 Z840 65),(R Z5253 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1902,Z6162,Z1902,Z1902⟩,⟨(R u127 (R u120 Z2859 120) 127),(R Z7194 u80 80),(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩,Z4248⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z5377,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2131,(R Z6795 u88 88),Z2131,Z2131⟩,⟨(R u126 Z3208 126),(R (R Z7438 u80 80) u88 88),(R u126 Z3208 126),(R u126 Z3208 126)⟩,Z4548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4636,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u57 Z1242 57),Z5410,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 Z2222 108),(R Z6831 u88 88),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3428,(R Z7474 u80 80),Z3428,Z3428⟩⟩,⟨⟨(R u1 Z398 1),Z4866,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 (R u84 Z1438 84) 96),Z5568,(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨Z2449,(R Z6937 u80 80),Z2449,Z2449⟩,⟨Z3735,Z7840,Z3735,Z3735⟩⟩,⟨⟨Z599,Z5015,Z599,Z599⟩,⟨Z1731,Z5777,Z1731,Z1731⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z7076 u80 80),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,Z4014⟩,⟨⟨Z908,Z5285,Z908,Z908⟩,⟨Z1952,Z6732,Z1952,Z1952⟩,⟨(R u57 Z2946 57),Z7272,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4340⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4735,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1302,(R Z5450 u100 100),Z1302,Z1302⟩,⟨(R u108 (R Z2290 u100 100) 108),Z6860,(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,⟨Z3521,Z7592,Z3521,Z3521⟩⟩,⟨⟨Z473,Z4896,Z473,Z473⟩,⟨(R Z1498 u125 125),(R Z5665 u100 100),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u121 Z2541 121),Z6976,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3786⟩,⟨⟨Z663,Z5049,Z663,Z663⟩,⟨(R (R Z1788 u3 3) u39 39),Z5826,(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7118 u88 88),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4074 u100 100)⟩,⟨⟨(R u84 Z1016 84),Z5321,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u71 Z2013 71),Z6751,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7320,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4408⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4792,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1358,Z5481,Z1358,Z1358⟩,⟨(R Z2342 u125 125),Z6889,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3593,(R Z7690 u88 88),Z3593,Z3593⟩⟩,⟨⟨Z526,Z4947,Z526,Z526⟩,⟨(R u96 Z1582 96),(R Z5687 u100 100),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2607,Z7029,Z2607,Z2607⟩,Z3833⟩,⟨⟨(R u71 Z745 71),Z5217,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1837,Z5978,Z1837,Z1837⟩,⟨(R u126 Z2815 126),Z7155,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4214⟩,⟨⟨Z1070,(R Z5357 u100 100),Z1070,Z1070⟩,⟨(R u57 Z2086 57),(R Z6781 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3058 121),(R (R Z7400 u80 80) u88 88),(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4500 u100 100)⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z4838 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1394,(R Z5525 u100 100),Z1394,Z1394⟩,⟨Z2402,Z6912,Z2402,Z2402⟩,⟨Z3672,Z7749,Z3672,Z3672⟩⟩,⟨⟨Z563,Z4974,Z563,Z563⟩,⟨(R u1 Z1672 1),Z5732,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2645,Z7056,Z2645,Z2645⟩,Z3875⟩,⟨⟨(R u65 Z849 65),Z5260,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1911,Z6634,Z1911,Z1911⟩,⟨(R u127 Z2866 127),(R Z7200 u80 80),(R u127 Z2866 127),(R u127 Z2866 127)⟩,Z4276⟩,⟨⟨Z1119,Z5385,Z1119,Z1119⟩,⟨(R (R Z2161 u46 46) u58 58),Z6804,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u127 Z3255 127),(R Z7445 u80 80),(R u127 Z3255 127),(R u127 Z3255 127)⟩,Z4562⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4654,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u57 Z1253 57),Z5424,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2241,(R Z6837 u88 88),Z2241,Z2241⟩,⟨Z3437,Z7502,Z3437,Z3437⟩⟩,⟨⟨(R u65 Z427 65),Z4874,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5579,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2476 u44 44) u46 46),(R Z6943 u80 80),(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,Z3753⟩,⟨⟨Z635,Z5022,Z635,Z635⟩,⟨Z1756,Z5794,Z1756,Z1756⟩,⟨(R u120 Z2697 120),(R Z7081 u80 80),(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z4024⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),Z5294,(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨Z1961,Z6736,Z1961,Z1961⟩,⟨(R u121 Z2951 121),Z7281,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4356⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4745,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5459,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u108 (R Z2294 u100 100) 108),Z6864,(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨Z3534,(R Z7637 u88 88),Z3534,Z3534⟩⟩,⟨⟨Z484,Z4930,Z484,Z484⟩,⟨(R u126 Z1535 126),(R Z5670 u100 100),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2551 121),Z6993,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3799⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5201,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1815 u100 100),Z5839,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2766 u125 125),(R Z7127 u88 88),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z4088⟩,⟨⟨(R u84 Z1020 84),(R Z5328 u100 100),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u71 Z2021 71),Z6756,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3021 57),Z7338,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4474 u100 100)⟩⟩,⟨⟨⟨Z265,Z4797,Z265,Z265⟩,⟨Z1365,Z5489,Z1365,Z1365⟩,⟨(R Z2347 u125 125),Z6894,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3608,(R Z7699 u88 88),Z3608,Z3608⟩⟩,⟨⟨Z544,(R Z4954 u100 100),Z544,Z544⟩,⟨(R u127 (R u96 Z1589 96) 127),(R Z5693 u100 100),(R u127 (R u96 Z1589 96) 127),(R u127 (R u96 Z1589 96) 127)⟩,⟨Z2612,Z7041,Z2612,Z2612⟩,Z3840⟩,⟨⟨(R u71 Z751 71),Z5228,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1871,Z6018,Z1871,Z1871⟩,⟨(R (R (R Z2848 u23 23) u39 39) u56 56),Z7170,(R (R (R Z2848 u23 23) u39 39) u56 56),(R (R (R Z2848 u23 23) u39 39) u56 56)⟩,Z4224⟩,⟨⟨Z1075,Z5364,Z1075,Z1075⟩,⟨(R u121 Z2112 121),(R Z6786 u80 80),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3095 u44 44) u58 58),(R Z7421 u80 80),(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩,Z4516⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z4843 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1410,(R Z5530 u100 100),Z1410,Z1410⟩,⟨Z2429,Z6919,Z2429,Z2429⟩,⟨Z3707,Z7754,Z3707,Z3707⟩⟩,⟨⟨(R Z572 u44 44),(R Z4992 u100 100),(R Z572 u44 44),(R Z572 u44 44)⟩,⟨(R u65 Z1695 65),Z5741,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2660,Z7061,Z2660,Z2660⟩,Z3982⟩,⟨⟨(R u65 Z856 65),Z5264,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1922,Z6715,Z1922,Z1922⟩,⟨(R u120 Z2907 120),Z7228,(R u120 Z2907 120),(R u120 Z2907 120)⟩,Z4288⟩,⟨⟨(R Z1125 u88 88),Z5391,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u108 Z2175 108),Z6810,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z7450 u80 80),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,Z4576⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4668,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 Z1270 121),Z5429,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2274 108),Z6842,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3456,(R Z7520 u88 88),Z3456,Z3456⟩⟩,⟨⟨Z440,Z4883,Z440,Z440⟩,⟨Z1476,(R Z5655 u100 100),Z1476,Z1476⟩,⟨(R u108 Z2491 108),Z6957,(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3763⟩,⟨⟨Z647,Z5034,Z647,Z647⟩,⟨(R Z1760 u100 100),Z5805,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u120 (R u84 Z2705 84) 120),Z7095,(R u120 (R u84 Z2705 84) 120),(R u120 (R u84 Z2705 84) 120)⟩,Z4032⟩,⟨⟨(R u84 Z999 84),Z5303,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1969,Z6740,Z1969,Z1969⟩,⟨(R u121 Z2956 121),(R (R Z7296 u80 80) u88 88),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4380⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4772 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1328,Z5468,Z1328,Z1328⟩,⟨(R (R Z2316 u46 46) u61 61),Z6875,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3568,Z7650,Z3568,Z3568⟩⟩,⟨⟨Z489,Z4935,Z489,Z489⟩,⟨(R u126 (R u96 Z1542 96) 126),(R Z5675 u100 100),(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨Z2576,Z6999,Z2576,Z2576⟩,Z3806⟩,⟨⟨Z696,Z5206,Z696,Z696⟩,⟨Z1821,Z5848,Z1821,Z1821⟩,⟨(R Z2771 u125 125),Z7132,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z4102⟩,⟨⟨Z1032,Z5335,Z1032,Z1032⟩,⟨Z2041,Z6761,Z2041,Z2041⟩,⟨(R u57 Z3034 57),Z7354,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4484 u100 100)⟩⟩,⟨⟨⟨(R Z295 u72 72),Z4807,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1378,Z5497,Z1378,Z1378⟩,⟨(R u126 Z2384 126),Z6901,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3642,(R Z7721 u88 88),Z3642,Z3642⟩⟩,⟨⟨Z548,Z4959,Z548,Z548⟩,⟨(R u127 Z1598 127),(R Z5700 u100 100),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2620,Z7046,Z2620,Z2620⟩,Z3859⟩,⟨⟨(R u8 Z773 8),(R Z5249 u100 100),(R u8 Z773 8),(R u8 Z773 8)⟩,⟨(R (R Z1894 u5 5) u39 39),(R Z6126 u88 88),(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,⟨(R u120 Z2855 120),Z7178,(R u120 Z2855 120),(R u120 Z2855 120)⟩,Z4232⟩,⟨⟨Z1082,Z5369,Z1082,Z1082⟩,⟨(R u121 Z2121 121),(R Z6791 u80 80),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3204 126),(R (R Z7434 u80 80) u88 88),(R u126 Z3204 126),(R u126 Z3204 126)⟩,Z4528⟩⟩,⟨⟨⟨(R u8 (R u7 Z337 7) 8),Z4850,(R u8 (R u7 Z337 7) 8),(R u8 (R u7 Z337 7) 8)⟩,⟨(R u96 Z1426 96),Z5544,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u127 Z2435 127),Z6923,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3713,Z7801,Z3713,Z3713⟩⟩,⟨⟨Z580,(R Z4996 u100 100),Z580,Z580⟩,⟨(R u65 Z1703 65),Z5754,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2664,Z7067,Z2664,Z2664⟩,Z3990⟩,⟨⟨(R u84 Z891 84),Z5270,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1928,Z6719,Z1928,Z1928⟩,⟨(R (R u120 (R Z2926 u88 88) 120) u128 128),Z7249,(R (R u120 (R Z2926 u88 88) 120) u128 128),(R (R u120 (R Z2926 u88 88) 120) u128 128)⟩,Z4298⟩,⟨⟨(R u71 Z1167 71),Z5397,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2207,Z6816,Z2207,Z2207⟩,⟨Z3321,(R Z7461 u80 80),Z3321,Z3321⟩,Z4594⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4622,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1175 71),Z5404,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 Z2217 108),Z6823,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3337,(R Z7469 u80 80),Z3337,Z3337⟩⟩,⟨⟨(R u8 (R u7 Z343 7) 8),Z4861,(R u8 (R u7 Z343 7) 8),(R u8 (R u7 Z343 7) 8)⟩,⟨(R u96 Z1433 96),Z5564,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u127 Z2443 127),(R Z6934 u80 80),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3721,Z7824,Z3721,Z3721⟩⟩,⟨⟨(R u108 Z588 108),Z5007,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1724,Z5770,Z1724,Z1724⟩,⟨Z2674,(R Z7072 u80 80),Z2674,Z2674⟩,Z4008⟩,⟨⟨(R u84 Z903 84),Z5278,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6725,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2940 57),Z7265,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4322 u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4702,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1282,(R Z5447 u100 100),Z1282,Z1282⟩,⟨(R u108 Z2284 108),Z6856,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3505,Z7571,Z3505,Z3505⟩⟩,⟨⟨Z469,Z4890,Z469,Z469⟩,⟨(R Z1495 u125 125),(R Z5661 u100 100),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u57 Z2518 57),Z6972,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3782⟩,⟨⟨Z653,Z5043,Z653,Z653⟩,⟨Z1765,Z5818,Z1765,Z1765⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7107 u88 88),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4060⟩,⟨⟨(R u84 Z1010 84),Z5317,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u71 Z2007 71),Z6746,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7305 u80 80),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,Z4396⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z4782,(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨Z1346,Z5476,Z1346,Z1346⟩,⟨Z2332,(R Z6886 u80 80),Z2332,Z2332⟩,⟨Z3575,Z7671,Z3575,Z3575⟩⟩,⟨⟨Z503,Z4943,Z503,Z503⟩,⟨(R (R (R Z1574 u15 15) u23 23) u32 32),(R Z5682 u100 100),(R (R (R Z1574 u15 15) u23 23) u32 32),(R (R (R Z1574 u15 15) u23 23) u32 32)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7020,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3824⟩,⟨⟨Z703,Z5213,Z703,Z703⟩,⟨Z1830,Z5958,Z1830,Z1830⟩,⟨(R u126 (R u120 Z2809 120) 126),Z7149,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z4200⟩,⟨⟨Z1054,(R Z5354 u100 100),Z1054,Z1054⟩,⟨(R u120 Z2070 120),Z6777,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7375,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩,(R Z4494 u100 100)⟩⟩,⟨⟨⟨(R u71 Z325 71),Z4819,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1388,(R Z5522 u100 100),Z1388,Z1388⟩,⟨(R u126 Z2393 126),Z6907,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3658,Z7746,Z3658,Z3658⟩⟩,⟨⟨Z557,(R Z4967 u100 100),Z557,Z557⟩,⟨(R (R u96 (R (R Z1657 u80 80) u88 88) 96) u128 128),Z5723,(R (R u96 (R (R Z1657 u80 80) u88 88) 96) u128 128),(R (R u96 (R (R Z1657 u80 80) u88 88) 96) u128 128)⟩,⟨Z2634,(R Z7053 u80 80),Z2634,Z2634⟩,Z3864⟩,⟨⟨(R u65 Z843 65),(R Z5254 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1903,(R (R Z6306 u80 80) u88 88),Z1903,Z1903⟩,⟨(R u127 (R u120 Z2860 120) 127),(R Z7195 u80 80),(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩,Z4260⟩,⟨⟨Z1107,Z5378,Z1107,Z1107⟩,⟨Z2145,Z6798,Z2145,Z2145⟩,⟨(R u126 Z3209 126),(R (R Z7439 u80 80) u88 88),(R u126 Z3209 126),(R u126 Z3209 126)⟩,Z4554⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4644,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u57 Z1244 57),Z5413,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 Z2223 108),(R Z6832 u88 88),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3430,(R Z7477 u80 80),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z415 65),Z4868,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1440 84),Z5570,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2454,(R Z6938 u80 80),Z2454,Z2454⟩,Z3737⟩,⟨⟨Z609,Z5016,Z609,Z609⟩,⟨Z1744,Z5781,Z1744,Z1744⟩,⟨(R u120 Z2693 120),(R Z7077 u80 80),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z4018⟩,⟨⟨Z915,Z5290,Z915,Z915⟩,⟨Z1954,(R Z6733 u80 80),Z1954,Z1954⟩,⟨(R u57 Z2947 57),Z7273,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4342⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4736,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5452 u100 100),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u108 Z2291 108),Z6861,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨Z3527,Z7605,Z3527,Z3527⟩⟩,⟨⟨Z479,Z4899,Z479,Z479⟩,⟨(R Z1499 u125 125),(R Z5666 u100 100),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 Z2542 121),Z6980,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3787⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5052,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1791 u3 3) u39 39),Z5830,(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨Z2757,(R Z7120 u88 88),Z2757,Z2757⟩,(R Z4076 u100 100)⟩,⟨⟨(R (R u84 Z1017 84) u88 88),Z5322,(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨(R u71 Z2016 71),Z6752,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7332 u88 88),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4416⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4793,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1362,Z5484,Z1362,Z1362⟩,⟨(R Z2344 u125 125),(R Z6890 u88 88),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3594,(R Z7691 u88 88),Z3594,Z3594⟩⟩,⟨⟨Z540,Z4948,Z540,Z540⟩,⟨(R u127 (R u96 Z1583 96) 127),(R Z5688 u100 100),(R u127 (R u96 Z1583 96) 127),(R u127 (R u96 Z1583 96) 127)⟩,⟨Z2608,Z7037,Z2608,Z2608⟩,Z3835⟩,⟨⟨(R u71 Z746 71),Z5220,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1839 u44 44),(R Z5986 u88 88),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u126 Z2816 126),Z7156,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4216⟩,⟨⟨Z1072,(R Z5358 u100 100),Z1072,Z1072⟩,⟨(R u57 Z2089 57),(R (R Z6782 u80 80) u88 88),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3059 121),(R Z7402 u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4506 u100 100)⟩⟩,⟨⟨⟨(R u71 Z329 71),(R Z4839 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1397,(R Z5526 u100 100),Z1397,Z1397⟩,⟨(R (R Z2423 u15 15) u39 39),Z6915,(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,⟨Z3674,Z7751,Z3674,Z3674⟩⟩,⟨⟨(R Z569 u44 44),Z4975,(R Z569 u44 44),(R Z569 u44 44)⟩,⟨(R u65 Z1689 65),Z5733,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2651,(R Z7057 u88 88),Z2651,Z2651⟩,Z3881⟩,⟨⟨(R u65 Z851 65),Z5261,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1919,Z6642,Z1919,Z1919⟩,⟨(R u127 Z2868 127),Z7203,(R u127 Z2868 127),(R u127 Z2868 127)⟩,Z4282⟩,⟨⟨Z1121,Z5386,Z1121,Z1121⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6805,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u127 Z3257 127),(R Z7446 u80 80),(R u127 Z3257 127),(R u127 Z3257 127)⟩,Z4564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4656,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u57 Z1254 57),Z5425,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u108 Z2269 108),(R Z6838 u88 88),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3452,Z7506,Z3452,Z3452⟩⟩,⟨⟨(R u65 Z428 65),Z4877,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5582,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u108 Z2481 108),(R Z6944 u80 80),(R u108 Z2481 108),(R u108 Z2481 108)⟩,Z3756⟩,⟨⟨Z641,Z5027,Z641,Z641⟩,⟨Z1757,Z5796,Z1757,Z1757⟩,⟨(R u120 (R u84 Z2699 84) 120),Z7083,(R u120 (R u84 Z2699 84) 120),(R u120 (R u84 Z2699 84) 120)⟩,Z4026⟩,⟨⟨(R u84 Z952 84),Z5296,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1963,(R Z6737 u88 88),Z1963,Z1963⟩,⟨(R u121 Z2952 121),(R Z7293 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4364⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4746,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5460,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2295,Z6866,Z2295,Z2295⟩,⟨Z3563,(R Z7641 u88 88),Z3563,Z3563⟩⟩,⟨⟨Z485,Z4931,Z485,Z485⟩,⟨(R u126 Z1536 126),(R Z5672 u100 100),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2556,Z6994,Z2556,Z2556⟩,Z3801⟩,⟨⟨Z683,Z5202,Z683,Z683⟩,⟨(R Z1816 u100 100),Z5841,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R Z2767 u125 125),Z7129,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z4092⟩,⟨⟨(R (R u84 Z1021 84) u88 88),Z5329,(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨(R u71 Z2022 71),Z6757,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3022 57),Z7341,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4476 u100 100)⟩⟩,⟨⟨⟨Z267,(R Z4801 u100 100),Z267,Z267⟩,⟨Z1366,Z5490,Z1366,Z1366⟩,⟨(R u126 Z2377 126),Z6895,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3609,(R Z7705 u88 88),Z3609,Z3609⟩⟩,⟨⟨Z545,Z4955,Z545,Z545⟩,⟨(R u127 Z1592 127),(R Z5694 u100 100),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2613,(R Z7042 u88 88),Z2613,Z2613⟩,Z3841⟩,⟨⟨(R Z754 u80 80),Z5233,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1876,Z6078,Z1876,Z1876⟩,⟨(R u120 Z2852 120),(R Z7173 u80 80),(R u120 Z2852 120),(R u120 Z2852 120)⟩,Z4226⟩,⟨⟨Z1076,Z5365,Z1076,Z1076⟩,⟨(R u121 Z2115 121),(R Z6787 u80 80),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u108 Z3107 108),(R (R Z7423 u80 80) u88 88),(R u108 Z3107 108),(R u108 Z3107 108)⟩,Z4518⟩⟩,⟨⟨⟨(R (R u71 Z333 71) u72 72),(R Z4844 u100 100),(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨(R u96 Z1421 96),Z5535,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u127 Z2430 127),Z6920,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3708,Z7757,Z3708,Z3708⟩⟩,⟨⟨Z574,(R Z4993 u100 100),Z574,Z574⟩,⟨(R u65 Z1698 65),Z5743,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2661,Z7062,Z2661,Z2661⟩,Z3984⟩,⟨⟨Z864,Z5266,Z864,Z864⟩,⟨Z1923,(R Z6716 u80 80),Z1923,Z1923⟩,⟨(R u120 Z2910 120),Z7232,(R u120 Z2910 120),(R u120 Z2910 120)⟩,Z4292⟩,⟨⟨(R Z1126 u88 88),Z5392,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u108 Z2177 108),Z6811,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z7451 u80 80),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,Z4584⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4674,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 Z1271 121),(R Z5443 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2275 108),Z6843,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3458,Z7539,Z3458,Z3458⟩⟩,⟨⟨Z452,Z4884,Z452,Z452⟩,⟨Z1481,(R Z5656 u100 100),Z1481,Z1481⟩,⟨(R (R Z2504 u80 80) u128 128),Z6959,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z3775⟩,⟨⟨Z649,Z5036,Z649,Z649⟩,⟨(R Z1761 u100 100),Z5807,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u84 Z2707 84),(R Z7096 u88 88),(R u84 Z2707 84),(R u84 Z2707 84)⟩,Z4036⟩,⟨⟨(R u84 Z1000 84),Z5305,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1971,Z6741,Z1971,Z1971⟩,⟨(R u121 Z2957 121),(R Z7297 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4384⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4777,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1336,Z5469,Z1336,Z1336⟩,⟨(R (R Z2318 u46 46) u61 61),Z6876,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3569,Z7653,Z3569,Z3569⟩⟩,⟨⟨Z490,Z4937,Z490,Z490⟩,⟨(R u126 Z1544 126),(R Z5676 u100 100),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7007,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3808⟩,⟨⟨(R Z699 u80 80),Z5208,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1822,Z5853,Z1822,Z1822⟩,⟨(R u126 (R u120 Z2800 120) 126),Z7135,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,Z4108⟩,⟨⟨(R (R Z1046 u5 5) u23 23),Z5336,(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨(R u8 Z2048 8),Z6762,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7355,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩,(R Z4486 u100 100)⟩⟩,⟨⟨⟨(R Z296 u72 72),Z4808,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1379,Z5499,Z1379,Z1379⟩,⟨(R u126 Z2386 126),(R Z6902 u80 80),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3649,Z7736,Z3649,Z3649⟩⟩,⟨⟨Z549,Z4960,Z549,Z549⟩,⟨(R u96 Z1633 96),(R Z5703 u100 100),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2623,Z7047,Z2623,Z2623⟩,Z3860⟩,⟨⟨(R u1 Z814 1),(R Z5250 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1898,Z6130,Z1898,Z1898⟩,⟨(R u127 (R u120 Z2856 120) 127),(R Z7190 u80 80),(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩,Z4238⟩,⟨⟨Z1088,Z5371,Z1088,Z1088⟩,⟨(R u121 Z2125 121),(R Z6792 u80 80),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3205 126),(R (R Z7435 u80 80) u88 88),(R u126 Z3205 126),(R u126 Z3205 126)⟩,Z4530⟩⟩,⟨⟨⟨(R u8 (R u7 Z339 7) 8),Z4852,(R u8 (R u7 Z339 7) 8),(R u8 (R u7 Z339 7) 8)⟩,⟨(R u96 Z1427 96),Z5549,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u127 Z2437 127),Z6925,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3715,Z7802,Z3715,Z3715⟩⟩,⟨⟨(R u108 Z581 108),(R Z4997 u100 100),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u65 Z1704 65),Z5759,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2665,(R Z7068 u80 80),Z2665,Z2665⟩,Z3996⟩,⟨⟨(R u84 Z894 84),Z5271,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1931,(R Z6720 u88 88),Z1931,Z1931⟩,⟨(R (R u120 (R Z2928 u88 88) 120) u128 128),Z7250,(R (R u120 (R Z2928 u88 88) 120) u128 128),(R (R u120 (R Z2928 u88 88) 120) u128 128)⟩,Z4300⟩,⟨⟨(R u71 Z1169 71),Z5398,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2210 u44 44),(R Z6818 u88 88),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3322,(R Z7463 u80 80),Z3322,Z3322⟩,Z4598⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29410 ok29410)
