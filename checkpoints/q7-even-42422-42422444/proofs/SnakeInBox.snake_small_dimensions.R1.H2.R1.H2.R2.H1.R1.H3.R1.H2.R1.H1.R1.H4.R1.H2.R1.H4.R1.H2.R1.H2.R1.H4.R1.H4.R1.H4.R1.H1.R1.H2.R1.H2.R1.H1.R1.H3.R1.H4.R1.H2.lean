import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s30337 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 918828893258481708) (lf 90117) (lf 90117)) (node (lf 128104447402121) (lf 1080989267109216356) (lf 128104447402121) (lf 128104447402121)) (node (lf 1531272257522515988) (lf 7010501423015074758682) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 140204310257855)) (node (node (lf 112711552835717) (lf 1053959971824025686) (lf 112711552835717) (lf 112711552835717)) (node (lf 12550824099) (lf 8855464088253328293964) (lf 12550824099) (lf 12550824099)) (node (lf 120410617757850) (lf 7674728344649111994430) (lf 120410617757850) (lf 120410617757850)) (lf 3522881)) (node (node (lf 10268893331) (lf 9371864818334892130348) (lf 10268893331) (lf 10268893331)) (node (lf 15235342531) (lf 6051207670890045292552) (lf 15235342531) (lf 15235342531)) (lf 127558718357668) (lf 12215287819)) (node (node (lf 6509830161) (lf 963882482523619404) (lf 6509830161) (lf 6509830161)) (node (lf 120410282221763) (lf 6493974566855176880140) (lf 120410282221763) (lf 120410282221763)) (lf 1957999) (lf 116558433779784))) (node (node (node (lf 1597603) (lf 119858848399450) (lf 1597603) (lf 1597603)) (node (lf 129205167022243) (lf 1026932871938015304) (lf 129205167022243) (lf 129205167022243)) (node (lf 103367511432038939215151174) (lf 8560145022098342395936) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3260681)) (node (node (lf 5435957261) (lf 1144042959487877226) (lf 5435957261) (lf 5435957261)) (node (lf 1107989974220161190) (lf 9371954912317672259668) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101321431) (lf 7969885260326791331908) (lf 15101321431) (lf 15101321431)) (lf 3391829)) (node (node (lf 119307817394325) (lf 8855419034664868462636) (lf 119307817394325) (lf 119307817394325)) (node (lf 125907840311429) (lf 7674638242969750470664) (lf 125907840311429) (lf 125907840311429)) (lf 131407143526567) (lf 12215189656)) (node (node (lf 12013854883) (lf 981902378591273046) (lf 12013854883) (lf 12013854883)) (node (lf 114912724082829) (lf 8191147079233580695564) (lf 114912724082829) (lf 114912724082829)) (lf 62129856716849) (lf 1053959970750283862))) (node (node (node (lf 10000375941) (lf 128655075639402) (lf 10000375941) (lf 10000375941)) (node (lf 95119232770189) (lf 1144031961552699464) (lf 95119232770189) (lf 95119232770189)) (node (lf 9076798001593970114710) (lf 7969849213937586257956) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3293463)) (node (node (lf 14161207443) (lf 100067101442092) (lf 14161207443) (lf 14161207443)) (node (lf 105015911211163) (lf 8634103164865969160278) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709958062288) (lf 8560262142076933308496) (lf 123709958062288) (lf 123709958062288)) (lf 3342687)) (node (node (lf 12550627475) (lf 12215287880) (lf 12550627475) (lf 12550627475)) (node (lf 127008023044291) (lf 7969930263337716285448) (lf 127008023044291) (lf 127008023044291)) (lf 7047274569) (lf 954857689203769388)) (node (node (lf 95119098552453) (lf 1080987067951743072) (lf 95119098552453) (lf 95119098552453)) (node (lf 1712209) (lf 7010483405318030360596) (lf 1712209) (lf 1712209)) (lf 679987) (lf 774704902646890524))) (node (node (node (lf 1188989885118226438) (lf 954875282463555660) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 62125695672337) (lf 1144042956669141064) (lf 62125695672337) (lf 62125695672337)) (node (lf 123159866687700) (lf 7969885246033140170794) (lf 123159866687700) (lf 123159866687700)) (lf 3227943)) (node (node (lf 99516071190661) (lf 918828887084433452) (lf 99516071190661) (lf 99516071190661)) (node (lf 17114325179) (lf 9372026976508780085344) (lf 17114325179) (lf 17114325179)) (lf 15772442787) (lf 3424633)) (node (node (lf 10537312397) (lf 1026922981702271034) (lf 10537312397) (lf 10537312397)) (node (lf 48933703852101) (lf 7453151215494289850380) (lf 48933703852101) (lf 48933703852101)) (lf 131407411962059) (lf 123157383151712)) (node (node (lf 10847144907794593103878) (lf 1035930181091246138) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5839167571) (lf 6494019608349008805910) (lf 5839167571) (lf 5839167571)) (lf 17114783959) (lf 1144013271868620828)))) (node (node (node (node (lf 155659) (lf 1008900885806055468) (lf 155659) (lf 155659)) (node (lf 128104984289417) (lf 1080992565644099690) (lf 128104984289417) (lf 128104984289417)) (node (lf 117112149942421) (lf 7231979445490303877146) (lf 117112149942421) (lf 117112149942421)) (lf 140204243140798)) (node (node (lf 112161729912964) (lf 1053962170847281242) (lf 112161729912964) (lf 112161729912964)) (node (lf 12148170901) (lf 9372026965513663807564) (lf 12148170901) (lf 12148170901)) (node (lf 69825498701915) (lf 7674737351848366751806) (lf 69825498701915) (lf 69825498701915)) (lf 3227975)) (node (node (lf 14429659287) (lf 8412670155297269645356) (lf 14429659287) (lf 14429659287)) (node (lf 1613893) (lf 7231844327605877866504) (lf 1613893) (lf 1613893)) (lf 57731273252903) (lf 92369446961180)) (node (node (lf 15100813465) (lf 1035940076561678412) (lf 15100813465) (lf 15100813465)) (node (lf 119860459299010) (lf 7969714092754625363980) (lf 119860459299010) (lf 119860459299010)) (lf 69826438324327) (lf 126454038577224))) (node (node (node (lf 1409359877) (lf 128654941421674) (lf 1409359877) (lf 1409359877)) (node (lf 128655344099490) (lf 963886874261880904) (lf 128655344099490) (lf 128655344099490)) (node (lf 122610110882003) (lf 7969885240535582031904) (lf 122610110882003) (lf 122610110882003)) (lf 3244301)) (node (node (lf 3288604689) (lf 98967589814316) (lf 3288604689) (lf 3288604689)) (node (lf 9076653868811560468630) (lf 8855473099850629562452) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17114587355) (lf 8191327254005001420868) (lf 17114587355) (lf 17114587355)) (lf 3539285)) (node (node (lf 7969714099905612644488) (lf 8634085127377715462188) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1026932878448541828) (lf 7674701293364533772296) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 135805189808295) (lf 116559508078676)) (node (node (lf 8338730055520019054755) (lf 1053959972629332054) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 936861435992506508) (lf 8560145011103226118156) (lf 936861435992506508) (lf 936861435992506508)) (lf 132507192074417) (lf 1144034162321113178))) (node (node (node (lf 13221666949) (lf 954865386858905658) (lf 13221666949) (lf 13221666949)) (node (lf 11611185293) (lf 1144034160575987784) (lf 11611185293) (lf 11611185293)) (node (lf 5973401685) (lf 8560262117887677497380) (lf 5973401685) (lf 5973401685)) (lf 3391773)) (node (node (lf 1220629) (lf 981884785868357676) (lf 1220629) (lf 1220629)) (node (lf 1532061) (lf 9371981935014948159574) (lf 1532061) (lf 1532061)) (lf 123709555343520) (lf 3490145)) (node (node (lf 981886983818403986) (lf 119858982715482) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 15436792007) (lf 8560262102494514708488) (lf 15436792007) (lf 15436792007)) (lf 132506789404901) (lf 1026915283241828396)) (node (node (lf 125905424130181) (lf 1080989266974998628) (lf 125905424130181) (lf 125905424130181)) (node (lf 62128917192777) (lf 7231979442191768993812) (lf 62128917192777) (lf 62128917192777)) (lf 1859795) (lf 8855211860285916020764))) (node (node (node (lf 11275411588) (lf 1035940075756372044) (lf 11275411588) (lf 11275411588)) (node (lf 131953275011240) (lf 8486457149184428113996) (lf 131953275011240) (lf 131953275011240)) (node (lf 123159866671256) (lf 7231979457584931782704) (lf 123159866671256) (lf 123159866671256)) (lf 3162411)) (node (node (lf 117110136283269) (lf 1008900880974020652) (lf 117110136283269) (lf 117110136283269)) (node (lf 516129) (lf 8855491123045232099428) (lf 516129) (lf 516129)) (lf 55531981545509) (lf 3539321)) (node (node (lf 1564833) (lf 1144016572014116922) (lf 1564833) (lf 1564833)) (node (lf 48933166948361) (lf 8559955859918876213260) (lf 48933166948361) (lf 48933166948361)) (lf 130857655943338) (lf 131953476173936)) (node (node (lf 127004935774371) (lf 139650191573064) (lf 127004935774371) (lf 127004935774371)) (node (lf 14430150867) (lf 8781623039076013375510) (lf 14430150867) (lf 14430150867)) (lf 16577650871) (lf 1144014371380248604)))) (node (node (node (node (lf 548883) (lf 1080958479844114476) (lf 548883) (lf 548883)) (node (lf 1044931881915957384) (lf 8633995063081749282874) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 972894631594852500) (lf 8781623041275036631066) (lf 972894631594852500) (lf 972894631594852500)) (lf 3260675)) (node (node (lf 385041) (lf 1080987067146436704) (lf 385041) (lf 385041)) (node (lf 105015642841255) (lf 8486466160781729382484) (lf 105015642841255) (lf 105015642841255)) (node (lf 69825364451407) (lf 7969903271426765963326) (lf 69825364451407) (lf 69825364451407)) (lf 3408201)) (node (node (lf 118209782145171) (lf 8043744281021662281772) (lf 118209782145171) (lf 118209782145171)) (node (lf 46734143692805) (lf 6272631650169745866760) (lf 46734143692805) (lf 46734143692805)) (lf 108203214755541699262988326) (lf 85772108103708)) (node (node (lf 2617548835) (lf 963886880570130516) (lf 2617548835) (lf 2617548835)) (node (lf 1679437) (lf 7969732107153134878732) (lf 1679437) (lf 1679437)) (lf 132507192090855) (lf 1080976070956417100))) (node (node (node (lf 2483134469) (lf 12215189576) (lf 2483134469) (lf 2483134469)) (node (lf 24741897609229) (lf 1053958868151468104) (lf 24741897609229) (lf 24741897609229)) (node (lf 135804250415303) (lf 8560289137286418513952) (lf 135804250415303) (lf 135804250415303)) (lf 3260687)) (node (node (lf 1543675923) (lf 981883686356729900) (lf 1543675923) (lf 1543675923)) (node (lf 1414164371814629402) (lf 8486484176279750525014) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332689952801) (lf 8560226107782356140102) (lf 53332689952801) (lf 53332689952801)) (lf 3490135)) (node (node (lf 972865490711117960) (lf 8855464070661142249516) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1630279) (lf 7305793433487435923464) (lf 1630279) (lf 1630279)) (lf 9076843046387410583718) (lf 126455112728678)) (node (node (lf 10773348923200854310916) (lf 1026940573888315482) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5436465223) (lf 8560262104693537964044) (lf 5436465223) (lf 5436465223)) (lf 132507124957360) (lf 1035953268822163556))) (node (node (node (lf 188423) (lf 112161460944968) (lf 188423) (lf 188423)) (node (lf 7449485359) (lf 1035953265466703944) (lf 7449485359) (lf 7449485359)) (node (lf 53332287332425) (lf 8560145025396877279270) (lf 53332287332425) (lf 53332287332425)) (lf 3211553)) (node (node (lf 10182981046450943836164) (lf 1080963977670688812) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 102266662387868) (lf 8855446081551400173658) (lf 102266662387868) (lf 102266662387868)) (lf 15504023779) (lf 3285391)) (node (node (lf 18143888187405) (lf 128655075737706) (lf 18143888187405) (lf 18143888187405)) (node (lf 57729259987013) (lf 5903624713299868942348) (lf 57729259987013) (lf 57729259987013)) (lf 131957033582820) (lf 1144008873553674284)) (node (node (lf 6641602578041397330052) (lf 1144040761269928038) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 101553901283135817486237712) (lf 8560262109091584475156) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 2023543) (lf 918833290499686428))) (node (node (node (lf 221195) (lf 981901278274338900) (lf 221195) (lf 221195)) (node (lf 3959840803) (lf 8486466156383682871372) (lf 3959840803) (lf 3959840803)) (node (lf 1558297154224275482) (lf 7305793455477668479024) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3211569)) (node (node (lf 7822230220957683957892) (lf 1080958476085690412) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4765294659) (lf 5460866824533992112136) (lf 4765294659) (lf 4765294659)) (lf 128108474425541) (lf 3359103)) (node (node (lf 1826971) (lf 119858847760456) (lf 1826971) (lf 1826971)) (node (lf 57729796874249) (lf 6493929530858903093260) (lf 57729796874249) (lf 57729796874249)) (lf 876621) (lf 125356540624996)) (node (node (lf 126455112851618) (lf 1026937275487649876) (lf 126455112851618) (lf 126455112851618)) (node (lf 14698602707) (lf 6493974574551758274586) (lf 14698602707) (lf 14698602707)) (lf 206716105719896) (lf 9371900838335818137628)))) (node (node (node (node (lf 1335429) (lf 12080971848) (lf 1335429) (lf 1335429)) (node (lf 90067113590792198824411146) (lf 8634103149472806371386) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 52232775721031) (lf 7969786161343779700768) (lf 52232775721031) (lf 52232775721031)) (lf 3383707)) (node (node (lf 9961593105863934033926) (lf 1144039660952993892) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 135802505322663) (lf 8265123246295321624660) (lf 135802505322663) (lf 135802505322663)) (node (lf 123710025195735) (lf 8191327250706466537534) (lf 123710025195735) (lf 123710025195735)) (lf 3293515)) (node (node (lf 88520954929289) (lf 8855401020266358947884) (lf 88520954929289) (lf 88520954929289)) (node (lf 125907840311491) (lf 8191093033839028895752) (lf 125907840311491) (lf 125907840311491)) (lf 131407277777095) (lf 1026906487148806172)) (node (node (lf 11476967587) (lf 1035944474608189524) (lf 11476967587) (lf 11476967587)) (node (lf 5167996941) (lf 7969759128750899150860) (lf 5167996941) (lf 5167996941)) (lf 131957436268774) (lf 1053958871238656084))) (node (node (node (lf 9463472261) (lf 119858982617178) (lf 9463472261) (lf 9463472261)) (node (lf 3020201997) (lf 1008923970718318664) (lf 3020201997) (lf 3020201997)) (node (lf 8191327264458147414166) (lf 8560054952304818077732) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3162391)) (node (node (lf 10403094675) (lf 1053941280394788908) (lf 10403094675) (lf 10403094675)) (node (lf 12819325083) (lf 8486511197877514797142) (lf 12819325083) (lf 12819325083)) (node (lf 123710025179345) (lf 8191327257303536304202) (lf 123710025179345) (lf 123710025179345)) (lf 3490139)) (node (node (lf 10537361555) (lf 9371981911925203976236) (lf 10537361555) (lf 10537361555)) (node (lf 98530627489893313900199942) (lf 7674737322161552801800) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 7047274597) (lf 98967590469676)) (node (node (lf 99517145063587) (lf 1144034164200161370) (lf 99517145063587) (lf 99517145063587)) (node (lf 7449731147) (lf 7010456383720266088468) (lf 7449731147) (lf 7449731147)) (lf 974947) (lf 774711505353801756))) (node (node (node (lf 1188959098322862084) (lf 126455112319048) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 4228243495) (lf 1053968763756265544) (lf 4228243495) (lf 4228243495)) (node (lf 123709622509781) (lf 8560081977201117233194) (lf 123709622509781) (lf 123709622509781)) (lf 3227941)) (node (node (lf 117108525670547) (lf 7822257251347178405932) (lf 117108525670547) (lf 117108525670547)) (node (lf 8523341871) (lf 9372026973210245202010) (lf 8523341871) (lf 8523341871)) (lf 15772475619) (lf 3482023)) (node (node (lf 1279039888305586188) (lf 918836590645182522) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 44535120453641) (lf 6493920523659648335884) (lf 44535120453641) (lf 44535120453641)) (lf 1925227) (lf 112162266873932)) (node (node (lf 8412526040113556504708) (lf 102266795786298) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15034097868) (lf 7010456384819777716246) (lf 15034097868) (lf 15034097868)) (lf 8523800679) (lf 1026919681556774940))) (node (node (node (lf 80999653353768227677749252) (lf 1080980470076670036) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12148170899) (lf 8486511192379956658252) (lf 12148170899) (lf 12148170899)) (node (lf 120410684874907) (lf 7969930285327948841008) (lf 120410684874907) (lf 120410684874907)) (lf 3506491)) (node (node (lf 1252047976952643590) (lf 8265060173910305767468) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 14161584323) (lf 6272523563778688778248) (lf 14161584323) (lf 14161584323)) (lf 127558718603460) (lf 3506559)) (node (node (lf 999903581619568790) (lf 128654940913736) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 99135754527527676485877768) (lf 7231817308207136849932) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 925741) (lf 139650191786110)) (node (node (lf 92919941079177) (lf 1144031965311123542) (lf 92919941079177) (lf 92919941079177)) (node (lf 14698569875) (lf 7969714100451206758426) (lf 14698569875) (lf 14698569875)) (lf 1720444884563640382) (lf 98967590600748))))) (node (node (node (node (node (lf 155653) (lf 954857690277511212) (lf 155653) (lf 155653)) (node (lf 97318121808009) (lf 1144039661892517988) (lf 97318121808009) (lf 97318121808009)) (node (lf 1531272257522401300) (lf 7969741122048971030554) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 140203773386943)) (node (node (lf 112711552966797) (lf 1080981569588297814) (lf 112711552966797) (lf 112711552966797)) (node (lf 12550824083) (lf 9371972922318135263308) (lf 12550824083) (lf 12550824083)) (node (lf 999919527894007962) (lf 7969876249829001691198) (lf 999919527894007962) (lf 999919527894007962)) (lf 3547567)) (node (node (lf 100615582834835) (lf 7896161321232462676012) (lf 100615582834835) (lf 100615582834835)) (node (lf 14161633475) (lf 5903651732698609958920) (lf 14161633475) (lf 14161633475)) (lf 1892455) (lf 123157382692871)) (node (node (lf 1297089471455658000) (lf 981896881033134156) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 129206375243971) (lf 7010483400919983849484) (lf 129206375243971) (lf 129206375243971)) (lf 62129856929895) (lf 117657945423944))) (node (node (node (lf 106663500726404) (lf 123157383282784) (lf 106663500726404) (lf 106663500726404)) (node (lf 102266125508770) (lf 1035940071326974024) (lf 102266125508770) (lf 102266125508770)) (node (lf 103367511432038939215151126) (lf 7305793446681575456800) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3293449)) (node (node (lf 2214731785) (lf 1144046258022760560) (lf 2214731785) (lf 2214731785)) (node (lf 1107989974220161174) (lf 8486529211176512684116) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 17114603743) (lf 8560181070686570725444) (lf 17114603743) (lf 17114603743)) (lf 3424597)) (node (node (lf 119307280490633) (lf 9371927868729675431980) (lf 119307280490633) (lf 119307280490633)) (node (lf 125908377182341) (lf 7969786148149640167432) (lf 125908377182341) (lf 125908377182341)) (lf 127008828350631) (lf 102265856917562)) (node (node (lf 15235080355) (lf 1008923976355545174) (lf 15235080355) (lf 15235080355)) (node (lf 112713566560397) (lf 8560081960708442816524) (lf 112713566560397) (lf 112713566560397)) (lf 7583965233) (lf 1144031963297857622))) (node (node (node (lf 11074117765) (lf 131953610522736) (lf 11074117765) (lf 11074117765)) (node (lf 11611234445) (lf 1008926169741606984) (lf 11611234445) (lf 11611234445)) (node (lf 1777753) (lf 7969885242734605287460) (lf 1777753) (lf 1777753)) (lf 3326231)) (node (node (lf 12013756563) (lf 918834391085056044) (lf 12013756563) (lf 12013756563)) (node (lf 855786745484361882) (lf 8855464093750886432854) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123709958062240) (lf 8560289163674697580624) (lf 123709958062240) (lf 123709958062240)) (lf 3375457)) (node (node (lf 14698111123) (lf 112162401321036) (lf 14698111123) (lf 14698111123)) (node (lf 14362927298) (lf 8191291192222633558024) (lf 14362927298) (lf 14362927298)) (lf 7584161893) (lf 963864888458526764)) (node (node (lf 125905692598437) (lf 1144037462735044704) (lf 125905692598437) (lf 125905692598437)) (node (lf 62128917192783) (lf 7231844334202947633172) (lf 62128917192783) (lf 62128917192783)) (lf 2023651) (lf 7527046286976412385308))) (node (node (node (lf 92919001325701) (lf 963882481718313036) (lf 92919001325701) (lf 92919001325701)) (node (lf 11216124826914795126800) (lf 7896161338824648720460) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1008925627905638552) (lf 8191327239711350259754) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3260711)) (node (node (lf 117108257235077) (lf 954857684640268332) (lf 117108257235077) (lf 117108257235077)) (node (lf 17114325175) (lf 8634112179761805312100) (lf 17114325175) (lf 17114325175)) (lf 8634112179769926238370) (lf 3449251)) (node (node (lf 720662262378037388) (lf 1035930180957028410) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 57729796874309) (lf 7674512144379207122956) (lf 57729796874309) (lf 57729796874309)) (lf 131407411765419) (lf 125356406407268)) (node (node (lf 1324114368157466630) (lf 116560447045704) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 6107603027) (lf 7969849206241004863510) (lf 6107603027) (lf 6107603027)) (lf 17114783927) (lf 837769596718497820)))) (node (node (node (node (lf 286731) (lf 1026915284315570220) (lf 286731) (lf 286731)) (node (lf 792726454291169416) (lf 1144046258962284656) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 119311307415701) (lf 7969849208440028119066) (lf 119311307415701) (lf 119311307415701)) (lf 140203706269886)) (node (node (lf 112161730035853) (lf 1080983768611553370) (lf 112161730035853) (lf 112161730035853)) (node (lf 99517816152213) (lf 8043744303011894837332) (lf 99517816152213) (lf 99517816152213)) (node (lf 69825498701911) (lf 7969885257028256448574) (lf 69825498701911) (lf 69825498701911)) (lf 3260743)) (node (node (lf 118209782161559) (lf 8486457131592242069548) (lf 118209782161559) (lf 118209782161559)) (node (lf 46734143692867) (lf 7305631303900850290696) (lf 46734143692867) (lf 46734143692867)) (lf 61029808136231) (lf 774704908015599644)) (node (node (lf 123705863938201) (lf 1053954475071193164) (lf 123705863938201) (lf 123705863938201)) (node (lf 128656552321218) (lf 6272631652368769122316) (lf 128656552321218) (lf 128656552321218)) (lf 61030076833839) (lf 131951596798024))) (node (node (node (lf 2483101701) (lf 131953476305008) (lf 2483101701) (lf 2483101701)) (node (lf 1417261) (lf 1008922871206674504) (lf 1417261) (lf 1417261)) (node (lf 119311441748167) (lf 7969930276531855818784) (lf 119311441748167) (lf 119311441748167)) (lf 3162383)) (node (node (lf 5436088337) (lf 918833291573428268) (lf 5436088337) (lf 5436088337)) (node (lf 1531963) (lf 9371981933915436531796) (lf 1531963) (lf 1531963)) (node (lf 17114587351) (lf 8560262135479863541828) (lf 17114587351) (lf 17114587351)) (lf 3359063)) (node (node (lf 972865490711134356) (lf 9371954890327439704108) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1026937276495052932) (lf 7969849198544423469064) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 9076870068535266394310) (lf 117659019706454)) (node (node (lf 1351717) (lf 1080981570393604182) (lf 1351717) (lf 1351717)) (node (lf 114362968260748) (lf 7969885229540465754124) (lf 114362968260748) (lf 114362968260748)) (lf 132507191877809) (lf 1026943870544150624))) (node (node (node (lf 13221798021) (lf 1026922980896964666) (lf 13221798021) (lf 13221798021)) (node (lf 792728653582860428) (lf 1026943867054456904) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53332287348809) (lf 8781623046772594769956) (lf 53332287348809) (lf 53332287348809)) (lf 3440925)) (node (node (lf 46731190509587) (lf 1026920782142144556) (lf 46731190509587) (lf 46731190509587)) (node (lf 1482925) (lf 9372026971011221946454) (lf 1482925) (lf 1482925)) (lf 1859683) (lf 3514795)) (node (node (lf 18143888236565) (lf 123157517598816) (lf 18143888236565) (lf 18143888236565)) (node (lf 126458200121538) (lf 8560289124092278980616) (lf 126458200121538) (lf 126458200121538)) (lf 128108608659625) (lf 1035922482496585772)) (node (node (lf 125906229502117) (lf 1144039661758300260) (lf 125906229502117) (lf 125906229502117)) (node (lf 53331750363153) (lf 7969849205141493235732) (lf 53331750363153) (lf 53331750363153)) (lf 1859763) (lf 100067639001116))) (node (node (node (lf 92369178402948) (lf 1080976072030158924) (lf 92369178402948) (lf 92369178402948)) (node (lf 16107577516) (lf 8634031101774372962380) (lf 16107577516) (lf 16107577516)) (node (lf 1794139) (lf 7305766433879904206896) (lf 1794139) (lf 1794139)) (lf 3195179)) (node (node (lf 6641530511650192507012) (lf 1026915279751938092) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4228259873) (lf 9371999957110039068772) (lf 4228259873) (lf 4228259873)) (lf 57731139018789) (lf 3187075)) (node (node (lf 1826977) (lf 112162266251336) (lf 1826977) (lf 1826977)) (node (lf 57729259970569) (lf 8781316788803793485836) (lf 57729259970569) (lf 57729259970569)) (lf 129207784521898) (lf 139650057568382)) (node (node (lf 127005875314855) (lf 1080976072969683020) (lf 127005875314855) (lf 127005875314855)) (node (lf 14698586323) (lf 8560289131788860375062) (lf 14698586323) (lf 14698586323)) (lf 1144050110474928310) (lf 1026906483658915868)))) (node (node (node (node (lf 548899) (lf 1144008874627416108) (lf 548899) (lf 548899)) (node (lf 1044931881915941000) (lf 8412670162993851039802) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 117112082825364) (lf 6272631663363885400096) (lf 117112082825364) (lf 117112082825364)) (lf 3318163)) (node (node (lf 647185) (lf 1035953269895905380) (lf 647185) (lf 647185)) (node (lf 105015642841239) (lf 8634040113371674230868) (lf 105015642841239) (lf 105015642841239)) (node (lf 12913153249393756520526) (lf 7969930293024530235454) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3457353)) (node (node (lf 14429905047) (lf 8412679162496524402732) (lf 14429905047) (lf 14429905047)) (node (lf 55531042086981) (lf 6493992579054663139336) (lf 55531042086981) (lf 55531042086981)) (lf 108203214782563847118569510) (lf 954848893110747164)) (node (node (lf 2885984291) (lf 981901279079645268) (lf 2885984291) (lf 2885984291)) (node (lf 44535388921925) (lf 8191093036038052151308) (lf 44535388921925) (lf 44535388921925)) (lf 140203907735787) (lf 963886878691082324))) (node (node (node (lf 2483200005) (lf 112162401222732) (lf 2483200005) (lf 2483200005)) (node (lf 3020251173) (lf 1080980466318344264) (lf 3020251173) (lf 3020251173)) (node (lf 119311441649815) (lf 7674611236765148987428) (lf 119311441649815) (lf 119311441649815)) (lf 3293455)) (node (node (lf 1812111379) (lf 1008905284121002028) (lf 1812111379) (lf 1812111379)) (node (lf 1414164371814563866) (lf 8855419057754612645974) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1585320401457315920) (lf 8191327255104513048646) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3359067)) (node (node (lf 1269787) (lf 9371972904725949218860) (lf 1269787) (lf 1269787)) (node (lf 47833655337027) (lf 7674728314962298044424) (lf 47833655337027) (lf 47833655337027)) (lf 9076870068535266164902) (lf 128654135984234)) (node (node (lf 1315106069256880132) (lf 1035947773143072858) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 6376005711) (lf 8781623033578455236620) (lf 6376005711) (lf 6376005711)) (lf 1085498367650955440) (lf 1080989265095950436))) (node (node (node (lf 319495) (lf 116559507521608) (lf 319495) (lf 319495)) (node (lf 3154468903) (lf 1053967664244621384) (lf 3154468903) (lf 3154468903)) (node (lf 6510288981) (lf 8191327237512327004198) (lf 6510288981) (lf 6510288981)) (lf 3244321)) (node (node (lf 86321931657363) (lf 1144014372453990444) (lf 86321931657363) (lf 86321931657363)) (node (lf 1564735) (lf 8486529214475047567450) (lf 1564735) (lf 1564735)) (lf 15772459235) (lf 3309935)) (node (node (lf 1279039888305635348) (lf 131953610621040) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 40136939708425) (lf 6051198665889813790732) (lf 40136939708425) (lf 40136939708425)) (lf 128108541542568) (lf 12215287960)) (node (node (lf 8412526040113757855906) (lf 1080992565509881962) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 101553901350691461298454544) (lf 8781623037976501747732) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 1040503) (lf 954862087518715932))) (node (node (node (lf 352267) (lf 1008922876038611028) (lf 352267) (lf 352267)) (node (lf 12282405043) (lf 8855401037858544992332) (lf 12282405043) (lf 12282405043)) (node (lf 1558295504352788506) (lf 7674728336952530599984) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3359035)) (node (node (lf 7822230220957885309060) (lf 7822338316140471222316) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 5033730115) (lf 5682227753418909384712) (lf 5033730115) (lf 5033730115)) (lf 128108474425509) (lf 3383707)) (node (node (lf 1564823) (lf 123157382692936) (lf 1564823) (lf 1564823)) (node (lf 57730333745161) (lf 7969669056758351577100) (lf 57730333745161) (lf 57730333745161)) (lf 876589) (lf 126456052252774)) (node (node (lf 126456052383911) (lf 1080980471016194132) (lf 126456052383911) (lf 126456052383911)) (node (lf 14430134467) (lf 7010483408616565243930) (lf 14430134467) (lf 14430134467)) (lf 2089087) (lf 8486529180390187106332)))) (node (node (node (node (lf 1597573) (lf 112162267005004) (lf 1597573) (lf 1597573)) (node (lf 90068884478223274941366282) (lf 8855464078357723643962) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 52232775720983) (lf 7231979448788838760480) (lf 52232775720983) (lf 52232775720983)) (lf 3178761)) (node (node (lf 1140957193) (lf 1080990365681320038) (lf 1140957193) (lf 1140957193)) (node (lf 135802505322647) (lf 9371927890719907987540) (lf 135802505322647) (lf 135802505322647)) (node (lf 140202833862875) (lf 8560262132181328658494) (lf 140202833862875) (lf 140202833862875)) (lf 3178833)) (node (node (lf 119307817394327) (lf 9371909854331165917228) (lf 119307817394327) (lf 119307817394327)) (node (lf 125908377182403) (lf 6494019600652427411464) (lf 125908377182403) (lf 125908377182403)) (lf 131407277777063) (lf 1144000077460652060)) (node (node (lf 12013838499) (lf 1053958873117704276) (lf 12013838499) (lf 12013838499)) (node (lf 5436448837) (lf 8560054939110678544396) (lf 5436448837) (lf 5436448837)) (lf 139654084813030) (lf 981902376712224854))) (node (node (node (lf 10000343173) (lf 123157517500512) (lf 10000343173) (lf 10000343173)) (node (lf 97318390292645) (lf 1026938369496236104) (lf 97318390292645) (lf 97318390292645)) (node (lf 9076798002144061571222) (lf 7969786163542802956324) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3211543)) (node (node (lf 12013707411) (lf 1080962878159061036) (lf 12013707411) (lf 12013707411)) (node (lf 12550824107) (lf 8855446079352376918102) (lf 12550824107) (lf 12550824107)) (node (lf 123710025179297) (lf 8560262138778398425162) (lf 123710025179297) (lf 123710025179297)) (lf 3162463)) (node (node (lf 14698127515) (lf 8855491092258906521644) (lf 14698127515) (lf 14698127515)) (node (lf 98531217785703672605851654) (lf 7969885227341442498568) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 57731273498697) (lf 100067102097452)) (node (node (lf 125905424130211) (lf 1026943872423198816) (lf 125905424130211) (lf 125905424130211)) (node (lf 6375989319) (lf 7231817312605183361044) (lf 6375989319) (lf 6375989319)) (lf 974931) (lf 98967322066972))) (node (node (node (lf 9740205138888510980100) (lf 128654135607368) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449468967) (lf 1080990361923141704) (lf 7449468967) (lf 7449468967)) (node (lf 119311441764505) (lf 7231979454286396899370) (lf 119311441764505) (lf 119311441764505)) (lf 3309861)) (node (node (lf 117110136283283) (lf 8412553061706957799468) (lf 117110136283283) (lf 117110136283283)) (node (lf 1432213954964701230) (lf 8486529217773582450784) (lf 1432213954964701230) (lf 1432213954964701230)) (lf 15504007363) (lf 3252619)) (node (node (lf 10537361557) (lf 954865387664212026) (lf 10537361557) (lf 10537361557)) (node (lf 57730333745223) (lf 7010429357724455305228) (lf 57730333745223) (lf 57730333745223)) (lf 7449960491) (lf 116560313385044)) (node (node (lf 8412526040113757855876) (lf 954865387798429754) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 16107839692) (lf 6272631657866327261206) (lf 16107839692) (lf 16107839692)) (lf 8523800663) (lf 1035926880811532316))) (node (node (node (lf 81000833945388945089052676) (lf 1144030864859971668) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12550856883) (lf 8634085144969901506636) (lf 12550856883) (lf 12550856883)) (node (lf 122060489244874) (lf 8191327243009885143088) (lf 122060489244874) (lf 122060489244874)) (lf 3309887)) (node (node (lf 1252047976952643590) (lf 8412634126500250615852) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 15235326147) (lf 6493884492663606050824) (lf 15235326147) (lf 15235326147)) (lf 127558718603428) (lf 12080840711)) (node (node (lf 1318945) (lf 131953475846216) (lf 1318945) (lf 1318945)) (node (lf 1663051) (lf 7305604284502109274124) (lf 1663051) (lf 1663051)) (lf 827469) (lf 918836588766134330)) (node (node (lf 128104447402149) (lf 1144037462869262432) (lf 128104447402149) (lf 128104447402149)) (node (lf 8043744303020015894674) (lf 8560009910810986151962) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1720444884563509310) (lf 100067102228524))))) (node (node (node (node (node (lf 286725) (lf 963864889532268588) (lf 286725) (lf 286725)) (node (lf 128104984289445) (lf 1053968768856572006) (lf 128104984289445) (lf 128104984289445)) (node (lf 119311307530437) (lf 7969759136447480545306) (lf 119311307530437) (lf 119311307530437)) (lf 140204243271902)) (node (node (lf 94568470126724) (lf 1144031964371599446) (lf 94568470126724) (lf 94568470126724)) (node (lf 6863008549520194945170) (lf 8855473095452583051340) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1826911) (lf 8560172060188781084734) (lf 1826911) (lf 1826911)) (lf 3227973)) (node (node (lf 118207768879251) (lf 8043735273822407524396) (lf 118207768879251) (lf 118207768879251)) (node (lf 15235375299) (lf 6051225685288554807304) (lf 15235375299) (lf 15235375299)) (lf 61029942616135) (lf 123157382692875)) (node (node (lf 10805813401) (lf 1008918478797406284) (lf 10805813401) (lf 10805813401)) (node (lf 129207314784459) (lf 7231844329804901122060) (lf 129207314784459) (lf 129207314784459)) (lf 69826572574827) (lf 123155503644744))) (node (node (node (lf 1089541) (lf 125356406538340) (lf 1089541) (lf 1089541)) (node (lf 128654404575394) (lf 1053954470104891464) (lf 128654404575394) (lf 128654404575394)) (node (lf 103367511405016791359471638) (lf 7674728328156437577760) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3178765)) (node (node (lf 3288473609) (lf 100067639132204) (lf 3288473609) (lf 3288473609)) (node (lf 1107986125593821334) (lf 8634103163766457532500) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 140202699612375) (lf 7969930296323065118788) (lf 140202699612375) (lf 140202699612375)) (lf 3473749)) (node (node (lf 119307817394313) (lf 8412724198492798189612) (lf 119307817394313) (lf 119307817394313)) (node (lf 1026937276964839618) (lf 7231979435594699227144) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 135805726941351) (lf 11275534408)) (node (node (lf 12013887651) (lf 1026938374865059926) (lf 12013887651) (lf 12013887651)) (node (lf 114912724033677) (lf 7231979437793722482700) (lf 114912724033677) (lf 114912724033677)) (lf 13577312605488242360368) (lf 1008926173499752538))) (node (node (node (lf 13221601413) (lf 139650191917182) (lf 13221601413) (lf 13221601413)) (node (lf 11879686309) (lf 1026940568519524424) (lf 11879686309) (lf 11879686309)) (node (lf 53332287348821) (lf 7969930278730879074340) (lf 53332287348821) (lf 53332287348821)) (lf 3195163)) (node (node (lf 14161240211) (lf 954863188104085548) (lf 14161240211) (lf 14161240211)) (node (lf 1532085) (lf 8634112172065223917654) (lf 1532085) (lf 1532085)) (node (lf 123709957996704) (lf 8560289168072744091736) (lf 123709957996704) (lf 123709957996704)) (lf 3408225)) (node (node (lf 14698373275) (lf 116560447832148) (lf 14698373275) (lf 14698373275)) (node (lf 15436669122) (lf 8560226073697495678984) (lf 15436669122) (lf 15436669122)) (lf 7047258185) (lf 981879286968041516)) (node (node (lf 99517145063557) (lf 1035953270701211748) (lf 99517145063557) (lf 99517145063557)) (node (lf 53331750395977) (lf 7305631310497920057364) (lf 53331750395977) (lf 53331750395977)) (lf 2023635) (lf 7822194192156302082076))) (node (node (node (lf 92369178402948) (lf 981896880227827788) (lf 92369178402948) (lf 92369178402948)) (node (lf 132503030833321) (lf 8043735291414593568844) (lf 132503030833321) (lf 132503030833321)) (node (lf 119311374647448) (lf 8560262121186212380714) (lf 119311374647448) (lf 119311374647448)) (lf 3309863)) (node (node (lf 117110136316053) (lf 963864884029227052) (lf 117110136316053) (lf 117110136316053)) (node (lf 139650796044470) (lf 8855473108646722584676) (lf 139650796044470) (lf 139650796044470)) (lf 1876069) (lf 3473785)) (node (node (lf 1319067) (lf 1053944579466543162) (lf 1319067) (lf 1319067)) (node (lf 44535120437257) (lf 7969660049559096819724) (lf 44535120437257) (lf 44535120437257)) (lf 130857656139978) (lf 126455918035046)) (node (node (lf 1324114368627269638) (lf 123157516910664) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 6107619411) (lf 8560145016600784257046) (lf 6107619411) (lf 6107619411)) (lf 16577781975) (lf 954863187030343708)))) (node (node (node (node (lf 548875) (lf 1035922483570327596) (lf 548875) (lf 548875)) (node (lf 1044931881915957412) (lf 1026922976333332538) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 118761551708356) (lf 8560145018799807512602) (lf 118761551708356) (lf 118761551708356)) (lf 1148553160883421374)) (node (node (lf 918828892453707908) (lf 1144034163394855002) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12148056213) (lf 8265105231896812109908) (lf 12148056213) (lf 12148056213)) (node (lf 52232909938767) (lf 8191246185913173721150) (lf 52232909938767) (lf 52232909938767)) (lf 3293511)) (node (node (lf 12282159251) (lf 8634031084182186917932) (lf 12282159251) (lf 12282159251)) (node (lf 46734412161093) (lf 7674566185375712411656) (lf 46734412161093) (lf 46734412161093)) (lf 108203214782563847118798918) (lf 98966516727836)) (node (node (lf 123156108116120) (lf 1080976072835465292) (lf 123156108116120) (lf 123156108116120)) (node (lf 128657491853515) (lf 6493992581253686394892) (lf 128657491853515) (lf 128657491853515)) (lf 110620845065368920025317422) (lf 1008918476918358092))) (node (node (node (lf 4630585349) (lf 139650057699454) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131685) (lf 1026937269984591944) (lf 26941055131685) (lf 26941055131685)) (node (lf 122610110881991) (lf 8191327234213792120864) (lf 122610110881991) (lf 122610110881991)) (lf 3211535)) (node (node (lf 5436219409) (lf 954862088592457772) (lf 5436219409) (lf 5436219409)) (node (lf 34638576050203) (lf 8855491114249139077204) (lf 34638576050203) (lf 34638576050203)) (node (lf 1144037465621479638) (lf 7969930297422576746566) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3424599)) (node (node (lf 972861642219094152) (lf 8486529189186280128556) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8412670172895966150788) (lf 8191210127429340741640) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 9076870068535266394278) (lf 123156577845344)) (node (node (lf 1315075282931302404) (lf 1144031965176905814) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 112713499443340) (lf 7969930265536739541004) (lf 112713499443340) (lf 112713499443340)) (lf 132506789224625) (lf 1080987066072694880))) (node (node (node (lf 7231862348606289805445) (lf 1053944578661236794) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3288719403) (lf 1053965465221333064) (lf 3288719403) (lf 3288719403)) (node (lf 6510288983) (lf 7969786164642314584102) (lf 6510288983) (lf 6510288983)) (lf 3490077)) (node (node (lf 46731190509573) (lf 1035927981396901932) (lf 46731190509573) (lf 46731190509573)) (node (lf 1482909) (lf 8412724223781565628506) (lf 1482909) (lf 1482909)) (lf 6913040483) (lf 3391845)) (node (node (lf 18143888236557) (lf 125356540854372) (lf 18143888236557) (lf 18143888236557)) (node (lf 44535120453701) (lf 5534689831825006821388) (lf 44535120453701) (lf 44535120453701)) (lf 132506789404841) (lf 1053936881006100524)) (node (node (lf 125905692565637) (lf 1053968768722354278) (lf 125905692565637) (lf 125905692565637)) (node (lf 62127843385361) (lf 8560145015501272629268) (lf 62127843385361) (lf 62127843385361)) (lf 1728691) (lf 837768497206870044))) (node (node (node (lf 11275534473) (lf 1144026466813460556) (lf 11275534473) (lf 11275534473)) (node (lf 16107577512) (lf 8855392030659290234956) (lf 16107577512) (lf 16107577512)) (node (lf 52232909840411) (lf 7969849220534656024624) (lf 52232909840411) (lf 52232909840411)) (lf 3244331)) (node (node (lf 7822122132367603810436) (lf 1035922479140896812) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 401441) (lf 8855491124144743727206) (lf 401441) (lf 401441)) (lf 6778560549) (lf 3219847)) (node (node (lf 1269911) (lf 116560312827976) (lf 1269911) (lf 1269911)) (node (lf 57730333810761) (lf 6051207673089068548108) (lf 57730333810761) (lf 57730333810761)) (lf 925803) (lf 102266796441658)) (node (node (lf 127005875298467) (lf 963886880704348244) (lf 127005875298467) (lf 127005875298467)) (node (lf 14295916739) (lf 6051252716781923729434) (lf 14295916739) (lf 14295916739)) (lf 974953) (lf 8412634117704157593628)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12215287976) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 8412679170193105797178) (lf 1400875) (lf 1400875)) (node (lf 118761551593620) (lf 7969741125347505913888) (lf 118761551593620) (lf 118761551593620)) (lf 3482023)) (node (node (lf 385035) (lf 1053967668405420132) (lf 385035) (lf 385035)) (node (lf 100617327796375) (lf 8855401042256591503444) (lf 100617327796375) (lf 100617327796375)) (node (lf 12913288357932669026382) (lf 8191291221909447508030) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 3490121)) (node (node (lf 84122774184073) (lf 8486466138791496826924) (lf 84122774184073) (lf 84122774184073)) (node (lf 97926681079912863791333380) (lf 7305649318299359805448) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 131407277777123) (lf 963856092365504540)) (node (node (lf 2886000675) (lf 1008922876843917396) (lf 2886000675) (lf 2886000675)) (node (lf 44535388921869) (lf 8560027917512914272268) (lf 44535388921869) (lf 44535388921869)) (lf 140203907735783) (lf 1008922874964869204))) (node (node (node (lf 4630683653) (lf 116560447733844) (lf 4630683653) (lf 4630683653)) (node (lf 26941055082509) (lf 1144030862041055304) (lf 26941055082509) (lf 26941055082509)) (node (lf 118211661586583) (lf 7969759141945038684196) (lf 118211661586583) (lf 118211661586583)) (lf 3195157)) (node (node (lf 1812127763) (lf 1026919682630516780) (lf 1812127763) (lf 1812127763)) (node (lf 1414162721943142426) (lf 9371927891819419615318) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1585320401457315872) (lf 8560262136579375169606) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3391835)) (node (node (lf 50031738724379) (lf 8634112148975479734316) (lf 50031738724379) (lf 50031738724379)) (node (lf 56630151028807) (lf 7969876220142187741192) (lf 56630151028807) (lf 56630151028807)) (lf 9076870067985174806694) (lf 131952670867568)) (node (node (lf 1315106069726666756) (lf 1053962171652587610) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 7449747535) (lf 8560289126291302236172) (lf 7449747535) (lf 7449747535)) (lf 132507124760752) (lf 1144039659879252068))) (node (node (node (lf 581639) (lf 117659019165768) (lf 581639) (lf 581639)) (node (lf 4228243499) (lf 1080989262411497544) (lf 4228243499) (lf 4228243499)) (node (lf 5973385289) (lf 8560262118987189125158) (lf 5973385289) (lf 5973385289)) (lf 3178789)) (node (node (lf 99516071190675) (lf 837764093523214380) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228341807) (lf 8855464095949909688410) (lf 4228341807) (lf 4228341807)) (lf 15369789635) (lf 3342703)) (node (node (lf 1279039888305635340) (lf 139650192015486) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 48933703852103) (lf 6124985642184786214924) (lf 48933703852103) (lf 48933703852103)) (lf 131957033582760) (lf 102266662223930)) (node (node (lf 8412490009117514285188) (lf 1144042960293183594) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 132506252353741) (lf 8560289130689348747284) (lf 132506252353741) (lf 132506252353741)) (lf 974951) (lf 981883685282988060))) (node (node (node (lf 614411) (lf 1026937274548125780) (lf 614411) (lf 614411)) (node (lf 12550840499) (lf 8412697194487219961932) (lf 12550840499) (lf 12550840499)) (node (lf 122610245066955) (lf 7674737344151785357360) (lf 122610245066955) (lf 122610245066955)) (lf 3391803)) (node (node (lf 1237015) (lf 7896125292435443646508) (lf 1237015) (lf 1237015)) (node (lf 13356277955) (lf 5903588682303826657288) (lf 13356277955) (lf 13356277955)) (lf 125909316706469) (lf 3408255)) (node (node (lf 1826967) (lf 125356405981256) (lf 1826967) (lf 1826967)) (node (lf 99135754527527676485877828) (lf 6051225687487578062860) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 925797) (lf 128655075508330)) (node (node (lf 126456052375714) (lf 1144030865799495764) (lf 126456052375714) (lf 126456052375714)) (node (lf 14430134419) (lf 7231844337501482516506) (lf 14430134419) (lf 14430134419)) (lf 69826438225983) (lf 8855464061865049227292)))) (node (node (node (node (lf 1335443) (lf 116560313516116) (lf 1335443) (lf 1335443)) (node (lf 129204227498147) (lf 9371972912422530613306) (lf 129204227498147) (lf 129204227498147)) (node (lf 48934106488855) (lf 7305766425083811184672) (lf 48934106488855) (lf 48934106488855)) (lf 3211529)) (node (node (lf 2214731789) (lf 1144040760464621670) (lf 2214731789) (lf 2214731789)) (node (lf 135801968320663) (lf 8412724220483030745172) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101321435) (lf 8560289153779092930622) (lf 15101321435) (lf 15101321435)) (lf 3342673)) (node (node (lf 119307280507017) (lf 8412697176895033917484) (lf 119307280507017) (lf 119307280507017)) (node (lf 125908377247941) (lf 7231916385199915925512) (lf 125908377247941) (lf 125908377247941)) (lf 128108608413863) (lf 94569275523116)) (node (node (lf 15235063971) (lf 1080980470881976404) (lf 15235063971) (lf 15235063971)) (node (lf 5436448781) (lf 7674638245168773726220) (lf 5436448781) (lf 5436448781)) (lf 139654017663206) (lf 1008923974476496982))) (node (node (node (lf 11074084997) (lf 125356540756068) (lf 11074084997) (lf 11074084997)) (node (lf 11879686315) (lf 1053959967663112264) (lf 11879686315) (lf 11879686315)) (node (lf 9076770979996205891734) (lf 8560081973902582349860) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3227927)) (node (node (lf 14161191059) (lf 1144013272942362668) (lf 14161191059) (lf 14161191059)) (node (lf 12550758555) (lf 9371954913417183887446) (lf 12550758555) (lf 12550758555)) (node (lf 123710025113761) (lf 8781623067663315697738) (lf 123710025113761) (lf 123710025113761)) (lf 3277151)) (node (node (lf 120407060603027) (lf 9372026947921477763116) (lf 120407060603027) (lf 120407060603027)) (node (lf 98531217821732469624815622) (lf 8191246156226359771144) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7584161895) (lf 94568201125932)) (node (node (lf 125905692565667) (lf 1035951071677956192) (lf 125905692565667) (lf 125905692565667)) (node (lf 7449731143) (lf 7305604288900155785236) (lf 7449731143) (lf 7449731143)) (lf 974899) (lf 1026913084487008284))) (node (node (node (lf 9740205138888510980100) (lf 131952670539848) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449600047) (lf 1144040757645852744) (lf 7449600047) (lf 7449600047)) (node (lf 123709622509721) (lf 7969849217236121141290) (lf 123709622509721) (lf 123709622509721)) (lf 3162407)) (node (node (lf 86321931657349) (lf 8633913990591875072044) (lf 86321931657349) (lf 86321931657349)) (node (lf 12819325111) (lf 8634103170363527299168) (lf 12819325111) (lf 12819325111)) (lf 15504007331) (lf 3375481)) (node (node (lf 10537361549) (lf 981886985428484154) (lf 10537361549) (lf 10537361549)) (node (lf 48933166964745) (lf 7231790286609372577804) (lf 48933166964745) (lf 48933166964745)) (lf 7181262891) (lf 117659825012822)) (node (node (lf 1368103) (lf 1008908583326974010) (lf 1368103) (lf 1368103)) (node (lf 16107962577) (lf 6493992586751244533782) (lf 16107962577) (lf 16107962577)) (lf 7986798679) (lf 1053941279321047068))) (node (node (node (lf 81000834017446539126980612) (lf 1008923975550238806) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12282388643) (lf 8486529206778466173004) (lf 12282388643) (lf 12282388643)) (node (lf 122060489244826) (lf 8560289146082511536176) (lf 122060489244826) (lf 122060489244826)) (lf 3350935)) (node (node (lf 152837887811590) (lf 8633995055385167888428) (lf 152837887811590) (lf 152837887811590)) (node (lf 13624729795) (lf 5682263782215928414216) (lf 13624729795) (lf 13624729795)) (lf 1044961022799544484) (lf 98967589584903)) (node (node (lf 2214830097) (lf 139650057355336) (lf 2214830097) (lf 2214830097)) (node (lf 58829979623499) (lf 7969687071156861091852) (lf 58829979623499) (lf 58829979623499)) (lf 827437) (lf 1026922979823222842)) (node (node (lf 97318121824393) (lf 1035953270835429476) (lf 97318121824393) (lf 97318121824393)) (node (lf 1744981) (lf 6272631660065350516762) (lf 1744981) (lf 1744981)) (lf 140204310388959) (lf 837764099965665324))))) (node (node (node (node (node (lf 548869) (lf 981879288041783340) (lf 548869) (lf 548869)) (node (lf 128104447385737) (lf 1144040761404145766) (lf 128104447385737) (lf 128104447385737)) (node (lf 119311307530389) (lf 7010555466210603302938) (lf 119311307530389) (lf 119311307530389)) (lf 140204243271870)) (node (node (lf 112160656171140) (lf 1026940573083009114) (lf 112160656171140) (lf 112160656171140)) (node (lf 12148170917) (lf 8855491109851092566092) (lf 12148170917) (lf 12148170917)) (node (lf 53332690034775) (lf 8781532989073698357310) (lf 53332690034775) (lf 53332690034775)) (lf 3162439)) (node (node (lf 12282175639) (lf 8265096202707324796972) (lf 12282175639) (lf 12282175639)) (node (lf 8338874188302428700867) (lf 7010456377123196321800) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 61029942616103) (lf 139650057355271)) (node (node (lf 15100813469) (lf 1026932877306921036) (lf 15100813469) (lf 15100813469)) (node (lf 129207314768067) (lf 7305631306099873546252) (lf 129207314768067) (lf 129207314768067)) (lf 69826572574823) (lf 125354526933064))) (node (node (node (lf 872488965) (lf 126455918166118) (lf 872488965) (lf 872488965)) (node (lf 128655344107691) (lf 1080976068271767624) (lf 128655344107691) (lf 128655344107691)) (node (lf 103367511432038939215052822) (lf 7674737335355692335136) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3195149)) (node (node (lf 5435957257) (lf 837768498280611884) (lf 5435957257) (lf 5435957257)) (node (lf 1107989974220062870) (lf 8855464092651374805076) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14967070935) (lf 8560226106682844512324) (lf 14967070935) (lf 14967070935)) (lf 3490133)) (node (node (lf 720660063086346376) (lf 8486511174787770613804) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 954875284410613892) (lf 7305766411889671651336) (lf 954875284410613892) (lf 954875284410613892)) (lf 131407143297191) (lf 112161461567564)) (node (node (lf 15235113123) (lf 1035945574119817302) (lf 15235113123) (lf 15235113123)) (node (lf 114362968260804) (lf 7969849200743446724620) (lf 114362968260804) (lf 114362968260804)) (lf 132507192074449) (lf 1026940572009267290))) (node (node (node (lf 11074183301) (lf 918836589839876154) (lf 11074183301) (lf 11074183301)) (node (lf 97318390243469) (lf 1035947767908483144) (lf 97318390243469) (lf 97318390243469)) (node (lf 48934106603593) (lf 8191327236412815376420) (lf 48934106603593) (lf 48934106603593)) (lf 3375389)) (node (node (lf 7748434236364146507923) (lf 963870387358842924) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1532077) (lf 8855473100950141190230) (lf 1532077) (lf 1532077)) (node (lf 1013431976446263456) (lf 8781650096957661364312) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3440993)) (node (node (lf 120409073868947) (lf 117659959459926) (lf 120409073868947) (lf 120409073868947)) (node (lf 126458200121538) (lf 8191327221019652587528) (lf 126458200121538) (lf 126458200121538)) (lf 7584161865) (lf 1008900884732313644)) (node (node (lf 125906229469349) (lf 1053967669210726500) (lf 125906229469349) (lf 125906229469349)) (node (lf 62127843418185) (lf 7969714097152671875092) (lf 62127843418185) (lf 62127843418185)) (lf 2023603) (lf 8412490002516081475612))) (node (node (node (lf 10201669764) (lf 1026932876501614668) (lf 10201669764) (lf 10201669764)) (node (lf 11879678120) (lf 8412670172889455689804) (lf 11879678120) (lf 11879678120)) (node (lf 123159866687640) (lf 8781623050071129653290) (lf 123159866687640) (lf 123159866687640)) (lf 3326247)) (node (node (lf 117108525670533) (lf 981879282807144492) (lf 117108525670533) (lf 117108525670533)) (node (lf 516145) (lf 9371981942711529554020) (lf 516145) (lf 516145)) (lf 6778806309) (lf 3506553)) (node (node (lf 1319063) (lf 1080966177230815290) (lf 1319063) (lf 1319063)) (node (lf 57730333745221) (lf 8191020978444014092300) (lf 57730333745221) (lf 57730333745221)) (lf 130857656139946) (lf 128654941290602)) (node (node (lf 100616656707747) (lf 125356540198984) (lf 100616656707747) (lf 100616656707747)) (node (lf 5839151123) (lf 8191327228716233981974) (lf 5839151123) (lf 5839151123)) (lf 16577781943) (lf 1026920781068402716)))) (node (node (node (node (lf 286739) (lf 1053936882079842348) (lf 286739) (lf 286739)) (node (lf 1044928033423917192) (lf 7896125300132025040954) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 118761551708308) (lf 8191327230915257237530) (lf 118761551708308) (lf 118761551708308)) (lf 3187075)) (node (node (lf 139275) (lf 1026943871617892448) (lf 139275) (lf 139275)) (node (lf 99517749035156) (lf 8412679184486756958292) (lf 99517749035156) (lf 99517749035156)) (node (lf 69825364451415) (lf 8560181067388035842110) (lf 69825364451415) (lf 69825364451415)) (lf 3342663)) (node (node (lf 14429642899) (lf 8855392013067104190508) (lf 14429642899) (lf 14429642899)) (node (lf 55531042054213) (lf 7969714090555602108424) (lf 55531042054213) (lf 55531042054213)) (lf 108203214782563847118798886) (lf 100066028355612)) (node (node (lf 1335331) (lf 1144026467618766924) (lf 1335331) (lf 1335331)) (node (lf 128657491845314) (lf 7674584201973245181964) (lf 128657491845314) (lf 128657491845314)) (lf 110621361578709332299202606) (lf 1026932875427872844))) (node (node (node (lf 1409392645) (lf 102266796572730) (lf 1409392645) (lf 1409392645)) (node (lf 26941055131661) (lf 1035944469373550664) (lf 26941055131661) (lf 26941055131661)) (node (lf 135804653084887) (lf 8560262115688654241824) (lf 135804653084887) (lf 135804653084887)) (lf 3244303)) (node (node (lf 1204243) (lf 963869287847215148) (lf 1204243) (lf 1204243)) (node (lf 1414164371814629418) (lf 8412697199984778100822) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1843297) (lf 8191291226307494019142) (lf 1843297) (lf 1843297)) (lf 3473751)) (node (node (lf 972865490711134344) (lf 8634103141776224976940) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1026937276964839556) (lf 8560145008904202862600) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 8781695141208057757862) (lf 125355601100900)) (node (node (lf 1315106069726666786) (lf 1008926175378800730) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 114362968211596) (lf 8191327223218675843084) (lf 114362968211596) (lf 114362968211596)) (lf 132507124957392) (lf 1144037460855996512))) (node (node (node (lf 73735) (lf 1080966176425508922) (lf 73735) (lf 73735)) (node (lf 3288719399) (lf 1144037459110920264) (lf 3288719399) (lf 3288719399)) (node (lf 5973401673) (lf 7231979452087373643814) (lf 5973401673) (lf 5973401673)) (lf 3522845)) (node (node (lf 1243008891726479364) (lf 1053942379906416684) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1417373) (lf 8486511200076538052698) (lf 1417373) (lf 1417373)) (lf 7181492323) (lf 3457383)) (node (node (lf 15944730714125) (lf 126456052482150) (lf 15944730714125) (lf 15944730714125)) (node (lf 48933166964805) (lf 5682263784414951669772) (lf 48933166964805) (lf 48933166964805)) (lf 132506789388457) (lf 1080958478770372652)) (node (node (lf 125906229436549) (lf 1080990366486626406) (lf 125906229436549) (lf 125906229436549)) (node (lf 101553310987325458780586000) (lf 8191327227616722354196) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 135255098540210) (lf 98966516072476))) (node (node (node (lf 106507) (lf 963886879764824148) (lf 106507) (lf 106507)) (node (lf 1466419) (lf 8043744298613848326220) (lf 1466419) (lf 1466419)) (node (lf 1558297154224275530) (lf 8560145030894435418160) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3178801)) (node (node (lf 7822230220957885309074) (lf 1053936877918814252) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 175926021586976) (lf 9372026979807314968678) (lf 175926021586976) (lf 175926021586976)) (lf 13134550210374361710628) (lf 3416479)) (node (node (lf 1564827) (lf 117659824472136) (lf 1564827) (lf 1564827)) (node (lf 48933703852041) (lf 6272568601973985820684) (lf 48933703852041) (lf 48933703852041)) (lf 876645) (lf 12215058504)) (node (node (lf 100066833784994) (lf 1008922876978135124) (lf 100066833784994) (lf 100066833784994)) (node (lf 14295916691) (lf 6125039693076896153626) (lf 14295916691) (lf 14295916691)) (lf 860249) (lf 8412670146501176623132)))) (node (node (node (node (lf 1204357) (lf 102266662355002) (lf 1204357) (lf 1204357)) (node (lf 58827831877675) (lf 8486529196882861523002) (lf 58827831877675) (lf 58827831877675)) (node (lf 1761367) (lf 6494019613846566944800) (lf 1761367) (lf 1761367)) (lf 3514795)) (node (node (lf 647215) (lf 1080989266169692260) (lf 647215) (lf 647215)) (node (lf 105015642742935) (lf 9371909876321398472788) (lf 105015642742935) (lf 105015642742935)) (node (lf 12913288357932668993614) (lf 8560226103384309628990) (lf 12913288357932668993614) (lf 12913288357932668993614)) (lf 3244363)) (node (node (lf 119307280507029) (lf 8634040091381441675308) (lf 119307280507029) (lf 119307280507029)) (node (lf 117111747289283) (lf 7969732104954111623176) (lf 117111747289283) (lf 117111747289283)) (lf 135805726957799) (lf 1008892088639291420)) (node (node (lf 11208532131) (lf 1026937275353432148) (lf 11208532131) (lf 11208532131)) (node (lf 5167996997) (lf 7969741114352389636108) (lf 5167996997) (lf 5167996997)) (lf 140203773485287) (lf 1026937273474383956))) (node (node (node (lf 4630814725) (lf 117659959361622) (lf 4630814725) (lf 4630814725)) (node (lf 3288703013) (lf 981902372551442504) (lf 3288703013) (lf 3288703013)) (node (lf 9076798002144061571270) (lf 8191120070829955956772) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3227925)) (node (node (lf 10134659219) (lf 1035926881885274156) (lf 10134659219) (lf 10134659219)) (node (lf 12819325099) (lf 8412724221582542372950) (lf 12819325099) (lf 12819325099)) (node (lf 1585320401054597152) (lf 8560289158177139441734) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3440987)) (node (node (lf 10404369013426299748362) (lf 8855473077860397006892) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 56630687899719) (lf 8560172030501967134728) (lf 56630687899719) (lf 56630687899719)) (lf 1908841) (lf 139649252262014)) (node (node (lf 95119098552483) (lf 1080983769416859738) (lf 95119098552483) (lf 95119098552483)) (node (lf 6375989323) (lf 5903651739295679725588) (lf 6375989323) (lf 6375989323)) (lf 132506722107568) (lf 1080990364607578214))) (node (node (node (lf 1122313) (lf 125355600674888) (lf 1122313) (lf 1122313)) (node (lf 7449468971) (lf 1144039658134208584) (lf 7449468971) (lf 7449468971)) (node (lf 6510288969) (lf 7969786166841337839658) (lf 6510288969) (lf 6510288969)) (lf 3195173)) (node (node (lf 117108257235091) (lf 7527109346167288709164) (lf 117108257235091) (lf 117108257235091)) (node (lf 8523341883) (lf 9371972930014716657754) (lf 8523341883) (lf 8523341883)) (lf 15369789603) (lf 3457393)) (node (node (lf 1279038238836817932) (lf 102266661568570) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 57729796874311) (lf 6272559594774731063308) (lf 57729796874311) (lf 57729796874311)) (lf 131957033566376) (lf 12080840776)) (node (node (lf 8412526037914533249156) (lf 1144046258828066928) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 131956429430988) (lf 5903651740395191353366) (lf 131956429430988) (lf 131956429430988)) (lf 974935) (lf 1008905283047260188))) (node (node (node (lf 1155085) (lf 1053958872312397908) (lf 1155085) (lf 1155085)) (node (lf 12148170915) (lf 8855419052257054507084) (lf 12148170915) (lf 12148170915)) (node (lf 122610245001371) (lf 7969885249331675054128) (lf 122610245001371) (lf 122610245001371)) (lf 3440955)) (node (node (lf 152833659912198) (lf 8043699245025388494892) (lf 152833659912198) (lf 152833659912198)) (node (lf 13624713411) (lf 6051162634893771505672) (lf 13624713411) (lf 13624713411)) (lf 128108474179749) (lf 3441023)) (node (node (lf 1827007) (lf 126455917625416) (lf 1827007) (lf 1827007)) (node (lf 99135754527523827993837576) (lf 7010456379322219577356) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 925773) (lf 131953610391664)) (node (node (lf 97318121824421) (lf 1035945574254035030) (lf 97318121824421) (lf 97318121824421)) (node (lf 14698569923) (lf 7305631313796454940698) (lf 14698569923) (lf 14698569923)) (lf 1720444884563640414) (lf 9371972895929856196636)))) (node (node (node (node (lf 1597587) (lf 117659825143894) (lf 1597587) (lf 1597587)) (node (lf 129205167038635) (lf 981896874993221704) (lf 129205167038635) (lf 129205167038635)) (node (lf 52232641372183) (lf 7969849211738563002400) (lf 52232641372183) (lf 52232641372183)) (lf 3227913)) (node (node (lf 3288473613) (lf 1080992564704575594) (lf 3288473613) (lf 3288473613)) (node (lf 855784546461073558) (lf 8486511196778003169364) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 140202833862871) (lf 7674737355146901635140) (lf 140202833862871) (lf 140202833862871)) (lf 3375445)) (node (node (lf 88520954912905) (lf 8634058105779951190060) (lf 88520954912905) (lf 88520954912905)) (node (lf 117111747289221) (lf 7305703361494888349704) (lf 117111747289221) (lf 117111747289221)) (lf 131407143526599) (lf 12080971928)) (node (node (lf 11476983971) (lf 1144030865665278036) (lf 11476983971) (lf 11476983971)) (node (lf 114912724082885) (lf 7969786150348663422988) (lf 114912724082885) (lf 114912724082885)) (lf 1974385) (lf 1026938372986011734))) (node (node (node (lf 13221568645) (lf 126456052383846) (lf 13221568645) (lf 13221568645)) (node (lf 11611234469) (lf 1080981565829988424) (lf 11611234469) (lf 11611234469)) (node (lf 9076798002144061472918) (lf 7231979450987862016036) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3277079)) (node (node (lf 10403111059) (lf 837769597792239660) (lf 10403111059) (lf 10403111059)) (node (lf 105015911276715) (lf 8486529212276024311894) (lf 105015911276715) (lf 105015911276715)) (node (lf 123709622460577) (lf 8191327260602071187536) (lf 123709622460577) (lf 123709622460577)) (lf 3318163)) (node (node (lf 120409073885339) (lf 102266796671034) (lf 120409073885339) (lf 120409073885339)) (node (lf 98531217821735768159698950) (lf 8560181037701221892104) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 62129454243913) (lf 918828892184739884)) (node (node (lf 125906229436579) (lf 1053965470187470944) (lf 125906229436579) (lf 125906229436579)) (node (lf 7449862223) (lf 7969687075554907602964) (lf 7449862223) (lf 7449862223)) (lf 811091) (lf 810742501396021276))) (node (node (node (lf 1188989884648439812) (lf 139649252048968) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1450033) (lf 1080992560946430024) (lf 1450033) (lf 1450033)) (node (lf 123709622493337) (lf 8560145027595900534826) (lf 123709622493337) (lf 123709622493337)) (lf 3211559)) (node (node (lf 117108525703317) (lf 8855274919476792344620) (lf 117108525703317) (lf 117108525703317)) (node (lf 140200551866551) (lf 9371972933313251541088) (lf 140200551866551) (lf 140200551866551)) (lf 15772442819) (lf 3408249)) (node (node (lf 10805813389) (lf 1008908583192756282) (lf 10805813389) (lf 10805813389)) (node (lf 57729259986953) (lf 7305577262904345001996) (lf 57729259986953) (lf 57729259986953)) (lf 61030076604459) (lf 119858848268378)) (node (node (lf 1324083581831888902) (lf 1026922981836488762) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 1728595) (lf 8560036930209727168534) (lf 1728595) (lf 1728595)) (lf 17114783975) (lf 1080962877085319196))) (node (node (node (lf 112710479093893) (lf 1026938374059753558) (lf 112710479093893) (lf 112710479093893)) (node (lf 12282388627) (lf 8634103159368411021388) (lf 12282388627) (lf 12282388627)) (node (lf 122060489179290) (lf 7305793463174249873470) (lf 122060489179290) (lf 122060489179290)) (lf 3506497)) (node (node (lf 1252047976952643590) (lf 8855355984270085161004) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 14161600707) (lf 5903624711100845686792) (lf 14161600707) (lf 14161600707)) (lf 125909249589412) (lf 12215287815)) (node (node (lf 6509830173) (lf 954875283268862028) (lf 6509830173) (lf 6509830173)) (node (lf 99740291179273090748661770) (lf 6272613637970259607564) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 630829) (lf 112160387203144)) (node (node (lf 128104984289447) (lf 1053967669344944228) (lf 128104984289447) (lf 128104984289447)) (node (lf 1531272257522516036) (lf 6493992588950267789338) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 140204310388927) (lf 94569274867756))))))
set_option maxRecDepth 524288 in
private def p30337 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18226ddc4d309f136e62c98568835b00bc0d6465180960c9a0c1c18300f6189c32841ad846206b26dbcd01065536d617a834285270a6c14985ce9b67134c2b546378c6e18a2329c6530305180e301859a8d731ae42374db185ea10b41a14daf85ea0c9a6d6c021065136ae67b81d49b3f107c07d4d8585ea0d2a6b7ccf703b135b62f0860484c70934131821a9abb057c0424d4d8c5618fc6d44d03874a0222680c2fb05f2173a678c0591aaa36a2377c5e1093e18120d6c193043606b432c866c8ddb1b2425946eb807a019a153c04302be367a14fc29f0b8e0a9a371c1e51ade0cea2c7c3bf0b1d1976037865c83b7014c0ed46db80a6353236cc09d1ab91b560248cf08da700ec033460f80aa183a21cc439087508660398218816709646c54029816600a2368c5371a051b3e1298d6c8d970dbc6804059809e016202fc04f00bd016e027805a80c3013c03041df80a6077a03ec06f00f9086e039821a826f01c409b433d80aa0cf219dc055067501e6037807886ff01d41bf433980aa0ce219fc055067d078e02981e283c3014c0f041e580a6079207dc05101f503f602880fc80f701bc03d46ad8dc61ab2324c6ef0c91196636d86588c6f1b6c31b46838dd63612340c6830d01193e341864e8d931b2c36446b98d961ae2358c6cb0d611a9e36586a68d2b1b2c34a464d8d961932360c6d90d9d1a4e36c86928cfb19f436a46bf8cfa1b0234ec67d0d391af635f86d28cb71afc32d46578da21af2308c6ed0cad005630880148c57014c3154da9816a03de02880f68517011c1454da785fa0d0a6d2c03f19dd368e01c80669b43137c0114d9f849202126c0c0531b01367625f83dc9b370fc42404d998b26182a33dc6bf0cf5365e24589109a1300f46844d95816203da6c9c01f065933ae01e8cea9b23040c0634631807e019a04cc6310131363e22e80668cbb197403e4d8d809e352a6b0c7fd05ae204a343c6870c3535366b080988c57094c6a6405d809e026431586eb0c36017400281da9b1701c4530c0b501fd160e2c18a608c5f18bc04c4d519aa20262317c62f0c3e01726c4c5f505b5361e205811708d103e602780f8819f12c40674d858c5602620edc1db03c120be16b882e84db16b41364d69809e00ac02c4d57809e00b41b5805a8b1f17d42c7859f04d919960278d690d7e19940ef800f000a355a6b4c04f0c4619046b44d619ac20792134c5ad04d1360e0b982a08d0b1b6c342468f8cfa1a3a673c5a904d9197632e80988c6b010c12083d383320742067c09907a6339c31540298052013c051814b00b618d40674d81816a03da10cc2ad043135fe1f2848708e119d637786749afb091c6bb4d7b88aa25e230bc6170d4d35e668984b48d6b1bbc35a46e18dc61b82319c6330131358e35886cb0df11a8637786a08de707ac15046f18bb6122c2fd46738de61bc469646358c6a1bb430e466b823201aa316c21b013218b433546698dd619a2330c6db0cc1194e329861f8db6187a07fc0510132358c07f46718de619ca131c66b0ce2098a313c6ed0c4d19be33782628c33186437885fa9aef010c0424d6d80e6014c0ca8d6d0436197c6bac6ed0cd535866b086609ae7014c6b64d5d829a026403d865d8c561bac312461380720212307c65d0cca183c309861b0d1a35726b8c62f013135766ae805c8d131b6c3444d6f8cca1afc3464d6d832a078267ec03b19f935ae01e80689ad3016400180f699d300f467446718dda19c26b3c03b00c935966b180989abf357c04c463d8db618f26b1c63d1ac31b6c3174d5f8c6233e407b4d5d800e0cea6adc589116d18e637586389a97016404c8d4b0c35354e6a9865c9ab31bac32e46458dda1912343c6eb0d0d18b6376862c9aa33544319463f8c7e1b443314d5781ee01646aac6391aa71bac30d4033806606b26a8c1df1a9f184c33241db8cca0264309863283a7074c00c81da9a9b06540ef466f813219bc6a5c6eb0c55352602080849a8f065c0f746d7832e07c230ac6150dad351624284c49a87174c2fc8cd599aa17c26a0c01b1a7f00840e84d3d807e01a269dc3c1074d34e62ca86069a6f115c1e485471a2d34d60d081a30b9d185e30b86e69a67042c1524d318baa15042f84d2f826a054a696c5d30bf534ae2ee8337084134a667b80229a4f12d41f086c71a4b1a8c2004d2387d2116c690c0df081d1a8e37186a28d671bcc3594d1f8d661bcc36e4d1d88421a7c355c6f30d55346e00e801f09c534661c283a69a2f17c468ac4b31a271b8437186c69a23111c687c3e107fd343600b801f064d342e0cc823f04453426101806485170a2c05d80ea9a0f0bf41c44d0585fa0e3a681cd0316820d5c59d4d039a022d141ad8b389a030db41aa8b3e99ff0d142f2834299fb047c0334cfb8d1633e6368863e99ef066c0ce85ce887317941a2843899eb02f41fd4cf38b86172421d4cf1803e0be417d80f10516173a677c12500cd33b609084688d771bac35d4ceb840601a2674c20700d1339e375869a887f10fc2e2843899cb071c2804ce3887610e42f28ce099bf0bdc66f4ce185ea0d1266fc39f071133760e781bf0045336e0cf82228d9b1bbc3664cd98b9a17140f582a499af05bc1514cd58dba334e37986f099a30fb41f78022999f067c0fa4ccd890e0f942374ccb88960f14664c33706e9) (ReplayFast.packedGroup 6 0x15fc4824ee788920f842124bc19782302a737cee71cde2fe252cc3591dc9160e52c858314b929662c3858514b13b4629e88589d9714f43c446d19d961b42365cecb168a1b2c5a44ecb9da23b2a78fc54710ad19ce3398a509e3b025c0ef8f1b8cc63c6667c80fc9e2f064412c81de9e2b00ec05b811501d91f0e3e187c706261f12789c19903a93c461f5847c9e1f02841da865c9e1b173c6808f0b89ba008a66ac5d319aa17da784c51906893c1e0cf82249e0b028c02c4f0389be0e0c2b24f01832e07d277fcd3503e13bf60c881df0366184432f4efb808a021277cc01b06853bde314865903613bd61f183fe9de71b7c1f18eea830700bc0c14ef1877603fa777c2b71a153bb667d833e9dd71a841ff4ee987f6173a773c15102962df2772cee506ca0dac6584ee5993e0dc46514ee38bd20aa20c1c151030501ee017809d00f52c3627c8b0b8b92104a584cb09161a0d345854ec786ae3b1a329c65300b13b8611a807c9dbf06440ef4edd8c2e17c276dc61707fd3b66052824f0d0603fc30d800300b13b5e1ad836716613b5676a8ca106e6328a76ac36906d632d2769c35306be0d746554ed186ba0d641af8cc09ae7094c6b94d5384b6354a732c5e91cc93b3e59f834f166d3b36008833e984b093c0c882350cba01f419a86290cc20782611cc2306b23092765cecb06de0dc465a4ecb995a0dcc6584ec98dbe1a842014ec786a22cca5fbc4d109f51b661de825b00e200c436c4b878b92170c21e46958d2a1b9a5bdc5570aaa134427f453384b21992297c5330b8614ba03dc15100f52bfe57f8bf7029e2e1a57fc15102962dea57ec5d30bed2bd61c2856495e709646b2463785ae34b2068c0d115fe2bc40a68afc81a3034457a814f160503460a8814b15e501ee03d863701a1189600980050c493b161f08d2a96970d641ab8b4a9d87078431f80fa8ddb17ec37686f89d83134429841d783ae0b2c0ea4ebf841201b275ec01903dd0ce6310868b06b20ce4003805a9d77093c0ed460f8c1e078275cc229058e089275bc2f1069e0ce275ac19104b6078234bc03f00d51a1634286969d67147472f4eb187463abe17b83889d5b178c30346999a6a07ba2c6c37f0b1a1af434c413788da04da6c4c25d1b113aae05a80fa9d530fcc753c3050b9d19f6024832884c3142c03a855f032a076c0f086cf0cce098433e858c950f2a1c2bf893a8d73158433cc305071516ee26c85bd0b7637442b3837b042a0abc35c86789d4b375c1d547738ee614e43b84ea38b2a3a862ef86049d3f17542f84e9d87d23a6e2f485ce9d33042c2f48e9787e211ec19784409d2b174c2f84e939a1636ca748c385075938a627d84f9009638a2747c5e9086d3a36244846e9b27005c6c94e8b88be388a744c04501193a1e22b8d309d0b1aac2114d398bbe34e2741ccd30bf13a062c885b09cff11647064e7d8a6e13ea1bec37d08dd39ee1f184009cf30fa422d840e9ce3009c02c4bcb890a182228ac5150b9d2e0e26885ce96ef2e0c5bb4bc19796053c5d34b839ce22f040a78b8296ef2ddc5f94e779816307c0a68ba69ceb185c2004e73893e130a5dcc5930b692dde5dc815116ed39c60a5814d16b539be0a78b889cdb067c0f84e6b9aaa03da734c19703ee07c2733c045011116e62dc85bf0841399608583e9081a338421e4e63834a069c2e74e618d6a1b1425a4e5f832e07ec0f84e5d81120b3c0434e5b81e60e3a72cc2591ae1395e04f80a915e939562ec85f89ca708ec728c1990445393e01e806494b715142a18a5a8ce714f42a0853914a90e5633986dc87270e541c98b5c8d0f1a1c19c4e4d8a4e07d2725c0b1016a2d3a724c04b0045391e26d8e458bce173a721c24d032608b410d4505877a141419d4e41803201a26b2cd6501f90b0616082229c7f0f6c2624e3d825e00ec0344e3787c238da71dc48b0de238e625a86c90df138de22286f1080238d635186f681e70fc423e40ef81e6005c0774e3385a61bc2718c6490d8938be2e484f89c5b0fac206432f85fa0d12192c32500360cba715c045074638a617b83269c4f170c27d4e25891212d2711c3eb081d38861f584129c3f0b5c1594e118ba6134c1c2847b1c22159270ec1c7051d386e0858e198bd2110270bc2731c0538562f482a29c270fa42084e118b0212142fb4e0f8b9213ec27c804b05f20c9a706c3e9081d382e139828e9c130e142404e07863a13fa702c3d50991380e2f48e0182160a8a6ffc48508f937f635186769bf7134c2b24df9870a11ea6fbc4d509f137d6350848b1be71b142594df18bd2042c22d843a9bdf135c0114d259a4a1ada073c0e7082537b626b84d5004537ae1c180229bd30fac23d4de782de18226f2c54f1bc7134c27d4de1833208926efc17f02a937761f184728d13014c34686891a9e35c400581e09bb7005c0e84dd9808a021a16dc2ad05b5375e1c6838f05ee0eba6eac0a7013602945ce46258d0e0cea03cc02f00a2027403c8d950c72189203cc15100f1374e01680a506d6016a6e8c4d90ac91a1e343805a9b9f17843034269840a09a26e6c26704d616a41074dbf807e36fa6a8c07100a609646a84dcb883603ea6d0c4e11b41372624f84c09b8f0c0417f85ce9b8b360431f81de9b87195c24b4dc187d210326dfc20900d1354e0c88d691aa6077a6dec5e1093e)) (q (ReplayFast.packedGroup 6 0x400e26b81bb09fd01fe00d807f06423faa7afc16719c528ae51584531ebd28ae4b98455132927be4f7845513c928a65158453145140062a387349fff3fbc515cfff151a113c5154fff8892115451c4ffd8ba617545034ffb889a25ba7d9c40d1f66104a4dccffb1372121c4d64ffb891612244d04ff98ec211343ae4ff79056151c40c4ff58a8e25da7f9c9d31fe3151c4bc4fef889a115c3c14fed8f0a113c3ce428185020a0c0114feb871e0eb27f4c2f707153f9e14084d70b9d37ce2438df3199923f647e85710ae615b447f4fe58ae615b44684fe38bce07ac268854b0a591bce2f386f29fab123c57e4d2783da2e0e1a1853095d3122c2268cd4950f1114693493b860a13e247eca870aee15e447e492f927615e42ba892e92772ba42be893a805f00bc5c18fd49f9f05fc25a4e3399a638ca5c1cfcf17060fac0a2847c9fc3115c4bc4fdf9a920eba7bec4891ef93f462458abe9f8f01a40974fbf8b3a16ba7d9c0df08cd3ea62f384dd0b9d00be163802f1fa1356e2a784f8956f0f1425946fd81be2c321b6c27b1d390d9e1b6836706b6327a33ec48f156d0b661f5867c8573153c280413f89ae06ec27d402f9f663ea42b98b83063a055c1f5841301921034221813f08fa04cc16388b70f7e22a426785d51a62150401786e51f8e1b042c0850d05720cdc457415789a2152427c402f8ae622f437e8391116e356c69886df005e1924459815707aa3efa017c5d302fe1b7c36e86e70c92334c3648ddf1e6e2bf42fc84b7005e0b62711c5e50b9d0b661d980a105b119f62068e2305ee19f27eec3eb0096011c2094fdb87ca240a7ecc2c71f49345668a8e949faf09ec1614f8f9f1e17c27e9c451061e0ffa7e7c2c71f9d3eae0f58faa9f530b1c7d44b8397060b1c7e78fd2871b0f541c64fd39fa63f561638fba9fa72e0c1638fd19f523f3e7d2838e9f9b107c5b34fcb891617da7ccc5c50c112e0e5c182c71f963e644a84fcb8ae63e644524fc98dca1b0428642b98bc23c8c15c86089f8f182c30285c5057211f27d7c5d5129d3d3e26785891e9d37be28084fb064237ba5c1cb83058e22b42b9899a9ebf115c4b64f2d8a9e16da358c6c90d621a9c2ed83e109163d7a5c1cb83058e0b243df85730fb92e0e7d78b8307aa13142608f2d03121192796c14501e53a3e2f382a497070b1c7d78fc71f9a3cb45c18573137d2e0e1638faf1e5a05fc2b9897912a209ec7e48e8f170613442a48f9d1b4e13e41cf85b719d61b2a796c8b31152114c0bf88a504f63f245c18da7115e3f2c245839f096a32cc65486c706a23cb27e6c8bd0ae62752747c9bf1f9225e422989cd065e34c437386c9096a122c4d483f11d1d2e0e1f88e8f0bd22e0c1974fcb9152369c457848b096a32cc65f86c706ae3cb27e4c46908c20fc474c85e917053f1e1638fbc9f8b17a4085843a9f870c3c2014fc187aa13127dfc077075d3ef67d48fbb917215f44e34fb987aa13027dbc3d50b5d3ea62b78fa89ab7356c45e4fa98ae622d253fcfa914fd3ebe1638faf058e3ecc53f4ea786063a9a7dac98b0afe22e27d9c2c71f5e0b1c7d44fb18892114c55b4fa98ade3ea27d7c38b1f4b008400d8fa49f5b15cc2b888aa9f57179c7944a7f94fe15f42bd88fc94ff24bc2bf8a7e9f5315cc2b888fa9f4f0b243ee4fa5860a0bdc27f84f90a9e07427d1c32709fd3e8629c8e9e9d0f1b847434f9f9c323a3c08584689f3b13442a484fa9f370fe40a3847c9f330b7c2f186089a4f122c6934a3d8892115451e4f9785fa0e2a7cacc9319160d346414f93889e17c27c8c5e10b9d3e3e36f86b519993e362a088929f1705fc3d54f898b6a09942a94f8799a2103420782f71f0b03640114f839d2a12241ca4f818a8615144bd4f7f81ae3642689c4b51a2617c27bec48b155d039e18f80e69ef705942614c25813e30926f9c6b51be53de61f980229eef13e427f81c30aa93dd62f182a09ee716f42f84f71860a0bdc27c4f6f834e066427d4f6d845200841c7465d8a7a3a7a16cc2d90cb93dae2a385f09ed3161c29e8d429ecf17642c385f69ecb0f244bc4f6385ba0a8a7b0c16902e6049a545c48909162a2a2c2c5850b12273a514c44d08ae28a268fc3e31d1a114c68f8e949ebf0ffc210834d09653d7601182830da30fd42e746cb8da21b2a55cc48f15713d6e1fa81111c313d66025832a9dd70c3c7754f579a3e17c27aac6b30d853d4e22984029ea308f42da4f4f866e14327a6ce950be2175c4d64f4b861e34427a4c6a70dce3a527a3c0f508453d1669b89789e871a9c3738d309e831bc44d44f3f86423cf60e684fe9cab161c72a4f3b86560eba6b2c0511ac93ce62848cd49e6f05fc0a94f3580d2049a718c17f096e38c40a94f33833e08a2798c0b901e13cbe14f85ea9e5b1b8474a4ee79cca271c2b689c89ccb15d42b789d28ca7028c329458d87721632130c24d04c1060e04e81828673029c19c4e5980a6396216dc45b1cc9095612a82da9b8b09646e24ee18bae3b9a52cc3c114b13b560188ee09d8f0d7c7634ed39da63b5252dc53914b5086612a82189e5704940364e57814a395a6cac0511b2900e601c8068827f04fc7884f2984f60a82793cd5500b53c962e682a49a8f07dc6a346258ac61662307c6250c1d3c8e25280f29e43011c0784aad921a15e45564a6594ca) (ReplayFast.packedGroup 6 0x279440e84551031279641689e521760f541648d5d0b02351613385b49a3f0f046a249e5905a00e485d82c913ca2074411882d203a0dec1c2906b1a3e208285fc1d1217b065c81750bb8ff215fc40d4e4784e6391a85ac49901e5407685a90869e1b0fa47864c5786360fb42094a118afe15cc5084c3b8b22159a368c5e50da130d666d905093df427c4f74b9989fe012480e8fa297232e4462b8b9f046230ea5c8cb91045a08d45cc4b91972208bc61a48bf85ae22fa85cc2d7056142de83d8e9aa16b37ec2d383aaa16714041cf85aea01b171480650518a5e41446d350b1827a2b2274dc3f11d3542be2698f9d0b22394c2b350ab85a6350a69fc1571a7e3e72843c4d309f6421c853c04b09f142662a48e809a7f012c69f8326925724ac84f419b8b96066c8104ddb803a376a833c2f70045407617b84fe93df134c84589e3803200847d1492b9f4a0e2248dc303071100e61668039123620540b084130b9213fc02184130b8a1734668819720ed00e616480388c6b27bc22b89e282bf4254847901c80730b3431a82cf0072057c221892b0eae115440e492b8316132409880dd20cd057e48d8157105a057c27f84d313c9057e31a815f102a0b3c02181d120ce065c495506787aa022231ac635059a28aa31ac2cd21320b3c48d8815214e134c27f84f90086427c0e886350a6e41ec0cb85670b0242ac83385e9215b044c1525067a0ce20b2855c385011142a60f8902ea14f246c0ab89e5105942963558ec4a147107c53050a1888610fc514509f89a642762b5819921154266167891b0042006c26a84ff059a074284ac2731d3542161c38dfa98eb0ab43914c738ae62282590cb2118e60d4c63a508386a22cea4f2cd5d10521624413491b8592246a4f1c9e308a62792436c57f10d9340e1ec85b69237246c2a482cf1a06399a7f7c5e720f6173a661d0810b9d246e48d822b1a06330c733c2670b6d276616b89d89abb41ac40b82d71a85330e48d822b04ce0b3448d822b198601140b08d5d123608ac68184c9098a00e473384a102ea049c2324cc3923608ac8428815123608ac6618e67863a399a7f6cfef1fd9330e48d822b1a06330c66d8db3210541760898e14998713dc2788537123608ac022803919860b4c0448319212a4264514882d104641ec82e81a90046426c2e885f10dba334c378881ea1370a9406085cea0bb20b40b9822702d237ec097858120b942661a28173212f05dc21f509584560114044831908c211a4849c5e90216424683d82a4998713dc278891b045601146618319212228a4416829f20f6424c11381a9021a008a849c5371bf61604083905ca12317a483d82a09987246c1158e6692370b3c133891a996f32dc5a58cc2a11f17a4368491b859e340c48d85b6a11b134c2b58f6f2117088c2b5508991d2114c471508789a615ac1e984fa92370b3c48d90858746399a840c27704f2008a48dc91b059e4202841c59d0b6942062ce8d030b6941fe0bb8e14a0f709f483d4d03808a340a83ec175025d365e0828126923713dc2788537059e01146fd856b0b02169c7368223034a399c70382cd02ba357440a90770b8a17a4240891b1257416c262491b905a28a448d8cd492471284262491b9236365c459491b9256248c243891aa0f709fc01150798f02114c3c24ed980a63b6283bcd8305492a2e1e284b68f3b2a2c3ce50758272034c0c28162a0e717a41fa827f0b9d41c61f2848f1a5541be63e8c9d05d630c2836c839091220ea835c8270a822062834c10b1f8a10fc1f98344a02f122480b506799aa350c4dc906585ae257a831c10b053d41862e682a0953311a470d8460951b3ff42f847a9878e33223d2c2e705d230623ceca8d091e2a623cdc79b0f4a123c3ce47a38f52121c3d1505f8bd6173a82ecd4305ae1d5282dc17720a941660898e18817702ec05e85cea0af02fc14f505582ea0a7a829c2d71ca911461e2845095930fe423e4a938942044c22047a18baa2b22228c30d08a232923ccc79908921e823c9c4550f2528f63a084490e8528c651e8a31089e2a4a828c5e50a59413e21e8175086d41362e985d71595282e2e98a0aa0970844375820ca09315142a1885ca08f0cdc21250458bb640e42fb4fdb87c63f6a7d8cfb1089a2a3a7a2cf4513a5410e2f285cf1e17136c78550419f52008a81fc9a3089e25ca81ec317082540ee02583290042075281ccd6308453c362f28f0ca06f170423850359a46266a819c0f5053d3a1674286dca06306e40e28022a05f17a4699502d87e6391a2d0c1771d4502b605685a104a219ba486c57d0ade2432815c6ab0db940a6198852a9c7338e42fd492f925e15b42b9856f12612ace244848b1565365e2448d968f371224245879aa04f3a9c1c7502580420fea80bd0171dc5408e6e3834aa04313e402581d0a03f0cdc65a501d87e6337280dc3f31f2134ee1bd8d3a9d070b4c741869ea0330fcc2e74df588a237d468850178d6e40563518ef4a027122c7b350118bae3b74688500f861a3442806c3f11705402e2c08604a013134427e4fb5890a3a8a535ca6b0afe15c44864a6b94d615cc4794fad9f5a3ed2771c3e308e139160858ee294f7006401083269253134472248f9925215c42b988f8925329ec2bf8928a00f153c0e48500a00b114c22a8784955b2ab42b68573121d))) (q (q (ReplayFast.packedGroup 6 0xfa42f4810b087940e62448afc9a2f175c2438d168d0b176c81c85fa86ff0f842ed86f10916111481c431588be1052179c2f306fe1a1418a4df187d237c2897ce7f08b201242064d1d9a1e0f8468e437d87ca0df2896c10b025930ee26c8c3a8c4b16a4312512b817202f423e506187aa0e9a77bc5911ba12f1e12c81e4970b171483046e38a1209643714b7983d608320a8c151029e052c5c2415196f205445fa4bbd977a2d7a5dfcb65177e05345e34bbd978a05345de4c25806208d477b8c24a253398c111463d8c7a03da893c5790aea23aa891c01722454456025802306364452892c4f52229448e00f8328a243067c0f7468995b6114c551401385fa0d2a006c6890676003400981daa23f122c88ec17f0e2919e63d7817f0e3513f633c84811fd213f2880c4d12201446e24d847ca233042c0975117890e12d2849d10f2125445602581d8a22707b40e85111838e2fda887c4db068214c2886c3e108923d2420050bd84e642f485442fb838e04fc67284fb051e0bec024910b81aa008a33cc5c90cf21202884c5cd0b8e10ea883c4d90a5944161ee83aea207134c880c54b09f543fe1c3847aa1fb012c833403785e600dc00a462f809e18ba87dc2270446069c2b250f989720f6287bc3a1010e006c1c450f589a6159a879c5930b6143c62c985668d231a8434850ef8136009c67843e781620f9c21150ed86f61592875c563071543a609a8d7ea1c70f842104f398a163ce2859c353194d42c622b8d791a6139d673a85f0a11f164c6fd508d8d42343a7b6cb0b09fd0e361c68dd69dab149c0f8408381060eb26afc5631ed9309604f8ed495e70154612458f84ba163a343c05315e50ce60288d5e80230ce41ac8cf901f200440018686a1070f542c8838aa0eb00f46944f85809234340764eb18a5e14b426d83428b43168469c4da380920c9a495c4a30989248e0b48608872b153c27d418788be103a09cc49b0989034e1ca8e94817f159c66d853480730b34167892b0072153c05f8139063a034a09cc3d50b5e055c27c84d30b39034e01c854f125602fc1ea818721ae04fc18c802301a6248c23240d38a9e16dc0c385af0592062c069845d098a04e483a849d02023ac486d908d0b3a3e7426881f71705061e0c384c892470f540c38922817f00e449590d70a9e04fc05f831d1f0e13e42e48f85082502fe05f80391256435c2a7813f211e13e42e585c309aa368c01190b102ea1d4c0bb82a29b4724ac84781570072153c27c84d5068a134c05f846921ae3fac6d190b314521d5c5a4ced3166a420c5a450b3827e13e426a8023068a11a40878b86a11f02fc01c892b21ae153c09f83190046423c2e484d309a213d4871813d0902167485950e782222e1a871c5c30b92008c23490e3145212b41a387570ed61e6c31886fca1cb019c10950e3a19a43760888345087943360fa90c0a11f00e42a7813f1256435c05f8319004611a427d908f07f204f4240839f0eae1d4c83d90b721ba0d1c37586caa11f00e42a7813f1256435c05f831900461d4c83d90dd211e28a486650dda19e43562f381eb02220a92866c0390a9e04fc49580bf21ae0c64011831908d21d4c86b907b211e0d1c256854f0ed61d5c27d86eb0f361bf66628cb306be2d1a153d07b211d02fe49580390a9e02fc18e86fc817f00e449590d70a9e04fc05f84f90b92172c26a90d50072153c05f84f909aa172c2e48157059204fc49590d70046034c8718139018e040c082834712aa12b423082e5129626e46548c99198a32cc1a890cc817f00e449590d70a9e04fc18c82a70b92172c05f90d58046034c09e90178202031a05fc2a709ea172c2e4892b06320c2401c854f21aa37bc06990e3017e031c08190dc817f170c2e580bf19ae04cc4aa89451296405c4a450e381a6172c2e48a29020a04e406350e182060a9286fc10b1f8a173470a42a78072153c27d892b063204fc86a90d70046034c09c82a708c2437a153c0d3020a41d41d282a70b6e080c09350dfa1ba41ec08190db025a07e415250dd914a15cc4a850db8b8a171c06350d5925600e42a784d321aa436618e84f8a1af0c8480350d5807224ac164854f027e134c27c84fb0642427c715907520cd24ae167892aa19f179c0f58b829f0f135418d84f892573eb401c90cf2196153c09f84d309f213ec18d892b07d64354164909f1f0e419c83d840b027a043406350d5a19e00e4495854f09a613e418d90cb027e1d4c01180df216204f40b5808902c524ae2a784d309f60b2449547a58f4a434e63682ed183d433e8678faca1a3140427d84d5064d433e01c854f059227ba866c2d712ad432e1919006a19305bc14f50c7853e07dc27d90c58b96170c15150c383ce06a2860c067041d149629285ce8edb0b5c3b649ef89a638a44f74daf8a9e3e7426881eb203207246d7501d82d2049a80cc5e70a6100e616780389abb135c0de84fa93c7135c4f14d2784f640ba4f2c5e920311e862eb87a08073279401c81571f3a1524268831b06460b3440a871f03a2179c6918d2680730b344f28039102a42ec18e83ad1f4a357420980df0e3d357618e83af0b8a17242e683eb09f23fac2d385671cda41da69fc0df0316117c261817102c527964f282cd1f3a055c02584d10a92205469f819b03a2179c0f68319054a044c5c149e5859a) (ReplayFast.packedGroup 6 0x2d82047c58f16b101b603681690c4a2d42036cb5b00da2bc412a80010012023c735805884ab2bc45ad825d1e3a2d440b2816b169e2d9c1df825500562d4c0fb86e3014a2d6212ac16b16ce17d41df81651c962d3c12e80511a9602940538b5916c607fc5b480f70c8233e433d862104aa362402f8b5705560dcc0cf822316ca09946ce462583c205dc5b383bf02de2d3c0388af101461a2c851862516bd29866d48b4e8dc702d4346c07106711a2e578809104ae09741288b5716b62d640b9816f169a2d3c3338b53005633c2333cd4705ba394a312c0711b16363420b802d1b6a2d72283c04f04b6141c0ed8683000a457a216c6250a4e10b2312c41700420d2c216c66716bd0a460fe81f100d22da401e803f201200fc5ae803d09d6006c2818b4d01fe07f4397812b10ae0d445af85270686148c5b58417085a10c407e8b67052219045ad86bd0b1d107614a85cf1a02030466883fa867f03fc5a0433b81fe2d44055833b0a06142c2848b6b16d23adc5b0817716ce05bc20f8b4f00e235345308b57049e18945ac433b8322078c3318cf90cce03f2178c1911dbe078c127850916b22da4136c20904d907860fe9004836334f4034817716ba00645b382f103e2107c2818eed01f9065676680ff801e0cfc0b48b5b00db07f40f0400f80da2da45aa841d16ca04946d2816b16ce003c5af8dcb19de1bac5ab801b004a2d4c2758195068a0d0c28184331ae62d3432f8611036208b407f8b58801f46745aa806d16d2142420e8b651b4a2d741a882f102d62d9c1dd833b0d1a353c3458cf903c6003c6cf441d80da17bc5b4433f80da2da479585ef16c901b60368b5f067e05a45b58b5b083a2d641048ce680db01b45aa820102333f3400d806880db05a45ad8ec300da01a408c801b169a3c245b58f1b06851076761919f083a467207fc0ff024a1b8c5af91a519de105c77c46e3824a3afc5b48da516ba0eec17883510dc601b40fe8b54a34b34245a980fd00da19040fe8d4f1e2e2d5283cc32f16c1372e0b48b5b02ce09640b58165169a2d9c5a78e4b1b9619046a78edf16a60784101823b04cd372e7558dcb082e2d9477c8cee9d8708240f0c2e716b103fe0b48b5a801701440058d7101fe198400781e0801700240058ec2819f0ecc0674f1b882e096c78d90790a0e2da48d1cce91dbe2d4a83cc25b03c93f3628e83449e3b0ba45ad4f19858e08a2766c2e916a139266808e489d6f3adc1a6907916b93ade80283c106f636fc1d4839304122142335d00516a1199e0bb8fcc883b10745aa8f2b1a7a2d945ae824f0cce33a45a9466783223b7c78e86670d1e3ada20ec25f067e2dac198851b040239b40f881f31cbe3cac5ab801904fa2d4c1258b6500ca19ac1168b4d083a201421f8eb582ee380a19fd19f02ce2d3478c8b591d9a2d54100919f02ce2d3419f812516ca0ef469e8eb516b93b3612883bd0a160794331866719f21a3c76680fa9e33467c1de8dbf04122d747958b651d6b3adc78c868a867f019c3188b5d233e00f45a9833f16aa0804036433f867e142c3468d4f1d69467e8ce841f233d46860cb81d6a33f05ac5b3519d82ce2d3275ecebd00d1466e08382a29fd30e7c7f45199859e44a28cbc2e716b546563328b4ca0f336fc802c2ed16b12d061768b50867f142c17883bd067d145628b8514966b2d0459a835919492d061a6835316811e5683c900508ae1e5289ec45722792f765ee8527065e0d14010830103ea15ac171859ca327174c2fc51878afe1e3a480c57d0af624025eec527065e461a509c87b05ae21224f0c2d71425277e16b89de91a70b5c4f04431886210ac2e748bf917e234a3b6c76d0ef12dc65ee8231045a2dc25eecb6d045e2f728c8c3b31b15463e8848e14a31b41ec70a518b822646262f4843aa30f461c2938348a30f149c89d859d0ad6172c0d1905d03e914161788504a30b042c2305183808203c28c0c04901e145fe0b780c6a2fb0bdc19551078b22441a8bdc189098d45e60c484c29a4b0f8c692846e93bb0b5c4ee51778e5a05fc38451738af6238271ace351de92cde1ac834d166d3b961b18cac995f38a41924b4396860d7c6574e2387d2388a737c1c7220110061f0844908012efe7378bbe977b09147ce4aff8a6e0d7c7724afb95fe2ef257bd17322ee2bdc1168afaa2ef08bc1188b1289d72d4c2758b5ca2eb07ac29885cb054145ce57c8b11046a2c6a8a4c5df09b245228b8c3f1090545be2c98f5121e145b6010801f050914d6268852b0a6a152c8904b0b863a2c2c703516b87ee452a79ec3231e7945a626b81bd1c0d459e2528d6ca2cb14d46d38564a2c726942a2896ea2c302c407d43a187420f6a8afc61b00b137661d28dd8a2bb07d4105515b8312456625084c2953b00bc23d47af88aa1eba42aca4b08a628b23d7c45715391e8e22a88548f371e6c3d187aea2af13642b3515589b2165c2b35153885a369a8a8c30308ea0e3a8a7c0bb004545361f5914b890244fe0b8847aa27b44f422a913ea293165c29545a58b0216926d6c0191b59451e020808ca28b072c5fb5143838613ea8a0c31d081944fe2068794854f0a9c011513d88aa3fb41f48794a27717842558608a273153c2d751378bbe165c296513587e2246a899c3750d223bd210bc8b712c6085c4e64f7f87d609ec0a38f7ea263)) (q (ReplayFast.packedGroup 6 0x2d843178eaf005a2d7202cc00316aa014c0068b6300222d340b38b5101560ec40b68b4f00e205cc5ad82591ae2198402c811d00b501660068b6300222d340b38b5102ea2d9c2588b65098e0d5420c8785021228e2008c00d16c60ec40018b5500b22d440558011083e2d9c0bb817116b62d3c72582590d19016e0018b550dd63c5c5a94011801a2d8c02c8b5101560ec402d8b5b02de2d3c6c5800316aa093c5ac805b16b600345b1805916a20ec4055801115e2000c5aa8ceb06762d4a02dc00d16c601645a883b1015600440474059801a2d8c1d8800316aa003c0b2816b02d22bc45a78b6716b6029c20f80b2801b024c02d8b59001a2bc40018b5500b22d340b98b5b1e2e33ac5a940598146003457880ff0126016c5ac805916d2000c5aa80f5025634245a9819103c6019400d80668147024c02d8b5900b22da40068af100062d546758b530322077c0f182f104b6140c0328b5f16d6006c1a485ab1b1e0f72049c00d15e203fc5a8866319f2024c5a68da9169e05bc78e409382e62d6c006808f832a2bc2032c5030a120d145af405b801a0cfc5784059801a2bc407f8b5100062d541368b59049e02a40328b6700c201640388009169e05b45a6805b01ed01960328175169901960b88b4f00062d546c0805b8c7e016a030c3bb00ca2d7a02dc00316aa00348d18af080b300345788ce916a6000c5aa80530c66353c0018edf16a900360308b5b02e605bc5a68b4f001a33e46d4400d801a2da40308b5b02ee2d9c0b7816916a2028c02c8b5f00ca2d3c038800316aa014c3108d6916a6016c04c4065877e0edc5b5806516c1016e0018b5504a6093c02d405980c22d6c0b78b4f00e205a45a880a302ee2d9c0b98b4d1c9600345b4800316aa0eec20f8d9f1db2428c67c8b5904a618845ab8d6900b22d4a030c061169a059c766406585fa3c22030c00316aa096403080fd16a2028c33240618c82353c0018b55001a2da42998f170c5602945a9805b96ae2d6402cc23b04d100360018b55001a028c5a8816702ca05a45a68b4f16b603f46e2864119f200146a7862104a2140c5e340258b560f72006c06500062d540128b5f0a120d7c006825916b606c4027cd5500c1009602d8b6100ea000c5aa80650a0e2dac0278b65011e355c6b4805916ba2d4c01280051b6a0bd467085e50856140c28f85cf03b63aec140825316b2394c5ab408f80ea000c5aa861b0c3e18e472c811916b5013e0018b5501f22d9c1b980610c36187c31c8e5916b605cc0b78b4d0836013a02dc2fd00062d5407c8537065e369c67f8503011e2d74016836b00b6186c6ac8d7316ae024c6828e5b07e205147318228812713642b1852c811f369c197839f07b23e5c73f84d9195d0196049808f16d603e45b383bb076e2d7c5b082fd00ca0dac1978b5d073e0f6484183da80cb024c07c8b6707762d7c032861b00c103e60018b5502ea05dc04bcb4d0a662d6a047c093012e000c5aa83bf16ce05d48ca40659ab2025c0018b5500ca140c0f240658c72024c0018b55011e2d6c0328b6702ea14cc5a6408f82e605bc0bb8b4d1c962d9c07c83b7082e004c5b04065876e41e2001c0650c72000c0f78b5a80db2d4407f8af08007019431c808f000605cc0b781b1169a392c5af806d01f62dac2168e4c836305cc0b78177169a392c6cf8b6680cb000c30d81b100ca2bc20d8c00303622da40ff81fb16b22d4c0f0c0a51ad106c600181b116b207dc5a9802b04a23c1402f8b5106be059c5af8b4d0a4e01b45b541b1811e000c0528dd300c235a45ae837306be2d4c5b28b5f1e02149c6da8b6b086601b45a6408f800607ac0478af103c207dc0fd8b5916d202940d8861b1ba608cc03041b1800607840fb81b116b107860478af1000607ac5a9802b03c22d640ff8b6904a2186c31c81190431094602f836b04670d7c5ae8ce116bd08665ad863903df3b3407ec16702ca03f20f0c08f15e200ac05280590c3606c631c9197023305cc0b780fd94c22d32047c00300cb03fc0f08b508007000c0b38b51000f05cc78e40038006001c75e80ff16a239041484007800e2dac5a6811900ca2d7a001cb4d15e2023c051800316ca06c407e8cf90c42018402c837306ba00ac5b48b5f1d662d4a003c007003201a45a68af1011e2d340bd800316ca04a4155408f96a205a45ad816b16ce05945a781ef03e2001c2818b6b1b520efc12e86410dc61af4052808e83df2d440b48b5b02ca392c5a7818f032e067c5a98b570466086431e866c80072bc4051800316d6001c0cb8b530056016430d86391e3a05bc216804f9c9603ea001caf1014609540278001000600ac19c8b5304a2095c78e8b590cce2d5a027c0a3009e01640048e6a809f013c0518cf11a962d3c12e816f16b506c65b2841b067901961de81b1032a2d6a003c1f10a362da476a8b5f000e0194578835f0e4901965b480650d2e00f480484eb0e5d001e0f78107169a001c20f833d96ce05dc0b58f1d16a10a461489004800f07bc0838b4d16d207c428180fd0c8633e4347862107722bc41af805f000e0cf21dcc1ef020e03fc148866a85572bc40cb8b5300560aac5ad816902e605bc0bb8b51169a392c5b380a3083601646aa80fa8557067c5ab81a105a60aac5a88165169e0b0c63a42ab85a63c7212ac3bd077e0ee45af8b6722a6) (ReplayFast.packedGroup 6 0x12f44e9869713aa17e472a8ab113992b2e16787dc956316047738fe31051298634b89d50bb612f44e9897914b7113c7b54a1f897a274c2218f6b12f11af616982d70d791e4e16382d712c91e0e04988b88d2f25442f1868f85c6182225ec783097a1a3c75189cd12f2150426184c10f2626a41a4844f066e32d42d386970c091e4e0b48dbc8f071d9c22184bd0d1e3a8c4e68783131625e422e845f1352266c7a1900e8c7b18f42064785868e32d23c1c4bd0ece1b6e0c48fc08d7f36bc0ab46bd92ca3eac4e6468f897a20a43b381891f82262c2bd89c71f5a09942a780930d0f16742d844bd8d0e0f5425c84bd13161a3c0bb857f117220a413287a48d3b024c414469b80721f7234bc5e312a11a3e343897907aa262c242844f08aa26a43b3899b0932127c69189b513aa1f742bf88b9058e2594346c13505ae148a343c6870b5e16d4414854f04ca3eea345c57d11711a1e24285810cf6110c25189d50ba62bf466a86f70a6e1ab47df849d094205dc4da89a907ca1084198882912a2179c8ba46839af6335233dc16b09911436266853b0a1906c60d88cac8ce70fac7ee8daa8cdf0f6c260466d9a7a04a2335c3c91991199e2f2843c8c1b12a423f847b02de171430646658b2e3742331cf19049519862a791428cb70e148a583f901da01240208e908caf166c2b2462d8c5a113c3c9462d8f0211243c1407380e618b2321c4bf07b108d611a8b7116dd18fe6ed8f208c7b3d7c2614633844206a2222ceff0549057e139815e87a3042c6a0825920f642fa136c2d304d90ec625283f11bf1060637886f90d620f8422285db09161bc41bf862f1c6e1bb437b8d9503021ab432184210d3a0ec41e8462f888a38ea315c0a30b923822312c9a912ca188e16b86f08c3f36842b5460f84ca16c22dcc3eb0b1f0e148a5452989a6028c02c8e910086090404241f38a3607ca292c5dd0b721442291cd2d0dea19d435a90370561142689f8148846b01dc5b88bdb046a2f82283cdc7068513f600c801d01d913ae00e802114f637bc19544c7809236da24bc0451b6d12560fe81f0892702f47bc4483889e0cdc7e48d3088db0394207846b8b9a0fb41f79031051d10ce27c8dbb09aa3faa216c2731c8e4102215d07b08b644c41f4800d205d106e89f8d9a810f0104043441987f20fdc66e43cf8bca07ac6999063021617340bb843a877f07ac2f38d3304fe1734831854d221e424c83a80dd1ec10ee62c98dce875315fc2bd891c87271224730847080db01b42a385450a822b921b9c02104450cfe1c28db8867b048c369433b803a005c0ea4339936215f445842ff8b26181a178c3e907da433a157c10704f63d8a155c31f08250a4613980e1051d09b610a82ae84d311748ad41d784b2075a12dc4db068214aa12cc047007a04b212ac273205d094e13984d102be3e72128c24b058e357c1d5423385ee0e3a116c01f003603aa114c51d065d023e0478ba3172a08b45cd4219890e2b2a0f7cab109162b3a0f2cad115662b620efc5c50b9a0a8a0edc3370a2506c659a83651675065626c84d30aa10466037824d045e19ba07fc9cd0a7a274a07ec54f05f503e601c813b1e45033e1f491408167378c27e40a988ce103a052c21f0ad5028e1c2856a8133008c668903c812f02141d640958b96170c150409383864402047c08f18b208c461e408f846a08bc61c40758b5609aa036ca5b0ce501960cb8e4880c312c424b405d873e0f6a02dc65b0c45016626984fe809f14646708f090aa20c0427f402d8ac608a2008c47d071d003e2fe85ce801b148c29485ce8017149c1a240098a421492003c2c71e0e0b0a001c6050b861592000c00115e203fc5a8800316ce05dc78e400380022bc407f8b510006001c5a64003801a2d8c1d9805900222d7c0018b55001605bc5ad82590012140c1a4832f082e2d8403a8d648017000c5aa800115e2002c1278b5919d62d4c0c88b4f001a2d8c07f8b5109620ecc0088b5f1b5219043218d4f0d7e078c2818349065e105c5b0846d0925002e5a780711c9600345b183b300b20ce2000c001001a2d8c02c801116be000c5aa836f06ca0dc45b28b5d16d233846da8db10a06146420b843316ce2dac5a6806104b6002a000c00d16c600041d9833c800300345b18059005a003c5a8800115e2013c5ad8173169a05bc5a7800316aa36a432082ed1a9e2d646758b530322078a027c00f1d9900260018b55001a2d8c02c800904b21b6a004c00d16c601640088b5f00062d5403a8071012a2d845a782fd02da2d340058417068500060068b6300b2013c038800100122d3c0b68b4d1e4e03da027c00d16c60164016800316aa013c02e400f801a2d8c02c800316aa003c0b38169012e2bc202cc0a7015601b2016c503005a2bc40088b5f001a2d8c0018b55068a0d24197801b05ea0bfc20b8b610752019c03a839302122d343438b5b02de05dc5a7848316ce11b450f402d8a0600445af8059068a0cbc17a8b6116ba01d4016862e80b3000c5aa804f84b22d6c02781188023000c5aa8011169a05cc5ad8259001a2d8c0b38b510156016457883590762183c2858b6b001a2d8c0088b4d02ce2d4405583b102da2d3c038800316aa014c0b98b5b04b21a0c34d817516ce12c402c8af106b20f3c1c880cf0b3e026432b85030b3617cc24a846b08da)))) (q (q (q (ReplayFast.packedGroup 6 0x266c2bb857b0ae20b3c16582c712c201fc4e489a912ea15ec4e587d91376265c0bf83c5061a0b5c2e984b70dda1b1424286750d4203cc1ff81330b8242e24e9c9df1405273625389c787e203cc23d816d087e10ec17e8cfe93370e441f882cb13360b6420d49bfa16a12647bd49b5826637fa4d4c59322cd266e22d857b0ec5262e061814892f30f94247842092cb175c1f284870be240ac21048b98ba627e23eec0d701c6008a358c4470d611e862ed8fca8f070d5c59b46bd870245aa2d9c5c90b65096e2f2825a8d6f136489b419d833a449234bc45b22611a2e2f2910e8d070fa489746258776428a1dac27f213502b61da80ac8b670fdc8064261877a098228fc5d30f4114162f48a92897b09f47d444338a8a3e321e7ca371492122c52143bf808e34a21cdc04505ee0e8c194436f88ee0e3a0d8c5631bc106061a8850482c31714792415b82b62cd41ae8355069e2cca0adc15b02c20da41b08b3882c3327c1b78b3082b706c4650410f8b86172c81140ff81ca39e203fc07f021e056c1cd89d280ff03fc4df83cf13aa01fc24589a9091226d44a8810f02b6274c3b38e9912f215144e388291fc6024c28f407f821e17bc4ea807f01fe26fc0b089a9096a174c3618cd3097a17ea0b0c9d500fe03fc4df84b502c238cc3614161882e275403f80ff137e12d436386c30dc2334c4a887830c49043e07f89bf02c226a4226818113aa122c087418182c226a42eb80ff137e113403f8d13090a1a5a0b0c16113aa0604171895084bf1b7c1f18eea830303fc4df816113aa056c4e98d39139a1784304848500fe42c44bc416182b6274c07f89bf0be60f3c0b0810f091226d41f8818105ae2a744b2418181fe26fc2f9816100fe0f3c0878489136a254474a86e90d021b9c364815b13a6350c17785810ece20a412f84b7078216cc2a68e9882c30f3c07f89bf08a6266c3b38df112a1043e03f80ff137e35e474a40f984ae01ca03fc07f138e03fc4df817f0fba0b3c345407f81fe26fc0bf87dd02b6274c01c80ff137e1d9c07c899b02fe1f7406f897900fe26a40ad89d302c216844e686b70dca1b7434986ab0d06043c2098309063a332c4c5410f81fe26fc1ef83eb1a56121c4da40f982c2056c4e9807f13520efc35080ff137e343c1848157139a1adc36e86ab0dca1a4c1fe818109162754258840101920f842eb876702f625e42308683066e10941bc80f500ae04a203fc3bf0d42056c4e9816101fe26fc0bf87dd0ece348c4cd843312f203e44da8ef506120c344c5807f021e153c414469d896634ec237443381fe26fc0bf87dd02b600e44e943bf82c203fc4df817f0fba1d9c0ad89d30dbe1bd435b8951139a16847ce89d510520ba41df8f4082c303fc4df817f0fba1d9c2268453206a26a20aec103024d056e0ad859f1dcd056e0ad89cd0d3a2b420adcff101fe26fc0ad899b08a63a7c4bc83c90af222e437386c9096e05fc565415b8b3e3fcc0ad89a90ece116c578859f019e3b9a0adc0ff137e11342eb85f10dce1b240ad8ad90fb9056e07f89bf089a05fc35e410f89f217242e5815b086637b40ae810f018d056e0b0815b1e4610ca578c57713151af67b284b68a3f0fc42f480f308f605b47d28e191d2e147c0ab8f9d00963fba34dc4851a2506064cd89a907c2175c07f89bf08a6060425a86c50d8e1a8437086ad1a1e17c4210835112f106064d485d701fe26fc7a280ff137e05fc3ee882912a21d9c083859f05d205ec4d480ff137e266c22982cf117206042be89d5138e0b8c2a790c708c21e921cdc68312f106062eb84531a5a060437686f507364232341c5410b4227321e7c48513aa174c07f89bf079e1a0c4a889d50d3617ec37b86e102ee415441481eb0d79287e1ef8f4703bd1a6e4ea82d305ae25444b2869b0d8e1b843c1c8291f561af64e686b79a6225e234dc0ff137e3f3c7d34683889625e21e7c0ff137e3f843b383cf1352275434188b90afa271c34d86bd12a11a6e07f89bf13aa34b437c86c91f9e1a6a341c9a9079e1d9c414868301fe26fc4ea826512a21adc35ec2d305ae380c13d89648d6f16dc1e086ec8d0726a44bc853701fe26fc4ea845701a612f6169895105ae17a44b2876704f638021e7c9d312f203fc69b89be81ff1d9c35b89d50ba61e4c24284bd13a62bc44cd80ff0886287c22e86dd13523fcc66983e101a620a435e8f6705a6254407a8b3a81ff2bc44cd86b713aa12f44e98793090a1e0c4d4882912a20f3c4e680ff0b0e1a0a3c1caf11336112425e88291fe61adc4ea84bd13a61e4c2428cd50b0e15e4773878313991af64a888290d6e275425e89d30f26121482286850b0e1af2578caf102d61e4a59dc29f03d62732578c45f0f2641f457880e300d22544578811508be1adc3c98485097a3fcc4bc89d51676113c4d485e907d210f41e78ce108192cee06982d305d21e9414f81ff185d2bc622f879302ea04aa56cc2cf15a315e445c4acf9d0a17c2558c45f1a411ade35b82cf117212f42bc89d28d6f25442f186b714b709ec16f800785420a8c0b680068d6f1e4c24d89b50fba127c4d483e50bae12f44e9848512ca04d423886b712f21b8452d4a6189a2381a3c9c7670f2626a422e8a6120d22542530c9511f8a042c66c88288f27254434b89d5097a176c53086dd19a6274c2bc88b90f26) (ReplayFast.packedGroup 6 0x168c20b82c70456042c1dc81930c8205ac0b482b521be077c14f81251c3607740f5833104c6033406581e105aa0b5c383897d138627442ea8d310dbe1b9437386490d821b240aa851315163c3c25b41e1960e2f6460680fb03f607fc67c8c01180e18840f04641904620741f18393105a0ad60b4913a8327032420b8bfb17ae049c05880fb0c7619043088d4f15a2208c40e881907c603340c98d6b17d9064e01981b504e2064c7e98dfd05692b461048201040e2fc45f78bed049e3b7a006c149018a007c006479395a213fa1dcc98b02de380a131c99f05ae1e4c12b40738596250416581331292002c16787cb1296168c09a87e3128a08ac131894d059e0b2c3e5817f08a62054049894f1a621b7c37386490d421ad43648ddf1dea3774545807706120dec039426382fe04d422983e3072625547e9856f04c601fc2ba82d30772254a3f1c2cb01920ff43f182c705960b3c09980c916820fa42098b4f062e2d4c006c5e9131605b40b8905902de00341a24b539cf22d4c03f856f0ec52d4e1f482ab08260c5c83d8b51055a3a725a8d07b0046138474e4b4f81920b2c5a08e790ec62d362bd875896830fa42098c5706462d041fe87e296830fa483d8e9d125237b4156817116770d1482c4ad1855a37b2136c5971d5a09b48ab45a38192168c73c82c705961d522d1cad1058e0b2c1678133001624fc2f4895f0f9a25744ad817f07c62cec18483ff0d521a9c35086810dce1b147e784b71c4a12144b4860905a60bbc2d1896712ae3a8c698896296770b2c1638b3b12ce2d044b089d5102d2d0616382cb059e2cec4b3895b026625741f187cd0016257c56889571fa6151435386a10dce1b146988e951f9e258c7da896896770b2c1638b3b0aea258259dc2cb058e24fc16582c70ada15dc03f895909a641cc27f8f3f037a37ac7494b3587fe0c2402c4ad1858e0b2c00580c9088638344ad845312bd1fa624482568fc71d4c73c89448f27265424489928cc7272c4e880931059157e0e182650a0235746f18f2d042b3764331400b8596157c16382cf0266002c49f84430ece255416b8215090a252412b87ca842b110c261817b042a032473f894508aa250210ac2d712921f2c09a8d2f0ba6191c66986b30ce217e41588e1f0b02156c2e082150f2611cc1bd85688ecf178424f860902d239ca37dc4a12315157e00584430942157a322c56d0ae22632307c1350ebd157e261811302d2463a291c01f003603c2156c5cb0b92044406342a9868a2e1a12bc1350a45002e134800a829f1fa43f1413784fe03c205ac1b70382008a04dcd0d230101ce1d68942806f026c738400b859e0b2c039800b1cfe456434180eb016e05ac12b400b89420b2c16780ef0c1e2b440398133082e0b1c7bd84c10986059c0b486fb00e2002c5f18bc100a202d475590f7048609246ec8cf9192231746208c83032600da005c2c700e6183c7bd84c1059e130c0b38169059604cc56886fb19e6442421f80ef0be61db42f482a913ca002c09b8cc7179e053c5d790f7048632e42b28c630abe1d9a09bc133082e0b3c2fa8bd317d2053c0589161176618ec87b82430c8a32f463382ad026d1bee6799109087e17cc6078c0b0bea1db460885e905522794005460f894201cc16584c302d244ec3b5425787d2338c2064073859e0b2c3868b350596116409982c704561d7c3ad87550eae0f8c16b81350a46121424887530e3e01cc1318ef506120c3c3b1809313aa1d947b4876880e70b2c163875505ae1d5c0bd817d00e6350c2a385450a821da43b187651f821afa039c2cb058e1d5416b86fb0456160412b86df0cea01ca12bc5d305963a547b585370c1e1da2039d0b9056609c412b855b00e52cde3508e7a966b0b2c59a4263826a1a7c35486a70d6619c4340864f0dce11cc15882b305de05542ae85bd04e2027c7b58262966b1dac3a985e1093e1a3a568c2cf05961c324dfc459137d292662886cf18bd1fa616b87e884532efc3864133894e04cc54983f108f62924079816d1c322b44114829e95a30fc423d80f302da386417e8ad112522fdc0e6907a95a30fc423d80f302da0cbc70c4133949217a41f880f302da11ec70c8a93053e08a409982cb1d2e07ac2938ad1104a2cce2b7882895a30b2c1c29157047a16c45684af1937605fc3ec400d801a0aa256cc3d50b6d2b464c38acb8aea263254ec56d00fd2a4e0b780f294930b2c099894307e2106c1c2807f102a15bc2b6894d12a627542a78265073e16da521c499087128de24c8fb893f305fc68949cd879234524e3c2ab004519860ff8f33049504ce0998661138e35747c389cd13bf1f7473c49c7859604cc33083f1138e104c62b8e79064613c485b8752938f0b2c16781330cc20e441f8841b138e116c11687530716134c79e90b6938f0fc416581330cc215dc206832309e20c6c85b89530a9e205221cc3f101e605b421c46618cc2110c16589c7093228aa4eac1c3057112962528f230bc2379a330c1330ae20b2c03f8391058e266c4e681330ae20b2c03f84d30aee198440a882b0a92129c74c466185960b1c0e191010cc2259c4e7897b12a634c474c86dd090a1294669863713ad27360998571059601fc26985770e3e19843b449a982ca13124cdc4d309f638a474941338af60b2c4e6813308ba1d8a099c9cd0886)) (q (ReplayFast.packedGroup 6 0x1f6e57a85c91bf11f5e2248d0e8f071e0c5a290b319611a662458d128a63172c2e385cd0d3214c23ead1290ad51f4e77b837b19991e0e52c8783167d1f3618e8b0c8f7702ec20483be832f135c0cb84fa8f270b8c89d4755856e3cca383c45d22f512464dc8491135d0df6247837c8e0b412478f889680f32fac6188bb500f22f52381c03d03f201a2354c3511dc91a8e6558cb5069a330214ac2950216198c20e46918b9e11d623a891a8d1f17a421e8b870b9a189233fc5d71171028605080ab171119f666884128c4b2794153407180e2189233bc5e70ce119d63ee84108ce309cc15146638b9e193e1fc83f700450c0e1818e468c9b1124229887c8c9702f47904647899205ac2604641881233d231dcf21230213fa310c1c32202134c7bb460f838637922e0c4e1043a159a2dec2670b61168e0a3855d87f2031a286ca2314d20c3c53e44919386123c4d1442b8cfa2b7a1dbc489090e29021c9c02f1bd1014e22a845311d10146028805317bd0dd601d914e81e7050c25380f28617113c22a890285ab0a5c0fa42b587e210ea159c16b0c110ac61ea8284855b087c87a428587563bec1d342718a9a16c2137cf9d0a9209142db426d888e3444348837484c7128c3044257843a138486141e18bc6126c30441a1843a06a20c9c3d502fb06242644159a2821724703415584fe36420a9c21d09c206a20a5c5551bc504ce2ec84890bf5003600682ac81f709940e18de5059e070c2a789d51e5a357410a40f98aea254a065c243049213fc715856a80ef2cdc36f407387d239e422d86970fba0bd42064015890a3f3a005c073001604cc16582cf002a105c163822b00ee06343aa87530ebe1d842f4813502fe3cdc32586470c9a1a8c35986710cfe032c3ad83e901f603e400b8049007605242068bf516061d5c22183651c6103ee0068bb681f308b4075907b015e02dc05c82a317ae0b4c07d82ef05620acc31d824d0b8209c46ba84730aba086a03bc2cb058e01dc40b893f12ae0b1c00582cb12be01cc0bf813312ba005422b80f912c634c485886df090a1a846f88e7b12b503e6163800b0596257c22b813312ba024c0f5896120c6151416980f91f0625a207cc5750b42259a03bc073001604cc165801500ee252409a814b1456251407c8e7a829701cc165813300ee252409a800b1296005473c80d708b6038c0a58f371282253c743864a82970fa420682c702660b3c0a482cb102a002c4a5822b0a0617947868093050a06847318941129a115c2b78c030d9e301203bc14b00e6002c09982cb002a28ac0a989af132625c40bf882103c226cc69886df0dce192435086c902b23d4c25b8a8b00ee0c241e083af1305054e00582cb145601cc0998015026a03e473d899504c625b47188f370792192c4ce86e1032634c44cc40f985961a7c35486a70ce2193c37381531e6e0ba4411897305620ad47b940cb88a639ea039c00b05960b3c3eb807308ae1f3a039c2cb059e1eec16782cb0f9604cc16782cb0faa002c3eb82c70f9a01cc3e780f90fa6055406586e70d9212d42428df10e19055616782cb0a8a15043ec80930fb501ce16582cf0f9e0b3c165870d00e61f4c0a5c3e91cf2038c34b845b081a0bd4215834480e70b3c165800b0e1a04cc3ea82c70f9a005473d869f0d4e19c43738d310fb6024c0f58af1205e15142b7826f1d2a01fc13687e0802b002c09982cf05960b1c06485a30fc601cc51580150fa61f5c38687d507c6042c1dc87bb0f9e03e40bd812700c6052c3ed8d310dbe1a8477a8fd306121f640e1879282970b2c167800b0fc601cc51580150f761c3408580c90b4604cc3e987d70faa1f3c07c817b024e018c2f4809303d62bc4849854d0aea1f7a07cc2cf059603e469880cb0fb6151404987d881970b3c1658e9501961f8207cc3e3059e0b2c36f86e70d421b2477a8fd3096e0c243ec83c913aa1f7a065c2cb059e34c42f887db0b7a0b542d087de802b1f8c005813305960b3c2d18417045605540a5817f02fa0ba44ca88230e0a26bc38180cd019625cc15a80f9002a1b7c69885f1137a16f404982b115e219dc1879014802b0f8c33a86a10d6a0ac477a8ddd08e209c418583b71b86005207cc25709223a546a186df0cea1ad485c8e1f1bba09c42ae80f885ab0b2c1e484b70ada1b1403f867504d9064e2558ea282ab01cc3f1800b02660b2c2d181550c1e04d44d78993104225c40f089b30baa34c485886df0dca1b9c24286a10d821b2425b83c1079226dc1328f2d0b6a26c42c08fd30a1a0f7c1988e1a82ab1f8c00581330596064c4d7882112e207844d98d310dbe1b9c32486c902aa2a2c25b807713060f041e483ab075e26dc17b82651e5a16d4195804b04a107861658093136215bc03f8575136e15341328e8083271f8c165819303c220744b685450a82265c049899883c3064c00582cb03c2208c4b982b58a8a15044dd80931379078603981e107c6064c3f1800b0596077c1c9848505aa19040b482b520c625f40f5854113a10b5616382cf026601cc1dc810b01920b2c09382d505c625f42a285410cc50b562f48bf320c61824173882d03fa2fc20f0c3e300e617a4165800b03c21d820c9c0730bd21f8c165800b03261d843ad83e303c30e4c3b581df090a1a3a0efcee31eaa3f3a0c9c0730fc6002c09982cb059e) (ReplayFast.packedGroup 6 0xa4401e901c97d314dc5ef837f0e0a2f8e16585bc97c30dfc12a8bda97bf0dfc40c854510492f6e39785450e492f4e0b482a28d0b1a0c5e945278a4e044c333437f86fe25c43424bd99f722f560b58e0497a70ca46e04b9b8b9210d480c43bf877e104a4b8c1eb0bce14dc08588e9a126418c031820f02d2011c093437f86fe1a165cd85b383d60f962f38b8886ff1c145ef837f0d0a458c1f2844308922f545ed43e58a6e1c145ef868517b2458c0f583e506fe16cc4b88545136116ce5e9853703d616cc24e88e897ab07ac2f38bb70a6e2f525efc1eb0bce14dc2ca8eb086ff07ac2f3837f17122e6a1bfc37f03d614dc5e9868505a62f645ed82f122c62f7c4b9854513752f7e29b87050bce441c03f8bb70916113437886f90d923f3c5ef87cf0a8a1f625efc56f12ea2adc4c384bd01312f6e4b68545132d2f664be854513952e6e3ab85450ec5026606f809886ff1c142d081eb0bce2e2429b837f0a8a2e6a1bfc97312fa0dfc4b74bd383d62e8e083829e8d0b07ac2f38bb70a6e1a125cdc9cb13760dfc4d2470580da1c145d18b9b0a8615143c585430a8a07ac12a897a974701b45d187048d1b123c3464ba397462e6c2a185450f152e8e5cd81eb0bce2edc29b8f810d0b09cc5ca8ba2817302e40a443e587ca179c342848f0b962f4a5ebc48f0c6d2f561788187081a038c78590cf05ea40621bfc3e1091611342f38bd30b96025415282d301ea0dfa5e9c5d30bce406429683310b0210846b18afc978f036c011479788921e5a342c48f07ca0a8415282d301ea1a125dbc27f21c12ed616689c48abb04f42ae4bb3816e2efa5d1cf0b2032371c8674b9b8e0a01b42f381eb1736151c5c48974973701b42f3870503d62e244e44b95838a0a425c4c27320ed2dc61f9904296df02e40764b6b99a222e2236c45f08d9279e4f388c1918225025b3c0d5051d2306165857d118112661f484988c7b11646e0449988b218f215ac49905692d661c3856494730f3c244848f14712d4e890905094ab2d648938a5493d3123c06949d993b227a2513c4a322f103360668a2716a615bc4a085e300fe0b8c17f4b5392ea033651380cd059615f423988c10ce3164c5a940cd819a2dac07289e716ce178c1398e0b10ae07140dc867d1c92040c15286710e06049a5b5c78705961cf62be873c96d3392414746658b2616ba2ddc6650b75181e2cc860696cb2d947054b678f0e25d44f380e51c16215c5b2c1c503722d8e668840e96c303947054b558b2e3c0c1a191488ce3046c0b486708133039c04c4b4582e61102329c0270ca50bc62e482f08fc734fc06f845f0316105426484c3008a0e940b887e290b314e442c40cd819a2d145aa857d058e22a25afc2050b692d7616f8dbc8eff137c80d431386261dfa5adc27b05be380a5acc57d0aea23c25abc49b1bf12d5616280cc968b0334472c2c512e903360668a2711ca18345a2847305962d02306c593070a18325a2c0cd144e23944ba82cb067e2cde5aa88ea867f164c1c290fb067d23964728b370af625aa59bc2cb160f15f48b94a518b26366430285c511d305bc23e48e7859629fa472ca210afe2942471c5930936259c6cc88d58b8a05bc88d466f893619ba3e0c0c91c150e5e2e5827703bf088c87840cd819a28b40ef857d11c5077e59b80cd944e23540668397160e2d140ef8a450afa239a0efcb570afa11cc3e088e90b2604d40ef8485090e18142f088e496af23ac52587eb026a077c242848714761784302859316ab15cc5294b07872e2c1a5a2c0530afa114c5254b0792be0b34581c57d1151257e1668974872f033446a82cb059e25c41cb800b14510e5e00587cf026a25cc0ef848712dd033646a8a27072e2c0c23880cd08e625d2246c285091a0212066c471059a11cc066448d80360e3a239c57d0ade23ba238c3d5094611c205fc4d9017d11c626281691b3103361ea8a4511d61fac09a80cd088611244af40cd87c60f541c8857314a6164c37785af147614dc2eb85f10dbe1a8435a8e7b1dea11c423980cd091a0bca581c397144e0b2c5818b07168315bc03f4b0787aa164c2d785b504ca154c26c916e91ab2834583857d11a92c1e165895694a32c0c4754a27944e15d42be88f1059625ea513ca551606449a4afcdc91475199687d891b225116ee6dc895f21e10e5e1cb8a210afa2c1c4704397872e15ec52243978af60e5a001c593000615940bb85c305fd0e5e5a08a27145a0e5c2b88a52872f0f8c2c98b45072e29447518ef71a721994242837b05a614dc23785bb1ead0e5e2bf88eb072e14dc879826510ad2d162298b44872f164c1f18e9f0dbe1a8435a8ef5072e11bc24286050bc6279a5a9c5e31d5a2d3e0bb8604968b112452586ef14752d062bd8a0c967f00748124665a292341c3324b37859625b2586c2cd12ed2c1e165896a96070b2c4ba4a279606289c2ba8a20960715dc2bd8a5493cb2c0c2e289e496070e14269856b057a382256fc2bd09012b460468e8900860162534c385014615a426c860293cb0b2426989e50a5129661c2816f08fd2796051832104420aec33142b7856e43d24d7c64f21fe008a4b4cda10b9d259e24d860492c706e481884df0cc5257e26f838892bb165c750495b889a344a45cc317081921f61a98c26902f173420947e39cba058a3f0c17f0c5d))) (q (q (ReplayFast.packedGroup 6 0x118412d8d8514520e7c240817705ba088c84f859d092232cc65c8c5318f6318c1308cc68eab00f43d883210e0a14dc18c863f04c6118409f8023020604bc3aa85b702d2431a3aac63f007a0e94131870508c21ec419083190a6e04fc0118103025e096c6c2803920f60bec798864b14520e7c0b5848102d2431c3aa897d073e12045148461147231ec1738c988eab14dc24886fc874b00f43d88321063214dc31f813f0046040c83d82fb04c61c14230825b09f6170c8628bb70fd607f41d2816902550e9629b8de30e0a03242db82d3145211841d2875504962e444758541115123ae4938939121638dc48a47eb82d204ba31fc03d0f620c64190825b04c61c142308039020e41ec3f587f30c7e035466e463f8fe61c1429b863f1aba2f6c472c1f110af05a414f47eb8a6e13ec6f785c90b861faa3f9cd6b02591fbe152819703e11ec6131803d0e0a118429b850109f2172c2e187b1200e37b45db81030e062f4c09747b184b600f429b84f90b86172c2e487b11bda1fae08184448fc3122c7e747b184c600f429b85010e0a118408382588e0b14dc37acf87063a1f3427c84d70fb9098e01e82630ccf116c0674263807a096c085853704c60aa427c83190642199c09f83450d1d199e83d86f500790aa626a82a884c700f412d85370cce0c64190907b0e0a04fc0118e0307ea098a382c03d0cce0c64190907b04b61bd629b86d5a1521b160cb902e8ccf042c2f4825b007a14dc27c85c90b9613541518263868a05dc54c425b807a14dc2f381571f3a1344025825b0d8a096c01e803902ae3e741318295009614dc35f8e0f1a1a10b438f4295809613442f385370d8a012c26885e70a6e29ec193846105ea3b0438186d5052a04b2131c25b007a055c7ce804b09a2179c01c8537063a0c642308a29170641ec86781ed0cc612b4131818d0f3645dc6164263807a055c7ce804b0632179c29b84d104b62e0c0f6802320f60c7423087030176198c20e812c84b700f40ab8f9d0096134429b826304b614dc01e81571f3a012c3338f871be241ec75a4667821625c401e82630a6e055c7ce804b14f60c9c70783410cce2a640bb8e1700160742362cf870a4f2e0c0f683e484b7096c7c383e91fdd096e1938e0f08d21a2c293825a84c7055c7ce804b063241ec26885370bce24a4839806517360a9207bc5e305c6098a01ec03d01ee03342a287050ce21b1207bc0f70fd600f447687b081ef1fac3f080f70dea00f423687f313891fae2a28539007a1e2401e86f501ee1f842a2853908da25da3cbc7970f3d1f863f587ef11ca1fac3f78541007a03dc37a87050a6e25d43c382cb172a23ac3f088568fdf00f43f5870501ee1bd429b8bb5138a1ec41658b95125a1f843f748e5859a1fca42cc8eb10af15fc51047f38a8225d23f7c57f14f91fae38280f70dea00f429b85390a8a2c342bd89770f12288c1658b950fc30f5415886c30706021479d46c38b3a3eda07bc0f70d8603343828671007a1b162a08ae3138a0b2c2b9892c8d8703dc2a280cc8d13346c83940f790ae1b1442b86c3148a2394344854110ae257c2f780f70d1217542a088571476122c5068acd0fd503de07b803d05b503de42b80f70d8b1a242a08a4a81ef03dc42b86c38d12150452b40f78fc2215c3f98fb101ee0b144cb40f78d12150442b895f0d12175442b87ef09160b143ec8fcf0d8a1b1c36186a10d5a334c07b47ef8d12150442b8a3a8fc3215c3f98fb10d12150452b88570d121fcc2ea87e113c2265c54782cd091621643f747e18d12150442b895f0fc12b3616b88588fc31a242a08857159a0b5c3f587e114752b36344854110ae2832522c6890a82215c3c347f38fe62396344854110ae23923f9c6890a82215c525868910ae1fcc476c5410f0d1fce344854110ae00f452b8a0d05ae25d41668e170fd61fa40b78177148a45c419785208d13215c01e8689142e0b144e2468990ae00f457385d315b60b5c3d886890bde271416687f302fe38e407f8fd08d13215c01e8ae715b61ec416b85d315461a244e282cd0fe605fc3f48e390c5e2b4c2428e99157d12d617484b490b305fc71c48578a8a14e401e8977059615f447641d58042006c0ea442b88562b3237ac03d086519ce2708566886710cc42c843310ad14ae0938d3d082514861f884a720b1108e862852a882b16442d743e787d6173a1f2ccd11fdd060684686f481ef1e8420083e11a1e0f9c210842301ee33ec0c0437f90de1134439433b8f3a2bf20ebc27b20ed00f61bf85e70e0a2f7c139803d0a4203941658e0b067619cc5f1859107ca00248d0806507da010c7f58a7e807b0dfc01e841517be14841f2846103da041c33b81d702d20a447e34be18bce41da473c44f0e5510565f48bdf082a1c1447382cd04e61644165800922a20ac453f48e784e6179c0bb82a0882b2f7c13985e70e0a239c29080e508be061c705841517b20fbc6d68e48978f03a45e348e797be00f45f0846517d21c142c882730bce041c15181691f82239a5f1c53717c52f861bf8521020e2f825f7cbeb17db103c20683170fb92fae1f68cd10fba0c7c20a44db89ba172426d87dd081d001e13d8006892f0e9c24b83aa945b28ec2248a2c97c306245edce3d025514861bf8bda807b0dfc5ef827317d22f840f685210c4a2f6c0858e1701c2) (ReplayFast.packedGroup 6 0x3b0420ec1ed20410efe14a8d411bb600f426885e70a6e0e34025819b1fde019421a8160871b00f4268853709f10a5601e822989a239f210ac4d106460f920cbc03d0a6e2fdc26884f90096179c0cb8215052a0b340e88d41077d08560258215003e0fcc2164215809641ec1938e0302ee37c20cbc03d0a6e2fdc26884f90096179c18e831920f6065c5c1846103da0a9c0114197807a14dc5fb84d109f2012c18c819707ea3fba0cbc03d0a6e134427c8bf700960c6483d810b0bce008c0cb82a483f30f740ebc03d042a03ec01e81f903ae0854114838d0a6e3e1c6ae8cd111d610563ee8186871b08a429b8d5d071908560eb803d007207e410a843d0a4e107453c853704523e1c09f8023082a16da293c2290a6e04fc1c6ccd11f0e0e3221ec537042a399a114c017064608a413043bf832e2e0a10ac03d0a6e075c7c381f900720f5410a813f219629e4668907b00460e34168810d0282031c3ee86fc871b13447f7421583f20f5401e81d7042a2034428857f0ffd08a629b8f8709f217242e183be842b14dc7c385e702ae3e74268804b0a4e0fa422c86fa83af00f401c8537042a157c01e81f9042a00e429b838d083a29e432881c9011a10f42db8e6903ae1a1c6dd89ef01360b74114829e83af194410a8537007a07e421e85b700720e34734841d0bd21a1c0eb89ee8d0f085401e81f9087a44e401c838d0b3910f601e803903f208541c6841d0ca207240468a790a6e04fc21e86871b7627bc686809b04f60b7447685370d7e041c14e904a8d7f0a7c3818acc8d0f00f40fc8039042a0e3420e85370ca207240468687087b00f40e48a790a6e39a4101843d0d7e13e404d8229159b1c4437e46bf8b96170c6f6810d054910f6089843c8ca300f40fc8039042a0e3420e8a790a6e378c7d6422982ce041c0b6862d08ca08a220ec537027e2b6486b86c3074a378c0e3841585a2043416e90c6871b14dc2f3815709a207ac35f8319082a2e0a10ac537071a085420e85b68c7f2b341ff421583f20e3401e80390a6e09bc31f821503962b6c163899a842b35742808de3042918fe1c6841d848a07e41c6803d007214dc137841d1aba07c427d809502e61c1220ec03d0a6e383c6ae85e702ae3e7426891450136012c3288e2905ea3b04381863f0b6e2fcc8a5841d0e3e1c460c481268c7f2ef401e426f95b20f541378fbf048a378a137c3d504dd0e3601e853717ea2fec010801b21a207441c682c513dd0e3601e8bf503f200e431f838d0e2220362a0880d0afe21a25fdc03d007207e431f838d17ea14dc32885cb0b86135c0f88d830e092fd60fc853704ce2b621c6c1571f3a012c1c6801f05f210b62168d40871b055c7ce804b09a2179c29b8b830ca241ec0f68fb715b20ac433185911afa0e3231fc113007a00e40fc853717ea2fec6f18c0117e218fa600c5371bc617a40cd87ee97f73efc21ec5e907aa383c21e84b91c320d146708df697eb17a47ce841506820fcc6a0844104e641fa20acf9d0a6e2fcc2db8d7d082a055c02584d10ca242dc6eb82b097e714dc26883d51c1e19441a0850497e3134c8394be78f362ebe5d78b4717ce43bc6074be983e20a7a5f1cbaf181e05346164bb382da2eca148c53709f60a4454c4bdf822211125dac4d703e202525cdcef50806343c06485a313412c364c0857f115d2b6e40d8ad38ae220a2566c3e307c2268254cc5370e0a29f60818dec854f040c152870304b702ec09641f9807a07e4153825b14f314dc09f8273038e339427d828f09aa2f1c6d1443d9c1e0aa421e84f905ea1942525c5e921b929160bf8a8a947705940954927924e15fc53c4a2385ea13e24f0c5370c1f09cc17d425b84b607e4153803d0a6e183c4b589e1228628862bf88a893c3134c4b8c57100fd194627c865109f5183e01e8541131215fc2b888b70c1e01fa49cc4050b9d0a9e12d88eb007a14dc1538f8704b624e413980e51c1633740df81f107de040c4afd0c9018d24e612d906a854f096c4758107007a096c0fc85371c1e0a9c38284f914f607c414f86d59a7a1faa153c53708c2042c36a870504fa13e427d804b054e0bd454c81f110b705dc83147058b961c123e6c03f02591c46428857110b5098629b850109f60c8c6f641f9807a14dc49c813f21ae0e94086803d127207e412d8261038e1bf63ab85410ec90e9629b87b084c300f401c81f904b614dc1308939031a435c1d28fed0a0213ec6c285c9218a1f34165817702de019c042847d0f36303c5d786fd185a053438847cd807a14dc27d90c503f2172c2e4828b007209843e680ef22fd24e60fc825b11d523b629b8ded1c9213e2475c7250a821cc23e6c31d1c5e4502382c5c30fdd0e9613081f904b600f429b83a5027e435c38281110f63008c6f68755863213e2382d0d70a6e04fc154868f19c213e21d2c03d074a0444145871f0c7f337426a815e874b17a429b82a909f20c64190907b0fdd0a2e29b82638a020c646f7426183f2096c01e80390a6e11a42338f87063a1f3428084f9068a011c1458ded022241fc7ad41f9807a14dc131870508c21ec418c832120f618fc09f802302060e94130812d025607e40b28161018d09861d285370eaa33ac2db803d0f620c8418c85370c7e04fc0118103074a1d540fc829f19d600e4382907b05f63cc432581c304c6)) (q (ReplayFast.packedGroup 6 0x168401c8f9d0bde14b41688281027e213c66884150012050482582c300ea05dc0b484c48bdf055c29b8f871f3a13442f287bb1cfd0196153803d02ae0c8c29b8f871f3a00a42f7864d037e01945e380a999a202a2326c5ef00521d4a2f7c2a709a200f42f7853721b200a43268537007a3e1c0ab832305023e74427813f0fba33440a090168bdf0a9c01e853709a243647ce80290bde071c326c7fb0afe20ca2f7c64d054f00a415342298a6e444201ec03d0bde0a440148229038e20c201ec5ef007a0a4401485470452071c42145ef883a00f4014854712a517b62f68a5f0ae623c22f6c56d0af223ba114c229052100f614880290a6e00f421bc093228a205201ec2911f3a00f40148945038e20d2032cf9d037e071c0ab804b09a2179403285cf07ea39221f9cc7310250e9641785f8807b0a440148f9d007a071c42085730ff500f62f7802912821bf4148803d0cfe1bf414885a11f3a055c02580290a6e25543a983f30a5a16046f080290ea617b41d28fac87e714dc09f8f9d02ae012c26885e508ba3d741f982f5094210da33fc537027e3e740ab804b0b4200a43c4852d0b023784014867f061225543a9894b074a250c1e28df50afe231a1d2c537027e0c2418c83a50502050408082c31d062e6a3c4cf9d02ae012c26880290a6e17947ae8755128615fc45246fd852219362d0853180720b42296c5b11a8e36d429744458c9e050c240438d889e11545474291871a0a4401482cb129910b62a28940883b00a44a0438d8052279c153c545119615cc4ff4291805215144f3428b8a8a00a44a6419b9e1614b2032c5370a620d04840403d902a00a601e806505221e24014828b00ca00f4222886c805300f403282910f12066c01485a10df90a46014803d0bc61114032829106fe134420e419b807a066c03280290a6e0a9c7c381c90bc6213c83d81f8854f066c01e806504522784014828b0bc614dc86588eb1f0e04fc83d88ed03f3040c1c6419b80ca00f4153819b03f209cc0df81cf19a224a41bf41f98336019401e853706fe13442168d5d03f110b629b803d00ca066c1bf84d1054e111401485e3085907e607984f883370a9c03280290bc600f429b85a11f0e066c0fc81bf03e1066e0148065007a14dc7c385a1054e178c0cd8d5d039a334483d85cf05c62ed20cdc03d00520a9c29b819b0b4219323f7c4f5127119362f181070fdd0a9e032803d0a6e19341918229153213ea032c0650052178c01e8537054e09cc0e389e1051e0b346728049126b03b405b838d85c60a8a153c38d0dfa00a407b803d005201941c6844508c20a2c2f188eb03920a9c6f68103176e431438187ea854f23ac0e48537027e178c15383a5126a0b8c82d8608854f09fc15349359cd2340a475c5e30a6e13ec2e5889b85c6466a43cc58309f10e360148065007a14dc2f181eb088a160c1c6406580ca03dc0144065852201941bf478b871236ca343c0bb01d9019601e878b04e600a429b84d1052211142f184f908c2160c5fb8065054e1a1a3dbc0c105451916322807e8f170a447fb458389a23b0417a8b828523160c1488029007a16842f181bf03e2073c13988ed003e07e447542918b0600f401485a1052223aa2c1c0290b4241aa222c79300510efe43c83be842b172c22241d787ea292a079c31b042900a6079802903ae00f429b87890b060a2a3c4c1c71c161e2453c840b02b11e260e3864c8ca30fbc427460f95623eca2c1c4d10ca23e1c86740f3807a00a407985830a7a151c3c489e112ed160e01e81d7005203cc2c185410a6e25ec307878a8b0714dc4e7860f0f6d03ce014803d0a6e179c0f58ec109a203cc51190ce81e700f401486510b0603cc44d85471d95226e01e80290b06075c32880f30f6e15043c548798ada15e449a45838bd214dc2698de31b762fc48a1813f109e43f472482f904f61f52079c029007a03cc0e381d70ca20a2e43c853d1fe903ce014803d01e629e470580d5051503ce29b8029007a04fc27d84d50ca2042c86282a90886226c011850105a60c240798acd0a7a151c2c18a5d145e291c71a9192959b075c01e80290ca221e244dc5370a02018c024901c90f325ec2a089ce8ca314dc26881eb0d1641cc328484f839206ec01146518a6e440409f81c9004500a60eb837f03ae00a4328884f007a21b626885e7083b14dc7c3841c90bb334420a484f807a0fa422c868306fe1034268831b1fdd19460eb865106fd1afe09084c08ca300f429b86bf228a19442a385790ffd194601e853709a213e418485e70d7e13ec0df8273039e198c0eb888b10ba228c43c83e30ca20ffc34f8cd302be220c1628bd7109d20362478d1c8d7f075c7fb4687a0021c92328c54708aa21e2014c1d700520dfa326c5370a01149e26a84d7178d10f62e185cb0b9211140b98bb4886b20442b9889e877f2bb42b9893686ff0dfc768885c86ff151c2a0889a852b19341bf41f9976e33720cbc86d102500a629b803d0052075c8a28ff680530a541398197077e3fb423381f9007a13442f3853717ee393c0df81cf0cc624a4256838d1a02392432080c5059a06343cd8c0f185a2f3c5a38cbf06e200a2216cd41083b2e0c0f6821509f10a561df803d09a2179c29b82951a8210745c143bf807a0efc268853702be2fda1dfc295007a13442f38537077e) (q (ReplayFast.packedGroup 6 0x10041d48a6e8d471aa43514a6794ce15ec2be88f290b32c1c42c46a98d5232941ab8ca093eb0d841a78cb0860f0e1c18349db93b627644fa8ffd165f3b242f84b2d965e325c1ac8c8e94072cb4646835919291e463c8821293a7274c4ed89f50a8a0c3c20186a70dce280c2f84a67921215fc53349f588aa276e4fa82d713b530e60fa820e986b15f42bd88c29863016483387d496bf2d7c2d7490b840e340a3a8c57d230d1d0e3a187508e8f2aa42bc890a8e871d043a38e370e8519fe33f8d428ef3034c3bc4c2798be31bc1178ba8869b0d346424c1186ae0d446404c0f8eee15d43b84c0b84d6302a606c5470eed302e2a8864c8f67151c2a287b296e3324c595835919150b6616c914c8da31b44595427584ea42041b98b70980f39dc3874c058a9a30ec26c8ef70b2230d2601d06721153006595835319152fee1118c3b0ace07d46e6820a97eb12b43cd8c9897e709ac8ae4beb8a36159a5e7c22304d6159c109820b0a36166a5dec56719b6082a5ddc5790aea1d225b8c5cb11fe42025a4c6bd00452d161118ae095030e1c8a549318b8e17340bb8b4491ff0e0c2b548fb91fe15e42bb857511f523fe47f89310afe2a0247fc57b0afa23fa57dc93d0aea24ca488c50d0e8239d41f08fdb122121ce2bc857d0f651a1622c863d05ea1a12438c873091221c23d6c2130a3a082a368cc9306ca320a10ccb491da63b5c10c415182a21eb41a98365191105466408b2506b231fa068c4d90da1000657d80d106a605440008bbd029a2eea368c6d116e2008a5e2ceaf0cad2f0e1b2835918e12ef65e1835317892ed626c8e229737155427d4b538ade15b444b4b23964631e41ac8c769673089c0d44b378b223bdc5a98c3a963f0d0c5a447ad964e0d3459447918a36082a3c6c7910f5a0f1c3c641f3a24207cc87a4791878a0f243c84b1d80b2419c6d94b17849e01c2570c59b0acd14666d385191bf52aee6d08566854f0a9c4f34ab380921a1a556cb17188a0d646214a4f80920caa51cc349060d28761a48b48942f007c00d80ec942b343c48c4a0d88062ab202fc05f00b7016c0d943cf95620f5a1dbca39079e0edc5274783963a0d3458f42a7854e1e0a10cced31d9d079610c81e49413172c18341e595762b8424781e484332acc10c81e4856b17a422e810b056927fe6f6907b1d390e3e1c7906092a30b7c0f047f58fea04d456a48cf943a283450a8f4f142d210635e907a899f175c2674775819a25f22cac5e303d616542a68eb0883b10743ba89ff12a20b2c42088cf01fa15e450449ff883a27fc59b857d119d2cde1658951883a2542579cb0b1c0e035c0718dec883b1dd4579841d059615cc7f280fd0ff5107657982cb08392cc62a584f895e72cc42b9856d12a62bcc4524a37946e3db2598c56f1299205e40b828e87df03941f74aff88a612da51bc1cd0cf9123622e83d5146e12347524af381f6205246bc57111ad2bb65768455089e2642576c96f089225b2519ca95089e28ca516c573117526d67e789b51e6d21b64368991089a26521c6c38d14592b368b48beb2281133e26784829573153c3aa82b1071e062424e8fc081fb03f40e385cb07290fbe18e8527144a0fbc2094ab18eaa3374131473f8ae615c439f489f912a15d444f4aaf89a2388a552cb7b0a01232618d9080918b231473d88c8953319e46174a5395c60cdc5294a8f866e3b8253cc0cd1469297e0e382b88eeb297c3ba85730e75297e16587528a4f149c70348dd94222372293c527161525e619b83b28abf153c2af42a989a20aa24b2c5db12f10ece226896480c30ecc0304a5d889a345a383c3d5075d1906250870685f30be43204a5780563c12523c0cd14ad1d5626a8754944b0fb481e4a238bd2424a08cc09f0231120e2a084829417110c89e4a0780622bca275c01909d5106e1f8841a940b09cc85447199f161c62029d08900a6115c4834a038ba6282c2ba8a0293db279c22a844f13d927de6478b2f06a63212330c0410076198410549e1871645322d9c2cb0b65277e024832c8b6739bc2d949398b9e34042048da28b6716cc20e48ef93a615f445f48ed88ba1d9a475c5e703d641da470c443081e18b2469c5cd207a09dc5e382ab210123361f68bc6918f160481442479cf62aba044c247011121b6229844913451eee2cc86ee8f1304c405b812e8ee739ec2008ab488573df421546fd895635b2170c14509010a0e4698a0682830a0c1708141058514362ea850c83df07bc2448ab88cff00a43b945a38506168a326c2131e0208422f7cef51a1e2ad220ec41d119615bc467441d8ae615f44ff42fb8886191a148c25903b108a648689090ae62a9201ec41d052200f401485370452071c27d85cb05f61dba114c229007b1074165803c8a1b175c4fb403d8a8200f40148a050ae6233224cc30d0a19107620e8541007a00a44a74229805220c201ec499007a00a44f3822910610fbe1f78cdc8a5b14b4470857111dd14b62b9857f1449126601e841c886f11cc59b403d8052151c01e84370a8a28041148547007a00a44a944378052210a145c4a1093100f601e80290a6e10dc01e82cb05150a9e57f8ec716620d8c59c406588b60fa445c89de807b00f40148537054e055c7ce8f87064601946f0852d038e06fc66884150e4114b601488150a6e3e1c0ab83230052) (ReplayFast.packedGroup 6 0x7a213ac2cb058a172c13b8b4483d30b9406489d3190a323c4fb834f067a326a068c0d10839060e6f684fe81a3205c07280db01d20024551855106c24302004c009083902360b681751e21013e07286d2805b11ac209400980ba12bc16282e505960b3426c808d13ce0024027828d037207141438a5501a2369c47788fb07220dcc818832b010a07a413a802d174a2f240c48183183509d638181010e2100b616282e500ba02344f38009009e0a1c0dc81c501a20b2c52a8da7059a23bc26c88fb06e60cac0f480850ab2140c13a820704064144016818905060d443674283984e292213ac2c505ca017404689e70012013c14381b9038a03441658a551b4e23bc26c828d11f60dcc19587ad03d240c4297827501821c4213ac4d90a2a342c2b3426186d20d3c59341e988ca18b41cd86eb1801013e0468009058a017426c82cb059a07a414785cd0b8e09dc3ea826104ea0e144c5804f00c62f3a027c4d90eda013c1418cdb0ace0d8c01f879086c7136466d85670a36279c1728c0d19090a0e141803f13b10a0e3b684d90ab2140c1728bcf189e184c1118362809f279c3b684d905ca0c245e78613075e013c66d82010ace3934141904f0c5a1a1e64d835119150a0e25f8282809f1db4172804e85072ddc387404f89b2088c2b3804f08ca18b45e0870e809f09ac10684a1009e11040b3828283d3023400482c500ba279c26c82e505960b3406489d304c20e441b98a4f0d0e0354070802303d209ac105861319fa048c1d690d304d2369c367834f187e2e946278a0718d11b3e60e82ed18d51a1e26c86d313b6336c3434261811a09821b1c3630d9e316a1cdc4650c5a320a046c1c72205002602e846d09b20b1417282cb13ce023473f846b0826280c0dc828711de295487e8da70736448c1cf8e510ace00243d984d90ab2140c2b38515165a28245244a5589b24272501c08d08d6104c02e8e7f058a1364165828f0b8e09dc13c87d520ce369c01f80bf0f2309ac3c8408d858a017423682cb05120a34074808d03d211b44edc26b0f931b4c105408d89b2334404683578446159a046c0090a2a430202ec2cb00ba071c497808d00ba0a1c0e281c705960b141ab87c913b636dc4fac32b0b860dca4edca5511de10e417283dd0f591f2616282cb00ba06e40468357038a071c1468a25206223bc668840f05ca15440368c0f08b61f243f3c38508891f2625687c919390d5e14381c5038e06e416282e50596034426c908b070a12b41ab8a2908c223bc3e48c9886af12b46d382c5038e279c0e281b9051a0b94165867d073e23bc3e48a03192a3234103835719391f260f285750af210ac57d408d811a01723d6c9f50699023616581c711f5017620e82cd0596023402e828f04ea1eb416285cb04ee2f3a3d6c613007e4412343c26b0f22159a141cb770fce017e2ba857d0f91017620e86870506032404682c505ca0b2c166843900ba13946f180590a6e0c24190831913b61eb406a8023031e2c1c56b86351882017c5958cfd04121e9202fc02b00bd2c1e0468687058a0b2c141843900ba01641908319059a03246f185370612276c3d680d5004613941c882e515ae18d40c78c41160e184c1048ba7184a31b2583c3dd16e12b5e04682830d0e0b14165843900ba016419082cd0f5a03541b0812313b309ac1054361999e0d823d6c4d30f1b13f45a2405d8506032404682c505ca0b2c16689e70aa201b44e987ad01aa03846d0878d0b362cb44fb805d0ac91eb6234879519351a1e141808d01ca149c07480db0aa24304667841d06c336845704283811a0b1416582cd22020a0c1b0841d05ca44044f380c913a61364343878d8c2644141b98a4e8d0f118451483dd04d61eb45b84361858a0b9416580e508ce3fb44778bf5229a0e144974283858a44044f382890192023417282cb059a0a0c4e9841d0bca440426389e709b2173c1f880b906c21a1c07080d103d209ac105861322091a1e0c687950d0e0104603436189b2179488084c708d210c409180bf02a200943c843559f2a0d84640835518fd0d861a783611911023620e808d051e09dc2e582c5059623ec3bccde30a962d12046c08d08390a0e1448e2301d2036c785408d851202341308de30a96134c02c85eb1271098616588fa811b0f5c16282e5011a0a0c13084390ef2134c02c8049064e0bdc32b477993ce1544192834c88730cbc1a283010cad0986141808d058a039407480db13b20164130831b081627641a2805909a6019c1eb82e5178a10e424287790ede1e34644835d165127661eb82e513ce1544036878d192d0a0e165910111f5023614480c905960b3416289d9117e2b5c1418b070a82378c4e980e501d243040468ccf04d6023a583c0c90a6e154402c830913b603943b64ad7a2022ed44e94a098406309a1b1cc5b187e08c45d241af8b9a2822002c1af000a06d21a6c34d182231fc1b18c88869b323c1a68c969547071c02c4a9b89be0dce1b988fe93fb137c84549f5840e05421b3c15b040e0d9a42ac3bb02311ebe53389011a4a2b5a2fbc7af10a90dc61b88b428a7717dc1db842b03de14ec26684ee86e30dc45a58b3c8a5f14bc108c07504211a8e2a0854515450de61bc86958a8215144fe437986f21a542f843678d460d9c4fa8ca706aa328a537caa1152e37cc54d46a99cf6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf9a037cb0918460d9443e405789a606a458e4055870a195a029c4850b021f6a028c40b06c5009610c840d0b8a141a004c4bf02f10006012800901fa10741628009004a014c4f382cd059601ec000861300c6022c02a832511de0b941a780af06920d342f5859f00ae0a3467587031a160144037835d18fe0d6c6414051864a0d34309811d21f21a54028405780c6015c1068ccf03ea007413b8d350c3e0a3c23a812322f1015e03182cb058a16ac02b408b87aa0ebc8be828480ab107403d8325000208241008207004a018c16582cd0012014c1a780af0bd60b1447789e707fa01542d3805780ae0a3c2e5827706ad015e14480d5024633f42618da10d22159202ac5590c260b941aa8123024a0a3c26285cd02e244a45bb8101189e31a412781ac800300240128053069e02bc2f582c5059a0b2c03d88ef13ce0b94000834900ae0c94068808b00aa1b0a000c07b00120094029834f015e17ac16282e513ce0b2c477800107aa107416582c507fa05440458055038a0a1c04f408b8512131a000c41d059a0b1417282cb0012009403d805311de279c1a7832501160ff41308151097e12e42d385ad018e0a34093816d00020d84080c7c3186a15fc3f640c78416333c2b385690b96137c0d1828f0712035407089ae815f0094134805280af0d444fb4051991e317c5d48c6f00a2215464e4053883a0b1416682cb001201ec029835f11de279c05780250b3e0b942ac8c0507fa01540dc81c5050e027c3d683c1010a0eb41c18023018e081c67587030b6206c42b0810100ae04ac0b590a10d0e320a02bc05713ce0b94221846107ea330c2e8869506f2317c5d48c6f00a20a0c19a8118818f0984230810507ea031c6cb4055851e172c13b827906e6008c0318bfa80a7009400480fd083a01ec16289e7069e00941b4812319fa0b2c166861300120a340ca80e1051202bc1c882e507fa027c74880b900aa1e942fb857d00a501561b5835503fa16ac02a86350d0d0dae10486350f490da61468009069e0da42a7813f18710da61a782c50596002403d828d032a009407080d505120b944f3841d07fa027c130836b08c1065620e8de511dd02be00482cb015e0d7c53f80af001206541b4828f069e0b14165835f00f6279c477832505ca107c0ca8025023a049403d846108860b141658009069e0ff416682e5015e0d7c4f388ef0c260c942e685c7088243e40b8834d16ee14dc10485b50b02350c61a87f6886304c4217c1670259065616582c505ca002403d80af06be0c944f3819511de29fc1fe83d902a102be03d802500120b1417282cb051a03841cd832513ce02bc091819511de29fc20fc3fd07b20d521cdc54f21a102be05782cb00f60b14172832513ce23bc1cd826114fe0ff61978345004227f21cdc2c5059601ec47789e7064a009407080d5051a0a2400482e508c229fc1b5cda108620d440a889f70b4e16b45de40af80120b141658c051cde29fa03dc02501ca0d3c004839b058a0b341b588d3051e081c165861306be279c512839107fa0b942359031081e02bc09288ef0d2a01ea1cdc02501ca0dac512846b11a6103c14790310736046c063c165018d0e6e080812686d7002401280e506be39e416582c506d636b48918a7f180a17ac5b485cb050e300c01f8bfa86d70394016436999d6242a03dcbcd175201ec61040258596002401282a706bf071c1ca85cb051d0d461a88b2506be31fa1a8c36b06a22c9a189c78106261e1a1aec6a30a821262012c009069e0a34012804906ba153c09f90cc86c7285c527435d85960a9e3b8857d0e75009636982c5051a002415c82cd004a13f450b834f05ca0b2c477828d0572279c61c834502a216b48ae4025883a03a4033834f004a18f42f582c500120a3415c89e701d2036c14482e5059623bc153840d04c20fb41a242a7880e25a2012c41d01d20024146835d01b60d3c15c90c100ce333c1098abb0c3e009419782a686bb107436982c500120a3415c89e7141603a406d8289069e0b941658da106ba0d8c55d856519b60cbc10585ad02a10d8e2d381510da210c41a4435d858a1db21a7c009058a0b2c0cacc05083903460e381c5064a0cac17b82b0816343f46d0865680bb21cc5dd874e8013017400482cb13ce071c0ca85ec80bb002416589e7038e01642f64009883a0d8c0688287038a071c146800900ba0b1416582cd0872027c058426186ba098460040b185ca23bc2a8806d00df01bc5e6409f9b6e27d4192406f991e1eb464289f7010a0d3c381820317521bac64d8c5118de01bc04f811d0972093c5f28c9d0162107c778436380ba03441468009059606e40e281c719a2061c3758c0a86bb31fc592835d19050d8660d82ed18d106b65e48c3f174a06b462d405598fe321c61f8ba51812313c60d80550db103460688195083907a619188c8832b0b2c16281e909a6065414782770ef106560f484d30012195c02481e909a60654004805d05960b3416282f7064e0e7c1b08cfd099213140918465085e2aca1b0c4d304ea166c2b3819f13b109d62698b4483d3065400482cb058a0c9413a828f1536293a0cac00900ba07a40ca8551063a0c8c18d9081051e10242e785eb137e2f120f4c00904ea0a3c07480e5009e430461c859b199e19ca068c41d01a200241628aa30aa201b413a828f0872) (ReplayFast.packedGroup 6 0x19c19e841f069d10e6369846a883f172427e822320ba05dc5ee9058869f0e242b4433da12a44d4845406787e20ee482e403b80ba0b14705804f04e600ec07480db1b42019c08c834f067a008421c433da0ee17148459067081a0cf411184e0869f079c66d8cd12116419c55d840d067a11aa08cce0b07d62a045e381e70119019e02e8e0b0076036c07481791b4209cc02781190042079c83b85c5011a0d3c86085a900ce082a1a7c3890ac902361dc808d053d046602e8e0b0076036c074836b02f236840278273058a3344011908b0446173c17b82fd0232019c270411985320464100834e823321640a880750ea21d242bd82d70ef501d64808118807705e402e82cd058a382c02784fd142e088c4ef80750076107c23585670ad20e24271c5c9077243140b6817508f9138683b820b041e170c25fc5a90acd107e1a58465076f056c42c407580ba382c16282cd02f213f41118a17228e03241b5804f005203b405b83b7083e0e24232908b0ad243142d3807505a605a40bb808f09861d0a20fc029083d12961c4908a883f147c06484650c8e107a24ac5b503fe16ba1dbc05d1c160b340bc80ed016e02f416284fd0446451c1b5804f005244ac1db84950ace0ee4862449588ca05ac24285810b4e01d40478a3d093a335454c43b780ba382c166817901da02f4162912b142e0d2c24280b713be13f4111836b00520ee486285670b0218b466a849d02d619e4033806f10b10d3e24a85b682f3017470580c904e60b34162836b009e00a45ca80e501aa0d3c185851f02f20dcc0f384a5078202141ea8107013e28a414f83ad0be20b4c1bd86df0d4212fc069879d08563f0c1db44bf8ee629ba257c50b182a0bb462644a59a92027c1d743739b420dcc011430b972a09cc12a81e71b4218920bcc36b009e01741398e0b172a039406a834f0a3e05e401081e709c20c2c21cc38908721592185c02905f60c2a0bcc36b058a013c02e82731c160b345ca80e501aa05e2235c5a700ea084a0bcc2231576147c1a780290046187c753837b02f20bec18584398b4e01d4106430b8192126420f42fb82ee2e8a0bcc581228e02e4064802905320a7417d85a700ea023c109811f02f21214235830b10b10bee06484390932121417d846a89331afc262446b99aa1eba21cc51f083f28a42f88a670c2e1aa21a7cda1069e17148a583870046079c5d183b982de05dc23e43a980460e1c30f43799b422d64011436b809e19c402e42a7a1f636e202ec2a7009e000420e836b00ba0b14072839704ee0a3a1b5c04f000210741aac5930df901761aa89ed00b90d56027841d058a000413bc5931ca243c42e18247969e0bfa02fce5121e101760278001083a017413b828f0192017c4f386950a1a17c436f86a106aa27c4200824686ab15f4462405f8952294202ec2c50002164c02e828f01c203541118aba80bb172c0ef404f835a09cc475805d009e06e40e28cd100be110c146840e809f06b402e8e0b0aa2013c1aa405d835a09cc475805c86d3360c74743658d7a138c74d40b19466112422a8a3e80bb24bc16280b100b90d8605e8a4a816302c4146836481630d940dc81ad172a02c402f844306c23684818837311f50d960d68b950162382c06a8da1168a079c2a8826b04190d861b285c316890d3e33181e720ed02c602e805f035a2e54058836103720a342f1844304e60d3c1b2c103176e1c0c0964361972a178c1398e0b01aa0d8412a81e7069d0d862f1835f9b420d3c2e7802119e90d761528f1504150d3e6d0802303eb3a9c84540b181ee1294514405f835a09cc47582c503ea06b402f834f03720714497805d19a209cc072867d0162040c6c8816f218a2d121adc3eb1502008c3f39122869f0d3c497435584d6084a1a8c1f900450d3e0d6805f1c16036c0748da111f6382c07280e906e62f1c0f38551218107e618b8ea7012d07d60d6805f03ea0174139828f038a06e409a41f580be039402e41358bc619f40fc8e4880bf0b3402e82c5035a09cc4758135035a2e54014834f125e07d41aa851f0be2017c36f434f826a06b401483510a3e17c436f86a1125e23ec1a783850b8a452a09ac1ad04e6178c09a81eb0b66165c817835789b2459209ac1ad172a00a41ab81f500be1b7c1ad405f91f61a8435a805f026a15e45538ad50fea0d7209ac909123a1f1c77a8135061237741bd809680bf1ad435085750afa017c487892106bb377477a837b0612025a1adce9f06b62b942bc892c86b715d42be893685e70f241794357835a178c01484a5069e1a9c3738e9f0be2175c48a8579158d0d3e47d892f035a0d5c1ad8579154e0d3c561435b835a24241a7891286af15d42be890f12320d3e200834f0f810d565ca827304aa0ee40f386251b42172406a8d9086a3385c0bb8a9280bf017c2ba857d026a24821a7c3850372422c5ca827312c6193c08190c51bf244a4534434d8b8a059488d433599b645520fac1f50aea15f446f41f591b615e450d41ad835a07d2192c7770aea07d2144c5790e750a0e1118021071109e60b283db027102fe6d380be849f164c2dd41fd89362d5c52c8f9883eb232c2bc8a00835b15d42be88d083471d1473d8740832b27744fd4119950615fc499410194ce15f42bd8ef511ed03465338ef5018f0ea453a40af8e3212dc3d5407b9b42)) (q (ReplayFast.packedGroup 6 0x45c0fe80b9009e00242b38ccf13b1016e52b802b00b500262fe85ff0012131202ec00d083a2a8c01d8319064242040e385271bc614dc1848de509a6000414780c91566196c2f0862d0ba217c436f86a1118a100c2bc89f280770b1401d4051806208e40da86590c5201f42bb839d126e246466488f0809f3404774403b801a071c20e8aa3007607a414780e5083a37941448776807700340e3841d154629ec686803b051e0124020c223163900ee20e800d038e2a8c53d8d0d1bca134c2e685c7186200fc5f9400d809e00342a685b30b4200042f381eb220d0036162800d00ba025401d804100a2036c07482cd0bd209cc03a8021013d01d62f482730046079c8564051944a022a020c04f00ba003404a803b00ea0b341ea8273091a01040578051142e13f41b2838e80eb0b3401d8095001a017403a8469008317a413980411c16022c0e28ea91a02025a020ca1709fa0d8c1b283611fd6010407640af8bd209cc0458ea9092d022e7058689206101d601d800d00ba09540f380751c160354016403b809e025401d82cd01160f542368647015e03a402880d1810a1c1a057c05d009e0f5400680f71c1616745af408b812a017401d800d0116119c1398b65015e079c83b85c303722ce2057c0e916d62f1a04fc0e901b60d42045c05d007602540728e0b037228945ca827319a240c40818d9102ca049c381895e8077013c04a800d00ba027c2218a291c0a00ec0c58b950115027e0278095015e11945ec809e815f013c04a805d059a2e5404f808b810a022a04fc00d00ba00a423084370452027c36f86e50dba1a843608cd30d56029c057851f01a215cc46789251266188c48940d195d62b0456e8623143102be0068437014e017413985e3044e408c0578573122624b426783370ab63182057c2730bc6408c0148ae3158217542008a5307c210940648cb501ea382c0fd82a4814f15bc2be8f4b122d027e2f88e9f0bae2b142b78abe812b003453f40758372385c12a810b0e0605a40938689005900ee3cc856f0f2d00b62f48273172a385c08581770c4a124c01183010881004e24f845d20d100361628013007607140dc805d005a0b3414683fd04e61894290800d06e500b600980d1007607140dc804f00ba09cc04f8cd106e6036c207802d08ce2b640fb810d00e900b601d81fb00ba00a41b5803b035603440dc81c5013e334400988e1005a0c2411180950a3e17c436f86dd0d9a334c05387b50f3e1df45eb87a6814f15f427784cd0e95025605183b90129027e1b5851f0026034401d805d07fa0a3402780290c5a0714139809f08ca2f640dc82cd031a029c61787190e7a1bac10c40a786e6119431680290be21b9c36480a70b4e02141d740a7831a07ec5af83c1010a02bc2be807517661c2a03ac16112bd004e162803b03720714089805d0076004c05382c500e9029e0e281b904e617a431282a509be0444818407586d600ec0dc81c502f2004c068805d005207e41fe862d00ea412c02781b908ca07140bc82070422081203ac0751d2a1b7c35080a6840b06e431681c50c9e394410285668423169c1db4205805209cc2e18095054a0b4c0b6847d090a034c03a40a794ce029c42c830d061e1e3a0fcc205040618b42328a1d062632aa009c2c50076004c0e281b902270a3433e83292246044a009c2c5007607ec0fb805d038a06e40278273002618942e485b707fa14141ec4013807606e40e281790e0607ec068801308ca086442c40d1807607140dc836b009e017401481f90a3e034410882c501ca11b4668802d081e0d6c22185f10dbe1b9436e86cd0d82334c1838309035607740fb81fb00ce16dc2c08cdf0a76422c26584ef0a1e2b9a108c0d100ba00ec02782c5038a06e4108828d060f0dcc0818bb72192436a108c1f903ee07ec381828d15b21184083812c81a301740fc803b038a06e406882c501ca19f4194912320ce27f20fcc2731c2e042c18580d507ea45fa068c03b051a0342080c64f060d004e1a5801313f903461b5805d007607140dc804f058a03442c0810102f20ff40fc8211065b041c42b812a842300a4221811d00ea42ac14f41f98b0207e42d3821083f300a442c815b0886118403a8cd51a86121416984c502360a7a0bccd93065a044e87e89fc820300ec027805d03ee07ec38185b70862190c083812681a3017401d81c5009e019c0688abb0ace170c5db40d180760b1472840a782020342033c1f703f616c201dc04f00ba09cc70582cd02f200ec03385e9014e03a406d81f916a1029e2f48273059a0b1470584fd1712088c053843909fa17a41a785610c4a2acc02083ae814f159c24a83d507fa11a40898b8680cf00ec0bc805d04e60b341628e0b06d6013c03380e901b60ff408c83730172063c0f3907721821f246a485ad04120ebc2058647031a12b47f681a30536029c1748bf4814f30a45fc8c15161e30ac60f8c2d0776029c6a841a3895a2f9a033c03b02f2017413982cd058a382c1b5804f09fa088c0d18b890b86019a0d1c029067a170c0d1856108720d3e1d583a7008236da0d1c65b0a3e032424a83c107aa18b42f886df0dce1a8436480af0afa068a19ec4fd0446019e2b3843906c63f7a01dc05d1c1609cc01d806701d2036c6d08e9c80cf017401d85e902f209cc16682c51c1613f450b82231712) (ReplayFast.packedGroup 6 0x384a013c2c5004d06b62c9837881ab035407080228113010c04441a3834629b42bf890e834715e42bb88f2804f0b3420e81a306aa009a0d4c0011085068e16581a8831f23442bf89ea804f0b2c01340bf8af215d440540758b92106427f4027883a009c2ef80bf00ea30ea05fc0270b2e177c05c80bf0002155a05fc0bf1bf5009e16580268233000441e4027883a04640138397035904660138287004e107400083970295017e0f48058804f0004013805f0232107419f814d907a15ec4194119835a017e02f80270232107419f818e8233000420e84d3036a0e14051908b0aaa3dba089c113102215fc435405f837200ae07280fc804f0004013814d004e00ac20e80010b26068c02f8059073e3512015c02b004f06b40e281b9004e038406a8119083a2a6c1af8cdd038d04660dc802701aa03840e28001083a134c1af81c702324272013c001037207140138fff01920dfc3bb85791221071e00085551c4d07160dc80e5064a06e401380db01ca00042338d670aaa1dbc1e783490d95009e0e2802711c61072013c1c5004e07f420e41c5838e06e407e81c50002154c01583d51f6e0ac424c85930bfa409a015c02b0839071e0e281ac8203285c1b185531ace04020e2c41d0372071414680011bc615541ea85931a89071620e81b9038a238c0d18eaf051a01620e2c1b9051a00040a5414d829a10720dcc28f037206b413b841c837306a414781bf083a134c0ef41b5908606ce2bc8577118506a600088430af21fea0d1c593054d063e2c98179a1ea39444f18222829b154c13390f28243220c4458ccd112104662aa8e28822f14dc6dd803c822715e42bb880080bf134c02f40a9837e073c054410188ca18b458f89e681fb000439040bd820e3a3a05cc3350d6d02c603782ed015f2c845e18782814313b4623409f83ee07ec56c403184e60b8c018409d8bc6226a04ac4a902862b22048c04f09fd022e2e5908100fb0c8427f407580a2089a038c38b229501862e283b880bb079c5a240518b26091a013c49b0cde09e423e85c5004d00ee0808022806f2784753914c804f126c01340318bc60a8c0ba8608805b1e2c17b8db2804f009c71f402b8006093c14185c321e1009e25d8922801b006c00c84a480030b2c00040098046124c05b843a80030034737800d038e000470582cd001200ac01384ff09aa138c01b4027804e00340e3802b0a4e00240008e0b007600b407e8030805b035412a81e7005900c6028802901920c2428f803080b7147c0188051946215b4058403b801a00ac18c81c70002382c02480270a4e00241668b6f01da02f405b803b0a9e0e5431883450d864314042879508d20ee487381a2807700340e380011c16012401d84f104d6439201dc00d038e0004705802b0a4e012413982cd01da02f40048309019200a42e790950ba218b4018c5f10dbe1a845064027801a071c01585270012000413982cd058a382c2f182270062297c67284ff200609ac30385c909aa0d741a2820105aa00dc8a58027172a442a013c02708ca18b401d8b910742056c2f6403b8e9e15b43a640379a923faa018c00d038e0004705800900560b1413982270062035418c80491bda430c0114031838e382c02482730bc6149c166893480570034004802b001200340e380011c1600c40728049073623f2018c00d038e000470582cd1f0a00340e380011c16012400480db1bda0e5447e402b94be23f2013c2a90f7611a2004c00d038e000470580c904e60b34162802909ca2a8c6f184d31bca0c24670804900120e4429380270ba2178c2f4878d01aa0dcc0c781e70056047c08a82090246184c14f82d302de05dc8bc90a10b360f742f886df0dca1a84349840300a22f8c06987f08057079c4ec4027809202ec1b981e704d60d72004c1c71c162a8c02482c50012039406a8a7b0081002613981c71c162a8c26989390bc637941668f8502322f12002c4090b9d000616282cd001a1074551803b06320c8484081c70a4e0e442698ce11bca156400084e500ba387406a8373031e00241d88f91017200140138115095610fa013cce1021210fc0b5812e800b105c2f9845d19da361c091842904d60f746a4820b199e016c002802b004e2c045898b15160a2c6472b824d00e1009e6ea8027006e186c30e86390c4e01f411a822f1d562ffa015cb8d171e2dd45c98b6d1cae09348c84005800a195432c866900c218a4118803100fa024410d4005836600140158af680c319a435d8e43173a2e840308b8080b7016c6098bfd18662e2c5888c3709620534329405b80ea309460b805b163501d65bf805b15f1002620e800d154600ec190805d0632420470e80d506e6063c06481c70a4e0e442698ce1061237946f1800109ca002403a85670aca2bd4667839f0746022c0b98167022a41f4305408b81721434064853713b2047c10484c9145217c436f86e50d421a4c20187e500a22f8c0bb87a480a3022c0288c4b188612bc3a34051984a014404e8c1881172df45d68b9f17562e5c5b980a1162d01d6286841d06420dcc6f185370612134c03a839f07460e146af804f035217f40ff84c1145217c45c886df0d421ad4201890311b21f1448290e9120d01d66f28285144e0f72004c41d001a2a8c01d832100ba0c648408e1d01aa071c29384d31bca000423081230242))) (q (q (ReplayFast.packedGroup 6 0x15c12783090aaa017413d8e03008328a4020424f801a0164184803100ae37944f181f10432418c03d4219945200aa0f0c81d0892207a006c059061200c403d8057001a0b4416f81e1043237941418031001a0b440f082191bca01ec16f827b00b2134c113421980621c7a0f0c00d00b200c404d83091bc601ec02b82df03c2379413b8d2708ba080489641e180f609ec02c8a7b0062026c0f08aed00f60164018809b14f609ec0f0800d05be093a0f0c4d30216189422e803f031204a2006c4d300b201ec01882190e3e37940f0800d14f62d120f0c03100f6086438f8de500b23434269805704f609e42f18b5d03c109e61848279050718b4020427984f6089e74d8bc4843300c410c82d080bb01748318276843301ec13d80591a1a00c41848057044e379470182770bc607860f0821884ef2bb4020c51f0be21b7c3508040844f378c03d8555044e164c756422780f609ec02c8a7b03e23914018809b049e110c113424f80b20c2401880570057207440f802b1059022e04588ac842b172410a424d86460c6c4ff424787d21a5c1a2823986361032114c555045108de05d863a826304c48c28126846b152c5bc4231887a13fa117c293025908b673f868307d211641168a4b01d508a638284fa8423042c22e82a883eb080409641b392fa27444d6898f1996270a006c1e10019063e0d9818e8347068c45d857f131907ce429844f10dd07a62c990f4834715dc2bc88aa814727042bb8984811b40fc22b8ffa8083068c0468d0f0081003e1c28af501460874011864f090237e4061800e830708743c5407b806201ec40a41798b260e246fd407b806210746f2807a829b17947ae41498b260522080c8030afe218207fc3a920ce193c56f4041808229ca06dc579115102362bc808b9a1e22ba020c1a30afe2852006c05909a629ec686800d008101ee4a985771285016e202845920bd00c616582cd011609cc02d85e709a200c470584ff1a020354035c1ed017900c6045803100b6179c0f48e0a80b7022c02d84ff00d6135c26a821080d7016c02c80010e3a15cc399405b80b601ac184808b0062015c03d808d1c16036c2218101029a361451483d501fd0536000810b0daa385a080c057011600c4184806b00f6382c06d852d08aa29aa06dc0c900023a5436f86a10806200c2b98876811b015c018808b00d6016c04680db08862f643ca40db804e000403d8e950dbe1a841908319061209cc06d81011d3613c46f683450d8611a487341019d2a1b7c35087291dea22242b9880681b71c742b988771a1e2202046cf851c1501ee000802707e5016e162803100021554275806b0612022c013805700f6382c50280c900b501ee018807b00022e6c2e4808b00ae0234221862d0df61e52046c0011d2a1b746698435077e414c2b6884c80f7009c00088a10ada228a035c30901160004018805709a6378c2aa8ce101b60b146f184d3061200c40458057011a0c84080806b1c1601ec07fc44301fe28a408590971c2d03fe5ea849880f7032401380011d2a1b7c36e86a119a6100c4248a130c6e350c242858109322bd4438406b8116134c000803100ae01ac07f862d0bd201ec70540ff80023a5436f86a101fe42541ef83ff0e5103fe232872501fe1c72080c39f0b4e37ea07fcaad046e099c59140db84e6009c000887b10be227422a8e9f0dbe1a8477a8d0f111a3a6c442408d8116134c0188a7b21162e64705403180623db407480db030500c616280310116179c268852704e624e4705403181162d84293808d000200c2046c08b16c2000429380ff04e6015c2698e9d1c16102404685810002040447387248203009c00081011a85023687a81491cda02320a4ceaf1bf504066b0857f05ae211a07fc08b16c203f601380010e6d03862d38cdf1bf500760a4801d0949022e1628005083a01641848a9b0116149c013800100ae211441a8831051e174c22a80c9165d01c622a8ef4800b001403840758af615f440040718002053202fc8dd1422235a02bc5371bc600f2002c0570002001420e882f106a378c29b883108aa350c2c08178800b000400280ff0e41015e0138001108900de405857f10cd00160028001107a00962be87fa800b001401280270002107402c8de3061214dc41b8845106a20c4227802b9e921f5a012c05f083900160028b6701f90016015828f000a03f40708f0b0002009c06480fd01c2107401b884511f620dc41a910d0a6e009201bc00100b2378c0f98a7b1272015c833851721f500ae015828e804b16442de4005851e009c2f58005004a00dc0648027000220dc2198845221a20d201bc0270bd600141478025006e278c0fc801b009201d40384037804e17ac14784d312720162012c0e9006d0016002828f004e17ac012810101c210746d081f4820300040804025804e001414785eb01d200942e78da10839009600080e51ace0be420389e70aa60092002c28f004e17ac0028219083900160748ded000a13fa0fac5cf07f62cfc0fa4227831245e40ba866c8433134c048415b8432169c0ad421b8bae2b3a108c0d51c1508265a9889e840b134443c41f99bda198a0fbc4fd03e100c639f8732804f00c401341e989a22acc27f407b89a62acc02c403780f600da0efc0011b55071e2f182e30c0d07162cb90f483731b5c83b41b588b6) (ReplayFast.packedGroup 6 0x110c3a980710aea064c4a942ef9d2a1b7c3508025129201c43a984e50aea254c1ea89e7002606244a281a988be13220a7c45713cd0096012814f058a20520a7c001004a0b1c0ca40ad8352254a012c025015a00042ba8842815b03e4012c025015a0b2c40a40ad883a01c41c28ef70002253c2668025068a252c11584e5015a251420e83851dee253c1a285f3001637a44f38947011a121411a814f01a502b62298e950dce1ba436486810f9624fc38086ff02fe0b5c25b8d43015a0bba012c2d1000200920cac57d1149014e6a1805301a5053e0a781950bea05fc858436387aa3e247db435f87aa16447a88c3a868b0f541c28d1907560114121862b0286187a19ac8ad002622c2045c8a9115a0c3c04543258aea15f445d4313933e3d2c4d640a3a072028c74642b1936e004c4ce4119870a0ac2038c57b069600044194013861e01c2002c00d000a004c08c800110cd04660068005130e004e0098313023200a41af8005001a0d144d28325066a272c4dd8af10bae178c2c9844d0d3618121a2c5d3134a26ec5788344862715fc002800d06260b1c45a431382320014006831306c303dc4e5431386be04640148005001a1d8c4d2896105ae25d42278e9501a61b7c24786a11362403c189899682330034002811912990d7e0098005001a15fc00588b486bb079c817435b80160b421a7c5930ddd00160028013859600040068036800b0d3c2bd8013000a00a4006808d04be0d4406687d1130a26040bf85d71a2617c424284870dbe1b9c4c186490d920fac6f489b5096e03241e48413131a0bdc528838a86a302343e8898f130a26040bf85d30d310d3e00583008027001407b857b0eb20d3c22f8013000a00a4006898f12d626042e9844f0be20d4436e82d912b2334c5eb8982869f004c2bd80050052097e4bf896b060e2602009c57b0eb20014006835b0af6004c1a7897e802715ec002875908ba042c15a881b0052097c24f918919b2004a12fc97f131e260c4b5825f1d2901de03b8e9486b71a1434b43558bc6165c0f5835686a30b1c180434f88aa25aa002c34f102a0b141658004869f00041a5c57b12850d16245895a867b136459b433592e2261a194c45701990c960d982d48627117c16c430b8aea275a183c30f04610c062be857b11550b564e48577130d0ae600b844483af007c0eb42a99a46183a153c00114090a9600090bc85132754310426b89be23fa127c3ed11710936023866083bf077c6b740cb89a6032a11ac5d7090506ce2bd8aca80f7115c55b403780ea00da006c03100f600342688f9d034213fc0d98031001a0684049881909a213fc1848057103a08c4005881e8463115480841b383661912113c6970a3a40ba0d9c4d11e7a0c6c0d9818301e508761f58e2d097a03ca0d9c3eb1fdd06860068f9d049d05f67ce826b046905262e18bb71bd9003600682cf006205247d64179844e1d6a0a4c07b001a093c01c84d30bc607a42c982ff0aca181416f84752331028e2c090ec801b00c4006805d0c890036018800d0e3e3794043c7590aee1da2020c44f0eb9003601880410c8a0104018800d00f6378c02c84d30aaa0c8c18d907b010e178c2e78cd10342068a043c041010e00c403d800d049a015c02c831b06460c246f1855509a605e413b808d0be21b9c36486dd19a61b9434980a30366052410e817d19960a0a0bec289135505e683d817d00463dfc5e24087808200c4322800d00b20c6c191885d00f641ec6f180410aaa00c426981a102fa0b42020c03100ba00c4006807b045e0104046827700ae01646f283230636207c83d85f10dba334c0438179011a208c2f886dd19a6207c41684910de20ba468940879046134c1f385e300c220b43d0858121ea39b45d14041801a00c4020808700bb01747d64087810e0b42020c03100f6003411882c706460c6c7d680411bc509e62f18a5a849b01645f8824c84630ae411842479c5a38843ee8466845f116c123422d87d2116c33a422185b608b210ec97b12ae414c4bb41a183ce06820bec1e70c65021e02c831b0646217410e8279005a021c745404190ba117c11090f50b4e05f2006c031008219140188041001a017607d8ada808300c41528aed00620a9413b807b00ba010402c830900ae0a9c11785f0854f00c4152827700f6017402080590612015c2f886df0d42343c4d58577130105264e785771311010602c85930082459c0a4405d8062003416380590612015c02e82a504ee2bb42f882a7045f1b943498aed045e25b44ce897f0f522662153c2770be21b7c36e8cd30d42343c4d5828913590a96005800c80bb0164184807b0062015c4f18de50e3e338402e829383e242a44989062845f2a542bb8a628083134c02c85e313c6164c17f81490aca1814686809b11c606b423a8461008200fc11742898aee29c48298a0e850726143f087d084f3378c87a85a90495089e22a8756801b003411342778bae17544d3422780623eb210ac5c314fa085210cc10b08ba04b202ecaed00550036018800d034601066f2871e801b01ec018805d001a0b7c168400d80ba003402c830909a601ec018805719c229ec10c8de5008217a408582270b9a09ec70c91290c0643d210cc1f10432042c81785cd02ee386202ec05d00f6178c17f824f8062068a02ec00d09a601646f1807b0062)) (q (ReplayFast.packedGroup 6 0x9dc03c8823103e11341a285f10dba1aac6698081013b20b43d086f10916160416985c11e06287c3ee82ab0046040c5f4408180f200a413b8823103e11341a285f10dbe1ad40408317063e41ec04e412384fe008a040c5b90aea178c040812184fa0272040c1210102048c06b867c82430eb41bd812080f30b3c5a0812504ca01e4436804100521394879813508c206ac1c286bd035e084c624806309da0cac65541af8d7a06dc15c80b4835700a44368041095a1244662413590da3d3437386c90af62604141898e824b01e413b81b310da00a42f886df0d421b9c364813c80f30b3c5a08029026a0ca403c83eb1c120e1416381430a1101e60148135065201e41328041095a06ac0268213041a079c0d78cd105322fb4092849120dd06ae09a84ad005202347a686dd19a61b7c366832900f2099413b8041035606dc0e0824119a21f74209830909de13344e881ef18fa0b9c2fd413580f2099402090f3168101e61ac8029026a0ca41ce804d00f215bc03f80550b8606ba03cc029026a0ca41ce804d008239942568cd1045606bc2e183790fba008c0aa810302ca2b8412180790aea07921cec029026a0ca42b7823f00fe07046688241016a1f74081815502de43145704135826a0d6613e81c783ce06dc0a98b40826b178c09a8005009a09fc09181c6809b018c026427f84fe027209ac5e3038204d40d942279082027209ac13502460dfa09ac27f01ae04d2020c2cb044e01041ce835906bf15bc414835f0689089e1658226845b174c2eb8884844f010438f804106b200a427283b7044e0ee42a9879310322074515882d1d2a15bc36f88290d4213642c88af500262082113c10b08b61a5c2a98227068209f483d822d0fba1f321dbc04100520edc40c881f07770c1c40e43b980820d121dbc04106b200a41ce83450b42207c411808d105a175c2f8848b19aa1b7406985810d560b4c50f83af96660e8626c85c11e060f943ee82aa873b1394020855286b301042728556868b15ec40d404180160102158c45d0216336437d40a18aea028436f8e9513ad028635082b080830b3c00080a10082153408ec5750ed1010600080a10eae010401484e50aa209dc3b284cd023a0d141b1858101ee1dac74a867f19aa1b9416984850d823f0428781dd02ce0a7a1a2c11d000202843b284cd09ca154413b8757008200a40c684670ec217c436f86e50dce1a8436086c907420d641a2875b1e961d721acc1dd0402144419b911d161e0d6425b434588ce093c1a3876b0eca1d5c0208b410b721e6c2568cb31e72314a08ec001169a0286000811d014215340f5829d826e00a45768f4d0dbe1a84083829f02c20ee42ba82b112f504de0f583648163041c3f5829e8143000408e8aed005213942a8827704ca0e741d080a107aa0d8c2c08349062607ec10083af068a062409b8fc1053a12143888cd50192148c52780b11dba1dca058c0b114f10ebe0008b40826f0f541328001068a06241288fc1010205dc083832d026e0a8a196c1070e210c4e0c482fb85f63f02050c001023a13942a8839d062607ec1008b4100022bb41d0846109ca0cb42e2829d025e04b40b28523149e38242568491014232a2196c461065a09fc0818bd30f110cb600083a115da11842728107025e04b40b581650a46293c8c18baf1d221242189c3af0b8a000408e8aed09ca15441ce83a1168209dc01485f10dba334c36f86a1065a040c14f82d302ee37e424885fb06261dd21d7cbb7023a13942a8832d88c2099400083af0416018c078832c875f118400082071e4210bc09843a18bc601445a0439d80020474014825f8af6097a08ec001023a15340f5836b071e0c2c1cbc45f049e0e5c0b4810703d63a3c097839b80c641ea1cbc1eb0de62e1413e841486171394773808d0bce2edc0148357070616042488cd506150e3e00083551cc90e0e1f586bd097a1f744e3437f800239921b5c001036506b61ea845f0cf63ee208ec1ad09ca1544000811d03f608040f3837f16810476000826506d6082c031811d16810dae00082070ade01fc120836a86ff0dfc026c08101c60c7c026437f99a206bc2e1829d06f2008c3ee815502ca049a1bcc317070628e20d7ccd1024609fc08180d719ae0552091ccd1004625a418b8383069206ba08ec11d04fa054a08eccd117da048c08e8a25053e008c0b7815486d706dc05a87dd0206215c093424184d60c5c1c1824107590d961718ba2835b13942a88001000a06dc0e081fb035a117c16c8b4106a3117c668823f030e103406b8eaf0c3d06b601484e50652178c0668bb70af615bc4c2898100fe262419b81ad0766260a194c57b06a104f6436856f0aea26ac4e087df00fe2674687817f061212dc88b83c11a3226da09dc2df1e5103e62e48da1027a3822053c385027611fa038c0a71219009601285451181009627280250326009c07c894b065201c41b58025032603e42728365058e009c4a5841d06b6251c2eb85f10dce1b241bc83eb0c1a37e44a989e7090a34da1bcc9471292445c0bf87ca86d700940c98027128a0d940128193004e139400589e7060e251a07cc0250326009c038841d08e203e21b2c0250326009c0ca4193908a00044aa4025804a053e000857d05961fea012c4e5004a064c4a589490912053c2e982ef9a260ba4069419385de) (q (ReplayFast.packedGroup 6 0xa5e5ad8075052b2a6c011884f06420162141c4d31bf62bd41bd8df3116109fe16f8606849f093c0ac865122810206245808084d3043c6c284f884bf23d448b82598eaa378c2c783f9109d02063588ec50df21ab436381ae803f005c00f811107ea02048c6425784f6090e27c84fb00961892116c4d919b62faa115c319064241ea109c297203908362f38c3b19b6441a104c6190d3d07ce71b82e9150d0106169804083df12dc259911f0cf1046613e811883c7210433141e183d60c4a0c0c1810f41077e08585e903d6153447441af891612d4378413d890a3a6209dc5e30275047e08f83db099104660db825681bf040c8648154811705dc788407183ce041c0b040338206157200ac01500e20004019857d0e3901c600a80330afa1ce200ac07104d200cc00a80711c2e0b4c16680270002139403280290ade15f401b88031026203c404845300a60b1404540158066037c09e803300e20054192809988ba2f6200ac09909ca00cc0388065027a00a43c98a2b0ade15f43df88b3117a05fc2e98e951a261b9c24486c911620fc400a409980e204f4272803300ca0264515857d115215f4272803300ca00a47de8793117a3a5436f86a1066a0b2402982d7114d026622e82b1094241a203ac27d06b9019603a82db00ca09f40f6902e80eb0fa422d8d23021617a4002825903bd01c603882cd00ea00cc04c81af0ade15d42be80270002204c40288110f72203c16281190ffa1a3440341d383e611243d141af823a0b340138001006600a414a85f10dce1b242be8813100a20243f087b8813301c40008b6101ca026422f809d820e1fca04cc07500e2000401982c5059a009c014856f0afa022c40987ff100a3584407844f00a5022e40988090f72201c3fe8d610fd101c604c8071103e078401485d7013901c604c8071005200cc57682770be21b7c3508aed0afa022a038caed006600a42f381eb035e15342ca91071e9a1b7c350807108e504d64ce85791159026601984e503c6074c0d7809903de117c09a41ef83c6207c2eb80291032113c2f8809900ea00cc272882303de209c19b83b306721b9c36483eb0ade15f400a41ef83c6208c40f85d7005217c436f86b5035e00cc04c807503de15bc2be88290fa622c20f7c3831efe0b420f1c1af00ea06b40f18033005215f445481ef116222dc4598979115d07be2be856f03c609dc014808d0be21b9c364809900ea00cc1f5801580fe22cc3df80151bf1078e0d7803309ca071e2f381eb0a9a441c7de40998066026406fc57d0ff1026603a81af006600a404c87e3011a09dc2f886df0d9a037c0e3857d115e22a445988b7099a0cdc27783b30612388445841c78fc6023413b85f10dce1b2436e86ab0dca1b0434986df038e15f427388af115222cc45b8cc9066e08d41e585111aa60dda0e3c7e3011a037c18484e9055238841ef85c516061ad40f181c70d3a15f424388ae838f268c0e389bc83c726844d981c79a5608d4242900b0921026606f8a250bce07ac2a682f1219e2edc26e8098838320ac0d9c5790ff106be0198324835726ac2bc88ae833722dc2bc89ce8323161403f4075806604f40008074827b00cc180411d804e00041164033859600ca050c4270083077481940338016028408e80330e3e01041328ad916990476019811c814300cc38f8041027a179c0f580a1023904f60198ff90ec2010401487651d3e1b7c35084670eae06443ad8f4b027906463b087651ff21d5c2bd875908ce093c1a38cb5066e04f61678125831a447461740b59a7a04b203cc683144607b40394033801600cc03c80b506be00cc05a807900821684416881f0bae00a4411844d091617c466a80d30dba160416986ab143e049440e83af0689049601485d70be21b7435585e707c2438c10d833101ea108a05ac033103e01e40208029016a20640d983bb0bce117c12784db170607b45f740b58066207c0148819077601e40148033103e175c411844d068a17c436e86ab19a6010405a882d0f42122c378858105a6287c1d08e64816b0d142728b55041100ce03c80330082179c0f580a1a20e2d02019c0790bce07ac5db804100661a2c05a8124806700cc03c81eb053a0e5c1b54033859e01e42f381eb176e140c020822b005202340d9813d08c2028462a820f1892018c0c880f103c62f4432f8611006502860f585e7008200a40e080b51e16066c80c8dc710820dfc2ba8597014225ea09ec1b300f207ac1c7830a826b2f640024079801604d4413881f00f2010401488190692113c19b8cb508be207418780f7005504d61678079008204d41328ad90052097c03c8041026a099456c8005038206dc2d884e508be0b641a880f70b3904d613b8079008200a409a881f1032113c2f886df0d4206cc4138337027a3d2c40e413d88be093c3c24135836600a409e8aed03563d3436f86a1026a06bc2ba8f4b135506be2ba899c835703dc03c413d827a01360e0804c827b01e422f824f10ba41ec0e341358aea25ea03cc00b00f10496817839b041d02060bb8b3a80f301e404080291046207c2268277013b17c436f86a1103a3d2c40c4081805201e4411881f089a09dc2f8834501021b743558cd3166619c404e4081859e00a413b80791046207c22683450be21b9c36486df0d420494040813c824b139410440818052) (ReplayFast.packedGroup 6 0x25bc4be87cf0a3e122c4fc40a1803a036c4bd4033803a00544ba401f8bc609fa00ec033104600743c98033003a1d842f182af0066268c00a89bb0ec2066c4e0801d0b42153c134808d027e0bc411280290246118465a8c65066e085a00ec015006626ec0cd89c1003a01943b0817d003d01962a7813f09a6095c071401d833600cc4e080151376153c014808d055209a44d1801d08c232d419b89bc803b007400a80331376066c4e0854f0ec21bd447c401d8066268c04680291e9a1b7c35080151376066c4e082a90a9e09a46dd8309003a118465a83371a1e2a7a00ec015006626ec0cd89c11bca07242a78dbb09a60234154826904ee00e409f876103660ae41748f87222a41ec08187ef003a3dfc256802d05820a7c38183d909220b6a00ec0291e9a1b94360801d00c20a7c0ee8cdb0ace160449381db134500ce0cd803300ca20ac3fc867105d90196019879300660284032854f027e0bc413c8065006602842d0854f04d204fc178822508ae00a4088812308c232d463280c7042d048e2a7813f21963e1c091411180ca00cc05085a10a9e09a409f82f108ae00a43b28467196a031e19b81e481430194019819b0ed202840be80dd00ea2d6c11184d317e236cc1978697052a068489a8e291c3607ec42d40a183360374014819b13560194019835506920284230899d04620c2402c83dd06cd02863b481b30345019600a819b139200cc3388fbc8067019441680c700ca00cc22b80291d2a1b7c35080a1105215cc3fc40a1802a209401c871f0bd2134c088827b1a4e0db42e7881d01420f7c2a48e5f166904465f884d30216044411783fd0c760a4c00c8021231a05a479a41118a920832063c065038102866f190871b76074471440658066019406380a10a9e04fc099827b0486134c7d6827b024a044416e8e148143153c0508f9c826700cc03280c701c6007e00f8fad024b153c09f90d70f61038e2a7813f1bca2fc484f90fd1b75031e0cd89d7006601940cd876908ae00a4063827b1c060b4c6a18581056e0372063c03300ca066c3b4817d018e066c06eca2d00fd031e03a82748143072418040658066115c014819b002a1d8c4e5810b1d2a1b743738fbd19a61b244e481df00ca028474c848500f6034c57e898705a616048628af4814300543b181df138a00a422b89cb1d2a1b9c36486dd19a63ef406380a104f6380c1698133136102860ef80750216007c05040c7930e031c244807a81430dcc03180dd030a049a032c033002a1d8c0cd8029139627240ef84571d2a1b7466980a100ca09ec70182d3027a34b2032c033002a00a422b89cb01420fc474a86e70d923ef43b1806507fa163c7cf8987090a01ea050ce950dce1b245788e25136100ce22b80290066038c09282a90a3e17c437286dd0d82334c355882d103e209c378833709160b4c0508524824b005441280e38066115c01480e30552153c01c851f04d217c436e86e719a604942308cb5033a07bc269825915a236ec6578bb119760e644c48337130107be22b81e5066e071c4e841e580fe15cc45741c78d9206ba0cec457095a26e466241258066038c154802908ae147c2f886e70d921b94360854f027e00e48658f87004641ec0e381a1024a091c0ce83e703ca1f740818f7f00ba018414f81dd0e06336c09390f502f61604545898903b626020f2c759078a07ba092c0e30066153c0e381a1027e432c7c3802300720aa401484570a3e04943ee82b9020605bc14f8703024e05ec4dc8d12824b115c28f85f10dba1aac3af87650ed6119c8388124838f1bd4233824e81c700cc0e384570052005428f85f10dce038c4e589970d622692071c02908ae147c2f886e70d9200544e580e3130e01ec245857f1225038e07185b91f79038e01484570a3e00544e5842b05dd00ce0e0819b0066179c0f5830b0a960812019c02908ae066c82685f10dce26ac019899d0d62275a019c1e503361da418580e3034207240dd864509a6195c1c3907b00461f747bf803305a107960cd89ab061600a422b904d0be21b9c36486dd0d56079418b807b063e0cc44ce8ec506490cc60cd876903660ca62b9807e864b2b1c55486b115dd0c7e5428a73151241c453b43179242246449b907112790c2e00a89c8860307ac345907b21aa213a154c5e702ae152415485e702ae15247ce85830096444a0e8c321045613dc36281d085e3178c17f81e905be088a176c57310510aa60f58582835715fc3ac40e387d6093c18e846720063884154824701c606aa174c54f027e432c7c3802319a21f740818a3b02a90b9e2ec8e3885b70dc465b429d89a60a742a590d8857307240dd8f870fba33440aa884e853b199c0d94299808e2a9214bcaf30019066e0cd8579116506ce269831d15e6400c0e48cd10cfa0de43ee417d8a9605f40f581c91445066e0cd81b2850700543b18065132d097e2a584d10eaa433a0d5c381012d066e2cf8015033615e42b688b500fe06ac5f88739052e068a0d5c56d00fe115c01483c906aa09dc2f886e70d9212dc01484570be21b9430a80150af222d41e485790b3e06ac17681a30b4a0a0a0cdc45700520f2400a85790aee15b445a88bd1a2a1224458819b0916152c268817d03d6406412f90730682213a0cdc3c908ae15e445e8e950dce1b2425b86dd19a6167c0cd82e91ca9))))) (q (q (q (ReplayFast.packedGroup 6 0x334c0d74007803a007c0e18093000e003c0068af30082010c54e80f713ad010e576804300fe15b44d5404380523a5436f86a1153a25ec4ce8d0f061213fc2658191046a273a020c007003a007c0e1800d15e6003c576809304ee00a408c84d3051203dc79f83090632008c2f881030dbe1b9436e80550d421b0435580650082010c4d540658bde267a021caed04ee00a402089a71ed2161c169829f03ba143c2df83ff13210106687899912da41c44c9400f808226ac020804308c228a400e801f000e01c454e81c3001a00a40498289001e0c2454b8abd0a3e290469b85f1090a1b7c03286a11dea2ad2038c04100861184514801d003e001c54e80291d2a1b7466986df0d42070c006811909a60a246f18f3f06120c64011810300e20ffc20183df019204b410080de80e3070c00680931522161c7b3833b090a0192007c5e30386046426982891bc63cfc1158319001e173c0118cf5018207d40b040658232134c6fc8f3f0c9d010600e801f038600342eb80290082010c2308a29003a007c04981c3002a0194184828909fe132c087899d12f617c418886e50d82273c03f8235066e162c6218efd0a210196014899d046225ea020c043145200a42eb85f10dca1a4c36f86a10082118400e801f000e2a7404981c30232134c1448de31e7e0c2418c80231a1e040c0328aa1146a19ac555406d89a63cfc00740658bc602ec0fa8bb68083010c51480410052174c2f886e70dba334c0e389c08083019400e801f0126174c0218a29005217c43738041133225dc35889bc808300a42f886dd19a6404c4ca83e1008215b45264065803a007c0e18de30a6e0a2418480930ba6010c51480650be21b7c3508d0f153e28bc24589cc80cb007400f81c31bc614dc0218a290b0e0b1c7b48ae920c9010e00e801f03860a5c003401f803e005416a401f802a001c00f89c9008601947738015134a04dc4e585db0bce07ac4ba838d06ae041c2c0829f05a617e437b86e11ed5019607b8015139627244e289a512ea00544cb83e10081010e003801f072e0074003801f08be2fbc0db81e7002a26944ba89c90aa203dc10789cb00e2061c08a829f05a627142278f68803f00544ba89bb134a2724021846100ca007c4e583551539007e2ed801e80cb112c2a8806d138a0cdc1a48cb4808700544dd8975134a001c1e480431396178c03981eb176e0e0c014806480e7005402189cb12ea26ec1e4801d000e01344d2806d044e019652e89b0808700544d289bb002a174c4ba801f891634da003c087003a0b3c021801f003a001c07b862d0eae024c3b287690a7e2a7404984d3051201541848f4d0ebe3bcc3ad40638f6e173a003c0430ed20074049876503860c741278b0b1c0e0a2428084430b96170c00382d31ed203dc3b54007800e0a8415181ff016e09340754043803a0b3c021801f003a070c0064043803a007c04984671fda1c343ab824f0ec209dc3b48f6b0eb60f2437386c902fe2bfa00fc0150ec5007600a801d021a007c22e810b00c620941e88211001a04440ac81d700861d9c27f803901c5018e086801f0216007415a845d00520054158806501ee075c031818b007204ac14189751362272c064845500ed018e03a810b08ba026400280630521019600e801f021a042c22e806500e6019400e810d003e042c22e800500ea0a4415880da80c708440314065803a007c08682b108ba075c08f8211019d007e00f90bb003a03dc00f8065002a20941548827103e2064227801d07aa0434014882d03123a547e081a90dba1214852881c80cb070400fc01d003e0434014806501ee153c1548039027e09dc04881a1039204cc5768fad0be2134c4f78dbb0dbe38a42b283091a1a1a842c080ff0c7e267c66a8a65091e2642032c015116a25d4032857f130d019600a89a5089e175c00e801f021a00a40f089c50be21b7435581ad132e3b1424286da803f068c00e80f7023e097c00f806500fe15b406e401f803a043408f801f0fc62bb40148f4d0dba1aac12f813b026a15e44d5897b136e41c44e74135915222c44579071116d007e00f81a28267117c42e8cd10471007e08f810d0052007412f8123003e04d4099813b917a15e44eb413395da3d3436e86ab026626ac06e89cf00ca26dc838897a82673d3436f86b50af215b403f84d300ca195c458837b07c611bc24788ae8247117c127411f802a27242bc88b48083175c2278f6b0dba1aac37286c100520cdc7b48587084a0104289410d803a03dc39c81ab0ed600543b1871f0052007408f81230ed2153c0928ad91f6e16046a1810d05a6431a091c5790e71047e00a87630e3e110c127817882233e740858aa517ee0c84115902f03da147434740e3a30202d2021c10b0451005e04280170086098a06dc21103ae018a039c18b2232047c095406380e6042c22e863b0432018c011868f05ea13fc10384f8819f01d4039845d019e44b488c818b0c75033e03180230eaa0c64063c20709fd027e22c80ce81232ae46f28189013e0bea027c3091a39007e2f182d104f60b7c4a8813b003e0a8c26981030122013c0fd8dba81430f1c136406589a60152019c4d300b20e1484e401d8066007440c4033806600744b940338066028433880da806700cc05080c700ca036e00e83291151031e01980a1003a00a401c808d0552) (ReplayFast.packedGroup 6 0xa3c0e781bf0596000433e8c5709ea0c740f8804102da4322020c00108860b14013802901fa3a5439386dd0ae2334c2bf80411e2212146b080d28083129448f805f17ae245a01bc041000e00dc139828f00020272020c007001200dc2308273051e073c0df800119a2315c20780730206337201bc007001200dc139828f004e0b2c000804100861b5c14f82d322ee1cdc394872d0c5e1caa021c4631ffe063414d82670f490106000827303720a3a01bc27301520a3a00fc09707ad002600382cb0011007600a887f111e22640f988748013005400380011016002401382c510fe2264425887500520b5c22480d30ae6123c44a803700a6221a004c00f000e009c0048001058a2d8407282cb003a06b481d8314803b005443f888f0f7a22644258893091605fc22682d705cd003e00382cb000e0054000880b0af2225a004c001002a1cba003c01d059e010400f801d002a003c03a8007104a00240218549000e01d40078041003a0054412801f0012043a021c10b08ba134403c804309f10026085845d09a2179c04f8f3f022206f43f98523001205dc8c64041802a003c03a8007104a007c2688819003a207c02085a11f3a055c2a4882d037a07341378133103620746578e0f201e3bdc34f914b10521acc1be88208083003c07b8007103e206400f882b009e2074223882d0082038c00a8075000e2094268801d09f20c245fb81cd1aba176c2f38755045601c4331810310420a8c2478ef505a60822020c00700ea20ac00f881f009e15dc40d8081002a2094268801d1e7e017400a8007104a007c268801d103220ac027881d088e20b42bb881b1e7e179c0208b7b1ad6021c1bd808d03c62082046c00f00ea123c69280c906590176268831904563fbc035864f19ea01a40ae8022809f00540078075000e2094268801d08be087479e8acd0266206c010818315a5007e00a800f00ea001c412801f08ba042c108822103ae18ec05a8098803f00a400780f7003e003c0038819103e017440e8447104e177419b8015104a00744168081009e206c1868d1d1a3e09b2027c819066e177440e84471f82121476286af0d823d3c41480cb009e1c1a040c0750312003a00fc00700ea017440e88271032207c19b8015104a007441585550a7e007c6ae8309010220b42f180770142206a040c53f088e00aa02ec00f00ea001c22f8189098605d45ed402b8b0e0f8419b85dd1a1e09b4352869f079a1a4c3608cd30d560ddc0ed8e550a66109200fc50109f2073410a400f803a0b3c00e800b000e003c015881f1046023400f881d00ba179c2d081570a92134441683090916176c0c088c71a39017600f8007011a206440f871f104e01740908007103e2064046801f104e024402ec81d10460204416401f801e00ac00e801f1f3a055c26881bd039a037200fc00f003a0174003801f01231c7c0f88364803f003c00e801f00bb06f48b4800c803f001c0078823103e20b424588270bba206419b808d0e3e007400f8acd10360f1455b86ed0d8e0b4c356842701ea2fa200fc01d001e007c003871f00ba3e1c37a87dd001a0734011810300e70244295405d801e001c01588231032209c29b801d00e6003427b84f3039a206c1e2801f0e3e024404d805d105a023441183490076124468a409b81ae040c093870301bd01ce416808d0e3e2bcc18e81cd146e035c3ee8241105201cc5a4849080e7162466a402b803a003c015827d037a001c03981ed02a602c44154073805600740078d5d000e1552021c09b016900ae00e800b001e010c26885e700ea001c00e80db01d6208c40c802b01e2206c1eb8073021a114440e410d8a46041c05a40f18bce134479f8115154a0d942f38703021a03c43f981670261045618c8023020602ec05a402b800e00ac087c81b0aee20aa015c007001e010c2f380eb01b6134403a801d00562fdc27c85830eaa1c0c038810d8206096a015c82b1032023429b802b06122a9405883090a3214a4256849119660d4c6748b4681d7118406dc04300ea001c41580db01c715dc40d40dd86360f9206dc00f003a007c0038a61063a104c3ee8241016315b44144043803a002c00e8007001e01d4021846103e202c469e8d6b1549033e19b913281331fcc27f409182362392043c249075901de18c832100c9010e00f855500863e1c01187dd02aa040c0b2852a80eb001c38f404d8b9213540264073801e08dc00e800700e60734006407380460c9c08187f3154901c66ae8023039a098a032c02303e22eda026c5e920f62f7c0114043839a0c8c552404189ae06f427f401f8b923cf4668400f800e00544124007803a002c00e800701f60074003800f005200544d2801f06c2261c4ba844f0ec6099474a86df0dba1a8466986ab201e265c22f82d913623f54838858104e2271200fc015000e269400e800f12ea113c2eb8763005207841b189c50b0203dc19b89cb1d2a1b94360851303ba0c4a007c01d000e03ec014801d002a26944dd800f130e007c02082cf0fb1010600a89a50bae00a422685f10dce1b245228a46803f175c22685f10dce1b242458ab712e9003e00a8007134a175c01489bb089a17c436e86ab0ec6007400789cb0bc6168402889c512ea0cdc1d989b1003e265c762807f090a402c267401f809a089a007c5d7089a17c437386c90dba)) (q (ReplayFast.packedGroup 6 0x1072015c00b061214dc000816b094605d405182f90055028e00583090a6e00047318375005704ac221802a8143018c04981c3000e13fc0058e070a6e00042e285eb0312002c1848a27094624ac22183c1073e11ec04fc94f010e251404680cf1291018e00381c31c0e13fc00584611452024c6c282cf0abe0f740008953129e021c046894b066e0f24656402b92a6253c043894512aa00ac04640118022018c6fd804080c70044167855f0126166411e8db2802307fc0e184ff06320c247038f3f0a6e0b3c2af809300020e7c005823d00222b842b3809f00c602842fe8953129e021c0218945011a0cdc13683c91296062426240639b7e05a40b98177098a018a050cdbf05661824495817500c71184031409f85c641ec7ba4011859e157c0498599038613fc00580930632027c02680110c1612a411940118b8a18040b78010813f070c16382cf0abe024c04f8b4f0c0d027e27f83191e7e027c17281732121027e27f809f0456107204fc2a1083902761c2841a8137001c41e40998002015204bc007106102460038944811f001c4a6408d800e251a043c0870113001c4a04087800e00044184083839600c203cc3870fba388203bc5a9047643d2032cf71071201942db8f7100ee11e403c808302ae13440258fef1a8e0e2c2c890508107019404185af0d7238a2041c077028a01e403b806100ca16bc2ce8e531fba020c0a183a8810709140df85308103001c40a407980ca13ec35c85ae80ef01e403b8f111c5101e67b884d3071501de23b8475016601942d786b9048a06c427c82f7009601dc039816b0112099c168884f02c603647144077848a0004133407385020b0a036c7170e2a1c6c0c0871280d701942db85af0d7213e427d8eaf009601b424e806a80db11dc4d4406b848a11f413381bb0c9d0196030806b09a636ec6f180651d5e0bdc1ec8caf07d63c440a2806d051601cc61d804c80eb10646614073a1d601c672985b080db173c67b80c321f901ae1c58fe9127501966dd8eaf093a0f62031c12f008501860308d9900c636ec2548eae80c701842a782ff004e178c40a406187160bdc18284f90a9e017e003802710290176165826680ab001c390404f8082001c02782c9059e3012027c4d9166e15341668814809b001c2f540038712000a021c0070ea50106003841c806f001c4a7403385923942014c19903b20004789401f889a3e3a00ec2c9070a020c019401785120c6404984d300da015200ac6df0dba1ad466980a2801f20bc42240098bae3e4a003c00f001217a40038273205a005412984d1155e41cc0af8e0b0082012400f801700450056004800704e6003c81680291c2e09540f680d5051e1c0c109400f8012001c0078015054a00c200ac007001217a45c480070012003c00a8001059a07dc00a85e904e600041f48e9d01d234d4026401584e6000414781bf039e0134312400f8012001c000801500520b3415382a504aa067c70582cb1016099c6a485530866023a004c0090bce0074268800704e6003c7ce8157009606fc33182cb000224a472480f305f20ed403180c5059a1c0c0b481770426021423284c31ffe2efc384401d8012001c00a80010e5e179c139803701ca131c00e81ed06d1007600a800700020024007872f01ca009c16680c9003a03541819061000a0b2c0ea40378012001c00a80010e5e09cc05e8015000e00040048273051e1cbc3818213020e19da007c009000e00dc007801784e601aa007c0070012179c0078017006e09cc06a8d01051a01060008aa4806f001c1398009002e2f8400781ed09a2179c49480bb119a007c1668001053203b200fc2cd1565005e0038027002e001c1398009017a005c00485e7001e001c139828f09a20b140df82cb0e06084c0318cdd16d20c0c27c8e93003e23f200bc00f002e0024003827309a2179c83b85cf051e073c0df8cd10596119402e801f1562018c0b481770985007e139828f039e0b1416684d10596179c27b822d006e0c0c04b4017800e003c139828f001213442f385cf083212b40e781bf19a23ffc23190770e060b34165805d003e2ac406080c50f36005c5d7401f84e60a3c0e782c5059a134416585e709ee08b401b8303003e0e9a01bc273051e173c20c81cf059a0b2c0428fea8053005400380010e5d002600382cd0052001c146800700620022014c00700120b2c139828f006e0104021805f037e073c09980010fe603d401481d3023a00042f881010dbe1b7435086ab009e15fc4288869151e218a02fc273051e00045ec87f30aaa040c55840438012001c139828f037e073c020800103e2052400382730012009c01b80410086017c14781bf039e04cc00082cb0886047401485f1032e1b7c36e86a10d560404027857f10a221a4431833720e21b5c770886501ea198c030829e809f013c400405f84e60a3c0e781bf059600040f880d109ee01dc55885c501bd010e01b80410012001c139828f037e073c09982cb058a00042aa8043133623f2021c009000e09cc02080010aaa0a3c0df81cf0eaa2ac403285c50dae037a020c037000e09cc004828f039e06fc165804116c6010c5ec805d800e0004316802901fa3a5439386df0afe1a84027c7ff1006403c402404380020b14316802901fa3a5436e8cd30e621cd482987228083119400382730012) (ReplayFast.packedGroup 6 0x3e940f484d300da00a40248073006613dc1e9884f0c9603bc79890f300a602dc7048203025e05a403240739bca0202014c027211e3e9402f8593211e134c2a78de51ab644e40298029109e0e7c2d1817300c901b600d846080c700bc1e940539ab6337c89c404f80fa003200fc5930051004e013805c8017002c01380450116001c04284e5019a009c012809900260244691808d083a013c16780370af60cdc01683b300da0172009c4e5019a115c0138007083a15ec1878063005a02341d8805d1dea1a9c3738fa1006e1684045400b803e01cc04880890a8a018c046800700e6022420e8069003e024402284530aea027c2be857b1d2a00b436f86a100260174029800b003222fa039c007029d018e2a28306803f001c01282cd000e009404c8d2300d210742ac8045011a0284226848b15d23a542c086e70d9201cc4a0807b005a039c00f806300b9007e2268e950dce1b24245807b0dba1aac57480d304ba174c4b2801f20e234dc199858c80e7113474a86e70d921b7435586df0d6a2ba424580d304ba174c1ef83eb0436108402e83bd1afe29740398e248143001c216408b8aea027a042c0270a72150c01b85a1013d01de0138044807f009c01f4075804a023a039c0ab0dc5007e2eb801e80e3001c419406f800e2112036c019067d01ae00388368013151c0044069800e064a02ec0071291016e00388428023070c008800c805300a46f14045800e252a01fd16d0efd00e624d803912ba010201cc05b008a04e401c803f07b500e6471803880b7126c4b388d50c1501160b4849b069a182201fc49b03fa3f042cc403b9c0e003201cc0f7083900be85384fa8037006c020402d800e250a00dc04509a6006c1ea8fc1005a00bc00082651ab6153c86b9139063219940bb803902e20a14168856300e500be016801b07aa24ac133801b09a609bc11e84be805b006c1ea85b5005a00bc1d5838504a2158c26984ff06320c845dc80391f8205dc0b8807300620b42017c01b09a600b427f8e0707aa2ee401c83a301960a12016c01b15b20f545dc803909ee1c1c1248d768037006c00681c9039e020200dc01b005a153c034401b805a006c2a78096803700fc016803b097212ec006802f2132006c1a484f7015e01bc0bb82eb02a101362a782cb010100ee016803b0b4e0114262403b805a153c01790990036134c87a8dfb0b6a01746cc803b01c20e2448d84ff047e3504143804d0b9d00ee269802f21ea37ec02e8d99213200b42a78e6d00360d24842805b09ee066411f83d30076193c03a847d20ae17aa02dc03f09a642147d18f1102da43d427f802d005e42646fd805d1b32153c736806b135e030c02d406b89a613fc87a8e6d034a016e14f805a80bb05bc77784ff1d5e0bdc7888326807f00fc022c189013100fe01684c9098612742d38dfb21ea134c070838909fe08fc68582c51f4900b601784d31bc6426400d802d0ad63a4c7b782bb007e173c879804c807f3344707402f807e0114017802d89a6378c27c806b195e3bbc016804b82de022a022c54f010100fe000805c805f37ec2d48de309a615ac11d82671dee37ec26985a91bc615ac11d8ceb1ca616ac000801b09a613e46c28de300960c247b78593005e1b2c2218007013204cc686894512aa253c04680ff0ba60cdc4068948805f001c5108942803700fc00d8dfb0b56190404c401b805e011401f801b09a60e247578fa51ee201dc27f403f805e006c01f80451fb20e22022c145216900fe84c8007005e006c2698dfb014a0a2c01f85a71bc613e47079087009619342508d8f0c620424671403f80363cb4040402f869e00e41ad801b807e00046b5834f00020b1400d803f0396134c0af83fd213e0b9403584f7005e003c1308830807f00bc26984ff09f6191c2d380e1210a290a017c45d013100a603890f4803742bc84c4019858a0b240408019058a0b1c0178385010a2794014801b1fba0112017c02f00da006416382c5007e006c1b78de1083a0b747eb406d858e00fc00c82c5003601141f582e0805f006416382c5007e006c0178393008b3d646bb83ac807f00fc7cd8124807f0b1c00c81bb044a153c3aa801903920a04092814700890066163801913ca00fc1ca90d70b96170c26b822503f2051c0228f9a803300640368085828a18aa036c019083a0b740a28fd6808b05dc161403f858a020200cc019070a011425482c700320e140229151044a398c01f85e7083900fe11281a7034a3c1c01f4045858a00ba01fd15102ee05d42538f2f0b9d006616482bb057a11fc6cd84810b8a0fac1fb804507560eb41ea816b0612131c1958019007e02842c08175095228a42308bbf025201b2022c2c705920af423f8d9b09020fdc1a183f907d60b143099183010a0a1400c804507aa05ac050817508c2056c0948756814312042e48af51d71026604c8042803b0074294401587c6005204fc00712a5018e07c8af4804315d404782cb0af215d445a8001017d006e010801b03b100ae0038945000220d2008c1c30022378c02040118022134c02040118386381c00880cb0081004604981c30022092c0038ccf09fe082c318809303860044003806309fe002c1848e070a6e0b3c2af8001014200ac20e8017031245e426284430782027a015c0930386092c667820b09fe0c64703802b002e))) (q (q (ReplayFast.packedGroup 5 0x3bd41d8805c8043000c00f80090022009c0108fe707be02040228091013e00dc80184530cba0c2476d402189a600846d98035005e13e40a09066806b0084004800309a6007c00880270a6e02040228091013e00dc01984531d3e1b7c2bb86a1005a00741358f5c8043002400f80210a1a28a401a85370be21b7c350801d8006002401380450122027c044808d0792403c6888a5d005a0c2400e805c806b007c01083490012118400180270122027c01b8089011a14f401a402189a60044013801f0006087c01080331eba007c00480110efe0afc0138003008a3ebc04f8089179634da019c1c9009d0086269814b0aaa018a00fc011003e01042cb8dfb038a13440138007010214d404991010a96072417e8da7017206640a64013804e001c03a400b8592009c004800b011e004c003841d004212a40534021800e004c167841d09a6003484e838700be02544274013859e00240058027011e00240098007083a009c022809100ba027c22980330a6e0082019c02700ba36ec05c8309006e3bd47a1808880430f8c229802700860204269854b011200dc2bb83c90baa34c40168a5d1cea1b7c54d808d01921a840c28ef50612016400c8d97109d007e004800b0065004e0048007001610740138003011d002600482cf0042004c00f4021800e15e401388a480270044003841d0b26128c30240098072004401380070102024402e8043083a00941f1808f11da006c269808d013e022457682370bae00242a381890dba08c4355830900322cc4093803701ea411a008c5e300260b3c0128027011e004404040138026009c01080490036068a024c0270042178c1a5894c8043004c2f18027009200841ea804b004a02640c5892a8097009c4a640218042027a024c0130bc6009c00d809f01020044023c579114900d6223901e803f009c04f40138056007c0098577004e00b200fc00b0bc61074013801f0067009c04740138016009c04785e300261074013801f8006027a009c021004e177c01980350dbe1a842f1841d003e004c1848ef500b900d632e8036802701dc2f1841d003e0e442ac800b0066009c2f085d1022e17c436f86a10d6a02342008d0f006a004c52e8ccd07860bca00fc5c30b8a2bd42fe8df88007164c00182ad0006013400f40338bc228a200cc0c71b75003e2de8581000e00cc00d8027012e1fec41f883b0afe150422b883319aa350c8368019001d00ce013806e80530104001c029004e423c7d28033063a000c847804b00c100ce0148027211e3e940f484d31ab613fc1e980471fba0e2415585c500a100a626980270052356c04040298b261bf42c98027211e) (ReplayFast.packedGroup 4 0x5e2e985f10dbe1a8400b8047013d005e00b800b05120c2477a802a801b0004043800d003b115c022400d8012003c00f801d0019007e00f800f000602b426980190002021c022806900560f2474a80151a2a1b74005848b19a638441f8808c803f003c004801f053a026200fc009001e134c01d801d8386063a00cc001010e151c04f800f007a000429b8057010e150400480370027134c77b859100ce4142004c0810003003c0438001004e020c0208031002601a42e98009005611542f886dd19a60b141d285811ca243d2004c02700d2000402a8013001e00c40df81cf0106334416283ef105e044c000805501ca0b140138069006206fc02080830012427c27b8079082206d4005844313d201aa009c0410002003c04385370a8e002402d400f801e053c0078025059e0652008c02d000201c2007c08f0002026a005c05d000e000441c40098106001c000833d001d0016020800b0026001c001c0270102134c01980210012000c0058027002208dc00f80450122010c04f803708a614f432e86df0dce1a843648005005e0c2400c8089003a0f2401f84b7004605ec6cb402f8dbe1a842298003004e027c77a85771a1e017401683b1011900160138009008a02442298003013e007c01b865d0dbe1a8429e800b0376400c0028309003a)) (q (ReplayFast.packedGroup 2 0x121422d8105087d0016004800f000603ec2a780190002021c002800d00fe37946dd830900262a34269801b000a01144a28955114a0054118857f0016251c04e8942801b156420e4003883a0004001809f0aee0042001c00d0012003c00181230131000e007800300d2003c00c80090002021c00b84550055) (q (ReplayFast.packedGroup 1 0x107400780030036000400480fb000a00a4022854f01321bd414b8f870032021c6dd884f0612004c6708a8d0dca1b9c34986c9006e0044665807b161a) (ReplayFast.packedGroup 0 0x38001001e021c001801b003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30337 : (runProg 6 (evenMask 217) (s30337,get4 s30337 0) p30337).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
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
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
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
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h46 h54 h60 h64 h79 h94 h96 h100 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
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
  have u27 := (R u60 (R u32 (R u28 Z1401 28) 32) 60)
  have u26 := (R u60 (R u32 (R u28 Z1407 28) 32) 60)
  have u20 := (R u60 (R u32 (R u28 Z1412 28) 32) 60)
  have u12 := (R u60 (R u32 (R u28 Z1413 28) 32) 60)
  have u30 := (R u94 Z1500 94)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s30337 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5062 u20 20),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1006,(R Z5496 u27 27),Z1006,Z1006⟩,⟨(R (R Z2159 u46 46) u58 58),Z7311,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3256⟩,⟨⟨Z292,(R Z5161 u20 20),Z292,Z292⟩,⟨(R u121 Z1279 121),Z5740,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7771,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3619⟩,⟨⟨(R u79 Z520 79),Z5267,(R u79 Z520 79),(R u79 Z520 79)⟩,⟨(R u65 Z1701 65),Z6750,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z2612 u118 118) u122 122),(R (R Z4255 u26 26) u27 27)⟩,⟨⟨(R u32 Z778 32),(R Z5364 u26 26),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1902,Z6935,Z1902,Z1902⟩,Z2825,(R (R Z4839 u12 12) u100 100)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5080 u20 20) u26 26),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1067,(R Z5657 u100 100),Z1067,Z1067⟩,⟨Z2210,Z7459,Z2210,Z2210⟩,Z3355⟩,⟨⟨(R u7 Z338 7),(R Z5189 u20 20),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1389 u92 92),Z5773,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u79 Z2434 79),Z7799,(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3708⟩,⟨⟨Z585,Z5289,Z585,Z585⟩,⟨Z1757,Z6834,Z1757,Z1757⟩,Z2652,(R (R (R Z4753 u12 12) u20 20) u27 27)⟩,⟨⟨(R u65 Z851 65),(R Z5382 u26 26),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1954,Z6989,Z1954,Z1954⟩,Z2888,(R Z4872 u12 12)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5098 u20 20) u27 27),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1108,(R Z5679 u100 100),Z1108,Z1108⟩,⟨Z2241,Z7535,Z2241,Z2241⟩,Z3428⟩,⟨⟨(R u65 Z428 65),(R (R Z5210 u27 27) u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1487,Z5803,Z1487,Z1487⟩,⟨(R (R Z2501 u110 110) u128 128),Z7844,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3757⟩,⟨⟨(R u79 Z637 79),(R (R (R Z5315 u26 26) u27 27) u100 100),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1805,Z6874,Z1805,Z1805⟩,(R u60 Z2674 60),(R Z4774 u12 12)⟩,⟨⟨Z902,(R Z5400 u26 26),Z902,Z902⟩,⟨Z2030,Z7073,Z2030,Z2030⟩,(R u57 Z2947 57),(R Z4925 u100 100)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z5138 u20 20),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1198,(R Z5704 u100 100),Z1198,Z1198⟩,⟨(R (R Z2289 u100 100) u124 124),Z7669,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3501⟩,⟨⟨Z480,(R Z5247 u100 100),Z480,Z480⟩,⟨(R u79 Z1595 79),Z5851,(R u79 Z1595 79),(R u79 Z1595 79)⟩,(R u121 Z2551 121),Z3860⟩,⟨⟨(R u94 Z695 94),(R Z5334 u26 26),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨Z1829,Z6895,Z1829,Z1829⟩,Z2757,(R (R Z4792 u12 12) u26 26)⟩,⟨⟨(R Z940 u20 20),(R Z5426 u27 27),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u57 Z2086 57),Z7227,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z3056 121),(R Z4951 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5066 u20 20),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1015,(R Z5503 u27 27),Z1015,Z1015⟩,⟨Z2171,Z7362,Z2171,Z2171⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R Z5168 u20 20),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u94 Z1320 94),Z5751,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2404,Z7777,Z2404,Z2404⟩,Z3645⟩,⟨⟨(R u79 Z526 79),Z5271,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1712,Z6785,Z1712,Z1712⟩,Z2623,(R (R Z4733 u12 12) u20 20)⟩,⟨⟨(R u79 Z791 79),(R Z5368 u26 26),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R (R Z1919 u69 69) u103 103),Z6942,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,Z2836,(R (R Z4844 u12 12) u100 100)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5084 u20 20) u26 26),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1075 u69 69) u87 87),(R Z5663 u100 100),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨Z2216,Z7470,Z2216,Z2216⟩,Z3375⟩,⟨⟨(R u7 Z342 7),(R (R Z5196 u26 26) u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1393,Z5780,Z1393,Z1393⟩,⟨(R u79 Z2443 79),Z7812,(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3715⟩,⟨⟨Z594,Z5294,Z594,Z594⟩,⟨(R Z1761 u100 100),Z6851,(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2659,(R (R Z4758 u12 12) u20 20)⟩,⟨⟨Z859,(R Z5386 u26 26),Z859,Z859⟩,⟨(R Z1973 u118 118),Z7007,(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z2911,(R Z4882 u12 12)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5105 u20 20),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u94 Z1119 94),(R Z5686 u100 100),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u60 Z2245 60),Z7562,(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3452⟩,⟨⟨Z440,(R Z5214 u27 27),Z440,Z440⟩,⟨(R u126 (R u94 Z1536 94) 126),Z5810,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,(R (R Z2506 u110 110) u128 128),Z3762⟩,⟨⟨(R Z650 u69 69),(R (R Z5319 u26 26) u27 27),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),Z6879,(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,Z2693,(R Z4778 u12 12)⟩,⟨⟨Z906,(R Z5405 u26 26),Z906,Z906⟩,⟨Z2047,Z7137,Z2047,Z2047⟩,(R u121 Z2961 121),Z4934⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),(R Z5143 u20 20),(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨(R (R Z1231 u72 72) u87 87),Z5712,(R (R Z1231 u72 72) u87 87),(R (R Z1231 u72 72) u87 87)⟩,⟨(R (R Z2294 u100 100) u124 124),Z7697,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,Z3517⟩,⟨⟨Z486,(R Z5251 u100 100),Z486,Z486⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5857,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,Z2570,Z3864⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R Z5339 u26 26),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨Z1833,Z6899,Z1833,Z1833⟩,(R (R Z2769 u118 118) u125 125),(R (R Z4796 u12 12) u26 26)⟩,⟨⟨Z947,(R (R Z5453 u27 27) u100 100),Z947,Z947⟩,⟨(R u121 Z2112 121),Z7289,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z3060 121),(R Z4965 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5070 u20 20),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1021 u92 92),Z5538,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R Z2186 u122 122),Z7394,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3323⟩,⟨⟨(R u7 Z305 7),(R Z5175 u20 20),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1378,Z5756,Z1378,Z1378⟩,⟨Z2415,Z7783,Z2415,Z2415⟩,Z3653⟩,⟨⟨Z535,Z5277,Z535,Z535⟩,⟨Z1727,Z6794,Z1727,Z1727⟩,Z2637,(R (R Z4739 u12 12) u100 100)⟩,⟨⟨(R u1 Z814 1),(R Z5373 u26 26),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1924,Z6955,Z1924,Z1924⟩,Z2852,(R Z4856 u12 12)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5090 u20 20) u27 27) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1082,(R Z5668 u100 100),Z1082,Z1082⟩,⟨Z2223,Z7486,Z2223,Z2223⟩,Z3386⟩,⟨⟨(R u1 Z389 1),(R Z5200 u26 26),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5791,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2463,Z7825,Z2463,Z2463⟩,Z3722⟩,⟨⟨(R Z598 u92 92),Z5300,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1765,Z6856,Z1765,Z1765⟩,Z2663,(R (R Z4763 u12 12) u20 20)⟩,⟨⟨(R Z887 u20 20),(R Z5391 u26 26),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u7 Z1984 7),Z7032,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R Z2926 u118 118) u128 128),(R Z4889 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5127 u20 20) u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5693 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2253,Z7603,Z2253,Z2253⟩,Z3470⟩,⟨⟨(R Z462 u12 12),(R Z5219 u27 27),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R u94 Z1547 94) u96 96),Z5820,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,(R u121 Z2535 121),Z3823⟩,⟨⟨Z663,(R (R Z5323 u26 26) u27 27),Z663,Z663⟩,⟨Z1821,Z6886,Z1821,Z1821⟩,(R (R Z2713 u100 100) u124 124),(R Z4783 u12 12)⟩,⟨⟨Z911,(R Z5411 u26 26),Z911,Z911⟩,⟨Z2053,Z7168,Z2053,Z2053⟩,Z3018,(R Z4941 u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5149 u20 20),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1253 57),Z5720,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7705,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3546⟩,⟨⟨Z491,(R Z5255 u100 100),Z491,Z491⟩,⟨(R u1 Z1663 1),Z6713,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2589,Z3880⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R (R Z5355 u26 26) u100 100),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1837,Z6906,Z1837,Z1837⟩,(R u62 (R u54 Z2780 54) 62),(R (R Z4807 u12 12) u27 27)⟩,⟨⟨(R (R Z966 u67 67) u87 87),(R Z5467 u27 27),(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,⟨(R u121 Z2121 121),Z7296,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R u60 (R Z3092 u58 58) 60) u64 64),Z5020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5076 u20 20) u26 26) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1044,Z5573,Z1044,Z1044⟩,⟨Z2194,Z7440,Z2194,Z2194⟩,Z3341⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R Z5182 u20 20),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1385,Z5761,Z1385,Z1385⟩,⟨Z2428,Z7791,Z2428,Z2428⟩,Z3668⟩,⟨⟨Z577,Z5282,Z577,Z577⟩,⟨Z1744,Z6803,Z1744,Z1744⟩,Z2645,(R Z4745 u12 12)⟩,⟨⟨(R u65 Z843 65),(R Z5377 u26 26),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u54 Z1934 54),Z6978,(R u54 Z1934 54),(R u54 Z1934 54)⟩,(R (R Z2874 u87 87) u103 103),(R Z4864 u12 12)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5094 u20 20) u27 27),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u54 Z1095 54),(R Z5673 u100 100),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z2237,Z7510,Z2237,Z2237⟩,Z3422⟩,⟨⟨(R u65 Z418 65),(R Z5204 u26 26),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u94 Z1476 94),Z5797,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2485,Z7837,Z2485,Z2485⟩,Z3739⟩,⟨⟨(R u79 Z626 79),Z5306,(R u79 Z626 79),(R u79 Z626 79)⟩,⟨Z1787,Z6864,Z1787,Z1787⟩,(R u60 Z2668 60),(R (R Z4768 u12 12) u26 26)⟩,⟨⟨Z892,(R Z5396 u26 26),Z892,Z892⟩,⟨(R u7 Z1993 7),Z7059,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2939 57),(R Z4904 u20 20)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z5133 u20 20) u100 100),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u7 Z1146 7),(R Z5698 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2269,Z7641,Z2269,Z2269⟩,Z3491⟩,⟨⟨Z473,Z5225,Z473,Z473⟩,⟨(R u32 Z1562 32),Z5836,(R u32 Z1562 32),(R u32 Z1562 32)⟩,(R u121 Z2544 121),Z3830⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5329 u26 26),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1825,Z6890,Z1825,Z1825⟩,Z2719,(R (R Z4788 u12 12) u26 26)⟩,⟨⟨Z915,(R (R Z5419 u27 27) u100 100),Z915,Z915⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),Z7179,(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,(R u57 Z3029 57),(R Z4946 u26 26)⟩⟩,⟨⟨⟨Z268,(R Z5154 u20 20),Z268,Z268⟩,⟨(R u121 Z1271 121),Z5733,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2339,Z7723,Z2339,Z2339⟩,Z3595⟩,⟨⟨(R (R Z515 u12 12) u15 15),Z5261,(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,⟨(R u65 Z1694 65),Z6719,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R Z2607 u118 118) u122 122),Z3885⟩,⟨⟨(R u79 Z754 79),(R (R Z5359 u26 26) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1843,Z6924,Z1843,Z1843⟩,(R u62 (R u54 Z2787 54) 62),(R (R Z4812 u12 12) u27 27)⟩,⟨⟨Z999,(R Z5480 u27 27),Z999,Z999⟩,⟨(R u121 Z2128 121),Z7303,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R Z3233 u61 61) u64 64),(R (R Z5057 u20 20) u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5063 u20 20),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1008,(R Z5498 u27 27),Z1008,Z1008⟩,⟨(R (R Z2162 u46 46) u58 58),Z7328,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3257⟩,⟨⟨Z293,(R Z5162 u20 20),Z293,Z293⟩,⟨(R u121 Z1280 121),Z5742,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2347 u125 125),Z7772,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3620⟩,⟨⟨Z522,Z5268,Z522,Z522⟩,⟨(R u65 Z1703 65),Z6764,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2613,(R Z4285 u26 26)⟩,⟨⟨(R (R Z780 u12 12) u15 15),(R Z5365 u26 26),(R (R Z780 u12 12) u15 15),(R (R Z780 u12 12) u15 15)⟩,⟨Z1903,Z6937,Z1903,Z1903⟩,Z2826,(R (R Z4840 u12 12) u100 100)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5081 u20 20) u26 26),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R Z1070 u69 69) u87 87),(R Z5658 u100 100),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z2212,Z7461,Z2212,Z2212⟩,Z3357⟩,⟨⟨(R u7 Z339 7),(R Z5191 u20 20),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1390 u92 92),Z5774,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u79 Z2437 79),Z7801,(R u79 Z2437 79),(R u79 Z2437 79)⟩,Z3710⟩,⟨⟨Z587,Z5291,Z587,Z587⟩,⟨Z1758,Z6835,Z1758,Z1758⟩,Z2655,(R (R Z4754 u12 12) u20 20)⟩,⟨⟨(R u65 Z853 65),(R Z5383 u26 26),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1957,Z6990,Z1957,Z1957⟩,(R u54 Z2894 54),(R Z4875 u12 12)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5099 u20 20) u27 27),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u94 Z1110 94),(R Z5680 u100 100),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2242,Z7548,Z2242,Z2242⟩,Z3430⟩,⟨⟨(R u65 Z430 65),(R Z5211 u27 27),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1499 u125 125),Z5804,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2503 u110 110) u128 128),Z7846,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3758⟩,⟨⟨(R u79 Z638 79),(R (R Z5316 u26 26) u27 27),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),Z6875,(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,(R u60 Z2677 60),(R Z4775 u12 12)⟩,⟨⟨Z903,(R Z5402 u26 26),Z903,Z903⟩,⟨Z2038,Z7074,Z2038,Z2038⟩,(R u121 Z2955 121),Z4926⟩⟩,⟨⟨⟨Z181,(R Z5139 u20 20),Z181,Z181⟩,⟨(R Z1205 u20 20),Z5708,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2291 u124 124),Z7682,(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3503⟩,⟨⟨Z481,(R Z5248 u100 100),Z481,Z481⟩,⟨(R u79 Z1598 79),Z5853,(R u79 Z1598 79),(R u79 Z1598 79)⟩,Z2556,Z3861⟩,⟨⟨(R Z700 u110 110),(R Z5335 u26 26),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1830,Z6896,Z1830,Z1830⟩,Z2761,(R (R Z4793 u12 12) u26 26)⟩,⟨⟨(R (R Z941 u20 20) u27 27),(R (R Z5444 u27 27) u100 100),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨(R u57 Z2089 57),Z7261,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z3057 121),(R Z4952 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5067 u20 20),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1017 u92 92),(R Z5507 u27 27),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2177,Z7366,Z2177,Z2177⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R Z5169 u20 20),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1322,Z5753,Z1322,Z1322⟩,⟨Z2407,Z7778,Z2407,Z2407⟩,Z3647⟩,⟨⟨Z529,Z5272,Z529,Z529⟩,⟨Z1714,Z6786,Z1714,Z1714⟩,Z2632,(R Z4734 u12 12)⟩,⟨⟨Z797,(R Z5369 u26 26),Z797,Z797⟩,⟨(R (R Z1920 u69 69) u103 103),Z6947,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,Z2838,(R (R Z4846 u12 12) u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5085 u20 20) u26 26),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1076,(R Z5665 u100 100),Z1076,Z1076⟩,⟨Z2217,Z7479,Z2217,Z2217⟩,Z3382⟩,⟨⟨(R u7 Z343 7),(R Z5197 u26 26),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1447,Z5782,Z1447,Z1447⟩,⟨(R u79 Z2446 79),Z7813,(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3716⟩,⟨⟨(R Z595 u92 92),Z5297,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R Z1762 u100 100),Z6852,(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2660,(R (R Z4759 u12 12) u20 20)⟩,⟨⟨Z864,(R Z5387 u26 26),Z864,Z864⟩,⟨(R (R Z1974 u110 110) u118 118),Z7018,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z2914,(R Z4883 u12 12)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5109 u20 20),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1125 u118 118),(R Z5687 u100 100),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2247,Z7563,Z2247,Z2247⟩,Z3454⟩,⟨⟨Z447,(R Z5216 u27 27),Z447,Z447⟩,⟨(R u126 (R u94 Z1544 94) 126),Z5815,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,Z2507,Z3763⟩,⟨⟨Z653,(R (R Z5320 u26 26) u27 27),Z653,Z653⟩,⟨(R (R Z1817 u67 67) u103 103),Z6881,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,Z2696,(R Z4779 u12 12)⟩,⟨⟨Z908,(R Z5407 u26 26),Z908,Z908⟩,⟨Z2048,Z7141,Z2048,Z2048⟩,(R u121 Z2962 121),(R (R Z4937 u26 26) u27 27)⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u100 100),(R Z5145 u20 20),(R (R Z191 u67 67) u100 100),(R (R Z191 u67 67) u100 100)⟩,⟨(R (R (R Z1232 u72 72) u87 87) u96 96),Z5713,(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,⟨Z2295,Z7698,Z2295,Z2295⟩,Z3519⟩,⟨⟨Z487,(R Z5252 u100 100),Z487,Z487⟩,⟨(R u32 Z1614 32),Z5859,(R u32 Z1614 32),(R u32 Z1614 32)⟩,Z2576,Z3866⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R (R Z5352 u26 26) u100 100),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨Z1834,Z6900,Z1834,Z1834⟩,(R (R Z2770 u118 118) u125 125),(R (R Z4798 u12 12) u26 26)⟩,⟨⟨Z952,(R Z5461 u27 27),Z952,Z952⟩,⟨(R u121 Z2115 121),Z7290,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R Z3069 u124 124),(R Z4996 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5072 u20 20),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1022 u92 92),Z5545,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7399,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3326⟩,⟨⟨(R u7 Z306 7),(R Z5178 u20 20),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1379,Z5757,Z1379,Z1379⟩,⟨(R Z2423 u15 15),Z7787,(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3656⟩,⟨⟨(R u79 Z538 79),Z5279,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1729,Z6795,Z1729,Z1729⟩,Z2638,(R Z4741 u12 12)⟩,⟨⟨(R u1 Z817 1),(R Z5374 u26 26),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1925,Z6956,Z1925,Z1925⟩,Z2853,(R Z4859 u12 12)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5091 u20 20) u27 27),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u54 Z1083 54),(R Z5669 u100 100),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z2224,Z7507,Z2224,Z2224⟩,Z3388⟩,⟨⟨(R u1 Z392 1),(R Z5201 u26 26),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5793,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7827,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3733⟩,⟨⟨Z599,Z5302,Z599,Z599⟩,⟨Z1767,Z6858,Z1767,Z1767⟩,Z2664,(R (R Z4764 u12 12) u20 20)⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R Z5392 u26 26),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u7 Z1986 7),Z7033,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R Z2927 u118 118),(R Z4891 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5128 u20 20) u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5694 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u60 Z2254 60),Z7627,(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3471⟩,⟨⟨Z467,(R Z5221 u27 27),Z467,Z467⟩,⟨Z1553,Z5823,Z1553,Z1553⟩,(R u121 Z2538 121),Z3824⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5324 u26 26) u27 27),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1822,Z6887,Z1822,Z1822⟩,(R (R Z2716 u100 100) u124 124),(R (R (R Z4784 u12 12) u26 26) u27 27)⟩,⟨⟨Z912,(R Z5412 u26 26),Z912,Z912⟩,⟨Z2055,Z7169,Z2055,Z2055⟩,(R u60 (R u57 Z3019 57) 60),(R Z4942 u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5150 u20 20),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1265 121),Z5722,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7707,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3589⟩,⟨⟨Z492,Z5258,Z492,Z492⟩,⟨(R u1 Z1666 1),Z6715,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2590,Z3881⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R (R Z5356 u26 26) u100 100),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1838,Z6913,Z1838,Z1838⟩,(R u62 (R u54 Z2781 54) 62),(R (R Z4808 u12 12) u27 27)⟩,⟨⟨(R (R Z968 u67 67) u87 87),(R Z5470 u27 27),(R (R Z968 u67 67) u87 87),(R (R Z968 u67 67) u87 87)⟩,⟨(R u121 Z2123 121),Z7298,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3211,Z5042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5077 u20 20) u26 26),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1046,Z5574,Z1046,Z1046⟩,⟨Z2196,Z7453,Z2196,Z2196⟩,Z3351⟩,⟨⟨(R u7 Z335 7),(R Z5184 u20 20),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1386,Z5767,Z1386,Z1386⟩,⟨Z2430,Z7792,Z2430,Z2430⟩,Z3689⟩,⟨⟨Z579,Z5284,Z579,Z579⟩,⟨Z1746,Z6818,Z1746,Z1746⟩,Z2646,(R Z4750 u12 12)⟩,⟨⟨(R u65 Z845 65),(R Z5378 u26 26),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u54 Z1936 54),Z6980,(R u54 Z1936 54),(R u54 Z1936 54)⟩,(R (R Z2876 u87 87) u103 103),(R Z4868 u12 12)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5095 u20 20) u27 27),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1103,(R Z5674 u100 100),Z1103,Z1103⟩,⟨Z2238,Z7518,Z2238,Z2238⟩,Z3424⟩,⟨⟨(R u65 Z421 65),(R Z5205 u26 26),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u94 Z1478 94),Z5799,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2487,Z7838,Z2487,Z2487⟩,Z3750⟩,⟨⟨(R u79 Z629 79),Z5307,(R u79 Z629 79),(R u79 Z629 79)⟩,⟨Z1788,Z6865,Z1788,Z1788⟩,Z2669,(R (R Z4769 u12 12) u27 27)⟩,⟨⟨Z894,(R Z5397 u26 26),Z894,Z894⟩,⟨(R u7 Z1995 7),Z7060,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z2940 57),(R (R Z4905 u20 20) u26 26)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5134 u20 20) u100 100),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1148 7),(R Z5699 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2272,Z7652,Z2272,Z2272⟩,Z3495⟩,⟨⟨Z476,Z5229,Z476,Z476⟩,⟨(R (R Z1579 u15 15) u27 27),Z5838,(R (R Z1579 u15 15) u27 27),(R (R Z1579 u15 15) u27 27)⟩,(R u121 Z2547 121),Z3854⟩,⟨⟨(R u94 Z684 94),(R Z5330 u26 26),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨Z1826,Z6892,Z1826,Z1826⟩,(R u54 Z2723 54),(R (R Z4789 u12 12) u26 26)⟩,⟨⟨Z916,(R Z5421 u27 27),Z916,Z916⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),Z7203,(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,(R u57 Z3030 57),(R Z4947 u26 26)⟩⟩,⟨⟨⟨Z269,(R Z5156 u20 20),Z269,Z269⟩,⟨(R u121 Z1274 121),Z5734,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7727,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3611⟩,⟨⟨(R (R Z517 u12 12) u27 27),Z5262,(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨(R u65 Z1695 65),Z6720,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2608 u118 118) u122 122),(R (R Z3985 u12 12) u26 26)⟩,⟨⟨Z758,(R (R Z5360 u26 26) u100 100),Z758,Z758⟩,⟨Z1871,Z6925,Z1871,Z1871⟩,(R u62 (R u54 Z2789 54) 62),(R Z4815 u12 12)⟩,⟨⟨Z1000,(R Z5493 u27 27),Z1000,Z1000⟩,⟨Z2131,Z7305,Z2131,Z2131⟩,(R (R Z3234 u61 61) u64 64),(R (R Z5058 u20 20) u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5064 u20 20),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1009,(R Z5499 u27 27),Z1009,Z1009⟩,⟨Z2164,Z7339,Z2164,Z2164⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R Z5164 u20 20),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1282,Z5744,Z1282,Z1282⟩,⟨Z2401,Z7774,Z2401,Z2401⟩,Z3635⟩,⟨⟨Z523,Z5269,Z523,Z523⟩,⟨(R u65 Z1704 65),Z6765,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2619,(R Z4287 u26 26)⟩,⟨⟨(R u79 Z785 79),(R Z5366 u26 26),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1905,Z6938,Z1905,Z1905⟩,Z2827,(R (R Z4842 u12 12) u100 100)⟩⟩,⟨⟨⟨Z35,(R (R Z5082 u20 20) u26 26),Z35,Z35⟩,⟨(R (R Z1072 u69 69) u87 87),(R Z5659 u100 100),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z2213,Z7463,Z2213,Z2213⟩,Z3372⟩,⟨⟨(R u7 Z340 7),(R (R Z5193 u26 26) u27 27),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1391 u92 92),Z5775,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2439,Z7808,Z2439,Z2439⟩,Z3712⟩,⟨⟨Z590,Z5292,Z590,Z590⟩,⟨(R Z1759 u100 100),Z6848,(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2657,(R (R (R Z4756 u12 12) u20 20) u100 100)⟩,⟨⟨(R u65 Z854 65),(R Z5384 u26 26),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1963,Z7001,Z1963,Z1963⟩,(R Z2903 u64 64),(R Z4876 u12 12)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5101 u20 20) u27 27),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u94 Z1113 94),(R Z5681 u100 100),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z2243,Z7557,Z2243,Z2243⟩,Z3443⟩,⟨⟨(R u65 Z431 65),(R Z5212 u27 27),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z5807,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R (R Z2504 u110 110) u128 128),Z7849,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3759⟩,⟨⟨(R u79 Z641 79),(R (R Z5317 u26 26) u27 27),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),Z6876,(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,(R u60 Z2680 60),(R Z4776 u12 12)⟩,⟨⟨Z904,(R Z5403 u26 26),Z904,Z904⟩,⟨Z2041,Z7075,Z2041,Z2041⟩,(R u121 Z2956 121),Z4927⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u72 72),(R Z5140 u20 20),(R (R Z188 u67 67) u72 72),(R (R Z188 u67 67) u72 72)⟩,⟨Z1221,Z5709,Z1221,Z1221⟩,⟨(R (R Z2292 u100 100) u124 124),Z7683,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3505⟩,⟨⟨Z482,(R Z5249 u100 100),Z482,Z482⟩,⟨(R (R Z1601 u87 87) u96 96),Z5854,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,Z2560,Z3862⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R Z5336 u26 26),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1831,Z6897,Z1831,Z1831⟩,(R (R Z2766 u118 118) u125 125),(R (R Z4794 u12 12) u26 26)⟩,⟨⟨(R (R Z942 u20 20) u27 27),(R (R Z5447 u27 27) u100 100),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨(R u57 Z2095 57),Z7263,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z3058 121),(R Z4956 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5068 u20 20),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1018 u92 92),(R Z5526 u100 100),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R (R Z2183 u110 110) u122 122),Z7368,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,(R Z3263 u125 125)⟩,⟨⟨(R Z298 u69 69),(R Z5171 u20 20),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u94 Z1331 94),Z5754,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2412,Z7779,Z2412,Z2412⟩,Z3649⟩,⟨⟨(R u79 Z531 79),Z5273,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1723,Z6788,Z1723,Z1723⟩,Z2634,(R (R Z4735 u12 12) u26 26)⟩,⟨⟨(R (R Z810 u72 72) u96 96),(R Z5370 u26 26),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨(R (R Z1921 u69 69) u103 103),Z6948,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,Z2848,(R Z4852 u12 12)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5087 u20 20) u26 26),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1077,(R Z5666 u100 100),Z1077,Z1077⟩,⟨Z2220,Z7483,Z2220,Z2220⟩,Z3384⟩,⟨⟨(R u7 Z344 7),(R Z5198 u26 26),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1461,Z5783,Z1461,Z1461⟩,⟨(R Z2448 u103 103),Z7823,(R Z2448 u103 103),(R Z2448 u103 103)⟩,Z3719⟩,⟨⟨(R Z596 u92 92),Z5298,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1763,Z6853,Z1763,Z1763⟩,Z2661,(R (R Z4761 u12 12) u20 20)⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R Z5389 u26 26),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R (R Z1975 u110 110) u118 118),Z7027,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z2923,(R Z4886 u12 12)⟩⟩,⟨⟨⟨Z87,(R Z5111 u20 20),Z87,Z87⟩,⟨(R u7 Z1132 7),(R Z5689 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u60 Z2248 60),Z7584,(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3456⟩,⟨⟨Z458,(R Z5217 u27 27),Z458,Z458⟩,⟨(R u126 (R u94 Z1545 94) 126),Z5817,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,(R u57 Z2509 57),Z3776⟩,⟨⟨Z654,(R (R Z5321 u26 26) u27 27),Z654,Z654⟩,⟨Z1819,Z6884,Z1819,Z1819⟩,Z2699,(R Z4780 u12 12)⟩,⟨⟨Z909,(R Z5408 u26 26),Z909,Z909⟩,⟨Z2049,Z7143,Z2049,Z2049⟩,(R u121 Z2963 121),(R Z4938 u26 26)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u72 72) u100 100),(R Z5147 u20 20),(R (R (R Z192 u67 67) u72 72) u100 100),(R (R (R Z192 u67 67) u72 72) u100 100)⟩,⟨(R (R (R Z1233 u72 72) u87 87) u96 96),Z5714,(R (R (R Z1233 u72 72) u87 87) u96 96),(R (R (R Z1233 u72 72) u87 87) u96 96)⟩,⟨Z2310,Z7701,Z2310,Z2310⟩,Z3521⟩,⟨⟨Z488,(R Z5253 u100 100),Z488,Z488⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5863,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,(R u54 Z2579 54),Z3868⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R (R Z5353 u26 26) u100 100),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1835,Z6903,Z1835,Z1835⟩,(R u62 (R u54 Z2774 54) 62),(R (R Z4799 u12 12) u27 27)⟩,⟨⟨Z958,(R Z5464 u27 27),Z958,Z958⟩,⟨(R u121 Z2117 121),Z7293,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u60 (R u28 Z3080 28) 60),Z5006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5073 u20 20) u26 26) u27 27),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,Z5553,Z1023,Z1023⟩,⟨(R (R Z2188 u110 110) u122 122),Z7419,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3335⟩,⟨⟨(R u7 Z309 7),(R Z5179 u20 20),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1381,Z5758,Z1381,Z1381⟩,⟨(R Z2425 u15 15),Z7788,(R Z2425 u15 15),(R Z2425 u15 15)⟩,Z3658⟩,⟨⟨Z574,Z5280,Z574,Z574⟩,⟨Z1735,Z6799,Z1735,Z1735⟩,Z2640,(R Z4742 u12 12)⟩,⟨⟨(R u1 Z823 1),(R Z5375 u26 26),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1928,Z6957,Z1928,Z1928⟩,Z2856,(R Z4861 u12 12)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5092 u20 20) u27 27),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1088,(R Z5671 u100 100),Z1088,Z1088⟩,⟨Z2230,Z7508,Z2230,Z2230⟩,Z3413⟩,⟨⟨(R u1 Z398 1),(R Z5202 u26 26),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5795,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7828,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3735⟩,⟨⟨Z609,Z5303,Z609,Z609⟩,⟨Z1771,Z6859,Z1771,Z1771⟩,Z2665,(R (R Z4765 u12 12) u20 20)⟩,⟨⟨(R (R Z890 u20 20) u26 26),(R Z5393 u26 26),(R (R Z890 u20 20) u26 26),(R (R Z890 u20 20) u26 26)⟩,⟨(R u7 Z1987 7),Z7034,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R Z2928 u118 118) u128 128),(R Z4893 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5129 u20 20) u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5695 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u60 Z2256 60),Z7628,(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3488⟩,⟨⟨Z469,(R Z5223 u100 100),Z469,Z469⟩,⟨(R u32 Z1555 32),Z5825,(R u32 Z1555 32),(R u32 Z1555 32)⟩,(R u121 Z2541 121),Z3825⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5326 u26 26) u27 27),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1823,Z6888,Z1823,Z1823⟩,(R (R Z2717 u100 100) u124 124),(R (R Z4785 u12 12) u26 26)⟩,⟨⟨Z913,(R Z5414 u26 26),Z913,Z913⟩,⟨Z2070,Z7170,Z2070,Z2070⟩,(R u60 (R u57 Z3020 57) 60),(R Z4944 u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5151 u20 20),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1268 121),Z5726,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2332,Z7713,Z2332,Z2332⟩,Z3591⟩,⟨⟨Z493,Z5259,Z493,Z493⟩,⟨(R u65 Z1689 65),Z6716,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2596,Z3882⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R (R Z5357 u26 26) u100 100),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1839,Z6918,Z1839,Z1839⟩,(R u62 (R u54 Z2783 54) 62),(R (R Z4809 u12 12) u27 27)⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R Z5472 u27 27),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u121 Z2125 121),Z7299,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3231,Z5044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5078 u20 20) u26 26),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1056,Z5576,Z1056,Z1056⟩,⟨Z2198,Z7454,Z2198,Z2198⟩,Z3352⟩,⟨⟨(R u7 Z336 7),(R Z5186 u20 20),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1387,Z5768,Z1387,Z1387⟩,⟨(R u79 Z2431 79),Z7794,(R u79 Z2431 79),(R u79 Z2431 79)⟩,Z3696⟩,⟨⟨Z581,Z5286,Z581,Z581⟩,⟨Z1755,Z6831,Z1755,Z1755⟩,Z2649,(R (R Z4751 u12 12) u20 20)⟩,⟨⟨(R u65 Z847 65),(R Z5379 u26 26),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u54 Z1940 54),Z6987,(R u54 Z1940 54),(R u54 Z1940 54)⟩,(R (R Z2877 u87 87) u103 103),(R Z4869 u12 12)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5096 u20 20) u27 27),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u94 Z1104 94),(R Z5676 u100 100),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z2239,Z7520,Z2239,Z2239⟩,Z3425⟩,⟨⟨(R u65 Z422 65),(R Z5207 u26 26),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u94 Z1481 94),Z5801,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2489,Z7839,Z2489,Z2489⟩,Z3754⟩,⟨⟨Z632,Z5311,Z632,Z632⟩,⟨Z1789,Z6866,Z1789,Z1789⟩,(R u60 Z2671 60),(R (R Z4772 u12 12) u100 100)⟩,⟨⟨Z897,(R Z5398 u26 26),Z897,Z897⟩,⟨(R u7 Z1996 7),Z7061,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2941 57),(R Z4915 u20 20)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5135 u20 20) u100 100),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1149 7),(R Z5701 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2275,Z7656,Z2275,Z2275⟩,Z3498⟩,⟨⟨Z477,Z5231,Z477,Z477⟩,⟨(R u79 Z1591 79),Z5839,(R u79 Z1591 79),(R u79 Z1591 79)⟩,(R u121 Z2548 121),Z3858⟩,⟨⟨(R u94 Z686 94),(R Z5332 u26 26),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨Z1827,Z6893,Z1827,Z1827⟩,(R u54 Z2729 54),(R (R Z4790 u12 12) u26 26)⟩,⟨⟨Z917,(R Z5424 u27 27),Z917,Z917⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),Z7204,(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,(R u57 Z3032 57),(R Z4948 u26 26)⟩⟩,⟨⟨⟨Z270,(R Z5158 u20 20),Z270,Z270⟩,⟨(R u121 Z1276 121),Z5738,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7730,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3613⟩,⟨⟨(R (R (R Z518 u12 12) u15 15) u27 27),Z5264,(R (R (R Z518 u12 12) u15 15) u27 27),(R (R (R Z518 u12 12) u15 15) u27 27)⟩,⟨(R u65 Z1698 65),Z6732,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2610 u122 122),(R Z4189 u26 26)⟩,⟨⟨(R u32 Z772 32),(R (R Z5362 u26 26) u100 100),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1879,Z6928,Z1879,Z1879⟩,(R u62 (R u54 Z2790 54) 62),(R Z4820 u12 12)⟩,⟨⟨Z1002,(R Z5494 u27 27),Z1002,Z1002⟩,⟨Z2136,Z7308,Z2136,Z2136⟩,Z3254,(R Z5059 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5065 u20 20),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1012,(R Z5502 u27 27),Z1012,Z1012⟩,⟨Z2166,Z7344,Z2166,Z2166⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R Z5166 u20 20),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u94 Z1319 94),Z5747,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2402,Z7775,Z2402,Z2402⟩,Z3642⟩,⟨⟨(R u79 Z525 79),Z5270,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1706,Z6770,Z1706,Z1706⟩,Z2620,(R Z4309 u26 26)⟩,⟨⟨(R u79 Z788 79),(R Z5367 u26 26),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1914,Z6939,Z1914,Z1914⟩,Z2830,(R (R Z4843 u12 12) u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5083 u20 20) u26 26),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1073 u69 69) u87 87),(R Z5660 u100 100),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨Z2214,Z7469,Z2214,Z2214⟩,Z3373⟩,⟨⟨(R u7 Z341 7),(R Z5194 u26 26),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1392 u92 92),Z5776,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u79 Z2440 79),Z7810,(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3713⟩,⟨⟨(R Z593 u92 92),Z5293,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R Z1760 u100 100),Z6849,(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2658,(R (R Z4757 u12 12) u20 20)⟩,⟨⟨(R u65 Z856 65),(R Z5385 u26 26),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1971 u110 110) u118 118),Z7005,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z2910,(R Z4877 u12 12)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5104 u20 20),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1114,(R Z5682 u100 100),Z1114,Z1114⟩,⟨Z2244,Z7561,Z2244,Z2244⟩,Z3451⟩,⟨⟨Z436,(R Z5213 u27 27),Z436,Z436⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5808,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R Z2505 u128 128),Z7850,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3760⟩,⟨⟨Z644,(R (R Z5318 u26 26) u27 27),Z644,Z644⟩,⟨(R (R Z1815 u67 67) u100 100),Z6878,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,(R u60 Z2683 60),(R Z4777 u12 12)⟩,⟨⟨Z905,(R Z5404 u26 26),Z905,Z905⟩,⟨Z2042,Z7078,Z2042,Z2042⟩,(R u121 Z2957 121),Z4931⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u100 100),(R Z5142 u20 20),(R (R (R Z189 u67 67) u72 72) u100 100),(R (R (R Z189 u67 67) u72 72) u100 100)⟩,⟨(R (R (R Z1229 u72 72) u87 87) u96 96),Z5711,(R (R (R Z1229 u72 72) u87 87) u96 96),(R (R (R Z1229 u72 72) u87 87) u96 96)⟩,⟨(R (R Z2293 u100 100) u124 124),Z7684,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,Z3506⟩,⟨⟨Z484,(R Z5250 u100 100),Z484,Z484⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5856,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,(R u54 Z2567 54),Z3863⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R Z5337 u26 26),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1832,Z6898,Z1832,Z1832⟩,(R (R Z2767 u118 118) u125 125),(R (R Z4795 u12 12) u26 26)⟩,⟨⟨Z945,(R (R Z5448 u27 27) u100 100),Z945,Z945⟩,⟨(R u57 Z2099 57),Z7287,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u121 Z3059 121),(R Z4960 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5069 u20 20),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1020 u92 92),Z5533,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R (R Z2185 u110 110) u122 122),Z7392,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3318⟩,⟨⟨(R u7 Z302 7),(R Z5172 u20 20),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1338 u92 92) u122 122),Z5755,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2413,Z7780,Z2413,Z2413⟩,Z3651⟩,⟨⟨(R u79 Z532 79),Z5274,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1726,Z6789,Z1726,Z1726⟩,Z2635,(R (R Z4736 u12 12) u27 27)⟩,⟨⟨Z811,(R Z5372 u26 26),Z811,Z811⟩,⟨(R (R Z1923 u69 69) u103 103),Z6954,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,Z2850,(R Z4853 u12 12)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5088 u20 20) u27 27),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1079,(R Z5667 u100 100),Z1079,Z1079⟩,⟨Z2221,Z7484,Z2221,Z2221⟩,Z3385⟩,⟨⟨Z387,(R Z5199 u26 26),Z387,Z387⟩,⟨(R (R Z1469 u30 30) u61 61),Z5790,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2454,Z7824,Z2454,Z2454⟩,Z3721⟩,⟨⟨(R Z597 u92 92),Z5299,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R Z1764 u100 100),Z6854,(R Z1764 u100 100),(R Z1764 u100 100)⟩,Z2662,(R (R Z4762 u12 12) u20 20)⟩,⟨⟨(R (R Z886 u20 20) u26 26),(R Z5390 u26 26),(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨(R (R Z1976 u110 110) u118 118),Z7031,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R (R Z2925 u118 118) u128 128),(R Z4888 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5112 u20 20),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5692 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u60 Z2250 60),Z7597,(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3458⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z5218 u27 27),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z5818,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,(R u57 Z2518 57),Z3789⟩,⟨⟨Z657,(R (R Z5322 u26 26) u27 27),Z657,Z657⟩,⟨Z1820,Z6885,Z1820,Z1820⟩,Z2705,(R Z4781 u12 12)⟩,⟨⟨Z910,(R Z5409 u26 26),Z910,Z910⟩,⟨Z2052,Z7167,Z2052,Z2052⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4940 u26 26) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5148 u20 20),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1235,Z5717,Z1235,Z1235⟩,⟨(R (R Z2316 u46 46) u61 61),Z7703,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3545⟩,⟨⟨Z489,(R Z5254 u100 100),Z489,Z489⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5867,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,(R Z2584 u58 58),Z3875⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R (R Z5354 u26 26) u100 100),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1836,Z6905,Z1836,Z1836⟩,(R u62 (R u54 Z2777 54) 62),(R (R (R Z4801 u12 12) u27 27) u100 100)⟩,⟨⟨(R (R Z964 u67 67) u87 87),(R Z5466 u27 27),(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩,⟨(R u121 Z2119 121),Z7294,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u60 (R u28 Z3091 28) 60),Z5015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5074 u20 20) u26 26),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1032,Z5572,Z1032,Z1032⟩,⟨Z2189,Z7423,Z2189,Z2189⟩,Z3337⟩,⟨⟨(R u7 Z316 7),(R Z5180 u20 20),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1384,Z5760,Z1384,Z1384⟩,⟨(R Z2426 u15 15),Z7789,(R Z2426 u15 15),(R Z2426 u15 15)⟩,Z3665⟩,⟨⟨Z576,Z5281,Z576,Z576⟩,⟨Z1743,Z6802,Z1743,Z1743⟩,Z2644,(R Z4744 u12 12)⟩,⟨⟨(R u65 Z840 65),(R Z5376 u26 26),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u54 Z1930 54),Z6967,(R u54 Z1930 54),(R u54 Z1930 54)⟩,Z2862,(R Z4862 u12 12)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5093 u20 20) u27 27),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u54 Z1089 54),(R Z5672 u100 100),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z2236,Z7509,Z2236,Z2236⟩,Z3415⟩,⟨⟨(R u65 Z415 65),(R Z5203 u26 26),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u94 Z1475 94),Z5796,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7830,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3737⟩,⟨⟨(R Z625 u15 15),Z5304,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1773,Z6861,Z1773,Z1773⟩,Z2666,(R (R Z4767 u12 12) u20 20)⟩,⟨⟨Z891,(R Z5394 u26 26),Z891,Z891⟩,⟨(R u7 Z1992 7),Z7053,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z2930 u118 118) u128 128),(R Z4895 u12 12)⟩⟩,⟨⟨⟨Z141,(R (R Z5132 u20 20) u100 100),Z141,Z141⟩,⟨(R u7 Z1145 7),(R Z5697 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u60 Z2259 60),Z7639,(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3489⟩,⟨⟨Z470,Z5224,Z470,Z470⟩,⟨(R u32 Z1557 32),Z5827,(R u32 Z1557 32),(R u32 Z1557 32)⟩,(R u121 Z2542 121),Z3829⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5328 u26 26) u100 100),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1824,Z6889,Z1824,Z1824⟩,(R (R Z2718 u100 100) u124 124),(R (R (R Z4787 u12 12) u26 26) u100 100)⟩,⟨⟨Z914,(R Z5416 u26 26),Z914,Z914⟩,⟨(R (R Z2077 u100 100) u103 103),Z7173,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,(R u60 (R u57 Z3021 57) 60),(R Z4945 u26 26)⟩⟩,⟨⟨⟨Z247,(R Z5153 u20 20),Z247,Z247⟩,⟨(R u121 Z1270 121),Z5729,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2336,Z7714,Z2336,Z2336⟩,Z3593⟩,⟨⟨(R (R (R Z514 u12 12) u15 15) u27 27),Z5260,(R (R (R Z514 u12 12) u15 15) u27 27),(R (R (R Z514 u12 12) u15 15) u27 27)⟩,⟨(R u65 Z1692 65),Z6717,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2602,Z3883⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R (R Z5358 u26 26) u100 100),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1842,Z6923,Z1842,Z1842⟩,(R u62 (R u54 Z2786 54) 62),(R (R Z4810 u12 12) u27 27)⟩,⟨⟨Z997,(R Z5476 u27 27),Z997,Z997⟩,⟨(R u121 Z2126 121),Z7300,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R Z3232 u61 61) u64 64),Z5046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5079 u20 20) u26 26),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1058,(R Z5655 u100 100),Z1058,Z1058⟩,⟨Z2207,Z7457,Z2207,Z2207⟩,Z3353⟩,⟨⟨(R u7 Z337 7),(R Z5187 u20 20),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1388 u92 92),Z5769,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2433,Z7798,Z2433,Z2433⟩,Z3707⟩,⟨⟨Z583,Z5288,Z583,Z583⟩,⟨Z1756,Z6832,Z1756,Z1756⟩,Z2651,(R (R (R Z4752 u12 12) u20 20) u26 26)⟩,⟨⟨(R u65 Z849 65),(R Z5381 u26 26),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1951,Z6988,Z1951,Z1951⟩,Z2878,(R Z4870 u12 12)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5097 u20 20) u27 27),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u94 Z1107 94),(R Z5677 u100 100),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2240,Z7531,Z2240,Z2240⟩,Z3427⟩,⟨⟨(R u65 Z424 65),(R Z5208 u27 27),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1484,Z5802,Z1484,Z1484⟩,⟨Z2498,Z7843,Z2498,Z2498⟩,Z3756⟩,⟨⟨Z635,(R (R Z5313 u26 26) u27 27),Z635,Z635⟩,⟨Z1791,Z6867,Z1791,Z1791⟩,Z2672,(R Z4773 u12 12)⟩,⟨⟨Z899,(R Z5399 u26 26),Z899,Z899⟩,⟨(R u7 Z1997 7),Z7064,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z2945 57),(R Z4921 u26 26)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z5137 u20 20) u100 100),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1182,(R Z5702 u100 100),Z1182,Z1182⟩,⟨Z2281,Z7658,Z2281,Z2281⟩,Z3500⟩,⟨⟨Z479,Z5232,Z479,Z479⟩,⟨Z1592,Z5842,Z1592,Z1592⟩,(R u121 Z2550 121),Z3859⟩,⟨⟨(R u94 Z692 94),(R Z5333 u26 26),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1828,Z6894,Z1828,Z1828⟩,Z2735,(R (R Z4791 u12 12) u26 26)⟩,⟨⟨(R (R Z938 u20 20) u27 27),(R Z5425 u27 27),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z2083,Z7225,Z2083,Z2083⟩,(R u121 Z3055 121),(R Z4949 u26 26)⟩⟩,⟨⟨⟨Z291,(R Z5159 u20 20),Z291,Z291⟩,⟨(R u121 Z1277 121),Z5739,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7769,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3618⟩,⟨⟨(R (R Z519 u15 15) u27 27),Z5265,(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨(R u65 Z1700 65),Z6733,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R Z2611 u118 118) u122 122),(R (R Z4253 u26 26) u27 27)⟩,⟨⟨(R u32 Z774 32),(R Z5363 u26 26),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1894,Z6934,Z1894,Z1894⟩,(R u62 (R u54 Z2792 54) 62),(R (R Z4838 u12 12) u100 100)⟩,⟨⟨Z1003,(R Z5495 u27 27),Z1003,Z1003⟩,⟨(R (R Z2157 u46 46) u58 58),Z7309,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3255,(R (R Z5061 u20 20) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30337 ok30337)
