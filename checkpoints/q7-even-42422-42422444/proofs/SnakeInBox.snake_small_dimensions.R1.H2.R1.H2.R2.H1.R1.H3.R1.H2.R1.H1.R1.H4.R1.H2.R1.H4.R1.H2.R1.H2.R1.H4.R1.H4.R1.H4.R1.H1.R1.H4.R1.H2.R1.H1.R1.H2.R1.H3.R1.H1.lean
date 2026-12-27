import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s39943 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244315) (lf 57349) (lf 57349)) (node (lf 1302685) (lf 125354526933016) (lf 1302685) (lf 1302685)) (node (lf 4362543153) (lf 136354877866086) (lf 4362543153) (lf 4362543153)) (node (lf 990912328639266970) (lf 114355115524152) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 614411) (lf 3260743) (lf 614411) (lf 614411)) (node (lf 90068884532267569981440010) (lf 119858310889516) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8486430125394151096454) (lf 1103509466953613406) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 57731273252903)) (node (node (lf 12013707411) (lf 3482023) (lf 12013707411) (lf 12013707411)) (node (lf 1369129474381414416) (lf 119858981978166) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1679437) (lf 792710503989641228) (lf 1679437) (lf 1679437)) (lf 15906726061)) (node (node (lf 84628054252196339615170568) (lf 15704580202) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 35737953558553) (lf 8412670170690432434248) (lf 35737953558553) (lf 35737953558553)) (node (lf 1728595) (lf 936831191771381782) (lf 1728595) (lf 1728595)) (lf 16712106216))) (node (node (node (lf 1204359) (lf 3326247) (lf 1204359) (lf 1204359)) (node (lf 2617548835) (lf 8486322014807327686684) (lf 2617548835) (lf 2617548835)) (node (lf 15235342531) (lf 1103496267310956556) (lf 15235342531) (lf 15235342531)) (node (lf 1576312102153994270) (lf 8781695121958818873412) (lf 1576312102153994270) (lf 1576312102153994270))) (node (node (lf 918828891648401540) (lf 3342673) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 26941055131685) (lf 7822284277342989189172) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729796874309) (lf 6494019600652427411464) (lf 57729796874309) (lf 57729796874309)) (lf 131407143526599)) (node (node (lf 99516071190675) (lf 3219847) (lf 99516071190675) (lf 99516071190675)) (node (lf 12148170915) (lf 9150485882748046737466) (lf 12148170915) (lf 12148170915)) (node (lf 130305886871693) (lf 675621313871790100) (lf 130305886871693) (lf 130305886871693)) (lf 16040911055)) (node (node (lf 87421711769747) (lf 8412490000317058220056) (lf 87421711769747) (lf 87421711769747)) (node (lf 105016045559979) (lf 136352864600136) (lf 105016045559979) (lf 105016045559979)) (node (lf 12544182333624451366932) (lf 93464394285092) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 135255903944894))) (node (node (node (lf 4630683653) (lf 3473717) (lf 4630683653) (lf 4630683653)) (node (lf 10773348923200854310916) (lf 8412670146501176623132) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125907571876035) (lf 16442392612) (lf 125907571876035) (lf 125907571876035)) (lf 6778806339)) (node (node (lf 1695889) (lf 3391835) (lf 1695889) (lf 1695889)) (node (lf 8707709976289488486540) (lf 9150539922645040398388) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128106595147913) (lf 936823495189987336) (lf 128106595147913) (lf 128106595147913)) (lf 66527500755017)) (node (node (lf 7822230220957885309074) (lf 864790093561856052) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 134153036538034) (lf 900825484362317888) (lf 134153036538034) (lf 134153036538034)) (node (lf 6376005711) (lf 855765298966937620) (lf 6376005711) (lf 6376005711)) (lf 2023603)) (node (node (lf 156132597514260) (lf 7822257240352062128152) (lf 156132597514260) (lf 156132597514260)) (node (lf 12953559213) (lf 14227783764) (lf 12953559213) (lf 12953559213)) (node (lf 103367511432038939215151126) (lf 936839987327336486) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3260681))) (node (node (node (lf 1630343) (lf 3522875) (lf 1630343) (lf 1630343)) (node (lf 8486322024707295297670) (lf 9150404810258172526636) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412634141899923931268) (lf 134705744511032) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 57731139018789)) (node (node (lf 1187981) (lf 3408231) (lf 1187981) (lf 1187981)) (node (lf 12819243183) (lf 864791189785149494) (lf 12819243183) (lf 12819243183)) (node (lf 99740291233317385855918090) (lf 8191020978444014092300) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 1630363545429098570)) (node (node (lf 711652314142883974) (lf 1116998269764829248) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 93696104730989123407757334) (lf 8634058116775067467840) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16040714439) (lf 6494019608349008805910) (lf 16040714439) (lf 16040714439)) (lf 2040055)) (node (node (lf 4228112411) (lf 112160387203096) (lf 4228112411) (lf 4228112411)) (node (lf 12953575611) (lf 15435874390) (lf 12953575611) (lf 12953575611)) (node (lf 12691900403601361141784) (lf 891809487940681776) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3178773)))) (node (node (node (node (lf 548869) (lf 3391773) (lf 548869) (lf 548869)) (node (lf 10537345169) (lf 9150620972045170425880) (lf 10537345169) (lf 10537345169)) (node (lf 12953559217) (lf 1103475376321282056) (lf 12953559217) (lf 12953559217)) (node (lf 14832853197) (lf 130849266401336) (lf 14832853197) (lf 14832853197))) (node (node (lf 81000833945388945089052676) (lf 3162443) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 129204227498147) (lf 126455380754476) (lf 129204227498147) (lf 129204227498147)) (node (lf 1646665) (lf 6272523563778688778248) (lf 1646665) (lf 1646665)) (lf 61029808136231)) (node (node (lf 14161207443) (lf 3473779) (lf 14161207443) (lf 14161207443)) (node (lf 12953460909) (lf 9150611981338590085174) (lf 12953460909) (lf 12953460909)) (node (lf 44535388872717) (lf 855760899175546892) (lf 44535388872717) (lf 44535388872717)) (lf 1067481769849749676)) (node (node (lf 10268893321) (lf 16644104312) (lf 10268893321) (lf 10268893321)) (node (lf 66524816023605) (lf 13422477384) (lf 66524816023605) (lf 66524816023605)) (node (lf 5839151171) (lf 747682204297248794) (lf 5839151171) (lf 5839151171)) (lf 1941725))) (node (node (node (lf 1597587) (lf 3260715) (lf 1597587) (lf 1597587)) (node (lf 6644097059) (lf 7379562406379015110684) (lf 6644097059) (lf 6644097059)) (node (lf 1613893) (lf 134700106973204) (lf 1613893) (lf 1613893)) (node (lf 14967070879) (lf 1044946171204403274) (lf 14967070879) (lf 14967070879))) (node (node (lf 385041) (lf 3473749) (lf 385041) (lf 385041)) (node (lf 1351106279510458404) (lf 105565196386356) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 57729259970569) (lf 936823494652919816) (lf 57729259970569) (lf 57729259970569)) (lf 135805726941351)) (node (node (lf 117110136283283) (lf 900803497418096664) (lf 117110136283283) (lf 117110136283283)) (node (lf 12282388627) (lf 8412670162993851039802) (lf 12282388627) (lf 12282388627)) (node (lf 130306155323533) (lf 747678907909849108) (lf 130306155323533) (lf 130306155323533)) (lf 974931)) (node (node (lf 120407060603027) (lf 7084360455804573614104) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015911211163) (lf 1117004865827684428) (lf 105015911211163) (lf 105015911211163)) (node (lf 121510330671253) (lf 1044931877552914468) (lf 121510330671253) (lf 121510330671253)) (lf 3195139))) (node (node (node (lf 13221568645) (lf 3408183) (lf 13221568645) (lf 13221568645)) (node (lf 10847144907794593103878) (lf 1116978477548617756) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 117111747322053) (lf 134701583368234) (lf 117111747322053) (lf 117111747322053)) (lf 15772459235)) (node (node (lf 1433759) (lf 3162463) (lf 1433759) (lf 1433759)) (node (lf 3288719403) (lf 8634058110177997701172) (lf 3288719403) (lf 3288719403)) (node (lf 128107132035209) (lf 5682263784414951669772) (lf 128107132035209) (lf 128107132035209)) (lf 1621361843598295112)) (node (node (lf 1237015) (lf 1116991672695062580) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 954868679890862144) (lf 1499191) (lf 1499191)) (node (lf 7449731147) (lf 7674755343157132083220) (lf 7449731147) (lf 7449731147)) (lf 1108019663920054450)) (node (node (lf 10537361557) (lf 9150422813661565763608) (lf 10537361557) (lf 10537361557)) (node (lf 12684992669) (lf 9150566961834990714964) (lf 12684992669) (lf 12684992669)) (node (lf 48934106603545) (lf 1071947978161717286) (lf 48934106603545) (lf 48934106603545)) (lf 3195149))) (node (node (node (lf 9740205138888510980100) (lf 3277119) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15637815433) (lf 105564659515436) (lf 15637815433) (lf 15637815433)) (node (lf 1630279) (lf 134703328460868) (lf 1630279) (lf 1630279)) (lf 1603338648727093284)) (node (node (lf 11879456905) (lf 3309929) (lf 11879456905) (lf 11879456905)) (node (lf 16040452267) (lf 9150449851752004452406) (lf 16040452267) (lf 16040452267)) (node (lf 129206509478091) (lf 6124994649384040972300) (lf 129206509478091) (lf 129206509478091)) (lf 131407546245323)) (node (node (lf 1253401) (lf 1117004866834595916) (lf 1253401) (lf 1253401)) (node (lf 135802505322663) (lf 9150611986836148224064) (lf 135802505322663) (lf 135802505322663)) (node (lf 12396576851988690042896) (lf 891795194289520662) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 2023607)) (node (node (lf 6375858207) (lf 8412670144302153367576) (lf 6375858207) (lf 6375858207)) (node (lf 105015911309487) (lf 16643981398) (lf 105015911309487) (lf 105015911309487)) (node (lf 1558297154224275530) (lf 891817184522125368) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3326229)))) (node (node (node (node (lf 286739) (lf 3195173) (lf 286739) (lf 286739)) (node (lf 1286289) (lf 6641602571436743295004) (lf 1286289) (lf 1286289)) (node (lf 5033730115) (lf 1103490769484300296) (lf 5033730115) (lf 5033730115)) (node (lf 1810589) (lf 7674737355146901635140) (lf 1810589) (lf 1810589))) (node (node (lf 95118293082253) (lf 3375437) (lf 95118293082253) (lf 95118293082253)) (node (lf 129205167055019) (lf 7822239241346715402292) (lf 129205167055019) (lf 129205167055019)) (node (lf 40136939708425) (lf 666607517547266056) (lf 40136939708425) (lf 40136939708425)) (lf 108203214782563847118569510)) (node (node (lf 1220629) (lf 3375481) (lf 1220629) (lf 1220629)) (node (lf 864788446912544912) (lf 136351656640566) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 114912724082885) (lf 1071933684510556172) (lf 114912724082885) (lf 114912724082885)) (lf 1648378493627121710)) (node (node (lf 50029859676187) (lf 702645110525100056) (lf 50029859676187) (lf 50029859676187)) (node (lf 11511308769138242404376) (lf 119860189937736) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 14295916691) (lf 84668301377562) (lf 14295916691) (lf 14295916691)) (lf 16577847519))) (node (node (node (lf 872488965) (lf 3178801) (lf 872488965) (lf 872488965)) (node (lf 1017911383730471075) (lf 105563585773596) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 55531042086981) (lf 134700241190934) (lf 55531042086981) (lf 55531042086981)) (lf 14967070879)) (node (node (lf 385031) (lf 3408215) (lf 385031) (lf 385031)) (node (lf 97318390292621) (lf 8412616116499787612212) (lf 97318390292621) (lf 97318390292621)) (node (lf 57730333745161) (lf 1071931485487300616) (lf 57730333745161) (lf 57730333745161)) (lf 9076870068535266394278)) (node (node (lf 117108257235077) (lf 85770967367708) (lf 117108257235077) (lf 117108257235077)) (node (lf 1482805) (lf 12482953274) (lf 1482805) (lf 1482805)) (node (lf 8117504253868195217548) (lf 792714902036152340) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 679987)) (node (node (lf 120409073868947) (lf 8412526029114077249560) (lf 120409073868947) (lf 120409073868947)) (node (lf 855787295844155546) (lf 126457528238156) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1098999269653250196) (lf 108857557303332) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3318163))) (node (node (node (lf 882786900221427845) (lf 3227961) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 11745419427) (lf 126454307012636) (lf 11745419427) (lf 11745419427)) (node (lf 117111478853765) (lf 1103490772168654896) (lf 117111478853765) (lf 117111478853765)) (lf 15504007363)) (node (node (lf 1187857) (lf 3342687) (lf 1187857) (lf 1187857)) (node (lf 3154468903) (lf 9150611980239078457396) (lf 3154468903) (lf 3154468903)) (node (lf 1044945627757707400) (lf 6493920523659648335884) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16712016103)) (node (node (lf 84022336846697872777953286) (lf 12214255627) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 31339772698647) (lf 116561118134336) (lf 31339772698647) (lf 31339772698647)) (node (lf 14027448523) (lf 693636809745448982) (lf 14027448523) (lf 14027448523)) (lf 2007221)) (node (node (lf 10537312397) (lf 8412580072309605793816) (lf 10537312397) (lf 10537312397)) (node (lf 35738356211743) (lf 9150621005030519259220) (lf 35738356211743) (lf 35738356211743)) (node (lf 66526426865737) (lf 792726996664057898) (lf 66526426865737) (lf 66526426865737)) (lf 3326221))) (node (node (node (lf 13490004101) (lf 3178821) (lf 13490004101) (lf 13490004101)) (node (lf 15570616456) (lf 109962706092076) (lf 15570616456) (lf 15570616456)) (node (lf 98531217785703672605851654) (lf 1103509465343000646) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 9003074085041039229124)) (node (node (lf 14027202705) (lf 3441003) (lf 14027202705) (lf 14027202705)) (node (lf 8781505959783715651750) (lf 112162400469046) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 129206509461699) (lf 76969572335628) (lf 129206509461699) (lf 129206509461699)) (lf 131407411765419)) (node (node (lf 31337759301641) (lf 1106006) (lf 31337759301641) (lf 31337759301641)) (node (lf 1107989974220161190) (lf 9150639008433912496192) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 114912858317001) (lf 1044917583901818902) (lf 114912858317001) (lf 114912858317001)) (lf 8121032793)) (node (node (lf 1826975) (lf 981868287690981400) (lf 1826975) (lf 1826975)) (node (lf 12819325087) (lf 9150639022727563657306) (lf 12819325087) (lf 12819325087)) (node (lf 122610379350219) (lf 107758045659192) (lf 122610379350219) (lf 122610379350219)) (lf 3277079)))) (node (node (node (node (lf 1106053) (lf 3211559) (lf 1106053) (lf 1106053)) (node (lf 1581209) (lf 6715425576528734748700) (lf 1581209) (lf 1581209)) (node (lf 14161584323) (lf 134699569938444) (lf 14161584323) (lf 14161584323)) (node (lf 1826911) (lf 936856480538820676) (lf 1826911) (lf 1826911))) (node (node (lf 112711552835717) (lf 3178833) (lf 112711552835717) (lf 112711552835717)) (node (lf 1053944579064430763) (lf 100067638165556) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 57730333745223) (lf 693629115311538184) (lf 57730333745223) (lf 57730333745223)) (lf 131407277777063)) (node (node (lf 46732801187861) (lf 3473785) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557187619) (lf 900822185827434554) (lf 3557187619) (lf 3557187619)) (node (lf 121509793849541) (lf 7453376395475658784780) (lf 121509793849541) (lf 121509793849541)) (lf 131407411994831)) (node (node (lf 85231410240267290920763402) (lf 6641602569237720039448) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 32439015923739) (lf 9150611991234194735176) (lf 32439015923739) (lf 32439015923739)) (node (lf 1744981) (lf 909811793030365210) (lf 1744981) (lf 1744981)) (lf 16510730462))) (node (node (node (lf 1409392645) (lf 3326257) (lf 1409392645) (lf 1409392645)) (node (lf 29140078338053) (lf 109961632350236) (lf 29140078338053) (lf 29140078338053)) (node (lf 97926681115941660810297348) (lf 134701985955876) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 14899970256)) (node (node (lf 81605370723245044590002182) (lf 3227993) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 130304007577741) (lf 9150503893848021368884) (lf 130304007577741) (lf 130304007577741)) (node (lf 128106595147973) (lf 8560172030501967134728) (lf 128106595147973) (lf 128106595147973)) (lf 9076870067985174806694)) (node (node (lf 117110136348821) (lf 11543830572) (lf 117110136348821) (lf 117110136348821)) (node (lf 1387139475112869908) (lf 126456320278586) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 8707854109071898083468) (lf 81369766494228) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2007251)) (node (node (lf 981886983818403986) (lf 819738700836945944) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12685107381) (lf 981901273039814740) (lf 12685107381) (lf 12685107381)) (node (lf 48934106488855) (lf 855775192826708006) (lf 48934106488855) (lf 48934106488855)) (lf 3383707))) (node (node (node (lf 581639) (lf 3391803) (lf 581639) (lf 581639)) (node (lf 15503581351) (lf 7822230229749414133804) (lf 15503581351) (lf 15503581351)) (node (lf 125907840311429) (lf 134703328297016) (lf 125907840311429) (lf 125907840311429)) (lf 8634112179769926238370)) (node (node (lf 3288473609) (lf 3424613) (lf 3288473609) (lf 3288473609)) (node (lf 7449468967) (lf 136351522422836) (lf 7449468967) (lf 7449468967)) (node (lf 50033081294923) (lf 7305577262904345001996) (lf 50033081294923) (lf 50033081294923)) (lf 16712016073)) (node (node (lf 84023517546408279781031942) (lf 1116994971229945914) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 93694038668630720082395158) (lf 1035933474257289280) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 13893198023) (lf 82467130474518) (lf 13893198023) (lf 13893198023)) (lf 8121147447)) (node (node (lf 103914386137229) (lf 900803494129762328) (lf 103914386137229) (lf 103914386137229)) (node (lf 11732412989545260630046) (lf 14630469718) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 12691900403601495457864) (lf 93464394399786) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 3260687))) (node (node (node (lf 7379382255801213173892) (lf 3342661) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 58826892337187) (lf 116559775957036) (lf 58826892337187) (lf 58826892337187)) (node (lf 127007083520195) (lf 1103509466014089296) (lf 127007083520195) (lf 127007083520195)) (lf 1099008067021611204)) (node (node (lf 1812127763) (lf 3244399) (lf 1812127763) (lf 1812127763)) (node (lf 11215908654132681342992) (lf 9150539923744552026166) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1053955576194228418) (lf 747674507715854348) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 1062978719843958954)) (node (node (lf 48929945329673) (lf 15301640203) (lf 48929945329673) (lf 48929945329673)) (node (lf 9076653868811560468630) (lf 112163608428616) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 114912724066449) (lf 8560172038198548529174) (lf 114912724066449) (lf 114912724066449)) (lf 13872496543862660726840)) (node (node (lf 12819095703) (lf 10201251864) (lf 12819095703) (lf 12819095703)) (node (lf 1581121) (lf 128658162139236) (lf 1581121) (lf 1581121)) (node (lf 122610245001371) (lf 1044943972181000248) (lf 122610245001371) (lf 122610245001371)) (lf 3490073))))) (node (node (node (node (node (lf 90117) (lf 3277083) (lf 90117) (lf 90117)) (node (lf 12953313433) (lf 9150611964845915668504) (lf 12953313433) (lf 12953313433)) (node (lf 106115691421873) (lf 136355146301546) (lf 106115691421873) (lf 106115691421873)) (node (lf 999919527894007962) (lf 1044949469739221048) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 1155085) (lf 3293511) (lf 1155085) (lf 1155085)) (node (lf 96218878664867) (lf 9150566939844758159404) (lf 96218878664867) (lf 96218878664867)) (node (lf 1035937878814244998) (lf 1103512766159634536) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 61029808365607)) (node (node (lf 14161191059) (lf 3359091) (lf 14161191059) (lf 14161191059)) (node (lf 11879702701) (lf 9150566945342316298294) (lf 11879702701) (lf 11879702701)) (node (lf 44535388921925) (lf 7305703363693911605260) (lf 44535388921925) (lf 44535388921925)) (lf 15906676941)) (node (node (lf 10330573028832560971784) (lf 15704342539) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 66524816023607) (lf 116561655005256) (lf 66524816023607) (lf 66524816023607)) (node (lf 5839167571) (lf 1044917583902081046) (lf 5839167571) (lf 5839167571)) (lf 2007277))) (node (node (node (lf 1335431) (lf 3162411) (lf 1335431) (lf 1335431)) (node (lf 2885984291) (lf 100066027552796) (lf 2885984291) (lf 2885984291)) (node (lf 14161633475) (lf 1103509461450686476) (lf 14161633475) (lf 14161633475)) (node (lf 12913148743045081579550) (lf 936857580050448454) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 918828892453732493) (lf 3375445) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 26941055131661) (lf 864790090273521716) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535120437257) (lf 882780298319167496) (lf 44535120437257) (lf 44535120437257)) (lf 131407143526567)) (node (node (lf 117108257235091) (lf 3416479) (lf 117108257235091) (lf 117108257235091)) (node (lf 12148170899) (lf 112162668904506) (lf 12148170899) (lf 12148170899)) (node (lf 121510062301381) (lf 7305604288900155785236) (lf 121510062301381) (lf 121510062301381)) (lf 16040911023)) (node (node (lf 102815008792731) (lf 94568200896536) (lf 102815008792731) (lf 102815008792731)) (node (lf 105016045559963) (lf 116561923440716) (lf 105016045559963) (lf 105016045559963)) (node (lf 1531270608053633044) (lf 1044928579017981988) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 991297))) (node (node (node (lf 4630814725) (lf 3506485) (lf 4630814725) (lf 4630814725)) (node (lf 10773348927598900822020) (lf 116558702215196) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 117111747289283) (lf 134705744511012) (lf 117111747289283) (lf 117111747289283)) (lf 6778806307)) (node (node (lf 1302663) (lf 3440987) (lf 1302663) (lf 1302663)) (node (lf 1062952877763674252) (lf 1035926877187522612) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 128107132035269) (lf 8560226073697495678984) (lf 128107132035269) (lf 128107132035269)) (lf 66527500738633)) (node (node (lf 7822230218758660702340) (lf 900818890580885556) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1098981675319574676) (lf 109964048269376) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 7449747535) (lf 7453367392674450538516) (lf 7449747535) (lf 7449747535)) (lf 1859795)) (node (node (lf 156132597514252) (lf 837753099346460696) (lf 156132597514252) (lf 156132597514252)) (node (lf 12953559197) (lf 1117009263874195540) (lf 12953559197) (lf 12953559197)) (node (lf 103367511405016791359471638) (lf 91265371144230) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3293449))) (node (node (node (lf 1122313) (lf 3162431) (lf 1122313) (lf 1122313)) (node (lf 11879637129) (lf 102266124582956) (lf 11879637129) (lf 11879637129)) (node (lf 8412670170696942895236) (lf 134706147213368) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1603338648727339076)) (node (node (lf 11879456909) (lf 3457383) (lf 11879456909) (lf 11879456909)) (node (lf 16040468655) (lf 8412580088802280210486) (lf 16040468655) (lf 16040468655)) (node (lf 99740291233317385788735498) (lf 8559955859918876213260) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1630363545429098538)) (node (node (lf 819738705199775878) (lf 13422878792) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105015642841255) (lf 119859653066816) (lf 105015642841255) (lf 105015642841255)) (node (lf 16040845519) (lf 765694403783507990) (lf 16040845519) (lf 16040845519)) (lf 16712130791)) (node (node (lf 6375596059) (lf 9150503878454858579992) (lf 6375596059) (lf 6375596059)) (node (lf 12953575607) (lf 1117019159478976598) (lf 12953575607) (lf 12953575607)) (node (lf 1794139) (lf 96762929283120) (lf 1794139) (lf 1794139)) (lf 3195157)))) (node (node (node (node (lf 155659) (lf 3440925) (lf 155659) (lf 155659)) (node (lf 12953297049) (lf 128653061865496) (lf 12953297049) (lf 12953297049)) (node (lf 106115624304816) (lf 1103478674856214536) (lf 106115624304816) (lf 106115624304816)) (node (lf 14832853149) (lf 1044957166320730168) (lf 14832853149) (lf 14832853149))) (node (node (lf 81000834017446539126980612) (lf 3195211) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129205167038635) (lf 128654404042796) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535120453701) (lf 6493884492663606050824) (lf 44535120453701) (lf 44535120453701)) (lf 65427854647335)) (node (node (lf 12013756563) (lf 3506547) (lf 12013756563) (lf 12013756563)) (node (lf 11879686289) (lf 126456051843126) (lf 11879686289) (lf 11879686289)) (node (lf 1495239061920104516) (lf 891789696731381772) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 1957999)) (node (node (lf 10268876937) (lf 16643981323) (lf 10268876937) (lf 10268876937)) (node (lf 66524279119897) (lf 1117002666804428872) (lf 66524279119897) (lf 66524279119897)) (node (lf 5839151123) (lf 765696602806763546) (lf 5839151123) (lf 5839151123)) (lf 1941693))) (node (node (node (lf 1597603) (lf 3309867) (lf 1597603) (lf 1597603)) (node (lf 11476983971) (lf 864776896133988380) (lf 11476983971) (lf 11476983971)) (node (lf 46734412161093) (lf 1103489670777962516) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827023) (lf 1044949469739286608) (lf 1827023) (lf 1827023))) (node (node (lf 647185) (lf 3490133) (lf 647185) (lf 647185)) (node (lf 1351106279510458380) (lf 9150449850652492824628) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 57730333810761) (lf 74772696727560) (lf 57730333810761) (lf 57730333810761)) (lf 131407143297191)) (node (node (lf 99516339658901) (lf 83571944112152) (lf 99516339658901) (lf 99516339658901)) (node (lf 12550824099) (lf 116560715481146) (lf 12550824099) (lf 12550824099)) (node (lf 121509793800333) (lf 8781397857995132813332) (lf 121509793800333) (lf 121509793800333)) (lf 974899)) (node (node (lf 120409073885339) (lf 7379508360984463310872) (lf 120409073885339) (lf 120409073885339)) (node (lf 102816351084699) (lf 119860458373196) (lf 102816351084699) (lf 102816351084699)) (node (lf 1098999269653364932) (lf 108856349229092) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3227907))) (node (node (node (lf 10000375941) (lf 3506487) (lf 10000375941) (lf 10000375941)) (node (lf 10847144912192639614982) (lf 119857237147676) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 125907840344261) (lf 1103496269324222506) (lf 125907840344261) (lf 125907840344261)) (lf 15369789635)) (node (node (lf 1695903) (lf 3211615) (lf 1695903) (lf 1695903)) (node (lf 3288719399) (lf 119858847760436) (lf 3288719399) (lf 3288719399)) (node (lf 1044949476249747652) (lf 666609713080860684) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 128108608659657)) (node (node (lf 30238650343447) (lf 864791193073483830) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339772796967) (lf 8043735284817523802176) (lf 31339772796967) (lf 31339772796967)) (node (lf 6375989319) (lf 936830092259754004) (lf 6375989319) (lf 6375989319)) (lf 2040053)) (node (node (lf 10537361549) (lf 7527136356769936703512) (lf 10537361549) (lf 10537361549)) (node (lf 7084401006900703232156) (lf 125358553464916) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 66526426882121) (lf 855775194571587622) (lf 66526426882121) (lf 66526426882121)) (lf 3244301))) (node (node (node (lf 9740205143286557491204) (lf 3309887) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11812520072) (lf 9150449846254446313516) (lf 11812520072) (lf 11812520072)) (node (lf 56630687899719) (lf 1103509465208782916) (lf 56630687899719) (lf 56630687899719)) (lf 128108474425541)) (node (node (lf 14026940553) (lf 3342697) (lf 14026940553) (lf 14026940553)) (node (lf 12819226791) (lf 8486403093894271664182) (lf 12819226791) (lf 12819226791)) (node (lf 120410282221763) (lf 6272568601973985820684) (lf 120410282221763) (lf 120410282221763)) (lf 131407546245291)) (node (node (lf 13745439023113) (lf 14227767307) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802505322647) (lf 126456722931776) (lf 135802505322647) (lf 135802505322647)) (node (lf 1513254010252525584) (lf 909809593067438102) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 16577781943)) (node (node (lf 1302683) (lf 8486457120597125791768) (lf 1302683) (lf 1302683)) (node (lf 105015911309471) (lf 125358956118106) (lf 105015911309471) (lf 105015911309471)) (node (lf 1558297154224275482) (lf 104459510726712) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3162391)))) (node (node (node (node (lf 548883) (lf 3227941) (lf 548883) (lf 548883)) (node (lf 1581213) (lf 7822194192156302082076) (lf 1581213) (lf 1581213)) (node (lf 5033746499) (lf 1103496267042521096) (lf 5033746499) (lf 5033746499)) (node (lf 14832804045) (lf 891820484265033796) (lf 14832804045) (lf 14832804045))) (node (node (lf 112711552868493) (lf 3391821) (lf 112711552868493) (lf 112711552868493)) (node (lf 129205167022243) (lf 819754093999734836) (lf 129205167022243) (lf 129205167022243)) (node (lf 48933703852103) (lf 675614714654539784) (lf 48933703852103) (lf 48933703852103)) (lf 128108608643271)) (node (node (lf 29139004497941) (lf 3408249) (lf 29139004497941) (lf 29139004497941)) (node (lf 1466419) (lf 105565599039546) (lf 1466419) (lf 1466419)) (node (lf 121510062301387) (lf 7305766414088694906892) (lf 121510062301387) (lf 121510062301387)) (lf 1648378493358686254)) (node (node (lf 50029725442067) (lf 8412417942723020161048) (lf 50029725442067) (lf 50029725442067)) (node (lf 1531963) (lf 9150566955237920948296) (lf 1531963) (lf 1531963)) (node (lf 14698569923) (lf 1044919782925074458) (lf 14698569923) (lf 14698569923)) (lf 16577847487))) (node (node (node (lf 1409359877) (lf 3211569) (lf 1409359877) (lf 1409359877)) (node (lf 29140078338083) (lf 9150449837458353291292) (lf 29140078338083) (lf 29140078338083)) (node (lf 55531042021381) (lf 134700241453078) (lf 55531042021381) (lf 55531042021381)) (lf 1827037)) (node (node (lf 385055) (lf 3424599) (lf 385055) (lf 385055)) (node (lf 103915460059277) (lf 109963242962996) (lf 103915460059277) (lf 103915460059277)) (node (lf 99135754527527676485877828) (lf 7305793433487435923464) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 8781695141208057757862)) (node (node (lf 117110136316053) (lf 10469212171) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339638579237) (lf 1116994970223034426) (lf 31339638579237) (lf 31339638579237)) (node (lf 8707800064226900869260) (lf 7231916391796985692180) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1666396739890462770)) (node (node (lf 837756402579759250) (lf 98966247473176) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 846779546229620890) (lf 128656551526476) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 48934106587207) (lf 127550328864804) (lf 48934106587207) (lf 48934106587207)) (lf 3326211))) (node (node (node (lf 73735) (lf 3277113) (lf 73735) (lf 73735)) (node (lf 12282290339) (lf 9150620974244193681436) (lf 12282290339) (lf 12282290339)) (node (lf 125907571875973) (lf 1103496269726875696) (lf 125907571875973) (lf 125907571875973)) (lf 15504007331)) (node (node (lf 1140957193) (lf 3514795) (lf 1140957193) (lf 1140957193)) (node (lf 4228243499) (lf 126455917625396) (lf 4228243499) (lf 4228243499)) (node (lf 1044949476249747592) (lf 666609714423037964) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 15638257865)) (node (node (lf 84023517438318590189256710) (lf 1116992772206690358) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638307680295) (lf 9150539929242110165056) (lf 34638307680295) (lf 34638307680295)) (node (lf 14027448519) (lf 8559982887014198624278) (lf 14027448519) (lf 14027448519)) (lf 2023543)) (node (node (lf 12684861589) (lf 105563317338136) (lf 12684861589) (lf 12684861589)) (node (lf 34638576148527) (lf 128657088397396) (lf 34638576148527) (lf 34638576148527)) (node (lf 48933972287513) (lf 792726998811541546) (lf 48933972287513) (lf 48933972287513)) (lf 3162383))) (node (node (node (lf 10268844169) (lf 3195205) (lf 10268844169) (lf 10268844169)) (node (lf 127555161342088) (lf 9150485875051465343020) (lf 127555161342088) (lf 127555161342088)) (node (lf 98531217821732469624815622) (lf 1103512763877933126) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1099008067021611234)) (node (node (lf 1204243) (lf 3457387) (lf 1204243) (lf 1204243)) (node (lf 1450033) (lf 9150503894947532996662) (lf 1450033) (lf 1450033)) (node (lf 129207314800843) (lf 855760899175383052) (lf 129207314800843) (lf 129207314800843)) (lf 129207851638955)) (node (node (lf 48929945346057) (lf 136348502523990) (lf 48929945346057) (lf 48929945346057)) (node (lf 1107989974220161174) (lf 136352327729216) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14027448525) (lf 855766398478565398) (lf 14027448525) (lf 14027448525)) (lf 8121032761)) (node (node (lf 10671579287) (lf 1026904284635775000) (lf 10671579287) (lf 10671579287)) (node (lf 12819292335) (lf 136354072559706) (lf 12819292335) (lf 12819292335)) (node (lf 121510733373595) (lf 936857579513495608) (lf 121510733373595) (lf 121510733373595)) (lf 3293463)))) (node (node (node (node (lf 1204357) (lf 3227943) (lf 1204357) (lf 1204357)) (node (lf 1581201) (lf 8412526031313100505116) (lf 1581201) (lf 1581201)) (node (lf 15235326147) (lf 1103475376589717516) (lf 15235326147) (lf 15235326147)) (node (lf 52232909938767) (lf 8560226106682844512324) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 112711552966797) (lf 3211601) (lf 112711552966797) (lf 112711552966797)) (node (lf 1053944578930204834) (lf 9150404814656219037748) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 48933166964745) (lf 765686706262540296) (lf 48933166964745) (lf 48933166964745)) (lf 135805324288199)) (node (node (lf 83418980732527781374738436) (lf 3506553) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3959873587) (lf 8412616119798322495546) (lf 3959873587) (lf 3959873587)) (node (lf 130305886871749) (lf 909804096448970764) (lf 130305886871749) (lf 130305886871749)) (lf 131407411994799)) (node (node (lf 85232590831888008332066826) (lf 7379472332187444281368) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1414164371814629418) (lf 126457259802696) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 48933972254741) (lf 1044919782925336602) (lf 48933972254741) (lf 48933972254741)) (lf 16510730430))) (node (node (node (lf 2483134469) (lf 3375413) (lf 2483134469) (lf 2483134469)) (node (lf 55528894341157) (lf 9150485866255372320796) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681115943859833552900) (lf 16442130468) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1859683)) (node (node (lf 1187975) (lf 3277145) (lf 1187975) (lf 1187975)) (node (lf 846773498580123788) (lf 954862082821095476) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 110514274869385) (lf 7674737322161552801800) (lf 110514274869385) (lf 110514274869385)) (lf 1908841)) (node (node (lf 117110136283269) (lf 11543085067) (lf 117110136283269) (lf 117110136283269)) (node (lf 1387137825643986964) (lf 128655343566906) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1695823) (lf 999880487445397524) (lf 1695823) (lf 1695823)) (lf 2007219)) (node (node (lf 981886983952621714) (lf 8412535036313332006936) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12685107373) (lf 1026937269984608340) (lf 12685107373) (lf 12685107373)) (node (lf 52232641470535) (lf 882796790993584166) (lf 52232641470535) (lf 52232641470535)) (lf 3178761))) (node (node (node (lf 1122439) (lf 3440955) (lf 1122439) (lf 1122439)) (node (lf 15503646887) (lf 98967589650476) (lf 15503646887) (lf 15503646887)) (node (lf 125908377182341) (lf 134703462531128) (lf 125908377182341) (lf 125908377182341)) (lf 1876069)) (node (node (lf 5435957257) (lf 3457381) (lf 5435957257) (lf 5435957257)) (node (lf 7449600047) (lf 102266795671606) (lf 7449600047) (lf 7449600047)) (node (lf 58829979623499) (lf 7453151215494289850380) (lf 58829979623499) (lf 58829979623499)) (lf 1117020816129425608)) (node (node (lf 100615582834835) (lf 900825487650652224) (lf 100615582834835) (lf 100615582834835)) (node (lf 93696104730989123407855654) (lf 12885606464) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14966972619) (lf 747680005273993238) (lf 14966972619) (lf 14966972619)) (lf 7986798679)) (node (node (lf 8117414155484147122316) (lf 8412616101106624823320) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115691405495) (lf 1117012562409111638) (lf 106115691405495) (lf 106115691405495)) (node (lf 12691760790363645214744) (lf 1044928579018096682) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3293455))) (node (node (node (lf 106507) (lf 3162439) (lf 106507) (lf 106507)) (node (lf 58827831877675) (lf 9150539918246993887276) (lf 58827831877675) (lf 58827831877675)) (node (lf 127007486189767) (lf 1103512764549021776) (lf 127007486189767) (lf 127007486189767)) (lf 1892455)) (node (node (lf 82814444134824463330082835) (lf 3285391) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1369129474381430828) (lf 1035927976699150390) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1053962173398221003) (lf 765688906225369100) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 1071985919098699946)) (node (node (lf 48932092846101) (lf 1117018060974129252) (lf 48932092846101) (lf 48932092846101)) (node (lf 35737953558581) (lf 9150503904843137646664) (lf 35737953558581) (lf 35737953558581)) (node (lf 14027432081) (lf 891795195497594902) (lf 14027432081) (lf 14027432081)) (lf 136905708437736)) (node (node (lf 14966579351) (lf 1116976278525362200) (lf 14966579351) (lf 14966579351)) (node (lf 35738356228145) (lf 9150639028225121796196) (lf 35738356228145) (lf 35738356228145)) (node (lf 999920078253867210) (lf 1071965570347876408) (lf 999920078253867210) (lf 999920078253867210)) (lf 3522841))))) (node (node (node (node (node (lf 155653) (lf 3293467) (lf 155653) (lf 155653)) (node (lf 1302681) (lf 8634112137980363456536) (lf 1302681) (lf 1302681)) (node (lf 12953575613) (lf 1103463281693196296) (lf 12953575613) (lf 12953575613)) (node (lf 1810651) (lf 122052099637304) (lf 1810651) (lf 1810651))) (node (node (lf 42334217805837) (lf 3342663) (lf 42334217805837) (lf 42334217805837)) (node (lf 102816082665643) (lf 125355869110316) (lf 102816082665643) (lf 102816082665643)) (node (lf 1035941177416278150) (lf 5460866824533992112136) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 56631493189671)) (node (node (lf 10403111059) (lf 3391859) (lf 10403111059) (lf 10403111059)) (node (lf 106114751783085) (lf 8486529194683838267446) (lf 106114751783085) (lf 106114751783085)) (node (lf 44535388921869) (lf 792710506137124876) (lf 44535388921869) (lf 44535388921869)) (lf 15906676909)) (node (node (lf 10268893333) (lf 1117021359509012586) (lf 10268893333) (lf 10268893333)) (node (lf 66524279136281) (lf 9150539933640156676168) (lf 66524279136281) (lf 66524279136281)) (node (lf 6107603027) (lf 1071939182068957206) (lf 6107603027) (lf 6107603027)) (lf 2007261))) (node (node (node (lf 1597575) (lf 3195179) (lf 1597575) (lf 1597575)) (node (lf 2886000675) (lf 9150404801462079504412) (lf 2886000675) (lf 2886000675)) (node (lf 15235375299) (lf 1103466581033435156) (lf 15235375299) (lf 15235375299)) (node (lf 14967070927) (lf 8560226107782356140102) (lf 14967070927) (lf 14967070927))) (node (node (lf 918828892453707908) (lf 3391829) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 24741897609229) (lf 8412580087702768582708) (lf 24741897609229) (lf 24741897609229)) (node (lf 57730333745221) (lf 891787497708126216) (lf 57730333745221) (lf 57730333745221)) (lf 127008828350631)) (node (node (lf 99516339626131) (lf 3383707) (lf 99516339626131) (lf 99516339626131)) (node (lf 12550856883) (lf 9150503897146556252218) (lf 12550856883) (lf 12550856883)) (node (lf 130306155323589) (lf 693635712381304852) (lf 130306155323589) (lf 130306155323589)) (lf 1076488969238724782)) (node (node (lf 120407194837147) (lf 9150359763266782461976) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015911276715) (lf 9150539935839179931724) (lf 105015911276715) (lf 105015911276715)) (node (lf 1531272257522401300) (lf 96760781733924) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3162371))) (node (node (node (lf 9463472261) (lf 3522869) (lf 9463472261) (lf 9463472261)) (node (lf 1368103) (lf 9150539909450900865052) (lf 1368103) (lf 1368103)) (node (lf 125907840311491) (lf 134701314932774) (lf 125907840311491) (lf 125907840311491)) (lf 7181492323)) (node (node (lf 1433735) (lf 3473755) (lf 1433735) (lf 1433735)) (node (lf 1062952877965025420) (lf 12080300084) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 114912455598217) (lf 1044909887320686600) (lf 114912455598217) (lf 114912455598217)) (lf 1621353597059760200)) (node (node (lf 7822230220957683957892) (lf 12080021511) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 134152566751380) (lf 112163071557696) (lf 134152566751380) (lf 134152566751380)) (node (lf 5302214727) (lf 7674728321559367811092) (lf 5302214727) (lf 5302214727)) (lf 1859763)) (node (node (lf 1279038238836817932) (lf 8412553050711841521688) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12685058221) (lf 8412697198885266473044) (lf 12685058221) (lf 12685058221)) (node (lf 48934106603593) (lf 999890383050047526) (lf 48934106603593) (lf 48934106603593)) (lf 3326217))) (node (node (node (lf 9739988966106397196292) (lf 3211583) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15637815463) (lf 9150422824656682041388) (lf 15637815463) (lf 15637815463)) (node (lf 8412670172895966150788) (lf 134702925807678) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1603338648727339044)) (node (node (lf 14026940557) (lf 3211625) (lf 14026940557) (lf 14026940557)) (node (lf 11745452199) (lf 8633941017687197483062) (lf 11745452199) (lf 11745452199)) (node (lf 113813212455107) (lf 8781316788803793485836) (lf 113813212455107) (lf 113813212455107)) (lf 1630363545428901930)) (node (node (lf 819742003801809030) (lf 1117002667811340360) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 105015642841239) (lf 9150566950839874437184) (lf 105015642841239) (lf 105015642841239)) (node (lf 1712209) (lf 765694405930991638) (lf 1712209) (lf 1712209)) (lf 16712130743)) (node (node (lf 4228112407) (lf 954846689658306584) (lf 4228112407) (lf 4228112407)) (node (lf 12953575599) (lf 15704342614) (lf 12953575599) (lf 12953575599)) (node (lf 52232909840411) (lf 1044931877552980016) (lf 52232909840411) (lf 52232909840411)) (lf 3227925)))) (node (node (node (node (lf 286731) (lf 3490077) (lf 286731) (lf 286731)) (node (lf 1286297) (lf 9150638986443679940632) (lf 1286297) (lf 1286297)) (node (lf 1597507) (lf 134699301666824) (lf 1597507) (lf 1597507)) (node (lf 1810645) (lf 1071984262045827128) (lf 1810645) (lf 1810645))) (node (node (lf 81000834017453136196747268) (lf 3244363) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 102816082649251) (lf 9150638997438796218412) (lf 102816082649251) (lf 102816082649251)) (node (lf 48933166964805) (lf 5534689829625983565832) (lf 48933166964805) (lf 48933166964805)) (lf 108203214782563847118798918)) (node (node (lf 14161240211) (lf 3539315) (lf 14161240211) (lf 14161240211)) (node (lf 106114751766673) (lf 128655075131446) (lf 106114751766673) (lf 106114751766673)) (node (lf 1495237412451287052) (lf 76971719983116) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1648378493627318318)) (node (node (lf 84122707067016) (lf 6346382606463792283672) (lf 84122707067016) (lf 84122707067016)) (node (lf 66524816023577) (lf 8412697192288196706376) (lf 66524816023577) (lf 66524816023577)) (node (lf 14698586323) (lf 8560054946807259938842) (lf 14698586323) (lf 14698586323)) (lf 1810621))) (node (node (node (lf 873787397950718084) (lf 3440941) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12013887651) (lf 8412580074508629049372) (lf 12013887651) (lf 12013887651)) (node (lf 55530505183301) (lf 1103496267847827476) (lf 55530505183301) (lf 55530505183301)) (lf 1826975)) (node (node (lf 253963) (lf 3539285) (lf 253963) (lf 253963)) (node (lf 1351104630041640972) (lf 7822320306140008218676) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 48933703852041) (lf 999873890375630856) (lf 48933703852041) (lf 48933703852041)) (lf 135805189808295)) (node (node (lf 117108525703317) (lf 10201653272) (lf 117108525703317) (lf 117108525703317)) (node (lf 12550824083) (lf 9150539925943575281722) (lf 12550824083) (lf 12550824083)) (node (lf 130305886822541) (lf 765693304271880212) (lf 130305886822541) (lf 130305886822541)) (lf 811091)) (node (node (lf 102815008776339) (lf 7822230218754297856024) (lf 102815008776339) (lf 102815008776339)) (node (lf 855787295844221098) (lf 125358016593996) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1098999269653364884) (lf 5906038820) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3252619))) (node (node (node (lf 13221601413) (lf 3522871) (lf 13221601413) (lf 13221601413)) (node (lf 10847144912193109417990) (lf 125354795368476) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 112713432342661) (lf 1103509463463952426) (lf 112713432342661) (lf 112713432342661)) (lf 15369789603)) (node (node (lf 1695919) (lf 3277151) (lf 1695919) (lf 1695919)) (node (lf 4228259887) (lf 9150566944242804670516) (lf 4228259887) (lf 4228259887)) (node (lf 936859236700815496) (lf 6124985642184786214924) (lf 936859236700815496) (lf 936859236700815496)) (lf 15638257893)) (node (node (lf 47832447000599) (lf 1035927978913873974) (lf 47832447000599) (lf 47832447000599)) (node (lf 34638441930791) (lf 8412670166292385923136) (lf 34638441930791) (lf 34638441930791)) (node (lf 7449731143) (lf 1044916484390453268) (lf 7449731143) (lf 7449731143)) (lf 2007269)) (node (node (lf 12684861595) (lf 7822284261949826400280) (lf 12684861595) (lf 12684861595)) (node (lf 1564735) (lf 9150611997831264501844) (lf 1564735) (lf 1564735)) (node (lf 48934106505241) (lf 8560145025396877279270) (lf 48934106505241) (lf 48934106505241)) (lf 3260685))) (node (node (node (lf 9740205143287027277830) (lf 3350935) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 15570698406) (lf 7822320301741961707564) (lf 15570698406) (lf 15570698406)) (node (lf 56630687883331) (lf 1103496271203270726) (lf 56630687883331) (lf 56630687883331)) (lf 130307497681093)) (node (node (lf 1450129) (lf 3359083) (lf 1450129) (lf 1450129)) (node (lf 16040452263) (lf 109963377180726) (lf 16040452263) (lf 16040452263)) (node (lf 129206375243971) (lf 6493929530858903093260) (lf 129206375243971) (lf 129206375243971)) (lf 131407411962059)) (node (node (lf 31337759301653) (lf 1117009264881107028) (lf 31337759301653) (lf 31337759301653)) (node (lf 135801968320663) (lf 9150620994035402981440) (lf 135801968320663) (lf 135801968320663)) (node (lf 1513254010252492816) (lf 82469278122006) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 2039929)) (node (node (lf 1302679) (lf 116558433779736) (lf 1302679) (lf 1302679)) (node (lf 12819325111) (lf 126458467762266) (lf 12819325111) (lf 12819325111)) (node (lf 1558297154224209946) (lf 1044939574134423608) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3211543)))) (node (node (node (node (lf 548899) (lf 3309861) (lf 548899) (lf 548899)) (node (lf 12953264273) (lf 94568469331996) (lf 12953264273) (lf 12953264273)) (node (lf 13356277955) (lf 1103509461182251016) (lf 13356277955) (lf 13356277955)) (node (lf 14832803997) (lf 8560181070686570725444) (lf 14832803997) (lf 14832803997))) (node (node (lf 95118293049477) (lf 3440973) (lf 95118293049477) (lf 95118293049477)) (node (lf 837765199746654370) (lf 8412535051706494795828) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 57729796874311) (lf 675614716802023432) (lf 57729796874311) (lf 57729796874311)) (lf 128108608643239)) (node (node (lf 46731190542357) (lf 3424633) (lf 46731190542357) (lf 46731190542357)) (node (lf 3691421747) (lf 9150449853951027707962) (lf 3691421747) (lf 3691421747)) (node (lf 130306155323595) (lf 7453340366678639755276) (lf 130306155323595) (lf 130306155323595)) (lf 13503516619794991923246)) (node (node (lf 50031738724379) (lf 85772107743256) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638576115739) (lf 8486529204579442917448) (lf 34638576115739) (lf 34638576115739)) (node (lf 14698569875) (lf 8560172040397571784730) (lf 14698569875) (lf 14698569875)) (lf 16577716415))) (node (node (node (lf 2483101701) (lf 3244337) (lf 2483101701) (lf 2483101701)) (node (lf 55528357404707) (lf 7822320292945868685340) (lf 55528357404707) (lf 55528357404707)) (node (lf 97926090784102505085681668) (lf 1103509462390210586) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1827025)) (node (node (lf 647199) (lf 3490135) (lf 647199) (lf 647199)) (node (lf 130303739125901) (lf 9150485879449511854132) (lf 130303739125901) (lf 130303739125901)) (node (lf 99135754527523827993837576) (lf 7674728314962298044424) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 9076843046387410583718)) (node (node (lf 99516339626117) (lf 1116978478555529244) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339638464533) (lf 125356808634426) (lf 31339638464533) (lf 31339638464533)) (node (lf 8707854109071898132620) (lf 891794094777892884) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2023669)) (node (node (lf 981871590655615122) (lf 9150395792063801491480) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 855786745484361882) (lf 9150639015030982262860) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 52232775721031) (lf 765703199876530214) (lf 52232775721031) (lf 52232775721031)) (lf 3514795))) (node (node (node (lf 188423) (lf 3309881) (lf 188423) (lf 188423)) (node (lf 15503515811) (lf 128653330300956) (lf 15503515811) (lf 15503515811)) (node (lf 125908377247941) (lf 1103509463866605616) (lf 125908377247941) (lf 125908377247941)) (lf 15772442819)) (node (node (lf 3288473613) (lf 3375461) (lf 3288473613) (lf 3288473613)) (node (lf 7449468971) (lf 128654940913716) (lf 7449468971) (lf 7449468971)) (node (lf 1044949476249731208) (lf 7010429357724455305228) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 16712016101)) (node (node (lf 84023517546404981246148614) (lf 102263641784378) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638307581975) (lf 981890277923536960) (lf 34638307581975) (lf 34638307581975)) (node (lf 14966989007) (lf 765694402843934742) (lf 14966989007) (lf 14966989007)) (lf 8121147495)) (node (node (lf 12684861581) (lf 9150449835259330035736) (lf 12684861581) (lf 12684861581)) (node (lf 96111964126363120197550110) (lf 9150639019429028773972) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 66526426865689) (lf 8560081977201117233194) (lf 66526426865689) (lf 66526426865689)) (lf 3211535))) (node (node (node (lf 13490069641) (lf 3227973) (lf 13490069641) (lf 13490069641)) (node (lf 15570698376) (lf 9150503889449974857772) (lf 15570698376) (lf 15570698376)) (node (lf 98531217821735768226848774) (lf 1103496271471706186) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1099005867797004484)) (node (node (lf 1543675923) (lf 3506539) (lf 1543675923) (lf 1543675923)) (node (lf 35737416622125) (lf 8486457137089800208438) (lf 35737416622125) (lf 35737416622125)) (node (lf 129207314768067) (lf 76971719819276) (lf 129207314768067) (lf 129207314768067)) (lf 1071986469458690250)) (node (node (lf 48932092846103) (lf 14630469643) (lf 48932092846103) (lf 48932092846103)) (node (lf 1107986125593821334) (lf 7822338331533634011208) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14027448521) (lf 8560145016600784257046) (lf 14027448521) (lf 14027448521)) (lf 8120901689)) (node (node (lf 12819095707) (lf 1035911484024733720) (lf 12819095707) (lf 12819095707)) (node (lf 12819292319) (lf 126459138850916) (lf 12819292319) (lf 12819292319)) (node (lf 122610245066955) (lf 108857557303352) (lf 122610245066955) (lf 122610245066955)) (lf 3326231)))) (node (node (node (node (lf 1335429) (lf 3260711) (lf 1335429) (lf 1335429)) (node (lf 864778000343957648) (lf 98966515908636) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 13624729795) (lf 1103478675124649996) (lf 13624729795) (lf 13624729795)) (node (lf 12913148743045081579550) (lf 1044942872669519940) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 774704907479523460) (lf 3244369) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1053944579064422562) (lf 102266661453876) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 57729259986953) (lf 792708304429416456) (lf 57729259986953) (lf 57729259986953)) (lf 135805324288167)) (node (node (lf 83418980840614172431630340) (lf 3539321) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12282405043) (lf 8486403096093294919738) (lf 12282405043) (lf 12282405043)) (node (lf 112713566560397) (lf 1044912086343942156) (lf 112713566560397) (lf 112713566560397)) (lf 16040943823)) (node (node (lf 85232590957988797898440714) (lf 7822194189957278826520) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1414164371814629402) (lf 128656283091016) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1531272257522516036) (lf 91263223513124) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 16510599358))) (node (node (node (lf 4630618117) (lf 3391797) (lf 4630618117) (lf 4630618117)) (node (lf 55528357404677) (lf 112160655638556) (lf 55528357404677) (lf 55528357404677)) (node (lf 97926681115943860034904068) (lf 134703462531108) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 6913040483)) (node (node (lf 1302673) (lf 3342681) (lf 1302673) (lf 1302673)) (node (lf 1062952877965025450) (lf 8412670159695316156468) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 128107132035271) (lf 891787498916200456) (lf 128107132035271) (lf 128107132035271)) (lf 66527500755045)) (node (node (lf 6641530511650192507012) (lf 1116987274648551468) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1387139475112755220) (lf 136351925076026) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 5436465227) (lf 1044916484390191124) (lf 5436465227) (lf 5436465227)) (lf 2023651)) (node (node (lf 1286173) (lf 100065759117336) (lf 1286173) (lf 1286173)) (node (lf 12685107357) (lf 1035944469373567060) (lf 12685107357) (lf 12685107357)) (node (lf 52232641372183) (lf 891803990382542886) (lf 52232641372183) (lf 52232641372183)) (lf 3211529))) (node (node (node (lf 1237127) (lf 3473723) (lf 1237127) (lf 1237127)) (node (lf 127005875298467) (lf 9150395803058917769260) (lf 127005875298467) (lf 127005875298467)) (node (lf 8412670172896167502018) (lf 134704133701688) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 57731139264581)) (node (node (lf 5436219409) (lf 3506533) (lf 5436219409) (lf 5436219409)) (node (lf 11879702699) (lf 9150422830154240180278) (lf 11879702699) (lf 11879702699)) (node (lf 99739700883462732043010058) (lf 7674512144379207122956) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1925227)) (node (node (lf 100615985504407) (lf 12886007872) (lf 100615985504407) (lf 100615985504407)) (node (lf 93696104730989123407855638) (lf 1116998268757917760) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16040714443) (lf 747680007421476886) (lf 16040714443) (lf 16040714443)) (lf 7986798647)) (node (node (lf 1302559) (lf 109961363914776) (lf 1302559) (lf 1302559)) (node (lf 106115691405487) (lf 15301640278) (lf 106115691405487) (lf 106115691405487)) (node (lf 103972048106303450790821912) (lf 8560172049193664806954) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3326223))) (node (node (node (lf 221195) (lf 3211591) (lf 221195) (lf 221195)) (node (lf 90067113590792198824411146) (lf 11543429164) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 127007486173379) (lf 134705073340504) (lf 127007486173379) (lf 127007486173379)) (lf 61029942616135)) (node (node (lf 10134659219) (lf 3309935) (lf 10134659219) (lf 10134659219)) (node (lf 1369121227842879504) (lf 12214517814) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1053962173263995074) (lf 765688908372852748) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 15906726117)) (node (node (lf 48932092846089) (lf 15435874315) (lf 48932092846089) (lf 48932092846089)) (node (lf 31339772813337) (lf 954873077937373256) (lf 31339772813337) (lf 31339772813337)) (node (lf 14027399313) (lf 8560181045397803286550) (lf 14027399313) (lf 14027399313)) (lf 16712122612)) (node (node (lf 14966841503) (lf 119856968712216) (lf 14966841503) (lf 14966841503)) (node (lf 4362592313) (lf 136354743648356) (lf 4362592313) (lf 4362592313)) (node (lf 999920078253867162) (lf 111056580591672) (lf 999920078253867162) (lf 999920078253867162)) (lf 3162395))))) (node (node (node (node (node (lf 286725) (lf 3375389) (lf 286725) (lf 286725)) (node (lf 1581215) (lf 126454038577176) (lf 1581215) (lf 1581215)) (node (lf 12953575601) (lf 134699301502984) (lf 12953575601) (lf 12953575601)) (node (lf 14832853205) (lf 127550328864824) (lf 14832853205) (lf 14832853205))) (node (node (lf 80999653353768227677749252) (lf 3457353) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 129204361732267) (lf 9150611975841031946284) (lf 129204361732267) (lf 129204361732267)) (node (lf 1035941177349128326) (lf 630578717038575624) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 65428391780423)) (node (node (lf 12013723795) (lf 3424627) (lf 12013723795) (lf 12013723795)) (node (lf 12953460911) (lf 125356540198966) (lf 12953460911) (lf 12953460911)) (node (lf 42336231399437) (lf 8560081960708442816524) (lf 42336231399437) (lf 42336231399437)) (lf 15906480301)) (node (node (lf 84122774184073) (lf 16643981319) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953542169) (lf 1053952271081717832) (lf 35737953542169) (lf 35737953542169)) (node (lf 6107619411) (lf 84666153730074) (lf 6107619411) (lf 6107619411)) (lf 2007229))) (node (node (node (lf 1335443) (lf 3244331) (lf 1335443) (lf 1335443)) (node (lf 3422871587) (lf 102265050841116) (lf 3422871587) (lf 3422871587)) (node (lf 8338874188302428700867) (lf 1103478675661520916) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1827035) (lf 1044943972181147718) (lf 1827035) (lf 1827035))) (node (node (lf 253969) (lf 3424597) (lf 253969) (lf 253969)) (node (lf 26941055082509) (lf 8633941016587685855284) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933166948361) (lf 909801896486043656) (lf 48933166948361) (lf 48933166948361)) (lf 135805726941383)) (node (node (lf 117108525670547) (lf 819738704125280280) (lf 117108525670547) (lf 117108525670547)) (node (lf 12282388643) (lf 954865381355978810) (lf 12282388643) (lf 12282388643)) (node (lf 114912724033677) (lf 747678905762365460) (lf 114912724033677) (lf 114912724033677)) (lf 974947)) (node (node (lf 102814874558611) (lf 6715425574329711493144) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911276699) (lf 13690912844) (lf 105015911276699) (lf 105015911276699)) (node (lf 117112149942421) (lf 96762929217572) (lf 117112149942421) (lf 117112149942421)) (lf 3187075))) (node (node (node (lf 10000343173) (lf 3359031) (lf 10000343173) (lf 10000343173)) (node (lf 10846928735012479320070) (lf 10469687324) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 125908377182403) (lf 1103478677137915946) (lf 125908377182403) (lf 125908377182403)) (lf 15504023779)) (node (node (lf 1695879) (lf 3490139) (lf 1695879) (lf 1695879)) (node (lf 1433647) (lf 1116991671688151092) (lf 1433647) (lf 1433647)) (node (lf 128106595131529) (lf 5534689831825006821388) (lf 128106595131529) (lf 128106595131529)) (lf 1621361843598311496)) (node (node (lf 7822230220957885309060) (lf 12080021515) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 134153036538004) (lf 9150503900445091135552) (lf 134153036538004) (lf 134153036538004)) (node (lf 6375989323) (lf 8560172037099036901396) (lf 6375989323) (lf 6375989323)) (lf 1728691)) (node (node (lf 156132597465100) (lf 102264782405656) (lf 156132597465100) (lf 156132597465100)) (node (lf 12685058205) (lf 119860995244116) (lf 12685058205) (lf 12685058205)) (node (lf 66526426882133) (lf 1044926379994841126) (lf 66526426882133) (lf 66526426882133)) (lf 3178765))) (node (node (node (lf 79791760533807327459983364) (lf 3244351) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15637733513) (lf 8633941012189639344172) (lf 15637733513) (lf 15637733513)) (node (lf 8412670172896167501956) (lf 1103496271069052996) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 1603336999258325028)) (node (node (lf 1187977) (lf 3228009) (lf 1187977) (lf 1187977)) (node (lf 12819226795) (lf 105565330604086) (lf 12819226795) (lf 12819226795)) (node (lf 120410416455883) (lf 675616912335618060) (lf 120410416455883) (lf 120410416455883)) (lf 1630361895557480490)) (node (node (lf 819742003734659206) (lf 13690830855) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015642742935) (lf 125357211287616) (lf 105015642742935) (lf 105015642742935)) (node (lf 12396576851988690042896) (lf 792716003695263766) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 2023655)) (node (node (lf 6375596055) (lf 8043735262827291246616) (lf 6375596055) (lf 6375596055)) (node (lf 12953575583) (lf 1117021358502264918) (lf 12953575583) (lf 12953575583)) (node (lf 50033349713947) (lf 1044931877553242160) (lf 50033349713947) (lf 50033349713947)) (lf 3277077)))) (node (node (node (node (lf 548875) (lf 3522845) (lf 548875) (lf 548875)) (node (lf 12953297041) (lf 136349643374616) (lf 12953297041) (lf 12953297041)) (node (lf 4765294659) (lf 1103489669972656136) (lf 4765294659) (lf 4765294659)) (node (lf 1810637) (lf 8560172060188781084734) (lf 1810637) (lf 1810637))) (node (node (lf 112709673787525) (lf 3342667) (lf 112709673787525) (lf 112709673787525)) (node (lf 129204361715875) (lf 136350985551916) (lf 129204361715875) (lf 129204361715875)) (node (lf 57729259987013) (lf 666607515399782408) (lf 57729259987013) (lf 57729259987013)) (lf 108203214755541699262988326)) (node (node (lf 7748434236364146507923) (lf 3252619) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953460881) (lf 9150639002936354357302) (lf 12953460881) (lf 12953460881)) (node (lf 1495239061920055308) (lf 1044912086343680012) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 13503516619794991923246)) (node (node (lf 1269787) (lf 7822122132363240767512) (lf 1269787) (lf 1269787)) (node (lf 11511056563710617616408) (lf 8486484168583169130568) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 14295916739) (lf 891797393312776218) (lf 14295916739) (lf 14295916739)) (lf 134156258083004))) (node (node (node (lf 1089541) (lf 3457325) (lf 1089541) (lf 1089541)) (node (lf 15235113123) (lf 8633941003393546321948) (lf 15235113123) (lf 15235113123)) (node (lf 55531042054213) (lf 134700107235348) (lf 55531042054213) (lf 55531042054213)) (lf 14967070927)) (node (node (lf 385035) (lf 3359063) (lf 385035) (lf 385035)) (node (lf 103915728511147) (lf 900818887292551220) (lf 103915728511147) (lf 103915728511147)) (node (lf 57729796874249) (lf 1044909887320424456) (lf 57729796874249) (lf 57729796874249)) (lf 9076870068535266394310)) (node (node (lf 99516071190661) (lf 1116976279532273688) (lf 99516071190661) (lf 99516071190661)) (node (lf 6863008549520194945170) (lf 1026922976333447226) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8707854109071898132676) (lf 765693306419363860) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 811059)) (node (node (lf 120409073901723) (lf 810731501582188568) (lf 120409073901723) (lf 120409073901723)) (node (lf 855787295844221082) (lf 9150611993433217990732) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9003002017000365523092) (lf 127550328602660) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3260675))) (node (node (node (lf 13221666949) (lf 3178809) (lf 13221666949) (lf 13221666949)) (node (lf 88859811120685952352403462) (lf 9150611967044938924060) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125908377215173) (lf 134701986021424) (lf 125908377215173) (lf 125908377215173)) (lf 15772475619)) (node (node (lf 927837191354318982) (lf 3318163) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7449485359) (lf 125356405981236) (lf 7449485359) (lf 7449485359)) (node (lf 8560226109437932765320) (lf 6272559594774731063308) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 136904835915977)) (node (node (lf 47832447049751) (lf 12214919222) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638441930775) (lf 8634031095177303195712) (lf 34638441930775) (lf 34638441930775)) (node (lf 7449862223) (lf 6272586621870053474326) (lf 7449862223) (lf 7449862223)) (lf 2007253)) (node (node (lf 14832345243) (lf 864774697110732824) (lf 14832345243) (lf 14832345243)) (node (lf 35738356244535) (lf 126458065109076) (lf 35738356244535) (lf 35738356244535)) (node (lf 66526426882073) (lf 8560172046994641551398) (lf 66526426882073) (lf 66526426882073)) (lf 3293453))) (node (node (node (lf 10268778629) (lf 3547567) (lf 10268778629) (lf 10268778629)) (node (lf 127555161342088) (lf 900814489246040108) (lf 127555161342088) (lf 127555161342088)) (node (lf 98530627489893313900199942) (lf 134703462678598) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 130307766132933)) (node (node (lf 1712273) (lf 3391851) (lf 1712273) (lf 1712273)) (node (lf 16040583343) (lf 9150485880549023481910) (lf 16040583343) (lf 16040583343)) (node (lf 129207314784459) (lf 675616913677795340) (lf 129207314784459) (lf 129207314784459)) (lf 131407411962027)) (node (node (lf 48929945346069) (lf 119855827861590) (lf 48929945346069) (lf 48929945346069)) (node (lf 855784546461073558) (lf 128655746220096) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1513254010118275088) (lf 999881586957025302) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 8121147497)) (node (node (lf 1564831) (lf 9150539907251877609496) (lf 1564831) (lf 1564831)) (node (lf 12819325103) (lf 128657491050586) (lf 12819325103) (lf 12819325103)) (node (lf 1558295504352788506) (lf 891820483057057848) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3227927)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162407) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1253521) (lf 9150359765465805717532) (lf 1253521) (lf 1253521)) (node (lf 13624713411) (lf 1103463281961631756) (lf 13624713411) (lf 13624713411)) (node (lf 14832738461) (lf 8560199085085080240196) (lf 14832738461) (lf 14832738461))) (node (node (lf 112710479093893) (lf 3457357) (lf 112710479093893) (lf 112710479093893)) (node (lf 1053937981860438178) (lf 8486322028001467220020) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 44535120453641) (lf 693629113164054536) (lf 44535120453641) (lf 44535120453641)) (lf 131407277777095)) (node (node (lf 46732801155093) (lf 3449251) (lf 46732801155093) (lf 46732801155093)) (node (lf 3959857203) (lf 7822320309438543102010) (lf 3959857203) (lf 3959857203)) (node (lf 114912724082829) (lf 8560172032700990390284) (lf 114912724082829) (lf 114912724082829)) (lf 16040943847)) (node (node (lf 50031738740763) (lf 9150287705672744402968) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638576050203) (lf 125357748158536) (lf 34638576050203) (lf 34638576050203)) (node (lf 981901281160872082) (lf 8560181047596826542106) (lf 981901281160872082) (lf 981901281160872082)) (lf 16040845503))) (node (node (node (lf 4630585349) (lf 3309873) (lf 4630585349) (lf 4630585349)) (node (lf 55528894275619) (lf 8412616103305648078876) (lf 55528894275619) (lf 55528894275619)) (node (lf 97926681079912863791333380) (lf 134701583253540) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1810641)) (node (node (lf 647215) (lf 3178841) (lf 647215) (lf 647215)) (node (lf 103915728511117) (lf 112162266251316) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912455614661) (lf 882780299661443080) (lf 114912455614661) (lf 114912455614661)) (lf 9076870068535266164902)) (node (node (lf 117108525670533) (lf 900814492534374444) (lf 117108525670533) (lf 117108525670533)) (node (lf 1387139475112869924) (lf 9150611983537613340730) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 8707854107422429315212) (lf 936830091722686484) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2007267)) (node (node (lf 981886983952629915) (lf 7084369463003828371480) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12953559227) (lf 136353133035596) (lf 12953559227) (lf 12953559227)) (node (lf 52232775720983) (lf 792724797640802342) (lf 52232775720983) (lf 52232775720983)) (lf 3547567))) (node (node (node (lf 319495) (lf 3359035) (lf 319495) (lf 319495)) (node (lf 12282355879) (lf 136349911810076) (lf 12282355879) (lf 12282355879)) (node (lf 117111747289221) (lf 134702925594680) (lf 117111747289221) (lf 117111747289221)) (lf 15772442787)) (node (node (lf 5435957261) (lf 3391845) (lf 5435957261) (lf 5435957261)) (node (lf 4228243495) (lf 9150639001836842729524) (lf 4228243495) (lf 4228243495)) (node (lf 1663051) (lf 7231790286609372577804) (lf 1663051) (lf 1663051)) (lf 15638241481)) (node (node (lf 84023517546408279848181766) (lf 12482723851) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 65425170161703) (lf 1026926274868330560) (lf 65425170161703) (lf 65425170161703)) (node (lf 16040730831) (lf 792716001010810902) (lf 16040730831) (lf 16040730831)) (lf 8121147479)) (node (node (lf 14832345229) (lf 7822320290746845429784) (lf 14832345229) (lf 14832345229)) (node (lf 11732417495893667069982) (lf 136353669906516) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 66526426767385) (lf 891806189405798442) (lf 66526426767385) (lf 66526426767385)) (lf 3244303))) (node (node (node (lf 13490135177) (lf 3260741) (lf 13490135177) (lf 13490135177)) (node (lf 1400875) (lf 954857684774584364) (lf 1400875) (lf 1400875)) (node (lf 98531217821735768159698950) (lf 1103509465611436106) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1099008066820260036)) (node (node (lf 1812111379) (lf 3162479) (lf 1812111379) (lf 1812111379)) (node (lf 35737416605713) (lf 116560447045686) (lf 35737416605713) (lf 35737416605713)) (node (lf 981897982156300482) (lf 1044912086343516172) (lf 981897982156300482) (lf 981897982156300482)) (lf 1071986469458690218)) (node (node (lf 31337759285257) (lf 1117012563415990362) (lf 31337759285257) (lf 31337759285257)) (node (lf 1107989974220062870) (lf 8043699260418551283784) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14027432137) (lf 882787996242837526) (lf 14027432137) (lf 14027432137)) (lf 66527500640313)) (node (node (lf 14966579355) (lf 1053925882802651160) (lf 14966579355) (lf 14966579355)) (node (lf 7084410014100092207262) (lf 9150621013826612281444) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 122610245066907) (lf 999907975236206648) (lf 122610245066907) (lf 122610245066907)) (lf 3408153)))) (node (node (node (node (lf 1597573) (lf 3309863) (lf 1597573) (lf 1597573)) (node (lf 1335331) (lf 9150395794262824747036) (lf 1335331) (lf 1335331)) (node (lf 14161600707) (lf 134699570102284) (lf 14161600707) (lf 14161600707)) (node (lf 1576312102422429726) (lf 8560289157077627813956) (lf 1576312102422429726) (lf 1576312102422429726))) (node (node (lf 918820095555379332) (lf 3293521) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1417261) (lf 9150422829054728552500) (lf 1417261) (lf 1417261)) (node (lf 48933703852101) (lf 747672308692598792) (lf 48933703852101) (lf 48933703852101)) (lf 128108608413863)) (node (node (lf 83418980840616371454885892) (lf 3187075) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12550840499) (lf 109963645616186) (lf 12550840499) (lf 12550840499)) (node (lf 121509793849485) (lf 675621311724306452) (lf 121509793849485) (lf 121509793849485)) (lf 16040943791)) (node (node (lf 85232590957989897410068490) (lf 774702704563159064) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1414162721943142426) (lf 9150639012831959007304) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1531272257522515988) (lf 93462246801444) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 15973728446))) (node (node (node (lf 2483200005) (lf 3424565) (lf 2483200005) (lf 2483200005)) (node (lf 10773132750418740527108) (lf 9150503880653881835548) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 117111478853827) (lf 134704133701668) (lf 117111478853827) (lf 117111478853827)) (lf 7181475939)) (node (node (lf 1433745) (lf 3359067) (lf 1433745) (lf 1433745)) (node (lf 1062946280693907596) (lf 116560312827956) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 114912455614601) (lf 8560181037701221892104) (lf 114912455614601) (lf 114912455614601)) (lf 57731273498697)) (node (node (lf 7822122132367603810436) (lf 819754097288069172) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 103915996995733) (lf 7822320312737077985344) (lf 103915996995733) (lf 103915996995733)) (node (lf 5436465223) (lf 7305766418486741418004) (lf 5436465223) (lf 5436465223)) (lf 2023635)) (node (node (lf 15944730714125) (lf 9150404799263056248856) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953559221) (lf 1053958868151484500) (lf 12953559221) (lf 12953559221)) (node (lf 103367511432038939215151174) (lf 909818389160460326) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3227913))) (node (node (node (lf 1368199) (lf 3506491) (lf 1368199) (lf 1368199)) (node (lf 127005875364007) (lf 100067101294636) (lf 127005875364007) (lf 127005875364007)) (node (lf 7822338331541218279556) (lf 16442392632) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 55531981545509)) (node (node (lf 9731940489) (lf 3539301) (lf 9731940489) (lf 9731940489)) (node (lf 11879702695) (lf 7822284278442500816950) (lf 11879702695) (lf 11879702695)) (node (lf 99740291179273090748661770) (lf 666609716570521612) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 61030076604459)) (node (node (lf 6715326495144419672198) (lf 12885426187) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 93696104703966975552176150) (lf 8412697187890150195264) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14966972615) (lf 8560036930209727168534) (lf 14966972615) (lf 14966972615)) (lf 7986667575)) (node (node (lf 2080595991) (lf 9150485864056349065240) (lf 2080595991) (lf 2080595991)) (node (lf 106115691405471) (lf 1117018059967332438) (lf 106115691405471) (lf 106115691405471)) (node (lf 12691900403601495359512) (lf 1044928579018358826) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3522835))) (node (node (node (lf 352267) (lf 3227975) (lf 352267) (lf 352267)) (node (lf 90068884478223274941366282) (lf 1116987273641639980) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 927851487757353094) (lf 134705744511064) (lf 927851487757353094) (lf 927851487757353094)) (lf 61029942616103)) (node (node (lf 10403094675) (lf 3342703) (lf 10403094675) (lf 10403094675)) (node (lf 1369129474381430800) (lf 1116992771199778870) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1053962173398212802) (lf 8560054939110678544396) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 15906726093)) (node (node (lf 10330573028832560988180) (lf 1117019160485757030) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 66524279136309) (lf 8043735289215570313288) (lf 66524279136309) (lf 66524279136309)) (node (lf 941365585509941392) (lf 909809594007109654) (lf 941365585509941392) (lf 941365585509941392)) (lf 136905708437736)) (node (node (lf 12953313437) (lf 9150566928849641881624) (lf 12953313437) (lf 12953313437)) (node (lf 4362592305) (lf 128658296356966) (lf 4362592305) (lf 4362592305)) (node (lf 999920078253801626) (lf 1044946171204288568) (lf 999920078253801626) (lf 999920078253801626)) (lf 3195163))))))
set_option maxRecDepth 524288 in
private def p39943 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20ce38382bc904b20cc4124f9380fa07841cb82d7044a0d541408825124221941ec4f4d8e0e14ba7a1c1e100ae0d547a1480380fa200a79fcf3f02b21fcc43583d89e7f186c7a683d8890f01842434803833e0a0479f88029dfb03bc2bf486b919e21aa40fc0d902e23bf2402c805103d3e463c6840a9f1f0d4477e4eeb85ae07841cb8eeb10370f6440d890f10cd223e436888e8ffb247c3fe4f8d8aae14d27c5c1f71f053e260f680ce9e673ccc1404e5596022d8c1c18bf28fb3012472a424980ae092205cc7d901713e1e0788f858aa6033a7c1c0f11f0315540674f7f860e033a3f3c8fb0fcd3df603f8f2c9ef721ec3dd4f798ffe21f27bbc4131eb13c4678880b89eeb0b447754f7381e23c4a7b5c87d111724844454f1385ba033a3e9c05301721f4c48f87bb00d2001c777487f81723c4c0a947d781721f4c3eb891f121e1eec43f8f6b08dd3dc602f82df019d3dbe25185669edb014c7b5c00900d13da61aa8efc9ecf0d547964f5d9eba13fa7b2c03101153d8e3df88269eab03642a28f549ec314f40298413092e11c27afc8990ad13d7601280ce8fbb1f7405c4f5b81721f4c48f87bb00d13d6636f84e29eaf1efc44e4f55893a1eb602987ac9ea71f4c05c4eef9dde09227a6cf4d0171241649189050e653d3e0298f4e9ea31efc41a406d80a601b27a7c03500c93c6602980370952019a77ec0531e32233c40f82470022001c77e4f1980a61f0c3f98f189e233c441264f4d8fb221a647d88689e971fbc4004f01802e02e478087a89057233c4154875921e21d2442c86d1109201646788049e933b8479b47d58faa02e2781c39701723c0c0cc4e61817215b473087d29e8f014c069808700ce3d163df87ca9e8703e40a8427d872e09f27a0c07f04f9216649188589e7f23ec4144f3d914221b43e84f3b9056233c3e747b58f6a22aa460c9231181245648b89148fb71f6c05c48a59246229279cc31706713a4618b839c9047208c74882f89e6f0c5c19b4f0d81c23c323f1c7e312421ef279ac557019d205e06f88169e6702e478088249e63247c4114f2f921e206a3dfc90f0f7d3cb602a80b91e26056242bc92510ad3cae412883305f93a1e0238e868f9324843e44ee59dca0bf277ac7331dea2352794c92110493c46788881a9e3f015c78f4f27817202243e9891f0f8d3c3e06a82a705f9205e022809c8f63011402381da8f4f205c40f87a70f621eec4418f0e9e4b1f5c05c47ad81721f4c3eb87a70f5a1eec43f8f0f9e1e01a2791c90f10fd3c8640f88cf11053c7e11282489e3b074410e4f1b882616f423b4f1980ca00140a84f178f9220ce49088329e2b154406747ef921e1fba789c7ef1e23243c3eb48378f6220da787c00908e13c360e8891a8fd7247c3f54ed980ca02e476c87ba9e1723ec4014f09896e118277ccef9102d3c1e0ef81509e0b247c40b47ff92421ffa43dc91f10f53c0e3ff8f0192421f52779c0b91de61f6a77fc0fd02bd1fc63f888fb10393bf60a880651df71fac77cc91f0f753bde49087e29deb24944814ef3848e3bc63d8881e91df248c4774eef903e02e43d887da9ddb0b9c14c4eeb844a091a774c10503753b9e17c8ee5817220c476cc91f0fa5246e025809c909b1d3c22486130b551ede3db884c8ef73b6442b46cf8e961b3c3bd47b58f6a246a771c19503813b86489883d924620f276ec7511db93b7e3ad846b0b7d3b7618e83429db71d943be4847924a211a76cc92510753b5e3a7831f02660d0a76ac5850b3d3b4e0a6835c8efb1d2c3be4907920e1cca768c80b114f245c45348bf917e24944034ecf8ec21e6a3fcc7b50ff11ee63dc88bf0bd13b362f5839d10bf231c469885e9d97228c764c925117d3b1e0ca839e9d8b17ac39988c3122e241a761c5bf1d83228c457c925115d3afe1d783b106560a5a75ec3391d77202c41fc917107d3ae62c385ea9d6f009c01486589d6b08bc17482969d670f0c3c74eb185ce0a52757c2e5052d3ab637f860909de14ba755c5c51d53160c2ce4ea7803600a422f4ea585ce0a5a751c3e1075d397620e8e5c9d43156420e84fe9d3f1d441df83409d3b061474dc0fd02793a665d68bb70d7a2ec274bce971982125465e4e979d12330c24c8cba9d2b0bf4749c8171d23247c4184e8f87760eca746c91f10c53a2e1e0878e9d1312ac2498cbe88ff018423f4e8780b6039c0c580788003002400280010a7e124c2dc846f02a63a164408e8391f61fc2740c4810d371a4c34d87489cff0ee418f83409cfb031c0164e7b80c2156423f4e798ab613fa73bca8f07762cf273ac0e703da062410e4e738ac6033a738c1030b2d39be30785348ec71d8c3bf456b8a7a15aa464c91f119139b60c280fd027d39ae30785388f031d2c3c04e698e961d843be4e678812399607683109cc7159c43d8e61923e226272fc7610ece1b6a72ec55909ed396e31b878e9cb31d4433c4e53882e394a72bc55300c212dc20a84809cab016c07584c500f1394e2888e518aa213da727c553097e11fa726c61707921e3a725c6170f1d39263758e4785d20a62722c22b0529390e26d86e491af248c46b4e418e7238fe3838e3d8c1e1e3a71dc4db0bdd38e63558e2e9c6f15d42be80ce9c6b04340da4e338b1e16440164e3186360f3c1cd4e2f84560b941304e2d8b0e17a2259c46b0965) (ReplayFast.packedGroup 6 0x41d614586f6a0e71924339507185160eb2837c897118941b618b839ea0d70c2420550698c7e1b9a833c55d0e4941962c285eea0c7015c4418f231de23c940068248a0c302042a488d2a0bf0384067505d8f161e34297505b8c12180282cc04d013d415e1cb83d8a0ab13ec27f84171cd5414e3e4887ca0a3104c24e904f88e241367bd8068a09707ac1089038a09307c40778f80a08f01542de89091d0a0562822c03701b212a403450438c9e1bd2820c045013d40fe17185570e4940f60828f96a07718ac31380cf004206d281cc5f71c6940de1a78150a06b07941aa8150a06703fc0f581c9036540c620a8fe4a05f12ac3bb86c69f3f1bf47cf502d836606dc08685fa9e570a841118f2aa04b1eec0344f1d81da409478e4ef380fa015c16b81e11de540ae2db8158a05300d40344fa58cae3e92813c0290202040c24386a78d421a9c3a45025881203b478681d100960ae404f8ff10c261d3c80c502385c20c42810c7690f311086210841f0e913c0e03f82d31e05407e1e383409e6701fc16983971e65407677c82489e870d547a187f1048d406e20d845ea03310243c750178aa612027fec1d11ff93ee615c8fb8a02b23dc46185e8a02716142f4501180c2033a807c2e30f35403618e8340a01712e4240500980ba07e406750079e8a0222802c7c5114215b2801c6ff0df1400638e87989fff19243384fcb85a2089403f80571e4a1f6c797882b1f953ff60c2821c9ff70d347ba4f8980ba3e227fcc63d0ccd3fde069803100c93fd60fe83f687bf0f7c0674ff385c207f47c14e7383fa39ca7f8c13f028e04041a04fef881e11ba7d3c1f900ba3e9a7f6c161005211fa7f5c36b06ca1d227f4c55f090d3f9e165867f0e1d39ce1778e729fcb157c23f4fe38ffa066a7f0c31707353f7e28480889fbb0d241fb4f6385463d8a7edc55308fd3f660a98e830f5d3bae0708eea9faf00ac2304fd58e961e3a7e9c5bd02b13d7e4698f5e90c321843994fd18b36046a7a5c1531e96066a7dfcfbf07ed3f3e20a84869f9b08947828f311f97091c140834907260fda7e4c67b090d3f1e309878e9f8b1efc0344fc38ac210542404fc18f6620ea7dfc2ef0f313ef647386c89f773e7404f4fb98a5202827dbc38913653ed617782bf8ac2033a15dc2bf0f160aea7d9c10310993cae1648f2b04fd3ec60ea809c9f5f0d447ba87f11e0d3eb617780ce9f570e4c1fc83f69f371efc0364f878f6e1cca7bbc0e50a4e02827b7c41508c53d9638082c09ec7021c79d827e904701fc150822310453bee77d80649eb33d8c0344f5583aa075c3c7441b883610643a44f5383c6234a7a3c0651df63c1a79fc5430ad13c6e423883a9e231614215859c9ddf192c0164eeb9f3a15fa1bbc04b03a23e6a1b7c36f0e820dda74bc24d1d133c8423843918eee0e42740c1e91e7d208e1648822924b015c777492380ae3c42490c0611d01247e0408f548f4f01643d3491780ae3baa13ec07f04f9243e06d8f6e921b02047ac490b81023dda311c54f0c4524262a38f1a920f01ec7a349018d763a5a47fc0611f0d23f603d8f6491f712b4744406980a601a2032c05300c901ae029806a80cf014c033419980fa0662123c057048d022e03d808a811b01ec046427f80fe09fa0cdc07d0335067e03e819e88e70164239447180b211c2043c07b010d137e04084de88df0164237447780b211da23ac05908e9092e02b824a849f015c127424d80ae09320acc05502b1054e02a815282ab01540aa415780aa055a0a8c05502a1137604084dc89c30204270408980f60222140c07f0501138e04084e2833b01f40ce48f7922e241a459c9171165236648b88d89127248c4494809924620223d5c90f0f55239e48788e69173243c45c4851921e2142409c90f10251f9648787e491a7247c7a947a5923e1e92444c91f11ed21be48f888881f721bc07d486190de2182422c86f1089203e437880e8ff721bc3fd48c791a6231a45ac8d3116922ae46988aa901b234c40648f3920223ca471c90111c5225e4808896910f240444348db9202236a3d9c9250f6523b649288ec90db21b447f48eb90da23aa468c86d11a122f643688bc914321b4450487990da21e2467c8cf11f923a646788e890ab233c42a4815919e2052466c8fb119922ee47d88ba90a723ec42947a992421ea2439c92110e5204649088108e672434399490392161cca3efc9090e651ece481873281f71f7c07d40178f66005a3d7c7af002d1eae3d580168f531ea400b47a58f4a005a7d4c39703c20b4c1ea4f7580ae3dd2783c0f900aa3c1a76bc3b91dad1d8e3a587629c9f018472746738e9a19ca1a2c751068938e602f8e3884c3017c13045ad8e9e16b2240c0610901057e02e815e82cb01740b2416780ba059a03cc05b00f1058e02e816282c301740b046718e9a19c233cc74d0cf119d63a686748cef1d3433b45b18e9e16c22d5c74f0b5516be3a785ae86871d441a143478ea20d1a1a0c75106811dfe3a5877e89070184241448580c2121273fc7511cfd39ee20e8e7a9c5f017c7174fa785de3cd2411c82304fd3bfe0f6805d030a3bfa7d2c6550059218e48f886307ad3e8e37f878e9f432104417c901105d3e7e32486f89f3b14a472d4f9b81c2027c04e821d0e0e0f0415e4f998e061e3a7cbc05d03da06240af4f95878a)) (q (ReplayFast.packedGroup 6 0x117a90cc5250afd47ae3b491ea916b1d3438188b4845308a425684af1c4d08a671184b11c49089e11482270f65485e3bc87b3122148564408f231d063c940058152a427123c65a46b78c8e19ca359c6b70e7a1aca908c7071d151cae398872b0b7d483e27786f4a41b08848ef520b88261372904c23b0cd145f63af858322fa1682827c015000e413a903c50108c9481601b8067086e480e43987bca40318f43314edf8b063b7a8ffc27b1ac5414e8298088a3fb1c143c751fb9f820cda8fcd0b721a147de7a882fca3eb21cc21a51f3849e1fc40ac4e4b8eca1dfa45ac3c71c95212e45a884aa3e3182c3c751ef822e3ce442188ab22a947b68a58f38a3d7017c02e83ed064a0de28f4c705216a0d028f3c60f214d4796030805f23c7191c35a51e180be01741f1836ea3bf0b2c4924f8f82e23e3a3d3c7a7049147763a187470461476e14e8297064a47661dd83aea3af103c246846ea3ab08848e9c2d9049147462b38fc59f8a22728e7c04501be01e28e6c5610901472e38c864f0d5d472628e91c7882e13da8e2c0f7037e066a8e1c7690f35470616780d51e4917de2fb81baa37f0fec17f51bd877a392a8ddc5e5033d46e60f482db07b146de0ef80f902b146d602a81e70fb546ce2128748830b06140b051b18bf239728d7c2d1049d46b60848166a35707940ac51a98dbe0894124882110da1c3a8d3cb6b0e2e2dba875c55d0dda109427c4e439c86435647988c491db23b441d4abd82c20de2463c7550eae1d643a987290e4e1e8c55e88f5118e2bf45ad897117c246641f186190c4e18b4315879b17b21c8c2f580cf031e0844523819516620c941db83ae957b2bf45ad897117c246641f186270c5a18ac3cd8bd90e161c8c38b80cf17ca1b8437184db04ee2e9c8758a7d04f62cc4520c3b721a9286e41d88450f66247432e87789327286c55e8993022e290255ec113023227a250dc9b11436045455e51a580ba033a762c31b032a3b120e1c5eb117e070a8c3c085230d468e1db878ea3431d9c3cc519f885e467631f8662a3371ca4395914ea3331da41f1879ca32f10b43618662a32b163431a85fd206642c28c9c1ef21f9464621790aea31f13bc29b51778c8e45da233c63f08ce1b828c6c32302520d0a160c3c90e0e026c160518b8882114c016518980ee06328c3c1c71da2168a8c2c04d0149460e64f8dbb092236f28c0cdb51b7e1b7c6e4517f8c7e199485bd0b711bd407680e8068a2fb228c45785c0a2f704548aa51798c9e1c5c37d51778d9619c28bac3cd0f353c062098f00a2e71c2c3cf5171886245be481916d915616728b5c27b1bb145a64558902a2cf236c4205165862a044c19c5163862a0ce28b0c54922bf1c4c46787daa2bb18fc332515b89b61b828acc63f04f61b8a8abc4db0bd13b4e3af8ed2a2ab160c2e4859e9d833b042cf51538c7e09ec8a8c4db0dcd453e2cf914d8672452e42288aca29318643ce51478c3217aa42ec27b073e1b8c479885ca28b236c3314d8d84f606546c650518a8a41428a1c8591091429e3a890a6a28300c40338f4511f944fe3ac831b06fe0ce478d835ca27b0134050513b8e4e1cb42df5139845a08bc3a451378e9208bc1d9513580fe0b243ed5133a17a0f2404f51318a8a104c23b8f6b09c51e9602b82210f49402e20a900aa25f1524209868908ed44b607c887ea25702042a388d2a2530b5c0f48f24847f088411f5127825e0d1a892c1f5075206ca891c0ed21e1146e307851b0f1d4486076911f83e2033a6f4c561090937866f08de9223b07bc170840707ed446e3618b9aa2331b0435e8b96a22f18fc33351158a0a140c66b511399be05cc66351118df61bfc27b510f8ac21e62886c0ef01c233721b0c53f092e413423a435986b21cac1b04d2b85960b3c6954f4185423d02885c6df1e55442601885050111441e3558260a20b077c07c8198a2070b841fb51019e8a021a7e8c0411fa143fe36f8710a1fb0b9c06750fb9d42397487cc6ff0ded43de2cd85da8fc7129c2cd87e300cd43d607a80f919911f8e3f1811aa1e7042c0dd50f183de033a43fc05510fd43be11182a51e8143b6328876b0e9143ae18683c10e0e024c16050e985920be44128f40a1cf19dc3818705014943961648223054209fa871c54d0cfa11c2870c1f3020a059a86fc55f090943062ac90c0a1bb0c741e38342a1b707d41d482e707ed43661d48eb0a1af0ae407180a0a1ab0f6c19283aca1a7370c1a78d5ca1a318f433250cf82560d0a866c1330685432e306878ea19318342d5414781fe06ca0a0c14700360502863c7430ce143162c6884ca18716342d550c1883a120285fc6d50efd119e33188d911e1117622e801f08cd42f607280a0a177013428e841708bd42e639e8672a16f211419b50b58e8a19da859c8970a1942c6303858d0b5942be45288d70cc61cb42ce50ad8b1a16ba855c44f0b6142a61df8346a14f0efc3c750a5863a0d12851c3bf0685428622a8676a13f1dec79c509d85163a3a84dc8a710b5426632486f4a12f182427785faa12b182c848509380ee1352848c1ab0bf9423e326802ca11b230c453859ea117112c29c508990e6226a843c1370b5d3bbe3268eeea10b16342fd50838e7e17ea840c3bb0f1d41fe1088201019d41f609c8342a0f704b42d650798232071283bc857100d) (q (ReplayFast.packedGroup 6 0x4b2e0f9810503694b26489883d114a0ce4963c7310b3d4a861f092a091f70c241624229845223ea765c58520ca3b2c2ce4f5f81ba3d7a962c83f11854b0e39a878ea58341b43bd8f36a57f191443052bd862e45a295dc8f711e21b9a95cc75b1de94ade2178eaaa56b15dc31c52b3889619da958c37b22c54abe2268538a55b0dfc8b152ab88b219da954ca5702322f5a953c1eb019d38c642c8e30a54b0dfc57252a384560b9414e52a18f3e1e743b3922aa53f1d843ce529d86fe030a8e8c0db23a13d8e06a8f629e0707847814f3383c23cca937c04124dd3b063ab8ec0a37f0b348df51c180f64702936c0dd05fd44a602b91288c431504310436181b60d82823c1e7208d415e1699056a07707dc81d50278ac2409a40fc2cb103d49263a2926c991b1d5c64649018aca240291cc701249137be07b8dee811700ec0454dd7893a375a91ad235247146ee0f191baa31f18248c751958c1a4652815c1e7205508fe01a823ea2371af488d4fdf81ae3f7a891c2e1224540de0f2903684fb0b4c13e490d8a922432485c5451215188e0f486229213016448449078062241a946c60b251949fe303927ea4a714f4929521f83ee487a867c3c7219d491e0719246830b07b40c250cd877e4332883c2ed220d44ce07291329f7303947dc48fd81a623f2751c3b71d4549c618f9270a1331bf484c45f783ee17da94dc12b21b94a660fb90389d6b1bbc75a4e4585ca391294bc73f0f394a5627d84f90b1a105c2d7509189f613e4015842321220a6a949c55d0f121e643cf873f075217f2948c2e90f3d4a3e34487a6a51b06ac2ff528b8f161e240d592898bfa1d1c1d9528780fa01fc83652858ac60ba406752838e820eb2940c23b055949fe0d5925ca4fb0c941b8527b822e455293cc42921911b6636c8780a4ef1b443b1527587c21e6a939c3e3238549c61dc83aca4df166c08e526d875e0ed41dd8eb49f6303847d8526b8e8a1ad2934c6490dfa19ca888d1110ded499e18f83b9075d11ce2078472a4cb0394051522b8aba0ba437887248f4f413c3d351af844a46ba760c583191a171c76051198862445a646c5c70b06170a5c0c60d0b5905ee0bd8c8c956328044f0843113d9240624b9212845308a448048fb8452330c47d8cc4946f2ac45c08119146d08a69158228972b2e6488c8b94a20300c488045f7821a17da931c0b7016a091c3f88156a4c3088416b8246a083037c820525f808e03f40c3813ea4bb16342fe525b83ee051a92cc7490836495e329802ca4ab10547ed52538822140c26e52518d2e4732927c0eb099201e2757c22b1d5d493616b834d12454406069910100c93ff60f680e11ff9010e02184a10cc210da810d02107ed47a61e291e8a4971bfc32a84ed0de9492614582bc9cc30b3406e8e60a48f0ac4922c04d0139324664881711a41422624f850901ae14fc20790891cc6475a921c89d0acd422624f8509007a035c2e484352112159a920c049098e01e291fce8b0439474e34491d2a47b1f2c4098240a477184c2d752338396027a914c5850b39487e2fc81b48f6b16143da521d8b2e1d226fbc5bd0a463d0a495c73f0e8e0de2061c0c300b624ac6fb816b02de32aa6fbcdf700ba016c649849b1ad924ae914921d1bee030c088805d00b618d4655818d195a16d4495521da45237dc24d805d1ada37dc24d805b1bee030c088805d031a18d470285bd12553d0e0f38f1d8b7a054a6fbcf1d018601740308d6902d6016c08892331bea063431a8f431bed486e2888e53243342c422f5213a426128c2548e24a42738442578e14a25b182429a4f438b6e24aa78ec06100b632926f7c039037e046a6f0c7430b5d0dde78e8f0d056a0dda6ebc495242536ae3dd806481170a9c0454d8f8442091a651c27b1c6125561de81b48a471fd44688620818712240128019018648a44aa8ca30a46183422f4ca380c2016c4b7c96f194a129c6f7496f893612346514955a452030c244806100b634e46558df5243612446f847b58f6a1672061c0c300be016c13549318932129465940c380b6030c64780c31262126c69c493180c234d2061d21d243248a43c3878b05e6031406180bb00c2017c02e893103a64064733821d055e0eec15b8169206625546b48dbd1b56375c6858d8f006a088416880d31e8e3d0c1a48de092ab017c02e854b093635b46e18d0d1bb236440f385bd00f6034c8964931818a018402e805b004200646528c930b7a074c7338931078a0eec0a29195206625544b78195192d4866244806100b648a490f8ca51956303424692191945487e914848900c2487c6fa8c5b094e48646f7521fa4521224248849b243e37c490cd2191cb548a60309229246748cc9188df4a47348e470984b11c2948e625384a91c4d48d6248849d09363872915c49b092e1274715521da43a48ac24d8497246a380291bc225124948d690e922b093618d4702466984760cf48b38668a43f487c6345233893648be24b8e00a4574874030922b245e48c62568df2a45f01846fa4f1f85a23c7a915c6352455486606380bb243148b638b9042a45701846fb521da43a48a6030805b194a32ac2498ca8a43b18d490e5227997e123465c5225802611da911c83705f144b6168912ca4431c5c3cd521f804a00643a7874d08c5487602d8caca437009400c85230b52) (ReplayFast.packedGroup 6 0x445e11d930f222d17b637090d50bd950be3a1858f2709495e3289256a8471d64a11542d8ca6095435a542b888616ba9fec11128414e5e30c939691b3236441f833d066e044439793fd0b5d508621485b0a4ff0fb4a10513783560ef41d7874f0b1a49fc3ca9136a8531dac12d865108f21ad2a13c2f305514466218930922313cf679e8566a84b2b649918b10a8470c541bf87b322de286c48883370cc21de28fdc31506fe47eaa10c7692661507e48993ff914a4ffc2cf48b38ebe22caa0ec383070227baa0dd14b0b454f5e9eb883a9167053445949038ebe0c54481535f8b024d7a107c20f019d5066218842f16f1505e2c1863f22dd505618a837d265d3c6e78d83389aef10ac6bb5413915648a2a08d167222d4d4e11d906e916722cc2f5506f862a18fc2c1875f0fbe236c9a9915c8a1741bc28547b98f722352a07c7090f1d4dde19c93770b8150368b485a2a81702e4466861ca6630c9499853a7877a009c9d3532584760c542c3875f1f824c92a04c75f280f0c547e05405862a0df408b8338a807161ca00c3150ebe23da26ec7ab0a92223426e53ff82220d0a9fec4290ccd3e8631f86e2855b08ec1568fa1067944de89b8ea4a7f7421c22193a2a2ff08ec8bf53f9907a1fda9fbcecf0ac64a7a9fac62f09ce17fa459c8b30b8115e62ae91b309fd15c62b88578a7e7435437042bf80c20afa938c3ef1d9e0ba493853f184764ce29a0c4db086248a476588a9031e23cc9a083b2a7df106c23053eb9d4a0ecc01393eaa7db108424353eb8056165c89c53e9886245b28a7c3150b0a453a9f3c75b0b0645ba9f2c46b1c4d4f8e46193bea7c304240b153df8ece1e6a9eec3cd04ee49c29edc0c312c54f6677b887ca7af3b242f553d5826a0d0a9e9c7410efd4f462298674a65f045c997476587da1d929e7c4290ce94f362ad84f8a79710ac75553c98d822daa9cbc70b0f314bfe97f9396a78f191c33a53ab8bd24eac2f753c58f6623dc41d889111e20cdc28682a50dcd4f0e30c85e8a767136c9d98e3a912f225c45453c183b6038405053bf8b0a38ea9dec01d0056117a9ddc04904dd4ee6222867695bf0e2456f4af58eb21d5457a4aa18c9a19da4d4c3150eb20d6a195c3bd075e0ec419593a8934f26fc4d389a9070626d2548cac115420e0c54849438186250a9d7d3a307594ea69d793a8a73711fc35949bf936e26fc9cd53b7863e41f29dac55b0aba4c9a9d9c5e92757063c9d553b18eb21d5c54953af818a0a5a9d6d3a3075d4eae30c939ca7530ef49d1802d274f069c7525365877a4df40d383bd26fa4d940d18160a74b0fb43b49330a7470cac196802ca7431934118539f8eb21d5c570539da5fe4e3a4dfc38906f60e1c4df539b95d20df44ea49b786fe0e2c1c489b6a5df4bbc29b539985ba0a5a9cbc3e11d7e0ec49cac2e90f354d9619283ed0ed24d941bc53938ac61e6a9c8c3ad1d6a1d229c7c3e10f394e364b28953125e0df4061538b882e13e29b9c61526e54e263b5825b0c8e1b3435853298ed64ca29c3c25d270b1ad435893838ac211fa8bbc70322ed4e063a6870323791d963b28325077a4cc699883aca6ff1b443bf537d864a0fb41d7537b864a0fb41d65379902e133a92cc76724b14dde41e88b0a67f105c27e48b39166230a950c3b725424cfa9bac1c903694dce09685b0a6e3044c95650c38c0e430a9b7c6070b1a4db622a85aaa6d72a0c5b2932316054da63298748a6cf012c071809ca6cb3abc1d64ea587663a941d749bb86fe0e2c4dd5363829a08ec6ac4ebd8e8a0eb20e2c31502260df475e81c4a6c31934339535f885216aa9aec37b14c14cde99b9116a6b70c941da516da2da46729acc583233f10bc8cf916da2da23729abc58526ab160c5ed53538d761e029a8c4311d954d3e4678882a69b184431c534b886242ba988c25b26214d2603b84d2a68f06d49a2c027052d4d0e070809ca5271cd439b86aea51716f467050918f124a2c9499090a68309dc834533f87c24a0a8a6d14d0b494cf64748882a6134c2446e41af835e0fc494b85fca5630c547e092b0a6770c543ae87b2952f1d5454b508f8cf219cc22c908ea6730c5419b5337a2ce0cf299ac76b06e94c2e3b5930aa667032410e531b877a06ac98d53319d5e49f2997d14d24f54cb60c781c0a6571dcc332532984b60dc2993c7610f314c9618a837b066d4c8e18a837b04760cda85bc23b0c7a0c541bd90b70ccd4c862c1859ea367108c8d9531f810a143298ec70b0d5d4c6e2fe93198e721e3a98bc31506754c562ae80cea6270edc19283db075d4c463b5927ca61f459c19d52a587124a92986c5510c714c2e12d86b4a61322ac2d25307884a1962982c70b079a1e7a981c27520820b12980c595036217f297fc7411d454bf61f692fb8ed21e7297cc4311d514bde19290eca5eb10742ac84f8a5074a0c3ce48fb878223ea979c6c315654bc63618a38a5df13fc2a88538a10f184c22b9086a53b0dfc583495b92ca254c1bd80c2929725844a5929d12b54bb642f839ea5d7191495d52e995ae1e8c55352e78052007c0a152e591e641a2971d14b0b394b8601381baa5bf044419c52dd8f462dba2bcc579019d4b6e21284fea5b30fb43b487a0a5af1dec7f052d591562372969c1951b214b463b386b8a2ef112c8bb52cf8c8e1b3435752cd86e6)))) (q (q (ReplayFast.packedGroup 6 0x39ba49fcbd7127e283a4d3cb5d0b922752459c3bd064a4dec1f691c314ea0ba445944e58a6a0ece82a84e51cf10a3619583b30519266e56f876d06fe2a4232cc5d10bae27921d9c3b313fe196410689a7133629bc2eb899e9337172c2e7899a934f2c3c4d38b870bae27da4d3c76d167e1b0c2eb89af134e29a44dc4b3f8f462d02587c5cb14ef173c4ee49ff841a26da4dfc9bf0b8e17544cf49bf94ee173c4ce49b7936e250c3d18b48936f171c4adc5d513f1250e2e789ec87670ef418f907d076625063d18b4316b617145a84765967e172c5a443b3863e29d41de86110aee18e4315821128620eca28ac5150f1d19668628940851b19641958e69051a1d942bb820d126d1d9630886390c4e08343b2943515b2250c5a389d487670ebc75289bf07650a36308828d0e8e21342d5895b27f50a365f3828c8cb339a4106865916c20cac49bcbd71286277c2e289fa8cb30c7c3a88b61126e196410689b7141d1b3e53d8a7f0b92269232cc31f14ea1d443b092710d9e1d245878023004a19624dbc32b16c21b644a1cbd7127f17245f44937a1224e9c1de873f28224faa3b2cbc917b617244ff432b84261d9419589430c221d1c2d585ad025a24fc19289b71b5a08ec49b83bd0e9e1844a074937864a26dc224893727f524fe3b2929b0656250c30887470b5624fc3a783bd281d24fe1928449127e4fea4a5c63f232d250e3b291eb226e0cac3b687650e9e18441de90910f1e1c244a1894112960e249ed51378eca47ac89b53238d7a2b4a8f5c74f0c220ef48f58943281d44de3b2874f0c220ef4a07832b25361d9489b8941127e250e53a828d07de2c3a4a0c611089215dc42685b10b1e184431c81d11cf214c249bc0c3126d24fe49f894307062502952c1ab0c01421e1539100941b1cfc2d549bf804643f228dcb73070e283a195c6110eca1d3c1de878f0e12146c14687470b5a16ac843844303920caa146c611077a29d41d688b3051a0ba43cd873f0b56421c22193a8916722cc587451b8c221d943a783bd0f1e1c2494d83ed07e22f9c3a3832d074a16b42d58167025a146c29286390f2e1df44df8dd9141a382436f8dfc8efb1d043be4be787e20fbc1f68611077a2c3c0118ea503922e042d8873f08921df44ad4b0f8c224c6c56bd4390c712a3620a8482941b2a3456b8b0f17ce4d8c50649bf937e4a92974c63f0dc14a964d38aab07022a6a94dcb610ec9433e35f8c0096c30ef49db4b4f81862592553c9130ef11d96109876494cf16142c18bd89167008c14b47658eca22cc3a3831f064a2a9c3d18b4f212a299a553c8b3064a0c7c3a38765154e1e8c5738aa9212a2d545e34ae5829a35b2553cb7b0ec9299e5538b6114ce2b9411d92a5062a16143ac83371086286ca094bc78c7e508a534c31522fd22ce84888b30eca1e8c4638aa916a22d8c5b78a690476161431f91fb178e2b9a459c7650c220ef43a890911166503a4b0c7a314d122ce3d188c725362dec1de8b6315ce16144598961283e1de24b0c385219e274a459d29b15ce2d8c4ae8a750ea20ef435e8b6b0ece433c9f58b5b12c2274c0c7861911652d562c2858316a92dee3d18b50927310c45bd47658eca39a41098325063e0c4c3a3909518062b64974863f127250d410689bf26460cdc19c823b022e2692991c9bf10761ecc8cd8b47022e275249ccbdb0b0624e2974cbc314f62f5457c8b531792161c9a950958c4e42528a3ca8f04762b624adc95b129141be2bb9092976b222c44d49818b0e22ca3b2c2130eca1da43b0909117e650d44c08b73168f0cc483749818ec2260456c4a75877a0fc40d183ae92c318441de8961263618e24c0c3bd06811d961de8765228e2604a1a92e917ae29d41f6933094eb29d45468b71176a2c3c21892e3264529d631f9341168e29d45d48bef15e54ba63b2914713020ef43088bd725d21d44a074b7b885e2dea974cab926824ba28a3c3bd0c221c247ea4b779d92451a540c43116ed1d963b28981286a2a043a88ad916e62f1c83753538c7e2fba837cc03151e2fa4a128b110c7e50225f7c75f280e4c8a5e3c3bd27492a064c0943521224e9c1de93eb28224d943a483ed0c762a04581c33116e62a3c5888be928125092540c3bd21224faca188ad8930342445f94939960650249b54765a1224e9c1de874b0eca4faca0893650e920fbc5408bc717de41bc49c897113024d4c4a7506f83461d2c84893f5286e1b6432c801d08c64ed25f7c5850e961d245f7943315aa0ef43a5936507de50cca1b8ad30db22acc21786bf22d92fbe011802526fe19625e3ca81077a42443a593eb0eca2f1c53c83bd274e42449f594110e9218ec5a88af7264a2f025e3d433157d2a061de90910e964fac3b28bc728762fbc837823b150141be5ec906f160150ee848943315954a46315879e96ef10bc5bb496187de4a441d6495b92b62582a1bd437287318ac83f54378f321c8483f54358b0a161c5e153f5883610949fa5365a7221e6a94dd29b26c950ce1de943183920d0a9dad3f5276a13faa08c1a3077a1cfc2cb80250836108c9fa939587de4e541d653f58c224c6c0e58530a63715ec2b980cea1230ef430881ab0c4e0ebc75281af251a4c6c1f78023212208449fa80cea7f71d1c9fd50d58c2a16b254ad0d51c7526ee4dd8a95070a26c2987d411066d) (q (ReplayFast.packedGroup 6 0xec153923d01155496013813caa4700c4043552181f2054aa8fc0f90335547638d828f0ded546e89c8294aa3307d41d4902caa2f156c8e355158bc606d2a89d1391d613d467a882f8aa2316e42ed550f896e4952a86c4130a8a11c2a85c03100cd542605e80cb0afd541e2a8938aaa0b06cca7cc01b29f1540e014801b0dfe1bf4230439d86360e72a80c37f136553fe0fd8164a9fb088c15090e8a9f733446658823199d53e601484609f2733546638cc9199a3e4c6674ee780fe0b241508ee6a9ef0b2417f4ce999d20d3467754f590f21f42a79c2b1046132560828c949d37011c74d54f1808e050aa77c559083a121aa76c67f23aa208447586c4a9d7003c00a8924a9d3105c9e654938dfa524aa65c6472995539e2a78714a9cb0f0483554e389de416aa70c6050c4e17f2a6fc0fd02c553760fc8164a9b7189498685faa9b304648b154d782660d1a8fbc0d923ee01a2a6ac31506fe4cba9e9c53d0ad142e69e983410f1642e2a69c64729a30d043c58672a99f04e486e44258e8617f43008425279926fe2ad84f68d9f26fc36748cb8c3a066c3ff88caa99b38cc2d550b9a1721dfaa65c6cd0ce553261df900ca98f13d42fd54c59c5e09b242fc85f0bd5530e344867f1bf153060f580ef1e2952fe10e860f203152f60f581b2a97703742b44017910a005a7adc0531eb552e634f900aa96f037417e85691073228441c54b586a23dd2a59c1e70b6e4faaa58c54b23ad52be29f94ad8b72475aa55c7ed1dee0472a54c0eb00b607f47c054a7883a3a8487d864f090d529617280cea9471514209846ea94312dc818422f85320a5411786f4a93f041490f549d8aa2145c932809f003e48e427c47e380661f8aa4dc4050f1d3f4e0f38fd2a933103c246859b0869525e07285510a2e027c00f84f6a0e71bf483954958e0241ce36b9072a927192437b525d8c0e49726f5c3551bd51ba637484f8a2930f348a4549181b201a2a47c6d30d65523643a8436a917193c83a4ebb9d760702744c54d04423a22a44c6f109f1521e2488e1aa90b18547595483862e1eca812cc9f0d1232923d2c0350f4a4092a40c3130f653c6e18a8f1b06bd51fe04f82c4a0e30eec838547da0ea0a2c75e50758e0241d2a3dc2e92272476a95ac60f256949b6167926ca0af078482b481f86a2207a8cbc3c7232d4a9630592a4a0f7185483d54298da650a29eac3c727a951e638392aaa1431c0c8505239877648e2045c0d50115463e37f918e8353182c0d454778e0a4d820bbc3b902ed061607e81849f7703947dd4e8180aa3a028b0c08122c1485617183109f9b0b447e6453380aa4852298c5330f1214c2a3ac34d24c151ce16687db106e46fa744c6891d12474a186c4a3006e019a182c30d060a033aa38c04f1d4e04faa37c04700f151b61e28340a8d71d9c391879aa8d30964358546782323ce2a32c3c50f1d518e027845ea8c30c8c1a1545f81de3cd2a2ecee328b73aec79c54598f360ba49ca83b1021606d2a2bc21b289d3b462c281150b3e3b447715455a89e1e6c3ce9453881651461719120a89f0f9c1f280cea89b155c3cc544b86520c9c3b591e50c8e462c33a544982da34e4655816b1ad9511e37b8e450d714dfe91a8cb726fe331280bd0c1202e14baa22c15b06e9510e39f8741021d5106323943f8ed6096c9c2543d81be0282a1dc64b088e19c2a1cc6790ce6192c22f499b93362a42a1bc7450e7a0dcaa19c64d2863094c11846a98d521d22a12c5850b45507e16887a6a83b16342c881baa5c307ac0dd4dd3809e050a6e8c329037513962728638968309ec15447658eca171c2e88b409b4f36bc68782a51bb536861de89f09b3f211448e87789a0b111c2c785ae99fb37446cf82a719f533d6970829496c32d846e98d05054a369a5b0cb6105420a9c67e4b6199ea0a8c6d041a983522d82a09c2dd0531504616e82e30ded503e16e8294a81309ec1cd4fdf9b5a34341538de2992b07cc0b04c91807a3f7a0bbc31f068505b6648817702da3252a03c1f3020a057a9fdc1f503754fd620b802c967f13f43258b3ea7d703d40a953db85ce0a729dbc42309ed4ed61ba837103f205829d4c7430ced4e9e2af8480834306840f6810ea74b05841b7537f891e32f25dcc60b0b2a06a45dc93cd0c012ee63058bb90bfa13e40d48e7ca6ab50d49aa8bc8a6d706942fe53658ed646a43a45363882a49c29a9c375268304243a45331892a12bc652529b8ce61d141a052898ce61d14325864d06860494016527186420c8c01651a9864e46a27bbc04d1eed46a6194802c8e530b648d4459d8e5216724e6d18d06860c8401649a7939a269a8f5c6151c6600b409385aca32f04ac1a351378e8e0dc2848c04f08be050c18e841aa117507457c4f338202040c3a44ea58e021e3a5f3c61721152f6e19483709773182c2fd4b87844a3cca5b0c5950bf92d1e1e486490e020a2c37b8b470356182c944879707612d1e9c086490e020a2c37b86f90aba13dc59fc4170ced2c3e3808adf879227c6308878e87bf0f741ef49a7934e2d4a4e6c9cd0b8e27342ea89ce93cf279c2e385d513e129be00c802500b6018423284cc94d3164c27c49ff8032009402d806108ca1342146c213051922ce56285cb15650a36459828c93ef157c26949cd9692173c4e649e793ce173c5dc43b38766) (ReplayFast.packedGroup 6 0x33547b490fd199e3c7c41088a110da52ec38785010dba13e28d6c1e903c233842fc8cc88ad310742ac8e5d09fe140436e85691fce227e467889e9ed30bcc1228f68a03b21b43894f6981ce1aec13946a18006003480e44798cf607c42af80610d561a5c6668ce305961c8c82480cf19ba039c64284af0d42336c23c8e7a8d43020429e87d288f31a5c6718cdd01ce321425786ab199a19ec0f88c170f2e335423c8cc71ed20d5466b95371df2411223cc4790d4219ec03091ad069254dc78287bb00da01a40b4802f02c204249b24f69882a1aac6638f69279a46c436e86f10f2e3e4a7b4c6ab199a0184a288cd1059614042888cdd01ba1e5c66a81e500c21aac666841703e2156c60b8cd52c4a33242fc91b109fe588c38d8f69019e589e0738c84ac4b33543558ccd082e07c42ad8c17031e5894b1191ad279a1bc4667935b072e2c8ab12cf69190a12ec23f5623a0621a840308417089a11248d69365021217d42cb51ad82ce46b408386a69ed3331c8898f68ac3b58746425621ac4249b4167867d0a7e588c47c8712ac4719f424a88e70f461b1ab10c67d059e14fc41888890e25587eb0e8cd09edb220c3e18f6d21c5587606e84970a7e332c01a9005a00a01a2b0dc267199a332c74496198926337ab0bc1f92c2e057c00d8cdf0926126c24c8cdd190a493c6715617ac2606246425615990a584e24d8cdeac23474c66c560f8d12103c2a68476abfb01e4260826ca13f427c7484d5787420f247584ced8a86036c802806c99cf12e49284a598b5a41ec0a34a13942632dc24b8e189427122c2488cc094230eecafe499993320a941508cec9333339c1518d56931b26344cc8a13022e28424ccc113022a29624c6c99d131a04644cc536b8c164daa9f9c58727e5446611d9118ac0f44546a24d49ac0e35242838cdcac0f14242818cda9f8b036c7e29606ac1b0744b05514181a64502b05c04b0289565e026874d0e9e565ab04c04f0289565e20b9596ac0f140c9e9560585b21f4ab01c0db095a15b47ab8066980b05146025585809a5612b00c87f0a6657fe009846eabfb3a3c0fa83aca11b161484685e8abf7042c0d9546f81d651baafcc46b0b0e16faafbc1951d9957d601a8f46abe7125c2458cb8abe314642f89516abdf136c0428d1aa2b719148ad51fb8eb247eaaf6c25b04e557ae0428119038d57a62c185c70b3d579e2c281150b3d579622790c72191578e38288faabc31c943cc53f389b64fcc2f44e4d8e0e3932909c7410e8a1aba287c0850a1d3c062c3933a993b1aec24e9212991715147804c898e8a19d2643cc89193a321c1508c8a993b0a8c1528c9ca4d71d0493555df9996198466b55dd8c0a1802aedc25b0d6a3de63a2837099430edc1d84c9b92123de48dd4c899912326c1538ca0aab31d9c3279558a11f1c0c84754d18e7a1d04a6855d9805600a419755d78e0619c2a00c58709b6500447886e0abab0efc8c64de18c2611546f090a0a6d31d9c9b455d389ce18942fd55d18e0a116c33b523985160eec91c95cf8586038c04f55cd878a0af2ae5c6d31cf556fe60a95bf18f13d167a288fc987b125c61e55c9871a2a92ae3c4e90de9571635c86daab871af450355c18aba17eaadfc49718e156f69918aceab77036c06c8c52ab7303d40aa424b8442092aadbc51d20b156d63d18b56ab571cbc19b55a790f622da548ca912b56569c08b89f8ab6701acad8cf7b294556be28b80e50aa215faad6c0dd05f1569e3a58751158e1754ad355ab8e9e2f02ad4c63d1deb3bd433155a78ea226caad2c24504dd568e1658248ab433dec035559f9176176aacec87b10e1566e29f8e639cc6528aaccc53f23a1565e28e8464ab2b149c82c55938c7a4cea829c0d729461414829559183ca4faaac7c0db061955ce28291d095231d3c3a895731781266e4cd8a9115f20dec5a9558d823228eaac5c25706e1562608c8a48ab0f01247b755858e9a1d3c7b755838e961d3c5eb557f8e9a55e42ea957f140156065228117143d55feabc86bd2afb1754503557b85da0bac3cd55798e9a1d3cabbcbcb2aeb1af45e75573958a083408c8a46aae317544f9549980825262515caa3023228aa2f6c4db0bd955be18b956d84f60e7aab5c7010c9e1bdaab4d19928a249caab3cdc71ae20d546f6545383e207ac9ce53f787c24fdc94f8ecf076e514a1d5c3ab25324e42ab2c64f0e2e1bdaab1c4230bea13faab0cf330059557e3a7935386e20dd40fc935302c141ae1e083e320d555761f0840aa6230fb4988555ba0b6496c2fd51758e1645d2aacc7170d5d3f5e00e8fd6aaaf1b4c138555580960292aa9c71724e5554638286b6aa9f1c14339536d8c264db2a28c56328a155362b1855b2085552e3b387170d6155263a68f550a5a1c1489e55478056008c00e83bd275d55167a88f4eaa87181430881b4a99b1854a66543d808a50f23dcc5850c7e10c433184db0f71550602785aa9d873aa42c18ec2a2af161c8ab553f8e020a2c1d883ad0e8a042c90f86f89d2b0a9c06a8e94aa7b1c0c33c553b81fe040c2fe55398c2a16ba5f1c2e928bd28265f18a090b922f42a9bc2d7049944de39f91369d2f1a0416b8e96a51f1534947553581a601a2a99c7250ac61e72a98c2e9053954be2a98484aa5b096c136552ba89e1e72a94c6130b61549e0778638a47b))) (q (ReplayFast.packedGroup 6 0x4412751f3801600348f9563b81ba0b1c17582e7199a333c6658f1f1d2658ea8dbc2c705be0b846668cd5044a0d5412787f1236d1ca62a48728accb331c1b38cd4ac4f589c3558cd90d32338c0688035093a01a43e180ed106e3344b31c2c92c7559863cb8ce0acbf0d9c0b39341820e4d02b2ec22305a2092277ccef900d1596e0af8cc6acb316f4945565783ce078c6638cc9207a5956b0f8c84aca721ec3f5965306920d9c6638cd302e2055ab29ce391c5e336433d869908ea12746715651a36e331a7c7cf8f19a5593e36e829cac93337406e96449ef70d446694f7980b603a4067436b893a11c47bd806c86cb01fc1698f2484bf057402e8169069214ec0c48c8519be593412f8cd90a9a59246728ccd05da033a12fc05d03123de466e964d190a02ac29d815d02d20d2412f848529de3f3c25e8cdb19ae338c2a48f19019e33943dd82ed05d23c146668f75199d097e02e81891ef2337466f8c85015605740b4834906d633942a4854f19b633841b2904904be33321b5c67b17c61aac34b8ccf199a338c8d784b106d53de605580b50a7e14f42a0854319b2336c6708ce529de514423c8cd086cb09141a481692c9e3384b298cd929de39eca5096510ed612f466b86b106ca3de2b29c56502ba05a41a4805d221a592466f56518a76057402e94ef2c9a1c8c067564f815602dc2a7854b19ca336420e94ef1cf6393c33d86ab0d2e12dc6428ccd19c6335c78c8ef904993dce16582d119a23dcc667564d815602d488680ed0a7e14f42a0854319a2336466d8ce119ca11e4a775649815602dc29d849b0a9a339406782e9199e0894123836b9df201b21b2c34919be0d9c1b2836b2c923332b25c41d1c9d592602e8169015602dc29d8c170312321401b84a700ce1eec7828f75049a333c33d919327da443429f8cd8ac8f05f466f564387f6334ab16c367199958ae0fd8160ac3b1e5c66a488384420b2c06e85630aba338466d80810a7e0164b0c961d11063c8c7788f25048e079c0f18349198e40f4664561d8826590c238868119c552a601a9050a517059c66352639ce64a2a912c54b2c5a33820aacf21199a05d40aa9263058e02a405980b705920b341678157199e33546728e8304561f047a78c85244a337424994a308ea336c33d86f104c20fb495141559102221474187c502aa055c00280a703ca079c0328cd519c2321417582672952338cb0dc62119b9498e7908ccd02ea498c64280d909363d3c3dd87eb02aa055c00980b508dd498e931826708da338a931c17519ba489405a854d0a96055c6728ce10fe60bb4b16886b19aa0fec1eb5225a3ae335c02484c504ce338c24c94a308de336c206921a9e4305d41658351244a08846c78ce524c620744108f051d0622143dd815502ae004c00280a703ca079c237806519aa3384b0c8c8505de58aa695c70b2c3634ac663826919a23c840b48cd32c824896167854d0d120d44126881d10423a0c442922502a93c86073924119ae586c66596412c1e1a244418ef123a934ae672961b01ce06249208cd72c3a33749278ccb003609a41338f9719a2333469583492c1e3c846c7561dac8a339407381892482335c207961cac37039c8d28cc70312586c920840f19ad586e0f6818902c2006c927961b19b959161348cd0ac87104c2a294a308e23bcc67286892c83099c6664ef3ac82469466381ed1de546962dc8cde9de7039c0c48161192a05948d2801b19920d2417182ef05d20bb49278cd119aa333c6668cdd01ba089477956418ac658dc670563f81ce016c7c480cf198e07c49454e6181b601a2310ccdf08db11b466b840f2c8111b6073961900b614fc02c9641001e00542098cdb2c8618842ae96450d0211b466682ed1f12033c66381dd03de33547308cd12c7e334c3fa877702ea22f42ef564581ce586402d853f08ea16e42da8cc719c207b40c48c95234a51447398cc905da334466a81e1199a03748ef5643ac82104c66d86bb2c3214fc2348ce52c4219f46688cd30eee590c23a85b90b6a331c67081ed031253fc0b095f11c96098c08485ad0d662822b21ccd30cfa220c474902eac835864b208ce50cfa438c44188e9205e334ab20c0e72c3214fc310847108de1a042dc85b5199a331c67082ed03da158c8d24621ac3214fc4408f231d062274310963f2c7a3342b1fc0e700b60b8ca28912319a6033c7c48ce119aa07ac66390f5069e3f4a310cf23113a220c7788881119a586429f856319c216d4b1e8cd11996098c6668681044209240598620ac7b03742b6561dac365872b1dc2a105f953de1fd94f6891f19f466b95df091e438c99e86c4ac7319f436f91312c6f16d466f56358ab6558a91bc07f246d58ce344854d1e463cbc2389631802a474ab17c0dd05b2125c94755078a22541ab16c53f2c5752a466e56298bf23a82b11c0a70cfe3c7c410886d0e1a1b7cb118cdaac4b19fc165821f001a00540038225199e0b9c14b829d053e0ea417e8cc9106a3c8c3df90e300d23364642962519c2153c0f1920cac4b01842af81fd01ce43f2386c67f05961c32906d20d1995581633f86a12c09588e0ee80b50ad215948868f69883a1564030867f059643f46678f1f10423c1443687bb0e1e1b7497a851119ae41147278c848ad319fc05a81dd05963374b108cd900c2156420e8569235a) (q (ReplayFast.packedGroup 6 0x7bc66a8cd301b20fec166954507aa0a7c1508ccf0726391281bc7f5110a11d2817c1f70f3940ae46688809fdb07b48894fe78b7a11d27d6c1ef02aa3eb403e81eb19913eb66428fad1f6b05c46694fad990a33547d68faf806a332a7d6c1f119c2153c0f590f505b601540ee8ed901b233441328ce319a640dc74187c100d63da62588cde9e4316dc66f4e9780c2033c87e82c705d60b846678ccd19a201fc1129669049203648ef88212c4621b42578fe719ba1b7c7b48cda9d270b6429d87129a5719f424e95a108e9276e2fa91112ac5259e1158ccf1996008c4b386ab2c4e498c66c4967805623ac8d28cd891d71584243486381520b1c0788f7111fe155c2a88cd919ca336c33e8263190a2156a548cca90a303b47c4484f8a7e00d42578e610f8a228406d856c8c43587c66c448f8a7a104426f446d84ca33421c8c4c119c50bee131826719a25884671415582aa337a0abc34f198d05562368ccb02aa335c17d8cd9091e055c671862119ba334c8178cd500b60e44663882583da47ca1c8c34f07210556236826319a2332c66982fb19b240bc66a8f2119be0624663834f0b720552247c2fb19b2055c671846d0c423374669805b04ae4124670848f098a337c72584990eee16d45c5448f88da095c17d8cd902ae338c3108cdd00b6335c2078825198e07b4247482588da332c66b82fb19b2055c671805b0c4233748178cd50692334c66f839183ca16e4b2881550fea334444282df2962412467042fb88da0bec1318cd085f7055c236839103123c848178cd5104a590c17d482599c60b3466b853b0abe154c2ac8ce119ba336c2988d4903d2128404089671ebd0bee2368ccb205e335416681ed01ce016c06794a504ae333c81e82a10446332417d882504f90e46236805b01ce213c67081f10abe033c7b88cd1058e52946678cc7205e33541c88cd3199621441fd82a1106a0bea427c46d205e335466381e510aa339416d82630722334c668884f069e0fec431485591d61fcc42a839188da40bc66a815719c6098c6698cd1069e0fec66f8175072123ae236902f19aa039c02d82ed0ac2033c0f590f51f6a220e1a78cd288db337c4758ccd02ae338c073805b1a56335c252846d19ba155c4418cd9081e276c667919305d233548248f8919c2331c2a583551d2d276e666815719c6220c66c868108da33746958cd7094a3c7c410888508e616d46c7488388da337425f888288db23ac666815719c6039c02d846d19b215848158ccf13b6033c7c481ef03d6331c66a8cc906aa245a4edc8eb199a0bbc1718cd519a20374669834d237e3a4c7ba488391d615840ab80e71106331c7c482e304d9220e475815719c634ac66b84a501ce220c03c95df003e47349e389db02ea334a441cccd11d640ac667856102d2220c6698cd11f5e0b8c66481eb1ef134ae475815719c63c8403b8d2b19ba11b466c8415270534ae0ab8ce31e42334c3bb8189198e01dc3c08d2b19b212642dc8b8a9a573c8403b925491d7055c6718d2b19be3c8403b88eb0956126466e925519b123ae0ab8ce319be334c3bb8ccd19ca19fc66591d5104223ac3634f2199be01240ab8ce301ce01e43ec84bb19ba11b466c4d2b82ae338c6668ce519ae337c2528ccb2bbe53b2441c2250596055c67180e700b605a40c48cc719a60d44b1f8247019e2074177885319aa0fec1c8415782ae3364695888319a9055eb2080e70982332c1228fad19aa0b5c1348cd319a20d34a3a83fb103a3cbc74188351e4233948159251199e007c15095fd05f2062466f964902ae331a790cccb1f5a335466994751e5e20d440e8e8304d233441fd834d24da33747908cc702ae337a790c4c119963eb466a8cd328ea3cbc41a826919a20fec9368cdd0aa63bce0f681891fd9055e6698cd502ea07940ab85b71b1f18d4670488384ce220c6664d2b99be334c81781ef04d23334665966719a20b2c6c78821110a34ac67282ef244a3bcc0738f2123ae331c66b933d83124902817ccd305d607bc073805b04ce338c81780cf19b24cf42ab961aa67b016c67286210cfa3374824855119c2337c66d8777093216d4a51933d0d8d123ea2f848f19c940be02d80e703de0bac067855319ba14ec1318cd101ba337c3bb84ab0ada227447386c9205e19ecaef84150976120a7d6c4c12c8a3eb2b35c4890952120420a8cd6aca316e40ba8156ac7f0b240ee81f103de07ac0f68ce119aa332466383fb072e0d3c87a83d510ce1fbc7da502b8ac2039c02d919305d233540678f8905ae07c40f58cc719c20d5487a8fb50fe63bc46c78cca9f6b40ac66f48839996334ca3a8f2f106a20744348e8304d233441fd834d05ae34ac6728fb5199e0ba444180cb03d607b4b1f96511991220e17480e700b62f8c66e8883019d3ed666582a105f2029c1eb4fad81ce016c0f78fb519b234ac7d68ce49f6b016c0739193199e332c1348cd105a2088412281ef2cce091c40c8f2921ca3ed467286df1cf6336ab22d6410ab2154c2af853b00b6039c0f78fb519ca591416c8ccb0442091466d808119c2337406e966b222a599c12388210ad722842b5566b9996088412280e724820624b338cc7048e3bc48da56698d0219fc66c8fb519c9599e1a48ccd19a60d4466391f383120592127c397033d00460f2805506aa47cc7928f2d1e5e) (ReplayFast.packedGroup 6 0x33547a38cd928f63394a54c02102ae517aa3dc05903c201f4054802102ae153405c88cd0f5a586c66e854d03c215442aa8cdb19c2179430f47ad8a9a0bec642961f092e09943d6867d19c53d1e0578367020e042460b836d0e9200a435288eb090e157c3d040af8212041c0138c1704c202bc66c836b8d4a1ab43a440af982e0424083802704c21a8c672867b020a33240548469015e05546428f4706d6078c670855b0aaa336c66e94a92c3d3d1e2a680f3004e40f406c8cdd19a215442aa826519b6338467184130bca1274238963910fa333c3ff888b2376326e27183932c9d0dae60b86a302aa3214672854d00b201f49e980b0815f305c0848107004e09843518ce50042055c06780af190a0bec0758cdc815f00840ab80cf01a2305c0848107004e09843518ce50a9a01640828cc900fa02a49e980af01633ebc76c40af8042055c06781e319c24434890961e8153009c60b82c7015e0dac67280a904c202c4663810702121a8a058cc9b19b202cc07980b102aa32147da91a502a5218e8d2815881630b1c010815701620dac6728027015e02a41308719019e1a64671867b1936336405b87f5110a443424a91a508e902a6194834906d6339405880af0152305c4318cd105920b346678cd50dde0d9c1b48749198e334c0868cc9244a05c47d78f4690c7055c131826519963214671960510c633721b5cc9b19b202bc05b80a9058e009c38582db059e3354668947b19b6104ca548367198e334c1318265190a338c0b8867d06d552a666c82610cf6558c1328ccb190a52a4671547b859e334464d80b1015e0b1c013947b04c20994aac547b81620b5466786f3059e334416d8cd5015e02a460b834906520d9c1b48749198e334c0868cc904c6332c642803502e23d1a64dc0af220e339416d8cd50042326c66d8559059e448c6684c9b815e02cc05480f319360d24a3d8cd506ce331c669910719ca0b3c6688ccb04c632140b88efb806a3bec0a851078052441aa3dc0af00520b6ca3d561ba21a033aa3dcce5220f1aac4754c9b89ae02c405782c70052006c010802702ae305c13091070c9e410c34f86ad19ca426437d86ff0e02338c167829519a24e8c47f82630e9233746658c851c6612bc01a8fc508ca335a058c0af058e03cc01081570162339416d82d5059e33546678cd125463abc1d483931992332c132830b04c6338c0678c8510c600d466e84af109e398466c87bb0abe15643fe8ce12376336a354d47b02b102c605782c701e6009c05885570ac2158c2ae8cdd19b2338466d86a904c20d24b0c8c9b198e16f47e9947b9d0a528a64dc027015e0b1c3548261182e0414084836d06ce3354a3d961a8d531c84058c0af058e00840138157019e02c414e8ccf0e4a589c66540b1858e008405780290036305c9d180b10e4a1a8e35186a8816300a4010801b27460e4c05782c701e6009c0848595021a331c27f8cc919b602c433d86ab19b259b464d9660acdb476475783b4816309841f691db26b502be0108ccd05ae0b2c66a8cd12246333416c8ce50aba336c2b08cd90826158c67082d1199e0b5c66a80b1015e0b1c07980270e3a0a741c983a91996332411091bb10021eac01a92249ee70b6467281570aae3dcab34c7930dde1d22b33c7990e7a1bd29e9d66919bd0c36244903d03ce078c6638cc9020a59a418687c511424f4c20e85592ccd59a60be8cd2accf055c24381610d2e05a46768ce4ac93014c0308541207a055c60b8f2511a61efc44c830d121e4f4c0b491130a0210742ac8e5d0bc6121cb2481650d26006c2ca9364ac93014c81e81571e4a502c3df85b7061a331c0b481609d2719fc16c8249104221b47495645897a3f6a945c02702ae4a2c33d964504aa3332b22d6450046055cb24807f0102333c66d82dd0ab2594607680ceac930b642a1903d043e2492b22c02303ce07946708cd50abe448ab16c05500ae58b466356418a86153466e963f91fe3362b02c15704ca338cb02962381da3dc2b0dc2d3199d58162b0884f19b157f61328ce2abbf150c16d8f24ab43333c66a87bb1e0a3fee7fd8cd2a7a740f42b28cdb1a924f4a7bcc2e31ef13cd61718f348013333433d8155190a334c24d854d02fa00248ea8cca8013208478288850f7611c4004806aaac709a413186b2a9db338c4278ccaa4c7498c936c2651999498e1348c85207a055c3448ce50ac60b8c3cb8cd5019e0b5c02e8f8f998e07947c74ee580fe0a8477245338a6611ba930cef1235d49562568cdea07b036c9124fed89163fba0abd22524aa055c0f68cc682af3fb40ab8ccd06aa40f43f98ef102ae33341aa9261199546fe16c9604a1eb44e414e4fad8c9e1bc43584f1d8a2215fa0abc15702aa07b44b3d1131909055e8df87eb12ce334c66a81ed02ae40f2746c0d92449259e8df87eb1d1a07740fc81f51e3a331c87a8cd91f5a054c6728967220d49560f78cd49e3b07740fc81f503fa331c87a8f1d19c146fe3dd91bf244b055464242ff859e0bfa8dfd1bf19c609946688ccb23e703647a751bf999600d48f9806b093a07b466c8cc70d563eb46724e8d82aa321412d8ccb006a3a34668826519c647cc8df87baa3e7019403580db0952127466e8cd71cae33628dfc3490fd640f60f681eb198e3c1c6644e8d82aa321401a834903ba036403287bb1d1a))))) (q (q (q (ReplayFast.packedGroup 6 0x150c2a685491e8e337466f8cd919b619ec7ed94a12c9659142448cd7190a338c82287c311d21b1c3bb8cd28ad33a349128353815e015c0828cc900fa02a47928009019a00a41a98cd92c2658ca1a9c48708fe19ec24487d2815f002406680bf020a33240848107015200a401080a7016a078c0f08ce119aa39cc0aa82eb19ca321466680af19b2093eb09928e815f055c60b8e9719c61a6c24340098212041c014802102ae305c0578ccd0012033c068835319ca093c66d860319b203bc4288cd10c3e121c23f84890ad21a6c671461f8042055c00480cf221a0d4c672885119a2150c06880af199a0414664807d241a180c66c824f19b619eca77460386a6339401081570012033c0578ccd0152180a127c35319ca00840ab8009019e02bc66680a9049e3364301c0d102aa44342f3d619251e3212127c35319ca152401081570012033c068824f19aa02bc6668109020e02a40148c17090e11fc33d876709121d24327869319c61c4c47c8f2f10a20924b128cd086a700840ab8009019e03441278cd5015e333402b8105199201f40848107015203cc0148027182e1e4c3cb874919c2078c1a98cdb0a8e179405c87dd1e16223c8dd83930bce0a7466792370cf61c922f3c6dd0c9e593a1a9c6ed2c4d00260578ccd00120d4c66782250a76093c66a8057020a332403e8109029202a407981570c3e33642af85590ac233843018cdb19ca078c2f290610dbe1f6c3ee89250dde1eec4018fcb1de2223c33f8f750bce338c85486d5159244fc5f8461f901633740578ccd00120d4c667853b00ae0414664807d015220a467285630aba338466d81e30bca02e4466861e9053089429d8105199202a48e98689104248dc44281e310523384209855b19b5202e0048353199e14ec060824f19aa02bc6668105199202a42a98fa70aaa33646728ce10d12078c91b4009815e33340828cc9021240f43118cdd19ca154c2aa855119b233843018cdb0d1217940aa8c8519be126c0048575171d0d4e29d80af199a041466480a906a6078c67085630abe15540aa8ce519b2337464286892c321e9a1a9c53b015e333402b8105199201f405480b90fb63c943ee8f0b1de23c8c447835319ca202c2ac855119b233743449631105314ecb0c847090170414664807d015214ec0578ccd00ae02e478587dd111e0d4c6728f251e4603041278cd501e6006c0138cdb0dde0a741c991bb19c2157c2aa8cd919ba1a242098f6108e23214244961702b601e2377ccdb19ca14ec03e80a900ae1f744478f250f7e1f6c46786dd2132179c2f28ce10abe3364344870e8bcf14ec014801b09c6138420984110a02336466b8461091212ec1eacc8506db4f4c03643538a7603cc01385610ac6157466c8ce119b617948dd84131935093e0578ccd00ae0414664807d020e02a40798027079a07841ea862329ce3c2c127853b0ac2158c2ae87dd19b2338466d888f0bca46ec20983971052138a127d4e71e160f54311810519920f340578ccd0212041c0138c17049e19ec3538cd906ae0d4c667435783c202a40798029044a0e5c91b8f1f033e151440c85e319b63ca427f86dd05010d4e38b836c849f539c78583d50c46041466481e1079a02bc6668109020e03cc014802728f658e41a98cdb2c0a0db473c8ccf0bc6093a1a9c02907aa58e43118105199207840578ccd00ae041c084947b29ce21a478583cd01e6009c60b86ef06da333c3c883971e06415c3a4819f06ae0d4c31d85e711ee202c0e346ef80ae305c36e87910e921bbc5c3563987aa188c0828cc900fa02a40f080af199a015c0148107021251ec3ee888f29ce3c2c1e680f3004e3384b1c8cdb0bca46ec1cb8ccf06da1b74b27c4e30826558ab1cccc92c0a589e27f84f90c1217f2b02c0570dba1bc45c3cb87199d51eea3d8ce10a96558e4758cd8a8f7305c4758cd928f6151466d54e787aa188c0828cc903c202bc666805700fa042408380a9182e02e4a73853f0a7a336466d86a729dd539e1ea81051992078403e80a9015e333402b8623017200840ab853b2c3551ee392924d8dda40ae3c887488c4700840ab80d1207a033c2ab8cdc87ab041466480af199a00840ab8ce507aa034481e80cf19ba154c2aa855119b2338466d85e52c6e188a414c6dd06da333a311d12f2056188a1eacce510520414664807d015207840578ccd00ae3d1c3ee888f0fb6233c014924d19c20f54344867f19b2338ca7784832c8a336c25c8cdd0bca494c66b43d58152539c36e83d4a49b02bc6668105199201f40f08f4700523fa466c86891f5349346694f478a9a152466c94ef19b520a63b3882887ab041466481e1079a02bc6668057020e02a401383d4905319ec6728105199207841e680af199a015c08481070152009c60b87490c9e0f561b68ccf044a0e5c1ea82810dbe336c91b80290042055c29d85430a9a13e466e8cd90ae23f6a1eac07d015203cc4148f291e161f540cf854d0a92178c66c8ea119b50db614e91d9052d02be057836706da00840ab83d501a240f40678cdd0aae15543d043d59e8e336402c8105199202bc1b38cd503c2334c0838109182e0db43a4834900fa02a4a3d8ce52ac6337429f87db10d60f541fd8cd104c658646658c85006a3d6a1eac1e10152009c7d483d5199e0e4c3779530aac7041466480af06ce) (ReplayFast.packedGroup 6 0x331c079802102ae034481e80cf19ba15542a88ce1208e336a05cc0ab19b2002466380f30042009c0ab80b906ae034481e8e8d19ba334416f8f711e6a3e0c130855119ca33841a4826519b6338c33e904686af0d5c0048cc70d360bac66a88830fa51a6e03e8009198e077c05480b906ae02ac66c80f3004e09841a4869a86af02ac66c802102ae153429f8ce519ba0bb4a2f40b9831e02e417583570012331c0ef807d0156336402a80a90e1e33940aa854d190a234c6698ccb0f7605c47a7470f8e1e337405c82eb29511c3e0c780b905d60d5c33d8009198e077c03e80ab19b20154054853f0f5a1f7467288850d32338c24a8fe72cc10d5e05580091d1a188c668826506ad02e605c8ce30e1e3a34236470f8012331c66a80b919c61a64672861f015633642a6870e8fa702ac66c8009198e1c3e03e81df01e602a434dd1a51e5902e666a818f01563364004802102ae1aec1ab82ed017211e629d853f2c3502e600480ab031e1aec1ab82ed0c46331c0ef807d19b2015405480f301723a0c30f886286af510c90986af0e86043a055c009198e01540558c1708f20d5c666869b1992077c054807d0d56339412c86ad0cf600840ab870e8e53154c66e470f8f321c4c2af886d019e03443ee469b821604341b543d985c20b9c6688ccf1d1a48da1abc009198e3dec1ec40aba44a00248898357015614ec014806d091211fa1abc3d90012331c1ab8cdd0a8615046728ce10d3633341aa961c86af14ec07980b50012331c3dd87eb02a60f6466f85b719c215a4668964d0f8620dc3dd8f05015614ec23c83d90042055c067870f199a1aac17594a519ca335466782ff079e0d5a387c4790cf60f640048cc70042055c1aa8f1f0d4b335487e8cce8ad30024663802102ae15a223cc02908f2121a2b4cff301e233547b88355199911e60048cc7015203cc29d855f0ab2154c6708cdb19ba079c040903d08f215a443f44798012331c2af8f2119c10f660048cc7015203cc1ec853b0abe15642a98ce119b633740f38081207a3c8479643d9805211fc004848907b23a0c3e08155190a1a94666847919a2444c746806c8ddf12f425b911319c63c6466b469b8a861a6a23cc15708f20b7cb20869a8d4b055464283d91d061f043f98ef1091202a435386a519a202ac23c46a5891202a435280688d4f5244352c007048d0f660048cc70dde335435280b503be3324085810d07b233340548029182e121c33d86a7049a339480e882087b30bac1ec46a58012331c07986a48ddf002466380f303ca1a960a8856982aa259a23cc009198e015405480f3005215a417182df05c20b746728ccd19aa333c0f2807f08f23c9481e8cdd08fe12f4671867f235e3bc425f87f3190a444c81a46938fe246ba2b4c02102ae59421ecc02102ae033c0048cc70052305c0f381df19c23324825810b0d250d5e0ab835719a20f6466685692c451a6e8838ce48c3f00244418cc68ad30d5c66883d9199a0b7c0048cc703ca01fc02a80a9004e14ec2af85590ac202e43ed8ce119b6339443488cf0dbe46e41a487150cf609821ecc009198e079403f805501520d542b4853b0abe158405c8ce119ca21a48dc43578012331c0f28055015200a41ab8ccd06aa0f6429d855f0ac244d4670869b19c90d5e1ab8cc9021a042c0048cc703ca01540138c1706d6187c066853b0abe1584130913519c233941a4869b90d646e230fcc1706ae3324085810d06d6187a349c36b090d15a60048cc703ca02a4014835507b311e443383d888f33cbc7e491ae86af002466381e5079a09dc079818f06ae067c2f186930ad211e466d8ea10dba3e4a23cc0f30012331c0f28357033e02a403f85e30d2615a466683551d02338401484870cf61ca423c8ce48d27157c2ac8ce10bca336a2b4c0a90012331c0f2805504ee15a489a88cf00521a4c672861f0cf61a9487d8cdb0dbe1c3a2b4c0290a7615a4349c6ab090d15a629d8ce50a92529c66d43578012331c0f2807f00aa02a44008f0b0f7e02e41a98ccd06ae0bb4672854319ba14ec00480291c9e11fc64284890723444c03643578a7600a40108157019e121c3558ce50a8644321a9c8011e5e089402bc355048d0026014835319ca0d5cab1800906a633941768ccd05de33541748ccf00ae3fea057c34d19a5015e004835319ca0bb46668057020a33241778cd505d2333c1cb822505c6334474680af019a01f405480f3005220647978f290ffe3c94140819f0a8a1b741c8435780120d4c67282ed199a0ba4667822505c6334474682ef19aa03340828cc90212041c0548c170cf61a9c66c8357100a09221a9c00906a6334416e82df199e33342b488190d2619ec78f46938ad22064004835319a20b7c66682dd199e0894b088009019a187e01484868ad30414664800906a633441708cd505ba333c1cb82df199a089405780cd015203cc0148f290ffe0a040cf86dd0dbe0e462f184ff19b50d4e1c88cd906a6333400480cd00520964243439186a633340aa8c8500a60414664800905d6335474680af00fa02a42a687db106e590c74682fe86a73a340578009019a0414664807d015200a42b48ce10a9e0d4c642861f19b21a4c33d867f07221202349ce8d246e333c1738fa919a9187e74686892419180e3e98f5b237e19ec01b8ce32016335a2b4c0290ad2)) (q (ReplayFast.packedGroup 6 0x15a60ab805f0d3252943928ccf19961b74872447786ae11dc2b2910c88ef334c668855702ae11c40678cdf00b601740308c85031a444c66c849b125111c674682c705de0ba41768cd5199e33341a683fb1eea3cbc41a82f90542332a236c41519cd0f6602d805d190a207c663435786ae334a1b2c60f0afd0d5e66f8e6906ae016c02e8c85031a444c3ba892e86af055c008435380c606c666986bb04e23a34668903d19ba03440ab805f05be098c7b88f3511fe332c642855119ca336401a8cdb093a104c05c88850f8a591c035410d9e6206c40868cce83631524236822b05d6020400482f31d1a06c471783672c5a331c46981df199244941d490d91aae0a7417dc701058906c6175805f10f6055c60b867b0d3e1a5434e8cd9082611c4b2f8cc712123384b0c8364821b1b7c086846c82b306ec664410da1ca332a05cc49d21c502ae0f48d8e815312f40308157015233940088272815302a466d8061199a3dcc25b8cd7097a12242a98157015623fc13940ab99c6333433f85490822321401b8157017e3a5c66a80ab199e0b7413940ab82ae089478f86df10323c14794888b0f760a04486806b07260e5c2f191131dd23322054cccd190a12dc66b8037097a338c244800902ae02a4672867f015602e466882dd199e3c7c78287bb00d605a40b0911281730bcc13740ab896e335c01b84bd19c612242a9806102ae033c47f857101a2334497a80690dba1eec444870c8153107403084bd19c612dc66b8c8502ae004466890450f763c14055857125ea1bc405440ab990a12f467184b719ae055c030801119a241143dd8f0505d202a66678f1f0cf623aa008c0f11e69002660b80290156336405c8cc902160434004853b0a9a152c2a28ce519c2336c2fc924d09fd0026010815706a63384008815919ca158c067910d01563364b0c815919ca0d4c6708155190a002466380a900aa187c0088357036211dc3eb415980220d4c6708021017233240ac8cd11f1633740558cd905f633341ab80a902aa179a0acc0ab19b20bec666835319c20044010815520923214b178cdc8023187c17d8ccd015633640048cc701520f640ac862319ca1a240088cd505c20b9c6688ccf2c763c7c66e8821110a44bcb078cdb1ca6335a0acc0cd0c3e0bec666835319c202ac66c8009198e03cc053903d1d1a3374668856905c60b740ac8ce5199e1fcc34492608c47187c17d8ccd0012331c05480f305de0ba466a8ccf03ca0d547be43d98c3e0bec666835319c202e46648009198e02a407985f919b602041ec862319ca0bbc66a81e51ecd188e1ec80b919920d4c67085f919b6178c30f82fb199a02ac66c8009198e02a434480112262335436f82e7199d0f66066861f06a633840048cc701e6029c81e8e8d19ba33442b482e305ba05646728ccf0fda222c05c8cc9015633642f185f91216336a17dc009198e02ac66c91a502aa321417d82df19a23a340048cc705d633540f282e5199e01fc05483d885f70d4c67080b9199204340858009198e02a40798027182e0d5c30f82fb19ca1a8c0d8826106923cb423bc1e52c390bee23b82fb190a02ac66c961f04ca53b230fc0ab19b200248d28cc685f702ac17d8cd888ef0d4c670802106cb412466e43578042055c068903d019e155466e43538172332430c836506ae0d240138353199a0bac1308c17021a042c35191a086af0d4c666836505d6002466381e7015633642de80b91992043408580a901e6009c60b8fd30fea22141ab8f2d00fe02040078ccf19b611dc1d4867b2546098437983690e910d5e0558cd91d1a188c1ab8cd10d2633921b2c353199a02ac66c802102ae335430f836501a240f47468cdd19a23cd416f8ce506ae1a4e33e95fc86cb33540558cd901e60024663861f1fa61fd444287ef06a633340f385bd0172332408580550152009c7968365001e333c23b82e50cf609843b4837286a71a6c66880ab19b21f4c672868906a602ac66c8009198e03cc16e82e1199e33541aa86931fa50d4e0048cc70f5a02ac66c87d319ca1a240048cc703ce16f405483528fa71a6c6688009198e079c0558cd90b7a02e466480a901e6055c1718623036221fc796816906920d5466a840701da0fdc0d3821c836302e46648029004e01fc0408ccf0362336a34dc69b24491c3e34483528d373a340048cc703ce02ac66c85bd017233240548029004e0d4c3448ce50d3601fc0408ccf19b60ba40d8c55d0de20a740d884fe8d37002466380a903ce02ac66c85bd07b303cc889887e86a7418ca758476817302e41ec8ce50042055c17186232ca20f646728009198e077c03e80ab19b20154054853b0aba158c2ab87dd19b6338466e8885082616f4b0c846e8173002466380b9199a3dec1a944798de213fa1a9ccd106a602ac66c802102ae11e46688e8d0fa50d4e74683d919ca02e46668009198e077c0558cd9015203cc01480cd05de0ba466a8ccf06aa0e5c1a987d3033e15142f18cdb0e3e13fa1ecc0b9199a002466381df0156336405486890a9a1c3c3f88cd11d1a1a6c1aa83d919a91fc638780ab19b202e466686890012331c16e8ccf234a46da387c0ab19b202e466686890012331c38787ad9ef60d5a387c009198e02e46668f7b0d3702ac66c854d0012331c0ef80a900fa02e4666868912450d5e0558cd90012) (q (ReplayFast.packedGroup 6 0x3ec05c8cd881f702a466e805f02ae3e1205cc0a919ba017c0ab80b91f02338205cc155190a584c2a280810152337402f802f1d1a055464280b919c60d5c67282cf01f63ebc7ad40fb82aa321400481570d2607a40f38cd5198e04340af87bb02d201b205cc413005e3a340aa8c8502ae033c2ab8ce50cfa3db405c883711d2221417f86c70f8a334c1c6806c8153017c0178e8d05e60554642805302ae03ec67184af019e14ec054869519b25884672869b0ac615741308ce119b60d243498081057e331c1b38cd328e6335215fc5bd0d52528c00288850f8a06c2054c155190a338c0178e8d0012055c15f8cd90d56157c2ac8ce519c2336c12d825502ce02a431142bf8cf614ec0aa8c85095e00bcb108ce50aba336c7b08f23113a58f207dc0fb19b2092601782f302aa595207dc02f1d1a0554642869f0bce332c67080350a8215c2054c1e7198d00be1248cdd19a203ec03080a9005e338c0ab82651996333415f87bb1e0a59748ea8ccf19ca158478942bf82aa321401a92551cc1092666880fb00c202a40178ce302aa32140ab83570aa633947898ccf05aa099466682250492334c6658f05006a1eec31a8cdf02fa01ac8d08470847f15fc1b2921081f700bc671926d005e338c11f80fb19b2055464282bf19b60c3466b849119b200bc67180fb047e0afc66d830d19ae103c1ab82d919c90c362618f1c857f3364017823f06ae339420982bf05b33a2466542bf82aa5852125d6130f4d08fe66c8cdd0a7e05546428497207a03ec05481571ee2333411f941f199d08fe0548155190a055c789805d198e334c6658351049503ee66c80a9005e03340638ce302aa32140ab82651996333401a80fb19ca47544108f05110a1eec0d88cdd1f0615446708cdb2c6e44ba0d8c4971cc103ee0aa8c85006a00240ab83570ac63374670903d06c2125cb2c8349049502a60178ce302aa32140048157036233346698ccb006a0afc0548cd90d121a2c34283d519ca0d5c90a8cdd053e40f424b853f24c60d4c7308ce10f761ef443d8f0510de2044a3a823f19aa0ccc16c855d19b6020420994a30f4a16ec2de96590fbe1ccc1a488f301f63dd427142d98d123394171867b02ae305c39286dd0e023f343c782af199d02a60d8867b02aa0b6466e80a92a5d0b660aa8c85005e338c66580350362333433d836d0ab2158466d8ce505b20c3430f8a8d19ad187e2518fc486db0554642802f19c6332c01a81b1199a334c33d81572016335c2518e610f763c14a3a8cd505c2404215fc02f1996334c0d88ccd02ae0db418382bf19ba0f5466c9011207a14ec2af855919c2336c040840719aa44a4797947487ab00bc0d88ccd060e0afc66e8155190a332c01a8cd3092e39843dd8f0528ea101c66a436d805e332c0d88ccd07aa033415f836c89c73e842f284e286db337481e853b02aa321466f803506d915c61b68cde87ab0f5466e878d0f120554642802f19c6332c01a81b1199a19ec0ab857119b201848058f1319ae0b0c25183111cc20b84ad0457187aa33743c6878902aa32140178ce3199600d40d88ccd0cf6055c344849724c633947308ce1242a1eec161887b1e2648ac02e8cdb198e16f4a5143d5836233340178ce306ae33941b28689097a33621b6c4ad20090c362af855919c2336c04084b919ae337c2448155190a0c34b244353844200d47308241102a1f0a15fc15706ae3394344963e836357f4017c155190a055c017867b0362333402f857119960afc66c867d19ca00443e942bf82aa321430f8728836300bc0ab867f0d02339466c82e3057d00be017805d00be331c66681b106a63dec4a64353805e06c435d8e4b12fe334c3bb8cde836300bc030805f00ba1aec93593350361092e12580351df106c6017805f02aa3214666805d198e334c0b88351031a249a017c6a719ca05546428157005e33343d68f13199e06c478f8f050f760db40aa8f69190900be1ea86a719ca055464281571ee200bc66c8ccb06a61fc223ec16902bd00be29d82df0012055c47f847d19ba1bcc0178e7d04ba4a2a379c155190a0b7c0ab88ff19ba12bc81e900487ab0554642815707aa33342b882df19961bcc3f88cd911fe187c66e47f182aa321401a905119b615443e9c84f19b90f563538ce502aa32140ab82d90f5a3c4c66781b11e3e3c143dd83d519b2153438643d582aa3214b35815507a91eb6749822119951c3624e87a68de705540d846a782aa32140ab801105c63374067903d0ac2157466c885519b51a762ae8f788d370bcc672856319c2016481e853b0456332c66782c91dca1a4cb2b469599a23a342b0855919ca336c34a822b1996442c66746958ab2336c2af8ce10ac23394746800904c21a4c9128623895e188a349c1e703d25992311c05301020b3c29d8f5f1eb6445401784151cf9187e2f38ce10a8240f4665803504ca338c25790048bcf157c243841519ae00dc20e8cdb19be12b47e2457182ae588a2b4c00902ae16e4663836702cd11de1658e8d0012055c3df8f2f00da1a9c0b491130692057a238c49b094e336466b855320150f66324867686af0d5c6688e8d19c6155c0ab8cd308ee122426484bd0986321466c8cdf19ae05f403684710f763cc443d8f0501de15a46668571199e2f8c7c483d9198e02d4a56457181de155ca5a8f89198d) (ReplayFast.packedGroup 6 0x1488680d102aa321492a806c815705546428faf0152331c66a81e502aa3214029800501a202ac7da8ed88157332c66a8155190a02a46638fb502aa321400580a9198e079400280d111063bea054c00902ae058410b8004801b03b4002c155190a001466c80ab19ba00342b08ce5005e337c2568cec805f05549e98c84801b0554642802f2226001466c80a9199a00340178cc703ca33540ab806121fa333c05787bb1e0a52d4669402f815633740028cd9005e02a466682cb02aa3214004815702ce05841a48169015e1eec7828247049a001c33d94ef1f9e336c30f8cd6815f02ac66e800519b20554642802f1d1a03ec0368cd70912105423f400d8156337405c800519b2018401780a9199a0b2c0aa8c851d1a055c0a58ccf021a335c01b84a301f63d6c3dd8081001a3c1466d82470ab243f40578cd4821b052c66780b9000a3364030802f015233341658155190a3a340298157082a0434792808119b6156406782e919ca056433d86a1032f122473d4159800a33640408cdb0ab202a4666900b12fa19fc671410d800a3364086847f021a02e40028cd9005e02a46668e8d0ab2336c04084830cf648320a5c0ab19ba02e40028cd9005e02a466682cb02aa3214746805300fe48dc89a8f250cf6233c3df80fb19ae105408690c1239a336c87f8ce4821b0554642802f01523334244847681f700dc2518e60815702e40028cd900c200bc0548ccd059605546428e8d00a6055c2a980fb06ae033c1748ccf00fe02ac79292370f7e19ec8228e5719ad02ae07d800519b201842a98157019e0bbc05540fb800a33642a9806102aa321401780a9199a3a340ab8249015643f466781590cf6395c66b8037021a22343df8f2f00ca03ec7ba410d8296001466c855302b219ec240840d021a336c672815700c2092405590fd199e1b7c05c84df0a0215fa0acc10d19b633940028cd90aa6055c030814b049202ac87e8ccf0dbe02a46668225017200bc16580091e3e2064794888b05020e4c2bf850109c2178c0cb81588493043466d8081000a33642a980b900c200bc0548ccd05963a340ab8249246e092c3524249805e02a466682cb1d1a043466d808102aa321405c8ce5000a33642a986030492338c33d847119bd092e05c802f015233341658155190a3a34029800902ae2494491800706920d5476c847d198d09260868cdb19ca001466c8553017200bc0548ccd059605546428e8d00a6055c33f8e9722c202ae0558cd4829733940028cd9017200bc0548ccd059605546428489097a11dc67188f90cfe1c4a086c00519b253bc0548157000a33640308f15005e0bcc672810d05e233542a980b9199a0b2c0aa8c851d1a002433d814b091212f43508f8f02ce180c3b591ad1f5a3a820a5c0051cf63362086c00519b2154c05c806102aa321401780a9199a055c87e8e97199e338c25e90c10cf60c3478f8cd71e0a00dc3dd9491094e337a05cc00519b2018401780a9199a0b2c0aa8c851d1a055c29d80b91f1e444c66a90fd199e043466e814b0492339472b854919ae336c01b90c100ca12f43dd8ce31e0a19fc78f410d821a338401780a9199a0b2c7468155190a02e47c78cd5000a336403085431ce63392124c157000a3364030814b19ca152466d853b005e02a466682cb1d1a055464280b91f1e335487e8ccf0cf63c7c73d8f050f761bba0a5c10d19c200bc0548ccd05963a340aa8c8501723e3c66a800519b20184739410d805e02a466682cb1d1a055464280b91f1e33540028cd900c2055c2a0854f0a8e33746728cdb05de3c5205cc00902ae0432002c00902ae02e405a8005021b058412f8166817302a4666824919ba02e401782cb02aa3214746824a81f70d24004815702d2052cb2d40b98d121a041ab8ce4800b092466e802f015233341658155190a3a3466380b90cf603ec6728357093a1c342a58ce1234a58741aa9537103a3c1474187bb23560014a4840fb82aa321401780a9199a0b2c746824e8173331c01780a9199a0b2c0aa8c851d1a014c05c8ce50d121534387897d124a248c4698007029a36aa05cc24919ba00bc0548ccd059605546428e8d06ae1a0424e891f19b648ac6678f1f1e0a1eec1c840a9805e0bcc0aa8c8501f6337431080fb19ba02a41758cd505ca333c16380cd005e0554642810d2972335c01b84a301710436054802f01f633741728ccf1d1a05546428ce3095e043466540fb815200bc07d82c705da33941728ccf05d6335417f8e8d05b20d4c41882be86a7222438842d985da33941728ccf05d633540aa8c851d1a153466c84bd096e338c66b82d920890bfe0aa8c851d1a122436e86df19b6541c66b803700d20b663e18837057f53dc669410d806a01a43e188372cc503ee05482e5199e0bb4672802f1d1a055464280fb19c6332c79596630dba1b7c41a8cdb0f7e541c8228cd681f702a41728ccf05d633541768ce5005e03ec66c869f2182043466d40fb81520b94667807f05d633541768ce5058e00bc7468155190a014c2a680fb057e336ca838e530dba46b43ed8ccb1056439215fc0a905d633541728ccf05da3394017810d9d1a0bcc36f8cd307f653ea07dc0a905d633541728ccf058e00bc0aa8c8519ae00dc24880b99d1a0554642806919a6332c3e183fb0542488a054c05f02ae02a466e8f1519b6)))) (q (q (ReplayFast.packedGroup 6 0x1c0c5f3428d8cb60a32195c65b06553ba62a2920a891f140c2474cc78e0e331a311c60f0c451eb602d87ac9dcb14fc7f640b9878a02e276cc0f124293a6e309942a9d2f1814ae94e93830e3a6a746c64f2a953a26329951c9d0355e4ac14e7d81a6542a730c0312a6938e60b794b29c4716d4a584e1380be5292708c60721091a960e886a48d4f07243534ded8dfa3ffa6eac1f31dd1374636a90b89b570394aca4da98c1a16c26d1cea72121363e1f794589ac30f1c9444bb980362ee26aac2c91ec524de49189369a0f0edc97f49a986fe26a20d7c631035d107e20a841f0b5d33fe070905899ef03849194cf5827a050402790c299db077ca904ceb8546548a673c3bd0792503a672c5511e39100e201878e99c717e473c4a1383d2457a127c24f1426126c249848d1969093e1278ce3094e127c65d4ce39c2212b4659424f849e384a670c60d0c71049e09b812724ad337e30787030aee112c2974cd78c7a1af42e38cd699bb10547844cdb87020f3c6694cd98e0e46f266bc6bf1d51335626a8fcf09a5334e18d8ed299a31afc95b4ccf84a60dd22a3c6d70a8d333621f85aa9997095c12d872499931da49be832507da4b32663c44b197b1b5c33c4c9b8dae2072649c25b06dd322e8619507210932262e88f10990b1c1c8404c178aae01b25f8c5cf15c92f8e3a790ca8d7f4514454468d8c7a1afc3464b958862160c08a9186849f093c7114b8f8e0a0f0418482bc970f549c2bf8638959304642d249d9823207024ccc23b21a1259e4b38aa915b20e0c54c496792ce2b9c1c48b1092cf0dec1bf8b7292ab033c317871d12aa1e24b3349558bfe17ec816873f0e864e3c96c87a121b61bea4a6c94d019e18c4a95494d8c5e4002494c71720861bec3808e44924f1da49da492589de556c2ca813f009e012c8c74923924619662e586589247248c2e785d516f9248e4eb85c713b1247e30985aa900b20144cc8cea921b05341af490b829a1a6a484c317067523fe36a8e4a91f309ac474c2eb04c1233e3db88308efb0efc3be48cd832a0f3c771907707391df63be8340911f136c54a86e0911306541ce4883902a1e72436c6ff237921ae1f08815271d0f6637e83d890d30edcaae486786362412431c03d086a53d404446658476235c41e95ab0cc92156086874329c5213e05686b0906b50645c1842d174520c631e875b0e6520a607694be90431b5c72c481f8ece18ac3908798903b112ca9e48198d7a47e240ac40b28a21e6a1b3c55b06cd202e0309362837306cc0dc81f70bf5201604189991aaa0a9c6b0480381060a8c67e47f3884211fa3f8c01d004e04fa3efc2eb1fe91f6e05f93328fa7038405147ad81ce464a3d3c7670f391e967df879c8eef1984035920308711ca607b87e28e23124482694a28e1f0204645470d8c1a04cc379c5ad0ddf1d1c1a246c79dde05b2354c0ff03691a9e07f81eb03691a9607086a18096027a34dc11306fa05fc9fc9162844b1e243c68225216a0d0a16ec0cd05c60b7488846958df20b0c2ae91c88017002c34986c30d822fd2349d0cf17f91a46314936a8d171bfc90746238e6a4842310c02b052a0a6c174924a8c3f0ea42fb46039dde19d22f3c70105160eec16145bb918e1de22b8c3db262604141b945698b1e50fa2a3d361231619e2285c3c524e20d0a271ce9f0dae3222270c6750cf21d143c58342890310c4331447d8f1619da23bc457247511c632386cb27a1103618e812f06890fee12d948e87ab19cc3c5900c872337b46ed83971b250db61e2834286d30f148064367882e13fa1b2c95507590d8e014801f02790d861b08115022e28721b0ca4302262afa1abc05f05da4c5217fc5510a2e13ea17dc55b223d00be0178d0719ee0a8467f42f194ae044c56c42d98f16102a168c5771cd50b361928dd08153512405482cd1a3e05e464942cd82e605bc64742bf8e9a47f212fc46b0d21093e50984a31979093632786490db5092e383857e8493136c2859156848f0b4491b422b823247b42d24225888e116c2d489cc82f71d44a324177889254a20b6c7050ced05661e3907c82af03e47a541558b8e4be20a8c18f20d9052e380828b0df104362779002817304ec1a140b181ca0272057c1eb19ea05dc07f9374815b1d1439e837081571c14a6540a982da05d40be817a80db0bbc878402f805e37541528da8805f0a9c1518da2801b0efc76e400b972a446c5d040098e761e3a002c6ff2085000e001800501da33441668cd50592333c1678ce50596333405b80b302aa32140048cd9015e1eecb29856919bd002600182cd19aa0b2466782cf19ca0b2c66680050182305c3558e3906c60da49f64003815200140688155190a000c88685410a8600246708ce5199a3e3cb0e4009801233640aa8c850a82150c6708ce50d56179a004c0050a7e4432001c02f000601b43e188370152331c0ef8cc9015602e4666800d19a20024665800b199e08ac1d4912521b24a8c6ab82fa801700140689662800702ac05c8ccd000600140688155190a014c05840038152331c00280d1017e0554642800902ae305c03f808100fa02b4001800b199e336c664806504560ea43dd90d9254606ec3f587010be60544a4d8fdc817302a46638ccb044202bc3dd8f051ef6091a057cccb02aa321401a80a9000a0344889806480db) (q (ReplayFast.packedGroup 6 0x253e00c8627207a24d24a4d58d170924f638b948a926b189c3cc492f87de1c7c3cd492da71e1cfc30292a10bf5247e09990b087371d9c3d38799079a1c2c1cd872f0dc51b4638b91a0852f1c0c735427d8032582c0168e33018f110c48f40c58d4a074409e8fb30281021e01d82a50446021c79d827c818703c47b8406181fa058202fd34102c10176382929a80b71bfc8f340238e021bda010c5d5022a3f7200cc01912ba47844a740198046006436c8988803300641c280211259008e010801912ba008c49691e1070a253a011c0231cd2031c4ae4023818639a44b98021125e016c4b185cd029a0184011846b222225fa011c93d12ba031402e8023130a0a5c012895904f6359202dc95d00be016c184826a80c3018402e8d7a849310bc31e8cd081870d240108e69271a252200cce69003201744b88021125a173c0618ae5129d030e8f0895c8177053418a9376804b0c7c6ba401992e600945a7895d018602ec109895d23c2006205dc97f0176084c4ae40bb92ba02ec063d1e112a502ee06280bb207624d431389770b0e18643ad863512ba018402d84d3099a1aec214844f12f618f477a8ec506263a8c4ac40c392ba46644a98219125e053488a4019926a254c4b68021125e172400c40218432257200cc05d004200640b4814d022a04fc6904025969e018402d9111130a009426986cb12f6030c31c8ce114dd030e02d806109a61aec2668429233a2354764897312ba186431389770b0e455c4b4844912da08648b685c9125d00965a7802501861b42012c0252222031c2bb84f912d215944c2876712ba018402f805b0d661ad48f284d10e161d0c31d89ff085225cc306824904264e3c2fd893512b23f2c4bb4c878c0e42b2537c60f14dd20166438b6102e62012894c53f08dd44962f184f692cb1d1c2d746d18da21b4c4b242498c32189c1248976a23f0f2404d87070589446e053806692bb25743d18e6913114456030805d1ad235b42da8d6ea22704e41e395390e8e0d0a6e6c5b91b85357e1a7834d1abd25564aa8dcca223018402f910d8c9e1c5c9685107822216c287fc5c71d510026380800921393f962c68e3490d70edc435424d8ece093438b91a11fca1ae2878c5872bed38962ae87989203240466194871c49433609990cd21cf1d1c5c04f058dea1be4174951a997f0b9c78c490192023c1465f50e3829a09141af50cf8c2a16c285dc1152bd142e682088170c1e3d32848c7390e76043a842c085000533c61508cf0a06f1c0c35b4f2195920464790453396861e8c5d0400fac02003c29945f58bea156c9db489fa06e054a389d047113e1c4a83ec54d08e91c4e2a182cf0e2541de1dd83ac975b2fe45ee8beb22ae2eb2831c4db26a141864e98b5116de2d8c5a28a31022a136c8464919a2ba236c48c85baa0af38cc2d74b4b8b0e2d2a21cc59b008210e2828c749209b16542c9802c879f2c445b983cf1679412e3d18b44a0931c1c16850478a8615b2822c1f10c7140f63ce8c170c7140d6b048676a03b21342248577256a163c7f484cca023052c2ae907495a3032c27b4a038c9205b24d8c5d70b9627e21c3c9b116d2280c1c38ad0a0171c0432b82890ded3d961dd828b1ec90d961b283b4a00b391477683709287171c4a150018aba52227a9c07d1ea53f1e2db8cec874f07d41d395fa9e933d243bc4f5f8e9e3f1a6bac3e1076e0eb24aac3511ae9253602d80472ac12156024846489eb25340c784f512aa0b9c42a8605019a01dc3138b8692ab039c0f7805b019e016c2798954929b13d407381ef00b6063c10e83e529c21cfc4a6482381aa208a3d6c361132a04644d944f581ce07bc02d818f0c161eb4800900509ea033c03682eb0c4e17f40d487430e8e1bdc3c587b1046200b24e8c5431ebd26c64e895c91361401630585ff0c021d0c3cb86faa00313cc2ff86011ce61d0c37d47ad8f5a13cc30286250bfd3ffe3cd94510f393fee31386389fe70f141a34f6b9dd23daca514feda8ae0b627f3d19907c620520acc74702b13f76218930909013f4e29a92450a5d3f3e08c8583086250327e6c36325293f2e2c38195111d3f262ae91c69f8b0a2432b94309f7f1da4313879c9f6b01cc1354faf851208c27d6c3c914ad3ea61f9946a9f271fcc35c4f8fa19216c48498f8b8b2204f27a7c5911e9d3e169b6874321413e06144865704613df606a887e9ef707dc0db4f17a8f20f2415990e72176400a6cfcd9f1e713c3e0458f171e1d3de636586b69eeb112c1ec4f7394622aa408989d29edb1e740f787a49ed30f243c687870f16039c91f485f832a161442f839c936b04644da4a1994320e245124f679d4e5822560d527043926d68f68ed4932f265cac0811502262b024cbc9ef132e04644da42f185e2283a7b1d2f315b13d86277912c9eb719dc25c86729e9f026409e4f4b8f3a3d1e0fa87a49e6b099495182ba9e5f41041354f2d9c5e098417694929e5743ac2fd4f21a2960cea78fcb670f462ff24e8c3890716274278cc7410e761d1c87a4f11a5e22932785c7450e821d1c89c92a32a621ac20dcc1b90c013c260918131005924a632789289917181c6454c1781de305a2b8c3290ae1015e16b8056861b15441864f05892a57ca781c3bb2a7d3bee36694d281cb0394a4e4ef98c0a536a778c54329752ee60138bb897cf) (ReplayFast.packedGroup 6 0x3d2600c95689e770064a954f1d80325332789c019275d0c1600c83049d9f0064a274ebd8032515a74bc019298139ce00c94508a8f00642a34d618032358271bc01927e90f7e00c83de9c6700648f54e1f803249c270bc0192635273600c89cc9c1f00648d44ddd80324e8a6eac019275935ee00c92589af300648474d658032462a6abc0192325348600c8f1299a300648904c81803243f261ac0192245309600c905e973f006483f4b99803239ca5c9c0191f05033e00c80ce971b006471b402d803200b25bfc0191c652dde73485329357046408a89aa969f32541b94b21863e51b258ec70702f52c6e4ac90749633189c84b4ad780322b5a436cc8510da0a32534c62729c229a42ff4b17915657a255ac8a306361eca553ce7b0d7121761898344845f39a4117423fa05a17fa117c22f0c4e14cc5538b97163e08bc00c919915da0c6c304821b0e7228a45cd8ffb0c7a15cca95944f047e1cfc3cf8a7129c2425c385818f10ba2e72553c94f045d29ce9a58aa6929f1814313894f170e28ee39f8ef8945300643b3881f2a5526d6302894e8e73006439a87390c4e3a5c10d952a931318f495c90d0867708ec08c8ed5115222b446d884506760cf4397932a92930e145534909853a54c4173879a9107193ca234815879a25fa3bdc1952bce197684d839c845f39a45c18533045e205435d800b0ece19745c98b21173216144da8f63156a2bbc4c48a730476220c1e18a3b12921dec0ca8909079a20ec5bb879c9107006400587671452220a537c8f31f4128a65cc86bb001626d45378f629313262459049b580321d9c1df824d072a2bbc4418a7306360f341098a3b032a217c30c87990da21c2c5cf863f10b9197600586bb163e2e5c5c88585162e3d8c4da8a7104762ad4576837f23f64fc4514865d25c52ad600c876707c646649398ab52bb6324ca3587171d4240c40fd931b20b926d65c8906b15da0dfc1098a29136a28e258bc0190b0a1d9c1df824d15da220c1e682131472065442f839d0c32216c36885f70c7e2e7255ac0191fcd0e561848394902b20545d04a818032220a537c23b079a084c3bdca3b12920654484877b073926261e08e3f00321cd41e08ab51726084c51d8949110606541f381b7184a08640a04815803208bc2998b97163e26245c88ab30b0a29bc576876907c6466430c881507820f0c5388a390476065408c85eb258a2422537c5850eb20dfc51494230cbf1de47a489130cbe42ba514c5c7171127fe0268fb093132c7c3a883bf172216141268aed063638f437f8707173a29c431f827b0bee216c1cf8195130b084c51c47b98e0e026c161471584b63a322fbc31b0eb223da1ccc63f09b61614218906325f245bc454839925c908be734822f16f1093600c87691fcd08be5c1822f049a1d9c58f8b9708622e445ce8ba10b0a18fc3d18b430bee1dc43b7916f06260c5c74f8ab28bef136c21885f6872b0e547f945f78f724e5c23345238e1618648d043959d0e09d2126cb9708622e8438a8b9a845f39a4117824d0e2e193c3b387990f3607f42fb93fb21e600a43a489bf0f061bd2126cb79170608bc36d800b1baa063c22e8b97086235e42188b911736480446e88ab11aa3b242c29065245217ac2d184d90b6e079c2918e38845f39a411787470e861cfc39c83950e2e25ec4c289290d72108412649858e7e17d43cc497baab23a344b8ce5d12510e565bc8b83045e002c36d89710b0211745cb84311b2a14cc5d08b9b072a1d5431e8e0f1dea0f8c18d8aec92e71e8c5a14971963625cc58b422f9cd208bc3c489710c9e1c5c9168e5d12f525c65bc822f17061b6c005845d172e10c46ca8b91163e06543088a38845f39a41178e5d12e2193c38b897ba5a2096c00c87672342207c3cd94570fbd25c65c18ba117362e5c41a871599ae2e22117ce69045d1a1e3c58340872f00643c59455061e3fb2117c22f16f245e422e8b9100161b6c5cb8b830dba16142188ddd12e2365470b84d912e60e5c1cc8e0f0f2e1bec710863b0caa0b5477a93a71c2a1a1c38a950c92e710c45908b1d19ae2c62117c22f12fe25cc3a587611d9e44e438f86eb052a1e3c0bd83c916f225ec51c497396f208bc5c8897312ff1d9c910497388ba002c36d8b97170616142188e0f072a365238ad34f0e290e5658f8ba117360e543aa95a8845f08bc4b9874b0ec2544c380817b245a2de44bdcb9717062c7c5cd8ab317121d6c31e83171f9d25de3ad863d10c125ce11782e716f225dc14a822d12f625cc5c8497ba6d21e0c916497385ce0a5432b822d08ba002c36d897b0dea1e0ca8d879512e525ee3cb9669186a31dc2f28c8092ef2de4380922d172211745c186db00162e5c2188d95032a2c7a117c2e7045e1e0c380951b0ece1d8472f879516f22e44005845d12e725c45c18431172d25c670f8e170bca3652117c2e708ba25c414a822f045a1e5c38b96690e9625ca4b8c28912e21d2c3c78d57147125c622e89710e6e1bd43cb871712e7002c36d8c77186a320463585e5171a2a045bf497185123a2c3c78d571f5a1e8c5144009877600224b6c28b1d7a052a4b4d18507b1258e30484ef021a54642ff4939970a24e45cc495d80324134a63802c8ddb181431387430e7a17ec376893492b300647d249538c0e163431395271df243247088f1d0c71))) (q (ReplayFast.packedGroup 6 0x41829e9d1cd27121c8c3908b2f236d4f46a498f9f276b1c7427b53af9e6604fa830c7a320c14eb691b862b1f654e9e32391e3082a4e129d1c6750e8a4e363b48379270f095c8dd4d798e0635e29bbc4552bad4dd62279362a6cb2acc3608ad2a6c71aec984535196fe16aa2d7c6bb0cea19e43a1864b0c9a1e2478485aea69f103435d90a507aa4d060908eee997b1c1465e4eb38c223aca2a3c78b0a8d4cce7e585faa6572adc56a84db15954c6e5bf92f29ba7040c6e953158e0a0b12984c6750cf21d0c90144e18d7619d427092ff8c96193492252f98c8e1dac35d93c708b6111c9c392b8a5e73c245c052f180ee09d20aec15d06dd4bb6a778530a1fb1aec9b0831d1cb219cc1a2864b248a518a863c455218e4db26bcc6bb0cf211146bc4bbb80ea3352597c76907ea43f24e2cb2f0b9e27124f4c9e92ae22eea5ded185287a13524f5d57d177a173c4f552e5887e38ca971c6050f1d4b6692e855b25994b46643950524b94b362c68607037203fc30052cb9ba653c426a52c58e9e16343a452b98e9e2dfc7bf52b788a2135402385b08b2b0fcc06743e987d20fac06745938b26165427c94bd0bfd491609d9244a54f184c94d85ad0b56110c784529b8c26163c5bf8f0908ae16c2328c6530ca1049e30a8743024e16b2328c7430ca23c242d6527d864a49f45a7966ca51f55042d65257992a4922911c1fd019d473691186bd118e495c5f0928f04324734a649322a39b1af45038331071642bc528811325362f3c8cc85712352186459c91cd17d94a6e35e8a510716173c50d857116714a3e91186bd24ae4a2e3d18b6aa513207c942cfa9246d49c612d876b07c646641268c93015a18b43c3805ea4db1e8c4e95257a4461b0c92b80ba94370c5c2c19467143608aa935c38b265d498e3d18b5aa4c346642b19272a4b31e8c5544fb79f6e274c1c58aa89f6f0e347db525784b61aec1fd8270a4ab1e8c518523b957e0e245a85223a44629345ee923b14021e8c5b394c9233215c456786190c4e2cd41c58113239a2faa926c62d2079462e8c58f38a48b04a4016523b843248928edc32507da4bf41bc862d192a05841da802723b548de10291b693d3173c2e389e8909f1dac17082e3109d48ce1949444a44b1e8c5b352238f4642bc5b35221864a0ef49be83ed192a0de2907c7230e42033a1fdc3fb2852096c3b5807100ea383c1b8837507e640221fdc47b0e420fea906c15b0059482e1dd947ca4071e242d551fd96fe031a1efc3df1e2547ee42389a8a3f31614a0d8f388e37183c58e47198e321c6c06751cb8e32472c2ac9042954f2a9c8214fcd9f9a4f328f6c31b23d709ec1ce51e7a2720a6a8f2c32503f607dcb368378a3c34b2c1bc43ab87c20edc3b4919924e60eac52051d3810a0e1484ac14d19dd41fe13d92ba845f06542c3822e96ef0c5440c4a958e9e52121cec4db0b0e065497685ee845f2a548a94159827205645c040bb9cd22ddc10c8b7720fe08bc5d089dd1472231c5c485cf212a2acc1c5811323a62bb4956839d108a24743bc800b0f4e186431380bb23ab161c5c851d393ba28e40898b89233215c430c8627163e2e448e6cf390b0e462e0ca93d6a12b27745d0822f1712183483f8a3916ee0efc12690a715da42541c2814d073a2a043b38207001605946b8439d97120f341f08b1f19a6212442c839d031e06548c58b90a37f1d9c84750959cbe42528ddd5330f353f9e10a8fe6a3731bfc7af51b7842e033a8d7cb7f0b593ece7d98798a35b163485891aba06653828d4c60d2162189c8d2d53b19e9464e3b38f830e91463e02f836ea3171634a705161821e11dc016515f86060c2c067515d817e0bb403c826ea28b1e7c0f79020a27f07b40b251358182032c10e51319ffe1e6a182c1a3060944bea3580ce9ac7185485885ad0b2243ca6acccef1ab20a946b14f6b8bca3daa896c4071f49448e4ac86faa24318b43d351158c5a1c943cf5111a7f606ec87ec62d0f3943ce97081daa15f0f0c1264d83998a05c46c150ad817e03045cf50958db6423e40f8396a0ff084c5bb50639c2e40c282fc58d212902ee3af80ba8f43391c77687a0a0af1c5c72347b987921ee27d0c00b0db6381a7b1c2711ec609b27c9c27104da01247b1c0e900f11ad635a93852bb21fca2b4c7430ad120d63a187471f2508be1178b771f4220d45c149ab8fe20d0a2b8c0af0ed24c4c8cc85710c5a06d2496c30f1ec520d65bb8835043224da41ac83516ee08bc8268219045e2ddc41a8213125a02bc1f083b7028228e44d58c2f1c7a1bfc68390571a9a002c3d3946b2077086c81d50578db6397c3d390518f3618b494c81b5065a4e42826c60f076e188c908938f0e7618ac3169395207b086c0674835845e2ddc5cb845d07c20edc54087671cbe002c41a8e1c925b08bc5bb8025804a02be313892c804b0f849338025063e21a4a368307015d40c63088ad6a05b038c05140198032415a7ffc01925093fb600c92a69fcf0064a2a4fcf803241427e5c019209921ae00c886a9f67006481e4fa580323ffa784c0191e113e8600c93f6824f00640934c178032305a112c0190449180e00c86028a17006428546c780321b1a17dc01905f53e0e00c92569e2b006478a401180320042036c01900d9083e00c820e9eff00649b24eef80323bba7b1c0191efd) (q (ReplayFast.packedGroup 6 0x4f4c7648a671722063c71d8b7894e31dc41ca9365072e0e545388d1b84264f22538c2cd0d822c2c18a837f179e1b0c5fa8a5102324f248a683b708564f4c5d84397872a4d941cb8a7119971db4598c2130a6529d639e8f2a94e30e5c5c1839507661ad41bf8a39162e2e221cbc397072a4d921cbc6c1072a0e5c1cdc7a304262daa1cbc6c1072a0e5c1bf8a5107662f3c58b8be0872f1b041668b0a872b0e54055839a872b0e543b683970a65271e22d844700590e5e1098397072a02ec6eb89c70d760e5c1ca80bb1f9a191c3a78ab3173a29c45bc8a39062a1d9c40f905119962e2458f91eb1721271e1ca86b5859a2bb2336d2cd21610e6e05d83958ee20e6c055839b0d8648941668b070d7619b41ca8acf0d6a084c52646b592162f721cdc7710d6a0e6c1cb82cd0d76271c7e68b31041a2f643d1877316de2d144e98b5b103e417c0a684fb16c6136c6b5816502c6041c53a4ccb8c1a4cc21d3c627074d2f663d18ae696631aec1cb89c71f9a0e6c3d1896116de2d14518881f12a64d8c04284fb16c6461426d8d1a938f0e6c36192248d6b1dc41cd83970d861d3c166876d0d76489432389c712ce1e8c4b08b6f16261d9c40f827b0d6a3abc6ec49c78c8e1aec27086b708b6111c3c589cd1c3e491412a82311c8e332c14c466d843228021cdc213072e1d3c82883970e9e18341cd83c325390e6e1cb8f111bae0e5c9a78f110432191c3a782cd0d761dbc3b9866d138e2b5452d8ab7153a26cc50e831b04f61d9c40f86b5158a09140a6839d06be2b2c424862710b223bc1cd49c78cda1d3c18a89c714aa285451e8995144e09ec3b3881f0d6a291c122814d06be212442c88c111de0e6c30c862722ae292a4e3c74f138e268c0898767103e1ad453e8245029a3c6a4e3d0e3062a1d3c04289c7022607140c786010ece207c35a82451e360534598819517b1271e3068a0b138e09ec3b3881f13f20e744fe93318c4e29a496283a7874e1e72871c3150e9e27848b28767103e20ec35a8ba7108e438a336cb0d14be2a644de8af115b6288c18b827b02260ce457e884110760e7447988570cda2c02788d3311e214d3e1098397269e1d3c828c3b70ece0f8468380af20a24e3a9a7c6bb072e3f3499882131e214cc61cb860d0e9e0efc94ec767103e4a727e6c64726ed3c4636182cd17f22c1c5428b351e220de4567827b043228048b28841107623cc42b956f073606543138bea9be72a641c589bc9baf13848548e9f1977111c1909244996718641cd4c9d993a375c65984a119752eee9988ca9093a37ca4b9d1cf04e91806306858d24ba18043128fcc872f2eec055897317761aec35b87a30ece207c1cb8b5092e725cc3b6934f0a654f4e3a693bb8e0638f24b9d34f12e617443d18773277625820d2d111034a189c3d253bb96de2eec35d93c70d6e1c0c9de8e7f053645ac5894cfb84f633ea9d1ca312746274a9a7c213177625cc35d93c70d6e1c0c753934ea7470454001804f027d4d3e35d93c7077e0d1c0278219027d423e131822892e7423c4b9908f17760b343b686bb12ce4d3c9d1908f24b14e8e2e88bbb059a1aec3d18ae7062a4f1c214914d022e08344e9534fa4b21db44b385d10c8e1e8c5738a31062a04648a684290856575c5a252f98c4e086c514529d872e1e3a8e6c7ad22bb0504001508fa11e2eea87ec2191329423e3b386bb211e1ada665c0cd273506e630281b8977702ec361922501761b0c5e58bdd0d861d9c4358b350d860b345838767103e2eec6658acf077e3f9e75e8a80999753545008b17149a0f0c7f34b17a8ce046458b884297772c1c1bc8385077e3f9c500466d8c4e0e6a1bcd29d159d0b3635d91cd0e9a1da416683790c921bf46f6943b08b6383c3a4936116fd0de68e682cd26ea0de22d7c0fd2c550de68e682cd25f20de435d93d722b90ece59c86c1163d0de61668769239a1d342d7845b088e383c1bc87050cda1d245bf825304620dc41f6900486f3473416686bb0b5e111c9b08f0908b60ca65bf8b80859b473435d92690ed2473435d8329059a532418e900d269e0d1480f878b0f1a1fc472c804f027e03f41b983f307ea0de41d98b8d1f6618ac5dd821c87671da418e8345269e407c35d900d0f163964027813f01fa0dcc1fa83f30f1a0da487e8e171f663ec41d948eb8d8229c2166c329239a23ac5978ccb27760b329c3ce790f310de631389350c0a3f2c83385fa859b2cbc47583290ed21e743cd91bb0c4e0ba412b82cd26b623ac59791cd0652332c9d142cd992a0b341bc4ccb8ed21d3493083e324e64e1c66593d29e571d0c3138f2b12694eee1f693a2857f0f2415f53a39f6e1e8c5a88b5b13a62aa48f78b12a2bb1da43ce879b23760b8c12b915d00364eecb1593a2a7a702b402f53878ed24e1c1b748eb8652473435d8b2f27ea01dc10c93d307e60fb45c69093269211044758fe922894fd619493d706521da435d91bb27a6095c0c4836ea7af0f8c9e4c76d0f464f2429953d38ed246ec3cd825724e30b8c13950618f462c4a3f9c4452bad19c618583d580e609d2194d1cd0d76191c1ea91cd0d761da412d86470e9a4f4c194944b26a50ca68e686470ed21d349e9825b27121c8c8ed92710e421aec8f180ab0eda1fcc23f93a7126e0ca400f92e70ce2575c4da87890f1644449e08b870c32) (ReplayFast.packedGroup 6 0x17435d881d1615239636287ad06760174472837f062a1dc48a68429121632f43d6837f23ce5362485c76d1d3210c469948e58d8a1eb40a082cd137a37cc39cc5d51a711b1602e8c8b0d76424c36288e50e721e8c4ad48e58f4608645a84739862a0dfc2148f108d8b0b343d1821915cd0cee3b8805d091219ec19d865b0d8a23943e49177059a02ac23880a50e9a322c35d87a30ee6242c0a087391486288c3d691cd062a45346488d4a8e730504055917708e2029439c89ed174629e41b090848e7302ac3d1874d0e7210a49e3490ba1260e5c214890b12b70864518490b8e722e8c8b88a788e73375c115831515b64144573433b859a0cec5218a2314aa293431f8a47072b171c2c1942286771dc41ca87390852256c21482cd14de1e8c3b98ab106760c546eb890b17812ac60a084290c1e2ac418a8dd713da2d441b08c2f2421256e3078c8b00ba1aec9a4846904321dc44638c8b0f4618e45ad8b510c323b0a39cc3951916017416686bb212629bc39c89439286256c5e047398d7601746459093059a1e8c3b987390676242c5e08be516b62f1c97c8a669217286c48589ec943753542c18bc714150cee4638af714be2bf45738a1b06762b6c0578b008e73183c38390490a5e024c558873919962d6a39cc81f0ece183c9088f3b1d9e1ce4316946b1eb9332e5bd94d513a52ac64638af715fa2b9c50d904d15b529be6998b06872b0e542148ccb1e121dc41668a6f0ee62ac2665c7711e120e542148773059a332c7958ab1862a2ac46eb90e992162f02795c7670782231c5838af715fa286c6eb8adb062635e4751939520753c2610c8f089a8b1d9c4da4395859a322c02e86bb0f461dcc3b88395212629bc18a8d3315620d844858bc117ca29f488c8ba694df2c1c5868af715e2297c08c9118872b332c184821902820a7c33d8c8b14de0c546998ab122ca210c48588ab17820e545d34ab193da2ac46eb4d3397962804a6a8bdc94df0b34463805d09122c1c5868af715e226f457e8119086249ac0aa8a1b1a8a34cc18c88a901ba1c4c8748a6e9af30f843d34c8ba1fa01745068c8b26ea56f2645c05d21fa4dd46bc805d21fa2834645860d0aee1d3c3b68b0b1e563a643848315234647ac8ea8bf90d7a2ffa8f5ca510d7a29328ead1d50d7a2f745428beb23d62cd28eaca8917c22fb45fa822f167143f602e85771af249943b9877123aa43f452d8ab722e228728eacd7924ca2e8c53c9171148543f66bc87710ee61e8c8ea929d148e28c4a6a90fca53b536408c91e79086203445595e914fa57ac5d351d59af249941668a5f14462bc48b8c0851a192c2e1668b070d7a2c2a871c1192bd1431e56285cf136541fe2c695dd216233d607f8cf4a0bf2bf42e789bc9af301742ba8d790afa3b3ca72503f8c263a2a7e6c555289935e602e86bb1af23cac38295e49e5701745068c8b0aee0b341ce8522941b183435d87671f6618b45c6872328d60bac50686b30e86543c8644f1f8e7e3eca291c2cd0f462d145b38aa916de2b9c5b18b5b0d7a18fc18a858709b64054a00852316d5322e3138c8a9af301742bb805d059a1aec78480ab197a553c6d5873d1af20c0c81f8b8d237607f43cc4f098ee2332e66582cd0eda3c7c3d18b4516a22aa45188ae708620c546eb4dd58eae1d6457e4d79a98a0aea68dcfe51d1d33ee18a8ada999b0b3457b4ccb859a2ef63b68966973b112429c4a0d8d661ac4a878a0c80332dfc5cd813d005a10fc00c4b9b8b5a33347844b058eb21d545824b91803a51fa0d6c3bb0052006c7898dd5050a06b40674b798d7a27ca598c73f1e752a5e3ac8a96873b1d541ce4afba9de4de2564c139078e444c1a18a1388a210fc70f49dd863645c24d5c3c7203e0d1c09a8e1e91d70374389472d8b0645a2360c54f1425199e19089aa87bf007c04e43b38e5a199a1cdc3b707bd0e5e9328bbc872b10c4564405d8eda1aec1ca8397001601741cd8ccb07360e543b6800b072e1d4435d8a390d8223ac5ce89dd16f202143b985331d3e1d1c3a08745063e479c33a8afb076527763b6800b1af20c8c74f85328d830e545cd839b872a1db400583970d760e6c02ec3c500b90e6e1ca86c107361b041ca8a8914a20e5c3b6800b17fe27745d880850d761e8c5b58e9f0e8a0c7c190867507660a6c3b98afba30a33ea4eec6c11af20c8c74f928a8d6b0c6c83f439d8eae1d6457d4397872e0e743b680bb0d6a1c143a7860d1d1614ca35ac39d0eda2cc41cb8b91072a0e7451c93650d6a0dfc3b68d1b11d62e745bc8645010a14cc5c4821913ba45940e2883b031e4cec30091d49a370e741ca8b9a97230e7405d8b91072d0e761ca9365073a0e5468d439d872a1b043618bf5072e1d3c1ce87050c1a3a2c945439d8d820e5452882cd16162a241cb8f2b176202149e4839d1a0e08640c781c5140d0e763608395072e29441668b0b17fe3cac5d88be127922a2404283150766086413d8a07073a07145f6818f0c013cae36086c317ea2e4635d8a718e06431a1cbc3950eda1aec1cb8a7101764d945c187050cf210a47958a3917220c242994b9187921c145c84f2b8d6a0c541bf8f118ee2375a53ac60514e9375e08c914c9723447c162809528710e5e1ca936514e20e5c1ca8b831a361ad41bf876d017628e4a6c853310762e741db80af1a0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x273e36290c88e73172c4e7432b93c20cac012870d0f462d9c5b78b5116b6171c2c1919f22da4fa405d8429168a1b4c837432b8656138618e876b04b60dc41ba81f902c203f4852438d871a0e0c1c289d28657278450d894316921384195922489c3286c5a483b912861e8c2708ae713a62d6c51883850e712d264a18dd5004a48945bd87a315ce2dbc4e98b5b16260e1431f85830636485a50dc7670f462b9c4e983851cfe25266ea80250f421e8c5b38ae716de274c5898b5b16c618fc18d85cf0b0e485a32cc8c70cb22dec3d18b6715ce274c8c88948871b2b9c1c689bc93031db45c089368ee71d1c74d877291cb26ac22191128f4316343138f4b29c11e5e92283468ee70c8492284771c3d083e3b38a810d5e0f9c1f28721041d1dbe1f780ce8e5b2d2c5a447239c3e0d02389c3bf0e8e0d02362c451087e49141944603861209d22fbc3e12375151e89f8bf086b32d5caf48b4c824f1c1c3d04125824e183435d8a0d0ece0494a348ad686770c6cab641258c2228343918ad680bb18041a283410242151a012c02500ba083419d405d804a1c343d1802500ba08645ff820d0d89017601282190f462dbc3b8877300ba1aec30080771cfe51b413a8b13282645ac4b04025804a17dc09280250f460b345fa821313a62fc45ad412586b233340128125157e2f043d18213199504961ac812517961af45e78025078e13863fb8b7a86b30494166894309c20d644de8a0113f2286c4d94359804a0d642fbc2cd0f46084c573435989c200943d1821306b22aa2271c81f23421c8c5cf44e1804a0f1c3a889430c22231c09287a30e26138c270821316ce2ffc5b78b5b0c7e21b42c1814d16262c7443385f712c222c442d88f104f632cc2e044e38f4623944e944e18f461c4c1e388c709c2138c5b38b4516de2d6c31f84310ece207c2c1916f06260c6c5899395173d138e1e387f689c31e8c1098bfe824b049401287a309c2084c5a844e18f460b341098aa915ce274c1acd4d516b5049601283c70d7601743008343024a4f543018d650222138416688c70ee61e8c3b88b7b15ce274c5b78b5b06b205345b58ec10ece11a4a164359859a138457386bb0c024f545ad814d06b2138a300c74506420c8c6b2867489c72d6c2c18645059a2b9c1e3874d0d760d0c08881252bd23b043018eef1152228c33e842908821d2447987b30dc245f4738831b09ae18649468b1286b3160c32282cd09c22b9c1e386bb0e821cf41a18675022204942148d652bd23b048b788a9114619f4340831b11e6211c3718359162609dc1e6954689c342a474f84e3026a1802012c05d0676009427080250ede1e8c3b9833b00ba0b3435d872d15ce28c44e98b6f16a204543cb8b6b0c8a2d6c8aa8583029a22a445187b31d8223cc423831b0cfa1a0458986e327ba0d623cbc7a313a628c45a88115103a2d143a886472aa211c49e3876712c2029404293a31e66000a270c44f09c11cb68548e9f09c61fc41918d64804b0cec3d18713004a28c41df872c8e270b3457389e1161500963b787710f46009419d805d09120b343068bc713a62d9c5b78bff141a207c6a286bd0c7e2fd45ad90450c722d8c0a687db043a18646688587130236040688d671d8a063c3898b1324ce1e5c6c24bc7877e1fdc5e34bff96ce1af45b54bf1870a2fc25fac16329be16445c04bc794de2eb61c282cd156205342e7913f1ad92ac65ee86bd17c119b686190c50b1a3be4336843f09f129beae18a008f430efc3a88309164251b478582bc804b0cec3d083bf0e5a00945e587f72ae91cb63fb91ea804b1e8419d83bf004a1fdc58540258f420cec1df88e5022a1dbc5378ab117f22fd40128645166a0c6c3968bdc9563045419d86bd17fe18fc0128b3906362f84396c72d22a929be19d89e1877e1fda4adc02909f1239650086bd140e1fde3b3881f1fcd1e8616687730f461dc44e98a3116a22b9c5ad8739822a45540a688ad0ff605fa362c05d06761b1419d82cd04321dbc3d187730ee228c45b38b5b15ce2dbc5a887671a8a160c31f8b630e72258473f8b1304f63b146ec86190f411ce6a368dad062619848b746c58c8e1aec23886751df618062208e1e8a470ee4589433b8c020cec291805d2b7a4dd40a082cd15322afc4d987ad070a1ce2300c33b0d89148e19d8c8b00ba0b3435d8a990c02183495b8f8f08921b144d98523158a4cac99f85cf029a35fca7f86388d8b086492c4601867628741668a9919162afc30089b30f5a0e142ea86c5158a1fdc45290ba8d8b2b140a6817e8c03231c02e86bb2692424c2348429158a171c76187a30c322aa410b8a288a4742c467a86008677148c46386bb06760174645860d256e4dd47c78b0b23d6112421f837f062a1b143b88ce10c324f3483f895b255a20ec4218ec90ff218ac5d68cd50d7a018c0c18a068d8b017435d93491fd23382291c05d06761aec645860d256e4dd47c78449087e1b146709045279a41fc463881f11ca148a4adc11102262e045008a0b13c227f42c0863f1217136c80a48e584363af489746c5867601749ba86bb1916183495b8f8f0892231c10c8d450a450cee19d86c5059a290c511899529aa291a19dc6c5067627b41668af70ee243a219dc6c50676017435d87ad11ca242c1bf94d9108622acaf4881d059a2f8435e8a6e9217) (ReplayFast.packedGroup 6 0x43b47c18f7e969b1d543ab8b58817302e45ec4b3f85da1e6a58ed093099a1c1c36994ef0a5d2b8685a83448a170f1428591e9068204bc6c74abb8c8a520a557c38915c12ab6309874f19092a962e38a72817302e496e450b8e0e0d0c28587452771142e1a1850b0e8a51e248fc74d13e121765a88b43168a32245b140b98f4602e2331c5770c1e18e4786818b0c4e198c29845478e8a0c8c190867707bf111422c802c874b1d04a9883a50f350f461e885d10b962aea1e8caaf0b8e2ab21aecbc10b962e0a112c0db00cd053e1e8814f06b902e648f87591baa08941ef80b90a8e00943b6812700ba1d942998b5116b62dac2c1885d0c8a11ac45888e1139b1a3c1a885c2923f1d646ea822507be02e40128b5116b63614489885d824e2dac322885c8173151c3b6891f0c1a04cc05c90ab0b6211548c2933f16b625842998a3116c62d142e595ee87bf37543ac80250eda0f7c4b38aa916a228c46c28ee129b114361d3874887bf18342a382251baa1d64012876d06b20f7c2918b5b12c214cc4a78967155228c45a28b630b96021426d8779122620f4449916327fa1432291c70308aa4db4550929a87bf151c6ea822506b218343a6876d0e0a3e145ad85332102253c5188b4516c608142e58b13167e065426d8a591b310d6622786d7261108965b3852306b208946ea8547004a1dd45a88b5b024e160c6e993e922da02ec5a2842900ee183c58e8577099a18e410b94ef1fd20f7c298485d914a160caf4890502222172291cb6706b208943ac80250c7e2d445ad8d850b06171c489891110ce148c4e6472da9de1332331cea109990e565aa872c86b308943868546844b1db44b382251baa0e545528a2d169a198c08c884311560d621cac225155218fc5a8839516b5198e5528a2d29b22d32112c76d12ce08921b6c63f0cc64d7c3d942258c1a1d640128225170216c42c0842906da2d9c6ebc63f1de90db618a8aa8844b04441b68b670c7e4674214822486db237c422916315510896088860d0b56160455483151f82458a05cc22501720db4682845b1c3d375610685469ba7172c9ac4d8f888a387a0bdc70502f536163bc89918b8e2d6a1bbc60d02ee43144268449034215dc7af858f19c241141bb8e790a61263e4c785c71321360638289f09aff2d445398b449af7111c70f47ad8f5a0d844f645478f46151a6b3ce2f04d535963ed8c249ac30b7c1304d338dae1c143008d328a8f2b9c5ad854713a534ce9ea8d609a57186467046878c324c120d0c57721924174b1a8ce082c71b5c22786010d0e3962083c16302ca041c0d046c7a1424bfc6f040b9878a4634363816d0e8a02e2645c7591915017636b805c8c031b5c300484f85be213a1f5c3eb23c921b630b886c99eb03748234ceb81a633aa211c55b08450e9e3a083a6999b169c6e94cbf86fa45924b6c3bb12d92ee60148bb88fe7192c3f943a5874a32fa665c58f1d351f5e02c87d685970b2c74a46958d2a1bda492c60912491dde01a87768e1f01643874cb38a9a34aa4e8c2cf13a1322e1bf8f1a93b703246c748cb83c6232a388c0370e21200e17988028e5305e439444238846276a52cd41d14b12826380923893d727ac5044b6f81b255125a4c0e12a911f8e0bc87e2964f1e8c5b3866512c12c8636686470cea42a4509c04f1fe125cea6f81630646428a4a4cff302762c8418489491426322c951897295031b349e349cd8c7e160ca4093fe8e73175c39c49c78d9a40da4e1c7030ce527064e085c70baa270a4e0c9c10b9e2c9a107c73f1069049e3a8820f078a38fc0934659860609aa093c20f28da1d047f98b21078a049c1848a81197e2732093c20f024e465c1e294d728da02ac3a08b21103e0e9c32c86d3138e48da32cc9410f46231c5b18b13168a2dbc5b38b5107322d6a093ce7f041e02ac09386d3017619647f98309196625247f9830919661b4c1e280ab191611745a48ff09967012c0238f3504d5322e1848ff302b204ec5098f3501c2027a5a5c707078a3fcca36832116963fc45e3c09916af0b1414e82c296971ee488f829d86060a724a4cf952546284a32cc949041e02ac09383690da619625a4d46d0e8a1d1c7f986d3135604d450986d31e6a1a7c13384272b5e093a4a4c20f28da1d040558369071a2522509d46d04d6473c03c82bb017e3c62195d2cd09f2032c0a392d8824f083c3a8832b1fe63a7c18481271e16273635282ba8657083c1b4832b004a26dc5a449c784b21e5e181826c874f1d1c1d394e08d6f106c02784648cb302ec01286588657083c35b832a8e43032c968432b841e0cac1e287510e42444c7f9946d02761d1c78589730616027c90182c28e43083c0558767065602ec3a889c71e1602ac3b389c71fae0f147c98797082a484c39089730616098c2bf822892e725cc15d49c78ea202e49f746b78c262c72195c20f065651b43a390c88657083c1e28451087e46343a88a13139a169c6bd420f86561b3432386750d6e1e2c381820f29ae53441a389c728c6105436691e304b24b3c3909236938f3bec3668600841f0cac36686b70f16191c33a87510ece271c8548e9f1e66013c70f880b088e083c09f49c786561b3435b878b201a191c33a80250eda3bec1908601138e24dc5a4c38d1c0d271e35b878b138d286e3a4841b0b4e518a4e3d18d138d)) (q (ReplayFast.packedGroup 6 0x26463d1899116a1051e4da894f040a1cfca7090e1028e462279dc3a7136a0d14795c73f23553bfe3b387170c9e46849ef87df0c5a1ac435c83f70da639ec17391789d830efc77f8b190172258c3d18ec124492c6605c8b1924491f7e38b87670da21f7c3cd4f1faa261e6a78dc7a313a6173c5ad4f159e3e432277fd1ad244a02e477f87670e2e193c36893df0c5a0fdc3ef82e70d7243ec8bc4eff8f463b06589839d15ce2d8c5b58bff16b60c6c2c3863d242d001637f87670e2e001477f95cb11052c6646387a31afe1aec5ff897b0c4e1b424b1c6270dda2c644b192969a671d9c77f481d8dfe38f2229c6d7103a1d441e287051a6632f4aa7947708a61d0c39e8b571d822eba788c04f0096327277fc64f21f239143584e9fa1823f0c37a4e958e025732715c0cd04c1386e8af826e9bf70954137477b967a295c5888a0f17ae1dec5f94b95972a283a6cdc6171f45364e2d6873f285d0c7e1e3831f009a43ca6c1c2fb0c7135ee00e8cba9ae7012403c4ca99952359e03a87d9208a08725ddc13b17750c46a0883109ac304ec9a84a05a33a48045024d5d88b635ea4b2c9650689354e36692688a73205ca3785389a934d9c18880f10a711c8699f94e90e424a526a1cf2d196e2e2e037826a863f0c8c879831f2782028405e81ba901732ec7b18b8b1015331620e89aa8c431d447d1450b8c4224c214ed1270a161c145d7946d06421d043a3829d1b052ebeae782bc885b10b45d78bcc998741046b34cc1aaee2f5a65dc2751ac209c265cc6ff20063c2c37a4baf885610bc5d7442d885a10bc5d24cb787b21bf471b8f04996b422c5a94ca98fb6399413582750da6098264ec5770dfe39aa5ddcb7f139d2e56588814d17d12b9657286db04e9057e0f6815e971702fc1304a138ea2202c8e780e9017e1df218fc31f1c3e18845094ae5819202f418843bfa992084c10c83be929b250c49f46c58e3a1e7a1dfc6c5077e1fdc3a883471d3e1d043a28321129a3c42362c3bf005600a400f86c5027e0d1a389ca8f0e26283a509c7451262387a4f0c7190d6525ce5eb8a0f14ae2fcc7688b3c8e272edc5eb8a5717fa2e545f444d397ae2c4452b8bf310be2cf20bacd9b1b2605d46a9447b819e2e3423d84d28d8b004430686c50e2616aa498c4ed200524a67868530920310c45eb439997ae2c445fe8b3d17e63004601875d0731202e03c8047068d1df615d82c50e0243d20afceff28c2057a356ceef0e91118e2aa857e86d7118c1b584b1094a12ac65a4667a6fe48d44988ca88c0703d4a5593ea8a6f3524b038d4288c70dac23184a7093e330a231ccb9095a386a213c02908c50046109801086d732dc1b584a1094633121b5ccc1095238aa008c011219a0efc1b580e717750dae3338011077e1df4301836b1d2a575474f8e7f24d209d4190880b1c3e02eca078307061e110c11495091e290dae3be86030cce00441df8ded29923a7c1a3827504e21d1c19080bb02760c1c187853704c20dac73d84f109da15fc480436b8c9e1d44213836b0d5a35cc18f951b0df51df63338011077e1df474a8e692baa3a7c73f8347064232ec71b86db12e62784494826a93c31b6ca07917892e71c0418490430d3209aa4a4cb8b1e55199e00883bf0cce183474f8347064204ec85385370efa110c65d870891f33c6c64f477d80221c4c8644667802243344a445379c3e2b920bec6130a6d05c63068e8a80230efc64e8011043225cc1df89e12992199c509827511f20f6436d405b80b6370c0b98d5a80b705f40b88d5c802308644b983bf06120c1ca64866714263a7c73f834707b21d043a2940f1fe2007c6fd801104c209c43be86da802349dc49b80bb26fe093c132801100b654226fdce7b27061bea33ec67d0cfe1a046fd467d9b7a19f46e448f9a4ee23e279ac3d91c6e3e7a78ac57f0aae3c548914f2b9bea48bc6554f1b9b7a125c6e04f199cf61a5c84c4f0b85d20a5270cc9590ded32de70e8e19095e32da6f5c04f275d372e02784629ae71aac6f443519b3a33e41528db4869b372c1a68deb1ad90d361a8834d1ae5372e8698dca9e1337a42134c9d843232726c1c7051e1125ce1df8751043225cc74f83470e821d1402393ae964300a400f813e93bf3fc41a3497392e608641df8667024e532474f87411e2125ce1df89df1cd22c8474f83470e8a08647f8893712e6013c0238675141e360c3fb800a92e70efc806897296430efc74f900d068e1d0419082191fe2011c7858b211e2344b447c4f0b877e39a4785401180223f6c35c4f0b8fee1b6a784c347025e39fc3a8850b262a0af4760c09f017e43d264ec347008e3fc2480cc9d120123e647c840a9d2b013c1a34ca9a46a489a5ddc07902760d1a577cbbb15dd2e2e5c58ca9092632925c5c49b24610b2e11082cb2b452bbe6578e03092e37e2572d2450685277e10c89df1cd224da4efce691d2a53244ef8b8b12e62b945774e9ba9ba53fc3ce4e95877e1fdc1df90a91fe2007c0278047090636666cc8df09c1b1c1c91f4dd585c61c926e9cdfb1b921a047064d99995612446fa4d8fa3d2284e5098346963b18f47ee46638ed226d21bbc0770aee2c720d0c449034221341bb81771c82198a6c2cb2f0ed218146448627126a08fc2ae84f914d200a40d94c8987da3efa5acc7691269068622481a096ab) (q (ReplayFast.packedGroup 6 0x1d440588369078a02e43808e3d01620f141df836901721c041c6922d0ece1c5c49e840d1d1a55648e5897b198a4c0c18584f11ee1103605883bf06d202e4380838d0c9e1d9c38b86d3081a0994553440d81620efc1b480b90e020e341e28ff30e2e55ac143893d058a103435080bd07ee4f7a206c0b1077e0da405c8701078a1032278c63123410e363a880b1077e0da405c8701078a38f40588369077e02e438083c5071a10363a889f0871b02c420683c506821d147f983bf06d202e4380838d025e1c8c1c7841b840a457a1c6c75101620efc1b480b90e020f148658341074e3fcc206830b0d420b0c13b83211cfe277c0238cbb0d7626441c68d7e881b02c41df836901721c041e282c519863a521c7c4f10e3a1bd2131ca090096179a09fc7a317fd04e66ae909b0229049e1e28f2f262904563d1885c816304540588d53024d02c608a840d02720e3c806878d0f160c7480f8e7f214a04fc33b864b136e4bbc02580b1013a14bc06092da827f04541c790a50eda0b3409c840d1cfe0c743b49005027e0484222804f1dde50c4016413fa14a013c18e87690d8e326c806878b203e1d446f5813f0cd603f47b1837307ea1b1c64d85010cb624dc6d98ddf0446106c13191cf1bce48f468e441b8ea220a413a440d822a0e3c852900d0f16106c33b8597081a4d022cbc139022a0e3c73f841b201a42943b4831d163246ec1fa878b154219dc72c8821200a407c1df85972aaa1db4030893706ea09945b089608b2f192c922441b871e1da408a90a5063a1d44027841b0b2e04cc02e845e8b2f0e3c18e8115201a1d443b4841b214a013c58c901f0f1a0efc2cb845f0dae359c73282748b2f1d4402781290b4e1ab209cc115071e4294806878b063a407c73f83bf0ea20f6432485a90d8e11143b4804f0e923ccc09c8253106a08c42cb8311248e03c47b045a98ea20c7485283d920e619243b48a1a871f39fc08a85a9116a0e3a0d8c03503610e3e1df80b9022a0f642d484591972111470f8345024204e4391878d0d8e19243a8879121f238bc147818b071d1e4605c86491d8a1444277879116b13b1638e871f1f3e38bc7628073071d3b1610280ce99730efc08a80b907b216a422284591c3e1b1c93486490ea2277c1a2878d0fe237ac7968cb90a221e4487c940f052a09ac05f92408f231e4431c4e7184ee35722d4ce7f0b51395622392449aff16ec48988591abb1e8c5ec906116c628c418d8ec696b3106c90e47a58e8e1d047828417074e13dca8b80cb0f4916a608a83bf01720f642d486490dfa1d444d5901f082e10643a08f048b5304541df80b90c9241cc37e83d90ea22d646ae8447068a04cc2d385a90e92253c6a4cd491ac32e1c0658ac09a931e444df86f48d8b13dca8b86c496b304541df80b920e60f649de8ea716b20d140278f35196f38dc14a8c998e3e42625acc3bf0172045483983d9277a3cb475386490dfa1d443a38741196e01241358b4fa82239924e9c13b23fa4912285c769124e3adc9a944d189a2199c05d413992b2142c0164115827204541df8f1a8de704a409d8751005a106c6b041398272274c0998edd0f1a1bca5a1c81f08fd0d761ae8b1d8b8e17445c44b198ed20fccac549d3877e264408a422f92b208bc3a4802b1ce120d61ba925f04d508be4ac802d23661bd437c871f0529045609c831d0ea20454117876b04b6049c32787492abe04cc37746ed8a72352413a438f9cca09aa117c11502720c7411783b91dae0e3a117c6ed02720c7408a94cf214a04a40998835077e214c91289610f4641845ad92dd16c628c41178b4490a742940998129027640343b494cf063a1d44429924504a6249a492c6db1ec5214e3c58443236605f4058905c906b1da496292cd124e094c98346ed8272045418e8751214a04ec09481330d7f1da44ac87492abe094c5bf438f8ed24df41f68b4e822b04e418e901f022907e618e8925068904561c78139063a1d443b4811504b64cd4093837103f2193c02f4115827204541dc900c822b0e3c1df81150f4641845bd8b6313a63b445184115877e0e3c09c82cd0f4648944db896316f6274c5188b6b168a045458e438f9cfe04e4206831d0ea21da41c7825b024e1c5c746864f0da61ae455384210f161c8a219c0b10a5d0e3e3768139165e06dc41a8169059a0d241df83310f4648948308b6316a228c45b5838f032a18f442987c108661afc914443382d210bc2198b4300d601dc64c431f863e26da41ac139063a1d4458c876b024e193c3a4825b0ed61c5438b86d3103e20d258cc139077e1bb459781b70f4641845b192d314612b263d188c71afe4892376c1390dda26de7df8b2f0c4e2d6430283f320ce08fa376c139081a0c7e3b4831d0ea22cbc3138b590dda181411f8fcf245650c209cce7f077e02e43a88e55078e184440e878f041a3b1409c89b7163104e61e381391592444c1a19503063d2c661c68b189d8b184431381a9135600ac00f895c8e5b1cb42974ec1877e189c3028963136a549c0a387db226a1cfc7f694e09cab0efc7608e550e1a0e3272ac3bf244a0efc05c8eff1d823d2c3b6839d0f462f648308e5514622dac5ad839516a218f466b84311d8a10bc5a28619256a02ea7a5c3bf0172258c0a3838c9d830efc05c8eff1d823d2c3868f1a9e970efc05c8eff1d82) (ReplayFast.packedGroup 6 0xefc0b383c703720d0c50b8163028e08340fc8b11141e0e045b941f9a6ae283c0d2c1a5167906e638185470685069660083cf16222fa4669831b119d05ee093805d0c2e0f1c3104167824e239402e416392ee2d4a0a3cb69166e2fdc5e68b0904922fec9ab875d06364afa02ec1270ea201741e28e3e82772c5456e83811391017609d805d063a2c643b481270c1e4eb2097cb590ced017679d805c8243295c59e83cf162222245f9405d8162048402e83bf024e183c097857709a618e2097c0bb17ae2ff4217816282431c3409d405d9e7604ec09386c70e060efc02e80b1028e04bc09081671dde19da0b3c42902c7295c5f48b3d079e2f5c5888bf317423aac0ca865c828f049c381834515c20c8419183de827704ec09380b1028e058c0fc89b682c724fc4b941478276214c093413b877e02c4093814702ce049c0b1813b089206847868c9c8277058c09d80bb02f6202c1a0417b8276249436d81270c1e0efc3c5817b151a3a1c4e98ae504ea08a41288b93158105ee29c86ed04a232ea0b3c1270d8e02c41df8f3b0ef5051e30781470ef5057e541875d0c7a2ad20a3c9b50c4e1cfc56081eb0bf9049e73f8126826b27dc66a4127828e049c1e3815f06d251b48cb87470e820c8409a86d9142623a41358303223a46ea09ac12702be51b41918159232e0da40a380b1077e04d422987410e8e06941cc4135824e057c7f9813528da0c848cb8147078e202c38286a516ad057e7348127078e40340588147024e05641e383410e821d441a38135064223a4106815f13e21c2430087091ec619bc4664147824e0f1c80681270ea20f1c4f886fd028e049c10680b102ce1b644ee41679cd2256a0a3c159024f39fc09341338e4253e40dc4129885a24e2093ce69024e04a40b38133025e051c1b483c528da0a741908741074a23a45d78789067e01dc32c93ac828f059c0948133025e1d440a3831d0ed22c64597817b00ba01dc9d68b8d0d6e13343c684210e4505ee3b4831d024204cc097875120360a648068eef08f9051e09381290162051c4ef41279cd205ec380946d0e8a0c840948167024204bc016838f06d20f145d78e2f024e01dc20d826a824f059c0948133067e05ec38083c528da04a40b3874506420484097802d071e0da45d78e2f0836049a0bdce690252059c097817b063e05ec0a3812882f704a40b38133024204bc3a8817b063a1da458c822f0f124eb214cc29b017505ee14c812902f6059a285c901176d134e30c84d282f701dc090812f077e05ec1a08741064223a41358217223a48543cd417b80ee1e2c10b817b1c320dae38f871d246d05ee717895902f50a660948167025e04cc0908299067f02ec22e829b8db6062c333836a853341cc1ec8ad1277a32da0b3c12902ce1da418e8b191dba1e349d641678252051c0b3424996122fec59b8ca3150d059e0b38ff301620a6a0b3d0a502cd05ee188826a82cf3b04094817b1cd20a647f980b104924624102816706460d12124c0bb085a117436d800b100a351c68b8249037e365410281b68493294c5248a450492293a14cc17b1fe604a41df875120e6192437e83d9068a4ef475387470e822d3c6a1417b8e1a04a60948713077e164a094ce69053204a41b4817b17a10a661df80b10ef605ee734812902f60f14a368ff30e8e0c8409d89cf101505ee38981291cd2183405887510e1205ec865833f05361da414c850a853739a44ef417ba14a02c438989de82c718341df834512ca1d041908ca911d21b6c7c941298252058c1e28d8e82c71c4c09483bf02c61fc4aaa829b02f6403418e876916322cbc3c5878d00c20dd437986d71042359c73382748de740343c58dd101621d4449b8da31cb209945b08a8e82f702c46e889de82c702c46e890a513bd04a6306817b0c1a058c18e90a50ed204a4493829984a61bca0b1c7130f22537c1df80b11ba2058c3068d610532283a3c8d0e706891c4e38983a70f212b461ec8829a7a2105c7cf47918e260c745688e690f221c4c1908829067e04ec5dd880b863a0c8436d880a8f23439c389ce69016251b43c88b210e25256e36d895a964341cc1ec947106891e468d6834517922c843c88e6928da2f46058871297930d143a8812902761afc7348345077e02c42cbc1110b2d2cfe9da86f895a339a41df80b10ef52a8653d8ba5010a29121ccc93f073116a631381c90b523db24bbcaf917922f0c5e88bcd165a2a84a1a831b12ed27765db8b1118022fa459e8bfd17ae24fc3ae863d0b062772550caf917aa29ec6518b2c95072d748aa8b52942f189c0d487470e820692333d52f0ccd23a613088e9167d256e00580bb08ba24dc2168e1c8b27189c30291350b2629a42fd895b29790a6631587db19a23a1c14c49df98062edc5888be9151e295c5f991ed1679201681688170146029413780bf003a09822d4c73f29c10a6689a9555022240cc14c8a690b510a663ed8299100925ee7188848919b24dc5db8ba117ae2e546bb48359c8e3bb43cd4399976e0e645f4482987b241cc72a9470834b0694a70479187b241cca31459794ae2cf42cb8b728ef70f3c49f877a8d5b1bac78f45a994d629945308a17119a2a0a2cbcb11119a2fca269c3cf09a513c600f801d0e3e1c7414a84f70df110360db81f5205d0e3675882e707ee00ac56840b1877e)))) (q (q (ReplayFast.packedGroup 6 0x130c0af8c9915ad197605283d924d21844313894f0c03130c31c45e78232466c96487788533212414c45938f6a1de2238c119283653621d3c81f0e2e1d9c9168935238d0cae36593c6822b0d8c19540a5822a029438288fb171e02ac1848cc28697458c19c92c715ed02961d3834b022a017422080a50dae164c10c89430cba1eb423885e71446021452f45e7862a0dfc30083388b27287452d8ab7010a343c3ba8d1c88e305043d68002814b1b5c052847110090e9e1d3834b022a086449143a7822a0d2c1d3805d0882164c333865d129e179a32ecba315e2197451e466795da2e0c51c865d86fe5364300cee10b75179e2f38b0d15ee288c52f8b010856136c9148897263d179e1bf85bb122620f48b1859784321eb22c9cabf143a2adc559842b129e2adc5658597112e48a212cc40d04f609621a5c11506960d6410c84f086970d641d3811500ba11042c989530695164e08a91bf29950d2e46385c106962ecc5d38bab156e2ec4578858706fe191499d85928b83288c5258a4714a2287452a83150b0e19141bf92168b2724442dd434b918e0d2c21485930b7617042f388b111c218045698acb158a2acc54c86450b0e11ac4e645e78b82231c2d486590bcd164e46389131182164c2d4865916022bf426d85871c764eac0ca8ada8cb320f4310c60d220e4ab22d4c8c115a62b2c5628a99265619142c393ab10ce2a722c9c59312250d2e46385a911c2244c2dd85c1069618061bf85e7871608644de434b95a62b2c5628ab31532165c322858708d62244347834b0f65170656a837f161916a641e88930b26165c2d4821909a516a698f84db1602086465f89fc8b2f296c995931e8b2720f456a8b0d197e086450544f1936229dc5c443a7a0e6253c1d34215840608541a243a7822a41cc37e83d90e9a0e9c14a8ea72346514c31981b527390e9e37e874d219604543c683d9088e1bf43a6949b02731b1484c820704360d1208ac0b907b204e422a899101721bf432483d90272111408a947900ba1d342788bbd074e151e1dd828b0d2913c6277868b021a0a240168fcb20b6425c085902a874f0e9c05c86fd02721d3471e43a7827202e432483d908aa04542258f170dfa532c1ce84410ef2244c42c83a70f1a0c2c15794931f3e0d14288904488fb3d147fb43a79ce20aea09cc0b9022a525409c4229941201342f34139929e045405c83d910520a2c05c8115292a02e41ec8829045209dc09c4229822a02e41ec86492ba228248d68447089e02e432495d10dfa1d349e8828916fe00b43068b8125e63524799411588fa017405c83d90dfa1d3408a844508b237741e58e3c822b02e483982290a8e01743b68967045211f422085bb122622941d3811484531d3405c847d0c920f6422d84471bba4284114447d88fa13c42a3c94120e602e2270c6fd0c921d3430690cb129e13841e545399b5a343491e8de289e3017405c847d07b211043b68967085216ec48988a50f462d6c87f8b50852b1bf41ec8649277a3a9c20d871f09e20a5479a447d88fa02e41ec845b088e113c32490a10dfa1d34306894f09c34f441498b7f263635243a444d394b6285452f9371134511f602e874d079602e437e90ca873f41b41cf831b1531114e8f091d8804300842ea872714e5110635d9269004910b630285fc88432e940428a7a8837524c84c8295019a471a097c703025d0f7e37e8649025d0f1e2dd8913114a0452118c2310e9103263b480c907ea46ea1e2c76900be033c1f9938c877f3094093423184622dfa1d2c71729250e661fa8594871f2584547438d8aae15543cf4381922616ea1b4c64f154d0d1e50881b4868b1c7c38e80ce868744e4484434187ca51aa19fc39f20ca0c8e13b832189ae3e7a18fc14d1aa10c760bd80b8853b1b2c78c429b8ef2244c595934b16450a662db835e84b306546c54249803e3fa2117c60d1a0908a63a286fd0f4a0f620fcca7f010a2ea20dccf2b136906964d185cf14f9059e3028ffa82bf11049e8813b871a1b12090c6bb1bda0092058c0c901960f9c88a405d9cfe017493b805d01624a2405884e100b902c602e8d450242083402e813b138e048447280b10e3600143b38835077e3a6c59e8bfd135600a4888815f14d627545748b5d16ca2dc41ca89a704f61d7c0a6863f0d6a219c6a788b10bca17020afc1b9172a2a3c8ff8c02824304ec02e871b01620efc4e3815f1a8a001459e8bfd16222fa46018bd702420c6c2c1875f0c7e21820afc70d00ba04ec3b383bf0f42103474d80b1077e165c02e875119961bbc3b9936922c104ee1df805d016204ec055817b02ce465c0ac815e82f71c5cab586d127be0a1c7fa4167816204eca3683a7077e165c7f9413b877e017440f87670ea23bfc09d8167078e27c438486cd1df62a0430093a704b22e7a09dc81f0ece04ea0b3c0b1077e017477f89de82c73e1c66d415f97fa2cf45888be9127e300c5eb850b06361d7ca0b41478fbe3a3209dc6270c0a29a47a387a682572c1c500814d17b90176734805c824f385c737405d9cfe059c02e812702f604ac8cb8b4a825701741e3900d016201740b383bf028e0444095816317fa069409d8cb50b524d5c0dc815f13a906e65888381141d06962d48bd7141e2ff49ab81a482bf2ba40af8b6c82c7017445a8126828f02c4093805d02f6) (q (ReplayFast.packedGroup 6 0x20f41a5ca01149a2b3c65f8b06822b1afc00c834b0dde086402e839d0ef2244c46b859d022a26f450284290cb104561ce87791226230441e8115015e17040898cbf06722bc45808b0d0e624eca08ac779122620f408a85c1022632fc6cf8ada8b3b235c5698ad5240216a421480af0d1d0d2e10c805d0d7e16ec489883d114a16744c9834b159d167602e82190b76244c41e88a50f5a0d2c55f859d156d006600c805d034b086403ac0752a0237ca03ac3851be5006602e83f90d7e1c4430387d30bae08648d480191b5e343c0d2862d0c5624b44348de504ea09b40db80d500ea38bc7678ddb072253f20d2c60d19c2549c10385751d9e24b43cf826d05da40f200cc05d0c0e1c4435f860d0bae08648d48bf50c0218b4315892d10d206dc81e80bf07ca18d4334842908a2490413582ed04a21e6c00c944302220692334c60d0e9e017486485b10e7e1d1c2c893ed027a01c426646018c1a338430095270aea2cc486445d78176172c2eb82190ec9181e388805d0b76244c41e86690432381c3e98d0d0c0e18b4315892d1fbe134a388c32b0e211dce075857e8e23017410c81410f5a34e2303c60d00ba338470286010c0e15d425e84c917ea37c48648df5195635b49db85bd01a61c446fe46698d7e1db47d041a5a18e1dcc33481a48ee727145f5945d14991d964d7899f137227cc33689f488471d0c21147278caa24c2063c58f018d09f6025827c8e47192478b46c185b61b021d5c3ab26251c863b49220818b012c06244a989521dda303c607234a42c2356d22d22f21e0c35647138ba2179a386c28b1e064a0a336c23b16ed0d1e2e38583242d098e1458a090452098c00d801f190e04cc3a28347213904ce0a5901109ed0456306858d0cda0454099868e8de717542f346ef8e9e1bba182c28b12da3284905855d06091bbe38081708b3b10c42ce8a728ddb57648d946bf827202ac05646b78eda1e8c5ad85cb0a6502b609c80ad01d2029234ac7a316f63aa45ad468b877a4dea074c6cd0d16096c9c4827101d248522b8c3c9052b1c1448f413980ba02b414a8139041a3eda270ce3726650f7e1de927e878b1d3437e8da0852b0f141ac80ad132204e414a80a5165e02b402e84410e9a16ec488820d0ae20f7c33180a487bf4b743d188c720c20e5455483c795762daa1e2c139014a0a541e383df0c221da47d9862b0e9a2cbc106845b088e38cc707864d04220f121efc611057e1da43a68b2f041a15c441a90cf0b5604dc3a3943316fd0f1e09c80ad08821db4106894f126e0f1a14ac139014a1d3437e83df13e20ef41e4907309c2253c14a44f38c4a13cc70843df841a04e6056805d07be04e47db44e18ed21d341ec864908b6111c70786bf0b221d221efc4e1015a3c6c09cc0a507be361459781390c1a1da4056805d096a4b743d188c720c23ecc5ad8b4515522dac5b183170c32161c322890a8ae31da419283ed23864e3492b805e89c302941ef8d8502721da4056844106b216ec48888af0c1a1db43d188c70a663ecc5ad8b6b16c61864afc44b58ed20c941f691c3271a46ec0ad82e906c912ce9d490c887bf02943b48139015a01743a683d90c92116c22784471c1e1d249628b7f10520a24270415f84a63eba09cc0ad014a017409c857102be0f441ef92dd24aa1e8c8308d8515522d145b58b63062e19140ca8b7b14ce23dc9f143df87763614664415f8ae202b402e83df20e6057a1efc0ad16f6017405685710eda029409c870507be0f6421486490692110492a87a31f6e41845978b5b15522dac0b483171d52046479088a91146221c45790731d3e3a9c7b38533036611ac2598c8d096a348c06d95f48ae302b402e84410ae10f7e11483d885bf161ca414139815a017422081391f6e250c1ef4139827202b416f457193220f7e92a87a316a2179c5544139827202b40528d850eda258429992dd24aa1e8c42e8b51168a2d8c454842b010a136c85943d18eae1d545a6838915850b7e36b807725e209c416f8e6482bf1d941c483d0827341cc056805d0272057c37e874d07964b8c14a415f87da029209cc0a502be02941ec8ea70e9a0c943b48fbf07bd02b610980ad06b204e4195c219128504e6056835906560c2405283e3065640b40568139014a017422082190ae2504c36b86948ae329049cc8eaf004e0dbc0f693a4865702b409c80a500ba11043a6919906561c143198e8a86570864939874d0ae20cac3658f7920a2461472486948ae30f8c10c81411b0a49cc3b483490ae246ec41a840d017e0bb40518b61131a34bc6a08d25122e34a2056c139014a02b41f1876924e60b8c35b95328d8f185400d813721e51ade3b586cd04b64e9c54046b59e6640d234ac1411bbe36cc68e8d4d054a2632347c115190d02b605280ad0d171b34a9640ad8272029410c919907c607c493987690e9a46ec17680ad231d0f6e1ed93da8cdf0f6c20546678e7a1d141f1813b963246ea09cc0a50276198c1ec844707c604e232ec207207904ee37e874d1d660f6409d8309078233fc162413b8dfa1d341ec80a520e63a9c09d83e302bf3efc14a413ba3464c4c1039542814b02943a6813b0792360209dc0a50276084c05c413b814a1d3437e926907b23acc32e89f110520ef40af8295088e04ec84c871d0e3e2e7a0afc6fd0e9a27c41de8eb30c22) (ReplayFast.packedGroup 6 0x6960d2812b80ba04ac05c865b046a1af43d1925916d605ec122823b12c108d611a823d062a006409580b90dfe1b7414d92550f46183c180874f237242044b0823b10322dac8d3956507424f7a14dc235047a0c543ac812b0172006414d87a312c62d8c18092632372161c1e5831d16d618f44188ef5108a10a48b181112a510c063d18b511322179a14dc12b24a908f60959258846b2f64095c05d0256009436180190cb608d405d83c1053e1bfc1fc85010c1e1bbc10c85770f1e05043d68c2d0612309c06e8301107215ba11ac0190256196c36180bb004a1af435d89630de608642bb823526462fb459c8a5117c2281c2c38b1702262f3c695918a846b1c5c699412b80ba04aa0b8c577089233848648da92c6a24a2095c01906561d3c095870702e104ae195874f02561b7400c8235034208f482880af1a0e02c43548fe50432260414d8380847b04ac11a85cf22fe0cda11ac32b0e9e04ac36e80190eda196c0d080bb153208d482880af1a0e2b1405886db15a6438410c81b508d626cc014814d090635f211ac01902560cac36e81a115324ec431f8501128e296c56288b3128a2a742dd891904f60c6c489823d046a241447785890b16161c37184dd20d10cae19583b7003202bc1a38667065602bc32c43478c464e3c4ed862d0c5640f2195c0190656183c90882190c010cae33380190c1e04ac31f86dd065616ec31089130c4e23bc10d8a29016208fc26b84e70dc23b3c8b9412b803204ac38383470e9e40fa1a3c12b068e0f0400c87070c1e188c34791a2868f04ac32e834717a6295459d8b1717c90d1e1e0839f118e173c1a3832b0bce2cac2cb8d9e868f290c5138a470b8e197c1a3439f87c21c32131c5c7158904ae00c86690cb6098c09581a101762a2c332891317ca172c2dd412b8032184c3a786ff234604ac19bca63142a29f42868219134504ae11d85cf066e2064420839f11b62ce45288be10a1a086409542638cd22b542df8262873f1b441a0881f2499098e3a780190c261bfc8d18963276216ec48988591182287454e8a99158a2b2c2c3819510ce17bc1cf863b04c51bce1db860f1f461cd4347c73b1d464e5481d938e8cd31974333c667065629e42f38a148ccf199448988c706561de232ec01915aa258c32cc32b0c4316ec55f8acb1226161445285970b3d181e1e08e41219118060a087ad1851175e01481b4848b009435d8ae717fe4ce4746897f107609141e691fa8b9f0c5c67d45bf8432431a2cac3e129c9134e306859487d7537c677426389ae09dc37c401980321afc1319224872f085c24042638032412c131839709a618341f587750ed216fc2e0c0770b3a4eb22dfc019072e498c3d182cd0d7e1db405d92890b531da43068fb316d61b6c86f93e48b3b0fcc12b91c305c609aa2cac769275a02fc24044d38f460fac13183970eea4a2402e8397059a00645bd8b6b086218f466b8a2b1fb912065978769068a1e648e1862b0b290fae131801900ba3eda1cec4310b450d963b487170e2a096c369836884c70174240839d04c60e5c97e876907d60fb48e1874f064a134c1b28b810e921aa492443658c1a0fb43b483250b223f941b2966d05d24eb48ed42638f460e5c3b482cd0032098c49789611552199430689130b764eb478d450d8226173c3ab8d9e89031e8c24044d38e9e163453a850c89030e5c00c9061073a2aa418b876924aa498c30691ad1f662d8c30c81950b0e462c76681111ee60f345c093ad04ae44da1cec6bf00320e5c1668991159105ee49e817a872f017400c876d12ce0e5a1c1c38306fe2aba1c1caa307062a4a1cbc01920960e5c33d805d003202e436e87a317b2469c554875912fe46843b38935079a18645ad8b630b0e0e7435d87711d1a556412284691352212c2df439d80321e8c05c8b5b12fe0f343b3805d15522f6418a8759154a2dec306839d12c23bfc332892f10923b4c9d6926c873b006405c826306390e5e00c904b00321afc09f80192516017400c80b90eaa18f43d18bd924aa2aa418a8819047625841cb8b7b24c6098c8d68b630b0e1ccc77a8845085218821cbd4d922ce120200cc21900310d2e03b955680330064031cb2f24c2086c12680cf0f0e018a0c0c063019d04ae50389991345018e1f187692332018c939871f04ae199c8c7406384b6324c5ed962a8033017410c80750d7e00641ce83970d7e1aec5008acf149a2c1c5ee812b0696044c2e78c8b108609143fc818100c609c21cbc0250dde1aec36180bb072e2fd426986bd0eda3a648f58ab114de2c2c8e98a88873b069410c839c89a725fcaac8e8d25f20f844b8439d803205043d687711a71008603b8772803300641ce802088f7207c1a0865c873b18343b3881f068249347d9429b80ea20f433284d2822b1b4c03b847a8043086402e807500ba050400c86bf118e1eb401081150ece34f4435829b0da6248a14dcd9f05350db61e087f6822b2f2c50086f3149900865678abf143a2adc01089b2803304543ba81150032086402e86bf073a1bbc863836d1402173c5ee436d8c1a231c8d4859d0c7e16a42e088411076236c1b6831520bd17062e089bd13f227f48b183150b0e0444a108ef48b83173c65f8afc8b5326542e78a468b3b282c2e78be4873b0cac08ac21900ba01d410c805d0d7e045458287791226))) (q (ReplayFast.packedGroup 6 0xdcc5eb85830b8a0e5c601864506ea2cf4a4188a30b3e08349544375965e322425a43738e0a12cc22d84470ad2383c1299433050618343b48be31f660dc41ba82af0c563ed4804433388d610a45468597066636c2061c0e901863b6c10c81358cba2ff2074c0ad01d21d343828adf015a03a409a88ff022a1c141e08309171e578ca72821b1722416450183da826b03a447f80ad0c1e04bc08acfb7022904be382874d1d1503a607480c31db60e1a074d06b015b0dcc09780e907fa1b5c0568134825f0dcc10680e9025e00622b4c60d26362dfc22385aa825f0ff433883730b823e1409743fd8ce203a4061922486e703a40318fb684b71aa45c040e98d2a19c4074825b0d2a23fc56c425b8d5a096c34a88ff0ce2056c5d0820d11fe2fa45eb8583151e295c954812f176e10ac8c3415b8dae04d2097c7690e9a4f4c1e5832507da32242d483730c92056c09740978dae15dc381868f27a62f9c04b8fb084b71a541ac83fd0ed6096c36693a70ad243221fec6711db6183434a83590ed21ab41068f851f661f4c86f8b73151e2fa452b8ba118022edc042846b07fa10046898d03042e408a356cedb0ce2045234ac0c31db62ff2347d1770aee337c381844b15f639aa338c21900c5199e37e8eb28cbf191495e40ada2ee02b22d4c7690b511976567838987122d9a312c6cd2881170636686470fe650fa2d4c32507da04ea20fc6171f310d8e38b888284930d8c20f40c38186018c124459d832a2b322c4c1951d21146e02f8eb702c114361b18cca864f0c9c7e24137826e1144a9c44e78c4a139c11f43d58dfe030427485731fa509ce3a1874726a5092676d824882bf207c1b2878302bd0926124805d018604520afc25b0ed21c541b2910d0e2e1b4c3808e7b041e1ab208ac51b15b1030e0618325165e1a3c97e40c39db6030c02e824902be04543b489b526aa04d413986bb0a1a2b641068bd71802142c31e9201167a235446e948311561d6cac485a284e73b6c08a805d07aa04d435d858915b104d63b48077040a04d45c685750afa0fcc12b848123863754139411580ee081432f86d3109e085c08a45978b8a4f9a0afd2891db6030c124865b0ed202ec5eb842f17d230042e2815e8b1330048a38b3d062e2fa42c1898887ab3b6c5eb415f88d61d6c7548ec31152186447186670f31030e10c8edb0cb6030c1ea815f0b2e16a21eac60d0ed2170430687691f6618ac59783d504ae46da1eac60d0ed23ecc315865b01860f540c58b2f22be3b6c2c486db04e516260618769165e18347d9862b22be3ea47da80ce87ab2cbc30687691f6618ac8af8edb17021d1c58c83d5019e096c36d867087ab18345c085b10b1e2e2c23040c38b1204c41068edb0c1a196c3b48b2f1f6618ac34a859d0db6030c32e825707aa033a32ec05d0cb91676306859d064e0d1a061c05d01761b6c86f865d0186423a34ac60d0ed23ecc31592848b1318345c0873f0e8e1622347cb190c5646da346d1dd0b5519a619283ed20e110ce1f481ac82fb184c219817c8cbf1b4caf642498cbe018c1244181a4c22cbc10d81808cbf0864124465987c63efa2b7c3b70499092602e82491f6d15863b483ed24f9092602e87750ade18042b082cd0cb64a2432f80bb00ee092421486588cbf19a43ba856f0ac20b3432f46698ade48ea333c70b0d19197e21786588b3b1da42c4cb19275909262bb860f099a0834a7786390a6209249a1456f8c0215842b780770b3a40722b7c65b01761dd43d18601059a1db42c4856e8cbb09b41388e9300e6408c1b74589a54e094c19380c70c261dac2c48651266a162c10b881f1f11196692c89610d2a4b549044601841a00622cec6d300ee57b44278e648ac301748358fb7041a006430785610b3916fe562838916b516a6307859d8ed22cbc7d9862b0b3a46da09ac077026a33548879348868f18341a3459d84ae1e5a226c0950d8d014603780508133026422690488b2f4a2436d4561a0d601747db92890ac1162e06682ef08fe1ae22c4c25b265244dc19392f28ac315843b6865b0db5014604c813108ae01421fac443249613b4784415d87ea05722b7c5a924c5158602e856120d63eda2b0c20d20d6006402e8fb70a1b2cbc2bb860f0e0e01dc31c82170c56167417d8c251cdd13be1c48a3116b6438c5a844dd812a01c4228813700a10e7e9728f1c86ef21347c5817682bf1124861815e868f2dfc5cd415f8e0e184c22480770b56031c3a187472536094c0af826b29e64bba168c60d00ba1124426817720920ddc7a741d9825a358a09fc1d9027e0cdc35b41d9834a0cdc05c86ff068e11240bb82d103b22f8a1a3c311128604fa04bc617012e4aba188c20d034904fe0d2813f18be393209fc3370eda317c0d280b9027e0c4437f91bd1dfd0c4632d8fa0827f15dc244833701721bfc0d2813f0cf6193c700820104221c641888e0911d6378a09fc57709120cdc05c86ff0a02069409f8e071c020d1c0e981d51a720b4468684c7097200e465595991be90d1e0d2833718be366c05c413f8cb604fa180c6ff0c2e0ef498c83008353182c0d4895c866f084c0d2432b85f6389218ec55f0ac21e7a182c3051ec90c0627792a4853710a46d44245898616aa11ec05d24b1069609581a500ba08f41bf9258847b2f640d2c05d034908d637f83452b8d) (q (ReplayFast.packedGroup 6 0x57207dc0fb1b750c2e11580ef1b8203442b3850519f2038cb1e8db680d301a4172c0e119f10abe11580ef2c7a3702034c0ef1b8237142a0822b01a201ec0348d5b00aa079c46987dd113223442b385010a0a36fc72e85e30c3a16dc6e1406981de37046e285410456034406080bf01ce214464f8db7006201a43e288a12c790a0e0bc8d2684cb327c01880ef1b821504ab9822b81de37046e184ad02bb039c64f415ba43e36220a8c08b1b3904ee1d48db4821f43448b38f368213076c13b815081d3094447440c9a26a1f6c7f68f89021d001e003953d27a61d3438280c92a9e1cf43bf926914e2331c055953d2a9e18ec07489910a7103a654683bb085201740848e2701d202e460085331f5a11ac272410988520a7c0128c011f5a0b9473b8bd715b22fa4199822a81d302b470340c987820c2415740078156001c39e864901922e3c09d82850bed032605586d502123004003866b0c961934324873d198e1c1414f874d02b6148c141860f2776405c7d680e90f361e6449a80c90c320572074c1090daa1d349dd8fad0156056c2918283000e1924326873d12121d1414f80e90f3a46ec30c862705da0dc40ae40e98cd6192405582ef0e4a032c2ae855720ba03a2064c1690a020a7c05680c904d2099415b847c81d3193439e80e91066099491991028577171476f428387764f4a0adc05d0daa04540848cc702b63e1402e8141132e095e49b8d38827719343248b8f27b65392084c0ab198e001c32584830cd61934324873d0e8a07d405c80ad021209a41e88120821302e409d80c981920fb41f9810927b6408441987250aba155c82e41f587824f4a084c1fd07da0fcc9ed82bb1066024c2aa80cf0ab64172003ccc701561c143a69479214205b422281f5055e0f0418580070e460acc04982830172383ca19802d01921da4067874904ae0fcc084892a850705b43a6870503ea0abc8508cc701562a3421486d5050614e61728be90b8a2f5a141cfad18020eec1e0805d09ce0b94141846b1be9139e056896689cb0e0c14142e5878214ca141cbc3166608ac563415d9cee0f3c5eb8bf310be2c42003c0ab03ea0aec0038e2f02da09ac0ae80e72481057605581f505760c2c0ae828305ca0a1c91b42e58f3a0b9caf042838576085c3168221990244c20aec217015607d415d80071c5e09ac185874d0e0a05b415783bb07821114a3c8cc702b61cfc3a0815d1d0e081473a80cf05060ba4016879f021e189c0db415d840a3202003c1f505760c2c0b68445214251e436a8cc7000e24dc10b822104ce057464080cf06de0a0c906422184d608147094007857605b40558cc7151a196c05685010a7234346d68de3000e088404580d51b861f2c17282670f7e32ac0348949165e385a185c74d0e0a05b40fa82af07761e340ad830b0d12032c0668e1709ce1392344c4e91f1a4262185c16d0a4e1d3438281f5055e1e34315863886074aa456c42af8f1e14ac16241f5860607d415780cb06150abe8af862d0d120abc3cf468983de07d4181830b8e0a1d3418542af83ea0c0c382874d055e0c2e307878f056e049a157c1f5060602ac06587251f3e0abc9e941f5861605b4382874d0a3214443c782af03ea1bdc822834483eb02ac0fa855d1ba907d63a6816d0a323214222868906060c240fa879f06ce156c318915e83eb1cfc3ca9021019607d4b134689860602ac8dd87990ab607f48af447d8d1232c423e8d108d13409423e8d0b0d1233e20adc3c902b50c8ea33883b1d92215c832832320d906b60d680cf036a0a1465047a192da3c0c95046678e9a199a190c277064217ba3cbc993027e265a3c8d041041a473a3bdc0ad13351dde512811915f11dd62da8774870702b41c18ac715fe0dec5ae4775891a388c44088bb0bbd1dce2fc89be8aab15549114765803a5492399c0ad06f22ff2398d5671abe255238ac02d1c1e333a114c3c302b504863988533130a1c543988ba1037a00643998711172e1cc45d0845502421c445cb86130e061d3411487311742231c29991a31bc22c7c0888d9f0a4613c2399c711172e1cc45d0844104521cc45d08b8306ba179a2a3d2d71e7108a63988ba1015a0dfc576410d8e0a19245a3828b07b2151c08682288e631d8485f80ba8e2b017455947118cb602ea37cc6470d9a270c35f458b85d6162a363c81f165e3ea406744238c1a1d3c224884d0aee06840bb8fa3193a1d1c31c90451e2241740e983cb01c20acc5bf842306ae3e0235ccce9069e0d5467c46ad9bba0ed234ac05901021514792468f866e02e232fccad0bca325a182c3bb07c20c14386465da10626d22dfc703256516a673d952f151a14ba28ac23b0a29167e11d8ff88a2b017454d45138aee2e72277c4b3176a494a25ac6971bd112ce29e8503121d109e3f5887b0b7a152caff8f42883f144c28a43698e2e0da21fec01b084d0f6e31a86371f650f464b78d98849309242414139993604e21cbcde102710e1e3a78071235e094c2d682738e7e09ca1b9cdbd0a963712056c05d0159056e3a6841e81d31c143248bc71ddd030e22d8b7e815b03a40ad82190b7e02b406180ab01d208640ad86bf0a460dcc1e8923b0b060dd410687a316d6496496e90610cbe13ba1b9c39701d1056e07480ad018602ac0ad80e9015a3b6c06180ab17d22b646008ba10eb6) (ReplayFast.packedGroup 6 0x16c2d8804700ba010a02dc01100ba05a40a083611a4d00466e1816900be08040088d2702de356c02d806180f2006c0b0405b9b8600ec6e081690fb236ec0088d270b3618d46e28489099212fc6e38dbd0b6a388c44088bb0ee21762008c1bd0076370431a8dc50c6e370c0b487d91b7651bc02381c9097e15dc02e8d891b7a078c711801110fa53c497387ff01e654ec72882af0335005e1748db4802307246c48dbb081e01646e1801119f200f403d803b1b820e7c10f8635030a37146ad8e2301f2005a021c141027a040c2d540118022074469381d5007637040b48c451f3a396c6e18179193e473c02284c921ae09b2008c03b1b82010c64f8dc300b605e469386a50aee0042021c03b1b8205a48e78577208100ee01d82650086018464f860f2081018602182650076017c3078dc30d420a0a021c265007605a402f8c4500860b9464f816b02d2017c1328043043a0bf405380b307f2311401d82e500c236f414f923f057236dc7a880de8087099401d816903de07b41b78043239e410440b86d905a2331c02e87970282349a021c1ed00850bf6132803b02d2017c622820705ca327c17e816b9e1a4d0c693801b02d605846ad42fd988a017c0b4803b04ca081c1728c9f01b60fe40308dbd0a7e016491f8d9d056a0ae417e42e5a082383440b426580760744693826505c90c2e2ae8dbe85fb36dc7738db484cb00ec0e88d2704ca356c0b78dc2855f17946df411f80b2017c9208dbb1b3a103c020859b1dca21f44398ef70f5210e411b811e84cb370c01d8169239e1b640f681d703a205941c3894c810f07540eb878f169214b442a4061807615940b4805f00c2473c260805d1b860314693816f1ab607b404381d702ca0584014863907f63fa2043c05d008a473c820809d06ee39d43c08cc700c61e5a008c04b03a23ff40088e9c80c300ec1728d271e1a012c0e886a5193e01840218ffd0c0e39b2030c03b00be311403081690d4a0744786852b0a5a48fc0f6805a80770bf401d804380b6327a01dc26503de36e40f88dc503d6362406582fd1ab601540218dbb19f2035c03d816900be490402480791b86371c02e8d9d091212ec0b785b71b7a0c2c6938ccd00760504224925d238e36fc2828f6a807700ec06580d7037a4dac82980871b7e36d420b847884cb0bf46ad8265008636ec67c856502d2017c6e1805b02de327c69392411d0e371c24484bb06660abc6dc43339b7a16e40a1805501ae01ec0f283331b8a39cc6e4867d2bbe3c8c83e43339b7a035c03d830b0d3a36fc2828e628617372433e86c085fb09940218dbb030a349c172816903da05840138c4502ca09cc64a818500be49046e18e4b00c608743088b8103b63da467383510d9d01860308d2685cb018464f42af85c2101c818821c84cb010c6dd816900be08b4920826c84873cf4044422d993e370c02d8179030a349a115c4ad1b85010e67c80d702d2017c28480430912122c25184a11b7a327c6e3807904d2367400f8db7054e022c92887cf1b9220dc16782fc808733e4021822b193e142401e814323a108ae0218c9f1b6e33e419985090f960542021ccf90a1200f4021801f008e3674693822d1b8e19841158db7011648f43e58015291908ae284803d028608ac43a843d0b36370a116c509048609a46db808b0fa222847788dc924a208b2021ccf902d2017c03c804304871304116cdc3211236f2021ccf90a1200f406b8dc71b3a19840218dc91e7e227443a88e7087a1b242ea8dc28087371c0b4805f00f209b40a18cf91b3a198402e8509007a1594622822b102621d4021843d002a103c2cc82431b7a045c6939027259508ae28480d72485050e2a185411b9239cc6e240fb8a12218a05ec05d028101a602e814280bf017c034406182f2370a02fc0fb0e8a1d0405e8c4501ce327c02f80611b76030405f8cd11b6e02f46128cf901ce327c07d822b01de370473e87bb1e620abc28085051b7e105c3b993cd1b121b741328907037e349c080804f005a08b46ce90e51b690abe11582ae80c3030405f8cd11b6e02f46128cf901ce327c11580ef1b821424030405f82d2017c02d40fb85ca03ec0608069017e33446db80e7193e08ac030c061055f4504132c2a71b3906c629e8dbe81f7030403480bf19a236dc0738c9f045603bc6e085010a0a14246df8dbb29d21b7407d8dc90a860b3c0308e7d06a61eea030c0e7193e370c0b4805b02f2018469340fb8a0201a40778dc10a0a36fc2fa8c4521d640aa030c0bd00c101a66e280691b7a038467c80e701f609946df40fb81ce327c01880fb01de37042a0822b23a203b46db80e7193e01ec02c80ef1b82150411580d1018202f42808509036236ec6da8417059213e436e82af104e3ca441587bf0faa46d473e81e31ab605a46c4810502c10abe8728d9c836314042849001082e36ea07dcdc901f60f420aec5e3238d03ee03d805901de37042a0822b01a20b3c67a889d11321efc4698f5301ce079c6c48c9f1ab639f40b48c9481c716d46e140df993e06c46ce406981de37046e2854100d20c2c6df841d02ba33e406f80e3193e36dc16782c9055e37246da889d20021efc28e80fa82bb37140ae80ef1b8215041e8822b055e2274199c7bf1cc10c2e0778dc10a820c2c44e87bf06650f460768db6866708ac0708cf91cc2))))) (q (q (q (ReplayFast.packedGroup 6 0x18cc15c40318062013e6dd8dc3002e349c2cd801113d900de6dd8dc103da00dc023803b9cea062401d40479b7637040088c9f2b1e09943e284d5114212cc6df86d329dd00de0f68dc3093e005c693859b002206f4106816102ca275c0798edb1fa227bc3f382cd0f82371cac784c1193d00c62609092802f0ba40188dbb1b86004400b80ff1b12011c0348c9f006e013c6e0806b0f761fac7e383d0809f01a464f8017009e36f40188dbb188a0c2c2a190271b9101a600b8031020643240c3404782060404014804f1b7a00c46dd8dc3188a122424f84a507a5005e0278dbd006236ec6e180a5002e127c25384a51b82327c6e3804700ba051430685ab0b1e591200bc0311b76029402f80171b8a07c431a86331b820d4c02d8c9f02860c2c67c854312361a846e4871b1ffe5834346827c80b7011c0c5805d0279005e00b8d891b86029400885b71f8e1fd474188bd0f82176c2cc82d1014a004402f8e7d19f2246c05e86a0802f01540188dbb1b8602940348dc50b6e079c35390332186016c0c58c9f002e37042a0830a802f029481980310d4e430c02d818b193e0e4c2f1804f1b7a004402f8c450aa63fb41638017028a0ee47dd8e5b19f201ec73e80d30f7644aca058dbf0a9e107420f86e91b91005e1638011009633e46ce807b1cfa034c3dd940b1e62153c87780171b9101a601880a503ee487c94c925b0d5236fc86485e300b600c46dd8635031637042778c9e80b739fc0a0404f806236ec6e180a50022123402785990c1a16ac08181851ab616e4a8888b710f61fac21394a319da37140ad8dbe809f029402f805b009e33e448d80691ab603f405ec71b2c1501a602d80a51b8600c46dd848d08d216e45c48577017a1332027c05b1b8600c46dd848d009e37042bb80691ab616e45c4405b80be02943508cf9009e370423480691ab6016c31a837280d3013c6e08dc3006236ec24680a50022497c64f8e7d0f7621ec71183d080b702946e180311b76123400885b91fde220445d80190bbd013e6e180311b761234052853f06a6035c1858567193e22740348f23295e356a018cdc3014a00440188dbd00b637046d58cf9009e36fc0a88c9f016616d41e8415180b6074c6e0404f80b637040188dbd1b86017c0a88c9f0936017c02d8dc102a2327c20b85112a0e02946d58cf9006236f402780111cfa1f0445d81b10b32518c23284c324d106c66e180112a220ba20a8c4c519c9016e0188dbd1b860294008805f0926016c0d8889d0f7e05446df82af19f239f4168c0bd193d0abe28e86a0836300c46de8dc3092614fc0528011055e327c06d81b10ace33e42808e7d0f8222ec00c82fd0bbd0abe018805b030f029405ec18b017905466e184931e460bf4a51405b8b3236f46e1849300b6327c06d83611b86124c0d882d119f1016e2cc8dbd1b86124c29f8011055e2e242ed84c70f02113c45b8dc710f611d433d818b00b500c601883f7193d00c6018950f1b8100c60c38cf9006210546e18011028614042828dbf0ab2397497a960300be15042a18dc51b9218a438c8486828700446e184ad1cfa1f1445087bd0f92034c2b38151028636da0c3cdc3014a00446d58dc107ee327c06d84ad030e06c21fbc4bb1d0d06c60528dab1b82017c3508dc301b612b40d843d39b82371c2a9892086c30d8444e430b814a00441a9958f1eae243a0e8c4a71b85029605281d08457126c6e141b18a0214740abc1b10acd03e66da8ceb1b6d029607c80a51b7606f40e4820104263624174801103be055c31a8dc51b863f1c3f687ff2a3e178c2f28e531b7d055e64f80d300a601ec6e081571b8e08ac185853f0a7a36f46df84b91cf508ae6e08c9f00221eec1158e7c8617077c00887eb0ffa234c7839105058e0f4c1a4839307ee36e20abc1df0062034c00884af070e39f428085050f761f146df87fd1142547c2f191c70a7615b207cc0a51b7606f4008805f1b86055c1fd8dc1041a072474392411b12122425d8dc71b7a14fc0c28d5b0b72077c07c800f0002227c16390530cfa0c2c5cf43fb814a36ec0e9c4c51d0d055e06b8dc1041a1f62052c0830022017c0ab80d701a603546e08c9f1b6e011c10682010c6a3a1c6e1924f1b8a15dc2ba84bf1b8e36746908dbd0cc20d443ba915f059a02944d041579b860ba40ab85b90b6e36f46e281c9007a10a404181bd188a36240ef80f907f6140404487c70ffa066c2f181d30c6a2074750853087f7084c00883fb041a39a44f187a313950fee284816b8c6a37020abc03d037a00440b588810f9a0fec0448dbd0a02141c6df8e5d0bc607246c481df02ad05ae008816a87f752bc7118dc107a318d46e2416b83923a0c0b543879cfa034c803406b993e004403541d183a233e21b7c563019d054e43d87eb08de004c0a941879f362272034c0fd008e061c0344361993e00447cd435380be140428486a119f10cce2db847f0abe3712132c0112b1e1f1445084b304c90abe2dc82af030e356a168c2d105fb16e4174c1851ab50b460088e7d2b3e1f0215cc5311e9a205a157c5b50b7237142d78d5a8507280435e8a0e84cb39ec6df422dab1e140c20891f50f7905e6ad385dc8167126c059416b99da362206fc49b0b7202cead88e7c80b727d45bc89fa80230044116403b80c60592008c03b1b8205a43ec86370022) (q (ReplayFast.packedGroup 6 0x46c3f08f3101f2088c6ce4083801e33e402f81bd0106027c00f89be810700540078cf9037a13b404187451bba0b74022826a81070a441da909d05c2205c1354015801e33e46e1805f010637040648dc50ab617e40fb80cf23920b1c6dd849f002a06f490f81b7003600a4085809f013a338c8388501053e2e641708dc91b6e150ca5b4015810637046e1800f19f203246e2855b0bf247246dd849f002e349c2cd804103ee017c067801101c6356c07a8fd10fc21fa4798887b10f252bc6de8e5d2c52140421a801501f2072c7bd40f98dba0b1c1c98291050236d2071c0c91b8a003c67c81cb293d034e1a28b1a8193003c67c81cb001e33e426b80831b82019430c90410a3e18e2032cc9f01b60192041c00f19f2135c02f8c450aa2145c0418dc5019206f4820809f24ca327c032801f01b213e46db8701056e396a064c1eb019217cc00b90b100be003c67c85170aa2370c69380d3013e49946d5801b003e36ec00c81b309f2166c52283bb0e023f52069c00f039633e2064c00f19f2072ca4b40838a2e17e40fb877305fe00a400f8655037602841a29074801f370c00b8d270022020c64f80d3019236f424d8e7d001e36240df872901f2004c0808dba801f020c26b80e31b8a18d426b808301c6371464f8dc3019236f424d80d31b82004c0de949f001d032626b808301c637140f8805f05f6156c64f8017083a03ec6c485f92c5218d400981bd1c6a06d40db949f0036042c148818d0736032207dc41d002e349c0df819702b5020e07e841d1c9e03f413285590106370c00b8d271b82004c0de81bf1b1203ec6ad8e7b027a37148d88c9d2c5104f606b85410b6e04f207ecdc3002e36f40a88dbb0206370424980fc82a336f46e1815100c2356c00b8d27091a05141e880fc80c3017c0f6818900c105466de8dc3002e349c008848901fa040c2648dbb1b8e166c0a88d5b031218d46e285b51c4621f44408ef7117637bc2ee8d89059a501a0a8cdbd081e005c693859b00b200e403d801100be03d42dc81451b8a07c40a891d708e602d433e93eb0c063f647ff87ed0fea0c646da8873117a088c21c88190bb905462cd959f1101051671c8e851c4503f66de8dc3002e349c6e0801301ae06f40df8d8901f6003e6ad85b90a7e005c693801100be311407e8dc50bf20bec90f86331ef60b1c014800f137e39e40f28fa3074636e207ec53f03ce03f207dc1eb293e0414aa1863881c7327c069806480d356bc25e84bf04e101966e18dbf002e349c64f8033002201946e085412c0501966e18c9f00ca15dc2888dbb094e0482032c5510c32370c00b8d27193e00cc008805f00ca1eec3e0887b0fd6232445d8e391ab6038c6dd84a70b36388c2f08dbd25ea397420e964529de371c32782cd21c201a42168719040a4f82071cdc3193e394c2f18619002e349c019801100be0c346728dc7096e36f41b985b5196618746e481e91f4e36e2009c0e30026005c693818701ee362407a8d5b01f605140c48f92828b01dc64a40e38026005c693818701ea356c07d805f2679004e0098c9f00224402009c145193e005c693818701ea356c07b8d8903e6004c07d8dc101ae00e4041801100be0d4469080650f761ef443d87c9221236fc0a885590ab636f46e280e32251061e6e080171a4e00e40088dc303a6327c0c38dbd0a7e580a0c3c0fb030e074c73d84b904e1074e07d818703a6099625d8e7a8487105c90c8e5c83a7370407d8dc3030e06c400b8d27007200446de81d30a02090c08d87e10fd21ff445e82651b8a16d42ed4265882e005c69387732a2e4f346c485e3238a078427a8db88487074c2808dc11b7a14fc07d80491b86061c0d8841700be166422f8855098e196c6e382430b6a16e42e38dc51ab6156c9e681fb0dfa192406794111b6e58f47de889c8487061c07d841703a61404024859908be131c6e38dc11b7a14fc6e181870362035c008856d113a22e43b885de83a737046de853f1b86061c0d880d7002e349c01c82428363124c0cb8dbc830f370406b80171a4e00e46df8505011215ac3e840fb9b8236ec07d849f1b8503ee6e08dbb0022005c6938dc319221f2c3f280d70b363f4400980fa82b7005c6938039002239f41c385011cba1dcc2f180f91b110546244805f032e339447c4145993e367400890871b6d050e2498dc2827b01ec00b8d270022017c07a81e710fe0b1c7f640f9802e349c0df80f70f761ef43fe87c90336005c69381bf00be078c0f08dc51b72156c6ab8c3501f1040e20b8049098a486a080c5e31ca503f607a8df6817b005c69380f70a9600442da88cb0bc6394c6dd80a59c464f647e84069885a121cb22873f0d6100c6018841500d212ec5a18a8c80d300c4027c415009e11fc29d8dc1193e005c69380330022580c6e1404f9b82327c06d80171a4e00cc008805f091212e403387bb0f8a1fac450804f0ada14ec2a180cf24e23722027cdc3002e349c0f88dc51c7207b46ad4037ab1e3d5c2594031806e356c00b8d271b76370c2cd8011006207c41028dc50b6e2792018c0171a4e00dc6ad80f51b7637046e1859b0022017c0188c9f031a563c06d89e50f8a1f8c2db88a1037a3714259821d0abe36fc067834129dd00c6027820d006200dc6ad8dbb1b82370c24f80171a4e166c73d8b7d1b7e16dc2818dc516ea) (ReplayFast.packedGroup 6 0x26b43d786d71b3a08dc4f4400f9b7a356c6e6800f0002005c6938d5b01ea00246df8dbd0826151402c808100d2528c01f87ed11161f2477484df0bc61b740228dc50bca362402981bd039633e401c808901aa02343d48db7053e087c13c93991b69014e0f581e7002e349c07a80091b7e15140408011036e370c0a28493093236ec6e08dc704d236ac0298db71efa33e2022cdbd001236fc6ad800100d2528c31a81431b8100fe0048dbf1b7a356c00084130a8a005c69380f500b20204008805f188a4facadc8f4319da56440ee83491b8a36246dc8d9d007e011426f888d0f56087c1118db50c3e436c6ab82e70752436420384050c5e1e540db877d056a3d52022c05f1732002462286dd008901a600b8d2701ea00246df84130a8a004402f8c4510fa22044458e8309be3d0c67695910dba37146c48db9173201168c0861f07521e541a1400f9ab636f40048dbf002e349c0088c9f0066003c02280832945011664f822b1b79003e6ad8dcd1b79000600b8d271ab603d40048dbf1b7a15140088501000237040348dbb0a0e33e40229183001e0f42041c881110a3a0c3e2911b27d5011600b8d2701ea00246df8545002201148208cf7037a36246e181df091a16e47e881530fc101a66ad80011b8214046de805f00d233e40418c9f098a118c6e281e70106327c6e185b9098a005c69380091b7e151402c801100be4fac3fa87ef110a528c24c8dc704d236dc2bf91c10aae3722041c0091b7e004406f8dc280d3356c0008dc10a0200246df8dbd0a8a005c6938011188a36ac0e58d8903be01a46db8083193e00cc06c8dc3093616e403381530f75020e262879080d336ac0268fb91ea9000628080171a4e03d40048dbf1b7a104c02c80810022017c282850319f236ec0268cff227a33dc0de8d8903be01a406e8db70562370c6da8d9d0b7200041118fd880d3077c00b8d2701ea36f40048dbf00d21fb43f787ff0d2a066c16385e51b8a07c461285631b920b3c16a8db7056236d2034c1df002e349c6de80111b9a4faa032c55300ca027c89989f080cb14a412590bc80a7017c16380cf0aae372416d82d5027636e2023c503293100c63888436802b178c27f400f9e8616f43fa88851fdd002600b800f19f2011c0228053001236ec28e84bb0485002601881bd00a610742ac80151b1200246e281e3002e349c07b800f19f2370c00880410b363f443f087e90ffa21e445e819b0332178c1c984f71d42140428b8dc1093e10f42f0813f02be53ba018c053001e33e40238045002e017c04f85170a3a54a40184053801e33e40238045001237146e180171a4e017c6de85b500a6027c28085170a3a37046dd8ee52b3a5262029c0091b8a370c6de85b506e6011c00b8d27002a362407b800f19f200440de80a51b7614740818dc103622e2446584c70bc6371c7e4867d0d6608344fa40478012371400a8d89001e33e46e184d7193e01946e0851700d236f424d803b037a02f201dc5b5002e349c0088dab003236ec2cd81791c45002600b8d27001e33e46e1801100a6140428b851d1b8236ec0048c9f2b1e1ef44399499008e36f2004c053001e33e4041809b0a3a36ec28b8dc10a02370c00b8d27001236f4a4c887110f652bc6ad81fb00750026029800f19f2020c04d80171a4e370c28e8dbb0b36010428b8dc1093e54a4290851f0a02002400a8d8901ee004420e8d9d014e3f4451a87e9098221e46e386610879029e6dd8dc31b82127c280807d00be31140f8923f0312356c02a81df014e130413492511b6e27446e440a7802e349c6ce8dc31b76166ca948dc70cf21e043308bcd165200940ca8ead1789020e00b8d27001e33e4029851d1b76145c6e095290a42140400a8d8901ee017c62280831eaa0272041c0171a4e370c2cd8041093e004400f8045193e3674ac787bd10e63bdca4c843d24de36f411d899d14da0d2c7f440538ab6005c69380151b1203dc0078cf91b86004402f80831b76014c05180a1287a06f400f8c9f1fa21ca427b87e1014e178c7f14053802e349c0418dbb008200546c480f700fa003c67c801100be0a7c05a801f008a4f3464f8d9d0dba014c17d82c7050e36d4111827f104e1efc3d5958f081e37040348dbc816b020c6dd85f50ab6005c69380151b1203dc0078cf91b86004402f8c45013e06f47e887e10ffa075c05a84fb177210942f1819b014e077c0f087e31ab636e464f8feb1f2d02d61e48c451d49020e0078cf900be311489e95f129d241641e48ea4801300540078cf91b86005c693805f010617c406480b50b360022064c0830be200540078cf9002e349c02f8041001336ec28e913d001253a205ac0171a4e00546c480f7001e33e4008805f016a20043df87e50192046c6dd81bd2b6d032602f82fb0106005c69380151b1203dc0078cf91b8600447e881bd0192327cac7816a8193011440b9041050a13ac6ee8e8e816b017c17d80830bc60e4c00b8d27002a362407b800f19f2370c008819f033a02d40ef81e1037a356c6dc82e107ba039473a8dc12c06327a041c55b001e33e46e180171a4e004402f91c91b760bec0f880831cf23a8417f84fb005236f46e08501293221c443c887b0f8a52bcac78d5b193e06240b04083802e349c6e1800f19f2156c8e48dbb0b36010400a8d8901ee00441488db50106))) (q (ReplayFast.packedGroup 6 0x2a6418d875901722a7456a860900a61d340218abf2422296c13d8627043628a456980b10c8a2b1411f858309ae4aea02cc65924b1014e567804f158a010c55f85c700a6244c45292592bd2086410987ac80a71d5c3bc82cd066e4962027c76d015a0cdc4b3404380860064023c21324b1010e02380430dfe2a5492c40479f0a2b3c021868f215e4962021cf85159e184c3a78a1d034a02b40238acb00862b543d18769155248441d58a5b106a096454e404380a6013c0638042809f1124459804e80a73e1456781a508ae01640298ad300be023c363405f8dfe39ac2bd86c680b33c440bb40539f0a2b3c31e81a5015a011c5658ac50b0e231c166805880873e1456781a5015a011c5658ac50b0e231c166805315a618f40218059956622cc23587791226244448288af0e5618648cc925880871bfc309857702ee1cb403b804280a73e1456781a50dfe184c32792b91d120974029857702ee14bc021805589d248da029c76b06d1013e7c28acf034a1bfc224844308ae013c32792b90ed609741b4404f88520b3405688c70ef2244c46b8acf24022b4a023c7a315524dbc5678659025501160568074807f45dc365881f1a8a0114131803e808b1bf41d38dec807f009427d932b1c5100ee32386fd074a220caa68e452a363d6c10740398c2e0f2404d81090f7100deade8ad88067036487280351eb100c666d91431945005ea0394ff27c217f2009cb9f0023189c49a82ef0f39003e007800da986374a004c0370a0200c46dd800d002612dc6e080091b7e141467c8cff082a0134008800f193e122400b8d270066036c03387bd1dee06f467b8d8901ee046c2cc8b4908c900de008800f193e004c24480171a4e00cc00680311b7612dc6e080db00ce1f14450800902ad00c600b8d271b86166c008800f193e00246df8411001a004c0198489045a370425e8dc709523672009c031002636ec00781d1193d00c600b8d27001e327c019806b001236fc01b80131b76104400b8d27001e327c01987bd10e600c201bc0391b82003401b847f003e004c6dd80091b7e017c62285010a0e019467c4039801236fc0098dbb0822003c64f801101b6128c2818711240900de0098dbb001e327c00680091b7e00442a980371b81004e009800d001e013a009d50f0019003e0078dc11b86004c6e384ab0071004e6e1800d002612ec20a805f009201e40c48d5b0666005c69380f5001236fc0078dc10a7a0204008846d04d237246ce8db7059e037443f910b03ce07946da8dc51b72157c6ab40399b86003400984bb082a017c02480790312356c1998b888027370c0078dc1001a00246df80171a4e00446dd80410822127c281859b086a21c443b886f1176123c36e80130982371c01285e08027005c6938dbb008200246df8411001e37042818dc30b36127c21a88770fce004400989d716ea06242988d5b01ea3f440de90b88027005c6d4400f801a543c00684bf0aa6003c7798d5a801f003c00b8d271b8636ec2cd800d097e154c0048c450026367401c8cf92082205ca948eeb056618d47ed84b51b8a1c9c8c085b7177d00e600b8d2701ea01540048dbf08220104040803b0f521fb401c403b801236fc2088507002e349c2cd8041007e10ec07a8011046e047401d87e0807f005c01f8d268027003c00b8d271b8636ec2cd80091b7e1044020800d097e371c3c084a5002633e42838435007f21c401dc7eb007338e41e84013a0820174a948b85004a0b346f6812b146d003e106800d097e017c03c801f1c9d003600b8d270022003c0068039002600ec0c487d91b76370c867859b13c900ee6de8c9f0456005c6938033001a00246df8dbd002256ca009c00d1b7a00246df80171a4e00446e0803b294622143e28013193e00cc1124013801236fc0068dbd0076528c44088bb10fa21cc4458039041a005c69381bd002633e40e58d8901ee07540eb8dc1001e07b420985450102004402f87b1239e370c02385db0bbe047c6dd85991b8e009416686dd13c23e5c26f81390052481a01dc00f0912018447c403980723704006800f03da36f40048dbf00be311401d8189007e33e406b85052b361224030403fa0820b9429590b8807700e46e080091b7e36f42a28c9f11f200fa01cc00d001e36f40048dbf002e349c0088dc3007244fc0c48c9f0166126c67c94a31b5622046dd88bb21ed00e631a805f001e07b401c9199043900e631a8dc51b8600340078dbd001236fc0088189193e02cc24d8cf9171215dc01d400d9b7a370c2da8dc50072003c0f680091b7e151462286351b82124c01f8c9f03120594139800c807f00246df80171a4e004401980db006e019c6dd87c51142159c280850519fe33e2006c0171702370c0f680091a4e004402f821d02ca32549898edb001a3624aee8997131e279c0ca89c08073003c6de8dc30b6a371401c801b041a58aa01ccdc3001e07b400b8c45007208340b282731db6435449b4039807236f46e185b51b8a06f400781ed002e311410686110c6a05940b08013099a09cc0148cf90b5a2d247aa852d08c900e60de800f03da36f400b805f188a06240b2816104e6437400d802900f21b645c08dc30b6a371431a80390026021c67c40399b86003c0f6816101e600246df8dbd0826016404080171a4e00446dd80411fa2166c3f384cb13de) (q (ReplayFast.packedGroup 6 0x50e614878e827b07c41b7413b897a4bb209cce7b1fb614c2095c5c52641047e2418485005638aa02bc2d703ca0d5440d8056823b3a1c073847700f1045661a8fa48203040410c810b8216040435b81a10c01042e08082191321040627889430342040400c410980ba00fa080c2131e3502a6084811100ba00dc0898117021602a40a48a5717d205345888cc117021cfc3a3810107b640c2054c00b1982042435d8c01008a017401b811506920c543ae913f17fa2fa45c08da90b0202a425d88311ad21edc340835e822b33047408b110016295c08a811b8422120208acb811b52080439f858f0b22114428d871482172c2c5d681098506281a083c2c904463d02081cf850d7d040605f83f309024e3207ec0ad143103ee8bb85c081f30f2422640f78c1e0f5207ad061167902ce3b680b281e71be409c40ef807e2b62076c6c509f903963af814e81c702b41bc40e1823216140ca918b2292427a06ec58522d2509206ac0070d7d00ee38b876724ea00ea057c3ed064a4e4481c937c808308ec31f831704f63cdc960930f108220ec020882f11e6215c9408b410dc61b9c7f080d5037e141c16d854903c23c9a036ce4322ad016e8ac91752811004e18483c10cdd00066a28000802307e452440018c4e1814000805b04220724a7085ff0e7e0044195801280b700040dc80010c0a189ca9d805b035e26d439f85fb29c218e4a938e9707de1e7c036835704d500063318000802f269452e811714f500363d18ad8800302bc00b86270c0a03b4006929f0f3a1e7c39f85fb29c253bc2ae90e103d603741a28357017230040b3950701c21aec00584d10aee008474c8043050600043408d351ad205bc6fa40e181c21cc436d84c904d5038605c8b1081bb0034313879d0e7e5384870879f0c0a17ec91594ef253e017405780ed002e034410b821101de039c070804300e2122467080cd000634dc6968d31191e347c69d8d3500f6150416481e70b7a1f5a066c997034a264a038c0bb0db62bba006c6270c0a549c006403d834a4892006c6270c0a03740f780170c4e181449a873f29c2436c07980cd05d60fbc07a821d01c618e449a873f29c2073439a91f1037a189c99380170086438430285fb29de1cf405780ed232a107c77e800d0e121b7413580710fb213240d4800f043e27ac6f88dd91bc6343401e8d54801b010c00480230172300400684c901c903d649a873f29c2438430286270bf653bc39e8735264e01740578017041a52f4014818d0c7203d401180b909f230042bb86db12ce003a07ac3cb083e0082079c9350e7e03d2076c06d186a03b451d893481db189c30280dd982e18e2036c0ed0c4e18143ce879f0e7e0b8c2fd855d00d902be31386050cba005c31380af126a1e7c39f81ef29c2436ca4980dd042e03cc07acef9019d03ce106805d019a0fbca5e802909f24f4c00383ca81bb189c0579327002e1e7c49a873f29c2436ca4980b9180207bca77804301ba03cc0738fed043a0bac0e6800f27a613e400f86d700f103ce00b8627015e1e7c49a873f29c24c9c86d949301724384072c0a9141d038e0e58d6481bb033489a81ab228902be31386050aba02bca93806d8c4e3fb4036929729c102be915855d0c0a004438f82ef0e7e1d04a7080af057e41dca5e8029000e13e2057c55d00221cfca7086270e3e1cf43a082ed24561814057938b0c721cf477e86d70ce902be02e80170c4e18149e98703039a0f2c98080dd015e541c33b40dd93fe19da057c6270c0a0a5c22c93a109c1005e31386050c72037431382130c0a02bc103823f1d7a1e7c10d80cf0e3e1e7439f94e1297a00a427c801b20660d5c94f91990432005c8ca8577126e01e41a680a91379037e59989c9029a2b7206ec0cb0c4e02bc3028213261a08fa06cca5d14fe036453040838106298206cc31506fa053419c88430ff205fa06bd0a10d7d0326785841a817b183c64240b58ade0cda059c0590085029e18a8596814b0c94229408f8eee2a6a046c291079502260ca8322810f1e3c39d83ac8107145458440758c5a24b2035c92d068a4a42034d4df27c2041a02cc0ad066e26ea022c04500b21e045074065932e4572030c0ad1621011602e804480b3017405680750f0202b402c8b1080bf18ac767405986fa0e143c0805380ba2b62021c05d022900fe92c8053007e1bf402c8acb0e9a010c55f805f114e3acc50e821913661754af3405f80c22a74029803f0ce22a6418d80591596010c55f8047032a199c50e40479186216c19f403b8e9a1c5c1a086d10ece00ea01fc76d00be2b540308a9d00b22b2c0298043157e49640328a99008e28740ca803f10b6230c19d93bf14b607d455b403f80c22a740328a990636231c0128ad500862afc02c8acb0b0a014c48a88f70b7619142e88ad3007e0482032d259004a018454e8043157e0164565858500a6466430c8ac50b8e16ec48988c10bd617a40ca932b04522872030c05300c22b5437e874d1b421db4032805f815a017c4b340679eea1afa032c043157e098c029844124b20164021862080c3496436e802500b2014c3a683b727764cac0218abf00b22b2c2c293ab158a230c2e389150b76017e10c804480b3014c35f925900a60164381874d1d66258a02cc60900a61c0c3a680592346496202cc05300b202e41148a9d00b2) (ReplayFast.packedGroup 6 0x6c9c7879b13b604f200dc2131cd200ec000800f07c215bc10d8a0f28a6017439f87411d461aa40da801b0052027c27e8059132e019403581ad2bc60e34232853715722bcc5d49415174901ae01d805d154201f400885c9282a0364579808514490166000825a801f11ec734805d001e014c01d8186808f0a3c70c400f801e00ec02382191cd2300436d84890076283c0008213040e086c3388199227e01641f0806b10d10166000803b00ba06dc52b8059158e2a6c0a2831e80b3044ca2e8add166e2ccc65f863d02a5011e10c821b001e19c40238001040e0d14a4983d9213238bc20b826b080e03b2023c6492482038a007d26900761e04600804720d60c2438094e507ca0f9c13a80e71d9e0d14805826100b206340074059a9de0262023c6dd07f20634023805910d2379413a826d1b5e50f47228d0f1046376a02cc047031a1e0401d830f060e101c6d78f49225a020c39f874100f238bc1308d75003a009c02c80a10722369c532407984e220943984047808e3d24187803b0f022a3c0c68079014250f46bd40799e92101c183830f0f023a6401d8c0100f238bc13880d5001e1e7c18e8cd081ab081c1a24079a25a1cf43a08f49080e00ec349805d006e35d403c871d1ce60d1442881ff0406356452b80a901be0214a2e80031fda050492e819880f31e7c17d86fa80b33fb497094bd039e0542023c03b0f022a3c0c6886904ea09b4a1e8e4519fa059c6788d008077016406a805903a64f4c202805900f2011c323803b03a6183c325800103a208a4381879d237639e405f86351fa501e602c874d0301011e02c81d30e064acc33b81b9043201640e9870300761be4058860f03a200047d9862b06ce0efc49680bf01d201e4135403b8ce20744435803b00b20f64214864901ae074c114805d000200fc1bf81cd032e173c57b8adb0232011a01dc0590c92074c0e8870307b21d3401d879b03961bd201dc05d00b2074c114803b088219242df80d703aa00fc2e7835d00b2017401f81d304521de4489883d067208543d641d58eb21d5457a8a9714421c4c57541d38d7e01620e8c0590d7e01643b4873d0002017411493d30e060edc103821b043210240db816503a211542228459089627fc0a08079288600b40e9825104d5074e10d82070c1e385c6c1812683a31c0c33b41cd807e0dfc51141cb8a32526a0e0c0cb0469038e37e8676819b4e4c3ce40998abe599a02cc2130ce2086407181c100b21c7c38e80190c1e15dc822903c80b301740e081cb0002038c02c83c10dde1c0480581410032492c31180991c7a103474d90910059016600c833700ba01640e080e30eda03dc75e879b0e7e2134066814113d234e20e0c6710032017419b802501c608640d08059020207020e5c5950002072c683886910d60c1c3a09453268e35d20e5c86910d60c3c183873d28a6033c11a80188383293401f85e7179503ce2ab8efc81c7038c338833701e602ec5ee876d0b963e82071c671066e017407140f381e607043c3818083830934079c36d068200040e5871703820edc1f08d791d7e18b407941c180020cdc0e58717004a0db43b381c1081a415c5268beb166a2fe46c68a8483970cdc3b3800100ba46843cd8619079a0f8401f85cf149a2fac59a90f117b9070623d876d0db506feb1a8798837704648a74181843206020dcd2ab0d7d06ce48981b1964e496207dc0fb0d7d06be33882cd015a16ec085c9910216134c78d40f3836a4d1407941a98e9a1ad203dc7370e9a5712020c07b0081067e03d91de82b7056c62f402387921c0430889f1258642b439b87990046067631582208337215c7648195064241b20ccc19917e61b64090419982920484338833700ce2faa0cbc0ad06fe2c020a4c7a316c5019e3a6806702921afc3a2873d0c96337c2bc9386816b0f8405a87a0831b086402241878432283a0bcc3bb0e1905ae0b582a5054e311a0b5cc37054630e20b3ccfd10060a946d2415b952230a20abc6970db5054e780883a82a318bcae0879e829316fc35f4133826a10bc3bd41038206084c5f9810314ae48a44518ec90b0a3b2c0ca93ab1679040e02e859917e648a42c288a9114622b445588f31d922114809861901de300c27381030dc21c2c3cc8be90ed2240c588410380ba03bc397864506723004271830281e706dc0da801b0291011e0ca9425114e011a05ac3e107860c141459283241602441d881f70689020679b88ed22a500e6088803880fb2ae450f808514b901ee09987a30266257c03d8979066e01744a38769015a000403e906b215e21ac49d840d0476361a03dc07b0266020405a85bb01e6040c09085d112d502d62208132810304cc02e80ad0eda25441bf80ee80f7257c489885900f604cc3b68979016a255c943807f80ba03ba03dc05d02a2244c47788a5107a2024338813300fa01ec4a3895106fe458c03f811113061be407983d90d7e0e5c090842912d61744914907912ea0c04499407f8266020403f86e70c8a1be44be415192ae01744898859250e00fc099414fa13a0a2c19683b107e2034a099ce69131503e63a185910b1a163c015813301f200b2030c1c1117e3ae2029c06106fa0e14734805280c339a40a7838b00c1053e73480ee82933c4c2eb83b0828b167454f402b80561c0432b8289167e1bda057c0af0f35)))) (q (q (ReplayFast.packedGroup 6 0x35c60a8c130d3e1b4c6088121181a0b14603848b0122303c07784e707fa013419a820b1809035e017829f01b202bc3a880bb0d3e1a64369812101be035c63d8c5d059e014c2008b6e81af1d2c3a8849718e6316c167805316de0fe4273402f81b2034c05780e3005e1a7c3558c791906310c167874d0e9e022c24484a318d61174ac285011e1e308a045c03529221f144508cf4805f01ac05780e32b760364069867b011631e463892932b7e037429f870b0852413c621803529221eec3de887b1022543463b959701ae3134017803308ce0902045c6990da6048406f808b18e6125c63d40df987a30fa045c1210e9a1cdc3a787830ea2037c6368c5d0a9a12440298c6723e611743dd87bd0a0221bc3e4808b1842565c37a8c751d5e104c26f86df1895037e3a6874b0ea2125c06f8c5a81c71d343a58751181a301c06fc733009e451a06ed5bf099e048206cc0d3015e01ac62a8c5318161a7c62884970da6048206bc6f11d5d034e03586bb04e90326035816b183a30641508c1a817701ac13a40af8f0a1cd431a8fb2814f1d343a784b71edd027e3a6874b097a055a04ccc590a4e307a04bc74b0e9e024449b8c5e80d7024c3c2873500d64eb204ac1890982062c6188c5b18be16e40ad409381221d2c3a7894d18bd02463a880530e9a1d2c0598a0e81071d2c3a88a5d26ba29aa035c73505c2403a033c74f007d01661f692fd165e1da4057405785160ef438082c3077a024404a814f034e068c069403f80b2083402c805d007e06bc08d81011226024c01d8b7b114a3b54936811724b100fe02c803f012e008e1008211068a008a01fc0930106025c04c806b007e015c01d805d0eda139c463800100ce0f641ae84290b25015e035803b0106027c912403f8076017401f8083012e1aec0a3844100ad0266041806b0132027e01d876d00ba00fc2739263027e1e8c4b08bd9168a4fc48a58154813301640418097078a0152041c059035e244c460808325fa0ef49be8619031e024c2f58eb90b0a2f02049c00100760522041c03b00ba496401d876d01ea020c07d8001118e00ec0d7891100b2046c3d192dd072a0f1a041c03b00ba06bc48982cd015a06c202cc083059a016401d805d24aa2dec92c810b0bcd020e04181a500a9020e04b805900ba00ec000876d010614cc3d1925917b249545bd8b63023217448a7408d874225fa041cf750031016601d876d007b01742734029903e3ea43838b2f00021b1c70b809320aa049a003c05d0ec203bc003808300021d843a9873d00ba00a401d803d00b2023422083d90852026448988a52452052204cc4e70ef102362df8b1c80b31cd401e80290076020c000876900b239340d28389011a171c3d18b5f15c606ec516408d834a56d202ac7a300762d9a01ec055005200ec00387690e6a0234587803c811b015402cc029007601743b4876700af48943d1896117b2013c3368b6a80ab1afc014c007000200a402a83d920e620a49de80570cce026404680c880af00a400383d908521d8400093550106015c2b8810d14ae04642d188a317e6066c07a40578ed21d9c02a8007005200041ec88291c5e49a435d9073277a2a3475384290ec21bf49aa808300ba1cd406483931b423d9c4b48a570232168c00188a91146004447180572132545c8e38e370f3e0304024902304d5015e3b0876718021d4c3858793115e14cc2e2846b04be34fc2e1822700ad0156014873d0b7e00a4003876100024d54041876900aa283c49b811707b210a42d088ad108a50145884055800e0dac3b08be90052001c84c84d70e7a43e43b087671802020c000805505ce08643cf861900b10156003802900aa426202cc059057614ca02cc8b11182404c5f9402980521d843b38c0101061da402c80bb1cbe002c235809f025211747558e15115237a408f88db1c42373c9008683014d027e01487610ece300402c80bb0016397c00380830c1e1bfc2d480d880b31d843b48b1101ae020c0008489033200a43b093550ece300400387690ea61cf439a805d013e2074a0a8a0f040a085c10681c100b1027e18a8bb717fa18f421880dd013e2c3c18140d7800212240cc80290ec24d543b38c0101061da43a9818700ba014c93d85c911462c44050c8af108e0c54780814d06be1a142e140298ec22fa2003c08300021da43b38761012e30049aa80070052028406b821917d2025c507927b11464cec58840d98b8a4f92053cb09014e2f7a06bc76100fd02863b08769012e1d9c6008007005200049aa80830ea61cd4050807f01ae1c1c71e8fad02322c449588b7281af1d843b387690002025c9aa800700fe3004014809e81431d8402e80ef0ed2025c3b080010ece3004003802926aa020c02e875318062ff45888be917e6139c5db850b062a136ca0081031bae241480a867f0531027e5818bfc812f00ec05c40078106000402e87610ed21d9c3a9873d18024d5460180ef16222fa45f98645062a4cec451927b141e001c5db84db2796048436b82192a9e139c54793cf2789001e3b0800117d2017407780830ece30049aa876916224cec451927b141e001c04b81210256083418140998de6006a046c1f50ae21cf40b68cff2bc5020e3b0807997ae01ae01d8b7a80b30d1406790f9050e0232014c63d0c8a2fea00dc21907c20edc00082130436) (q (ReplayFast.packedGroup 6 0x1362c68032807f0c94039402b807600aa01cc60f011500ae9128019809e006405680510d1d006601c801900c601ac02681af122623bc46b803f0056163401987470e861cfc034804f0c7e252c8a8812104ee13745bf825301a501ae015803f009e00e407c92dc80c7082c031804d807e00ac01c804f0d1e03e40d2402b8072006401590af017900ae027803900320f2401f865b009a1a3c09b870100d600ac14484f30d22457c15e40bd807e00e400c8615009e0f2416681af1226235c06c803f25ba49e48ce406b8cb60e7c02640698f4600e401d8b4480a3008c0d24039807e013c556800100a2042409f81af1226230442c883d12220d24280804f006601a401c806b018a161c31f86410f4602f40ca8eb920da3a442f7861b03d20b4c1eb84df1116219205ec03b145d01ae084813f035e244c41e806910b2013c01c8033148e04fc08481af122621640ca8e91079a013ca72926280d3013c081906080a3013c383803f0c2601ac084803f027e013c06f81af122620f4193806900a204cc088812306720c4c016895916fe02f41fa413380a20c9c194406980761db407a813f035e244c41e81091e7201a401d9255022649b2034c049009f00ec02787a300d1049692e8032809f01740274069847a2584034823b16260c5c79b8819108a2dac48e81af006a1a3a062c75705bd01a601f813d077a04d432d805d018a04cc034804d24da049492c89610eda010c3328f1b0701049632d812516162fc4558413d8eda04d4021865b034a0b340d7891300ba06c209ac05d041a06940d78913059a02b432d81b082674dec1f687211d5e04ae37591c2825310ac09041278b8a0482041c331041a020a08fc00128ba00ca085ccbf010a21040e2882f031e0aac13b83e11941041e38480c482071c1c307807a8203169c6e540fb84760cf2076c24f099a0482074c62d0339038e1dd89da807300e479c40df809600fa02cc00100650026004805881bb002437640d980123a9206bc0092325034e00482308197002440e40c98012286a062c00913e102f60048b548177002475940b98012406205bc0091c7902ce0048c84815f002466c40a78012100a04fc0090d4502660048f7e812f00247aa409580123682049c00927d9024600492f6811f00248de408b8012468a03dc0091d1501ce004874880cf1d7c486404b80ce01cc0bb86130a26012c03d805d06ed01ee03d821302b2108a041c0b30105021e004878e8107014c507407b801211240bb81a1103a32741dd8f0c80e700840d0406f80ba014a035c0092101019e38386ff02e101567c2803e809b1e8c02e812100760154004939f034a1b0c05c876d161e0834021873903661de2024c0091c9900ce7348032808f0024436403582be3bfa019cbf30f462d8c01d8bf2805f002405e402588620ecc1ce4021a54e195c013801d0dfe081410b8235068a011c0674009805e002403b80928013002404b874b0ea2005e10c84e6801300240578c5c801304840048493093e316c0108c588013005c3a687370e6a1d2c3a88033001231fc00586af004231a46208c5f0cc21cca004c033024200bc3a6874b004a1b6c13380210cf6317c6348009043200d2019c02f00ee00ca012c017005e1cd43a58024801300bc0358091239e30ec62780090596307a012c26700f5005e3a7803f002e024410680250e961d4400b874f012208643bd802f00e601bc09080ad0e9a01241fe8f6f2c1206241c185c5185e31bc619808f0b7a0d3c63e8b9918c90126012874b0ea2005c3a7809104321dec0908035024200bc743804c804b005c0488077005d0086017874d0e9e561a00bc02f0e9a1d3c0108c5d002e048401284a1092a3164ac38c5a804b005c090802118ba1d343a58c610db61a5c62d849318bd005e0108c5d00d6313c01787850f0e1d2c3a787830ea2009463084c1098e316c8228c5f0c72316407380951ffe31240338a0f2112307c062814318760af41508016804b01ac010802f0f0a1cd439d87870e961e0c8228c5f0c72039c7ff8b99027a102c62b808705da0dc41e7802500ee1c64abf4021805e012462f85770aae1d2c3a78021129901262ab802f01d601ac627874d0e9604842bf8049013e1b6c61d8c5b04ce19ec00482cb0132123462f4049805e0484630808318b201240538c5b0932317a041cc610242129462f404d98d230ac2e28a90806b1d343a5874f0ea204ca019c09118bd00be035826b015e00bc0268033017601ac62995bb0e9a1e1c3a587830db6122462e8c3f205202b43e18e2f106e312c15e82c905420be41fc8082806701ac057804d2b7600bc3a687350e9609d436d8489006a38bc05b80c9189e30ec624808b205200cc1648c630f761f0c36e82ed1e6220dc3929533020e56b40658faa819301ac3c38783057a024410c808381221d343a58751026a0c4404140b780d61e1c3c1802f009a02bcadd8275006a38bc15e874b0e6a1d4406480e911d2007405b80d701a6313a06bc74b0ea20a8462480d38122139c1059342816f1e1439a8c3b275a024201ac74f007e1d343a586db015a30ec0358c4f091240a43e288a1006a1d343a5875101de2ff411d91f7016e15b2026c06b181600bc3c38783181a301c0568e2f18120af4150874b00ce2a3a017c0af00d61d343c3874b0e9e1e0c3a880d3005e) (ReplayFast.packedGroup 6 0x101c896831d0e7e001c08e804b00e1000e18783090006084c05140039cd2000c008c2130279000e33880591cd20624184805d031a014c00e81bd000601ac01b80bd0eba458c039883b0b0e0284ac98044800739a400180850285000e0de801d1cd20c243388065002201740c680530006537c84a80a480cb01740c6805300fa04cc0a78003029a0faa022c08f003100b6734830f0612063402e80bb008a019c051813d013200b405c860d00ca061c04294150ce2051a016c0671cd2063405d8309061e028c183805d00a60074016807d0ce218340018133014e1d94a6f8d0904c21ae204cc0bb1cd201740a780119cd219c40a983091cd20bcc0c68011028a042c0a84091810a038a008c059032a00440e2408f86b206c2033c60f0171011602e83091cd202ec02c818d00a600740358a1500ce00e402240679cd20174184806b031a014c05d801d142a016418780a3006e18340458045a8ba037a01bce6900ba01ac0c68053003a19c405e9163108622ac50a810900ca45ec008402d861239a402e80bb00fa0192013c8150055007e2ad81ac803b084c10c8e6900ba059a00bc6bb002e1d8c0134017804e005c00e801f08a2115ca8780370c1a1aec97986510e7e03cc3574017802e009c22784470d7600b407880eb1bf64c6c01bc6bb024100b600b8455089e009c40f857e802f005c28880272a0e337435d9558802f005c5068026802f009c35d805d006e53e47eb8cdd1f062dfc985801700ce009c00c814b005618fc35d930b014a050c02e80ef02aa01643b3931d2801005e02e80ef006e33747eb8b7f0286118400c860d0aca10a407c8181011e005c46c88950a1e04f4106802c802f017435d80170089023e35d8027006e3374a7c8f8326163f5c5bf805d00cf0cbc06b402d83021aec02280ef004e10a404880a5062a4c3c016403780ba03bc00c80270d7610a42218525006e03e40c080990fb2011407f80670c9e00ac9879337062e059c04780d880cf4ae40528315261e019a07fc6bb008a15cc3298255273603fc06c80391db209b207fc019062e3cdc9878841005620bc8018277284e09ba04cc05d01de110c30686bb08524c6c32882551b2604442d38099014a0c5488b8067a45a00aa01bc4430c1a009c35d80372636194412a8767270900de01386bb0fb200dc12a8270806f1aec02285270a4a0174013802f01de48b45ab83c902ce047a016d5590055009e72b842902c213142ba8451089e009c73483490312006402e80ef062a00b42738149216e03e40aa803717ea0634054814d067235b46b4883b0b66564a01bc6bb068e081491b82511c3500b610c805d003203bc18a81890d7601140c680a9005a03e4109830902aa04f465f883b108e5694033402d81f6459c2cf40278d76058422784c508a210fc0b78e4b0032017401b804b1d3202b42be85750c1a009c09e817316fe2e6c01691af015203fc08f843307d24d6c07c8277010a0ab208fc13d023e03620b9c6bb04a609c2013ce0f1c66094c10680270afa15d4597876907322af20b7ce690149058673486bb1cae06240058a710286048422d86bb0ad251dc9b08f7701f21bf4106802b2a0e04f4042805902aa136c0d78d18824301143ec80e7024232ac0dd950f1be9048602287d901ce06cc0dc950f1949039e02280e70fb232bc70381212a1e37e2073c0451c06039c65781b51c0d039e0738d72825b012c0e5804d0b1e058409684c309924dcc867818d00de05bc0e481850c6a05d432f81731c0a17946c841759aa217946b7416f9bfa329c0b981851ad505862a89124825b080409681cb0b2205840b4c20d031905860b4806f02c234f46b8816f1c0d04b60e5858f009a012c09681c9030a063402281750aea18d48928e0b0bca37fa0e5c61521aa41ec0c6806f048a06146b890c91c0e13140b98cae81bb037489241c18912159a090c49b024106ee24e81208373126409041b78ba604820dac4ad024106ce25881208363173409041af88d604820d6c5e309f500ce3188032835706ac01941a78c1600ca0d2c605006500ee334803a823b012c08e4101883204020d0c76706c506761dd8be2833332f400c405b84763cdc420883b11e6215c18b805a832f0c5c18a80d282c71d7c0b1413b813e018c02a9325142901de84980770da603b47f4813b003e4d0a023c65b041a011c041818d23de03d205bc707016d000600080330b0a017407784e7031604f48fc847101ea0fb4052401980322ff203ec01900f9063600c8a0e802300640084065803201920c5c0190605062600c8c00830f006421041818032451a0bbc019255105c600c850a82db00641e7416b80323eb20b3c01905e1056e00c943482b3006473b41578032261a0aac01917d1054e00c8afe82a30064599414f80322b1a0a4c01916e5051e00c8af2828b00645d4414380322eda09fc019147d04f600c8a56826f0064555413580322a7a099c0191535042600c8a7a81f3006454740e380322c9206fc01914c9036600c8b3c81a7006456e40c580322cb205ec01914c1029600c8b10813f00645194073803229fa035c01914b901a600c8a1e80c70064524405580322892028ccbf02263aea027c019051a4e045fe403b87da470c5978001064a1da48ec80e3014a38d404f91ba8057300c00cc02b00aa00ec00c86bf2449))) (q (ReplayFast.packedGroup 6 0x50c00480ef062e0e4c09e819528ba04440b3818b17021834102873f1f66186475c8ecd118a0f340b688f32386085c01c400d803a01641c9805d0ece1c5c40f897f0c9e554c1e6854704ee037437d400980b20364004813d00aa003c0aa806707be029400680d9001204f402a800f07be029400d81430056136c100801702aa0174273820d06b206340b2814d1ad600dc97a801f1ad24684031400d80f250540b44009801e03640de8013001a02b43b4832507da03e40a18155010a161c00491c325f603343c5870b0c3200ec0e1818f0322064c1da82771d6a01b401f802b0bea0d94049800f01f2052417a82f70286021402e80ef037a0ffc02282ad003225a4029404580ba03bc0de804502cd014e68a8cf31a2608e4119870e8077036400683ed25f62cbc3b481bd00764d6ca8a9299020a50dc01f403b81b200341f692fb0c32470c385800f02aa0174077814301f20c943b480ad037a09dc75a806d007600fc015823b052600641ec896920e60324061805280cf004c028403b810a0aac416883f067a044c022818c801b004c02e800d014a017400984e70026050c0078027031a00ec022c1bd01b2044408c80790c1a2e04102873f0e8e3f947d98045017e0fbc07483b4808b18345c0873f275900ee8b18843101a071c042838e804f0c54037811302aa4cbc013814d00f200641ac81b10d35004e00d80d8801f003c009801101e9004e00d801300560114033803b00ba03bc1dd815500b22f8c2c38705003218fc034c0a502921d7c9584067808a017407783bb002600ac0888067028601645f184db0e0a006431f81550b0e02940b383150ebe4aec13b8b81040a1d1c68d4067802600ea022c059002600ac0a184db00f21614034806b11ea01c438580451186229c033407189b64ba48ad801901560622035c01300d2050c03c85851156019ea128429025232f4033406980ba062a022c0070f32056c9e1400f853e0174380800f01de0eec05a8069008a021a034c7010339003e07a8219001d019e1ce801880c706bc0c4401184320042030c019030203bc98b80a480bf1d6c0d78ec280af1d6c97540358726016401a9153005501561e28016801300ec0044045800e017402280190c2204f403c84e701f205c40d280e101ea00040bc4045808a015408680f480ab01443c4805d0c9218443068007035225a4029c143027a05dc84280f880a30174006404580ba0114006c00d026d011602e86110c1a0694022877b0b0a013c0ca819b100e2762027c09f06f603f2022c1a50c1a184409e808900f100e6385920f068a06248ad802a802f017404a8033002e006400983bd00b2041c0018039014a050c07784e70292060499c8315108220ec422882f1d92211c0aa80e50b0e1d7c5f788310c860624368876712fe207c30c81fd125e0f3406785e906b6034426c819f048e0aa201cc68b07da04aa019c0130dfe013a00bc0f9002702bc00b83bd26fa06ac0c7876907da004c00c80390c7e014497e40178066005c1f78052802f083402280130c223c54308934d002e04b40738e5f1f65011630880071f6500ce01980af003500ce0578045050a00cc3cf80538c562e7a019c04504ee004c00c80390c7e0174077870b0dc623c4019818f0356014c447858702a9014e0a39403028900ce0098019007218fc02282770e161b8c478883f050a1b7402e80ef077a0ebc18987410f3a46ec30c8053034e00cc043920f056a08240ed804325bd014e31f814327e60552022c013003200e431f83bd07620eb40c781ab0e820114160879d00a31e6c30c870b0bda050a022c3bd075a1d041d881a3019a457a01cc057005500de2ae81ac80270ef414a40038432000c7349199014a017473480030426004c0778059031a014c00e91631086203401b8ee301b100de9ce818f00a1003e00180110426003c07b821b1d9e03543cf40139cd204f2008c0131cd20042009c05d1cd2063402980130a0200e400985011cd200dc001818d003a015400d804480ab210c4068ee3265a0492022c60d00ba03bc029801d20d604bc0698151004e0062009ce69078200740098843101a016405b801b1dc6038a009c05d1cd203bc0c68053003a3ce48b18013008900de7348003006e0632009c02f0026051a022c10301c500e602e805f01dd00de02e80ef0782014c00e8059016e41ac00d800700ce1e7441d8843079a215c455858901c603142c29425006e0e742148198804f01642c3831522c61d7c41d88472b261ecc76981890c7e009a001c00300ba39a40c6805304260114307805529ca0b6410d863500723f4c26b861900ba007402c867100c6019c034814f026a06540304067832e0ce2031c83b10863b244068e2d02a23b8c03140558006084c734818d00ba014c00e83cd00b221a41f180ef032e015419c4065857203b2022c21b0089015641d884710ae015476981510b12018a02ac0550b12034a02fc01b00c90116734805d031a014c001805f0426186402e801d29ca3e4416c808b01de0114032883b10863b244068067027e0164007806322ae00aa033c0671dc60162033c09101bd019600e8f3922c619c40694045827a0364a2d81c6806f06dc09485a4805b0634029814104ad000e001830f103e3b3c03a87a680070c1c02e8e69031a014c01680030e061bfc058892d1c2e) (q (ReplayFast.packedGroup 5 0x184c01585ad0b560444214919d11be21140304007800200240108001000e00240098613001e54a422b82171f6603a4006400f8002001c3a380090026012c0988101002208147f283af001e0fbc8db400f8b1e012c30980c1013a04e40078fcd00c900462c7804d0f1605f400a800f8aba06fa006c58f0c26085c1028fb31fca18ac3b786ac800f002400980010c2616b4063928f0246016410b82051f663774a8a80e90c561dbc1da400180fe003410c807f00020a7c03c8009000e1c1c0074001802204f403c803d00fe05dc000802b0012003402c858528ba055400b80d9003601a2000c0f9007a01e4008833102ee000400c818101f6210442188db115600940a1800d00b2032c0aa94251daa0f2c09384290039000637e8649002201e41ec867308521b3436b81890002001c3ce81550c32049c02f401d8012183c2bb802f00ee18e200dd31106e9005e31f86450032271c0c4401380660252008c051041a0032007c05d0c1e01ec05b805909ce05ac0708158801b05540c68007001a0044007811700f10046004860f1f65003e4a6800f040200240c6806f000e18ac83181151a723a1cabd826a801f01743d6802c801b003c00485770426003400c804700f1003e004860f0aee18e430c8059129a063402e87ad0282352c03c806f0a0247bc93d908d114622b426b853d1d921fec407884519be3ae40bf81830032036c07d81c111361ffc3e4910511fa071a006c703012e2f9a004c1550012000c007400982aa004407c805900ba03bc0a18009001a0074106814909ce0634009802b002e09dc08d80a519b6212441e93f100320f64a498f9f0e3a057200bc1490012005c08d80a4802f25ec66d4013822e01e400e8149022205542c3831702ae136c13d80410062015c00c80a503120d641178624801b000c0aa801101f20164004805d01de0c5c0a184e71e72210441d88f31d92215c006802b09b609ec8ab94090d0e1b92006c00d02aa0044004839324d2004c0c4805d01de00242738f39107601642c3875b290649a442381490dae06bc106818d002e336c052401789020304004805d01de139c79c883b115e18440c681b1227618645c340138dfa0a740d0400d82aa004407c80590b0e002402e80ef062e050c00c8083030203ec0408841108a00ac47988310312003401a401180b2161c004805d01de0c5c0a1801109ce003c01185710056006426d863f00263ce4420883b11e63b243d992e922ae1d4c9cb40138022003c011802b0ae2006431f814900b2161c004805d01de0c5c088820d0422063408b816300f20294363818901521d6c14d8ef4801f017427380590b0e) (ReplayFast.packedGroup 4 0x734800900023e14004800d00920554007801900ba002400680ef000e0014000804b0db6002c00181890c7a1d6c09e8317000201642c3945d1dea044414d40038002002402586130e0e16a40c4805d0006010c1c181af002203bc0278059040a065452c8d968023026c1e481d8801f001c06c400d8006001c07a807f0002002402580050016062402e801900060604273810e800b001400480010096184c10b80c7103e08143b3920f0ca2033c2c593de800b0174001800700320014006802b00861d9c07a80ef00b603e2006c05d01de00140018043031a002402c80b702d6044c013802928ba034a002c0090006057c0bd8004800f002400686ff000e559404680ca800f001c02e800900260004025861303121b6c005824902aa06340008009009606bc0d88e26801b000c00380430012004c000804b0c26017400681890db6002c1248155035e37e2006c155000e158400c802b0c7e000c0c6805d0012004c02c8587001a02dc077813b022601a2006c00d07e24482006c78b0002000c00480130c26003c1f78ac1226a0032007c78b0ece1e9c066946b001b017400480010a1a184c31a8c2500b2005429a40078012000430980b3001200040108019000e1d9c00080090096002c3b4873f00ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39943 : (runProg 6 (evenMask 217) (s39943,get4 s39943 0) p39943).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3076 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h56 h64 h69 h80 h82 h84 h92 h107 h108 h112 h120 h127
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u48 := (R u112 Z2454 112)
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
  have good : Claims4 f s39943 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3445,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u112 (R u80 Z788 80) 112),(R (R Z4891 u56 56) u120 120),(R u112 (R u80 Z788 80) 112),(R u112 (R u80 Z788 80) 112)⟩,⟨(R u64 Z1624 64),(R (R Z5866 u56 56) u120 120),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R Z2346 u125 125),(R (R Z7759 u92 92) u108 108),(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3647,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1049,(R (R Z5289 u56 56) u120 120),Z1049,Z1049⟩,⟨Z1814,Z6702,Z1814,Z1814⟩,Z2623⟩,⟨⟨(R u65 Z421 65),Z3830,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1208 u20 20) u56 56),(R (R Z5485 u56 56) u120 120),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨Z1924,(R Z6982 u92 92),Z1924,Z1924⟩,(R u126 Z2807 126)⟩,⟨⟨Z570,(R (R Z4710 u56 56) u120 120),Z570,Z570⟩,⟨Z1400,Z5666,Z1400,Z1400⟩,⟨Z2083,(R Z7283 u108 108),Z2083,Z2083⟩,(R (R (R Z3123 u92 92) u108 108) u128 128)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3506,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z814 1),Z4961,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1701 65),Z6082,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2426 u48 48) u63 63),Z7817,(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩⟩,⟨⟨(R Z296 u69 69),Z3696,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1077,Z5342,Z1077,Z1077⟩,⟨Z1830,Z6818,Z1830,Z1830⟩,Z2651⟩,⟨⟨Z469,Z3868,Z469,Z469⟩,⟨(R u121 Z1270 121),Z5530,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1960,(R Z7049 u108 108),Z1960,Z1960⟩,(R u127 Z2868 127)⟩,⟨⟨Z626,Z4778,Z626,Z626⟩,⟨Z1475,(R (R Z5705 u56 56) u120 120),Z1475,Z1475⟩,⟨(R Z2160 u58 58),(R (R Z7508 u82 82) u108 108),(R Z2160 u58 58),(R Z2160 u58 58)⟩,(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3568,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z887 u20 20),Z5015,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1741,(R (R Z6386 u82 82) u108 108),Z1741,Z1741⟩,(R u57 Z2515 57)⟩,⟨⟨(R u71 Z322 71),Z3735,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1126,Z5380,Z1126,Z1126⟩,⟨Z1854,(R Z6874 u108 108),Z1854,Z1854⟩,Z2674⟩,⟨⟨Z489,Z4262,Z489,Z489⟩,⟨(R (R Z1336 u82 82) u92 92),(R Z5589 u107 107),(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨(R u7 Z1986 7),(R Z7141 u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2957 121)⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z4816,(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u126 Z1541 126),(R (R (R Z5758 u56 56) u107 107) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2212,(R Z7592 u92 92),Z2212,Z2212⟩,Z3355⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3596,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z969,Z5220,Z969,Z969⟩,⟨Z1761,(R Z6562 u92 92),Z1761,Z1761⟩,Z2576⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z3786,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u71 Z1163 71),(R Z5434 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1895,Z6898,Z1895,Z1895⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨(R Z541 u107 107),Z4462,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1366,Z5628,Z1366,Z1366⟩,⟨(R u71 Z2022 71),Z7227,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨(R u7 Z719 7),(R (R Z4856 u56 56) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u127 Z1583 127),(R (R (R Z5808 u56 56) u107 107) u120 120),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R Z2268 u48 48),(R Z7690 u92 92),(R Z2268 u48 48),(R Z2268 u48 48)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3452,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u80 Z795 80),Z4896,(R u80 Z795 80),(R u80 Z795 80)⟩,⟨(R u80 Z1646 80),Z5982,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u126 Z2382 126),(R (R Z7765 u92 92) u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨Z269,Z3661,Z269,Z269⟩,⟨Z1056,(R (R Z5304 u56 56) u120 120),Z1056,Z1056⟩,⟨Z1818,Z6719,Z1818,Z1818⟩,Z2632⟩,⟨⟨(R u65 Z428 65),Z3839,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1219 84),Z5497,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1937,(R Z6992 u92 92),Z1937,Z1937⟩,(R Z2821 u120 120)⟩,⟨⟨(R u80 Z577 80),(R (R Z4722 u56 56) u120 120),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1407,(R (R (R Z5677 u56 56) u107 107) u120 120),Z1407,Z1407⟩,⟨(R u57 Z2097 57),(R Z7322 u92 92),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u126 Z3207 126)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3522,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z827 1),Z4979,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1712,(R Z6130 u92 92),Z1712,Z1712⟩,⟨(R u112 Z2431 112),(R Z7838 u108 108),(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨(R u7 Z305 7),Z3712,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5349 u56 56) u120 120),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1834,(R Z6843 u92 92),Z1834,Z1834⟩,Z2657⟩,⟨⟨Z476,Z4002,Z476,Z476⟩,⟨(R u121 Z1277 121),Z5545,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1966,(R Z7103 u108 108),Z1966,Z1966⟩,(R u57 Z2940 57)⟩,⟨⟨Z632,Z4786,Z632,Z632⟩,⟨Z1487,(R Z5723 u107 107),Z1487,Z1487⟩,⟨Z2180,(R Z7520 u82 82),Z2180,Z2180⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3574,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z940 u20 20),(R Z5027 u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1749,(R Z6454 u92 92),Z1749,Z1749⟩,(R u121 Z2538 121)⟩,⟨⟨(R u71 Z330 71),Z3750,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1132 7),Z5393,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1863,Z6885,Z1863,Z1863⟩,(R (R Z2692 u20 20) u56 56)⟩,⟨⟨Z493,Z4306,Z493,Z493⟩,⟨Z1341,(R Z5608 u107 107),Z1341,Z1341⟩,⟨(R u7 Z1993 7),Z7158,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u80 Z679 80),Z4824,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u126 Z1546 126),Z5766,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2246,(R Z7596 u92 92),Z2246,Z2246⟩,Z3373⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3610,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1015 84),(R (R Z5244 u56 56) u120 120),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1765,(R Z6614 u108 108),Z1765,Z1765⟩,(R (R Z2586 u54 54) u58 58)⟩,⟨⟨(R u71 Z366 71),Z3799,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1171 71),Z5441,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1900,Z6904,Z1900,Z1900⟩,Z2748⟩,⟨⟨Z546,Z4546,Z546,Z546⟩,⟨Z1385,Z5641,Z1385,Z1385⟩,⟨(R Z2053 u56 56),(R Z7250 u92 92),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R u7 Z725 7),Z4862,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1590,(R (R (R Z5814 u56 56) u107 107) u120 120),Z1590,Z1590⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7734 u92 92),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3489,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u112 (R u80 Z799 80) 112),Z4921,(R u112 (R u80 Z799 80) 112),(R u112 (R u80 Z799 80) 112)⟩,⟨(R u1 Z1666 1),Z6002,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 (R u112 Z2390 112) 126),Z7798,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩⟩,⟨⟨Z287,Z3671,Z287,Z287⟩,⟨Z1064,Z5317,Z1064,Z1064⟩,⟨Z1822,(R Z6744 u108 108),Z1822,Z1822⟩,Z2638⟩,⟨⟨Z440,Z3858,Z440,Z440⟩,⟨(R Z1232 u120 120),(R (R Z5506 u56 56) u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z1951,(R Z7000 u92 92),Z1951,Z1951⟩,(R (R Z2849 u56 56) u63 63)⟩,⟨⟨Z603,(R Z4742 u107 107),Z603,Z603⟩,⟨(R Z1419 u20 20),(R (R Z5684 u56 56) u120 120),(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R u121 Z2119 121),(R (R Z7358 u92 92) u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u127 Z3254 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3545,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z859 u82 82),(R (R Z4988 u56 56) u120 120),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1729,(R Z6194 u92 92),Z1729,Z1729⟩,(R u127 Z2443 127)⟩,⟨⟨(R u7 Z312 7),Z3718,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1105,Z5357,Z1105,Z1105⟩,⟨Z1838,(R Z6847 u92 92),Z1838,Z1838⟩,Z2661⟩,⟨⟨Z481,(R Z4086 u107 107),Z481,Z481⟩,⟨Z1288,(R (R (R Z5556 u56 56) u107 107) u120 120),Z1288,Z1288⟩,⟨Z1972,(R Z7118 u92 92),Z1972,Z1972⟩,(R u57 Z2947 57)⟩,⟨⟨Z644,Z4793,Z644,Z644⟩,⟨(R Z1497 u125 125),(R (R Z5744 u56 56) u120 120),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2188 u108 108),(R (R Z7548 u82 82) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3326⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3583,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u84 Z944 84),(R (R Z5048 u56 56) u120 120),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1753,Z6506,Z1753,Z1753⟩,(R u121 Z2547 121)⟩,⟨⟨Z334,Z3757,Z334,Z334⟩,⟨(R u7 Z1141 7),Z5406,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1868 u108 108),Z6890,(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u84 Z2701 84)⟩,⟨⟨Z514,(R (R Z4359 u56 56) u120 120),Z514,Z514⟩,⟨Z1349,(R (R Z5614 u56 56) u120 120),Z1349,Z1349⟩,⟨(R u71 Z2007 71),(R Z7178 u92 92),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u80 Z689 80),Z4832,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1559,Z5781,Z1559,Z1559⟩,⟨Z2256,(R Z7633 u92 92),Z2256,Z2256⟩,Z3380⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3632,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R Z5255 u56 56) u120 120),(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩,⟨Z1788,Z6646,Z1788,Z1788⟩,Z2607⟩,⟨⟨(R u71 Z370 71),Z3805,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1177,(R (R Z5461 u56 56) u120 120),Z1177,Z1177⟩,⟨Z1909,(R (R Z6949 u82 82) u92 92),Z1909,Z1909⟩,Z2761⟩,⟨⟨Z554,(R (R (R Z4610 u56 56) u107 107) u120 120),Z554,Z554⟩,⟨(R Z1389 u92 92),Z5648,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2057,(R Z7255 u92 92),Z2057,Z2057⟩,(R u64 Z3088 64)⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4868 u107 107),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u127 Z1595 127),Z5833,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2323,(R (R Z7744 u92 92) u108 108),Z2323,Z2323⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3500,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u112 (R u80 Z803 80) 112),Z4937,(R u112 (R u80 Z803 80) 112),(R u112 (R u80 Z803 80) 112)⟩,⟨(R u65 Z1694 65),(R Z6046 u82 82),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2401,(R Z7808 u108 108),Z2401,Z2401⟩⟩,⟨⟨Z292,Z3689,Z292,Z292⟩,⟨(R Z1073 u69 69),(R (R Z5324 u56 56) u120 120),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1826,(R Z6775 u108 108),Z1826,Z1826⟩,Z2646⟩,⟨⟨Z459,Z3862,Z459,Z459⟩,⟨(R u57 Z1244 57),(R Z5523 u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z1955,Z7016,Z1955,Z1955⟩,Z2863⟩,⟨⟨Z620,Z4768,Z620,Z620⟩,⟨Z1464,Z5696,Z1464,Z1464⟩,⟨Z2136,(R Z7384 u108 108),Z2136,Z2136⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3551,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z881,(R (R Z4999 u56 56) u120 120),Z881,Z881⟩,⟨Z1736,(R Z6358 u82 82),Z1736,Z1736⟩,(R (R u112 (R Z2501 u108 108) 112) u128 128)⟩,⟨⟨(R u7 Z317 7),Z3727,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1118,Z5371,Z1118,Z1118⟩,⟨Z1847,Z6861,Z1847,Z1847⟩,Z2665⟩,⟨⟨Z485,(R (R Z4242 u56 56) u120 120),Z485,Z485⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5578 u56 56) u120 120),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z1976,(R (R Z7133 u92 92) u108 108),Z1976,Z1976⟩,(R u121 Z2952 121)⟩,⟨⟨(R Z650 u69 69),(R Z4804 u107 107),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u126 Z1533 126),(R Z5753 u107 107),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2198,(R Z7588 u92 92),Z2198,Z2198⟩,Z3341⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3591,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z950 84),Z5198,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1757,(R Z6538 u92 92),Z1757,Z1757⟩,Z2556⟩,⟨⟨(R u7 Z340 7),Z3778,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1148 7),(R (R Z5415 u56 56) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1873,Z6894,Z1873,Z1873⟩,(R u84 Z2712 84)⟩,⟨⟨Z519,Z4414,Z519,Z519⟩,⟨Z1362,(R Z5620 u107 107),Z1362,Z1362⟩,⟨(R u71 Z2016 71),(R (R Z7205 u82 82) u92 92),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z3022 57)⟩,⟨⟨Z695,(R Z4840 u107 107),Z695,Z695⟩,⟨(R Z1579 u63 63),(R (R (R Z5793 u56 56) u107 107) u120 120),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2263 u48 48),(R (R Z7648 u92 92) u108 108),(R Z2263 u48 48),(R Z2263 u48 48)⟩,Z3386⟩⟩,⟨⟨⟨Z189,Z3641,Z189,Z189⟩,⟨Z1030,(R (R Z5274 u56 56) u120 120),Z1030,Z1030⟩,⟨Z1794,Z6682,Z1794,Z1794⟩,(R Z2612 u82 82)⟩,⟨⟨(R u1 Z398 1),Z3821,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1203 u20 20),Z5471,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z1920 u69 69),(R Z6961 u92 92),(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R Z2770 u125 125)⟩,⟨⟨Z561,(R (R Z4683 u56 56) u120 120),Z561,Z561⟩,⟨Z1393,(R (R Z5660 u56 56) u120 120),Z1393,Z1393⟩,⟨Z2069,Z7270,Z2069,Z2069⟩,(R Z3095 u58 58)⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4873 u56 56) u107 107) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1606,(R (R Z5857 u56 56) u120 120),Z1606,Z1606⟩,⟨Z2336,(R Z7752 u92 92),Z2336,Z2336⟩,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3446,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u80 Z790 80),Z4892,(R u80 Z790 80),(R u80 Z790 80)⟩,⟨Z1634,(R (R Z5869 u56 56) u120 120),Z1634,Z1634⟩,⟨(R Z2347 u125 125),(R Z7761 u92 92),(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨Z247,Z3649,Z247,Z247⟩,⟨Z1050,Z5290,Z1050,Z1050⟩,⟨(R Z1815 u107 107),Z6710,(R Z1815 u107 107),(R Z1815 u107 107)⟩,Z2626⟩,⟨⟨(R u65 Z422 65),Z3833,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1209 84),Z5486,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1925,Z6985,Z1925,Z1925⟩,(R u126 Z2815 126)⟩,⟨⟨(R Z572 u16 16),(R (R Z4711 u56 56) u120 120),(R Z572 u16 16),(R Z572 u16 16)⟩,⟨Z1401,(R (R Z5669 u56 56) u120 120),Z1401,Z1401⟩,⟨(R u57 Z2086 57),(R Z7288 u108 108),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 Z3204 126)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3517,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z817 1),(R (R Z4963 u56 56) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1703 65),Z6094,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2427 u63 63),(R Z7823 u108 108),(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨(R Z297 u69 69),Z3707,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1079,(R Z5343 u107 107),Z1079,Z1079⟩,⟨Z1831,(R Z6840 u92 92),Z1831,Z1831⟩,Z2652⟩,⟨⟨Z470,Z3875,Z470,Z470⟩,⟨(R u121 Z1271 121),(R (R Z5539 u56 56) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1961,Z7061,Z1961,Z1961⟩,(R u127 Z2869 127)⟩,⟨⟨Z628,(R (R Z4781 u56 56) u120 120),Z628,Z628⟩,⟨Z1476,(R (R Z5714 u56 56) u120 120),Z1476,Z1476⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7510 u82 82),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3569,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z888 u20 20),(R (R Z5018 u56 56) u120 120),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1743,(R Z6394 u82 82),Z1743,Z1743⟩,(R u57 Z2516 57)⟩,⟨⟨(R u71 Z327 71),Z3737,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1127 u82 82),(R Z5385 u107 107),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z1856,Z6876,Z1856,Z1856⟩,Z2680⟩,⟨⟨Z490,Z4266,Z490,Z490⟩,⟨(R Z1337 u92 92),(R (R Z5595 u56 56) u120 120),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u7 Z1987 7),Z7146,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2961 121)⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z4817 u107 107),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u126 Z1542 126),(R Z5759 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2213,(R (R Z7593 u92 92) u108 108),Z2213,Z2213⟩,Z3357⟩⟩,⟨⟨⟨Z141,Z3606,Z141,Z141⟩,⟨(R u84 Z1002 84),(R (R Z5232 u56 56) u120 120),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1762,(R Z6566 u92 92),Z1762,Z1762⟩,(R (R Z2581 u54 54) u58 58)⟩,⟨⟨(R u71 Z363 71),Z3789,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1165 71),Z5437,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1897,Z6899,Z1897,Z1897⟩,(R (R Z2741 u54 54) u61 61)⟩,⟨⟨(R Z543 u107 107),(R (R Z4502 u56 56) u120 120),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1378,(R (R Z5629 u56 56) u120 120),Z1378,Z1378⟩,⟨(R u71 Z2023 71),(R Z7228 u92 92),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z720 7),Z4857,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u127 Z1586 127),(R Z5809 u107 107),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2295,(R (R Z7693 u92 92) u108 108),Z2295,Z2295⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3454,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u80 Z796 80),(R (R Z4898 u56 56) u120 120),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨(R (R Z1654 u92 92) u128 128),Z5986,(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨(R u126 Z2384 126),(R Z7766 u92 92),(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨Z270,Z3663,Z270,Z270⟩,⟨Z1058,(R (R Z5307 u56 56) u120 120),Z1058,Z1058⟩,⟨Z1819,Z6720,Z1819,Z1819⟩,Z2633⟩,⟨⟨(R u65 Z430 65),Z3840,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1220 84),(R (R Z5500 u56 56) u120 120),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6994 u92 92),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z2825⟩,⟨⟨(R u80 Z583 80),(R (R Z4723 u56 56) u120 120),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1410,(R Z5678 u107 107),Z1410,Z1410⟩,⟨(R u57 Z2099 57),(R Z7333 u92 92),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u126 Z3208 126)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3524,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z849 65),(R Z4982 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1723,Z6138,Z1723,Z1723⟩,⟨(R u127 (R u112 Z2435 112) 127),(R Z7844 u108 108),(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩⟩,⟨⟨(R u7 Z306 7),Z3713,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5350,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1835,(R (R Z6844 u92 92) u108 108),Z1835,Z1835⟩,Z2658⟩,⟨⟨Z478,(R Z4014 u107 107),Z478,Z478⟩,⟨(R u121 Z1279 121),(R (R Z5548 u56 56) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1968,Z7106,Z1968,Z1968⟩,(R u57 Z2941 57)⟩,⟨⟨Z635,Z4787,Z635,Z635⟩,⟨Z1490,(R (R Z5729 u56 56) u120 120),Z1490,Z1490⟩,⟨(R Z2183 u108 108),(R (R Z7524 u82 82) u92 92),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3578,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z941 u20 20),(R (R Z5033 u56 56) u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1750,Z6474,Z1750,Z1750⟩,(R u121 Z2541 121)⟩,⟨⟨(R u71 Z331 71),Z3752,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1135 7),(R (R Z5394 u56 56) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1865 u108 108),(R Z6887 u82 82),(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z2695⟩,⟨⟨Z499,Z4318,Z499,Z499⟩,⟨Z1343,Z5609,Z1343,Z1343⟩,⟨(R u7 Z1995 7),(R Z7163 u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u80 Z680 80),Z4827,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1547,(R (R Z5776 u56 56) u120 120),Z1547,Z1547⟩,⟨Z2250,(R Z7601 u108 108),Z2250,Z2250⟩,Z3375⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3611,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R u84 (R Z1017 u82 82) 84) u92 92),Z5245,(R (R u84 (R Z1017 u82 82) 84) u92 92),(R (R u84 (R Z1017 u82 82) 84) u92 92)⟩,⟨Z1773,Z6622,Z1773,Z1773⟩,Z2589⟩,⟨⟨(R u71 Z367 71),Z3800,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1172 71),Z5449,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1902,Z6905,Z1902,Z1902⟩,Z2749⟩,⟨⟨Z548,(R (R Z4579 u56 56) u120 120),Z548,Z548⟩,⟨Z1386,(R (R Z5644 u56 56) u120 120),Z1386,Z1386⟩,⟨(R (R Z2054 u48 48) u56 56),(R Z7251 u92 92),(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4863,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1591,(R (R Z5825 u56 56) u120 120),Z1591,Z1591⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z7737 u92 92) u108 108),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3491,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u112 (R u80 Z800 80) 112),Z4927,(R u112 (R u80 Z800 80) 112),(R u112 (R u80 Z800 80) 112)⟩,⟨(R u1 Z1672 1),Z6010,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2391 126),(R Z7799 u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨Z289,Z3672,Z289,Z289⟩,⟨Z1067,(R Z5318 u107 107),Z1067,Z1067⟩,⟨Z1823,(R Z6754 u92 92),Z1823,Z1823⟩,Z2642⟩,⟨⟨Z452,Z3859,Z452,Z452⟩,⟨Z1235,(R (R Z5518 u56 56) u120 120),Z1235,Z1235⟩,⟨Z1952,Z7002,Z1952,Z1952⟩,(R (R Z2850 u56 56) u63 63)⟩,⟨⟨Z606,Z4745,Z606,Z606⟩,⟨Z1447,Z5685,Z1447,Z1447⟩,⟨(R u121 Z2126 121),(R Z7360 u92 92),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u127 Z3255 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3546,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z869,Z4989,Z869,Z869⟩,⟨Z1732,(R Z6218 u108 108),Z1732,Z1732⟩,(R u112 (R u80 Z2484 80) 112)⟩,⟨⟨(R u7 Z314 7),Z3719,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1110,(R (R Z5360 u56 56) u120 120),Z1110,Z1110⟩,⟨Z1839,Z6856,Z1839,Z1839⟩,Z2662⟩,⟨⟨Z482,(R (R Z4111 u56 56) u120 120),Z482,Z482⟩,⟨Z1290,(R Z5557 u107 107),Z1290,Z1290⟩,⟨Z1973,Z7120,Z1973,Z1973⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R Z646 u69 69),(R (R Z4796 u56 56) u120 120),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R Z1498 u125 125),(R (R Z5747 u56 56) u120 120),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2191,(R (R Z7562 u82 82) u108 108),Z2191,Z2191⟩,Z3327⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3585,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z945 84),Z5049,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1754,Z6514,Z1754,Z1754⟩,(R u121 Z2548 121)⟩,⟨⟨(R u7 Z335 7),Z3763,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1143 7),(R (R Z5409 u56 56) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1869 u108 108),(R Z6891 u92 92),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u84 Z2702 84)⟩,⟨⟨Z515,Z4362,Z515,Z515⟩,⟨Z1352,Z5615,Z1352,Z1352⟩,⟨(R u71 Z2010 71),Z7186,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3018⟩,⟨⟨(R u80 Z690 80),(R (R Z4835 u56 56) u120 120),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1564,(R (R Z5783 u56 56) u120 120),Z1564,Z1564⟩,⟨Z2257,(R Z7639 u108 108),Z2257,Z2257⟩,Z3382⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3633,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R (R u84 Z1021 84) u92 92),Z5256,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z1789,Z6650,Z1789,Z1789⟩,(R Z2608 u82 82)⟩,⟨⟨Z387,Z3806,Z387,Z387⟩,⟨Z1182,Z5462,Z1182,Z1182⟩,⟨Z1911,(R Z6950 u82 82),Z1911,Z1911⟩,Z2764⟩,⟨⟨Z555,(R Z4614 u107 107),Z555,Z555⟩,⟨(R Z1390 u92 92),(R (R Z5650 u56 56) u120 120),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u112 Z2058 112),(R Z7261 u108 108),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u64 Z3089 64)⟩,⟨⟨(R u71 Z742 71),(R Z4870 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u127 Z1597 127),(R (R Z5835 u56 56) u120 120),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2330,(R Z7749 u92 92),Z2330,Z2330⟩,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3501,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u112 (R u80 Z804 80) 112),Z4946,(R u112 (R u80 Z804 80) 112),(R u112 (R u80 Z804 80) 112)⟩,⟨(R u65 Z1695 65),Z6054,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2412,Z7810,Z2412,Z2412⟩⟩,⟨⟨Z293,Z3690,Z293,Z293⟩,⟨(R Z1074 u69 69),Z5325,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1827,(R Z6794 u82 82),Z1827,Z1827⟩,Z2647⟩,⟨⟨Z462,Z3863,Z462,Z462⟩,⟨(R u57 Z1248 57),Z5526,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1956,(R Z7023 u108 108),Z1956,Z1956⟩,Z2864⟩,⟨⟨Z621,Z4772,Z621,Z621⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5699 u56 56) u120 120),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2151,(R Z7393 u108 108),Z2151,Z2151⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3563,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z882,Z5000,Z882,Z882⟩,⟨Z1737,(R (R Z6362 u82 82) u92 92),Z1737,Z1737⟩,Z2507⟩,⟨⟨(R u71 Z319 71),Z3729,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1123 u82 82),(R Z5373 u107 107),(R Z1123 u82 82),(R Z1123 u82 82)⟩,⟨Z1848,Z6864,Z1848,Z1848⟩,Z2666⟩,⟨⟨Z486,(R (R Z4243 u56 56) u120 120),Z486,Z486⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5581 u56 56) u120 120),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z1977,(R Z7134 u92 92),Z1977,Z1977⟩,(R u121 Z2953 121)⟩,⟨⟨(R Z651 u69 69),Z4807,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u126 Z1535 126),(R Z5755 u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2200,(R Z7589 u92 92),Z2200,Z2200⟩,Z3351⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3593,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z952 84),(R (R Z5205 u56 56) u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1758,(R Z6542 u92 92),Z1758,Z1758⟩,Z2560⟩,⟨⟨(R u7 Z341 7),Z3780,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1149 7),(R (R Z5428 u56 56) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1879,Z6895,Z1879,Z1879⟩,(R Z2713 u120 120)⟩,⟨⟨Z522,Z4422,Z522,Z522⟩,⟨Z1363,(R (R (R Z5622 u56 56) u107 107) u120 120),Z1363,Z1363⟩,⟨(R u71 Z2018 71),(R Z7217 u92 92),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3032 57)⟩,⟨⟨Z703,Z4843,Z703,Z703⟩,⟨Z1580,(R Z5794 u107 107),Z1580,Z1580⟩,⟨(R Z2264 u48 48),(R Z7650 u92 92),(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3388⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3642,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1032,Z5275,Z1032,Z1032⟩,⟨Z1797,Z6686,Z1797,Z1797⟩,Z2613⟩,⟨⟨Z410,Z3823,Z410,Z410⟩,⟨(R (R Z1204 u20 20) u56 56),(R Z5476 u107 107),(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨(R Z1921 u69 69),(R Z6972 u92 92),(R Z1921 u69 69),(R Z1921 u69 69)⟩,(R Z2771 u125 125)⟩,⟨⟨Z562,Z4686,Z562,Z562⟩,⟨Z1395,Z5661,Z1395,Z1395⟩,⟨(R u112 Z2071 112),(R Z7274 u108 108),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R (R Z3118 u108 108) u128 128)⟩,⟨⟨(R u71 Z749 71),(R Z4874 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1611,Z5858,Z1611,Z1611⟩,⟨(R Z2342 u125 125),(R Z7753 u92 92),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3447,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u112 (R u80 Z791 80) 112),Z4894,(R u112 (R u80 Z791 80) 112),(R u112 (R u80 Z791 80) 112)⟩,⟨(R u80 Z1635 80),Z5958,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u126 (R u112 Z2377 112) 126),(R (R Z7763 u92 92) u108 108),(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩⟩,⟨⟨Z267,Z3651,Z267,Z267⟩,⟨Z1051,(R (R Z5300 u56 56) u120 120),Z1051,Z1051⟩,⟨(R Z1816 u107 107),Z6713,(R Z1816 u107 107),(R Z1816 u107 107)⟩,Z2629⟩,⟨⟨(R u65 Z424 65),Z3835,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1210,Z5494,Z1210,Z1210⟩,⟨Z1928,(R Z6988 u108 108),Z1928,Z1928⟩,(R u126 Z2816 126)⟩,⟨⟨(R u80 Z573 80),Z4714,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1404,Z5670,Z1404,Z1404⟩,⟨(R u57 Z2089 57),(R Z7289 u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3205 126)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3519,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z823 1),Z4964,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1704 65),Z6106,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u112 Z2429 112),Z7825,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨(R Z298 u69 69),Z3708,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1082,Z5346,Z1082,Z1082⟩,⟨Z1832,(R Z6841 u92 92),Z1832,Z1832⟩,Z2655⟩,⟨⟨Z472,Z3881,Z472,Z472⟩,⟨(R u121 Z1274 121),Z5540,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1962,(R Z7064 u108 108),Z1962,Z1962⟩,(R Z2874 u120 120)⟩,⟨⟨Z629,Z4782,Z629,Z629⟩,⟨Z1484,Z5715,Z1484,Z1484⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z7512 u82 82) u92 92),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3570,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z917,Z5019,Z917,Z917⟩,⟨Z1744,(R Z6410 u92 92),Z1744,Z1744⟩,(R u57 Z2518 57)⟩,⟨⟨(R u71 Z328 71),Z3738,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1128 u82 82),(R (R (R Z5387 u56 56) u107 107) u120 120),(R Z1128 u82 82),(R Z1128 u82 82)⟩,⟨Z1857,(R Z6879 u108 108),Z1857,Z1857⟩,(R (R Z2689 u20 20) u56 56)⟩,⟨⟨Z491,(R (R Z4301 u56 56) u120 120),Z491,Z491⟩,⟨(R (R Z1338 u82 82) u92 92),(R (R Z5605 u56 56) u120 120),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨(R u7 Z1990 7),Z7147,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2962 121)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4820,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 Z1544 126),Z5762,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2244,(R Z7594 u92 92),Z2244,Z2244⟩,Z3359⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3608,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1003 84),Z5233,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1763,(R Z6586 u108 108),Z1763,Z1763⟩,(R (R Z2582 u54 54) u58 58)⟩,⟨⟨(R u71 Z364 71),Z3794,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1167 71),Z5439,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1898,Z6900,Z1898,Z1898⟩,(R (R Z2743 u54 54) u61 61)⟩,⟨⟨(R Z544 u107 107),Z4506,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1379,Z5630,Z1379,Z1379⟩,⟨Z2030,(R Z7234 u108 108),Z2030,Z2030⟩,(R u121 Z3048 121)⟩,⟨⟨(R u7 Z722 7),(R Z4859 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u127 Z1588 127),(R (R (R Z5811 u56 56) u107 107) u120 120),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2310,(R Z7695 u92 92),Z2310,Z2310⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3456,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u112 (R u80 Z797 80) 112),Z4899,(R u112 (R u80 Z797 80) 112),(R u112 (R u80 Z797 80) 112)⟩,⟨Z1659,(R Z5990 u92 92),Z1659,Z1659⟩,⟨(R u126 (R u112 Z2386 112) 126),(R Z7768 u92 92),(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩⟩,⟨⟨Z272,Z3665,Z272,Z272⟩,⟨Z1060,Z5308,Z1060,Z1060⟩,⟨Z1820,Z6731,Z1820,Z1820⟩,Z2634⟩,⟨⟨(R u65 Z431 65),Z3841,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1222,(R (R Z5503 u56 56) u120 120),Z1222,Z1222⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z6997 u92 92) u108 108),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R (R Z2847 u56 56) u63 63)⟩,⟨⟨(R (R Z596 u92 92) u108 108),Z4734,(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨Z1413,Z5681,Z1413,Z1413⟩,⟨(R u121 Z2115 121),Z7341,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 Z3209 126)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3530,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z854 65),Z4985,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1724,Z6150,Z1724,Z1724⟩,(R u127 (R u112 Z2437 112) 127)⟩,⟨⟨(R u7 Z308 7),Z3715,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5353,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1836,(R Z6845 u92 92),Z1836,Z1836⟩,Z2659⟩,⟨⟨Z479,(R (R Z4038 u56 56) u120 120),Z479,Z479⟩,⟨(R u121 Z1280 121),Z5549,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1969,(R Z7108 u92 92),Z1969,Z1969⟩,(R u57 Z2945 57)⟩,⟨⟨Z637,Z4789,Z637,Z637⟩,⟨(R Z1495 u125 125),(R (R Z5740 u56 56) u120 120),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2185 u108 108),(R (R (R Z7527 u82 82) u92 92) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3579,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z942 u20 20),(R (R Z5044 u56 56) u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1751,Z6486,Z1751,Z1751⟩,(R u121 Z2542 121)⟩,⟨⟨(R u71 Z332 71),Z3754,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1137 7),Z5395,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1866 u108 108),Z6888,(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u84 Z2696 84)⟩,⟨⟨Z503,Z4350,Z503,Z503⟩,⟨Z1346,Z5611,Z1346,Z1346⟩,⟨(R u7 Z1996 7),(R Z7168 u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u80 Z681 80),Z4828,(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z1553,Z5777,Z1553,Z1553⟩,⟨Z2251,Z7603,Z2251,Z2251⟩,Z3376⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3613,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R u84 (R Z1018 u82 82) 84) u92 92),Z5248,(R (R u84 (R Z1018 u82 82) 84) u92 92),(R (R u84 (R Z1018 u82 82) 84) u92 92)⟩,⟨Z1779,Z6634,Z1779,Z1779⟩,Z2592⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z3801,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u71 Z1174 71),(R (R Z5451 u56 56) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1903,Z6906,Z1903,Z1903⟩,Z2757⟩,⟨⟨Z549,Z4582,Z549,Z549⟩,⟨Z1387,Z5645,Z1387,Z1387⟩,⟨(R (R Z2055 u48 48) u56 56),(R (R Z7253 u92 92) u108 108),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,Z3071⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z4865 u56 56) u120 120),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u127 Z1592 127),(R (R Z5829 u56 56) u120 120),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7739 u92 92),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3495,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u80 Z801 80),(R (R Z4934 u56 56) u120 120),(R u80 Z801 80),(R u80 Z801 80)⟩,⟨(R u65 Z1689 65),Z6022,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2393 126),Z7801,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨Z290,Z3674,Z290,Z290⟩,⟨(R Z1070 u69 69),Z5321,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1824,(R Z6760 u108 108),Z1824,Z1824⟩,Z2643⟩,⟨⟨Z453,Z3860,Z453,Z453⟩,⟨(R u57 Z1239 57),Z5519,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1953,Z7003,Z1953,Z1953⟩,(R Z2851 u63 63)⟩,⟨⟨Z609,(R (R Z4748 u56 56) u120 120),Z609,Z609⟩,⟨Z1459,Z5693,Z1459,Z1459⟩,⟨(R u121 Z2128 121),Z7375,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u127 Z3256 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3547,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z871,Z4992,Z871,Z871⟩,⟨Z1734,Z6286,Z1734,Z1734⟩,(R u112 (R u80 Z2489 80) 112)⟩,⟨⟨(R u7 Z315 7),Z3722,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1112,Z5361,Z1112,Z1112⟩,⟨Z1842,Z6858,Z1842,Z1842⟩,Z2663⟩,⟨⟨Z483,Z4114,Z483,Z483⟩,⟨Z1302,(R (R Z5574 u56 56) u120 120),Z1302,Z1302⟩,⟨Z1974,(R Z7130 u92 92),Z1974,Z1974⟩,(R u121 Z2949 121)⟩,⟨⟨(R Z647 u69 69),Z4797,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R Z1499 u125 125),Z5748,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2194,(R Z7568 u92 92),Z2194,Z2194⟩,Z3337⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3586,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z947 84),(R (R Z5051 u56 56) u120 120),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1755,Z6526,Z1755,Z1755⟩,(R u121 Z2550 121)⟩,⟨⟨(R u7 Z337 7),Z3775,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1145 7),(R (R Z5412 u56 56) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z1870 u108 108),Z6892,(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u84 Z2707 84)⟩,⟨⟨Z517,(R Z4386 u107 107),Z517,Z517⟩,⟨Z1358,(R Z5617 u107 107),Z1358,Z1358⟩,⟨(R u71 Z2012 71),(R Z7203 u82 82),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u80 Z692 80),Z4836,(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1574,Z5784,Z1574,Z1574⟩,⟨Z2258,Z7641,Z2258,Z2258⟩,Z3384⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3635,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R u84 (R Z1022 u82 82) 84) u92 92),Z5266,(R (R u84 (R Z1022 u82 82) 84) u92 92),(R (R u84 (R Z1022 u82 82) 84) u92 92)⟩,⟨Z1790,Z6654,Z1790,Z1790⟩,(R Z2610 u82 82)⟩,⟨⟨(R u1 Z389 1),Z3808,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1184,Z5468,Z1184,Z1184⟩,⟨Z1914,(R (R Z6955 u82 82) u108 108),Z1914,Z1914⟩,(R Z2766 u125 125)⟩,⟨⟨Z556,(R (R Z4639 u56 56) u120 120),Z556,Z556⟩,⟨(R Z1391 u92 92),Z5653,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u112 Z2061 112),Z7263,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u64 Z3090 64)⟩,⟨⟨(R u71 Z745 71),(R Z4871 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u127 Z1598 127),(R (R Z5854 u56 56) u120 120),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2332,(R (R Z7750 u92 92) u108 108),Z2332,Z2332⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3503,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u80 Z805 80),(R (R Z4949 u56 56) u120 120),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u65 Z1698 65),Z6058,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2423 u48 48),(R Z7813 u108 108),(R Z2423 u48 48),(R Z2423 u48 48)⟩⟩,⟨⟨(R Z294 u69 69),Z3691,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1075 u69 69),(R (R Z5337 u56 56) u120 120),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1828,(R Z6795 u82 82),Z1828,Z1828⟩,Z2648⟩,⟨⟨Z464,Z3864,Z464,Z464⟩,⟨(R u121 Z1265 121),Z5527,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1957,(R Z7032 u108 108),Z1957,Z1957⟩,(R u127 Z2865 127)⟩,⟨⟨Z624,Z4774,Z624,Z624⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5702 u56 56) u120 120),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z7491 u82 82) u92 92),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3564,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z883,(R (R Z5009 u56 56) u120 120),Z883,Z883⟩,⟨Z1738,(R Z6374 u82 82),Z1738,Z1738⟩,(R u57 Z2509 57)⟩,⟨⟨(R u71 Z320 71),Z3732,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1124 u82 82),Z5376,(R Z1124 u82 82),(R Z1124 u82 82)⟩,⟨Z1850,(R Z6865 u108 108),Z1850,Z1850⟩,Z2668⟩,⟨⟨Z487,Z4246,Z487,Z487⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5584 u56 56) u120 120),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u7 Z1981 7),(R Z7135 u92 92),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2955 121)⟩,⟨⟨Z652,(R (R Z4810 u56 56) u120 120),Z652,Z652⟩,⟨(R u126 Z1536 126),(R Z5756 u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2207,(R Z7590 u92 92),Z2207,Z2207⟩,Z3352⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3594,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z958,Z5206,Z958,Z958⟩,⟨Z1759,(R Z6550 u92 92),Z1759,Z1759⟩,Z2563⟩,⟨⟨(R u7 Z344 7),Z3782,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1158 71),Z5429,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1893,Z6896,Z1893,Z1893⟩,Z2719⟩,⟨⟨Z525,(R (R Z4458 u56 56) u120 120),Z525,Z525⟩,⟨Z1364,(R Z5623 u107 107),Z1364,Z1364⟩,⟨(R u71 Z2019 71),(R Z7223 u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3033 57)⟩,⟨⟨Z705,(R (R Z4846 u56 56) u120 120),Z705,Z705⟩,⟨Z1581,(R (R (R Z5804 u56 56) u107 107) u120 120),Z1581,Z1581⟩,⟨Z2266,Z7665,Z2266,Z2266⟩,Z3390⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3644,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1044,(R (R (R Z5282 u56 56) u107 107) u120 120),Z1044,Z1044⟩,⟨Z1803,(R Z6690 u108 108),Z1803,Z1803⟩,Z2619⟩,⟨⟨(R u65 Z415 65),Z3824,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R (R Z5478 u56 56) u107 107) u120 120),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R Z1922 u69 69),(R Z6978 u108 108),(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R u126 Z2803 126)⟩,⟨⟨Z566,(R (R Z4699 u56 56) u120 120),Z566,Z566⟩,⟨Z1397,(R Z5663 u107 107),Z1397,Z1397⟩,⟨(R u112 Z2074 112),Z7276,(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R (R (R Z3120 u92 92) u108 108) u128 128)⟩,⟨⟨(R u71 Z751 71),(R (R Z4880 u56 56) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u64 Z1613 64),(R (R Z5860 u56 56) u120 120),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R Z2344 u125 125),(R (R Z7755 u92 92) u108 108),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3451,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u112 (R u80 Z794 80) 112),(R (R Z4895 u56 56) u120 120),(R u112 (R u80 Z794 80) 112),(R u112 (R u80 Z794 80) 112)⟩,⟨(R u80 Z1640 80),(R Z5974 u82 82),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u126 Z2380 126),(R (R Z7764 u92 92) u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨Z268,Z3656,Z268,Z268⟩,⟨Z1053,Z5301,Z1053,Z1053⟩,⟨(R Z1817 u107 107),(R Z6717 u82 82),(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z2630⟩,⟨⟨(R u65 Z427 65),Z3837,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1213 84),(R (R Z5496 u56 56) u120 120),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1931,Z6990,Z1931,Z1931⟩,(R u126 Z2818 126)⟩,⟨⟨Z574,(R (R Z4721 u56 56) u120 120),Z574,Z574⟩,⟨Z1406,(R Z5676 u107 107),Z1406,Z1406⟩,⟨(R u57 Z2095 57),(R (R Z7310 u82 82) u92 92),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 Z3206 126)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3521,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z825 1),(R (R Z4976 u56 56) u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1706,Z6126,Z1706,Z1706⟩,⟨(R u127 (R u112 Z2430 112) 127),(R Z7828 u108 108),(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩⟩,⟨⟨(R u7 Z304 7),Z3710,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1088,Z5348,Z1088,Z1088⟩,⟨Z1833,(R Z6842 u92 92),Z1833,Z1833⟩,Z2656⟩,⟨⟨Z473,Z3990,Z473,Z473⟩,⟨(R u121 Z1276 121),(R Z5542 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1963,(R Z7097 u92 92),Z1963,Z1963⟩,(R u57 Z2939 57)⟩,⟨⟨Z631,Z4784,Z631,Z631⟩,⟨Z1485,(R (R (R Z5722 u56 56) u107 107) u120 120),Z1485,Z1485⟩,⟨Z2171,(R (R Z7518 u82 82) u108 108),Z2171,Z2171⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3572,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z938 u20 20),(R (R (R Z5026 u56 56) u107 107) u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1746,Z6450,Z1746,Z1746⟩,(R u121 Z2535 121)⟩,⟨⟨(R u71 Z329 71),Z3739,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1129,(R Z5388 u107 107),Z1129,Z1129⟩,⟨Z1860,Z6884,Z1860,Z1860⟩,(R (R Z2691 u20 20) u56 56)⟩,⟨⟨Z492,(R (R Z4303 u56 56) u120 120),Z492,Z492⟩,⟨(R (R Z1340 u82 82) u92 92),Z5606,(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨(R u7 Z1992 7),Z7150,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2963 121)⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R (R Z4823 u56 56) u120 120),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u126 Z1545 126),(R (R Z5765 u56 56) u120 120),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2245,(R Z7595 u92 92),Z2245,Z2245⟩,Z3372⟩⟩,⟨⟨⟨Z163,Z3609,Z163,Z163⟩,⟨(R u84 Z1006 84),Z5243,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1764,Z6610,Z1764,Z1764⟩,(R (R Z2585 u54 54) u58 58)⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z3795,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u71 Z1169 71),(R (R Z5440 u56 56) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1899,(R Z6903 u82 82),Z1899,Z1899⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨(R Z545 u107 107),(R (R Z4541 u56 56) u120 120),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1384,(R (R Z5640 u56 56) u120 120),Z1384,Z1384⟩,⟨(R Z2052 u48 48),(R Z7244 u108 108),(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R u7 Z723 7),Z4860,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u127 Z1589 127),(R Z5812 u107 107),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2313,(R Z7728 u108 108),Z2313,Z2313⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3458,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u80 Z798 80),(R (R Z4901 u56 56) u120 120),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u1 Z1663 1),Z5998,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 (R u112 Z2388 112) 126),Z7774,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩⟩,⟨⟨Z286,Z3670,Z286,Z286⟩,⟨Z1062,(R (R Z5310 u56 56) u120 120),Z1062,Z1062⟩,⟨Z1821,(R Z6738 u92 92),Z1821,Z1821⟩,Z2637⟩,⟨⟨Z436,Z3854,Z436,Z436⟩,⟨(R u84 Z1225 84),Z5504,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6999 u92 92),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R Z2848 u56 56)⟩,⟨⟨Z599,Z4741,Z599,Z599⟩,⟨(R Z1415 u20 20),Z5682,(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R u121 Z2117 121),(R Z7355 u92 92),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨⟨Z35,Z3531,Z35,Z35⟩,⟨(R u65 Z856 65),Z4987,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1726,(R Z6154 u108 108),Z1726,Z1726⟩,(R u127 Z2441 127)⟩,⟨⟨(R u7 Z309 7),Z3716,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1104,(R Z5354 u107 107),Z1104,Z1104⟩,⟨Z1837,(R Z6846 u92 92),Z1837,Z1837⟩,Z2660⟩,⟨⟨Z480,Z4042,Z480,Z480⟩,⟨Z1282,(R Z5553 u107 107),Z1282,Z1282⟩,⟨Z1971,(R Z7114 u108 108),Z1971,Z1971⟩,(R u57 Z2946 57)⟩,⟨⟨Z641,(R Z4790 u107 107),Z641,Z641⟩,⟨(R Z1496 u125 125),Z5741,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2187,(R (R Z7529 u82 82) u92 92),Z2187,Z2187⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3581,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z943,Z5045,Z943,Z943⟩,⟨Z1752,(R Z6494 u92 92),Z1752,Z1752⟩,(R u121 Z2544 121)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3756,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u7 Z1139 7),(R (R Z5405 u56 56) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1867,Z6889,Z1867,Z1867⟩,Z2700⟩,⟨⟨Z512,(R (R Z4358 u56 56) u120 120),Z512,Z512⟩,⟨Z1347,Z5613,Z1347,Z1347⟩,⟨(R u7 Z1997 7),Z7176,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u80 Z682 80),(R Z4829 u107 107),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1554,(R (R Z5780 u56 56) u120 120),Z1554,Z1554⟩,⟨Z2252,Z7610,Z2252,Z2252⟩,Z3378⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3620,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 (R Z1019 u82 82) 84),(R Z5249 u107 107),(R u84 (R Z1019 u82 82) 84),(R u84 (R Z1019 u82 82) 84)⟩,⟨Z1787,(R Z6638 u108 108),Z1787,Z1787⟩,Z2598⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z3803,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u71 Z1175 71),Z5452,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1905,(R Z6907 u92 92),Z1905,Z1905⟩,Z2758⟩,⟨⟨Z550,(R Z4590 u107 107),Z550,Z550⟩,⟨(R Z1388 u92 92),(R (R Z5647 u56 56) u120 120),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2056 u48 48) u56 56),(R Z7254 u92 92),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,(R u64 Z3076 64)⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4866,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u127 Z1594 127),(R (R Z5832 u56 56) u120 120),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7741 u92 92),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3498,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u112 (R u80 Z802 80) 112),Z4935,(R u112 (R u80 Z802 80) 112),(R u112 (R u80 Z802 80) 112)⟩,⟨(R u65 Z1692 65),Z6030,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2394 126),Z7806,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨Z291,Z3675,Z291,Z291⟩,⟨(R Z1072 u69 69),Z5322,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1825,(R Z6769 u92 92),Z1825,Z1825⟩,Z2645⟩,⟨⟨Z456,Z3861,Z456,Z456⟩,⟨(R u57 Z1242 57),Z5522,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1954,Z7014,Z1954,Z1954⟩,(R u127 Z2862 127)⟩,⟨⟨Z615,Z4749,Z615,Z615⟩,⟨Z1461,(R (R Z5695 u56 56) u120 120),Z1461,Z1461⟩,⟨(R Z2131 u107 107),Z7381,(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R u127 Z3257 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3550,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z873,Z4996,Z873,Z873⟩,⟨Z1735,(R Z6354 u82 82),Z1735,Z1735⟩,(R u112 (R u80 Z2495 80) 112)⟩,⟨⟨(R u7 Z316 7),Z3725,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1116,(R (R Z5370 u56 56) u120 120),Z1116,Z1116⟩,⟨Z1845,(R Z6859 u108 108),Z1845,Z1845⟩,Z2664⟩,⟨⟨Z484,Z4206,Z484,Z484⟩,⟨(R (R Z1310 u30 30) u58 58),Z5575,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z1975,(R Z7132 u92 92),Z1975,Z1975⟩,(R u121 Z2951 121)⟩,⟨⟨(R Z649 u69 69),Z4800,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u126 Z1530 126),(R (R Z5750 u56 56) u120 120),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2196,(R Z7578 u92 92),Z2196,Z2196⟩,Z3339⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3589,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z948 84),(R (R Z5054 u56 56) u120 120),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1756,(R Z6534 u92 92),Z1756,Z1756⟩,(R u121 Z2551 121)⟩,⟨⟨(R u7 Z338 7),Z3776,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1146 7),Z5413,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1871,Z6893,Z1871,Z1871⟩,(R u84 Z2708 84)⟩,⟨⟨Z518,(R (R Z4411 u56 56) u120 120),Z518,Z518⟩,⟨Z1359,(R Z5619 u107 107),Z1359,Z1359⟩,⟨(R u71 Z2013 71),(R Z7204 u82 82),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u80 Z693 80),Z4839,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R Z1578 u63 63),(R (R Z5786 u56 56) u120 120),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2262,(R Z7645 u92 92),Z2262,Z2262⟩,Z3385⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3637,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1023,(R Z5268 u107 107),Z1023,Z1023⟩,⟨Z1791,Z6666,Z1791,Z1791⟩,(R Z2611 u82 82)⟩,⟨⟨(R u1 Z392 1),Z3818,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1196,(R (R Z5470 u56 56) u120 120),Z1196,Z1196⟩,⟨(R Z1919 u69 69),(R Z6957 u82 82),(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R Z2767 u125 125)⟩,⟨⟨Z560,Z4642,Z560,Z560⟩,⟨(R Z1392 u92 92),Z5655,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u112 Z2067 112),(R Z7268 u108 108),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3091⟩,⟨⟨(R u71 Z746 71),(R Z4872 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1600,Z5855,Z1600,Z1600⟩,⟨Z2334,(R Z7751 u92 92),Z2334,Z2334⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3505,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z811,Z4950,Z811,Z811⟩,⟨(R u65 Z1700 65),(R Z6062 u92 92),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2425 u48 48) u63 63),Z7815,(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩⟩,⟨⟨(R Z295 u69 69),Z3694,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1076,Z5338,Z1076,Z1076⟩,⟨Z1829,(R Z6808 u92 92),Z1829,Z1829⟩,Z2649⟩,⟨⟨Z465,Z3866,Z465,Z465⟩,⟨(R u121 Z1268 121),(R (R Z5529 u56 56) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1959,(R Z7043 u92 92),Z1959,Z1959⟩,(R u127 Z2866 127)⟩,⟨⟨Z625,(R Z4775 u107 107),Z625,Z625⟩,⟨(R (R Z1472 u30 30) u61 61),Z5703,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z7502 u82 82) u92 92),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3566,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z885 u20 20),Z5010,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1740,(R Z6382 u82 82),Z1740,Z1740⟩,(R u57 Z2512 57)⟩,⟨⟨(R u71 Z321 71),Z3733,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1125 u82 82),(R (R Z5379 u56 56) u120 120),(R Z1125 u82 82),(R Z1125 u82 82)⟩,⟨Z1851,Z6867,Z1851,Z1851⟩,Z2669⟩,⟨⟨Z488,Z4254,Z488,Z488⟩,⟨Z1320,Z5588,Z1320,Z1320⟩,⟨(R u7 Z1984 7),Z7138,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2956 121)⟩,⟨⟨Z657,Z4811,Z657,Z657⟩,⟨(R u126 Z1539 126),(R Z5757 u107 107),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2210,(R Z7591 u92 92),Z2210,Z2210⟩,Z3353⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3595,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z961,(R (R Z5219 u56 56) u120 120),Z961,Z961⟩,⟨Z1760,(R (R Z6554 u92 92) u108 108),Z1760,Z1760⟩,Z2570⟩,⟨⟨(R u71 Z361 71),Z3783,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1161 71),Z5433,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1894,(R Z6897 u108 108),Z1894,Z1894⟩,Z2735⟩,⟨⟨Z540,(R (R Z4459 u56 56) u120 120),Z540,Z540⟩,⟨Z1365,Z5626,Z1365,Z1365⟩,⟨(R u71 Z2021 71),Z7225,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u7 Z716 7),Z4847,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1582,(R Z5805 u107 107),Z1582,Z1582⟩,⟨(R Z2267 u48 48),(R Z7683 u108 108),(R Z2267 u48 48),(R Z2267 u48 48)⟩,Z3410⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3645,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1046,(R Z5283 u107 107),Z1046,Z1046⟩,⟨(R Z1813 u107 107),(R Z6694 u108 108),(R Z1813 u107 107),(R Z1813 u107 107)⟩,Z2620⟩,⟨⟨(R u65 Z418 65),Z3825,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5479 u107 107),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R Z1923 u69 69),Z6980,(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R u126 Z2806 126)⟩,⟨⟨(R Z569 u16 16),Z4702,(R Z569 u16 16),(R Z569 u16 16)⟩,⟨Z1398,Z5664,Z1398,Z1398⟩,⟨(R Z2079 u120 120),(R Z7279 u108 108),(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R (R Z3121 u92 92) u108 108)⟩,⟨⟨(R u80 Z787 80),Z4881,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u64 Z1615 64),(R (R Z5863 u56 56) u120 120),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R Z2345 u125 125),(R Z7757 u92 92),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3443⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39943 ok39943)
