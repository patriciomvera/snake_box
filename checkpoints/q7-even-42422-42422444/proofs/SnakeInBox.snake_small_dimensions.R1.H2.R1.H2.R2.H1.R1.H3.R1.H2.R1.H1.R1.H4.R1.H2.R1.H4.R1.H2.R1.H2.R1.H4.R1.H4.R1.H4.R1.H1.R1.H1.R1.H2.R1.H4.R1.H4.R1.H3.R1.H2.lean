import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1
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
private def s41545 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260747) (lf 6272640667264605274138) (lf 90117)) (node (lf 123156108132504) (lf 1117024658312331376) (lf 123156108132504) (lf 123156108132504)) (node (lf 59928820162629) (lf 8265096220299510841420) (lf 59928820162629) (lf 59928820162629)) (node (lf 59930565173291) (lf 7305631303900850290696) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 1138699) (lf 3424627) (lf 7453250307880231714852) (lf 1138699)) (node (lf 4228243499) (lf 8412724187497681911832) (lf 4228243499) (lf 4228243499)) (node (lf 5704933443) (lf 9371981933915436531796) (lf 5704933443) (lf 5704933443)) (node (lf 62129856913489) (lf 5903624713299868942348) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1812111379) (lf 116557561364508) (lf 7305766430581369323562) (lf 1812111379)) (node (lf 7010591510958326464662) (lf 1053965465221333020) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2039961) (lf 9150666047623862812768) (lf 2039961) (lf 2039961)) (node (lf 1040507) (lf 7453340366678639755276) (lf 1040507) (lf 1040507))) (node (node (lf 88520954912905) (lf 963886877550231636) (lf 88520954912905) (lf 88520954912905)) (node (lf 14295802051) (lf 8634103147273783115830) (lf 14295802051) (lf 14295802051)) (node (lf 7181475939) (lf 104465953677374) (lf 7181475939) (lf 7181475939)) (node (lf 3326235) (lf 8781559987581718446100) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1597573) (lf 3359063) (lf 7453340374375221149722) (lf 1597573)) (node (lf 12013887651) (lf 819738698957897752) (lf 12013887651) (lf 12013887651)) (node (lf 1695823) (lf 9371927886321861476428) (lf 1695823) (lf 1695823)) (node (lf 7584194667) (lf 7010510420318724866056) (lf 7584194667) (lf 7584194667))) (node (node (lf 112709673787525) (lf 3416479) (lf 828755801064947750) (lf 112709673787525)) (node (lf 16107577518) (lf 9150638986443679940632) (lf 16107577518) (lf 16107577518)) (node (lf 1531287650685304852) (lf 9150593984532266614870) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 974947) (lf 6124994649384040972300) (lf 974947) (lf 974947))) (node (node (lf 46731190542357) (lf 139647305891868) (lf 130854233178222) (lf 46731190542357)) (node (lf 11585104749883086422042) (lf 1144046255204073500) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 122060489244826) (lf 9372026979807314968678) (lf 122060489244826) (lf 122060489244826)) (node (lf 140204243271902) (lf 6051225691885624573972) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 85232590957989897477251082) (lf 1035945571099918422) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1630279) (lf 1035940071326974010) (lf 1630279) (lf 1630279)) (node (lf 59930430972003) (lf 6124949611188743929864) (lf 59930430972003) (lf 59930430972003)) (node (lf 3424553) (lf 6125057705276382412822) (lf 3424553) (lf 3424553)))) (node (node (node (lf 2483134469) (lf 3490145) (lf 7453250305681208459296) (lf 2483134469)) (node (lf 1035923583015338118) (lf 1035911484024504344) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14966972619) (lf 8855491109851092566092) (lf 14966972619) (lf 14966972619)) (node (lf 69826438324327) (lf 909823890879496200) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1433745) (lf 819738704125280280) (lf 891813892429758502) (lf 1433745)) (node (lf 12416606357) (lf 116553870163996) (lf 12416606357) (lf 12416606357)) (node (lf 14967038163) (lf 8412724223781565628506) (lf 14967038163) (lf 14967038163)) (node (lf 991349) (lf 7674539165976971395084) (lf 991349) (lf 991349))) (node (node (lf 84022336846697872777953286) (lf 1116992772206690358) (lf 882809992917844030) (lf 84022336846697872777953286)) (node (lf 1144019320927797406) (lf 8633995060882726027318) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 123710025195735) (lf 720652914447876108) (lf 123710025195735) (lf 123710025195735)) (node (lf 3178761) (lf 7674566191972782178324) (lf 3178761) (lf 3178761))) (node (node (lf 2214846491) (lf 1026943869671735392) (lf 2214846491) (lf 2214846491)) (node (lf 14027382921) (lf 1080981565829988410) (lf 14027382921) (lf 14027382921)) (node (lf 61029942616103) (lf 5682272789415183171592) (lf 61029942616103) (lf 61029942616103)) (node (lf 3522871) (lf 936845489583292438) (lf 3522871) (lf 3522871)))) (node (node (node (lf 73735) (lf 3539307) (lf 7674701306558673305632) (lf 73735)) (node (lf 90068884532267569981440010) (lf 8634031073187070640152) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 132505178595533) (lf 8855419056655101018196) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203907735759) (lf 7453367386077380771848) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 2214731785) (lf 1035911484024225803) (lf 909818391173873702) (lf 2214731785)) (node (lf 11437512784544503578662) (lf 1080980466318344220) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14430150809) (lf 9150639022727563657306) (lf 14430150809) (lf 14430150809)) (node (lf 16712130775) (lf 828753600296828940) (lf 16712130775) (lf 16712130775))) (node (node (lf 18143619768341) (lf 136348502523962) (lf 7453376422963449479230) (lf 18143619768341)) (node (lf 14161584323) (lf 8855401025763917086774) (lf 14161584323) (lf 14161584323)) (node (lf 9371954918371161194654) (lf 882793496149786656) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3178773) (lf 936845489449074708) (lf 3178773) (lf 3178773))) (node (node (lf 14966579355) (lf 1117018059967332363) (lf 14966579355) (lf 14966579355)) (node (lf 129206375243971) (lf 1035953265466703930) (lf 129206375243971) (lf 129206375243971)) (node (lf 1108016365720846502) (lf 6272586614173472079880) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3522881) (lf 8191264178321450680342) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 155655) (lf 3490125) (lf 7453232287984164061210) (lf 155655)) (node (lf 1335331) (lf 819738698689249304) (lf 1335331) (lf 1335331)) (node (lf 12249124497688531386436) (lf 9150539935839179931724) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 109412288176133265261609002) (lf 720650714149552136) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 614411) (lf 3252619) (lf 96768029949988) (lf 614411)) (node (lf 7449600047) (lf 9150593950447406153752) (lf 7449600047) (lf 7449600047)) (node (lf 14698586323) (lf 9372026969911710318676) (lf 14698586323) (lf 14698586323)) (node (lf 1657386792527921232) (lf 792714907673067532) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 10134659219) (lf 123154631229468) (lf 7453367404769078444074) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 1035953265466703900) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232909840411) (lf 8855473108646722584676) (lf 52232909840411) (lf 52232909840411)) (node (lf 1007725) (lf 7674755338759085572108) (lf 1007725) (lf 1007725))) (node (node (lf 10268876937) (lf 1026937272601968724) (lf 10268876937) (lf 10268876937)) (node (lf 125908377182403) (lf 8855473083357955145782) (lf 125908377182403) (lf 125908377182403)) (node (lf 7181459491) (lf 12349038696) (lf 7181459491) (lf 7181459491)) (node (lf 3490077) (lf 6125012669280108625942) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1204363) (lf 3359067) (lf 6125057710773940551712) (lf 1204363)) (node (lf 6778298403) (lf 8412535036313332006936) (lf 6778298403) (lf 6778298403)) (node (lf 7449747535) (lf 8855446073854818779212) (lf 7449747535) (lf 7449747535)) (node (lf 7584194661) (lf 8191102041038283653128) (lf 7584194661) (lf 7584194661))) (node (node (lf 112159649513604) (lf 3539325) (lf 8191120071929467584550) (lf 112159649513604)) (node (lf 16107577488) (lf 9372062965723380514840) (lf 16107577488) (lf 16107577488)) (node (lf 14295916693) (lf 9150611998930776129622) (lf 14295916693) (lf 14295916693)) (node (lf 1007699) (lf 7231799293808627335180) (lf 1007699) (lf 1007699))) (node (node (lf 14295408787) (lf 954863185621057590) (lf 936853187909517374) (lf 14295408787)) (node (lf 8523341883) (lf 981884780365168694) (lf 8523341883) (lf 8523341883)) (node (lf 1826911) (lf 9372063010803357253738) (lf 1826911) (lf 1826911)) (node (lf 1148553160883421374) (lf 7010456383720266088468) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 119857371897994) (lf 1117010364392734806) (lf 119857371897994) (lf 119857371897994)) (node (lf 12027664488512300269574) (lf 1144026463994478650) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 107598678076773038304280644) (lf 7453115184498247565320) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3195179) (lf 738672809240461334) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630814725) (lf 3391845) (lf 891809493980594208) (lf 4630814725)) (node (lf 2617548809) (lf 1143997876692008984) (lf 2617548809) (lf 2617548809)) (node (lf 16040845519) (lf 9372026965513663807564) (lf 16040845519) (lf 16040845519)) (node (lf 69826438291535) (lf 1071953477465128968) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1695883) (lf 83566776221707) (lf 101166210678822) (lf 1695883)) (node (lf 1515685) (lf 128649974464540) (lf 1515685) (lf 1515685)) (node (lf 14967038103) (lf 9150593986731289870426) (lf 14967038103) (lf 14967038103)) (node (lf 8523817079) (lf 792721504742932492) (lf 8523817079) (lf 8523817079))) (node (node (lf 84023517546408279781031942) (lf 112159514787898) (lf 999903583229689918) (lf 84023517546408279781031942)) (node (lf 21475344416) (lf 7896161326730020814902) (lf 21475344416) (lf 21475344416)) (node (lf 140202833862871) (lf 76974069186572) (lf 140202833862871) (lf 140202833862871)) (node (lf 3326217) (lf 7010501419716539875348) (lf 3326217) (lf 3326217))) (node (node (lf 2080595991) (lf 1053965467436007520) (lf 2080595991) (lf 2080595991)) (node (lf 1613961) (lf 1026940568519524410) (lf 1613961) (lf 1613961)) (node (lf 108203214782563847118798918) (lf 792716006916276232) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473723) (lf 909828289865531414) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1122439) (lf 3285391) (lf 8191264183819008819232) (lf 1122439)) (node (lf 128654538793098) (lf 8265105198911463276568) (lf 128654538793098) (lf 128654538793098)) (node (lf 15101206733) (lf 8486511196778003169364) (lf 15101206733) (lf 15101206733)) (node (lf 131407411994799) (lf 8191246156226359771144) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10805715085) (lf 1080947482781679640) (lf 8781650069469870669862) (lf 10805715085)) (node (lf 101717107957911) (lf 1008923970718318620) (lf 101717107957911) (lf 101717107957911)) (node (lf 2040023) (lf 9372063002007264231514) (lf 2040023) (lf 2040023)) (node (lf 17114783927) (lf 792727002301153292) (lf 17114783927) (lf 17114783927))) (node (node (lf 1261025489527685140) (lf 139647305891898) (lf 909831585313407038) (lf 1261025489527685140)) (node (lf 15235342531) (lf 8412697182392592056374) (lf 15235342531) (lf 15235342531)) (node (lf 1843297) (lf 101166210785318) (lf 1843297) (lf 1843297)) (node (lf 3162391) (lf 909828289731313684) (lf 3162391) (lf 3162391))) (node (node (lf 8191210140627843104918) (lf 1053968763756265483) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8043708269824413548682) (lf 1144039658134208570) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9076870067985174806694) (lf 7305604282303086018568) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3195205) (lf 6051252716781923729434) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 286739) (lf 3260753) (lf 7453250302382673575962) (lf 286739)) (node (lf 3422871587) (lf 963853888912588824) (lf 3422871587) (lf 3422871587)) (node (lf 114912724082829) (lf 8855401037858544992332) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407411962027) (lf 7305649318299359805448) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1663115) (lf 3449251) (lf 101166076461092) (lf 1663115)) (node (lf 16040468655) (lf 8855464059666025971736) (lf 16040468655) (lf 16040468655)) (node (lf 14430134467) (lf 8634058128869695373398) (lf 14430134467) (lf 14430134467)) (node (lf 132507124760752) (lf 7305577262904345001996) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 10403111059) (lf 126453166161948) (lf 8191264189316566958122) (lf 10403111059)) (node (lf 136901614297241) (lf 1144039658134208540) (lf 136901614297241) (lf 136901614297241)) (node (lf 12765696389844702937114) (lf 9150639028225121796196) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 14093884496544902529118) (lf 5682272796012252938260) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12416458905) (lf 1053958870366240852) (lf 12416458905) (lf 12416458905)) (node (lf 15369674949) (lf 9150639002936354357302) (lf 15369674949) (lf 15369674949)) (node (lf 15369789603) (lf 999903578733396030) (lf 15369789603) (lf 15369789603)) (node (lf 3244321) (lf 6125039690877872898070) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597587) (lf 3539291) (lf 792724804620042272) (lf 1597587)) (node (lf 125355399856260) (lf 9150404799263056248856) (lf 125355399856260) (lf 125355399856260)) (node (lf 6375989319) (lf 8634103159368411021388) (lf 6375989319) (lf 6375989319)) (node (lf 893029) (lf 828755799051681800) (lf 893029) (lf 893029))) (node (node (lf 647185) (lf 3441023) (lf 855780697364217894) (lf 647185)) (node (lf 3691405331) (lf 981884780365135900) (lf 3691405331) (lf 3691405331)) (node (lf 1761367) (lf 9150621006130030886998) (lf 1761367) (lf 1761367)) (node (lf 111830139851395718072385586) (lf 6051225687487578062860) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 954846693886673028) (lf 1008906378532012043) (lf 108863463161926) (lf 954846693886673028)) (node (lf 69823216705591) (lf 1053942375476838454) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825498701911) (lf 720650715021967368) (lf 69825498701911) (lf 69825498701911)) (node (lf 3318163) (lf 6051252713483388846100) (lf 3318163) (lf 3318163))) (node (node (lf 18143888236557) (lf 1026940571136852058) (lf 18143888236557) (lf 18143888236557)) (node (lf 15503843527) (lf 1035944469373550650) (lf 15503843527) (lf 15503843527)) (node (lf 125909316706469) (lf 5682263782215928414216) (lf 125909316706469) (lf 125909316706469)) (node (lf 3375405) (lf 7010510428015306260502) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221568645) (lf 3539301) (lf 96767761514528) (lf 13221568645)) (node (lf 162734700544036) (lf 8486421091800106762264) (lf 162734700544036) (lf 162734700544036)) (node (lf 62128917192781) (lf 8412679184486756958292) (lf 62128917192781) (lf 62128917192781)) (node (lf 110621361574202983892762670) (lf 999900281473581064) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1433759) (lf 963853892201398296) (lf 7453340380972290916390) (lf 1433759)) (node (lf 101167016476820) (lf 1008918473160097820) (lf 101167016476820) (lf 101167016476820)) (node (lf 122609976631495) (lf 8855464095949909688410) (lf 122609976631495) (lf 122609976631495)) (node (lf 8523800679) (lf 7453205258689818394636) (lf 8523800679) (lf 8523800679))) (node (node (lf 118209782145171) (lf 123154362794042) (lf 1071965575314260038) (lf 118209782145171)) (node (lf 5033730115) (lf 8634031089679745056822) (lf 5033730115) (lf 5033730115)) (node (lf 140202699612375) (lf 96767090581526) (lf 140202699612375) (lf 140202699612375)) (node (lf 3260685) (lf 828753600833699860) (lf 3260685) (lf 3260685))) (node (node (lf 6375596055) (lf 1117015860944044043) (lf 6375596055) (lf 6375596055)) (node (lf 58829174317131) (lf 1117012562409111610) (lf 58829174317131) (lf 58829174317131)) (node (lf 131407143526599) (lf 7305586267904576503816) (lf 131407143526599) (lf 131407143526599)) (node (lf 3277119) (lf 7453340372176197894166) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1122313) (lf 3408241) (lf 792724804888477732) (lf 1122313)) (node (lf 7315218445) (lf 8855401009271242670104) (lf 7315218445) (lf 7315218445)) (node (lf 123709085556881) (lf 9371954912317672259668) (lf 123709085556881) (lf 123709085556881)) (node (lf 140203773452463) (lf 909801898499457032) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 11879456905) (lf 1143997876691730443) (lf 909823893161197610) (lf 11879456905)) (node (lf 135802102669479) (lf 1144031961552699420) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711950549) (lf 9150612004428334268512) (lf 16711950549) (lf 16711950549)) (node (lf 9372063017957162926262) (lf 101166882062348) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 101715094462613) (lf 1026932874555457612) (lf 8781560015069509140550) (lf 101715094462613)) (node (lf 1613893) (lf 9371927874227233570870) (lf 1613893) (lf 1613893)) (node (lf 193520556703776) (lf 12349472885) (lf 193520556703776) (lf 193520556703776)) (node (lf 3293463) (lf 7674701299961603538964) (lf 3293463) (lf 3293463))) (node (node (lf 53328528777241) (lf 1117019159478976523) (lf 53328528777241) (lf 53328528777241)) (node (lf 8634058124478159274122) (lf 1144040757645852730) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 66528037642343) (lf 8781343808202534502408) (lf 66528037642343) (lf 66528037642343)) (node (lf 3211591) (lf 828750302701420570) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1106053) (lf 3424597) (lf 855785094605422618) (lf 1106053)) (node (lf 15235063971) (lf 1053925882802176024) (lf 15235063971) (lf 15235063971)) (node (lf 936861435992506508) (lf 8486484170782192386124) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 130857656139946) (lf 738665112659066888) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 5167521805) (lf 3187075) (lf 7674701308757696561188) (lf 5167521805)) (node (lf 12819226791) (lf 8855473066865280729112) (lf 12819226791) (lf 12819226791)) (node (lf 8043744303020015894674) (lf 8412724221582542372950) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 958563) (lf 666609717644263436) (lf 958563) (lf 958563))) (node (node (lf 14161240211) (lf 136348502523932) (lf 111063023878218) (lf 14161240211)) (node (lf 32439015923739) (lf 1080992560946429980) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610245066907) (lf 9372063007504822370404) (lf 122610245066907) (lf 122610245066907)) (node (lf 140204310388959) (lf 7453160227091591118868) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 50029859676187) (lf 981902375839809622) (lf 50029859676187) (lf 50029859676187)) (node (lf 117111747289221) (lf 9372062982216054931510) (lf 117111747289221) (lf 117111747289221)) (node (lf 15772442819) (lf 5460866824533992112136) (lf 15772442819) (lf 15772442819)) (node (lf 3227943) (lf 7453205264187376533526) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1409359877) (lf 3318163) (lf 8191102054232423186464) (lf 1409359877)) (node (lf 88859811120685952352403462) (lf 963853888912834584) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027448519) (lf 8634112166567665778764) (lf 14027448519) (lf 14027448519)) (node (lf 69826572574827) (lf 8191120055436793167880) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 81605370723245044590002182) (lf 9328607239) (lf 999895885440335910) (lf 81605370723245044590002182)) (node (lf 12282388643) (lf 1080963973643681820) (lf 12282388643) (lf 12282388643)) (node (lf 65426780905495) (lf 9371999949413457674326) (lf 65426780905495) (lf 65426780905495)) (node (lf 1859795) (lf 828747003226963980) (lf 1859795) (lf 1859795))) (node (node (lf 47830836387863) (lf 1035927976698888203) (lf 1071967773800644682) (lf 47830836387863)) (node (lf 105015575691422) (lf 8043699250522946633782) (lf 105015575691422) (lf 105015575691422)) (node (lf 105784551419033653416149022) (lf 855758704245981192) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3482023) (lf 828750302298767380) (lf 3482023) (lf 3482023))) (node (node (lf 1279039888305635340) (lf 1080983766665396314) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 14027382981) (lf 1144030862041055290) (lf 14027382981) (lf 14027382981)) (node (lf 125909249589412) (lf 7453151213295266594824) (lf 125909249589412) (lf 125909249589412)) (node (lf 3522861) (lf 792727002972241942) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11074183301) (lf 3359083) (lf 909828290536620064) (lf 11074183301)) (node (lf 3959775267) (lf 9371864807339775852568) (lf 3959775267) (lf 3959775267)) (node (lf 12396716473473078771728) (lf 9150548947436481200212) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 132507192090799) (lf 7453340364479616499720) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1187857) (lf 1026904284635267079) (lf 7453376409769309945894) (lf 1187857)) (node (lf 30239992635415) (lf 1117004865827602460) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798001593970114710) (lf 8855473103149164445786) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986798647) (lf 7453223273088327909388) (lf 7986798647) (lf 7986798647))) (node (node (lf 7896026202252887867526) (lf 126450682773515) (lf 114361558171728) (lf 7896026202252887867526)) (node (lf 5570617411) (lf 8265105215404137693238) (lf 5570617411) (lf 5570617411)) (node (lf 140202699579599) (lf 909811795379175450) (lf 140202699579599) (lf 140202699579599)) (node (lf 3244303) (lf 792727002838024212) (lf 3244303) (lf 3244303))) (node (node (lf 12819112095) (lf 1035953265466703883) (lf 12819112095) (lf 12819112095)) (node (lf 99740291233317385788735498) (lf 1053965465221333050) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 135805726941351) (lf 675614717875765256) (lf 135805726941351) (lf 135805726941351)) (node (lf 3408193) (lf 7453367393773962166294) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9731907717) (lf 3506545) (lf 7674593222366639472676) (lf 9731907717)) (node (lf 1351139264657915916) (lf 8412697165899917639704) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 8855446076609906966672) (lf 9371972926716181774420) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 9372026984762365821102) (lf 8781650052977196253192) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 14027202705) (lf 9328607260) (lf 909828291207708714) (lf 14027202705)) (node (lf 105015642742935) (lf 1117012562409111580) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711852185) (lf 9371981940512506298464) (lf 16711852185) (lf 16711852185)) (node (lf 206716307161204) (lf 855785093665898508) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10805780631) (lf 1080976068271767559) (lf 999910174930747466) (lf 10805780631)) (node (lf 11953868503918561476612) (lf 8855446061760190873654) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15101206689) (lf 111062486573130) (lf 15101206689) (lf 15101206689)) (node (lf 3195163) (lf 7674728321559367811092) (lf 3195163) (lf 3195163))) (node (node (lf 87046200935750735069642768) (lf 1080992562758418538) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 44535388921869) (lf 1117024657037197370) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584161893) (lf 792721504474497032) (lf 7584161893) (lf 7584161893)) (node (lf 3342663) (lf 7674566195271317061658) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 155653) (lf 3342667) (lf 828753601236353050) (lf 155653)) (node (lf 123156108132496) (lf 1144046256076603504) (lf 123156108132496) (lf 123156108132496)) (node (lf 44535388872717) (lf 8412670172889455689804) (lf 44535388872717) (lf 44535388872717)) (node (lf 59930564976683) (lf 7453205256490795139080) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 106507) (lf 3473779) (lf 101166882258980) (lf 106507)) (node (lf 7449468971) (lf 8486511163792654336024) (lf 7449468971) (lf 7449468971)) (node (lf 6107619411) (lf 8855491114249139077204) (lf 6107619411) (lf 6107619411)) (node (lf 13577312605488510992464) (lf 6051198665889813790732) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1812127763) (lf 117656804573212) (lf 7453340383171314171946) (lf 1812127763)) (node (lf 9076653869361651925158) (lf 1080987063388209180) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1117015867253227672) (lf 9372026976508780085344) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 1007723) (lf 8191210129628363997196) (lf 1007723) (lf 1007723))) (node (node (lf 101715631349909) (lf 963886877818667092) (lf 101715631349909) (lf 101715631349909)) (node (lf 15369543875) (lf 8855464076158700388406) (lf 15369543875) (lf 15369543875)) (node (lf 7181492323) (lf 108864000188486) (lf 7181492323) (lf 7181492323)) (node (lf 3375389) (lf 999880488116797460) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1138823) (lf 3424599) (lf 8191210137324945391642) (lf 1138823)) (node (lf 15235113123) (lf 7822239225953552613400) (lf 15235113123) (lf 15235113123)) (node (lf 5436465227) (lf 8412724216084984234060) (lf 5436465227) (lf 5436465227)) (node (lf 7315742821) (lf 7305658325498614562824) (lf 7315742821) (lf 7315742821))) (node (node (lf 79174300680324) (lf 3441021) (lf 7010528451209908797478) (lf 79174300680324)) (node (lf 131953275027600) (lf 9371999915328597213208) (lf 131953275027600) (lf 131953275027600)) (node (lf 12544308434414017740820) (lf 9371954913417183887446) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 974931) (lf 792716007184711692) (lf 974931) (lf 974931))) (node (node (lf 10182728842672787832836) (lf 100059450884107) (lf 882809992380973118) (lf 10182728842672787832836)) (node (lf 1564735) (lf 1144050653250650140) (lf 1564735) (lf 1564735)) (node (lf 122060489179290) (lf 9372063008604333998182) (lf 122060489179290) (lf 122060489179290)) (node (lf 140204243271870) (lf 6125012668180596998164) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 85232590957989897410068490) (lf 1035945568885194763) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 47834057990211) (lf 1053954470104891450) (lf 47834057990211) (lf 47834057990211)) (node (lf 57731139264581) (lf 792710509358055432) (lf 57731139264581) (lf 57731139264581)) (node (lf 3457321) (lf 792723704437309462) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4630618117) (lf 3514795) (lf 101166882226208) (lf 4630618117)) (node (lf 1035927981061849222) (lf 1053925882802421784) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040714443) (lf 9150639015030982262860) (lf 16040714443) (lf 16040714443)) (node (lf 61030076833871) (lf 936845488643768328) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1695889) (lf 819738698689216523) (lf 909828290939273254) (lf 1695889)) (node (lf 1466533) (lf 119852807700508) (lf 1466533) (lf 1466533)) (node (lf 14430134471) (lf 8486511200076538052698) (lf 14430134471) (lf 14430134471)) (node (lf 958565) (lf 6051252709085342334988) (lf 958565) (lf 958565))) (node (node (lf 84023517438318590189256710) (lf 1116992772475125814) (lf 891817192172601406) (lf 84023517438318590189256710)) (node (lf 1144019320927797406) (lf 8855355989767643299894) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 123710025195727) (lf 96766419443724) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211529) (lf 720657311219318804) (lf 3211529) (lf 3211529))) (node (node (lf 2214846487) (lf 1035951068658057312) (lf 2214846487) (lf 2214846487)) (node (lf 1630345) (lf 1117010363385823290) (lf 1630345) (lf 1630345)) (node (lf 57731273252903) (lf 5903633718300100444168) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359035) (lf 96767090425878) (lf 3359035) (lf 3359035)))) (node (node (node (lf 188423) (lf 3162479) (lf 855771897110446112) (lf 188423)) (node (lf 129204361715875) (lf 9150539907251877609496) (lf 129204361715875) (lf 129204361715875)) (node (lf 15101206735) (lf 9150566961834990714964) (lf 15101206735) (lf 15101206735)) (node (lf 140203907735727) (lf 7674728314962298044424) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5435957257) (lf 1035911486507892760) (lf 8781559997477323096102) (lf 5435957257)) (node (lf 11437512784544503578646) (lf 1117009263874179100) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1843415) (lf 9371999951612480929882) (lf 1843415) (lf 1843415)) (node (lf 16712130743) (lf 7010510422517748121612) (lf 16712130743) (lf 16712130743))) (node (node (lf 13745439023113) (lf 136347495383051) (lf 891817186803892286) (lf 13745439023113)) (node (lf 15235326147) (lf 9150548930943806783542) (lf 15235326147) (lf 15235326147)) (node (lf 9371954918371161129118) (lf 87968782811168) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3195157) (lf 96766956208148) (lf 3195157) (lf 3195157))) (node (node (lf 12819095703) (lf 1117018061242564708) (lf 12819095703) (lf 12819095703)) (node (lf 129207314784459) (lf 1053967664244621370) (lf 129207314784459) (lf 129207314784459)) (node (lf 1071983720075411622) (lf 792718205939564552) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3547567) (lf 909809595080851478) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 155659) (lf 3178833) (lf 8191102050933888303130) (lf 155659)) (node (lf 2617548835) (lf 83566776254488) (lf 2617548835) (lf 2617548835)) (node (lf 12249124497688531386380) (lf 8043744298613848326220) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 109412288176133265261412394) (lf 6125057697579801018376) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1155211) (lf 3375481) (lf 1071953479344177188) (lf 1155211)) (node (lf 11879702699) (lf 9371954879332323426328) (lf 11879702699) (lf 11879702699)) (node (lf 14295916739) (lf 9372062998708729348180) (lf 14295916739) (lf 14295916739)) (node (lf 132507191877809) (lf 828743704692031500) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10403094675) (lf 125351036682251) (lf 7453376411968333201450) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 1053967664244621340) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 50033349713947) (lf 9150621013826612281444) (lf 50033349713947) (lf 50033349713947)) (node (lf 208915397509228) (lf 8191264172823892541452) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 12416393365) (lf 1035944471588290644) (lf 12416393365) (lf 12416393365)) (node (lf 14295867589) (lf 9150620988537844842550) (lf 14295867589) (lf 14295867589)) (node (lf 15504023779) (lf 130854232744046) (lf 15504023779) (lf 15504023779)) (node (lf 3522845) (lf 7010456384819777716246) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335435) (lf 3391835) (lf 792723705108398112) (lf 1335435)) (node (lf 827429) (lf 8486322012608304431128) (lf 827429) (lf 827429)) (node (lf 5302214727) (lf 9150593979034708475980) (lf 5302214727) (lf 5302214727)) (node (lf 7584194637) (lf 747672311913824264) (lf 7584194637) (lf 7584194637))) (node (node (lf 139275) (lf 3359103) (lf 765703203097755686) (lf 139275)) (node (lf 1466419) (lf 100059450884124) (lf 1466419) (lf 1466419)) (node (lf 117112149942421) (lf 9371972927815693402198) (lf 117112149942421) (lf 117112149942421)) (node (lf 811091) (lf 7453160222693544607756) (lf 811091) (lf 811091))) (node (node (lf 10268876933) (lf 963870384875814966) (lf 104465416650814) (lf 10268876933)) (node (lf 4228309039) (lf 1008906378532044854) (lf 4228309039) (lf 4228309039)) (node (lf 53332690034775) (lf 9372063014101892137072) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162371) (lf 7305604288900155785236) (lf 3162371) (lf 3162371))) (node (node (lf 119857170497674) (lf 1117010364661170262) (lf 119857170497674) (lf 119857170497674)) (node (lf 12027736546106338197510) (lf 981901273039798330) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 107598678076773038304280612) (lf 7674476113383164837896) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244331) (lf 6272640665065582018582) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9463472261) (lf 3424613) (lf 909823892490108960) (lf 9463472261)) (node (lf 7046750245) (lf 7896125281440327368728) (lf 7046750245) (lf 7046750245)) (node (lf 1712209) (lf 9372062994310682837068) (lf 1712209) (lf 1712209)) (node (lf 69826438291503) (lf 855785093397463048) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1302663) (lf 83572212318232) (lf 1071957877524906022) (lf 1302663)) (node (lf 1515669) (lf 131948912001052) (lf 1515669) (lf 1515669)) (node (lf 16577650887) (lf 9371954915616207143002) (lf 16577650887) (lf 16577650887)) (node (lf 8121147495) (lf 828750301761896460) (lf 8121147495) (lf 8121147495))) (node (node (lf 100615582834835) (lf 116557561364538) (lf 104465953521726) (lf 100615582834835)) (node (lf 2621472) (lf 8265096208204882935862) (lf 2621472) (lf 2621472)) (node (lf 140202833862863) (lf 96766956363796) (lf 140202833862863) (lf 140202833862863)) (node (lf 3178765) (lf 7453223277486374420500) (lf 3178765) (lf 3178765))) (node (node (lf 4228112411) (lf 1080987064931844192) (lf 4228112411) (lf 4228112411)) (node (lf 1712265) (lf 1035947767908483130) (lf 1712265) (lf 1712265)) (node (lf 108203214782563847118798886) (lf 828744803935240200) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3506491) (lf 999900282413105174) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1237127) (lf 3309935) (lf 909815092638990368) (lf 1237127)) (node (lf 128654337392778) (lf 8412679151501408124952) (lf 128654337392778) (lf 128654337392778)) (node (lf 16174948557) (lf 8634085149367948017748) (lf 16174948557) (lf 16174948557)) (node (lf 140203773485263) (lf 8781541966586139164680) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 11879456909) (lf 1116976279532273688) (lf 101166882308138) (lf 11879456909)) (node (lf 105015777091751) (lf 1035945568885194780) (lf 105015777091751) (lf 105015777091751)) (node (lf 1761433) (lf 8486529217773582450784) (lf 1761433) (lf 1761433)) (node (lf 16577781975) (lf 828755799320117260) (lf 16577781975) (lf 16577781975))) (node (node (lf 1261025489527668744) (lf 954875280517398604) (lf 936853183077679166) (lf 1261025489527668744)) (node (lf 14161633475) (lf 8634058111277509328950) (lf 14161633475) (lf 14161633475)) (node (lf 53332689952801) (lf 101166210834470) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211543) (lf 101165002719252) (lf 3211543) (lf 3211543))) (node (node (lf 1318945) (lf 1053968765970890854) (lf 1318945) (lf 1318945)) (node (lf 8634004080183119200394) (lf 1053968763756265530) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129454243941) (lf 7453178234893030866952) (lf 62129454243941) (lf 62129454243941)) (node (lf 3227973) (lf 6125039693076896153626) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548883) (lf 3342673) (lf 8191120065332397817882) (lf 548883)) (node (lf 11208532131) (lf 1008889885857382424) (lf 11208532131) (lf 11208532131)) (node (lf 112713566560397) (lf 9150548943038434689100) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407411765419) (lf 7453223270889304653832) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1155085) (lf 3473785) (lf 7231979450987862016036) (lf 1155085)) (node (lf 11745452199) (lf 9150611964845915668504) (lf 11745452199) (lf 11745452199)) (node (lf 14430134419) (lf 8855419057754612645974) (lf 14430134419) (lf 14430134419)) (node (lf 132507124760752) (lf 7453151215494289850380) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 12013723795) (lf 128649974218763) (lf 909820590197129258) (lf 12013723795)) (node (lf 16711622809) (lf 1080990361923141660) (lf 16711622809) (lf 16711622809)) (node (lf 12765696388194831515674) (lf 9371999957110039068772) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 14093884496544902529086) (lf 6124994653782087483412) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12416393353) (lf 1080980468130512980) (lf 12416393353) (lf 12416393353)) (node (lf 14295801989) (lf 9371999931821271629878) (lf 14295801989) (lf 14295801989)) (node (lf 15772475619) (lf 104461859881022) (lf 15772475619) (lf 15772475619)) (node (lf 3277089) (lf 792721505414021142) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597603) (lf 3162463) (lf 828753601639006240) (lf 1597603)) (node (lf 1368103) (lf 9371765728147973521432) (lf 1368103) (lf 1368103)) (node (lf 7449731143) (lf 8855464088253328293964) (lf 7449731143) (lf 7449731143)) (node (lf 893005) (lf 7010528434717234380808) (lf 893005) (lf 893005))) (node (node (lf 385055) (lf 3473791) (lf 891809494383247398) (lf 385055)) (node (lf 1499315) (lf 1008906378532012060) (lf 1499315) (lf 1499315)) (node (lf 52232641470535) (lf 9371981935014948159574) (lf 52232641470535) (lf 52232641470535)) (node (lf 2023651) (lf 6125012663782550487052) (lf 2023651) (lf 2023651))) (node (node (lf 1237015) (lf 1008906381418037302) (lf 936859784979284042) (lf 1237015)) (node (lf 96114251522628260181950494) (lf 1080963973643714614) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 52232909938767) (lf 720650715424620552) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326211) (lf 6125039689778361270292) (lf 3326211) (lf 3326211))) (node (node (lf 15944730714125) (lf 1035947767908483083) (lf 15944730714125) (lf 15944730714125)) (node (lf 15503909063) (lf 1053958868151468090) (lf 15503909063) (lf 15503909063)) (node (lf 15369781444) (lf 5903624711100845686792) (lf 15369781444) (lf 15369781444)) (node (lf 3391789) (lf 7453232285785140805654) (lf 3391789) (lf 3391789)))) (node (node (node (lf 10000375941) (lf 3359079) (lf 1071953479075741728) (lf 10000375941)) (node (lf 162734700527624) (lf 8633995044390051610648) (lf 162734700527624) (lf 162734700527624)) (node (lf 62128917192721) (lf 8486466160781729382484) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192090855) (lf 101164197412872) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1695903) (lf 981868290979348504) (lf 7674701309857208188966) (lf 1695903)) (node (lf 1499191) (lf 1026932871938015260) (lf 1499191) (lf 1499191)) (node (lf 122609976631447) (lf 9150612001129799385178) (lf 122609976631447) (lf 122609976631447)) (node (lf 8523800663) (lf 7674566187574735667212) (lf 8523800663) (lf 8523800663))) (node (node (lf 118209782210711) (lf 123154631229498) (lf 936859785516154954) (lf 118209782210711)) (node (lf 5570601027) (lf 8855392018564662329398) (lf 5570601027) (lf 5570601027)) (node (lf 122610245099679) (lf 909809595953266710) (lf 122610245099679) (lf 122610245099679)) (node (lf 3326221) (lf 7010510426915794632724) (lf 3326221) (lf 3326221))) (node (node (lf 6375858207) (lf 1117015862219309152) (lf 6375858207) (lf 6375858207)) (node (lf 58829979623499) (lf 1144034160575987770) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407143526567) (lf 7453160220494521352200) (lf 131407143526567) (lf 131407143526567)) (node (lf 3309887) (lf 7674701301061115166742) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1677795333) (lf 3441009) (lf 828753601907441700) (lf 1677795333)) (node (lf 164929563033612) (lf 9150548914451132366872) (lf 164929563033612) (lf 164929563033612)) (node (lf 16175079633) (lf 8486529211176512684116) (lf 16175079633) (lf 16175079633)) (node (lf 9372026984762366017742) (lf 8781559980984648679432) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14026940553) (lf 100064618266652) (lf 936845490925469738) (lf 14026940553)) (node (lf 105015642841255) (lf 1026940568519524380) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101239449) (lf 9371972933313251541088) (lf 15101239449) (lf 15101239449)) (node (lf 2039929) (lf 855780695619387404) (lf 2039929) (lf 2039929))) (node (node (lf 10268893333) (lf 1035940071326973963) (lf 999907975907491910) (lf 10268893333)) (node (lf 46734412128323) (lf 8412724203990356328502) (lf 46734412128323) (lf 46734412128323)) (node (lf 15101321425) (lf 12349472891) (lf 15101321425) (lf 15101321425)) (node (lf 3326231) (lf 8191210134026410508308) (lf 3326231) (lf 3326231))) (node (node (lf 53328528777233) (lf 1117019160754192486) (lf 53328528777233) (lf 53328528777233)) (node (lf 1679437) (lf 1080992560946430010) (lf 1679437) (lf 1679437)) (node (lf 7584161895) (lf 6051252706886319079432) (lf 7584161895) (lf 7584161895)) (node (lf 3227975) (lf 7010483408616565243930) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1138821) (lf 3473749) (lf 909828290133966874) (lf 1138821)) (node (lf 11476983971) (lf 1080947480969052184) (lf 11476983971) (lf 11476983971)) (node (lf 114362968260748) (lf 8634058123372137234508) (lf 114362968260748) (lf 114362968260748)) (node (lf 130857655943338) (lf 6272640657369000624136) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 42333143932933) (lf 3219847) (lf 855774096133701668) (lf 42333143932933)) (node (lf 16040452263) (lf 9150620972045170425880) (lf 16040452263) (lf 16040452263)) (node (lf 1744981) (lf 8486511197877514797142) (lf 1744981) (lf 1744981)) (node (lf 958547) (lf 8781316788803793485836) (lf 958547) (lf 958547))) (node (node (lf 7748434236364146507923) (lf 136347495137291) (lf 114361558761552) (lf 7748434236364146507923)) (node (lf 11585104751532957909034) (lf 1117021358502264860) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 122610245001371) (lf 8855491124144743727206) (lf 122610245001371) (lf 122610245001371)) (node (lf 140204310388927) (lf 7674521155976508391444) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 50031738724379) (lf 1008923973335646294) (lf 50031738724379) (lf 50031738724379)) (node (lf 125907840311429) (lf 981896874993221690) (lf 125907840311429) (lf 125907840311429)) (node (lf 15772442787) (lf 5534653800828964536328) (lf 15772442787) (lf 15772442787)) (node (lf 3260711) (lf 7674566193072293806102) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483101701) (lf 3375457) (lf 747685506053357600) (lf 2483101701)) (node (lf 127005875298467) (lf 981868287690752024) (lf 127005875298467) (lf 127005875298467)) (node (lf 14966989007) (lf 8855473095452583051340) (lf 14966989007) (lf 14966989007)) (node (lf 69826572574823) (lf 765686710423339016) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1187979) (lf 83571943637016) (lf 96768164167718) (lf 1187979)) (node (lf 12282388627) (lf 1116992771199516700) (lf 12282388627) (lf 12282388627)) (node (lf 12618104422856248672326) (lf 9150666042126304673878) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1859763) (lf 7010456379322219577356) (lf 1859763) (lf 1859763))) (node (node (lf 47832447000599) (lf 1035927979182309430) (lf 114361021300816) (lf 47832447000599)) (node (lf 139650796011694) (lf 8265060179407863906358) (lf 139650796011694) (lf 139650796011694)) (node (lf 105785658228184424664121374) (lf 909801899371872264) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3514795) (lf 7010483405318030360596) (lf 3514795) (lf 3514795))) (node (node (lf 1279038238836817932) (lf 1117012563684425818) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1630405) (lf 1008923970718318650) (lf 1630405) (lf 1630405)) (node (lf 15369535652) (lf 7674512142180183867400) (lf 15369535652) (lf 15369535652)) (node (lf 3359031) (lf 7453250300183650320406) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221666949) (lf 3391851) (lf 999900283084193824) (lf 13221666949)) (node (lf 7181131819) (lf 8265096191712208519192) (lf 7181131819) (lf 7181131819)) (node (lf 12396716473473078755344) (lf 9371909876321398472788) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 140203907735783) (lf 7674701293364533772296) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1140957193) (lf 1026904284635267083) (lf 8191246172719034187814) (lf 1140957193)) (node (lf 34638307581975) (lf 1144026463994478620) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101255893) (lf 9150621008329054142554) (lf 15101255893) (lf 15101255893)) (node (lf 7986667575) (lf 7674584201973245181964) (lf 7986667575) (lf 7986667575))) (node (node (lf 7896026205551489900678) (lf 126453166161978) (lf 122058139566174) (lf 7896026205551489900678)) (node (lf 97322144410151951708749891) (lf 8412679167994082541622) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 140202699579551) (lf 96767761621024) (lf 140202699579551) (lf 140202699579551)) (node (lf 3260687) (lf 7453250299084138692628) (lf 3260687) (lf 3260687))) (node (node (lf 14966595743) (lf 1035953267949748324) (lf 14966595743) (lf 14966595743)) (node (lf 113813212455107) (lf 1080987063388209210) (lf 113813212455107) (lf 113813212455107)) (node (lf 131407143297191) (lf 8781325793804024987656) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440961) (lf 7674728322658879438870) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10268778629) (lf 3539313) (lf 8191102056431446442020) (lf 10268778629)) (node (lf 164933992218636) (lf 8855419023669752184856) (lf 164933992218636) (lf 164933992218636)) (node (lf 1728595) (lf 8634112170965712289876) (lf 1728595) (lf 1728595)) (node (lf 9372026984762097385646) (lf 1071931485487693832) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 7674638256168252833928) (lf 112159514787868) (lf 999900283755282474) (lf 7674638256168252833928)) (node (lf 135802505322663) (lf 1144034160575987740) (lf 135802505322663) (lf 135802505322663)) (node (lf 2040033) (lf 8855491120846208843872) (lf 2040033) (lf 2040033)) (node (lf 206716307144808) (lf 909828289194442764) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 101715094462601) (lf 1080976070084001868) (lf 8781650089261079969866) (lf 101715094462601)) (node (lf 11953940561512599404548) (lf 9150593966940080570422) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 123709957996704) (lf 114361021407312) (lf 123709957996704) (lf 123709957996704)) (node (lf 3244315) (lf 7453376399873705295892) (lf 3244315) (lf 3244315))) (node (node (lf 123705863905425) (lf 1117021359777448042) (lf 123705863905425) (lf 123705863905425)) (node (lf 59928551710789) (lf 1144046255204073530) (lf 59928551710789) (lf 59928551710789)) (node (lf 8121032805) (lf 828750301493461000) (lf 8121032805) (lf 8121032805)) (node (lf 3162443) (lf 8191075029336124031002) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 286725) (lf 3391821) (lf 7010510430214329516058) (lf 286725)) (node (lf 1008894837821472912) (lf 1144050653250650123) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 59928820162573) (lf 8634031101774372962380) (lf 59928820162573) (lf 59928820162573)) (node (lf 61030076604459) (lf 7674566185375712411656) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 221195) (lf 3506547) (lf 855780697230000164) (lf 221195)) (node (lf 4228243495) (lf 8634085116382599184408) (lf 4228243495) (lf 4228243495)) (node (lf 5839151123) (lf 9150639019429028773972) (lf 5839151123) (lf 5839151123)) (node (lf 1657386792662171752) (lf 6124985642184786214924) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 5570224147) (lf 117657073008668) (lf 7674701312056231444522) (lf 5570224147)) (node (lf 9076653869361651925142) (lf 1117015860944044060) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1794139) (lf 9372063005305799114848) (lf 1794139) (lf 1794139)) (node (lf 1007707) (lf 855760901994168332) (lf 1007707) (lf 1007707))) (node (node (lf 10805780629) (lf 1008922873824018516) (lf 10805780629) (lf 10805780629)) (node (lf 117111747289283) (lf 9150611981338590085174) (lf 117111747289283) (lf 117111747289283)) (node (lf 6913024067) (lf 111063023394890) (lf 6913024067) (lf 6913024067)) (node (lf 3391773) (lf 5903651740395191353366) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1204359) (lf 3490135) (lf 8191264180520473935898) (lf 1204359)) (node (lf 8338730055520019054755) (lf 7896026202248525037592) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436465223) (lf 8486511192379956658252) (lf 5436465223) (lf 5436465223)) (node (lf 7315742797) (lf 7453232278088559411208) (lf 7315742797) (lf 7315742797))) (node (node (lf 918813498284261508) (lf 3473789) (lf 7305676356389798494246) (lf 918813498284261508)) (node (lf 131953275027600) (lf 9150666008041444212760) (lf 131953275027600) (lf 131953275027600)) (node (lf 1531287650685190164) (lf 8486529212276024311894) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 974899) (lf 828744804203675660) (lf 974899) (lf 974899))) (node (node (lf 83418980732527781374738436) (lf 100064886734902) (lf 891817191635730494) (lf 83418980732527781374738436)) (node (lf 4228341815) (lf 954863182198292534) (lf 4228341815) (lf 4228341815)) (node (lf 120410617757850) (lf 9150666053121420951658) (lf 120410617757850) (lf 120410617757850)) (node (lf 140204243140798) (lf 6272586620770541846548) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 120407194820755) (lf 1035945571368353878) (lf 120407194820755) (lf 120407194820755)) (node (lf 56630151012419) (lf 1080976068271767610) (lf 56630151012419) (lf 56630151012419)) (node (lf 59930430971973) (lf 7010393326728413020168) (lf 59930430971973) (lf 59930430971973)) (node (lf 3522857) (lf 7010501420816051503126) (lf 3522857) (lf 3522857)))) (node (node (node (lf 2483200005) (lf 3539297) (lf 855780696961564704) (lf 2483200005)) (node (lf 1035927981531652230) (lf 1080947480969297944) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14966972615) (lf 9371999943915899535436) (lf 14966972615) (lf 14966972615)) (node (lf 61030076833839) (lf 999895883427069960) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1302667) (lf 83566776221703) (lf 936849888703545382) (lf 1302667)) (node (lf 1466517) (lf 123151745237020) (lf 1466517) (lf 1466517)) (node (lf 14430134423) (lf 8634085152666482901082) (lf 14430134423) (lf 14430134423)) (node (lf 958549) (lf 6125039685380314759180) (lf 958549) (lf 958549))) (node (node (lf 84023517546404981246148614) (lf 1144014369970962486) (lf 909831590682116158) (lf 84023517546404981246148614)) (node (lf 2621502) (lf 9150503894947532996662) (lf 2621502) (lf 2621502)) (node (lf 140202833862875) (lf 101164466003980) (lf 140202833862875) (lf 140202833862875)) (node (lf 3227913) (lf 6272631656766815633428) (lf 3227913) (lf 3227913))) (node (node (lf 4228128799) (lf 1035951066443415563) (lf 4228128799) (lf 4228128799)) (node (lf 1712325) (lf 1144031961552699450) (lf 1712325) (lf 1712325)) (node (lf 61029808136231) (lf 6124994647185017716744) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391803) (lf 855785094336987158) (lf 3391803) (lf 3391803)))) (node (node (node (lf 319495) (lf 3244399) (lf 7453376406470775062560) (lf 319495)) (node (lf 95668988559498) (lf 9371900836136794882072) (lf 95668988559498) (lf 95668988559498)) (node (lf 16174948559) (lf 9371927890719907987540) (lf 16174948559) (lf 16174948559)) (node (lf 140203773485287) (lf 7453376393276635529224) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 5436088337) (lf 1053925885017407512) (lf 936839988938145830) (lf 5436088337)) (node (lf 11437512784544503480342) (lf 1144030862041055260) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16711950551) (lf 9150666044325327929434) (lf 16711950551) (lf 16711950551)) (node (lf 17114783975) (lf 7453232280287582666764) (lf 17114783975) (lf 17114783975))) (node (node (lf 18143619768329) (lf 136348770959418) (lf 7674755366246876266558) (lf 18143619768329)) (node (lf 13624729795) (lf 9371909859828724056118) (lf 13624729795) (lf 13624729795)) (node (lf 9371954918370892693662) (lf 101166076616740) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3227925) (lf 1071953478270435348) (lf 3227925) (lf 3227925))) (node (node (lf 14966579351) (lf 1144039658134208523) (lf 14966579351) (lf 14966579351)) (node (lf 129206509461699) (lf 1080989262411497530) (lf 129206509461699) (lf 129206509461699)) (node (lf 1108012517094375590) (lf 828747002958528520) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3457347) (lf 8781559988681230073878) (lf 3457347) (lf 3457347))))) (node (node (node (node (lf 286731) (lf 3211601) (lf 792727003240677402) (lf 286731)) (node (lf 2885984291) (lf 918817891967795224) (lf 2885984291) (lf 2885984291)) (node (lf 12249124496039062568972) (lf 8412679180088710447180) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 109412288167125515646877738) (lf 792723703497785352) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1269899) (lf 3408249) (lf 855785095276511268) (lf 1269899)) (node (lf 11879702695) (lf 8486529178191163850776) (lf 11879702695) (lf 11879702695)) (node (lf 14295916691) (lf 8412697199984778100822) (lf 14295916691) (lf 14295916691)) (node (lf 16175186128) (lf 7010429357724455305228) (lf 16175186128) (lf 16175186128))) (node (node (lf 12013707411) (lf 125353654517788) (lf 8781541985277836836906) (lf 12013707411)) (node (lf 12416639129) (lf 1080989262411497500) (lf 12416639129) (lf 12416639129)) (node (lf 12765696389844703002698) (lf 9371981942711529554020) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 2089087) (lf 909804097522712588) (lf 2089087) (lf 2089087))) (node (node (lf 101715631349897) (lf 1035944469373550603) (lf 101715631349897) (lf 101715631349897)) (node (lf 15369609413) (lf 9371981917422762115126) (lf 15369609413) (lf 15369609413)) (node (lf 15772459235) (lf 909831586185822270) (lf 15772459235) (lf 15772459235)) (node (lf 3178785) (lf 7453178242589612261398) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597579) (lf 3473755) (lf 7453223284083444187168) (lf 1597579)) (node (lf 15369281699) (lf 8633895965198249279512) (lf 15369281699) (lf 15369281699)) (node (lf 6375989323) (lf 9371954907919625748556) (lf 6375989323) (lf 6375989323)) (node (lf 925805) (lf 8781397851398063046664) (lf 925805) (lf 925805))) (node (node (lf 253969) (lf 3383707) (lf 8781415882289246978086) (lf 253969)) (node (lf 3959873587) (lf 918834384642424860) (lf 3959873587) (lf 3959873587)) (node (lf 14295802005) (lf 8634112172065223917654) (lf 14295802005) (lf 14295802005)) (node (lf 811059) (lf 7674521151578461880332) (lf 811059) (lf 811059))) (node (node (lf 14295441557) (lf 981884783653765174) (lf 909834888680128580) (lf 14295441557)) (node (lf 8523341879) (lf 1026920777309962294) (lf 8523341879) (lf 8523341879)) (node (lf 53332690034767) (lf 675614718748180488) (lf 53332690034767) (lf 53332690034767)) (node (lf 3195139) (lf 7453178241490100633620) (lf 3195139) (lf 3195139))) (node (node (lf 981871590588432522) (lf 1144031961552699403) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12027736550504854511622) (lf 1008922871206674490) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 107598678076771388835266596) (lf 8190984947447971807240) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260715) (lf 792724803948953622) (lf 3260715) (lf 3260715)))) (node (node (node (lf 10000343173) (lf 3457381) (lf 936845490254381088) (lf 10000343173)) (node (lf 7046750217) (lf 8265060162915189489688) (lf 7046750217) (lf 7046750217)) (node (lf 53331750412365) (lf 8043744303011894837332) (lf 53331750412365) (lf 53331750412365)) (node (lf 110621361578709332567638062) (lf 891813890416492552) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1433735) (lf 918817896196046872) (lf 7231979452087373643814) (lf 1433735)) (node (lf 12416491669) (lf 136347495383068) (lf 12416491669) (lf 12416491669)) (node (lf 14430036119) (lf 8486529214475047567450) (lf 14430036119) (lf 14430036119)) (node (lf 8121147479) (lf 7010483400919983849484) (lf 8121147479) (lf 8121147479))) (node (node (lf 100615985504407) (lf 117657073008698) (lf 909835988728627270) (lf 100615985504407)) (node (lf 1597507) (lf 8412670160794827784246) (lf 1597507) (lf 1597507)) (node (lf 140202833862815) (lf 720658411603361814) (lf 140202833862815) (lf 140202833862815)) (node (lf 3195149) (lf 738671709728833556) (lf 3195149) (lf 3195149))) (node (node (lf 6375596059) (lf 1080987065200279648) (lf 6375596059) (lf 6375596059)) (node (lf 114362498449544) (lf 1053962166686400570) (lf 114362498449544) (lf 114362498449544)) (node (lf 108203214755541699262988326) (lf 7010438362724686807048) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3522875) (lf 101165136936982) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1368199) (lf 3342703) (lf 8781559994178788212768) (lf 1368199)) (node (lf 2885984269) (lf 8486466127796380549144) (lf 2885984269) (lf 2885984269)) (node (lf 14027432081) (lf 8855446078252865290324) (lf 14027432081) (lf 14027432081)) (node (lf 140203773485231) (lf 7674755336560062316552) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14026940557) (lf 1116976279800709144) (lf 855780697632653354) (lf 14026940557)) (node (lf 105015777091735) (lf 1080981565829988380) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711868569) (lf 8634103170363527299168) (lf 16711868569) (lf 16711868569)) (node (lf 16577781943) (lf 7010528436916257636364) (lf 16577781943) (lf 16577781943))) (node (node (lf 88520954929301) (lf 981896878281670732) (lf 7674755370644922777670) (lf 88520954929301)) (node (lf 15235375299) (lf 8855419040162426601526) (lf 15235375299) (lf 15235375299)) (node (lf 193520556818512) (lf 909818392046288934) (lf 193520556818512) (lf 193520556818512)) (node (lf 3227927) (lf 7231979442191768993812) (lf 3227927) (lf 3227927))) (node (node (lf 6509830175) (lf 1080990361923141643) (lf 6509830175) (lf 6509830175)) (node (lf 8634058124478226456714) (lf 1080990361923141690) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 66527500755045) (lf 7674539163777948139528) (lf 66527500755045) (lf 66527500755045)) (node (lf 3342661) (lf 6272613645666841002010) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 548899) (lf 3375445) (lf 909823892087455770) (lf 548899)) (node (lf 11476967587) (lf 1026904284635299864) (lf 11476967587) (lf 11476967587)) (node (lf 114912724033677) (lf 9371909871923351961676) (lf 114912724033677) (lf 114912724033677)) (node (lf 129207851638955) (lf 7674584199774221926408) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1946296333) (lf 3506553) (lf 7305766427282834440228) (lf 1946296333)) (node (lf 12819226795) (lf 9371972893730832941080) (lf 12819226795) (lf 12819226795)) (node (lf 14698569923) (lf 9150566962934502342742) (lf 14698569923) (lf 14698569923)) (node (lf 16174940336) (lf 7674512144379207122956) (lf 16174940336) (lf 16174940336))) (node (node (lf 14161207443) (lf 128652189450268) (lf 8781559999676346351658) (lf 14161207443)) (node (lf 136351858475160) (lf 1117019159478976540) (lf 136351858475160) (lf 136351858475160)) (node (lf 104576584825607806998102042) (lf 9150666049822886068324) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 14093884496544902398014) (lf 792716007721582612) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 6789122479188201341064) (lf 1117009264881107028) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 15369543813) (lf 9150666024534118629430) (lf 15369543813) (lf 15369543813)) (node (lf 15504007363) (lf 936859781019861066) (lf 15504007363) (lf 15504007363)) (node (lf 3326241) (lf 828750302432985110) (lf 3326241) (lf 3326241)))) (node (node (node (lf 7158066364012550996100) (lf 3244383) (lf 7453232291282698944544) (lf 7158066364012550996100)) (node (lf 6912532515) (lf 918817891968040984) (lf 6912532515) (lf 6912532515)) (node (lf 7449862223) (lf 9150611993433217990732) (lf 7449862223) (lf 7449862223)) (node (lf 1957999) (lf 7305676339897124077576) (lf 1957999) (lf 1957999))) (node (node (lf 647199) (lf 3506559) (lf 909823892892762150) (lf 647199)) (node (lf 1466531) (lf 1026920777309929500) (lf 1466531) (lf 1466531)) (node (lf 47834326425623) (lf 8855491115348650704982) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023635) (lf 6272586616372495335436) (lf 2023635) (lf 2023635))) (node (node (lf 30238247673875) (lf 1026920779927552054) (lf 999910179762585674) (lf 30238247673875)) (node (lf 140200551833775) (lf 1116992771199549494) (lf 140200551833775) (lf 140200551833775)) (node (lf 69825364451415) (lf 747672313188892680) (lf 69825364451415) (lf 69825364451415)) (node (lf 3350935) (lf 6272613642368306118676) (lf 3350935) (lf 3350935))) (node (node (lf 18143888187405) (lf 1035947770391609434) (lf 18143888187405) (lf 18143888187405)) (node (lf 127008023044291) (lf 1080980466318344250) (lf 127008023044291) (lf 127008023044291)) (node (lf 15369781412) (lf 792714907404632072) (lf 15369781412) (lf 15369781412)) (node (lf 3457325) (lf 8191102048734865047574) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11074117765) (lf 3424615) (lf 855785095008075808) (lf 11074117765)) (node (lf 1400875) (lf 8855355973274968883224) (lf 1400875) (lf 1400875)) (node (lf 12396644407632502292496) (lf 8634040113371674230868) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 140203907735787) (lf 1071957875511640072) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1695919) (lf 1008889888475185176) (lf 8191210143922015158310) (lf 1695919)) (node (lf 34638307680295) (lf 1035940071326973980) (lf 34638307680295) (lf 34638307680295)) (node (lf 122609976533143) (lf 9371972930014716657754) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523800631) (lf 720652913172807692) (lf 8523800631) (lf 8523800631))) (node (node (lf 6715326495144419672198) (lf 125351036928011) (lf 999910180299456586) (lf 6715326495144419672198)) (node (lf 6644342851) (lf 9150539923744552026166) (lf 6644342851) (lf 6644342851)) (node (lf 140202699612367) (lf 909809596355919894) (lf 140202699612367) (lf 140202699612367)) (node (lf 3162383) (lf 7453232284685629177876) (lf 3162383) (lf 3162383))) (node (node (lf 10805829787) (lf 1144037459715145824) (lf 10805829787) (lf 10805829787)) (node (lf 99739700883462732043010058) (lf 1026943867054456890) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 127008828350631) (lf 7674521149379438624776) (lf 127008828350631) (lf 127008828350631)) (node (lf 3350935) (lf 8191210135125922136086) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1677860873) (lf 3457393) (lf 7010510435711887654948) (lf 1677860873)) (node (lf 164933992267812) (lf 9371909843336049639448) (lf 164933992267812) (lf 164933992267812)) (node (lf 15101206673) (lf 8855464092651374805076) (lf 15101206673) (lf 15101206673)) (node (lf 9372026984762366017710) (lf 936823496263729160) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 11879587985) (lf 100059182235659) (lf 96768432603178) (lf 11879587985)) (node (lf 105015642841239) (lf 1035947767908483100) (lf 105015642841239) (lf 105015642841239)) (node (lf 2040021) (lf 8855473106447699329120) (lf 2040021) (lf 2040021)) (node (lf 1693419988264583272) (lf 909823891147931660) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 88520954929289) (lf 1035940073810214988) (lf 8781650087062056714310) (lf 88520954929289)) (node (lf 55531042086981) (lf 8486511180285328752694) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101321377) (lf 104465416757310) (lf 15101321377) (lf 15101321377)) (node (lf 3522841) (lf 855765300040679444) (lf 3522841) (lf 3522841))) (node (node (lf 6509830173) (lf 1144040757645852683) (lf 6509830173) (lf 6509830173)) (node (lf 44535388921925) (lf 1117021358502264890) (lf 44535388921925) (lf 44535388921925)) (node (lf 8121032807) (lf 6125039683181291503624) (lf 8121032807) (lf 8121032807)) (node (lf 3260743) (lf 7305631313796454940698) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1204357) (lf 3490133) (lf 101165405372442) (lf 1204357)) (node (lf 12013854883) (lf 1116976278524887064) (lf 12013854883) (lf 12013854883)) (node (lf 112713499443340) (lf 8855419052257054507084) (lf 112713499443340) (lf 112713499443340)) (node (lf 129207784521898) (lf 792724803009429512) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 5167620109) (lf 3375485) (lf 936838889426518052) (lf 5167620109)) (node (lf 16040583343) (lf 9371981900930087698456) (lf 16040583343) (lf 16040583343)) (node (lf 46734814781461) (lf 8634085150467459645526) (lf 46734814781461) (lf 46734814781461)) (node (lf 958515) (lf 5682272791614206427148) (lf 958515) (lf 958515))) (node (node (lf 1220629) (lf 136348770959388) (lf 122058140155998) (lf 1220629)) (node (lf 11585104751532957909018) (lf 1144042956669141020) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 120410684874907) (lf 9150639029324633423974) (lf 120410684874907) (lf 120410684874907)) (node (lf 140204310257855) (lf 675621314945531924) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 85231410240267290920763402) (lf 1008923973604081750) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 125908377182341) (lf 1008918473160097850) (lf 125908377182341) (lf 125908377182341)) (node (lf 8634112179769926238370) (lf 5682227753418909384712) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3309863) (lf 8191075027137100775446) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630585349) (lf 3408225) (lf 792727003643330592) (lf 4630585349)) (node (lf 127005875364007) (lf 1008889885857628184) (lf 127005875364007) (lf 127005875364007)) (node (lf 16040730831) (lf 9150621000632472748108) (lf 16040730831) (lf 16040730831)) (node (lf 62129856897071) (lf 101166882029576) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1187975) (lf 83564762955787) (lf 855785095410728998) (lf 1187975)) (node (lf 1515699) (lf 1144014369366392860) (lf 1515699) (lf 1515699)) (node (lf 12618104422856248672278) (lf 9372026971011221946454) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1728691) (lf 7305604284502109274124) (lf 1728691) (lf 1728691))) (node (node (lf 47832446984211) (lf 1053942377691824182) (lf 122057602695262) (lf 47832446984211)) (node (lf 139650796011678) (lf 8412634131997808754742) (lf 139650796011678) (lf 139650796011678)) (node (lf 105785658228184424395685918) (lf 909801899774525448) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3547567) (lf 7305631310497920057364) (lf 3547567) (lf 3547567))) (node (node (lf 1279039888305586188) (lf 1144034161448697946) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 13356277897) (lf 1026938369496236090) (lf 13356277897) (lf 13356277897)) (node (lf 1892455) (lf 8191020976244990836744) (lf 1892455) (lf 1892455)) (node (lf 3408183) (lf 855780696290476054) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221798021) (lf 3441003) (lf 101165808025632) (lf 13221798021)) (node (lf 58827831894059) (lf 8412670144302153367576) (lf 58827831894059) (lf 58827831894059)) (node (lf 14027448525) (lf 8265123246295321624660) (lf 14027448525) (lf 14027448525)) (node (lf 132507192058063) (lf 8191210127429340741640) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 2214731789) (lf 1026904287253135384) (lf 7674755353052736733222) (lf 2214731789)) (node (lf 65424633159703) (lf 963886874261880860) (lf 65424633159703) (lf 65424633159703)) (node (lf 1761493) (lf 9371981937213971415130) (lf 1761493) (lf 1761493)) (node (lf 17114800375) (lf 738667311682322444) (lf 17114800375) (lf 17114800375))) (node (node (lf 7896026205551422750854) (lf 128652189450298) (lf 130854232637544) (lf 7896026205551422750854)) (node (lf 13356277955) (lf 8486466144289054965814) (lf 13356277955) (lf 13356277955)) (node (lf 9371954918371161194702) (lf 96767761670176) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3293455) (lf 855780696156258324) (lf 3293455) (lf 3293455))) (node (node (lf 10671579287) (lf 1053967666459263076) (lf 10671579287) (lf 10671579287)) (node (lf 120410416455883) (lf 1117015860944044090) (lf 120410416455883) (lf 120410416455883)) (node (lf 135805189808295) (lf 5903651732698609958920) (lf 135805189808295) (lf 135805189808295)) (node (lf 3473729) (lf 7453376400973216923670) (lf 3473729) (lf 3473729)))) (node (node (node (lf 10268844169) (lf 3359091) (lf 792727003911766052) (lf 10268844169)) (node (lf 1433647) (lf 9150566928849641881624) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 8855473099850629562452) (lf 5839167571) (lf 5839167571)) (node (lf 9372022478413690945710) (lf 5534689831825006821388) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1204243) (lf 116557292929052) (lf 101166479114282) (lf 1204243)) (node (lf 135802505322647) (lf 1026943867054456860) (lf 135802505322647) (lf 135802505322647)) (node (lf 1843353) (lf 9150639026026098540640) (lf 1843353) (lf 1843353)) (node (lf 16712130745) (lf 101164465848332) (lf 16712130745) (lf 16712130745))) (node (node (lf 10268893321) (lf 1117004867103031372) (lf 1071978764487688286) (lf 10268893321)) (node (lf 11953940565911115702276) (lf 9371954895824997842998) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1859683) (lf 11812167784) (lf 1859683) (lf 1859683)) (node (lf 3277083) (lf 7674755343157132083220) (lf 3277083) (lf 3277083))) (node (node (lf 88521290481808) (lf 1144042957541720170) (lf 88521290481808) (lf 88521290481808)) (node (lf 42336231399437) (lf 1144050653250650170) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121098345) (lf 7010483398720960593928) (lf 8121098345) (lf 8121098345)) (node (lf 3195211) (lf 7453223280784909303834) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 548869) (lf 3457357) (lf 7305658335394219212826) (lf 548869)) (node (lf 123156108083344) (lf 1144050654123114616) (lf 123156108083344) (lf 123156108083344)) (node (lf 59928551661581) (lf 8855392030659290234956) (lf 59928551661581) (lf 59928551661581)) (node (lf 109412288176133265261609034) (lf 8191075019440519381000) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 352267) (lf 3539315) (lf 909823892758544420) (lf 352267)) (node (lf 7449468967) (lf 8855446045267516456984) (lf 7449468967) (lf 7449468967)) (node (lf 14430150867) (lf 9150666041026793046100) (lf 14430150867) (lf 14430150867)) (node (lf 1657386792662171728) (lf 6272559594774731063308) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 5570256915) (lf 119856096296988) (lf 8781505956480817807402) (lf 5570256915)) (node (lf 9076626847213796245654) (lf 1144037459110920220) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232909905947) (lf 8634112179761805312100) (lf 52232909905947) (lf 52232909905947)) (node (lf 1007675) (lf 7453376395475658784780) (lf 1007675) (lf 1007675))) (node (node (lf 101715094446217) (lf 1008922874092453972) (lf 101715094446217) (lf 101715094446217)) (node (lf 125907840311491) (lf 9371972910223507357750) (lf 125907840311491) (lf 125907840311491)) (node (lf 6913024035) (lf 111063023444042) (lf 6913024035) (lf 6913024035)) (node (lf 3440925) (lf 6051225692985136201750) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1335431) (lf 3539287) (lf 909811794104107034) (lf 1335431)) (node (lf 1351717) (lf 8264961083723387158552) (lf 1351717) (lf 1351717)) (node (lf 6376005711) (lf 8634085144969901506636) (lf 6376005711) (lf 6376005711)) (node (lf 893035) (lf 7674593206973476683784) (lf 893035) (lf 893035))) (node (node (lf 112159850864778) (lf 3506557) (lf 7453250308979743342630) (lf 112159850864778)) (node (lf 131953275027600) (lf 9372026936926361485336) (lf 131953275027600) (lf 131953275027600)) (node (lf 14295916741) (lf 8855464093750886432854) (lf 14295916741) (lf 14295916741)) (node (lf 1007715) (lf 7010438364923710062604) (lf 1007715) (lf 1007715))) (node (node (lf 10268876947) (lf 918834388870463542) (lf 909831590145245246) (lf 10268876947)) (node (lf 4228341807) (lf 963870381587251254) (lf 4228341807) (lf 4228341807)) (node (lf 999919527894007962) (lf 9372026982006338224234) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 140203706269886) (lf 828747003763834900) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 86871821664394) (lf 1080981567642140758) (lf 86871821664394) (lf 86871821664394)) (node (lf 56630687883331) (lf 1117004865827602490) (lf 56630687883331) (lf 56630687883331)) (node (lf 57731139018789) (lf 7231754255613330292744) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162411) (lf 7453223278585886048278) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630683653) (lf 3375461) (lf 882802294725836832) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 1116976278525132824) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040714439) (lf 9150666036628746534988) (lf 16040714439) (lf 16040714439)) (node (lf 69826438324271) (lf 96766150901768) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1433739) (lf 83571943882776) (lf 999900283486847014) (lf 1433739)) (node (lf 12013838485) (lf 125351036928028) (lf 12013838485) (lf 12013838485)) (node (lf 14967038151) (lf 8855446081551400173658) (lf 14967038151) (lf 14967038151)) (node (lf 2023543) (lf 6272613637970259607564) (lf 2023543) (lf 2023543))) (node (node (lf 84023517546408279848181766) (lf 1144014369366392843) (lf 936853188446388286) (lf 84023517546408279848181766)) (node (lf 21475344416) (lf 9371864823832450269238) (lf 21475344416) (lf 21475344416)) (node (lf 123710025195679) (lf 855760903269236748) (lf 123710025195679) (lf 123710025195679)) (node (lf 3260681) (lf 792723704303091732) (lf 3260681) (lf 3260681))) (node (node (lf 6375612447) (lf 1035951068926492768) (lf 6375612447) (lf 6375612447)) (node (lf 14027366537) (lf 1008926169741606970) (lf 14027366537) (lf 14027366537)) (node (lf 65427854647335) (lf 6272568599774962565128) (lf 65427854647335) (lf 65427854647335)) (node (lf 3440955) (lf 891813891356016662) (lf 3440955) (lf 3440955)))) (node (node (node (lf 581639) (lf 3260783) (lf 7674755349754201849888) (lf 581639)) (node (lf 1053937981793255562) (lf 8043744270026546003992) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 132506252353743) (lf 8412724220483030745172) (lf 132506252353743) (lf 132506252353743)) (node (lf 131407411994831) (lf 7674737322161552801800) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 9731940489) (lf 1080947480969019403) (lf 999890383721447462) (lf 9731940489)) (node (lf 101717107957927) (lf 981902372551442460) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101255833) (lf 9372026973210245202010) (lf 15101255833) (lf 15101255833)) (node (lf 17114783959) (lf 7674593209172499939340) (lf 17114783959) (lf 17114783959))) (node (node (lf 18143619751945) (lf 139646432919563) (lf 8191264200311683235902) (lf 18143619751945)) (node (lf 14161600707) (lf 8265123229802647207990) (lf 14161600707) (lf 14161600707)) (node (lf 9371950412022486253726) (lf 855774097408770084) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3277077) (lf 855785094202769428) (lf 3277077) (lf 3277077))) (node (node (lf 14966841503) (lf 1144039659006836836) (lf 14966841503) (lf 14966841503)) (node (lf 129207314768067) (lf 1117018059967332410) (lf 129207314768067) (lf 129207314768067)) (node (lf 1108016365720617126) (lf 7010456377123196321800) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3178821) (lf 999881587628425238) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 548875) (lf 3244369) (lf 828755800259641370) (lf 548875)) (node (lf 2886000675) (lf 954846689523630104) (lf 2886000675) (lf 2886000675)) (node (lf 114912724082885) (lf 8486466156383682871372) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407411962059) (lf 828752500516749320) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1400971) (lf 3424633) (lf 909828290805055524) (lf 1400971)) (node (lf 12819243183) (lf 8634103130781108699160) (lf 12819243183) (lf 12819243183)) (node (lf 14698602707) (lf 8486484176279750525014) (lf 14698602707) (lf 14698602707)) (node (lf 16175186096) (lf 7231790286609372577804) (lf 16175186096) (lf 16175186096))) (node (node (lf 14161191059) (lf 126450682527755) (lf 7674755355251759988778) (lf 14161191059)) (node (lf 16711622839) (lf 1117018059967332380) (lf 16711622839) (lf 16711622839)) (node (lf 12765696389844703002650) (lf 8855491123045232099428) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 69826438225983) (lf 8781559983183671934988) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10805780617) (lf 1035944471856726100) (lf 10805780617) (lf 10805780617)) (node (lf 13758931077) (lf 8855491097756464660534) (lf 13758931077) (lf 13758931077)) (node (lf 15369789635) (lf 909831586588475454) (lf 15369789635) (lf 15369789635)) (node (lf 3211553) (lf 8191048005539336503318) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1335443) (lf 3490139) (lf 738678306798600224) (lf 1335443)) (node (lf 15369281669) (lf 8855256894083166552088) (lf 15369281669) (lf 15369281669)) (node (lf 7449731147) (lf 8486529206778466173004) (lf 7449731147) (lf 7449731147)) (node (lf 7315693645) (lf 792727002032717832) (lf 7315693645) (lf 7315693645))) (node (node (lf 385041) (lf 3408255) (lf 101166882275366) (lf 385041)) (node (lf 3691405347) (lf 954863182198259740) (lf 3691405347) (lf 3691405347)) (node (lf 117112082825364) (lf 8855473100950141190230) (lf 117112082825364) (lf 117112082825364)) (node (lf 679987) (lf 5903651734897633214476) (lf 679987) (lf 679987))) (node (node (lf 14295408773) (lf 1008906381149601846) (lf 909835988191756358) (lf 14295408773)) (node (lf 34638576148527) (lf 1035927976698921014) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825498701915) (lf 675614719150833672) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260675) (lf 7674539170375017906196) (lf 3260675) (lf 3260675))) (node (node (lf 18143888236565) (lf 1008926172627337306) (lf 18143888236565) (lf 18143888236565)) (node (lf 98531217821735768159698950) (lf 1026937269984591930) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 107598678076773038304034852) (lf 8781280757807751200776) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3309867) (lf 828753600967917590) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11074084997) (lf 3506533) (lf 999895885037682720) (lf 11074084997)) (node (lf 7046733833) (lf 8412634115505134338072) (lf 7046733833) (lf 7046733833)) (node (lf 62128917192783) (lf 8265105231896812109908) (lf 62128917192783) (lf 62128917192783)) (node (lf 110621361578709332299202606) (lf 909828288926007304) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1695879) (lf 954846692946640920) (lf 7305766428382346068006) (lf 1695879)) (node (lf 1351829) (lf 139646432919580) (lf 1351829) (lf 1351829)) (node (lf 16577650839) (lf 8634103167064992415834) (lf 16577650839) (lf 16577650839)) (node (lf 8121147447) (lf 7305631306099873546252) (lf 8121147447) (lf 8121147447))) (node (node (lf 118209782161559) (lf 119856096297018) (lf 108864000032838) (lf 118209782161559)) (node (lf 4765294659) (lf 8486457137089800208438) (lf 4765294659) (lf 4765294659)) (node (lf 122610245099727) (lf 747680009770287126) (lf 122610245099727) (lf 122610245099727)) (node (lf 3244301) (lf 792724803814735892) (lf 3244301) (lf 3244301))) (node (node (lf 4228112407) (lf 1117015861950873696) (lf 4228112407) (lf 4228112407)) (node (lf 1663051) (lf 1080983764853276730) (lf 1663051) (lf 1663051)) (node (lf 108203214782563847118569510) (lf 7231799291609604079624) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3211583) (lf 7231979443291280621590) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1630343) (lf 3375473) (lf 999887085186564128) (lf 1630343)) (node (lf 7315218469) (lf 8634040080386325397528) (lf 7315218469) (lf 7315218469)) (node (lf 132506252353741) (lf 9150593983432754987092) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203773452495) (lf 8191264170624869285896) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10805715081) (lf 1143997877296545816) (lf 882802295396925482) (lf 10805715081)) (node (lf 101717107859607) (lf 1117010363385823260) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843413) (lf 8855464099248444571744) (lf 1843413) (lf 1843413)) (node (lf 16577650871) (lf 7453250294686092181516) (lf 16577650871) (lf 16577650871))) (node (node (lf 84122774184073) (lf 1008918475777507404) (lf 8191264204709729747014) (lf 84122774184073)) (node (lf 8338874188302428700867) (lf 9150566945342316298294) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 193520556818464) (lf 909818392448942118) (lf 193520556818464) (lf 193520556818464)) (node (lf 3277079) (lf 7453340371076686266388) (lf 3277079) (lf 3277079))) (node (node (lf 2214830105) (lf 1080990363735162982) (lf 2214830105) (lf 2214830105)) (node (lf 8634058123378647646346) (lf 1117019159478976570) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7047274597) (lf 8191047997842755108872) (lf 7047274597) (lf 7047274597)) (node (lf 3162439) (lf 792721505682456602) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391829) (lf 96767358861338) (lf 77978150488493595035746308)) (node (lf 12013838499) (lf 1035911484024258584) (lf 12013838499) (lf 12013838499)) (node (lf 114362968260804) (lf 8412697194487219961932) (lf 114362968260804) (lf 114362968260804)) (node (lf 130857656139978) (lf 8191093033839028895752) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 42333143965709) (lf 3539321) (lf 7453340379872779288612) (lf 42333143965709)) (node (lf 16040452267) (lf 8634112137980363456536) (lf 16040452267) (lf 16040452267)) (node (lf 14698569875) (lf 9371927891819419615318) (lf 14698569875) (lf 14698569875)) (node (lf 974965) (lf 8191020978444014092300) (lf 974965) (lf 974965))) (node (node (lf 12013756563) (lf 131950724382748) (lf 104465954111550) (lf 12013756563)) (node (lf 34638576050203) (lf 1144040757645852700) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245066955) (lf 9372026978707803340900) (lf 122610245066955) (lf 122610245066955)) (node (lf 14093884496544365527102) (lf 828744804740546580) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1269787) (lf 1117009265149542484) (lf 1269787) (lf 1269787)) (node (lf 125908377247941) (lf 9372026953419035902006) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007331) (lf 122053643272286) (lf 15504007331) (lf 15504007331)) (node (lf 3211559) (lf 7010483406417541988374) (lf 3211559) (lf 3211559)))) (node (node (node (lf 872488965) (lf 3277151) (lf 7674593220167616217120) (lf 872488965)) (node (lf 6912663591) (lf 954846689523875864) (lf 6912663591) (lf 6912663591)) (node (lf 14027448523) (lf 9371972922318135263308) (lf 14027448523) (lf 14027448523)) (node (lf 62129856929895) (lf 7453250292487068925960) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 647215) (lf 3539327) (lf 936845490657034278) (lf 647215)) (node (lf 1466515) (lf 1053942375476805660) (lf 1466515) (lf 1466515)) (node (lf 52232641372183) (lf 9150639020528540401750) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023603) (lf 792718206208000012) (lf 2023603) (lf 2023603))) (node (node (lf 30238650343447) (lf 1035927978913873974) (lf 111062486417482) (lf 30238650343447)) (node (lf 140200551833759) (lf 1144014369366425654) (lf 140200551833759) (lf 140200551833759)) (node (lf 69825364451407) (lf 96766151057416) (lf 69825364451407) (lf 69825364451407)) (node (lf 3449251) (lf 792721505279803412) (lf 3449251) (lf 3449251))) (node (node (lf 1279039888305635348) (lf 1053962168901124186) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 8486466157489704943750) (lf 1117009263874179130) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 125909249589412) (lf 828743704423596040) (lf 125909249589412) (lf 125909249589412)) (node (lf 3506477) (lf 747680008495218710) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13221601413) (lf 3457383) (lf 891813892027105312) (lf 13221601413)) (node (lf 3959808043) (lf 9150503878454858579992) (lf 3959808043) (lf 3959808043)) (node (lf 12396716465226540220432) (lf 8855401042256591503444) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 132507192090831) (lf 7305766411889671651336) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7600842271574581133446) (lf 1008889888743620632) (lf 855775195645329446) (lf 7600842271574581133446)) (node (lf 34638307680279) (lf 1053954470104891420) (lf 34638307680279) (lf 34638307680279)) (node (lf 135804653068439) (lf 8634112174264247173210) (lf 135804653068439) (lf 135804653068439)) (node (lf 7986798679) (lf 7010501415318493364236) (lf 7986798679) (lf 7986798679))) (node (node (lf 7895918115861830975622) (lf 125353654517818) (lf 111063023288394) (lf 7895918115861830975622)) (node (lf 5033746499) (lf 9371900852629469298742) (lf 5033746499) (lf 5033746499)) (node (lf 140202699612319) (lf 909811794976522266) (lf 140202699612319) (lf 140202699612319)) (node (lf 3211535) (lf 747678908983590932) (lf 3211535) (lf 3211535))) (node (node (lf 10805829783) (lf 1144037459983581280) (lf 10805829783) (lf 10805829783)) (node (lf 99740291179273090748661770) (lf 1035951066443415610) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 135805726941383) (lf 8191029983444245594120) (lf 135805726941383) (lf 135805726941383)) (node (lf 3375425) (lf 855766399552307222) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9739988966106397196292) (lf 3482023) (lf 7453232293481722200100) (lf 9739988966106397196292)) (node (lf 164933992267788) (lf 8265123213309972791320) (lf 164933992267788) (lf 164933992267788)) (node (lf 16174948497) (lf 9150611997831264501844) (lf 16174948497) (lf 16174948497)) (node (lf 8855513644349823500462) (lf 999873891047030792) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14027071633) (lf 100064886702108) (lf 855785095679164458) (lf 14027071633)) (node (lf 100617327796375) (lf 1080983764853276700) (lf 100617327796375) (lf 100617327796375)) (node (lf 1745049) (lf 9150621011627589025888) (lf 1745049) (lf 1745049)) (node (lf 1693419988264583272) (lf 96766419337228) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 101715631349911) (lf 1053954472319729740) (lf 8191291228506517274698) (lf 101715631349911)) (node (lf 55531042021381) (lf 8634085132875273601078) (lf 55531042021381) (lf 55531042021381)) (node (lf 123710025113761) (lf 111062486523978) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162395) (lf 7453367392674450538516) (lf 3162395) (lf 3162395))) (node (node (lf 6509830169) (lf 1144040758518464614) (lf 6509830169) (lf 6509830169)) (node (lf 59928820162635) (lf 1144042956669141050) (lf 59928820162635) (lf 59928820162635)) (node (lf 66528037642341) (lf 6272613635771236352008) (lf 66528037642341) (lf 66528037642341)) (node (lf 3293511) (lf 7453205266386399789082) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335429) (lf 3539285) (lf 1071957876719599642) (lf 1335429)) (node (lf 15235080355) (lf 1143997876691763224) (lf 15235080355) (lf 15235080355)) (node (lf 114362968211596) (lf 9150566957436944203852) (lf 114362968211596) (lf 114362968211596)) (node (lf 1071985919098699946) (lf 828753600028393480) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 81000833945388945089052676) (lf 3391869) (lf 999889284209819684) (lf 81000833945388945089052676)) (node (lf 11879694480) (lf 8855491081263790243864) (lf 11879694480) (lf 11879694480)) (node (lf 1531287650685304900) (lf 8855446079352376918102) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 1007735) (lf 6051207673089068548108) (lf 1007735) (lf 1007735))) (node (node (lf 46730922074131) (lf 139646432673803) (lf 12349472872) (lf 46730922074131)) (node (lf 11585104751532957843482) (lf 1117024657037197340) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 122060489244874) (lf 9150666050922397696102) (lf 122060489244874) (lf 122060489244874)) (node (lf 140203773386943) (lf 5903651739295679725588) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 85232590831888008332066826) (lf 1026938372113596502) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8412670172895966150788) (lf 1026932871938015290) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876069) (lf 5903588682303826657288) (lf 1876069) (lf 1876069)) (node (lf 3408169) (lf 720658410730946582) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1409392645) (lf 3440993) (lf 828755800662294560) (lf 1409392645)) (node (lf 819750800901554310) (lf 1026904284635545624) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13893198023) (lf 9371981929517390020684) (lf 13893198023) (lf 13893198023)) (node (lf 69826572574767) (lf 855780695350951944) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1302673) (lf 83572212072472) (lf 882806693175001126) (lf 1302673)) (node (lf 12416606373) (lf 112155286781980) (lf 12416606373) (lf 12416606373)) (node (lf 12618104419007622332438) (lf 9372062999808240975958) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 135255098540210) (lf 7453178237092054122508) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 47832447049751) (lf 1080963975456096310) (lf 130853695766632) (lf 47832447049751)) (node (lf 139650795946142) (lf 8486421108292781178934) (lf 139650795946142) (lf 139650795946142)) (node (lf 105785658223678075989245982) (lf 720652914045222924) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3383707) (lf 7453205263087864905748) (lf 3383707) (lf 3383707))) (node (node (lf 1302559) (lf 1026943869403299936) (lf 1302559) (lf 1302559)) (node (lf 1712327) (lf 1035945568885194810) (lf 1712327) (lf 1712327)) (node (lf 61029942616135) (lf 666607518621007880) (lf 61029942616135) (lf 61029942616135)) (node (lf 3424567) (lf 909823891819020310) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7231862348606289805445) (lf 3457387) (lf 7453340377673756033056) (lf 7231862348606289805445)) (node (lf 58827831861283) (lf 8486457120597125791768) (lf 58827831861283) (lf 58827831861283)) (node (lf 123709085573325) (lf 8486484175180238897236) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507192058031) (lf 8781505937789120135176) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5435957261) (lf 1035911486239457304) (lf 8191264187117543702566) (lf 5435957261)) (node (lf 11437260579116744491030) (lf 1035944469373550620) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 16711868629) (lf 8855491117547673960538) (lf 16711868629) (lf 16711868629)) (node (lf 16712130791) (lf 792724803277864972) (lf 16712130791) (lf 16712130791))) (node (node (lf 1253401) (lf 131950724382778) (lf 882809987549134910) (lf 1253401)) (node (lf 13624713411) (lf 8634040096878999814198) (lf 13624713411) (lf 13624713411)) (node (lf 8265145767599913156766) (lf 101165808132128) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3326223) (lf 909823891684802580) (lf 3326223) (lf 3326223))) (node (node (lf 12819095707) (lf 1080989264223535204) (lf 12819095707) (lf 12819095707)) (node (lf 120410282221763) (lf 1144037459110920250) (lf 120410282221763) (lf 120410282221763)) (node (lf 1108016365720846534) (lf 6125012661583527231496) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3506497) (lf 7674755344256643710998) (lf 3506497) (lf 3506497)))) (node (node (node (lf 684626317392527492) (lf 3391859) (lf 7010528450110397169700) (lf 684626317392527492)) (node (lf 3154468903) (lf 9371927857734559154200) (lf 3154468903) (lf 3154468903)) (node (lf 6107603027) (lf 9150621005030519259220) (lf 6107603027) (lf 6107603027)) (node (lf 1974385) (lf 5682263784414951669772) (lf 1974385) (lf 1974385))) (node (node (lf 1543675923) (lf 116553869918219) (lf 7231979454286396899370) (lf 1543675923)) (node (lf 135801968320663) (lf 1035951066443415580) (lf 135801968320663) (lf 135801968320663)) (node (lf 16711950489) (lf 9371999954911015813216) (lf 16711950489) (lf 16711950489)) (node (lf 16712122552) (lf 7231979437793722482700) (lf 16712122552) (lf 16712122552))) (node (node (lf 12416393367) (lf 1144026464867303500) (lf 12416393367) (lf 12416393367)) (node (lf 13758931139) (lf 8486529194683838267446) (lf 13758931139) (lf 13758931139)) (node (lf 6913040483) (lf 104465953628222) (lf 6913040483) (lf 6913040483)) (node (lf 3293467) (lf 8191264177221939052564) (lf 3293467) (lf 3293467))) (node (node (lf 1008894837821472912) (lf 1117024657037197323) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 59928551710733) (lf 8043735291414593568844) (lf 59928551710733) (lf 59928551710733)) (node (lf 1925227) (lf 7231844327605877866504) (lf 1925227) (lf 1925227)) (node (lf 3244363) (lf 738675008263716890) (lf 3244363) (lf 3244363)))))))
set_option maxRecDepth 524288 in
private def p41545 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b6e03292daa62703e421c80d6a62303e4976c43b01ad2aae1968aaa80ff05bc03f4767824621a43b3475980c202e4030875911121db49768140a61f021c948530d8fde1d0297cc06101121cd497c487b90f64c2e3f187e106954c2692f87f0a5df0d5c9774cc599c633142988c90a60f1fc43fec89b0ff94c16047828b01ad0fb604883eca60703ac06b526f81ea07fa3f9c0b924de050a3aac0b90eaa1d6444c88890e821fcc03b800707514c0617c834287e302441f852ff80da0a3406b52fd8396021408182db25214bee130801103394be6211806106ae0eaa97bc06107554bd640584568ebf1d7c05c52f3859a0c12978c06102ca050a977c60507b14bb6169823ea36f15ac8db52eb8e8a203a974c73507594b9e3aa80b8a5bb4b7405c487f914221fc35852e5861a0c12971c061007a01da922c0d101964912970c56b08b14b7e1948b28a5bb1d6c3e8c8690fa14b6e08181c9010e0c5c16d819d258e49c43bd525b802e02e492d872ca5b320e43d752d7852219f296ac06b03ca13240ab47eb91121faa969c10925351fe63ea87f88eaf1d5c05c525d862e02e492e819ca36f02e422c91b70ea94b46148868ca59f00e403080e1035e01dc966d2a102454b2e959834aa4d3084c93452c98e8a1d3a963c10302814b16241852b0a1d4b0e2958cf2a55b01b495652c183be0a3c19f52bf84a21e8c44952ab8d824aaa95ec32906894aee45787c591421f1295cc8690f594ade40987d50ea54ad6075829ea507022c0759282a567223c3ed52b1851a08fa37bc6f7255f1c2c44688a1113d1e8e43b87a28df31b0423f86f88e771cec40e52ad851a49128f6d1ed0add4aae36486f6a55322bc415c8a1105548ce93887aa8f871f0c4569232911f2244447475d8eba02e2953c825108622d240bc8a1102d4a961a2873f8e7e1f0a38ac6d30a621c52951c0e924d522ae45688ab24594a863b1889b0e854a7e077817500fd4a7621e80d6a4fb039c93e524b817e0314925529b80d6078c1768154a533063407781fca477063491d52978172496c3d447a791321e9a94ac20f0b8a08e23ccc8890f314a4e3c8874591121d12948c063017249bc0a4528f915a1f0a946c0f7251715e4102474d91361d328d4c6b10e1646a443e5289a50a1c52943c6c1245a4a1638591a911554a0e02a80a2a503226c3d4527f838206c405c809f0eaa22643a5527d8116012c05147358ff202e439a875ea4f71d6405c527981720eac3ac927791121fca93ac357096e0eba939c10324db49b405c527191121db2937c76d11121d62936c75b23b20502935c08b24951da644c8768a49b02e49268740a4d30a64933c06d05d608fa932c8690ef9498e0e48140a4c301a403f525f91361de23f7c8990fdd49763bc925b91361d5a0d4c08d0351496605f829e8f3704240aa476f8ede21a43cd52578ed222643a0524f91361d8a8e9c08f249d1e7604891d28e631cc43ce5255809601fa929c8af10b7228442d52518f3a02e4398875ca49f0a5413441ad811a04440d6524d91321d52925c0530145492605f80c10685491e0368299248b084c11f5243861e1bfa920c06d0532084c12048758d0a1ce639c8874a47f1b24389923da32a1bd291dc0ef00fd48e62258416a32f02340d6433d8d92465a19dc33d01a20cea3e0c65b0e451cf639e87c0a46f087410f86be8df3128440e86f90e771cec44a523583e215ba919c7d7068d48c60a78306a45f066c0db522d8d92485a902d2050f851cde44787370fb60d12915c1e7067e48a606a8564a44f210439d92258fbe0d1a911c21700691cfe39f87d6a4431b5438a521f868e0b8c90ec7d70f7722b43dd521b8ada486640b88a11079485e3808714a42b112c34652138d821be2908c13b05c5220644086b0a41f1e1c40cc891103120a641488ad0f05483636e8722a41720bc42187caa4132054903c8ad10514816456888aa40703d414f52018e6e1efc17151ff902a20864568820a3fb1afc8fdc02f006216728fcc29504c947de1498266a3eb0de400b87e711321caa8f9c3e3082d47c637a91ef8ada47b64478891107d47ae10a8264a3d31354268811aa3cf01a4078807ea3670d948d951e5812210fc1b283f0a3c730242fd8c02a3c317d45f651df888a079426a855ea3bb030c06981fea3b71fd48ecc8690edd475e06480cf00694756385884b1122228a10bc21704321afa8e9c44107e1474607781d702ea07f28e7c68d0d2a0a448e6c44901ad472e0878498a39310ec8e3c1db0abd471616386bea38703bc0eb817503fd47060778069031a01fa419c8991065081e05e80cb0405080610380bf040146fe0688202a37b03d415351bb88aa46e63f791b79132202a8dac2910cf546ce048843f07d11586048835f236515762b080d30ab946ce207843707d146c63858345113e22843ec51af845e08b401a51ad8a1a46ae3858829235322b444e51a7852e09a28d2c21b04c9468e36086f70b5646864468849914221228cfc275233b1c2c3da88771149466e38283d30a254666231847501ad465e37b8713232b222c8c9c8ad1155464636086cd0df1463e35c86b50bca177c14d823ea31b1b0436786f8a317122c2468034a31318b434451878e0e0ab4192831aa30b1c1429584830a19460e3158408a30318b413a517f846e094237ac6c10de9) (ReplayFast.packedGroup 6 0x14b428653598e7a1ac299ec0ed082a029298fc62b23514c4e38583638fc20d1a1b0c36306c21afa97ec1cd10854be60ec81fca59f1b9c893c5490e4135e63ad90c28edb1db416990b500ca4b3c893901521e235dc6bc8ef505020c5c0e58085041e09843d587ad25021e6493287d104720ccc36892f9209606c406e81a10eae14dc138864925f74a1438852f9a24e083c9788f5f03024464720824926b90606077818125ef013493052f183660c22977c89f25cf21042b65289a512055a970c2cd26a14b3e85a927d224e40548788e4105020c5c10782610f5a49941249119210e4b3c825934f26714b760b29262a59f3904124933f210d4a5607680a2a5131bbc181430982024882180c3010d6e0c223acc06d0eb14a1e0e9933ca4ff074c96e52758e024a2292ac0dd24fd48fe21592f8a4430a0497d518381c61152456c42725c122a604492ee914f0a1497e48a580ce4a52451c42d24e9228608092ce913b1c04943433d8e020cf244dc1c3263d22660789254912301bc989488983864bc2440c42525ed21de380923e90db1c04910407780c201da305c7030c151836381860c8c131c0c30446078e06181a28ac7050a29144638285108a1b1c1428645ad8d8616b20cec0850339067e042819e834702140d143ab80ce0eaa1ebc08907ad0ea603383a8875f019c1d743ad80ce0eb20d0c085034108e603282388293018c0a4414380c6050a0a2c0630289051e03181468283018c0a043d581120f5204fc083013d21ae2289182894b1b1425244a38d8a128a250c6c509410986043826087b302241ec47118e021c4218dc7070635144e38285128a1f1c1428743218e0e0c8218fc707063d0c76383831c8df71b0437d449f8d8a127a389c7010e251c5e38087168b5f1b0c2d745a98d8616a22d5c6c30b5501fe035807e90d32244440485591222152411c89110451efe44887be8f4322443d0484b9122212a431c8a11139201645088048f6722843d9478591421e123b2c8890ec9210e44c92e68e57226439547fb9132218a3f1c8990ff51f863f187e08f9b1f8c3e647b98fc61ee23d2c7e30f491e2e3f1878a8eeb1f8c3ba484190862102417c843105d20964218824903b210c40e4809908620223c4c8430f110d6e43b835a90bf21dc42f485790ee215a403c877100d213643b884c8e6722b43994859915a2162429c8ad10a51f563ea886c90271f5440947ed8faa1fb241cc83910d520de43488368f2721a43c9472d91361cb23f4c89b0fd11c2e454870a913f229c385489d913e1c2a443c89d0e152216452870a9107228c38546b1910e1ac243ec8850d611f9644186b08e6721f4358435b8fca0d6a00bc733002d1cbe39780168e5b1cb400b472b8e56005a931c10300c6498a9a7c1c126b14d36073804b24c14ac603692b0a58b1c1496247158e021c5294fc069253d4a660ec9298a3ef023c8fb51f9811e47e28f5c08f23d50fa604883e88153022c054423f80da08fa1f5c09107d50fbe04883ee848f01b4123424380da090a120c06d04810916036824484cb023c1324267811e099a134c08f04d1469604791a484d7023c135415580d605520adc06b02b50576035815c814b022c05240a78116029a0acc06b02b1055e0358156834f02340d341ab811a06aa969c17125a51ebe14e929c8edb1db4893477f80d6012c94f476d8eda4d3c80a90b521e23bd404281cb050a0c5c10782610f5e20e43bf934d22324d6c82593591ebe09b49aec2cd210d4d6e03581d702ee05529a8cdb9036636a23cdc1d700d605b43cd534f8eda405485a90f1010a072c18b8285041e09843d788390efe44649a7904b26b23d7c0b893591ebe04240359350a6b3021408081af03394d3e03581d702ee4d3a9abc59900694d5616690808ec7226c3b181228f6b21dc3da5353859a3ff29a8d24b02a94d3e0aa80e9003a028e04580a2a69b021407e8109033a06cc7af534b884e10c4885534981fa042497d9331a66206c40d78e92a6633b440d98f3ea64f41640d78f68a5f7021c0e58317266206723bcc0870f261e3c434889b0f5a1de497d476da64e1db489347cfa12e013c3d4d1c122891db680a90b521e23efc04281cb062e040c0328285041e0b6c13093330f561ea43d78889113620e43b687cf0efe4b1c0a48333033a057c0f78535209644d40779336a217442c1e0910ea47748ec0278ffca68f012c91dc0692476406a963c1cb00ca0b6c96351c98aee4722993d327224d4d161669096a66702149995327a64e42d29a1c70d0ab94d061669076a67f015404580e901454cf696e9291029214dc3b887d306654b7629a853325ba0cca99dd2a31ea94c9e9939015050a019404281cb21e20c5c10782610f5622243b691191c823efc12492c7210e058c99cc2cd1ebd4cde0ed857503fd4cd62bc8200876f01bc1db533383464cc63be8260a65f0a142b1855d084212c497e532d8aea0802995c5630aca4ca62478524a5731954393477da5721df2993c2db1f7d1f4e41c87d2a5bf4c9429192df16e14c9686182db1f91200e3ea8802a3cf013c8f3407f809a01fa991c46b082d4c863a5877791321dda98fc0ff02c2050298ec031073d4c6e04681e126214c660eb80d6a62f084c1185297a52e09828d3c08f234d142e28591a88eb7012c8e040b98eb602e298ac04f2381)) (q (ReplayFast.packedGroup 6 0x3e620c1d27d1df50496002827f041e021c03283a3024a03c407580f501f237ac72c8e031b5235bc736831703621de43be8261227207e400192810e961d5c226809e824b00141d18183204237ac93e8ebf024a3e341368ffd23ce05ec80d4125a4fa3afc2968ff7038a35646ab827f041e021c03282db030e3cb401f81b5113603fc3b5877123b21cbc3a6924f0e6202e404f8125047209c41b984810b0a0e941ad8884830f49f475f826d1ffa479c0c3901a8a5b4d1c75f826d2475060e002827f041e021c03283a3030614b46b78f0723a234ec69e8e591c060c5c910877904c2041c13881f90f5a4a049328757110e4d6c0d051d184da474484b91e7032645128e8c26d041e4bc496d91d100fe3da47a591df82f6479a8e8cf191f4e479c0c38fc89e0f024c13f820f03624cc4701905f062e09843d59271258e01fc7cc452d84fe083c04380651ada14b472c831703964bc496d82611b72374c3d587ad25021e6c3cc87d10eae0b4c11c83330c9239cc3e7c291053d14b613687cf041e4bc496d852d02ea479c0c08f4a9adb024c13f820f03661ea472c9351062e09843d59271258e05b46e947a99ada3dbc02687a89adb09fc107831704c21eac93892c723a214b60c08f188307001413f820f010e01941d181831ada35bc7838e591b52380c18b92db01161de41308dd303f21eb4940806b0ad249943ab81a1084214142968e6f03ca477c06b8e65052210cc7394f07800a083c93e8f06a4ff01a40bd88989adb060c002820f1ada396491092db0202374c6dc816d83ae05b40fe4f079e02488496d81011d5601fc7494577a28a083c91081011ed1060e00281831e0e09fc107927d0aee3c02870c069030e22620c1c183000a09fc107808700ca35b472c8da9062e072c04582610f564a049388757258e10846e98f0f80d64c626b6c00504fe083c93e8f01062e09843d59271258e47447554183800a0e8c0c18d6d1e0f095c6d44d6d9ade0a4413f820f010e01946b6927d1e023c3c18b826125021d5c21983c11e0d35b6148827f041e019493e8d6d1e1135be0e581c120bd15de998831700fe098475587ab24e24b1a12bd27d0146380c02981af1b71060e1d1829101a209fc107808700ca080c0c1857704ae39647398e6f062e072c21a929684af0e8c14880d1040615dc39381fd04fe021c03291d1031a0c0412b8f011e1e3c2c7558317264a4b7c21a927f114d095e02584690149060e1d18291010e060c6b6927d1cb2095c7394d6d810e3c047878257862e072c2149296830739b493e8f08800b0e8c6b690091ade429c0028e2521c23b9401b80db26720a3c0c1939f206a07049d093a301f2437403b87410e8e09c412b87770f2606740d081f9020e15ac8d653a38506438c0e080db006e35bc6b680770e821d1c3bb879303f209c412b82a5033a0684443868b020e481c86e856b0a194e861d19009000a38948708ee526724e7c81a81c10306036c01b8061010a4e8407c90dd00ee1d043a1874710861d343c9809f089a07e29d0c3a31f7e4ce29cfc3a326724e6e1479202830706c40d990351eaa03d40ec81fd0306430a9aec28324f54ce60028e2521c23b9406d8037214e402486893392012429c0028e2521c23b9406d8037074601dc0d8903501ea43440e5828101b60184042874110860a7c07a80d10522438c214843521ba4dbc86f5339a2721d0403b50e1800a38941d1928320ee093c8705293807601da8e6c1e7067144e618b82810eee1e9c89b801104c144de18b81cb0339001680483a3000a430c77280f1214e44dc7df90d0a26f44dc1368f5520ee061c8f35137836600fc0808317039606749ae877a800b0e8c80490a71af240d48618005202a434289ac28f03ce4c4277ac1e71de944ce33d8679225f164c30e512d869e0ea2843c65701ad40560788fbf851e0a7a002c317050207040348899030e3d5408081af269e1df43bd800526b90e8e1d191188f5f078c03587ae802b00541d54ef5853a4732720c58d0c3928262c985e48edb4a4c0fc476180fe3f221d1c76d226e42d480a90f11dea4e7c825826d210e0e8c7209339273622821d1cef504da421c1668ef5216a09fc80a904b036203741369087009e02140328f5f007e0e8c0af926101e60f241e19133225a44bc201842524a90e8e85a827f0382083c0809087009e021403287610ed21ddc3958843033e4e841d181431f7e078c0bd815b1432498450480c1046e0d0c50b85338dce0ecc33285e68747141421084b1074614cc89791350782079c2b391330e3e10a489c53a185a60bb40a08fbea73f4a6472082490592421a9cec403013d44de93e90b5226e39029cdc16702ca3d7c9698fbea26f093489b5399a3b21cba9cbc17703f94e5610b8230a72712dc0a452f590864bd29c8c7cd0d614e3e14e867aa71b061c930538b85da0ce29c4c4271ce61c7c7375377a6ee0ce29c3c71f06754e16386833aa70712c42de83b68efb06743be8260a703419c214842720da1c7c834537f859a384a9bec04f24c14dee38f833ea6f30cec19c86e726ef0a743905375a2ae170c8a653738b864dc61a783aaa6df15dc101536d8dce1c829b5c10902a94da63f0870aa6cf11cc34a536588d61a529b1c80b08a94d8638f829d06814d7e25d882510f91d863b08122a6bb1d94091535ba40e) (q (ReplayFast.packedGroup 6 0x57c18b81830ef209846e987ab0f5a1e643e88d79041e09fc0848e7100d6108407c808b01ae079473784351ce63bee34582a69ce3034414881551ce60b4c11c864906651df67278e6d0efa36e672c8fbf01d635e66d4826d26fd1df60e0820f00ca057c0c18427084a39bc73287791ba604240f284d502ad1de6107810303de4882184ce031b7244540b0877d061105b61d1800502da04923b0c15f25ed05b63b0815f02d91d863b0815f23ce3fdc7968ffd02c23e3480d927f04da3afa3b0c20f02be479c078806911324cc43b08fbf0ef135b608182db250e4cca69dc6e90e411dfe07a81fd040203443bf47a9874600140af84808ef33c0413690968ec348847a5810104da3a4a240c0f503fa034414f4125800a057c1d19009024a38940308761206a03840b3816521863d547d9810925a64b5486890df0902109c21890dd077e43621b3c36906ce1afa240d0350382060c008820d0eb641dc94184808ec30494712800507461d8407180db21ba3b9499d80f502be058c7d981d725151d8686180050ec243740af93348ec3049471283a3000a057c80480610ec23d5407a92f901ea43449a081cb041a060c21381fd03b6437a3b0c0f502c6430c98c8fb28eb7021c140925c824b0e8c0928d3d2185060e0438281062e4a5a0b6c0f125ed04961d1800502be479c83b820d01e240247aa8101024a40d40b081af21863ecc910877921a104961d1800502be479c83b8f55201208346bc8ee525e2434494c90c2800b0e8c0028125030605b471b80db1dde0924941908082db060c09283a30eb6410406e8eef02da43e23adc183000a095e87c93152102092c8894183824a00141d1818301b6095c7e48ebe84af04940c180db000a095c1268f0c8aef4c948a24257824a0e8c12b81250306038400283a30aee4a0c124902c8aef060c0028125015e03641d18249211e34ec107831704c21eac93892c725064c647d34183824a00140c18deb24fa3afc06e8ff720364c547fe824b204d060e09283a304ae060a226c44d01ba0394784444d9da2037c8334257851e036414f4183824a00141d1818304ae11343ad91110aee36a406e8e028aef34f42bb475b84ae060c0028125016202bc1d1875b1c9e083c72c831704c21eac3cc92772442004c91d810902e21d8411c8e710b8239cc14892b48ec30b4c11b815909620ebc2668e648eb743848a2857781b24b6c3b0444d83060e8c0028125089a0604727444d815e036469e93192475095e0c1811d000a049405780d90746113478382571b5234f477d4257800a049406c80af0306047412b844d9ada1ea43ad8e4e830700141078125015e03641d18183061211346ca816d0aed36566ca81012442444678080dd20bd365679f80dd1d25113600283a3024a036405781830aee001410783a3024a03640578183089a0c2672c83091b71113606c818d041e02bc226875b03fa080497880df01a245943bfc473054d060e10781832662365418b82610f5649c49639111222a49fc99341839ada1d6c0c18efb0efe393a0c1c18324751d6e107931924761d6c78092331d5548ee1078e591ba648ce18b92c72466098288acdb9035e380a888cf99035e3c626cacf6f035e417a226c7a91b7104960028125089a365487c510b8cc21c8280ac47f0a19365612482c921011dae0689258889b04941d18e37202a11323b1c0f1053d11361d181251c6e001488190f9202203c469e816d1eb63bbc080803f036611343b181cb050a01a404280650ed61d5c96384211f7605ec930801b2696035c0f29110889b40440b68eef1a7a3d6c0d9810103960a140428291222a3bbc69e8f5b00ca11343ab84290866442a226c03f0ec505b603481931131049600283a3024a05b491d828f089a07046ca920320b13656226939b074a061a3d3c445076d113613f820f00ca4b7c126915706463efc05f80f924c63c349a88037036201dc13887410e861d1c3d3874d0f26098404f81f90e0e11346ca91b0a4c70a3c043927b24e20e9419c82d324c63f8a9a8c0f520d54d1e2138842a67303ac935508fa506423a96fc28f25694b2601b807682db04940b68005247709348134fc984924a0c7fe4ed98dce1524392416d824a00141d1816d01d603d476c8fc91e0144de01b840300ee4086964809e9f9309c46c78d8d23613b6613f820f062e09843d587ad0e8a49941248ed889031204998416d824a00141269169074600140928249247609fc107831704c21eac3d6874524ca05b476ccfc9226e120676c82cd09023bea76cced9036240b27e4d331226d05b6002827f041e0c5c13087ab24e24b1c1d18125049248ec810816d04923e9c1668fc8a0434b7c98c90211df54c660eb93969e973b649788f4aa5bf3aac9788f18a47734ec13f820f062e09843d587ad0e8a49c493292c724764b7c98c9137a26e000c03b5319a50640b40d7926b1e954b7e0eb9283272e423a91dd2831f4d474690e8344a0434bc47b44d3ba506425a092c0050746049469d90151bd5356633587209aaf187448a4d3d81e20d6a69dcfbf017e03c407a80f91c0639b43be81c1051e09fc043806506720cfc169926323b202e421493888efb374c1d28e4e8ef305ec94d872f803a4982296c58d0b6512060d89058874b078c147938a86e7195430d435b809a4e320c3c1c10392) (ReplayFast.packedGroup 6 0x18c25b88a323b60522184c5930c2d0bf601e83ab05eb4c3403b404b80960292174c2910d1610f433b42578a9e123c28f418783ba04440d3416d822e069a092c4c902b9041e085807583aa069a022c1a70352046428f40058746001403a90a7008a38dc083904102ce43e40928f5a820f43e40228e37020e04961249354820f011471b8f5b02c63eec07a9318808b404412b904121f2057c8f3908101e201a404280651a7a22647ad92611dde0584022801d00a23eec94d92d522120f2c1e191031b1a443c142840324a901d6002810700ea041c002815f074605b40928deb1fee01a406e88991d7d04960b68107024a00141d1818705d2393c08380d90ec20012174c0d91a7a380c06e926b1b51061e107830902be01a406c889926623efc6ca416d82da00141d1815f0efd05b6083800502be0e8c0c381eb01ca11340b68e6c830f041c002815f07461ea4701844d02db01a444c4107824a00140b687a9020e3fdc80d81671e5a09249a941078f5205b4092827f041e0194043800502be0e8c6bc810705d2061c17a810925a6078c0aa815722aa416416984cd038e4534218875d0e624dd411c42f59aaa3d520c3c15f0a6e061c6aa81e7051e03e432682f5098e419421982fc85eb15cc21d81e70aca1c7c8368433077e4192174c3a3000a04940b687a905d20bd4126916885eb057c0838d7905ea034406981e902121df46b7820f00ca060c2e382d302b2133426787ab0fa210d421891708fa345bc219917a8f571a2c39280d301a244ca3becd6f01f2083c032905f20d2060c21a82fd9df641b217acd6f041e01940af82fd021205540ab82d305ea1df40c1914504924d123bec4210b8e459c266843122c1171e13f820f062e09843d587ad0f321f4411c83330b7a07bc3868f0d0d1646d217acd6f01f2083c032905f20d2060c21a82f485fb35bc10780651ce6060c17e81651fc210c42e342fd862e09fc1078065010e3e646b6906885d31ea46b783a3000a04940b681071af20ba40f28e7305fa05940f28d528b8f0efc7ee43598b364d5a17ec20f04fe0c5c13087ad0fa21eac9388f9902060b6c0a49333066612c4282857326850ba60af853705d10bd617a906c85d310ec6b780f904fe083c0328e73062e060c13087ad24ca0ba40b2857303de0684282855f098e3f742198fe505eb0a4477d42e9841e09fc18b82610f5a1f447cc810305b64ccc19985050ae61c349974107820e0ba405f8fbe85d3041c6bc827f041e0194043815f05d21df408492d302aa055c8aa905922a6361c6c282f505fa12c426281c7084e15ac26686bf0eba49ec421914d0afa4b6493b880b075a171c1d48261115a11541ac8319263d1df6147827f00ca021c0c38f5502ca3f7c3be8fe11086202c456867f05410ba66bc815f05d214de08492d485d3041c147827f00ca021c0c382e90eba20e43268165067e1c3438f82a10a6e3f92326c27f010e01943ae8839051e0cfc386871f054241b429bc67f0c990ba614782e902ca4dec78042e9851e4e0419f41079af209fc03280871ade041c06880bf05d204240f2853722ca417c8b384270ad6210c40582a30cfe116229bc20f00ca057c0c1853705a605642668d8d9b1a109c218916c9b1b45dc212916e85d335e40838d6f041e019473981e9030614a41748d5582ca354e1268fe2904f00c4086810f076e141e2e885d70d7d0ba6107827f062e09843d687d10f5649c48338f99084a040c16d933302920ccc369848309760d2c3f08826820f35bc13f820f00ca021c0af8107021205540ab82d309621bbc6a9853722ca417c6c68d8f22ce109c2b591450eba210c05c82e9098a133439892d9101620dc35f91610472098429c857d114a171c2e183190a0e21a422c845510e618ac342453784fe083c0328317030609843d692650fa20ccc1268f6903de068429b91789aa7057c96a41079ade09fc1078065010e39cc18b8183020e1df4081816505b64ccc9439068820f083c13f8e73062e09843d692651ade01940c184210a523c640b281ef1fbe35546a98f01244206842128291020e14147ee84c70ace1c6479f80eb1d5609c48d64f3f80de035c01683b70f820a9278cc20f04fe0c5c13087ad0fa210848338f99084a040c16d906526660ccc26385050e1a159a739d05f02ca3f426bccf191e9635e41d28f1904fe083c0328f3f03ca39cc0b38f55849a41aa739c20f00ca39ca79fcd6f1e7e060c210831701f23c64035815f1ede059c9788ed11eaa022c83480d7086a0a448364f6f9ade3cfc0c18421062e3c640af8f551ce70efc7394f558ae64b54264855f01fa14149994d7980ca083c13f8f4b1e320e9478c8d6f1e7e060c7aa81e51af2059c7b4d067084e41a27aac4211e3201ac7aa816725e2419c7688429011603ac836829101ad3d562108f1900d6057c7be8d7908523e0496a829100524c0c9a44f4b9ed2059c82c4d799af23df279fcf6f02ce417a78ccf3f1f32059c78c4f3f82c6059479f4f0d84fe083c03283170396060c13087ab0f5a1e6493287d10472068419985370c9245ea783c59d0d7d3c067ef84291fc939ce7b78f7f1ef6072c21881829ce3057c6dcc0f503f935e62138f7e8efb3f7c2138fe08ef303440fe416d824a083c00283a30f5205b46f58e030612393c6f58db90efa09fc0e0820f00ca)))) (q (q (ReplayFast.packedGroup 6 0x25a476c895303ea3b2c82c81b30a123ce482d816f09aa37ec82b80db06ae10ac39a83a8a5b302347f8901903ea0c9419689531db225a2969c2930436090292bd2e324ae0502963c28d252d4aa6313825b110e4a3c18d42218442088c35f52a1907a15ba94bc21304814a2e2158357075e4c1c1ec52878aea159293fc06504161caa931c5c50759497608187f2a4b302242168842a4ab1b44389523b81ea48ce0ec80d6a44303d48bdc1db01ad45e614591eaa2df00c4835918b026145b6077937ca2d318a447048ab9156222a8b3c5810b5945961fc83f51d1d3d967b28314a2c31b048aad2af2319454e34290778e72224a7b2c6e120ed3d7e7af8f650c0a3d6217ac2f507514536954850ea28b048c9508076802f200c00b5127888e1c82172c0f701d23a5216fc2df0d4a0b9288ac03707f2027a83bc1d9067241dc06082048ea349943a8809ea2270724081819ca2230a6419c510f9082227a884c08f052a035a883c61923c915862b08e92a1c30a6411f50df81fe040c73f50dd851e0ce284bc1d90671423e06083388fe7018c3f9508180ba00d283bc33906760a74893506d8a920cea835c59520d31bb435f49f5886616fc1d549f183ba04440ae49c583be0a5419c49a3851a0a8a154c0eb01490a8615480c10541263612d8639220d243e31d85f30d0923862bf85aa908b11f4250478588fa1e12402c5310e2a15bc3c5c84111691e1638a84a1103222c2288c6e30dfd1396247852083771e144c6890f100a27c404280830a22271427f84e511c2268c090847d0376483c2504511921e35e4487880513e214440f8850111c114463c58845100a27c428889f50ade14c427489a28f0b243c40289f10a2227d4042808309e2137c27c89c51346238429881f1246a06e43c2883ca0cf0a5c8f5506581da11e242ec84b10b9417e44287390d113da607680a49e031acc2da4d95903a227a4ecc52f0add2016402888d1b292016780880513b13c0628889f513d31b0438088629367205c42485a90d56127a4b9c489095d0c7e194831e913318cc4314805900a0dc46ca888d0a2227d4360870110c6189c7b4480581123654446882b010a3c0444c898d0f5226cc445919310b6205c28889f5010e127c23d86ab100a25cc4f48fe38d9216341f1851f1fc6185a402cd95111a201404480830c66103244cc899206b0e44257502d872e12ba305c627110e216430550278dde1362808c6ef06093ff6298856e9fcb17f437a4fe38c6a14a43884fe1910a217c3064fdd85660b427eac3970b713f4608581a69f931bbc0a783049f7720643e34fa78b1a185a7ccc3e30a3d3e3e3c4889e9f1b20f42b64f81817e069a7bfc59100692266042808908f6122444c49e993d2189c3064f7b903a22549094f6f903212827b4c52d13d13c0608e80850106365444687850376243a6cac51113ea27b6364921292b3223c25086a3242524e60fb85708fa316442c780348a2b122428f45118a2a20b43da85111b2a27b2288cf0113d214444e289591366151428a88310f9a021404387d112721c9a780c511138a25644d985450a2a20c43e68085010e3c044b98f6912724ae27b4c9ed0c563da24acc95913da145441687b51b2b18b46ca4f698a2a20b43da8d958106021c13b495992b214444e28d9512e63d56237868c9b2b14543828d950dba27c436086332355365639183230a2a20c43e68085010e36524acc65513d21f4628a882d10be189c3e849398646365244cc5131365145648788990a22271423985148f0f198c06b45158a22271428a8085010615ec0f581b912b21e1c392888f0dd21b7449c918d13e1256619180850106021c0dc878312b24a3c18f4f4ba4263cfe95983469e33354c42e4f0187c6148c780851e8a2b021404485290a8a15244d989a3090614526cac31f12b1361614e8676913327b428889c51b0a26cc2a28d95131a1b1444c89730c5614444e28f190e0e256278cc0850112020c44f87891012102c225890f0af607ac0dc4d55a55e484a44cc511138a15144f6862d1e32147c79f87210d8e1b744f88d5511313cfe28889c50a8a3c6428f83e313d20f744f6862d0112021c31a86770c160a7443087250f9a1b7444c89f09e3314444e285450d6a1c94390829d1e320f8c1ee86769e3314444e285451e02148a786c371082d3c0635a87251ce7077c0224d958a2213bc4e248998d820f8c4f487031132363e42f888491330224043860d0d5a22644ac4d858a22271404280890f52144c4c6848309b6268a288cd850a22276631889d88a2314444ac4d6fa51e1e0a288cd851ade021404480870c66189c316897313d227b42c686550c2e1c84391852906460f8c18f89b30f9620bc2884d859b0a25626c6c70b0d3e484a6c3c58d0b69361604280871b0e1a7419087cb0f1236126c3c7070e161e2c6c2c90f1af302140418d6c9adf1b744f886e91272021c8c6888d0f8a461c4ac4d6d83ea06e26aac7c71aa7223c9094899810a021c19047d18112021c31a86550fa11f962c0860c8fa3182c4f447ab888619da3d4c47f0a251dfe37387288efb022c07480d68ec3172c42b87e48c9b015c0524333862e0cca2e3c3ed07e20d7c20f45378b8e072429b45c78b8e3e2c0e890228b8f073c0e581d31f1d153e07b936e8a6f07340e58fd4889b076c07b92ec8747) (q (ReplayFast.packedGroup 6 0x415e035940b1f8644ac0b29056a81701b485d5407861e5014036806b280e093485c8fad0e3e0594858940991820c94463540780d2501c38f8e44a80f01b40348e1d00d601a41258e0d1b9238fc16682db1b6a05844605405819602f410280cd00da01a419c920d2806486e828921b1bf1500e06680bd1df55006828806d00d2486c6fa824b1be5486e1269030a3ff01b403490391c0e09348374f4f9ec636d41268f4e804f13a41878026a16f233c0fb8984a0f3486c24f4e67897a47fc24f4027819a02f4013829f0d29009e06680bd004e399c153913a9ccf1b749fa806f00da01ac03490791cce375471385c31342237c09d8936a0f3033405e806d049a0a9c85b4027804e39d603680691cea500470ad079049a3852a00c06d00d2092c1278e269ceb01b40348e7521ca092484e53ff8dba1bfa82bc2db11813f1e037806b00d23f1c726816520ad4ff61249082a7f70ce490653f980da01ac1598306a7ef092473a53f580de01b49f9c58b0bc9009e00c802704614fc6930801f047d4fbe3a387f50752001c03b53ed8c2618542ef521da43a0d1a9f5c1dd099a05f40ab53a78122023c31a8605274e25744ad861f8b26187a9f4c66727cf164c2ef530185324c029f2c35f07d14f8e3748722a7c348dc11f53df8a12068a9eec1c9020605229edc36d0d7d4f6613f8238a7af073c0a453339e7e1bea954c8190fb52bb62718aec9783110c307836d07d52bb636586cd0d8e32bc5768c930a8a1c9439083230cca2f0465a86a50d3e1b049544aed8d961b3465786a50d8e1a8c35093d717822bb439086350cca4cca576c3230a522bb418e87cb8f9620bc28753d78d9a1a8436386a50d9632bc39186350cca4ccc5e053d590be20b2999ccb526662bb60cd8aeca7a701ac0ab802901ad4f4603682410056035a414c82903714ee604e93b8a79f196c9e6c6e50e414f2e36586f4a793121c9e3c6ef0d7d4f162c085a8893b1aac24e85aca0cf163472090670c2d4f0e1f1841ca783162c2d953bf8a5e14329dec6370b06181a9ddc383072a00d29dcc1bd241e128a98ec01d26394ede318822b04f54ed61968346a767015c054512f8122023c89753b190a21e9412853afa142430c30290caa75b212c43953ab8be627ca9d4c7010e0625a497c895ca74f024404786410c3625729d2c8152747208425e53a18122023c359861ca73f048442247c18dca1f027edc3230e4513b631284ec9d5b15fc36191a89d533f6c75683f51d513f6e1fc83fd1fb5275e36f86fe935f275c4d785311379275e295853513ad4e6e09d8fcaa733031c9cbc02b047d4e3622892eea717443c2b7489ba732226a9c4d1930e254e06048808b0f354dfe43e937b903a127a9bac81d10f94dbe1e99184a60f18cc983535b8a5222729abc6350e254d56329868e9e4f3ce479381b11d151e6e234841a83333c943cd831703314d4e048808f0c4e18c44ae8e4112ad4d4679881b11d050cf6360833106794d2e2fa85fb13b50666045808d03321e6a9a4c08b011e3ba40d98f58a68b09b477953438122022c237841aa66b1b0499a53418b0216aa79ac091011a15142914f25811e3c949a081b103663cd29a0cf250116023c74381af1d8d4cd69578fe492b31b0444f8883103a2562983c091011e189c3189306a65311fc25044e18122023427052118db64842788c6db0276048425e91ff094113b62c0825b07a61832270c4890a49066699d82db1e223e140da8e9c82ef4cd42708199005203140aa815d018e0ce49a084ed02ee0c4c48e44ed89da24741568091011a4d0c3e6831d03364ca44dd5343811a22dc9a189bb033640629a1c091011a123c9818527140e14a44365341805203140aa815d09da250a0bbc17702e21e6a99ac4e1033200a4062815502ba13b499a533b811602347f58f23036a3aca99ac32512854cce313825b064218243e4c85f0f9121d643a8884a65f2214993c84d0b513c96045808f011a3ad47f681b51e49249e1928926a64b363c304531fa50a1c4a98cc8850e721a1a983c9771c8225c2981c091011a123c2a88526a5f302440478372a43f189c31689f89e771c1c95448b9917218a431189f89173277431089de8f37022c04686018f3622e2270cf3b005203140aa817f02f205cc0cc84e1260623da270c199018a00a40ae81551e7605fc0bc817309c204cc98186009e7700a4062815502ba05cc96f921e9d9b1b3c97c479b8f363cec0d98ecca43f0664483892d0d9e0ab409980c7018a022c19c8325243e0b8c3cd831d1aaf1f143de46018d9e0ab436087070122023c480847f064a0b8c3de87c510fe218c8c3857d0c02355a900d201116122e645c8ff2a607066c045808d1fe23ae40da8f26a5f30b8c90992f18e7a225a976c52f0a1d4b7e048808d2651487e36782ad064a487a75dc73b0941066647c8ebb03313b060da81af1d813dbe7b78882a5b7365424f52d98d821bd44468f299092218c35385aa9d7700a4062817f02a922e679481b51d751e6e0d781b11d1906664928029018a05540ae80c706720244045808d0f364b640cc88b9091e149c196855112d11e6e49280c50052057406383390176022c046879b04063b644b4832d20323be40d98f668333022c96c88b9064a06644a748b99df206c482a4199a5b2066445c84b10122022c040832b065a) (ReplayFast.packedGroup 6 0x3f82a3bc1f5221d51d63808863111a4aaaa39c6290e1551c63108d14a8df223437a546d87920652a31c6c328c551ae14b868ea8d30efc2f154678dba1c92a32c1d50405518e38186230b023f82a30cd250c523442a2fc2970cf104960f281248eb7072c3ad41838396060a9f7c0e327dd4d169a29084874707441d1433385020cca413c447104d48fe071923ea87f03d410151678c46459a9f8c28d27e14f7e0e693dea4c710cc931539d81be4e7291dc28f24753c4623e8f10a50f076c943513781be44da456c0e5115922a621588a8914b0a0c45248a380ce228a450c1671141087610e943ea843108ca10541d83c2507292ec03f24b94c060f19300a7d704449f553bd8c424ef24d1c0f1134545a62f59168a8bb0cb4436454f83b6153aa2dc29523d54ea638393a8a34b0a4c8d2545987da0fac244835f095d515e0bc91dca8ab1aac289545388920a5c06b545188a215b239dc73b2321513e44786f4a89b1bfc2f085df05320bac1dd85b72897084c11f5449a33a09daa23c7b304ed51162f7822b0c622382a21c28d04891e7e424879e8eab1d54000800f05e9510614692b4a87f0b9c121543d8426090aa1dc6bb0bc950e635e8306a86f03b405353d9841e4f62a1ac55109c950ce2fb85f117c150c68ab915d0c0a43f28b3c37522cd2ffe3198bfea85f1b5c36686d31a4550b6376858b0bbd50ae07882a6a75b4eb4342404b81ce012aa14c2150461509e2448520a84b07847e854238b2e00d291ec6c9247a1c42a10c35107ea0f528fbc21b23ed507e02485a706f534ee19f8d3b06715076220851b0ac5506e18986fe8ceb16641f086168ce719cc06a8674a833015c0515417a4ee0ea2a0ac62f0b51504e16485b8a82311fc24f54078e22465490954058e6e1bea887d10f0ae150062b985050abd4fee32985e2a7eb126435f53a5869615c49cdc8410fbd4d8635a86bd0615496e0af925aa543074425b8142a4bb06d406e809ea4b7032c05e81fca2fb16cc8b9c6b9095d44f61cb93c0a0ef41dc34150b78fc20d1281cc25b230d40b6037806b0d721acc26c4ff591564aaa736ce6d07fa36aa7f3c61304cd1cce37a873311153ed62c086230b553b3e2c585b4923307d448c4ebd8b1616e2733c51b232d381e3fe87968bcf15fc2d445e38bce1acc2f14dc3832245ca6d8c1c31fd5367e6cf8ff503663b3a6cfc1b5035e3af2696c4872059262e37593f4926f1b24388492987c6185a46fc6e527f521f61ab83d4904b072492e42dd85ba36cc6cc81b11b610b7616e8d9f0366377216ec1b5035e3672013c4e909ea209446f887d02760b740b18165004e112c0378069079a0dc449b898b23fe24a24c5c47d0946205c9504937a3fe24ba43ec2dd11be20940b18165004e112c0378069133613d41e6898106e215bc90c84a4904b0b7406580bd11be057c1028027089601bc034887d104a059c27a83cd216e0dc4a0286db08fa4e94251482580da01ac412487d85ba032c05e88df02be0814036806b1cce20967cf824d1f210b7606580bd11be057c1028027089601bc035806905ba375c6e18fe7280a13d41e690b706e211f4733806b00d237640378dd100da37142e180cb019e375c2b28d2d1a5e0b4c36d898b097a17942f388250afa1c7c43e82d51b990b7606580bd11be057c1028027089601bc0368069126e0b4c09d899b280a13d41e690391c1237d470083711fce170c16d82dd131645f46fe4937819602f446f815f040a033c0348fb51c0e3f9c2b280691c1201bc700806d1bea170c06680bd126e4fec1538df8926f47fc49b4fb591be399e8ff940691bf399c9ff88df019603341a080cf09d214042b288ef11820cb48a44e678626009c225806f00d2235427484f5079a2344467837108fa127c40b883d227a15ba4d0c03d00ee0dec3f48742826f01ac0348fb4826b04dc09a925a931724dc4c589a108fa04ec73352e788fa127a8ffc6e3061e4fe217ec34f05f945f69b085e69fcf033c06586e11fcd45d63f48378a1d324bc11b89c2a073032c05e806902be07dc1028e069fcf1b742b24fb59e2e3ed46db806b00d2372e0b08dca9f6b01ac78b80691bf50066012801902613c5e7da816502ce3c5a7dacf3902c63e527cec2390ede05226ddcdd502c236ea463c16520b5009e463815f004e033c06580bd09d215948748fb5040a3e727dac30f0196033c2b28fb5019a0d04a038fe700d601a46eb82db1cb93f9e7da806b207209347f34f9d80d601a470390391f3943a646380cb004e033c27485651f6a237c4eb90e922ea08dca0391fea2eb057c8b9c0cb017a0812874c0cb019e159403589372736268281cc15f019602f40b2820523fd3ed60af80cb017a01b403580691c523ed40b282052071436e8b990e721b616fc8745173a2fa45cc2e09174a2fb170c2e2917c918f140401388c711be230446a802711de0cb44368e75a5ce22d246fc0cd019601b4035833f0601231e16480270dfa39d4a0088ef00de01b4a0185e711be1b44463940d242d503e196886d281b0d14a05c7e1116d500646a80cb017a081489e9400918f0ca4463540783ee24ba78dc16502ce3c6aa02c1f713354fee037806d0cb6179a89ec1f51175415e191920c804f4ffc2808027061e44f4a019056a27b033406593faa0af0c3ca028069280e391c82b871f2279))) (q (ReplayFast.packedGroup 6 0xa7414c85e2abf71ecc3ec55f18c6257c2afcd2b708a957de32d93cf0d1e44d43465577aaee211a9a0d3410df5459e361870322cd4d068d09340abeb1b5436d8ca2a71321443d2917e90df4e24437550d865a18e4a8655f38766178a9d6c6230bf24eb49a055af90a221243f08871068a56bc342514d8da6120c29a914d242d57c636191b0abb3519caec855eabdf212c8b455ed8a5249d2188c3110dfd57ae3719242abd3114488755e78bf21a12a9dc6272a75579629785311925578e297853114cd578638191d52789577e3dc885090f721ec344479f8f3e094aaa3c32310e2551c9064ccf8e0a1c0c66755dd8b061b6431b95db846e172aaecd20d0892519aaebc55507ba148aaeac4410abd574e22193db07e1515622e9454aba34f5430355cf806612628b3d167110530c63138c30ab9b1a548f383ccab970d9c1db55c98d86533aae3c37526f557161b885b2ab870a6c9f055c1818615920b4c1f702d1465690991950e2556fe39c87dca89b162ca2655bd8c6a14a4a8155bb892246baadcc4490abd56de08a8158ab6b21e42b655b38d8a569aad8c6e50e4556be31a9056ab5b1244a6455ab8c5a56aa91cc3cf247156ae2f8863b2aa956a60b0856ea35320f445791a8ab4f07dcaa555a589221afaad1c6392aa93c361e78f0cab43493c3f8559fa40e143aabbd2072aed46a636985312351567629894a090f3210443c559b8646519aaccd3bb0b65565e1b892daab2b089c13d55938e021c0c694559188820faaac7c70310c5563622585290ad9562e2c59582ab131984232868cab0f0a6c11f55858e561f9c1bd55838766535aac0c5290e4955fe1fc8686aafb0ecc2f2557b83ee0d2aabcc807103547be8f79212980b18cc3138c04aaef11fc8cd55758d464b6a834c58b20d15536381954ca5db11fc97655738c4e18cc6134b4f8d9e1b2c5a75571999211fc637556f88760f7420b556d88821592ab5c6c90d9e1b2c5c655698882110ca8155678b0618dc30455658d823552ab1c0c30abd55862958cba9b1b225c6c654bda97a1072aafc28b04cd55761af83ea988b189c3198c449a4f189c6934c418c4e3102939c06324e541de83b92aaaab718b43138cdeaa83189caa055598c4e18cc6215557a81a1c4aaaad1532555554e8d5832d281948f6298923caaa30a6c33c554f8c72181c3508712aa9b1c043828ce2aa97218caa4c7d90695551e31a8684aa8b49f41e6554386da16caaa0c62d1a49349e3168d26aa7f14c491a4c418c5a18cc620553b8c5a54eaa9ec6c90d9e2e4aa9dc6311a1d2c2e3188b0aaa73120c28654b98a5e52e2a9bc32d0e2954d632f85e3051a1a3aa99c5831a1554c6376952f8b2e1afaa96c5350a5e328237bc6c10ded54ae29a8c98aa531b2c67c4c3f8d921b2c61f55278dd61afa912c78924495496244805d00b212baa91c32d236153d68f792aaa4a753d49299512aa4318c4431537ba78a213e9bd884eaa3f11fca8ec47d192952561ba9494a98f531c37a550190721fda404c80907d946a638895010ad9168e2d191a8aa3718bca8cc37525b5545e11f85e4aa2b212c3ed55138c821b44388551188e61a429f8c0f127e1543e29887109eff16ec2da839b1efd4b469688694aa1b50348d552d7a5ae1a52a85c6ed060d4b6e36292da8eeb11bc2bd416b903e1dd40b55509827605a640f877502d1541e235868caa0b07bc1a555038dba1c82a80c44b29ff18d434654d98d965362a7ec80907d553ee02a80a8a9f30fac9edc36b27b553de1138ece901303540618808a9eb160c3208606a9e71a34347828d29e303e414f54ef88e61a328b3c84b22cd53b62258694986318c43198c3090130a7ca6e4279a33a09e2206c09d113e202420654eb80aa0292a74c1f52625539e225840aa9cb0cb498954e38c4a188c61154e18c4a188c61a54df83ea4ef2a6ec43708861a4aa6dc43707d553662f686f49b2b365425254d78dd6177aa6ac365087e0faaa69c363116d53463699274a99f1c0c2c08623299b47542d554cb853a1a4aa64c6e70d7d531e446882b230953160fa81ef1501530e8c28a78a98314ac9c554bf8da614d493a54bd87e210dc20f4c9d8a6a3272a5dc1f5143152e62988c8ca96f1b246a954b583ea52ce1929482a41707d419694828643482c19054b18d9a35529cdd39b0695529e31494a68fcb217c3f2545588da035a9ded2cb24251f9631187e4a3571b5419687128e671c0c2c186cb0e653f86251881d903a213a34dc443052e4ef2306cfe10d321a6c30693d50a253f864438fe1240e51523d4d1ab0f5152be37285e8a95b0db41af85b2a77b099c01983f09e331b2c78c93bca8ff17c4a50947f116152ae1c693c0835b07740d65209a30a482442254a9908215c2a53c5f7294b218c44686faa23b162c88e41bd9f1e06f2a51c81d09454cbe2bf85eb0c524cbaa50c6d10c761c4288ec6df0bbd446e88d90430ad64472a4fc52f0a623132a4ec1f51635526e23f93bea933472c35f549789261afaa4ac47f0f52482424f54938a6a326aa48c49302a2409aa47c52f1fe91be609086f8a91b034410248ab9156484a9c8c5832721522e1948be6a9130e342dc548788da0e3c20f52a9a5522112a42c1f529073cfc8c6548188d60e341e6547f911e4aaaa3ec63b24a951ee14b8692a8f3075406b4fe18e06) (q (ReplayFast.packedGroup 6 0x2d7c497833d12a12d7e037806d00d61bb4a9686bb0615272e4e5963d137e17e4b8880cd017a01bc036806b16be24bc89889cf004e1b7c29485e5205a266c28088d5054e04ec7e1513196be24bc8a989ca96bf272cb1e89bf226218d48ff8b5f139d454eb1e89bf0bf218a489886350d9e454c7f2563dae2258f44e7858b226218d44e5806f00da1794372955513a958f62c5806f00da58f2b88d711139e272c4e185f300da01ac8ff892f21d2140427488d51f6e04ec4cd57119396270c2f991310c6a1b2c7f288930e725c3e3168684aaab17f43169554a26301b403785e3139602f406682a7138617cc037806d227e44c42e290ba96bf18a42fe915316bd5c362fd89bf2e0b0e449e056ff852e088413356f78bb6594a9f7c42527dd0cce0e583329113058444456238c46588a34dc6130d354f1631193c4adeb1c04b654bf78e022fda8b7c03322dd04d603181348a171c14285526d80c649b2305c7030c15513636f944c9113070cb4642f582ca4fbc8ec88890026000c17a4825810a2092a90c04f24453ca636195209b2b15b43c5921696d71b146ca4b5f8bf61bea5a8c6c31e512d06b8296f516825bbc5b58b5116be15242bd4b5196a22e4436696ff0df22ada5a8d6ff156e07bc2788b5116825bd42bd854516d65bdcb7f570983de5bca5a0d70916815c2e36e8721053a519ab84c4e308e62e3c5af862b09f62e443668b312e0f1c1cab2570589de2d42b81c6e50ce21c8a5a0c46916815c06afb87c0adff13f451656fd8a9a15eab7dc71f0af55be607b929cadeb5bd484b854916be15145b584830a5207ac55b834b0fb220ac287819b16615bdeb798b30a12f1c84392829d212d5bd636386dd172207ac9de4f3f9e7e1bd23c3c6610f0d5bce23f81210942483c91756f185224882b77c5450af55bb60fa856ea5af4b5c34656ebadd634943158c42add718843128c46add303440698678adcf022c048841cadcb02340488524adc7054418356e1a67a5972b6fccb919fe14ac67156dd82960c1ab6dc6b50d6e046ab6cc58f071216cab6bc16702c23722b6ac6bb0d660c12b69d25f0e85589636496248bb3176435f56d186522882b67c1e7067d54b637685e4a91b0304a46549faa5a527c66456338b2216d2ad2c6ef2b4950bea179632ad9b0acc8354f1784b60c7a6fdc6592d5a1a4a6e5c25b04e913962a084e49b6f3c5c6fd8dcb1b6d2fde383870317ed5b2e382870717a55b261c4848b095d5b1e8c98697242d5b16319862717455b0e3298618ad831a9490b54978dd6525a7c6c8630a523e32b5fc2552d055af6b2b8690ad774d14876569381225a4ab5cc32906395ade99e93c6ad6b10ec2b256b38176031c14f56b1851609a29e3c48f278d5abe9958522ad3b0354b4e56ad85160a4430c56ab8b1a3b3c32991790c315aa61458264ad4f07740ab56a580ba16cab51d6611f7d5a86b2b87cead3f0cb459d569d81860a7ab4dc74d273b010c9ce5699842a09aab4bc1dd02220552b10cc952c4232dab4ac36b09315a4e1af8034ad2308dc634568f8016210ab46c0ff02855a2e1b583e8ad130c1c18181e302ad5a1eb3995bbacba56ea927c123249e2032b42c6b90a494f5605f93d4ad0718d430c5625a85e5892b40c30302fe0c2a0a7c14f24624044b3fc299048155b6ab68524acfb12dc412567b97fa0c945cc567981aa0cfaa52c6c1294959de1948346aceb16347d3861d042a596ab39c2b3278d59c61ef8416a5134a24180566fab221492a8ec4712a3a318aa6ed4dd07d959b6376933d0d7d59aeb2c86beacd318cc13d52f5850a4bd242cc8590c1104960928194accf0ca45db5665860e598e08a86beacc3030405f833eacbf34a412d8bfcacbb1bbca4b565b8c3a19641325659856a0adc01a56558d8255ac6aa533d8572595202bc0572679133e26784c50d7d595e06080c30cf91cce3608732acab0aec01a50b98cfa1a42722d0b9049a3912b29c29b0481465636491948e231c4438b86d106522fbaa03c6c9280d5946351849ea93f14c464a4c4fa93e313ab27cbf50c822fbab26c6ef09260aec35f564b8e261c448d58329165614bc59452318dde48c2b24c6bd06052c9e194832d164d591e5e8918716dd59168d58b58ac870ca418d4c5d864a2922627cc4f0a6a3172af1d5e314ee14d453453fd94fe14ac53a4e3da15e4ff471e475580ce1d52b20c32d06522cd20a9c153204d58fe3df88b0821b043408786beac1f1b24b07563d8dbe1792b1dc1d9067d58e6857824d1c7958de2fa89c297f72e5c1928bfaac6b0ca4a3e56338d9632cab18c49507d558be14582a28b8f0a4415143db8836171c1ed879cac5b11fcacf562b8dd61782b14c6c90d9a32f2b13c6c90d9e2e5ab12c6d11961588e2c08606ac430f4c609561f88fe11f4649561d851e0d02b0dc6ed0bc158661968344a94f1b0ca5356178a924f3ab0ac22b2759567eacf8886ac271b4c9538710ac23577c13d560f8da61b545b1560da8161c4aa69c32d29a646aa9eac0c30acd11c623f848318b1117e238845f01ad466e9ea919aac171b04a5856098dd61afca11c59528454c8e1c59322aa6354c401a5607870a12bab02c6d302765174953d2a70979580e07292f4a353205c8d448ab8d9222aaa5bc715296e22c29d1d3a31115580602e9394abff057c18a55fd8682) (ReplayFast.packedGroup 6 0x5e4e376830aaf1f164c30c55db8db2576abc3c6552bbf1a34bbb868eaad35c94a21868ea68355a453bd4ad07d5235e2c987fb8cca18621aec1e70abd094646b8a8706ba2a041288665150a17e4bc74687864a16ba128c25111ae2a1c1ae8a810bf21a1c372822b147a1fec5428dcb2bbe3ed23fdc5930c325cec2f045af8e0e46c2128c35d150208ac46b8a8706ba2a042fc8a770d0e0c3c544934111ae2a1c1ae8a810bf21a1c37285bd0e1a2a142c986650b5e214442687a511260944bc382330d9a17a41d98a688b5f17e42d785ab0d421bd444987a30e72094c12886850d12038c971828708521d043fd8650af23149c0c384d8af1f28f4115825b1f6a577c8c04a7794ee4ffc544578d84563ed2bc5c33702ad533e1b5851707e129dea678a852f16289c53b8a3caec7043401a4a778e0e164c37282b30d7e1994184868706ba2a0436187230e420cdc29497810a2e29dc2af93c914265d8c52d578ba99e2a1433285930c320d7454088d7150e17dc36782550dea22343e291871479533e1ae8a8111ae2a1c2fb86c30456533abc4c22b0b55509629294250a3d3f6e1a286351fb551be4d9946eae0318d4341557d8cca177aa26c0530151235e03788d72e011a1e1ae863115010d76a558687151201bc46b9701150e17f4526862b289a0c541508d7d266a1b341ae8a68a89b1a1c544806f11ae5c0454385fd0542447a343c06f11ae5c045438a4d0c56162c27487a109ea29a431a866514b611f454287030d0e1b1496d888506e2100c3da95950b6d1a1e3438871102e127c1b893c08f435134906435d951201bc46b9701150e17f42c586e51d9e089c1ae86350cca2a14310868510e61e8412882332af90d76767858b0b660174b15942d04760d74b70d6e100695e1e46b806f1fca5c0454356f188925bc2bc2c6e70ab61c92bc1c3310d9e17d44e192f125555e06224844106115dfe37286650bc1270e11b89c29c8f391c85d824921115df6277839eaef7018403180671ba15de607180e120995ddea81913524195dd62978936a9030e34a4091e70b7547c6366852b23e14a9e23e86d30e2a14c495357738c6649727b4c0551ed15dae19882ad06355d963678fe4ad87164cb614eb9aed65d9475c57718216043c290576f88de105abb6c65306115dae0da8eb8aed306d40d78eb2ac931ad4b2457678ce619dc2248724aa9f0a5c13351718e0618848b8885f0c0e553c34c9284a2e322cc44286970e25438e36c823712dd420e8c38325254912fe88f9083049642ba171c7bf10460b8c35784bea1b3502c9da4f3d8d8a218a799cf3321b216fc8714f338b8617048b84f2b9e563a42791cf231d09282633c8a090cf53cae79e81b11e553c8e79181b11e653ae676581af1d715d960d98ff0aebf5d84baf5763833658b2bb0c5f50bf617f4684575faebe34542f98d0aaebf17bc2fc8d1ea72f4e5c06b575d853a19e2badc24504820bc491b57598206050ababc103033d5d561108264aea7110428d93e4aea314247284e699cd21424732574f88824f92ba6c22123f13e2e0e28f8aae970d5c21583aaae9304540ae555d886e5572ba3c2ad06395d160f081a6adaf07940ad4f159e2a5b5c6da5743810e021475a574194ae304c09d8b44ae7f100c92e941f0fdb1fb43a9573d95fe07dc50b573b84360a4c11f5739ac7a091408a80d102a95cde36f86e1048a03440ad56a782225a9ab9ac0ef04095cce21f8365076d5036a06947cae6307dc0fa8a10960f5cc458381ef15155cc60fb81f5143d5cbe25285250a4216dc1af9590ae5b10d4328572b87c61492b94c5450a4105c60b8972782120562b92c29b04895c8e0f1815aae43108c22b52d98d864b64350869f29995c7e26183ccae3b1b24b8dc7012ac9129635c85210a4a0db4ac8416b82d61292b8cc6e70e421544b8bc44107d15c565ea833116e55c4e2c985e0ab370f9c28f54758d8251d26b6c2ad1ada0c943c1928f0639053e186814ea0cb1044832557990c64e2c3ec85292b360d1a435c86b2af24b9ab88c509200548062e285c1229d21b636a920110d95c3668896d38c5e310a134c2970c2609a2b1ed237048558de01c8101035e03840cf96d300ed56061fa941ea8bf10ac1ab83a8a72704040e0819e844709a413282230c2d454e0e89392a263184ca2f4f1582ce059478a50e98b1a1862816c6550d1d3f2e32a86189f870c8cac04f138e8e01da6e1c6d324021c52242c0ff090a12f2463cfcb118e39424eac3cf0c2d273e30983ea9397066c9624105820a03fc25049c3855a0b8225dc47d0975266e477853111a125161c885b2925f24ac298894491ab058c0b08e08867b01b403586bb0d660c1a037c33d139e47fc4e5833d139e13a44cd80270a52032c037806b00d224bc4e186ff2836370c46a813b1e2643a49e795fd13aa0cb47eb824d1b993c4e036806b00d237147db8f91049e059c7d082cd1e25270e497833d139e13a44cd8027019a032c037806d00d61b7436f89d5068243a419690cf096e3ec24dfcebb0de9262e25b82f492df0ab419282e0867b0cf44e186cb2c6e51bc4e5833d2c6e1b0406680bd053e4d944b78d7d1131261609d8fb6867b272c19e85fb2e1a237c4df898513aa262c2c585b313360dc45afc9ed111a254640b92e6867b01bc03685e311be18d44ea88770646))))) (q (q (q (ReplayFast.packedGroup 6 0x377c0478e1b0e1a019c06480c50102040c0e4853f1c521c7c7108281062e050c258875b0abe14140d1878124ca200c05c83d901be17fc70e82e91c4d1d6e2b985751c4e37d406f81b10eb5050e0478e1b011a377c71082810392040c0488e250856022c6d08067018a02ec040945f0fea49dc8ec927b028603740af81fd1be914fe0468ddf039202447128357085612dc284853f282e20d212ec091011e187204dc177018e00ac12380c9011e17fc33e809b04ba12e42e1893b13ee0cc44ad44b99c361814716425d9c66181472f409b818e00ac12380911cb2374c7128f3305b624ea04ac0c7018a379404a809b0dda0d0a04dc09b1b7a097409980951bca16f46e880c7018a024425c8a090bbe1ae42c984d906860b4c6ce8dad1cde12dc4d385f9133d36b60458081011a36b43028daf1cf2025c6f84dad811e0234be58de09b3b27742fc89f8941337946ce84b9813636f412e8133012a0c8c6f28dd1018e03146e086b909b20d0c92185930b7a02440458081011e023450389bb13f626ac25c84b71cde36b46f78e3908560d5c30283d3039239e44be85d3268638a44e9827f141236526e0c5e5012a3794be286ff1bca026c6de8a0713765f044e9852f1ca1026e048808d0a46379404d8091011a149435a86b90bbe5f046cec0c9018e0244047913284bb37942de8dd101920314048808b005a006c12e8d9d1b36374c6de850509c24b7c2b2825f1b9e4e041cf425f86ae10ac1fe825e9b7b379406480c50ac6138c2b34d9d812a37942648d9c9b4b06c40fc4d9d819203140488029011a05742b382f92d0a54b212ec0951bca0244047808d04ba378471b8dc71c7214246de425d84ba379404a80c51b3a57f404882ed1c9d36766f280951b7a374406280291b3a0f4c6d2815d0dda0bb417c952d0b261bfc4fd4da59b4a36f606295fd0122023437682ed05f254b435c85270dfe26ea6d2c357085616f406380c5011a12c46d283ae9b3b37441ab842b012a37942de80c7018a02346ce83ab1b4b1fdc398834305a60be49ec8ddf0a1238a26cec3570856097a12ec5bd1ba202440468dc11bae374c284843106ae097412fc3d511461ffa12ecdd70122374c0468dc10a12097473489ba84bb02446e9808b1b3600b400d83f307fa373c27a839e812b37942de8dd100ce02440458081011e02346fe8e6502ee097409a853704be37046cd8dc71bae374c284828108620d5c5048dd5012a0f541fe83c51b9d02561408509062e200440192650ebe02540d04a0980ce037c93c48a3a4ee0eaa12fce6513ae05dc12e85bd0116023c046825f1b5a37bc71c831711461fc492f826d2226385c0d982cd1b79228e048974b1cdd097e36f85bd0122023c0468431096e097c6f58e37062e0eb404680911bd6023c71b808b1b521fc492f826d22264b84709425f8b7a022c04688a30fe2497c504825f1b3a0c5c08193de9413228c3fa883723b212dc21881cf011e02346f081030a124f7498483310a7d097e2de88a324ee10c40e780670192031c040808d0502025c93d80df1bc637b49cc85e30d16282212ec5bd0122022c040808f011a369472c8de71c6604d46e680971cb904d627d809b81220324062808d2655025e0e4810306ae10ac25b85090746228c94587f10fea497c3fe91d927be067c1ea814304ba097c04b809b0269399636f92429bfb37945038e652ea2278c2fc8a012f82274c4b280c501760c34476820503ee0ca46fe57519bca281c06480c7018a008c05d8943272e178c735c6352aa539966f28a0712ca0ca47254de59bca1f0406380bb1c624ffc189830f054e395449a8957064a38fa72ac0c5005205542fc893f11d2257c19284e91b9a04ec4d34e319cd6278a6f2ce231cca4ffc4fd8091011e38c47278de50c0a39526f2ce650122393c0468de527fe1c7c734975113753996be48e64a613023c0468de11b8e38e4451930927bd5f2e08183a31c715f26187957caf8f27e412d895eaafb031c06283389ccb278c73292678cb639ae2fc8a009cd3024404685229ccb031c01592670bc5388e37285932af937466e88e23011a37a40478e351cd25f1c3728e650e3e39aabe3c08d1bd2023c71a89652f7a395e18b8e569cd739ac72b57c5818e03141758342af7b031c062833e9cd302346f480911cd139ae18b89649ccb023c71a80911cca39ac2ef86050b2627ea711c6df0dfe0c3c063802b047e388c00d824b046238426e8cdd12f8617bcbde80c7005609047118237061e24d2be1c5ef13c55f06016801b08e64d0cbbe83ccaf7f123c2934e698a4639a44dd57bda7fe1bfc06480c700564e84371867d048e5eee73585c11c4537464f980c5005213a42808157134a238c7268dd102761bf4921893aaf7311ac1c6841f0b764a0c9b254818b16163c28084e926ca0edca405173872e45cc7ea552f8dca54babdbc031092a5d1629297450a3d5ed604780911c815ece2a8936cac1b0ca4b069676af630dd49e2538f88864e3abd7ca8908a2295a8d0d1a122d15eb607f81d102855eae28d91c6828b03fc0a257a984a22a0a986d30d28bd5e9e95994d88fcf1fbc3f357a5884a46eca2f57a3839e5a32bd0c0e325c55e7e194889cabc3188caf0579d8d9e3cfabcdc55922155e662f88a90ae2b5c546795797ade21a32bcac4770d294ff6af193fd1515) (q (ReplayFast.packedGroup 6 0xf0c36f86ff2d66031c015830f047e0314280802902ae13d40648091011a26342b28523129a39124c6c01b018a02ec102830f018e0ce401481310f825acc063802b061e08fc062833927820b244d3875b1ca925364d793fd13322534482899d2e625bcc4c1492584da3d1a42cc4fb10b224949a1897d011e5b0c4fd862512ca096c4c689bb07a624f44b280c7018a02440478a07067e0ca4881498d812202342708f3509ca148c4cb8a07135614a4362832929a124f632d94ee924b031c0628925067e3cd44dd896510b244bc4fd80c70176023c04682a504b640340cd891c924b216489789fb140225944928f35137624f41e9897d295617e44f1493d818e02ec048808f054a096c878492593f6280406480c7011e281c33c83291319216601180c9005a138c1db461f8122023c30f47358d6e1aec2ef46e19b96096c42c87b08a6f18a431089e32f6a27ea278c62d2361137e12d9082813744cc30d4095a0aa05947e24023812a026caf5802289733cdc76481b31fdd04d69a88f20812f3b0c7f481b31e61008e04b8023018a032405d80c7272e093409a833928ce0c4c26f8029003604c425c44df8192031427084f109be157a25cc0c5017607f4045808d127a031c062833902ee23e447b88bf064a3ec40b18f52826b04d4048808d0a46008c06280c90176031c9cb824d0dc20d04048808f011a12e480090a7214614244a78325125912e601180c5019202ec0639397049a1b840bb808d068214dc03080910116020425c9009200e3acc7c49005085a036c25b82810e6a517a25cc177018e03141a0824d0046032405d9397012212e48688fb1219e142425b84e913311b8606380c50682023c04690a921aa12e480540978046031406480bb018e4e5c048808b010200a4047808d27fe275c37f86e1274224940ae85670cfa093485090c71f5e430c77090032182432c2df80968eb7093412790708137259448e809b13f6025412780c70176023c046829f04b641f4875900d059a4d2238dc7070a7f07d4aa5409b811e5ed44f185ef0bf227ccb618a00812b0324063808f00560254bda809b0eb60904af589fb13e6259429f89a50566247412d8d3913b60c04183871b0cf934e605d801b00fe4a7c792453f812a026c3ad95eb13e65ed44b289fb0056031c120808f04b614fa69ac96904b627f2698c38d2dcd26de4a7825b136d34be12d894f07a625224edc9db0b8216fc85249dba21a170c85649a58176022c00d808d23820d6c48e81430b8624f699d8f23035e24ee0d98ec48eb7025404d96b30eb65ed404795eb13f6259412d8e2e8eb75ed43ad94ab13f625f4b5989650122022c047825b1dd243c41fe83f921de0f1c879409bad66026a29fce350b86386a285d3ab1401050e6cf8f2a813755f404a97b5011e050c04d894313f62594192825b1c65026e04a8143018e00ac04d850b0dba14fc2c595168a7f519c0bb920d2f6a0324063802b048e19dc34a88f92f6a24ec2b9844b0a9e14fc4ae893d03ea254a49ec091011e380c3018df692771c0c6978d351a720b6c49e453f92a651dc0fa8d308a1702540a197b50192031c285867d0a7e1a3c49d453f818e0254bda80c90cfa00ac123853f2f7524ee06380c90cfa27bc4fb893b13d618e41968e5e8a17031c4d2409b812a050c063850b13b6269404a97b5013614fc4f549db811e023471a8e571bd114fe2e1853e934b162c36f85e528963b3a285d7b50192031c062802301761b74906939727e619dc34a850b0d7215de1e285b28a17483406480c72f6a1b7401180c501764e5c9f9867728ce1a542b980c50122023427485252bb1050e4d2814284bf022c04796ba8287250c4b283251286008c06280c90176031c9cb97b513f6023c0a189f3046e096c85141438176006c9308023018a032406393970b16178c2f286350dca06244ed4095812a050c4d289e30bde27cc36189430192031c062802301760244045808f011a4e5c2f185f90c6a280432d96c3140e27ec36a86230b020d0c0bb896513b659048d582ad06b622bc2bb9143217a406477c88490496142c12f85ac94131adca1d49db9286281c36a80c7018a0d0c0bb89652c1a07ac0cc891c934f24d4486819912ad269605d801b0a024982492c091011a1ad42924143812a050c3adc6e30176006c18892608287278c04785ef0bf227cc50096c313f6278c047896502865acc115825b20f9050e00d802b046102563ad8143012a24943c097c2924b27cc3c0c30f27fd1d6e0a180950eb657ac4f9475b812a37442e185ef018e031401589e712ae0cfc19482411c41050e04a8dd1028614fc2e1875b0f0227ac06380c50686026a3c0c091011e186a3adc9f71cd624ea29fc0c70056091c062808f011a386c6ef83431c4212e618b8925065a25a20a1c0c70056091c048808f0e1a050c29f8e1b1c4a12e4716842b06ae16fc14186511146219229fc70d018a0244014808f0b8627cc49d853f0962057428088e30276371c6e98ddb04fe10ac1ab86050ca254044fa453f8b861d6a0a1c1430b86276c4f9853f0eb713a44d2453f8b8624ec0628091011600a4258815d0a02238c09d8d9b1ba610ac1ab83ab24ee203c2fc89ef1b924be41748dd501be0fe422b4143818e00ac123814302ee37120a1c0c70056091c0488e2506ae10ac0458da1011a) (ReplayFast.packedGroup 6 0xf449d480230d82221c9478409011e142c4db9187104a24b23cdc563260e0f449d480230d82220c447879b1202463447d88f68f370f442b193072752008c3608887251e1024047879b138e254c12d91871266209618690ea8f37158c1e89307004607d49d494ed0d82443a285d7b511c50f462b18023134a008c360850b2f6a180c2fe879a8133096c048808b0102023c0468099124e43b204cc25b21e240347dc8ee921da0f440e4810301320c9c192926c8f37257c49f89f90c870ab41928f3a8c075ed4204808b011e0c34488897b122e5f1c04e8eea8a17234c4b886430e0e216445c80230d82218c41e86030a16024404685230a4a14a423d856d25b611441ba89de8c07216445c80230d8202440468f350c06148c36483292bd9158e048808b011a27244d3852508f6148c2948d3111a626643cd850b8a16008a29bc7070e062572285c9cd0bee2702204c50b081220b401188250a6e158c4dc85f11d9e26d2412c4092f6a20b4412894a929b008c2fe895e8a17209428584092f6a20b44a5c0230bfa2372285c82d0a16245c488c5fd0045158e204882d059a158a285c4092f6a20b40118029003604c44d785fd2f8e25b44bd4409881220b42858022921311fc482c1210941237648b97c71e49234e01189930bee2622466c0230122023c1b996c30c3627dc31a86c911a61c4a416c8cd00464ea44a68905122220b42fd88dd2f6a096c472482d9222008c41284e10d8207bc48485fb0bea26244c7834b295620b2484c53709c21bcc06380c5011602340908f1f062e1804484833e9223209429b84e1018e02ec4a588cb024207bc14f8f3692133cd49818502920b008c46688bf11f2244447b82ad064a3b34a41813b03ee24142718908929b008c41288cd0a6e3c9447c891111ee24568c69205230d2446270890111f70acc9d480230bf617d4486891120d24f04a55847b06e24c1c96d48cd93922334471894d120e23e448688fb122a096c1e99462929b253420489b112ae27744bbc25b12d9238e04796c310b1234e01188d30bda0ca44ab48d38652256a466c8e32f6a27244128091011e234c46688bf11f223ec48a825b07a64104277898c919b2094048808b119a25dc04e8991119625741e981ef1da12646412808b011a066c12d8eaf03de23924bbc94904b625da466c08f011a25b44a488cd033607bc7f6496d8122022c047808d013a3bbc75a83d303362572469c08b011e234c483896d013a26dc0f78ec691c75ed44128029003604c44718907136e3c92471c8251392006c01481310176024404788e3117e23e447d891507a6096c7ad904102ce498471b48e3904a022c0468f2513a6238c697899112ee2574090809d033639fa500c46b1a712726048808b08d6106a4e3c023011e2724bda96c3138217b44e348e38046023c46988cd07a62394bda88e293a70244045808d2662274c7fb81b51d7d238e46e96c30bda238a4fbc02313ee17b44f349d38122022c04693311e5922e689788b8935f0e5cb734971804625ec2fb8970934f008c4d2c5fd137126763828707129d253601185fb12e121669a58022905b1f649838862904b031405d81fc8c87008c4ab85f712bd180e0118a030bee279a2b1d7b50176031c1518023011e17f4be390ea8a4f1024285c5fd13bd10262fd8023804621644a684090a16149c4dd453789c200a400d81308a4f1384048808d0a06130c26385268a17253448e8505129a1024476885913a6032406280bb011a07c40ff850b13f6269c50385630a5e26747fd450b929a1024476885913a607c406280bb03fe023c046899d1fda102e12d8964881313dc4a68859004602440468603134e1024205850b129a265c29b8643129a008c69c83b313c617bc4f946438a6e253401180c9005a0edc69c93cf1c6114de4a689a713f61c0c42c89d30d8a112c2358643140226ac29b852b25dd190e37389a70046032406383b308d619dc390440b93f6032401689a512fa274c06480bb012202349e78a0108f21144205850b8a4626ea205c09107a645dc1d9852b135510264a68603134e27ec4cb815f004603240168529135e0edc4f9930309aa160c4dd847f1b3a142c4be83d30c4a366c28685c10c6e190c322882d1402201c064802d076e12c4048808d0d1a1a3c22583c107721024205837513c616ec96390091c4a3ecc06d88248a1725344cb8603135e008c064802d076e4c0c4dd847f1b3a541c2854d9d929a008c064802d076e4c0c4dd89a713f627cc2c18529018e18d433b8d9b12fa11ac69c97c29b370f4c31295d10a1934e6048808b071a10624d7c529129a180c4d389fb132e21644e98023135e366c32d8a010a6e1c0c3628d389b3714a438189d30d8a276c50085371a7352ac9c6897c93b74f041dc868c935f253430189a713f61c0c4cb802313c6188c4d785f914020ecc4d5847d25b60dd4a83897c935f180c4a69266934f2534bda92f913c628042f589f30cca187a301c0230c060324016825d0b26269627583b68c07253442c860301920314048808d2d5d180e4fd89d3140e032406289bb0ac6265c29787010d8a0244046891d134a25940cd90250c0658b24d2c91d011e0234809899d833625924ccc0910116106cb73844b06e241e24a6c023019200b44a684e9076d26360fb8908929b008c42c83b30776))) (q (ReplayFast.packedGroup 6 0x3a2c3ea82ef2895087606889c905a621946cc8283043a059474d8e810faa07540ed8213252e437c74b96f70b7a3a448a984b708621dcc3fc83ac939302fc068823f003e084c4e4815f24c21f546cc49c981a208fc00f80bf13920a0a432cdd11d110a0e74c8d9901a2093c7418e8b1d12512c17782eb1cfa0a0c9018e808fab36f474144c38ee61fe4327421d9d323a2c0af863501a20934742821d1cfa0bbc11f82451b9e087c26694d6854f0efc74a421d82ca3a040ed8e97086a3a2c03184c301c63a5474c821d054e219493b864f077e3a42327c4b70759130e0ec8e8d0512076c74b843503aa39fc04281bf0ebe1f5474c82a783b23a3414481db1d2e1c3c21a80bf01a20874327867f054e3a2210ec0d301a216f42df8241043a5d6c748821f098627722b0c00f1d0e0ebc2de92d2850736640708e8d037e034406580c505063a6c744824f1d063a2c109944b258e379417882e705a616f42e98e910d7e378474b81e11cfe437c96e92570ee6476474787f90e8e27f403b8497000e22041d58e9508561582141ce891b3203846eb8e7f03c23a5c21a82831d1a06fc06880cb018a01841278e831d16084ca258de1258e0b4c17882e71d22175435f811913fa3a3c97192572d1e1d026f2c0d10bb64a5a6f0c0e1037e02fc06884b708621d5417a82891d2a3a6c77d8e889baf0a0c6cc8dd71d2210cc6f08de49baf36646f08103050636646f284291d2a375c0df80d11b32512c169925707723a3a6f2c103010a06fc0688758850736641418e871d1245e46eb4de385a608fa6f0c2131bad377e74a80f91d1127264e492609bb7111c1db4dd7849e3a0a6eac2891d123a6c07c843d25fd374e0af8141038606447404dd181e223e26e7c23f005e05624d1c0f51e1d0f06211835107ad09a674583c11d223a6498a8e8304d20f2c74a43c1831a3a2c8e0801f07825bdc744868d134506367428e991d1206348f3824b1d0537361468e888023073c03182db001a49ec9488799002208e2006c00b001a3e726e4c27d051a0a3c7428e8d041e0b6c6e3c2390ede4f726e2c0c3017e030405d8dbd1b8336646ce8e889b7b093c74c4daf8226598a6d6c427236d368e74592691d05367e2e18e989b3b01a407880d69a73069c73f4d35810e0a0493d4d2f82fe3a2a62ec43d0e3e15cc2b24bcd849a3a62501ce8b05de3a124fec361210127e674582ef1cf927de0f2815693df063c99b4269849e366474483c91d1e063c8f38e83009227bc03480232de23a5c1a7842500ce36e40ea81d71cfe39f40428103096e0ea43f887e90e5a56041068e9304d23a1a4f7c18f01de112c74491e71d06092c742828d0d1a0a9a0c6c18d1d15279e30991f693bf0bbc74549dd8d7a1ad42de85bf2b963a424edc441299d274e0a68304939b0bac74549c983263a2a207c40f2ab9271e28d91e493834b4c74349b99d32092c74191df1d1526de0bd8e8a936b035c3c3910b08761a4a4bac70312e926c6051841e934b269454a49a7949e2b4c60b8c032e122e7a4d2cb1118f22fa4b798cd4933f3ae4793499997e20c945c64993970e0c945f444cb865a0ca459643d1865a0f42261c4cb09861afa4c8cc5d131f5b44519498dac8259ea4c4d18d170d07a610081ab03d125ee7d1826d1d4525d63828707179925c68b28f7892db25b47be83fd1d2925b620183f51d25051e0b2814692d300cc10f85b5073d257e1a789f492bb111cb7b85db00660eda4adc54b2215255e02e839e929f0fd4b90494d896e32924a5d2b708ad252636f893f8ca65c4a49ac013075124ce496909121920924729492d925a09341258e0e925b41cc1278e1e924f510cb9d96c292433bdc6d1824d1dbd245eb1c911e92230f2c3ad490d9202241e814824d1be52406127824b1be923ee194832d165523e6146829e91730b243adce4711721d6c70648f78c6246c2471cb57064a2ee2469cbc5064a2d9245cce47049e092c70e4825ad5a201e32c868e86231b8c188450b83ee4e6c2b7440988fa46a424f43d186522cba04cd2f90caa5e1ca81868d0a5215cc0134023904a22e44ad8099081222e401183d1100e4d4c2858968917302ec063829f0046026420488252f6a0f4436088b913d62804403930713fa233619485ae91731c14048808f0c4e096c38590f10f720f4c6e594f710b328044ba450b8e0a142a412c5f50045201e2c5865b0dca276c2ef4603890e549a204c0230bf610222b1c6c12361149e3f092bc881302641e8840900461b04047895710b25b0c4ee85630a4e24d44ab82ad1e75149e04796c313ba255c048808d061a0acc486819b0a4e406c807865b0c0a407a293c957018e031419f89e71f920ca48a6899e8133008c293860307e60262301c91112f652ac301479b871a16ea301c0230bfa17d44f740998812057c06380c50176180c152833902ee1e6c04c894c8f375ed401185fd13f10f461e884e1004617ec2fa89b12e0a26d22b1c85900460c8c19487c10bf6279a1e8c0bb018e0a7c2b1930700460244046879b07a2241c47c8f351242148c194935a8a171b24ab243d187a21e6c2b193072752008c3608091011a218c44288af100e20942858f350a4614a445c809d119a34d444e8937065218d49d394e70d212336045808f1dd122e64a4979f12fd20b61868fdc904b5ed4466450b929e) (q (ReplayFast.packedGroup 6 0xa9e1e18dce841702c473e8063001603f401883a5051a0a3c1458e851d1a3a1c0e78087041649ec3ea82a6886b1dbc9ec43a5816239f400580fd004a00a40c680d71b3a036407a8d991d0205940e1814124da47640008f12828f051c74d85db04810bfe0178de2841749c43cc814927064f62058c0b11d120a3474289b91b9d07ce21a8e84816302c47468e8b074a3a22058c2ff1d0a01940888e7f010a002c07e802f039602c40bd820b24ca130c21084470892110c3af8e911d2e3a4c401850927be0d5c18b81f307b1130e17f8e85005210d674c8261831a09346e0420b816205ec0888e7f03960bfc7428065010a0454089800b004a00a40c680b90842035c1058e9704c210942118e911d261354283973284c302c40888e7f0396021400582ff1d0a01940bd80b9005200940c6842101ae082c74b8e9526223a22105c4271bbd05ee0128029031a03643ea80d7087a3a52058c1111cfe072c17f8e85001603f40128029005e063474d817b01b21f5406b8e95087210ec21b8e911d2e3a4c2e2870f0a1202c443388012e5a22a40f9c5ff04ce3a1a058c7d51d2a10ec74b84371d2614240589265106e067c29d856903e6515c740417b9d36044473f81cb05fe3a1403280850016130c21a927b24ee05ec25884cd24c63a420bdc1111cfe021400581cb05fe3a1403284350eba20e40bd8e970416170474c420b8e1e002cb9685ff04c105ee21a80310f4e3a4474582ff1d0a171403281111cfe021400581cb24f61d1493b820b2dae057c0bd88a71b31082e17f8e850b8a01940888e7f010a002c0e5875d0e620b4c9ec82391d0e082c74191791d1110d60898111086a10cc2178e971d223a4c8f4973289873a6c17f8e8500ca04440128029031a177437586e504c2130c210843508523a5c74a91990ac9130e2ff85bd1d3639fc0e5808500161d7405c883924ca19443878e972f02072c07e818d0ace141419481a284c3044473f81cb05fe3a140328085001603f4018802f04ce3a1c1078317098609843028e930baa02e493281a31d121414b4e83f08bbb3a6c0888e7f03960c8c17f8e8500ca021408a8113001603f4018801d005e1afc2c9858b04ce3a1c1078317098609843028e930baa02e493281a304621414741879d04563a5c394870f17d11756018802500520634210842907d6515474a44c3810a002c07e87ad250249943ab81a3086610bc2828e9123ca3a4a17fc9df05fd0d0e2ea85dd0d7d002e13e802f1b5a08fc6e28e9b06863a440058dad016e03f40c682d3057637ac2de85d30cca199c2ec965d022a125c73e85671d2e130c8a94deb9b5a09f46e3c02f048137166d6827d005e08fc1448dc51d190d0e6d683430c9e0aec0058dad00620a241408e9b1d0e176c308965d1bb537164e68dac868736b413e82ff805e08fa005cdad04fa00bc11f8dad00163a6c144864e801736b413e80fd005e3714223844908863a4474b8e930686091c169800b1cfa12dc8a991db28bd002e0178dad04fa0d0c123811505fe0be474696ff00150d0e6e2866f0b7a110c74984491d2e111c7488dad04fa03f4017818d04ce3a1c1408e8d06864c0416983a31cf937166d6827d004a00a4017818d01ae099c74382811d1a368e6e28da28bb3174c2ec4dad9d0a0a14746827f1d0e00bc8fc49c18e421acc30b4891838e36b2143c287096e17146e34147885210cc2178e951d223a4c048889080170a047434003839e018c3ea81650006001c3a087450fde1da40a381410962002c0098deb1d3625747488425110234d42de89c0800f1f5403b4003839e018c3ea8001000e000c01d81411d061dcc93892c70ff216f44408e910bb63a6c6f5c429051249ea6f4ce911bd216fc74c4de99d220d3c21283ab24ee203c45686811d31228e7478e91069e109403380910faa06342208de91d3637ac7408ded00d203c46ce92ff260a0a3c7428e871d1a17140e288a31a6937b622583cc9bd73a442128e8f0faa063413480f51b324bfc2ba8e850b8a0bf40af82049bd31104225818d0522379e6ce83cc9bcb111c0c682911b3a37860118e989ba30a4494e4dbd8e624f625e6c3c31d211f5607180e50fa906360c68e911b7a0f0c6cc421d979a3a120c6c21d1d0a06346e7cbcd1b31229e03b8007075506366e78e95084a063473e81dd1cfe02140df821d1d0a01940eb8e8101ca078c746828524f649dc6e8418d9b9e3a54212821d1d0a01940df818d1d02039445384b71d2e079c0f08e8d1cfe437c14282db010a49ec936927702ca375e6cc8dd187923a649b98e8e914f373c74a818d1d020394212821d1d0a01940df88a71d1a077c73f80851ba24ba46e88dcf1d2a063474088a71d1a079c74b856b084a039417a8d99043a3a140df80d3050e09fc74d8e8707920eb474787f524ee20dc407853d08aa1164386896d0cfe44c26e8c21d1b3e3a12453cdcf1d2a0634740842501ca087474282851b3e00420c6cdcf1d2a109410e8e85031a07540ed81d91b3239fc74b8e8d01c612dc4534dcf9b7a0f2c6cc4dbd9d3208744eec24d1d0927262c986130bc126de7f38e928fab3a041348d988c9f273474642838862193a10ec0bf01a2087473e87d50506272411f801f136e49824e4c21d13f11f5610e8e7d017e03440af87d51b32498400f89df047d1f5610e8e7d01a2) (ReplayFast.packedGroup 6 0x11049308e9302be02243f940118002003474b80251d1200a4b4e9220800300540008e85028e3a440588e7d001604e40558e9b0b8a00441d28e8c8273035400a80011d0a003474b81471d2202c473e80fd015a1f5474a8e8904160a4414581491d363a1c3b885c51b7902ae00a80011d0a02c473e800b01fa0a7414b8e8d1d0e073c16d930e802b0004742800d1d2e051c748818d096200543ea800f1d2a3a2406a857304160a44145855f1d363a1c2e293d91c0e02aa00ac1471d2202c473e84b100023a140068e97041e39fc07e8025005200540e181cf027e3a0474682690aea0bec6cc82a71d363a4c2e283570272113474a88811d121fd491091d923ba374c74541398aea0304a324015846a3a341d2801505a608d426a8e8c802b051c74884b100023a1409c81bb1d360a1c6cf8014846b051c74880b11cfa12c40008e8500c6002c07e82db027206ec74d828724f61d5c9369277002a0e9c0008e85028e3a440588e7d00c603f411a872d00e6375a00ac0b11cfa002c031927b0f3249dc0008e85028e005474841bb8272000474281471d2202c473e80630016171411c81471d22000474285c50c6a003474b820f1cfe00c40128029031a021c04481bb1d0e3a4c220851b07e2035c9ea8615295d04e674480011d0a051c74880b11cfa018c005829105163a6c74385c5010e49449ec40019b9a0002055c20f1cfe051c74885050a3622a474940018002051c74880b11cfa03f40178dc70b7a0eb43fa91d9047e0b4c9eb864e800302ac0068e97041e39fc0a38e91016239f4005802f0962000409c88651b3205947408575054e3a4c149923e800300044328d98800302c473e84b10156003474b800f001603f401780010eb2073c746802f06650bee224871f250d0a9e22097aa8003003474b820f1cfe00c40c6808900023a4c03b84410a360fa43a4855f07e6204c0bdc56908a902ae0068e97001e083c73f80b11cfa002c07e8025005200bc0c68e95089a10ec74080d7038603cc6cc8165015612c42b9855f0a363a4c04487588157051c748800b0ea9003e0128029031a03643ea80d708763a52006c02f001a3a1405582991bc6003474280ab053202c473e81d1028e3a4425b820f1cfe046408b800b01fa00bc8a987730ff205ec94880870112003c7438e93075e16f48fb82470c2a0bec35f417b805e0a9a055c00d1d0a00bc055817b1d120a34153c3a3052716f4120417b9d1a05ec0a38e9101fa02c473e80ab22a61dcc3fc9271001a3a140e884b7041e39fc08b8063001600bc9488d35001e3a1c1d782930b7a0a1c1238e9b060a4044374870f135905ee0a38e9101fa02c473e80ab22a61dcc3fc9271001a3a140e884b700c6002c0bd92911a6a15820bdc20f1cfe0464744828d2eb616f41d140ab801a111c742400d816239f400682db01563a32006ce89028e3a440bd8e9b0b8a10d40588e7d03a212dc00580fd0746003494840ab81563a0474481471d2205ec74d85c5086a14a41078e7f016239f400580fd004a00a40c682d31d1627141a08e872a06021c15380d90faa038406b8e951b320bfe232942a854f074425b95ff0fe502ae74481471d2205ec74d85c5086a02c473e81d1096e002c0c682a70156003400882d30eb90a9e74481471d2205ec74d85c5086a02c473e818d05fe0a9c1d14435828e3a440588e7d01fa0a2c1478e871d1a0b6c21a915285ff051c7488e89016239f40e884b7001603f40c68e710fe505ee74480b11cfa07440a38e91096e002c07e818d052205ec1439291054f0b4c3b74287805e021c04489b71d0d083e744820f1d360bfc74280b11cfa072404281471d22002c07e802500520634148817b050e035c6ce80f501f236647408e9502ca1094b3e926d1d2e0b4c1534287841e3a6c0588e7d039202140a38e9100c6002c210844308921d7c7498e970ff20d5c25b83a8841f3a242ea80d5028e3a4417f8e850b8a02c473e81c901fa0634145828f1d0e3a341078dc9062e0b6c14384b1114a177474b87970faa497c74a9401034517560a38e9105fe3a142e280b11cfa06342ea865107461dbe16d875d86723a32328c0b11cfa0bfc74285dd05b63a342ea84d48bbb051c7488433016239f40e4800b010a018c3af87f90eba1cc417f8e850b8a00522eac1471d2210cc17f8e850b8a02c473e81c9010a018c00582d3074608e63ae875f0e621fe400ac01504710e8e0a38e91016239f407e80250052063406c87d501ae3a5421d84371d2e0e8c74942ff9b9a0bfc6e344c38ae6157a17fc02f05fe0a64199c9cd047d0bfe7468197028e3a44058802500520634261829b05fe10842128ddf01ad0bfe0588147032e130c14d817b0ba616f473e81c9010a3a44031800b01fa00c400e8025005200bc0c6875d0ebe02e43e987f923b20bfc8a993dd1d2e12c422483ab06ae3a4c199870d0ace125cb36823e86670ccc4f38e8689875b6c39a85df0d72046a0a3c0b11cfa051c2618e8505b63a34169818d074a0ce226ac18d0671130e0a3844785a600bc6e6823e874b0a3c74442a785b64e1c746420b816239f40128029031a44d407c8e8d25fe0b6c7424147816239f4031800b028e1084222843f0872111c74b8e931d2a3a6c0e880890faa1d7c40983bb1d1e3a64340894e828f0a9c7428e89005e0634105828d028d)))) (q (q (ReplayFast.packedGroup 6 0x568a706ce0d1a3e19046924e0d8c7218ec68e4e079a4634ac31b8d28812b02547254e03a51205526fec5830c82172a6fac1c7038a3fd26f9c0450a4537c604e919d04f537be33283089bdb1ba4181978b060d37ae23985029bd30e342d94de587c6509424b813100b6014c9e14de38c3a185c14b867a9bc35e5c34a4ddf8be65772105c305060e0a641054dd7a0663ebc0b28e1e9bab0a641234d6f833607bc192922f1ade5d1a6a6c13b1a99374e1e9919b0c0d37460cd97469b9f0accb434dcd9aba4da26e4c707055a21fa6e3c5511b8b123c7cc4dc190aa576a6dec42508ad1fb602183790fda027a6d6c57d0d424d5c30c4da385161ae4b954d9f843a17826ccd4f10d1934e60f285649a5f0ca438a4c8f89925a9a17ac42505e92f360e181f89407059cb1b49f989925b5a15cc6bb05760ae4acc46b18afe1b5c35849e789120f8ca1284ae81db163414580152786085402a80ec93bf1b942a5866f0e41177622085dc93bb069c0d581e10a3d273673183f91cc126e67548fd892f725ec7dc49b7803e00bc098477981821de24d6c0e9014d26463838862931f5944909498b8dca1c92483d3770e4924060f19110915310dc1f448a783b2423c10148a58176031410142ff84b60bfa451c8830d4e16a23e4c6090f920c6a440c2b32d9a54c2433cf8f245d029602980a490cb125c24a91ae9073195441bc6e70e45200e19287c3230d2006a4f8d048ceb00cc132826b052e19d23fbc3e306e51fce2cd828a8fab40ac6fc824920611d4602180dd03621d440cf47d3805e007411847adac2216aa3ccd1e513925b0a3cbc4510d051dc61b683ee8edf1dbc3b889070f2e15ac70a4797a0f6093470b47719202093c1258e290ad6389a3b7c76f205e427c2b5909c8edf1dbc3b88249207615ac87347719c1215ac73b476fa7ee43923afc6550e451d76bb696c323664fb232cc659210d1d661ba941487330e6425747578d4e468a3aac2b3061a04ac168473185660c347e446e183de4c4a328c6a30d3e3dba327c2b3061a48c230ac3b327e5181620f841b0bbb0d7c1f845d5869256fc342456182423dba29ec091088245ea012c0251ded1356234841e889b14ac65e4447991e14c46614435998e5794673442183aa5cd2206c1e12ba90ebe8ee8564874b1ad435e83048747594c30c41bd9a7e35040de426980da09a2199c633081909e6319809d04f10bfe310956685f718d487442f19b0e5cba173c47d06ea127a172c3c723ce1a52153c5fb19e50a4e0f3856485170f8c30e428783de412c8298605207903b605180c101da47cc1334239882e4a5420e421d8d761acc18141f38c5a18dc2c186e0831b109c0e98842828f0a7491940b18216465a01dc98f065a2642012d0f504da4222008c0e5268d002e339867b08861872003c0e11315000e209864c8003004406180c1017607cc0058e81000202dc00880bb028e36640c680251d1a37547448e950006001a005c01101ea3a22000ce890002004406180c1017603e474a81f300163a440a38d99084e10a474b8e9b0bb602c2005c425086610c474a8e9b00163a5a000c2391d0a0004012cda3002100060a38d99043a3a240008e8d000f051c6cc92ad1d0600ec00880251cfa03d4740816501f23a540e780d900c25cec7438d350e8a001a000ce8d0472000474240ab8aea0a9a000c0ab010a39fc000818d034d02ae16980251cfa073c00880d9028e3664030927b24e20a1c0558e88850f009473e8011028e3664000818d05ca3a0496e8d3884d3084c4fe40ab8022051c6cc80f5015509863a392e2846b15ac29e402580223a2411a81471b3208e474280250dd6131491b92b1140608e60a38dce846b00040c68d2f02ad083e0bc815682930fcc1eb40119d12004474c40ab80063a02008c0110b7a0522008c1471b32004403689dc8023008c0a38d9900020634126824f02923a147418e8b25fe4ab410982f108420b9c00889fd1d1e0ec474882fd02be02ac6dc8e80841748dc1204149828e3664126824f1d0a4b1c74141479d32008c4328e85028e03040618260828f05247488e9910ca3a142e181471d36008c1348e8100d206341058e89001a0a4409f8e9501ae3a4c212844906ae3a5c1d591b91159082e33f8e89028e171c74d41bb80a249820a4c1471d36379474441479d32051c2df8bcc828f051c74a83c31d2210cc74c83c71d1e0d3c1d587f70e6206ec742814901e6008c034818d1d1226e473e82db1d1a0a3c17f80d6829303cc034818d27b23a1c7449305051605220ddce99028e3a540798023031a3a2497f828d02931194151414787863a4474c8e890d021f541348e8107923a3c09c8de924ee3a5c40788a3129e3a4a09fc4430522367209cc42526e102c622284c7076e00b4744818d004a4bfa055c16513f10096a2180f51d0203e474a80039d160b4c17782eb1cfa000c74640158b1a16e2008c0e11d0200440c88e8a80231f5474a818d01c24a34740400f838e4962006c0f91ba1002e00594031d11002e6f0818d1d120a4498840018062051c748820f1cfe045c08c8001084210cc218842b084a3a6c74b8e931d2a146c1f883e90c1e1afc38c8469283900060068e970002003c00a820f1cfe051c74880b11cfa002c07e801d004a00a40c68e8926363a540088e8103860bd46cc8d9d01e2) (q (ReplayFast.packedGroup 6 0x23cc25b923486830b6ca414027a3fe033406580bd00da01ac03493ff068213ec274806f004e24bc280899b040a07dc6eb809505b63e52341c6210c6e1a0a8cec9290d723e622c3c5850b0d45f6244838b095d45ee27e8314a2ef1b0c99751718d9a1b3c495516fa2de30c239ac6bb0d6e1af42f295c30e6945be30b861d052e5d528b3c6650f4145961cb917ca2b717bc8bf5153848645362c882130b6944ce19b978493870c944e192f12001001e8ad914f0862001a42ed3c5026b2174b114007a29e41748ac8fcd000e394a04bc09702693b4e76981b303623d02769c001035e3b4a758c08d28f1025e04b81b5035e3ac2898cefd036a4172897c7b91b95449e669852f19e144762d982308fcf100c021834f02721f9c1bd4e678216399a888c08524e5443628b84412d153e8e2b58fa2a217066c8a651038c7245c277bd0511dee06c480b443388660eb2879c3d3292943c65839312a1df1b0c3628c769e431b3479050eba31612ba868d5a52dc142b61e4804f21a243ac8568213009e01a4a1e8241029608c406387d10b6543ae86890eb287a084cb3f83c9009e08c418696d50b6543ae1e4804f2159439e37690d4a1cb59fc86fd65327c543660d4811aa1ab0acc9724fdf8d7e3aae24b849500693aa65ca832517f10dae1b596cc93733aa44dc8eab08063f7a868c04f24c2030494b83c9215b4f0498b50a985920c12853c7230acd42961af838d21d20faa851c4ab23953fce2c186371b353e5e06983e89f171c043838bfc9f1333bc65385311a2d36c66d881c103923e426d8cdb11f113e167c281c90386073c7f94f859f0a07040e58f969f0b3e2c7c249cf8886273a84fc497023542760479452a123021497e4fa388460394007936295572aac7d18acea11f54ac679440188020fd43035087a3e656347cc508180d20134bb14e0d8912125c0984925924a0002703ce0d1c0d41f62378695083603ac83c47ad8c6208ac3d6507b8d6e1aec2f050798836506420b50718c6218cc61a506d8c62189c6884dd38906066c6e950658dae2c52829c44327c9412e3158886a0831ba42a28724a0530f8c18450258da214bc90b501f83e25bca80dc19b1f61406619291d121c5404e90e90e29aaf3ec46ab90e2a0171b0caf0450f8f8a20ac18e86af0a1d40260f081a89edf11fc3838f6e8f870c943e18fb0a00f0e342965005a44a48ba800c6cb0bea1bd27fdc3291fd93fde2fd8b10932714bc4c94fb388860fa2418c831105e1f3445a8fb29feb0cfc14794ca9fdb0d1c95992aa9fd31aec35c815102351f2e3348308874b066c23f87cb2e8d0a661d282991d112aae7d18aaa9fcf41b49bc442f885e4a427ecc32526253f2635296b89f730ca47d9d6c12d713ec619297469f470ca41928abc9f3f1544a1a86e70e4a132c7964f9da32649527a1cf4311aa3e7a7c7d04d0d02414a7bec6bb04153de60b691fd034d3d6e0fa938a9ea72a043118a849e670f2c20f4f3183ea58322e8c46f0d29132e377848f0aa25ecca1a872509960cd419b851f0886061c1b68bc10c1e069c813802f0ba21674bdc867686870d0c1834f2b9e562a443118a9e9e5b077c4834f2b8c5218845474285949e18a452a4281850a0a048504e839d062c040f78a849e132a1c0fa8a1a9dcf34040fa8b1e9db72f0428f4dabacc2080a4c9c3291155132e2478551286a1b9c39294c9080f077c0b643ff8996264a1fdc6552f650fde1fd8401080e3c22002c625000a0ffc1fb8dab1dce092476d45598ab2449a793c6bb0d6e1af411091f72a9e1782792c3310e293c8636786c916c93c7e36686c9192d38a6a4f8ce89b4b07046d240f781ee38a26fec6d11bf9280e0e08a0298bb079c62e4f138da6543a1efc3df2f6d1b8e37197369b97189c6e548df91be1f0243ec42b10f90f061fa83c09df71094896490185f2240209fc091027d083e0eb820e9ddf164cbbf4ee981b64b22768c43720c93b360d793929d8f1c34b124e918de63a42762c6e72f353b0e04197429d7f00b48b74eb9856656ea75ac70129c93ace03495208e2324dc3884eaf8d8a52c2751c6c526fd1836382860c9d370aecb324e998c46571a74bc62f22cd36363608d8c9d2b18b498c4e938c464dea46fc8df2bed3a46364942e81430284a4340e981d21932206c51b08193a3e02c92229b4b03746d24e8d83925d62745c51b0f393a2635a94389d0f11a41c684169d0b0a641224e278afe17b47134e8383ee52ea740c707262539fe1ba946e9cfb59dc95989ec9cf311ec35c95c5093d39de0fa93a49ce315fc17385eb103a1d626cac5311b2939be1928e469cd71efc170478b8a6254dc3c596ec9cd31b0caa545878afe161cac24e65a51e5d1a731c6d91385398612092c72c65397e31886f69cbb47b48c84e598aaa442a72bc6df223a4fcc767829b2895389e71392e68ecf1ed413d43af83b60eba05cc76701713956a22951506951e5e31587969c67162c9f98e330bbd39460fb856e9c670a6c7194e4f8d5a0b82723c2ad242139163628f6e9c731b4c19492bd2816485a71bd3a30de938d60cd959e9c67112433c45618d8a1582718c121137d38be3f096189c5b18b44414e29887a051a713c81d0b5138960908e218e76211270ec1ef23224accb3b4e17a1b2517270ac37508fa04849dc4e13891254949ca4e0f8c42) (ReplayFast.packedGroup 6 0x51a667cccf09c639f2667c6f3199e5d7a1bfc37f082d37c63198df0999f17f4653930315221bb43668b0d1cfa46440f788970fc20d1c1918e1d0e4a1c8c2a28665199e54ecab24e1d8bfa4c0c6538b0d1522345c70e8be4a60b04a401a530389fa39f22b0c47d0ac14c0635c85e09b3f1bb414782911b3d4bfe15d96dca5fb08eca9652f18c5657a2440ceab11014ace380931ea5631c043818d129cfb4acc73e953b256217f45f286c10e354ba63ec91dea5cb1c0ca7452798e062f8a74dce9b2d1139f693c92b3256217f45f28d1703ea39f293cd2b325be4b942f88b090c5a49e2972cb0d1a124b860fa86cb27794b7e77792c9a34a235a95bc1f523714ace2fe8ceea56317f458652438922490a085c10b026121b609d82ad066221b49084dc38276370a436c7bd10da1f1429486692e8d385e70b87c30a5219a60cb94268ccf199c33480d6a553199c9f4843f06114a7e12d832084430884135529d83ea06f604e81bca52318c4ad345a5a7125112289c3250b4913b60cd848309d90c861e9848303360c84289519b8caa1a32414c8290a2513b68cd84eca51707dca5951358e4244d434649198ebe24643905289aece1c8a82bc66520ad4a060f7954aa4f307d49858d8ca4e704b4416527182360e6401a526d8d7e574c2538416a37f03048df4d3b8e4e076469d52698dca1994394526783ae056a736c0c301a607f245cc8b91b5339b41fa84031b51498e2a68724a4bf0cd4b81521d864a07dc90e8e46a4b70f8c6f7525981d6029a92ac57f22b702743d648518456511442887a522b543ae31a95da80330064875509d80324272758c0191d613f7e00c8fde9d57006475550d180324342747c0191d1d03de00c80f69bc300646f042b980320ae2432c01910c914f600c853ca4a30064a1152438032582291fc0192cd5220600c88808cb3006432c49fd803227f2006c0190019051e00c8146936b00644da523b803259b23e8c0190fa148d600c9776a4670064aef523180325be23c3c0190f0d48be00c96f0a44b0064b494eb980323ae2911c0192d6d373e00c8dcea4430064b2c445f8032117a90dc0192679481600c94549eff00647bf51ff80324eea8fec01926093afe00c8ebea3db00649105109803244228f4c01924751df600c877c9deb006477a5135803244d28e7c019239d46be00c91ae81af006406b51998032466201ac0190069462e00c918aa31f00648c751df83ea0d2a8e0c5992b5946e62958e5ca36f15147cc47f78a8a5ca4b188522844719541f187f71252088c35991ad852a1d7a751c65525721c8435a86b30dd214844e28fca930318ccb8347c98caa15144a0898125721ad43748fcb138a5ca22d2c25b0f9116861769722804f009c2d085a51d4546a62138454a3474b6c351956493670dd431489b3107a21c4a2895bd0f2d45fe08e8fdca2ef066c6ab5171ad661a3a897c2151f953eee35b86bb056a1d7c8fc8fca9213066c4848fbb2e8d35666ac8fb4a1e70c948d84e65833639927e3c88d29b13e56a22822b1ab344bc428491992320a541118d592e9924661b989191f953d2e8168e7f0d191f962c083d308fe0dd487982e71d46206c18c87e49d13006432a868d205a4be44e08617226a1acc3af4e7f80321ba49f191350e4139ce23e8e929c4300bcae74d598d6a5a2c8868d589c1319b41324daf86ea45da6d3d28f2095273605493b3137f014c257457183ea15c24d4c3e31ce6148a4cdc5f522fd265600c8eab2b3600d24c0c5450d721acc28f860f12810d6600c835892c307ecb7749418a8a1c82497c759103a0b9a495c34b2b7e5c3a48cc5992e2d240e12a82fa90f319949e645718ae221e48c448fda44e15c2479c705235923be11d961a91d704240ab48d19b5e055a45cc9cd1b4d179e1a78378819b1a7c35489be817b11f4722406d88fe1582034c5ef0bcd006600c80cd017a01b4034829f1171233e486902f1c12092481d48c1a43606d449048bba566400239dc4250751168e35e84ae86830c941a2433d8246568409c42078b6a5d82056c0ad00ed032e19192b880df18bc73f406b8e764b9a013c5a325b5006600c806b0196233c277801900d6032c46784dd004e006406588eb00de234436694df1175032e03580cb09fa01bc27b84eb13021b34a6f88fc819701ac01384f7132901ae00c8027019623ac27e806a826f15fc993406b804e01bc065801911d604dc0358069040e24642758195068e26a408e92a8826f01b4035832306022504192896081970064036806b019604dc19e83230602502219ec06f09c6234439b9190826f032c27e806e819700640358069019604dc0f581f5067a13ac0ca8903023a388219ec06b00da0c04191833d1d1259cc9fc88d10dd252dc477413781964fe436393bc819704dc06584eb22e24ef2065c1370ad2006406580bd00da01ac10288c11f2a0d048194137826e00640fa890309d622ea09bc47d2322223440b84a1023a12c42b4849b004e032c05e806b00d2140c1018194819f071c0fc401982be033c92d8019026d231e1928094819f057c06580bd03fa009c06780cb00da01ac0348fc709ba13bc03781f71f2a23cc4d4813b096e2504463830127f21c742b248f380d601bc0fb8f9500d23f1c0368dd7068223cc18093f906461b1c7a548f3a2e2484c44a88411256))) (q (ReplayFast.packedGroup 6 0x4f041c18ecf0dda008c18691af024e052ca36963b21a9197e376865f047a17821dec3bd215a4fca9ccc38d0a5a11ac3cd94ab045e107c9cbc0a325065af29c9d73308314e26b9e81ef03ea2a0a56ac63315a94e0e12090ad237e06529bdc6bb26f54e0601187d113fa16ca9bfd65329e54dee3599362a6ef46bc2c78dce9eff16ec1c38f7ea6e716449825363860e4d8c1825371aade15929b4c28d2eb54d8e8a6967e8407030c0698202a6b7162c0118dcea677055c1825331a3f60432931c6e9066e498a878c47d2a353d2e96d8c529e63008c32a8f4a9a0f02a407d4ccf8c5e218a03cc079199e341c2fd93370bea138c2778ca518e638945844d0789fa333e8788079199e3cc493886550bf63afc2fa8d0700f217d43138be10d821c6c5844fc38e0e4e2c7e193129e6343c431a80790d9217ec75f85f517c23cc458450f1999e53bc667868d00f2333c011844b21e248ac938933b0046333c878922b21e20c8c03c92710bf63afca5b84eb266143c603c844b27c649c4878933b8bf64cdc75f89ed112a210449c50f1999e4f8c03c873108d64cec318863321e14cee03c933b24e14d5e019802104614cee380933aa6970f2c0ca53498a6247ba938c5fb24e149e63839278a67717ecb059330a66f17d454653318bea3292847d08f19814c2ea138441198949c62fa8d0ca1e317d46174ebf8bea33aa662c489284923be8c586be913b02fcae040f78bf62a5203cc07909ee01e466780f7113a3314011812f02524944159865b1d7e23bc9824cc58566008c097812924a21bb4662489d81ee0acc03c8ccf0046227487887c124570cdc19a8464a1e31bb466286b91a730f14257489d913a03dc03c8ccf0046237c27784dd2455227607b82b300f21bb466787c1113a33169878cc5090e1afa662c4ef0ab9227601182b300f203dc2c9859509de165c66787c109ba054c93840f7856601e4376802301ee04bc094925119391e66165830681ef333c69c846b0dda008c03c82b3279e1e64662875d186211dc1e284af090e1ae4b7a847308960c8c36083bf0796177ca9680f70f5e0bac6db93fd25de227415344ab89561afa69ccccf279e1e64b518694998b1bb424494270a2a4c3c25781df0b260e2cb3c9458993b12a435f47998dda01e41598d39261e32746678cc526460e2c20f934d079a47943cc91a52d85331603c8d3909ba333c9e786ed00f20acc9878ccf0eba30c4aa68cc49a73333c03c84dd193a0acc87894272d4e34e4bc950f180f2333c9e784dd193a34e42c9954d00f2165499b8ccf0d824c2c1f89323242643c444652af8ca61a3264ecccf279e01e42358c9d0ca61374957530f89121afa662d3372ac9327603c86ed004651a411d83bf078a177c35c859514134c14257465d993a33120a6c1f7277901e6667802300f213ac0a68a0903ce197432d833512bb1194346465d9412079c987865d12b94c3e50481e7261e53cc985530fa9de1592504c30d05661bb43e090d5060607944ae865d29e5257627e856482df0c34504882c829b333c03c84eb279e4cdc0a6832302de484c4468817261e2574a798635232a4cc40f4884525ce04741b8882d265f42b41e6530f999e01e49e7816f0d1a197c997416f999e01e4275814d279e4cdc235847702de53cc329934882df0c3415986ed00460c1c3d79468829b0c3415986ed00464354181814d047a11944ae930f215a05bc416495d92ba53ca987c14b0566008c1e6826902e620b2232c46508ee035a4a8c951115d282685681948aa71bb4b4041e98bf631e203ccccf03d24c3c37985030566282403c855307661bb42ef84c10bb1154e2a98a09199e34e62e9868c8aa7282411e8079261e1bb4667802308d611dc06b91330aa61d749a54a0980f24c3c6678023141234e414993570cb64cea69cc2b31a714d5e14981e726a70cd406b4d398dda1f0469c830a9413333c1d985e31412196c32f84c92d9e5e4a03cd30f0de601e4281493fad86469449f53518fa612629a4cbf705ef30c4ab24079999e01e40f4c46502a719743464079876601e466786ed05ee054c2e9802304764f3c987865321a24f1cae981e926924d2e5fb86c121e222344f68b070bf626929a4c38f08324d341e650f19862218a0f4c079199e1bb41d982f702a6174c9e7930f0ca659cc2628bf70c6a11ac0f49011064630c4360919521e107a603c823d0046333c23b80d70dda0ecc17b81530ba64c3cb3984c5278e524417581e882a70ecc11e802329ae1ae40a980d7267711dc34642f78d7a0bdc26c4079999e4c3c1d99491279e1bb4011893f0bc654b432f86b924a2054c06b847700f20f3402e838f18620804b8e8b0712194c3e9a48529199e4cec32d863509c6501c9875349999e11cc2bd8ccf09c64cec32f92030ca6196c2e892aea68f125424b83eb00ea148a99ec0211d7d4cde3649336a55f2fdc95789ed23224cc299dd4ef199d4c3e99885fb261d4cde36693318bf632aa997c30d05661bb4181830703c60cfa982c12f26094cae2b2932783c21492938c6b90aba15940f281e124e2129298dc33f06154c662e88db90ee94abe61892aea62b174407583daa55f1b0495753119d1e12ba987ca9518f23894588530b8cba0ec42f1530983ce035a667c5fb199d4c0e224829101ad39f63838f28804f11f40134e1d83f6) (q (ReplayFast.packedGroup 6 0x1ba49f4811521513986a5580789bcf0454182446587ee053437480790de6008c46f8e610cc20acc808822d045e4dfc9c08031265e409c01188df0dd2398433095cb180e1c9473f8f7b03ca4f4c2328de72f2942de15982c9060540460a6802300f2398433088df07ee1bcc9eb9011204f48ac38f869523d215ec2815011804601e42dd814d1cc216d43cd8bc12756237c2c8937f06e24f5c1598661180e3cc41fb86e90e4a0c2c13393b303ca04449e984652f2a3674252897520224e8c602960aa02325d48d180050c4e5b1460d8a532e122b5a7bdc6e90b62008c15c86bf180e237c3928e7f022a07940ab82692d0139fe94b830a9cc3008c3468e7f0d1d0fde26e83f69c670e442dd4dab8bea36aa1fbc02300f20fdc942937702a2373c164937a9b5718b4a0543f780f2008c873839507ee05443e885b487ef4a141fb80791b0e138c9eb879b08c636ac19193ed06c70d8c6c64dab8046053494283f700f2361c87383950706486c4c7c6e9251238cc39143f7a50a053403c80232266301c23286951cc2409c7bd8079029a301c94280232266119434a8e611e623b1406b80eb18fa409c34680f1057216cc1e686b917824ddc8088dab099a0b34191811b032e42dc60283450fb21f6c3e28817111e484c4c786a50d960fdc18e8ba0a16f42dc6c650278046301c89984650d1a0ae437485b50b764eac35c815106161c7c1dd9026a50b053437480790046162c1d9964d27e608ec8ff8dcf1d793dee2d88dce9c670a6c18544638bea118a63ec38d083d118e2318d1b0c4a30ea603c3350cc64f8a32fd2851e25154e3138a9e88c718843158c38829b053427785530cbe118c6038e910bfa17d463e8caf1532484c4468817273e2c4a603c4e30299118e2fe80790cbe0534767822f045a4fa4231858b0b661bb4a5582b300463f7c1b896291c66301c64486332e3538ce32f96292c3e3dec24f4463a7be118a2a9c4fd0299118e37683b31c6650b49f984632aa1053632f80790d82154c0a683910a5a137474885fd0bea346c6aac7030c4e35529adc2cd003105369d282c9274a01e40a690ad20224d6c3798502a6b701e49d2822d029a013c2a98c3f26b64fa20a6c079029a0e442dd822f045a008c00c8079029a0e4416785baa6e7163c9b953a18b66053c8b2539381a20a8e05f82a2829f1acc35d86b9041604240ab80d103c64e820a6c5530cbe053c2fe85f519ea34843649383061a053454c53838542245a9adc22d270536ae15980230dde36ac18550118566008c37783071b5705449bb4c3fa6b616ca4d8d20527260f32103c3cd01860eda0a7c0790de6008c9d28213029e081c2d891ff2c9a0c342814207829e154c03c92d3274a084cb2990e904820304103865f061a08bc4d88c4117ee4fb461f910e829f154c9d282132cfe01e43798023029e4f646d5414f8aa64e94109824101aa59fc10386f3079a0acc0a78503099a40420a7c079045e0acc2a9814f076e00c49f453a58aa6197c03c90e706e2361c5fb879b18825c749d250e78b7601e261fd71d2aca1b2c61f8d2108a233e26d5c023072a0e0c90d91ff0a0605448084207840e0b242a9865f00f21e6c87382410b2216d403c42078cbe154c03c8dab071a439c12085910426197c2a982069b57154c32f80790de65024109824101a216cc9bd8dab282e0544281541780f2163c01191ae9b5701e42d9858f0d66008c6d5540b8c4e346aa04c79b0b6e164412090e78182035423c455380f25c1437980790cbe5024719850300f250542c586ed0aa60ef42da4553804601e4a0a83950706486c32f86ed21ce154c997c30d25fe46ba2a9c6ed27e6162c2f083b11b0e5d742a950e78dda01e42c59415072a0e0c011823b006a052c086940b1b56439c0ec816e9c67162c376802307664fcc11d932f23fe4f7c7199490a65f4cbc2db5415a78201e2a05cecf00f119e611e8678a81301e42bbc58b0aed36ae8d7814b061a049c86a8dab03294f56736857a8cbf01e4a04865f29de4d9c23992d1053e595c2c68d870046373c31a8d8725a20a7c07592030af614a49ea82cf059259d428d9407133e17d458b540980f2197c9b3847325a20a7c901802305724f043768ecf0b160e541168fdf09c64f542bd54038a8e15ea988d6d9004616cc35c86b32621500638193f98c4e218a9fbc3c50d214f7e2c6964ca74b559435186cb25b6320232fc0790046197c1c8931b928a5b6435c8591141142e6b4e92d68cbf1bcc03c865f27be42e46c380230b1a373c28143a3a5a60e8a85cc0790de6197c9ef850300f2197c377802305724e94117822d27d205449ef939917ee4fb4887844b2636034c85c53ed8bea4e229f4c02327854e9637980790cbe4f7c28180790cbe4eacb1981510b6a16ec1e286b300460ae498d80d327494f7e011830d27ae08bc116935b0b664f668ff93838296049c9c153d7861a16d43aa935aa78747fc9ddc7d10b65195e32b93e4a74f17d45eb510f8d824eec622910f274d4eee4f6971d112a52a4ab9531ba5ae0354120931aa773376c34653ab804616ecb1991fea74f54a4ab253a58b76361c1e292d6a7431644120821ca70751b49c191bf27414e8e2fa8c52a74351b4b1d8300a17303443b590b8a6b7008c9bd814b0fa1197e37980791d9e197cb82935b0a05197e03c858b0cbe) (ReplayFast.packedGroup 6 0x1c0c0908958990703dc6d594ab1881241636780f71a1e46346aa9565111a320c35488171209343e36780f71aaa2a7a683c4830a6a38d263dc03107d52fae03c80f717d6341c63d8d0f0e0603dcab28f2b03de4ef25f5c0f71b0a2fac63d81f50d9e4ef256ac5fd1d7e01e456a958b0c2a3c8e14d914d047d2b5603c80f715aa3afca5580f718825594791870316313c8e07b8c411b1a1f846aa91df19f53afe2fe8ced81ee2fac3678d0f0e0633b4ab24d858bf633ba687c0f70bf6343a676c0f72a7531ee2fd8b0c93fb01e44fe4beb80f217ec5c14b619db236149674b4f8d9a1b3c5ad4ad58d9a1b3c5b049fd8bea2e224ccc07916a617dc5a648378716107a3d7c5ed07a1156ea5c908e89b3156c9b64463a9c633b21e8c3d113310a9e2f68a6a81ef03dc2778ba1054d03de26c84e318f603dcbdc807908c513665a78ad518f65ee407b80790de6140c26c80bf08ee5e5407886f30a061b9c03c8907098e27f41e644d980461b9c41b8fbf0d2a1a3c3d783c5077e4e1c2d986b909b12d3e07b8c7b2f7201e42758463987217d45f584632ac927f61b885f513f924ee791976912763faa41bd7850f0e20da59fd56516171a8c36786cb169e2c2c59f4c7b95aa03dc1538c7b1862404438380792aca1a8c36786cb169e468c585d51b16fd0a9e07b8ebf00f2404487b8b0b296a0a9a87bd0110e0e3afc03c86c12aca17ec38d86cf156930e63658c38888f111c2979492a1531aec15a82b7214747fc2d950118bf617d45f04ad581ee2b547fbc4730d2a5a84a774d1388d613741c5932318fb107cb999544974325141c886b90b762e8425744638c66118a56ac0f71a262b5463e8ff701ee01e4b8e8b810bea18cc59f4c7d98fa40443cd4ad581ee112c2358ff717ee5c74887957303ea17d456a4d1380f203dc6899270a02301549cb4ff780f255ac909888d17ee1b0462288629d7f17ec75f438187260e049104915968e0c945d4414d8bc6535428f86b5260103de07b94ab0046237c48a8c4500f205345fb8e2f9e42559248ac0f700f2008c46f814d1e424f041b894ab2e0a245431a870100f21b049099195111a38bc593491581ee01e49e089151d9d38be40b886325ce3012689cb81054e5c725c0d18d0ca338bc44b42a78c4e18c45c040f78046237c07b8b0b2e3a3fda07bc0790de603dc18a84fd054e42a417bc73713d903de01188df214601e407b8b0b1556158a07bc02311be03dc27782f683d3189c68940f781ee008c46f90a900f20cec88b40f780f21dac9888079265e1b0480881e909fa03dc09081ef277a54f43138650a0231dac03c932f250a0cec85196b10d8242a487b84fd2022503c8d88529263230c2808c25b202142a603c90a8a50b428c360928525520cb4a0791b10a5230c427e9318a65f1dac03c82f7262343743e042f7854e1b2485182f70d1a18d403c9195215317ec1ff42f788d60bda153c079054e07d495494b321514aa62fd8be8a53f07d47404b0b8c4e2c2a942c0790bf62cb28d1c0790bf62cf21d8c3b10abd2c763808b1ca1cf1c043818b92963b1c0c58e46158dd61852854c5fb170d428e2fd92b0a02301e42fd8b8098f73d5433185d108de480c14f87752dde4c525f5c7070e062faa61cc6cd0d9e2d725d0c129262127f6231863313f9118e61c8463167d27f64fe888d24261a7c8d18b4e93fb205c360886313fa1c0c63d446388c62e826aac6c11aa90d8e35983629db70cb42784def891a46ba190c2ad0641101e2a284069a0f2bb4b134407880e1c9261fc7070e062fca4fecad723450536767822d27820174011858b0dd6053435f849313f92b5e354849e922b1a3c956891493a70ab494f49158d1a0ee42f144658e064582231c25b122905360118735076a488203ec10913ed01e603c814d00fa38cc1c886e900460acc116822f23161afc2c78a0887ef189c56b43638d72151476d894083f7376c3d3872082df0e1c2d940fb866e274a03ec14d0dd201e401182b300fa428c0b7807d029a498c15983f70dd201e407d81fb06c616c4468901086c701f40a6807902de03ec0fd83f70b661ae41b1814d00fa01e40b7846501f625d46d5822d0d820b242319565064613c457644638dd21c8cb29821c86c70acc37497292d4e40420fdc22d05661ba4011830d03f616c44fe966326c507ee1178c3e81f701f423280790f36118c0a683f727ae05bc36090e706e203ec4ba8883111e468c8c893a281f71ba42a28941078a1c942bd83351cda19da03ec16f029a1ba403c89df00fa37bc332852d12820e349f2407d80f2053437483f71d9e50541de816f24c6008c92f919908ca0a844ef80d7295608bc05480fb03d6162c03e88d103f60c8c620836283f70acc37490a880fb01f40fd8d06a14716346c3852d0d7e08b41c1838d13fa21941d181150616409e8fc8f7ba1d2390473fc66b07d105be03c814d0dd20acc37983f702de39fc7bd86bf045e08b49f4811520230b249b14f7b845e16c42818c3f861a30fa73fc3f70de601e40b793d70a0505be159814d0dd201e4011906902de37bc6c3852d25520dac432838d07d13986086813082df01e4159814d20d2008c37983f71d9e219473f8323045e08b42328e6118821ba49e093e90706428c08a836303d6140c011816f265d39fe03c82b3029a41a4767822f045a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c762788aa49b7f52c450e48d59e3a23546df500bad621a3a09bc885026e402a9f6c6532d865aa43474fc787fe33b47e352858afa521a1cec39d250917761af840f0bba4f541f84125824a15ea3e5c5930f9647ac30e50ff84b62f9a77fd3ed174d09b687f909304da3bfa9f6cb452072310a867d64f17f9402e8058d1c96d7321412d8bb68b8317042df90ce86df16541b785de8ceb3c148b5840322bd12764428b6b25b6213424e45998b3219d4a1c4b2797be0c945be467b8182030c33d48d3964e234a735c6d50e2639ac45852fb8e024bea223c44727d952fe31894be933326645aa54d198de321c2288c089adb066c6b654cf990e18e464554bf8c66300a878cbe71a2a3464b1a8d0a9f8f26341e887af16a23f1a471c8e3164b0ca41968b24a0471acca414cb7990a310c8788cb69a8f1c043838d47159e02745d44f738c3a0a5c30b4f03900215746c890231ee63c0c0d98aef164652fc57c54cd83662c7aa65ccd1298b31d437c8b0ca9773604ab254b98d861b1452e54b58bd62a923d7c3ff0f5e2632a59c0c1014552c60fa8a88a95f169c3f354a9972a04ec65d4285850a18ac3178a90a92b524456c5493956e4dcaa48cba7168a35bc60f54878d865332a41d65b0c2d52067da91691a394dce5508a1d14e629f45238a9309da295a74ecae3176e30246319373013a066c74e54798cd61c9aa3bc3e71989327e64f8c76a8df1c143838bd0a7a74f4c9eb54638e0a1c1c5e454578e0a1c1c5e754559a4a572468a52c3a5863352005c2650015514e5718c63176e30246e98c589c2b2c6c6888cb7190a38546215451990e2a9458f8ce52de62fe21d2cc87172a2c7c67283a517f150eeb1195330c0d50e61f0861ca85f5b9c1ac54238d861b1463a5419a2d22a4aa0bd56d0a4101b658a8a9b18fe01b466d541586ea321aa05ce5320ba05947e654098e0e2fa29fcc62d0c6218cc6194447888e33742958cb2a7db111c67c53d9963e321c6728bf9154a407c6804e298c5a18c468a4801a93e2004714852b197d4f5e316863115214f4e3168631161a33bc5f28c75203e33429e2d56b0de9219e3618866a7570a349f052438d864eaa7bbc09d2cd13d0e9e282dc9e3b3d0c0b381651e3923064608f4e92e3525c921803492db25b44b88f76829f162c0a74dd98b42046a46ac8d51bb14f1604b824912754eae1158df09f575a9c1804fa194e629f429a8aa886df1ad41b74ea19f423eac1368ea0a2a34eac2e085c322a14eae86085bf21954e96a1493a28017002c30c4297852e09929d1c6190c3602441ac539780b639829c3d0731dc209b4850538198721bda9bfc62d153d4dee0188021026136861368da0826b04d47da535b807200dc000444d845a08bc9ad4435889a10d29b9cc5902762d529b6d7231a075b5c3924c9f961e2f9c5c283a519a510d664f8d030a6a10d2226d5e5089a10d2344d5b50d114d8e1488676a623454486585c322b9250693186e90a8a25046f9844307d61fdc01881a6a5971ba44a04f0d9092216c9e28f0d2c45258693189df24be117c4b080d6972741ac928923a96631ba43924ac9af522a2a55bd31115922adc5a08b9301ee4aac44b87e1257a2cc255bcac926222adc5bb81f501ee4b2c37d531985361c8a887d733082d2c2e58586f68b47168c1684ac9a63213f488786cf01ee1bd444b87e115920d045ec4ac98d9e03dc37a88970fc2477c36780f70dea225c3f08341159137be4d7812d1bdd4cc637a888d04562d42451c88d111e212445142539142094a482c58b12094cbe4e287269d730e5c116822f003137be1cb90ef1d7237bc25753158dea4fe44464f7fa62a473a0b7c16f235e3dfa992c4892cde509a98cc0f726224c6451686fb112e1f84a828ab6a6334c4407b86cf0dea225c3f09319068a0c94521531981ee1b3c37a88970fc24c441a283252a0a2b221c3c3872ce14c4607b87032617189ca5253018b16180a847c1ef211d4aa638186f6a21f1b3c38180f7221d4a161c49220a3471ad43925173846e40ca8aad1fb299145369988130a21f189c37b50f782b65b5c0eb857aa1df3f544d7937322e5423e0fb8b0287331af41cc4d9f851a367a4e1c6cb13851d5e34f8756846b109c11a4969842625a217ac0e105e9101e35b84069fd711bc20f4fdb851e46f22acc6e70ab105be2c7816e9d7f1b048774eb98916581a71ac7032649228e36188a290cf1c1c4334daba90237a2171c6db05c5361635c8eb88d631b0c35847578e121d5a008c1c7002108d60e3823492d3007c4b44d559d06188c6a4d4c5142a07dc57e4d1b998a0fac0698fd12615343e07b897529492e8e5d194a4880f1af4203972891df1b944774ced8c620ffa477d25111dd320e35e960707312fb644b87e111261ce47ed970e87330ad4982839924412fae2a290972ddd2e8e07b87070d3e1aa43818ac9176638c45214ba18e0e1c0c6a48ac9013a2e8a2d4c6c111061bdc42586a10d9a1b3c2d48b5a96332fb42f68be495ab2a047378bd493fb18e478943a1874212ea482c6e51fbd119630a95872b1503de2fe80f7120a27f42328ad4920b33b42328ad50d82320c482870322a9119627e846492b317d461d446597d62e84232490581ee17d468d446597d6320c07b8079120a2ae42328b18920b2fac64180f700f224145a98b8f145e) (q (ReplayFast.packedGroup 6 0x425e4fc890688e351bc5aa8c6318b231fc63b8bb72a0211c47f9c2ad0f9a1ac278dd1c7212d36ee78d8dba9bab2a9452b8a9b14e629f45448aa1090614ac7f94247848e375498c5347aa622bbc58294c115f106f6a4a82012b0254c40de4e158f9231ec6f596ee98f7151473693470fee147c63d8074905307bca488e1518c630245db847107a6066c04e88288fcb51bca488abb162a2b645878aef159a2be436c87e4a9230484000809d2921560655d8aef159a4874582557398562e9c5a2921d182555c62ba90969cdf07bc737556f962a17ac587529d94ae287494e8a88aadb2c3c5c28cd31ade2f9aab3c6c32a963ca40f787bd1cdf2aec5778e6f159946266928c47172a32ec58f8ce513a62fe26e9c6371ba53b5610090712aba46246238b1f1dce027476a555d84021b0c6a48d62aa9f1ad4b944d9b95f2366c56c55398e0e1c0c5fa4dcdaa6237328e9d1a723a61c8aa99ca89143a51dca74552999e233f463795711d31539e19c9288a6f3291c51884df15410a1e06380c9123a23b44fd8677050d2d865b08ed90a92034c9bc529b97ba0c945bd5189a3121c146648af9183e114473b4d4d84021b0c6548d49152635345c251898e16218c3f0887125364622a65cbf9154a2e5465d921d1a0152c613291f901a2035433694b0a94f13c4a53954aa963429c39454a7aa6251daa19cea912114a6ebd795310695340eaa78cf0874b3aa41d249c180421acca19866b138218647cb87268cd7008400f866d0cd609941f4861c89a7124c269929b0e4916862d08d02a8f306a40ef81e10e494cbe99785209f2f47e414a833900663e5aa3bca47064a28c27c9c6330c5a311a1f2c3e50cd6185a79bd1cd0e413c5678a8f371bf2058c7c94f45924a3d129fac36127e950ce38c97170c2d4f5e1f4974f28f13d2e03c8bb3111a1bd49e5869f0d9a3d2a9decdeb07994a2e2ce9498a4735ef410e50238c6254a2230c65520461a8c34986b32d523f2a1aec65508de11848db8fcb0d661d7c1ae8720a36f47ac8fc80d12347157c95c50238d4622a4811518da8ee4c128bfc3df0b3a4f1a704c3591c121afc01991ca90a7214c4434e0986b200d49ed86171c1218721c2c38527b608e2878c4e121e13c6696c946329491eae3d586fa8d071a0c91c8f18a2c315fc2e54e31a9ce3dca684c62d1a112ece03c86c11092218c35387070e0649e42d58bb3044e45fc0664bed8df61b049fc87ab911e220c5f6945688eb4104931854525960cd43d58df280df01bc23a4b278a1a54e423f8c5091471b044518bcb16322c9c9098897111e1f8431883411c5a2e0a5e5cb272ac9228e38484fd08ea228c0374bc7a7f2218a576cab7178e371c5e58aec963318c47184aed96322c9c9099565111a225c79487e106822bb258ccb190df652944468f291c612f2e382870728c62b0cbd38bca978f30e45e386c12426223444b882b0fc23ec44318f291a6e38c41a08ab516d2272c5ad4fb18f8a2adc36088631e5238c45768ebb9f6254cc8c34e318c5a2f925e3c70716323622561c7070e0a2b0c8ef8bc69a6f18b46774b2d965a4a2caae45718e0a1c1ca2b8b9b15862f1c58c84510ae12c66a198b18976b0c945b94baf97aa2b06b768ac693334fe4aae93f91332484c44b87e115812cb661c9213112e1f843188c392aca1c143838a3b2af62f1a576c62d17052b06ab287050e0e2b0ca828a3a9233195437383fb12311be63838b3e8d47195448c44758df24fe43518a3f165a2ebc367918d22c2363444693bd0e0a1aa43f0881703d62f241a284a12dde15141918167079611d439385c71a6d1a8e38386a28df32adc4d48ac1147e2cb45d78ac717921b3c37c4ac18e0e1a8c9eb862d15da532a351d5650d9e1a8c5148ab502422d32037d3f91d761c1c34f86a91b1a484c3f0888d102e01bc5da94b1094101be56085f700de2afc7188a349d77529cab349a98a8a46dc4d491a29147228c576956d0e0e1aa49098bb529623aeaab6c8a32acf2bb4ab248a3956e17dca538d8d0df61c14383869f0d521f8445183712ace2b0651b95051581559e2fb846923e62b0c7188a3aa5174f5c3168be519de4a2c5c1555d9b1a1f84aa8cd4906952c9e36586cf16fe266634f86cb0d9e529c5c446a38de61a7c3518998836f07bc0db4999a94a559472286cf133121b64368aee91f723ec593554f95262e145f3921d19515516329953d8b26560aa99c255032e368aa8bd517242554c60f781f7160954aea7096d2a9db3afc55b906d2b2634446858b851a3253b432086d9263d54a63198c36982f18cc60b46e19526346458794ed0e021b82878c359261d3b6e2358836916f26347c588b72be2346245bcedb0d8643c45f38527116d51f6194832d16653b6e4c68e291f163b6c43187d9115e51f45ca834117f1549e29495218c6a467276dc7011a3e3b6c5c54fe186ea3f843ac55179e522232a8ac05b00a613526e6cdcd0695543e02d83ccaa0332145db903916a953ce04e944892db49f41e484d4917325b445c8163137101ae47188d300d626327ebcf751fae058483154ed970a0cb468c54e7805e5d12a72c593234a176430c54d989e2345277bcef7143924265fc8b1f172a2a94643890919c9535e5498c7719a62f9cb848b0ea9632b2c5da8121148952a6a548aa4a87332fc554813b1731) (ReplayFast.packedGroup 6 0xeeca1493a30e32001a451c7d302b2151445189a921ed228e3e9815909de3afc9fc975f11463f346c48e6f2951265618a82d1117e265486cd0d90a0544be1f19066932b0c5416888bf00de21942a2972913e2265487bcab726f25634b7783cb1b6d265618a82d1117e01bc43297290a8a08bc11682a1287a26540d290f70cda4664b77916d122d43de99790e8917f023400d808b017603140bb81fd24c20c546db899f117d428e2f78d1ca04f372c5664c1b980a18cc313941118353dee29680f69d7317cc58a44ed99422f746648cfd160a13b46154eada8de3284664848316f633dc5ee8cf10db20ab475649c1985230748c28c1080df0c54168806f1382140a1f2c65506ba1f4c9ab8eb908d61a4c9419179083e01749d1435d8caa08b42c690e906ba0f948db49c1862a3dec4e090a321b21f4c0d590f72646409c33083f0a1ef2adc10094fb2926267cac050d9845a08bc1c88018a1473dec32a8eb9204f3b6c23592830d253ae635184610d6644ba4e0cf7b04020c5475c89c1156e54e4aa08dd5231254c46af94a69ef75b249ab4eb9844e3ae4baf955d165a38a44d549c1a87a0c544e087d32706013c1ac94291cfd2706116822f20ce3dec00c945b27ad01be18a82d100de20a6019803126ae163c85147e59ae239ba037c31505a201bc2778dfb13821e7455b847126e653ec41487e51635270655b831505a246bcbdc847329f64d9c87b92d11382479c90181191b6e267c50e4dfb956e3dbcaa086c51add270634a90f70ed64362037c31505a213bc4e0858d0b3608c402e805500de3fac230406fa8ee135403749c189de0c5416894611bf608c43e9805d00aa126435f84d5138137ee18a82d109de5184813435d88c20d747e58dfb23d5409e833852d071a409c9eb5461842a08b47e588a328ed50ce637837518554a1678a8a92a0b30f4c82c44e585a21afc113928483bf3b6427281df1fcd506687f8be721062e129c8cb0f21fe33c45f388031709258679a92cb12c219944a0528b961e43fc54981ef2079262e372898b1adf54e4a194b4197ea2d045508b1b1ade3382907d49514ad1fde4ef86e50fed406ea6094d89fc355cc52b4f2d891245f4270952f2609262e2348bea8fef15143fb8f2d131534de3188d36959707d4565480383ea200a5dacbb517a932ee382870714752a96a30862328e106de58f8aa51976321c09081b7241e4e7a71acc7f190a160c63f8c87190a188431b8e3483e741b44419455109652045f38d0b03e634427b7cbb716aa2dac84140fb8dd203ea69dd37b136e4a2a3cec79d20f9066615a819919051e763ce83f10eea03543308d3a848f51bc75f8be71a1631dc5c28fe11a22547c36c82ad272106661238198993f55b4549482fa8de220c417889e992b334c6548c9f0a5633c24d5d46f110a1c2c42687cd2035265e4d580bd132d31669fa85b8804f3afc7148885109a325438587cd18b23dbca0c8d1f19762e5447086d7055a009aa0cd169162a2e2c67b8325253d3dbe5c28ebb0c8532565f78be722d22fe262ccbb716aa3aeca80482f903220bca0c8c5915c621145774c5998b23dbc4228c9498b3316463189cb18dd50665db884517853fcea378d1f19762fe46438d15172a374423e8ff2a0373744a0a901b2831374658f8bf91d522e546e88ce4a03745a480d956ea8335054a0c88e1161d327ea608c9ea8335054470901b97ce2e1480d8cd2a7ab3afca3794d728a24f548ea941911c22fbc58a8c7f2e12336aa28cb1f154a07bca2855a59d7e38a4a3793d929ae01b4af78882a7ab535cab785eb17de31fc66d9709153548861f8879d27a90e6e35d9221073616e2ad0cb1b17ea33846429709154146b68e991ad1e6d567e9678ed90a92198c19c81d90ee95636736958ca8ef38a475f946f286750cc737d54b09e2221ca3b87bb1cdd54cea99954b294e423aaccc38b1c5213bc68194cb0d8656644f3959baa72529aaccd46f294d56363bc86771a75561e00f80a2ab0b2f6c1928b78a84b50941f5959101a63f4429041378d8604da74ed48b1a313a5e3538e9c996f5564a9c8887196e4a3c77f8e972a01274e5f78b151962336c5c589d318793cde32a8f370ebd2b1e5ea81f5158d559e5f78bc3174e2f9c5fc8e71176d54ae6588c7f05ce30f2a0acbef162a336c80d8b8aa097505462344a3894631fa732d46f186a2f9c68a8b0f170a334ca608e65209553065f3832517095246a9c8c35161e43fc13c460d986230d46888be7161e334c87f819b07a61832321cd1117ce190c5c250ffa1fe34427f0cfe117094a7661a8d1117ce2c3c5c28cd313a632a27f0cd1120722f9a78dc2031e3535b661a8be7161e2e146788cd3013a35b2662c61d0c2e19b48f549f79a364f6c66249bb84024a724becd032a560804a9c811d289a3f8494e49778dd20c144fb8724923b27ec48e896512fa25dc4dd54359a0654ac08e944d037a4dca7f0d5671a052afe5568325157d3a7638287070d52518c5cd8fe11755278e9fc946f28663afca6b8daf1d3a525444f951f06ea528a433c91d11da25944f189bb03de219a73fd3a31cfe18726d7ca57153636bc531515589264552a0ccaa528322a6a98cc48f0aa250d4a128fd103be2f043bf419982ee0662152cc09013a2b8a143c0bb018e0a941434199aafa24744b281991285))) (q (ReplayFast.packedGroup 6 0x1f9416790ee8fcb01bc3b38391025a23043f2434180de0d044c084ef09fa1514bb88e152a2a04c24c0c4fd09de0a841a0806f0a8a5dc43b38131136e016412184be868313f403782cf0ece01bc27789b726f6090c48683410f3a256632a94ee86831d9c277806f136e090c486937b023a51342308340921b0a8425f48a391462b8a404c38d00290d0655b920f10122d044ac94432d62243412d834115992436775890d21f1256688c8ef1121b0f4c0ae47e585422adca9c95590fca4622460c2cf00291e8e1678d868ecf0b2c0374643a05e3ea40b28e188ae343641ae42ff97de2b3492a8ba6832733c40fa8b0e82bb2be404e8c1e80eb46244e986370d0a21c4439885b10aa0bfc6ef8b3480df01bc03a82d11632064c27b8ebf004e057455b854f8c860f9655b906d15f905763e9865507ca3a8c4d48557009e05740ca91bf0a9e480c34940279d7e089cbaf846715da38a44d58d89004d119ebaf943d29f60c849fc8c391b121bda1d2cc390ae21d9a0c9c1932f7201d41688b1903260e947d8943d044e01bc23382d11f6208bc11688c11aae1e8c34a979526962294a32890c91830244a7e803127851e8e3b596b31be62dec0ca934b01e2473a233cab72ab2202476f8bea874b13dc0374193963201d4168822700de064c6f78b13074a44bcaa082a117d635c48be419380ea2c64168943d00de53ec27b819306430a847c98e7717d5064e1138c39032617f48f0898112b1064e61c82a1032635cc37b4193987218b437a8893112e1e8c3f0846680eb01bc03a84fd064223040c98223156e41b427b8ebf0c862bf664a8afd03ea1c6c72a8bee914f41b445381f51ac61c6a0c9c8c100de13dc75f8193156e32de321822b196d2bf65ee88a7a1ee33f20c9c06f00ea13f419088c109ee185c453901b05923a8c294840d0caa427c0c98afd20e22faa57ec6551872484c4468afd242a47ba57ecafd1cfa2b120c9c1931e85427e92c94370d25406e121973b043e3f2a065d6ed03ea14a40658346914f195445391bf24064ae42a786928c2f19541b986170d6646b2460c3212f7223026abc1870a4a148c2ab974891830c8480d8fb1192a0c847d888c129fa163c1af941296f7153c6f048c180de01d427e83212036355c7d888c0921b08bc116909f27852306a9c95590322064c0bf9569121a08b411794fb11825acc43293c30236065c5bd81f506961f643e28f3d2a012436a9c85b50d72129428f81970a522dec0fa938b121a358a6abc4fd2d920b246c39325032e53f464a8b7b03ea1454294939b2dd92dee5bd8cf71aae2f7280dcab71f63195440cc58d21d220948f5963304c90c86037807509fa0a84190975f10322f1c55b9541283254e480d897306e204da5e3c8192ebe0a841f18fb1178e406e75f8d7d203608ac0134fb190325d7c61c86f5111a0a846be8fb0978f1224ba28193005e1f4c8d14819a7f22f1c27b8ebf2ace1c1c441901b10962064a22952a978f5d7c61c86f5178e22328d1c2430eb52f1e36082a11afa2f1a190c06f09fa0c8455b954109ee3dbc3628beb22fb2adca9c95412a9607d494d91b081db0e340764e779f2622fc6438ea917f23404362929e917f3e4c45f81f51cee0d2ca6884510fb21b144c88ba6917f2dec67b88bf18550c861648d8680eb01bc03a8321163235b486c84f706bb2adc1ae50f799ee3e5467850d98caa11ac86c8692a05b195481690d98d1a5a743b580f91f7e468a6b6cf97156e25d48368d6d0d8613b43858c95216b1f848ef4f978caa1a8c3598fcb0c2e3e5c95c84412e2e157c01980d104c90c8603a97b906410d761ae8c95959a2aec26f8b1a86bb25d445186c506ba189c64a871b19923b965bd917719ed32565e88bc317ba14ac7ad435d992a2fd2190cb1900de01d41ae8ab72ab2202427b82c92c66090c5f588a306821b1464a871b04b633245bd8ca1064230aa76fcab7068232546e5825b0f62481c9478eff230e591c5bd936f16c5325664a8b9086bb0d746c34e6f97ea325667091771a390d065f78b3517a22e9c5fa823707a6027485a92591dc901d60378075068238a458c84f71d7e32545e5c22b13551cf6714946f1ada1b0c385954b0e7a1f340fa9415159a438c55d4b1989fa01ba3b3d3f90ded0d0661c80752ebe0a843b394570dea1bdc44b8b190fc218c41a08b828ecf18b46be8bca8eb330e437a86f7111a1c14353870728c621245d5875917350e963b38ce5074a558468047678c5a1d9c5f5cae3159a2aec36286868ecf18b4a3788a30d8a20bc442954b036a1d9a589d007156d119e23391df138356141a2499b8dea223444b882b0fc22b0c37b862d0c66270203ac2c900e922fe11b809d1dbd228e6318b5518fe45dc5db44679572266c589407580de1e6c27e8d87156e55044ba918909ee3dbc362870b2a961f34a0a80750c6e17cc43a4075a93a33f2037c8bf00de0c541688227114601d423387d326ae05645f58ab71a063534737917d0a0539be55b8cb718f71224ba2958907d52fae32a89a92a4a140a4d4c7d32749119e16890d900eb151423387d3132a11bc3ba8beb00ea553a4cac4ef1c29119e2a288650a3e5ee43e48c7b1c2a516423396ee91470c5416888bf00de2654baf88a32aba26a455b953b2b36532a4d4d75f04021f4c0ac850312e6549470983c9078a) (q (ReplayFast.packedGroup 6 0xa5426c8338876b0ed4332861f0b261b9c93484d1299248fc117839a8a9f0ed4332971888cf30bc4e18b3c8097009c0258b61156e13744cc404b88ce153c0258ea91a3e2e545fc8ee72025012e233854f004e012c6e3862d0a9a185c5f5404b88ce153c013862d0a9a2fac15086e70c2e123cb1e88bf29f6012c3ad461780ea228ca3781f50d8a552a2a7c4670a9e185c5c48ab925c22de230bc6cf2426225c3f089c1068a0d2c1928aca8ae318cc5a1454f8a9e17f41508d7c8a9f18b42fe94a48a9b1374013446789c6009a1a0cacd17ba2f9c0fa8e68858343cc5c840cd99e22c3c5c28cd303360332123cbf90bf22f9a114c6c110e9009e01383410582009c1148467048e2662233d2df156d101ea528d8d0fc22b0a114c2c10452009a1f2c6b910ca16e2114c4fd04510e76a9c84f087332fe458f8d2519ca096c0cd900c845308a455b95411ede1b144c587f71add0b06160802706831f04abe88de85ff16042fc82c38456521a160c4ef048e0b0427b82c285c313842c5839d261d0b0e150831504024de4a98904285832adc123d2df004d08a643c854d0cca56c419c82952f1d066623e8e98824b04945c58b3515762d145b785ef033655dcbd841258b021b14032812504520ab40cc88690f8e5052114cbef0bde3a620ccc6c50b0637243de90e2824b2e9c56c8c3d22ee307a076cab72dd60194a9c88a32a3a1b1446080ed0b0604945b18b3515762e545a28dd316dd04962c18125055a08a443485f3033103b661e80ed1a3d08a611b85830ec221a431b81998f8e3742092cbef17f2214c6ef40ed9b4e505203ac07517b903360fa87c280eb33247728b0480df30e40378075019a0ab48088ac72f3901d603a8b72819b0334909888b0f760b8411b94851611033667589c317a901be61c8bb500de01d655a8b69256e2d6a037d21311161eec0378075064a2ef203ac895108214ac1928bae80df33348718bc880cb01945b186d71715019636c86db1961009e06680270d7a01940378ab700ea03b41ef96e507320d02076c0270d6e0334032806f00ea03b455b85711e360b140cc40ed956e1af407683df2dca0e644cc40ed956e4e44361906d179501d60378ab700ca033401386bd0d6e58f415b840700ea256c2379343057a0b1416186052ae2320c049927d048e0494ad0892d0b021eb203ac027080e01bc03a802700de2adc15080650d7a1adcb1e822901da1adcab88198845313cc18a406f804e1adc7dd86bd2c7a0af4161890c80cb033401386b700ca08a455b8c3100de0bfc72c82c106833afc2a742c1956e0adc35e974528b20b04096895c85ff01bc03280cd1ad901be0328229156e54e40668c312ebe4e4403786c3026e221c1b8928f1dfe0dd4a80897309ee25f2114c065019a009c35e86b72c7a0adc7dd82a104525d1404882ff0682119c25f4341856a46341c0897285ff2f1c18a422980ca009c7dd80cd27f25d7c1d2873d1d5901960668027080e019455b929d118208a42f789d2845308ac6ac82fe80cb009c0668fbb05425d7c032911e837b513401240ed858e12fa032c0cd004e3eec9fc975f05420ad420386b7296217fc15b81ab0d7a58f415f831509e63afc3ac946f1fe639948d8954b10ea422482f90bb21ea405c0728429045201940c140cd804e0b0c01386bb0b6901be55b806f118101d627e8dfa80df46247c989d30be601d2013c3410ece01bc08e81bd07ca03b475f8027019a185c111854e8c2f0f94076806f023a1d9c1a081bd004e033475f854f20e2195475f895d0256049c4d493a304aa46b4751871d0c2e53046c091b08c2f08ac6b2919e819b2adc1118ab70c2e5ccc80d86551872155c59f86f91b1635ac6c190110b8a03345d84557a97e484c4468817108a18c43198c0c804f03b41f283410ece01bc01385570542140c0958127101226622abc0ed06821d9c576855681db0f940de83410ece01bc0768fb12f722adcaac811d12ba04ac0939539132e1f442da87e5845a4f0a190cc6f176e2d545b5880281db1f9419080ed13333dbc64a86c522f90c86a2687e522a60c823f2cab701da155e61c8557054235ccab24557987218b490988970fc20d2c1a289c10c66266a1f2c1bd06821d9c037812d2e4e1f944cc85571a9a340c318895d04460f924aec201023a51347f089bb2b0254c404e8eca8aaf01bc3b38341037a1f94270812f02522adc32a8ea3231a0d647e5855704c625724cdc1f5157d26662708981825e04a43e889448fcb0a843f2975f223d202625f973b2e4a4e8a3f2c2a1025a1f9455b95392a8235c4a9947e589c246341168391002906f61a087e5101206f42b88d6c837b1f94bdc81bc91832adc5c88e6f163506f61a087e500de3e5c0de8ab7123a04ac09387d1059e16d2404c7e506821d9c037812d037a0b3c2358edb269a4ce434997251c7906f608e944d1f2e2adcaac81bd13751f961a0876700de04743f288092ebe3afc4608aed1c5220ba460cebf27f23a5c9c0882e90131f941a0806f023a2304093898110122adcaa0899890135ed42cc91af101126063f2834100de04744c08f93133320bc36288a2930301bc460812702561f941a08ab718721634bda8e091e0208b466293e9079e266a460c7e50682140a3f2c34100de04b43f288c1165a5662460d75f289a266476a47e580de) (ReplayFast.packedGroup 6 0x48dc2ee876f0e421c8c856854b09860be4175967f06860f323e3c677004e0e4c281926305661ba435f82170b26497c83589df08c311a420b84d524421df4b77421788d2105c4b697330799001633b83930a06001401382b30dd21afc1b187c7042e11842c9906b13be0fac281925f24c653ec3e982310ece055c00d804f064646643fb93cf0aea214c03c93731172478c56c8c1f2e122e9a429c8d5280a4dca230c0270dd21f1c10b83930a060acc35f8363000a009c37493570b3a11843b047c78726140c01382b30dd21afc1b180050f8e164c3fb865b1bd61a323fbc6e90fee20e603c94510bf2535a3fbcc3112ea3afc5f694d72b424754bc647c7804e3f741c9850305661ba435f83630cee00143b0895b1bd61a8cae591fb0ece0f3494c96fb0d191d8675f975f27f22fb4a28946f29ae4f546d788630ec21f64a824677800a009c37482b30cee48dc2ee876f00ba4c5a33bc39307760f240028027056619dca9785e30cb61f1c1c782a104621d6a3e3c0270dd20acc1b089570eb119de00280270dd219dc1c79395072619dc28183c50792009c93182b30dd21d64346936520fa19546dc96ef2ba519de1c983c9004e1ba415983610a06001435f836312ae5df400f859d08c21d621c9c4af004e1ba433b9237000a0acc1c990e50bb208c43b747ad817e558a3b7c0271fba0bac9f146778cee12ba3b3c6e906161a6696a87248cef009c3748677042e00141c982308cef13bc2578d3907920e2c1dd86770bc61d6c32d82a08cef009c25793b30dd20acc1b08201000a1afc33b91fb0eb60a843b5969d18f63de40ab855f06160c8c7a1876f160a03dca0246778eb6466c15045dd8bb2594a23ad65307ef59fc3914005804e0acc37486bf0b2241a48728005206a140a103c91d260e5292002c02705661ba435f858d20d200144a097b908e9001601382b30dd21afc2c79069000a16c425782071bd653bc6ed95cc840f009c00282b30dd21afc1fb83350b6212bc11792630352163c2c6906900660a842ee934d22da25b493083cb07de02ec06191af0cee081c3d6807928a2568434c8f8f1ebe1d9c0d78eb68f5b25d430394312b41181e62094a48bbb0014164938287ef1ba485b4005804e498c0d482b30dd21afc2c7858d20d215f401985bb06e20f242ee87ad0f3a4ecc2778deb29de4d9c1ca86352d6636e43e8857b023614a4099800500f25684a8e955928a6127c40d881510be20843039621097a3d0c832400592ea0014ad0951d1e86366a002d4a5000a3d0c1fb47ad8b760f243ac441d819219da1e9ca7d07a6295a103c72328f23762019c033004e1ba48e94033804e1eb401984890a06498c96585450c2637ca019c0270f5a1f1c8d286e9296251e400f802f0066098c24c84a70fee3bbc277902d1072107493e80a3252a081a20ec08f083a107c34d9205066e4f8a41cd75f2aba0a8405493f9100651bc77b953109724d1a401d3f9080d1fde27782008f8f023c01386e90f86085443294b08f871ae42da47ad8dd25d34baa866d27c51d9e3b385f3013a311a3b3c09d18791d861158b0e8eb30a843ad473d9d7e46c238eccf120da2c3c9728d108df32d44373c7d906891a6675c8b1e84eb09d4afd83448d131b14a688d7a8c3f049c09580348c075ccc30146178bf2412a301cddb0c35080e10191c68bd3227ca518e348ab34c4c43d86c51aee350c1fc8c088a9f085c783401786ae005c43e454d956e3afc65b454998de33c467e8ca1286639ca26cc5f91a49134663b85f9190d0ed68518d108763216c43186c50d3232145b5860886832fe45d38bdd17a22f0c228852b0d110c5e02a82a885ff1b949e695830e46177c0f383b082bb18cc3168ba480975384b864027804e13ac0254075956e3252025c0271f3e009c02580752c2e136446f40758a9a012c01386e705fe2adc451815d2b3e080403a8341156e0c54a3c91ad062e32521a0c315148e2b3426881f50242090c4db8f3882bb0bfc55b8975062a012c01386e728f23b141f6815d040201d41da91ad2ab20d020aec2ff004e012c76283ed156e0c5437392cf1db215247f39725017e153c55b9479235a029c460825b21f2403c77590fb0a1205722a7cba717de2cd45e88bf5046e0f4c86142ff8096009c3738f371072195417f828f08d61a4a26cc01b01760314063817725f222949308ab7062a0ce44b28943118e23b218ccacd29d22f7218bc20103ea3fc481f8d5f03360c5c18c8f3b19c113465f78b35159a07d48b943b5974e2b345e88bf503ea41621a0cc95040207d47f8903f1abe0c5ca7442ff8dce1a8a160ce2301ee0a769ec82470bf22c3c6788cd318ee407c549429599b62a6c63f8b15203e33da0efc6e7091e1544bd98725053a19dc2ac84432f21012e013804b05820a541da8ab72a722a947548b1f1a2a1b0ca748d0109b63aa40ef84e712110b062688295004e012c1da8aa52a7213641a084dd1d7e0b0487982ff170913660138ed909b60c8c75f84f0852b134414a804b004e153c26c89990b163f5469682c70c0513660138ed909b60c8caa084d88a9f134414a804b004e153c4cc858b0c060ad4232454fadd6009c76c84db06461366a9c91b10d8a3dba14ac04b0b16009c3738665259243a47d382950bd113460258027156e0ed62c98665259258aa14ac54f076a)))) (q (q (ReplayFast.packedGroup 6 0xd0601382b30dd20b2c254820a84a700140978129004e00b437482b304a627dc1a193cf0f824cf419b83410476475c277855e8687001401386e9005a301c1a08241095248da1a0c02705661ba4002812905965a22129c12f025243c4351402d800a0b3c01685030686094c1a48005005a009c9318fd10682498c11e89b726f61ba49658f352e5238342e985db2102117ca874341800a009c9318fd104a60acc374802d06920d041b0953b068647dc9bd91cb0bb256c4191828686834dec2c98de529310c162818027060a0012143cebf05420a1c07b87aa84a700b4281802705660d2412991a511ae0014016834086c3162c9cb85b884a7009c1a48005005a26dc37482b304a6235c2818341a6f625048e590690681094e13291f904a50d260138005005a26dc8728343804e00140168503060b1ba4159926311d61e62129c25306150bfe2c6939700290a1e1ce839884a703444754221af6a46bc00a402d804e0a84002812f02521ba415984a909de00b4a97906920d623bc11891d70176031427092610abe1c842ec875a805b009c15986e9000a12a435f84ad054204bc09482872ebe4e5417f942f0442094c015802d0b39088601386e904420a849a6802484a7009c00284a9050e0acc094812f05425d7c374939505fe12b435f942f0dd2094c0ab898f066a48144d883cd0146030cae542ffa89a047437482ff0442009217fd3f90dd21afc1ac90f1133a52944334287804e13bc10082b30dd2001425486bf025e04a42c687d10442024401184e1135e4c1c203828684a71ba406883372511085e014802d093107ce07b8ba2836f1ee481341359d7e218c3ec883d068a0c8c59885292dda394450e4033a6ae4d42002c0050d7207cc09a850309120bfc24681ab004e080401982a1036e52ac3fd821700f20e642fc928a842f001435c81f3026a140c24482ff036e52ac01987fb2a7625d4150848d0356080410b82272aba1c2c3d290171ec6094c82842ff8cb60bfa0dbc005026a140c244803303e6235c0db8027091a06ac23641b7800a04d428186b9128904d60f989df004e497c9318217044e001435c8033060a4d5c3e9834309de1264234828b2596410479a85452dde18d432d83231be607ac901877d22da0f3c1a482eb026a01e4a9c8ebf1e9e2484a6c84d9275a53340db4349a4c61ba41598e9b04d2118209ad3332a723afca6c8135125634921a1c217060a1f4c9ab81f3000a00cc01384ef0932235c4a0430583e652ac002821703e6277c49e8033044a009c4a084ef0dd20fb4620897529f61ae493188d105660b242d9830507760f14191942d0c6a1c7c2bd81eb068601e41a483b10fb10d0e62089750542181c2ac9450844b199487441f3800a0894281848d0912085c11386b9004e0acc4a2834312ea0d84689975f2aba0f7c0f9436192ea089c6188361180e4a5c3b38323091601e49b9860d0d860e4a245cc3112ea55743b0871d26e60e4e3ce84ec86c330c44ba975f294a55740f94343804e00cc00286b9042e0894281848d0dd20acc30c866d072508961128217004e1ba415987d306c24104920834286c3085c11280050fa64d5c2778498853331044ba802306c108960028217004e1ba435c926311a208b416486b905663a6c14c8240842f001435c8033004e1ba41598fdd0f86085c3fd82250402140c24484a728f225d417f86710cb60a84a9d846d0ba25b9c936844b077e4814a96833705de1c94294869900f2122c94246998402557446a92ef04a111b6150846d00f21834245c5f9073111b6a9d82a104020f7c30693730d8637321efd53b080d089601980050d72009c10b87fb0f863f74159926324be277c277893d068211b48208f350a8a0f7c24b82eb01ae37cc230822501424892236c6b90ff624f41a0846913be497c93186e90c0a1df42bd89db082e0eec2ef8635107225d4a9d94a528a2535cb0a95a0868325043fb4217800a009c3e186b900661ba415982170a06122c24484a7091a0d04b738d132ebe0a842e88699297a1d8c22e846d252a007c401833726a5200e9f196530ecd1d8e20b83cd24da441a34cc5031a26180c30e83cd1da200922e8d34d1e650d0600282170a06123425384890916009c3e186b900661ba4159866b186225d41a08c072b12572c3b183cd0896174401180792456183439286c31f1a13b22e8c027000a1f0c10b8503091200cc35c848d091619ac1a08c07094e1d8c37482b32b12572c61882010ba21d8434c93728ec70f2c3b186948d331ba41e688d524561a623e3cc3d18863e545d3479da9d24d1a3b0c975186252922e8c97506c3529448e434192ea30c4100975f100655741a08dd5114e4d1a10bc005004e1ae401986e90566498c3b084ef08d2085c4b683610f8e3f2c2e8879d1b725bba3e3c0270dd2001435c926311a23f7415987c7131e0bac3ac47c7804e00cc37482b305164fd401783a30eb11d8601386e9000a1ae43e182b30ec2301c4ad89952b9613bc6f59367053e03c41e6931d27e91d860139263000a1f0c7ee86e909de1d844a092cb20823cd433682eb23325bbc94c87588cd718643358e7e8447088c86c4677804e1ba491b96530edd152e3d6855f053e03244da44c38152029c00e8f8087274a5c1a1c2c92d11001601382b30dd21afc1c9850324c619dc3e38363000a) (q (ReplayFast.packedGroup 6 0x223437a86a10d3e1b34a438875194d01b635f93950a425b9425285550142035a019c12d1c260b844b9402d837a0b3c0de802d215a00ac01380050566080c2ec84f7006600b40158027056600140de90ad04061764374830d0ba6199427b821712ea11ec3378635047a469415080fb035216cc0368371029643540ca832303d648c499f8e1d0c0a310496d822900f22edc3448e80845331041508d0f0baa0e62101c30d0dd24f8c3908901032a15d4101402d804e001418686e925fe06f401582b3005a01b49ab84990452006c9ca4229804e0acc0158005061a1ba497f802d037a01b49ab849905423acc48b406d8b1601b42d941bd8056009c002882d0eaa049c1508229037a08ec8d282c111010a1e4cb8e450dee1b344c141bd804e0014186882d056606f2114c027000a0c34374829d056603ec015882d045208ec09682eb0c3e0d9c1b581270eaa49449fa836f0cde157c39283231c123b3ca9d91a51fa20a1a175c0c9042e157c2ee87208583022c0118024853b13f40024229804e0acc002830d005620b40dec1732a1504de902841e805700ac27580048057009c0b7802b2482084c86f402b804e00140b7829b061a0acc07d882d1fa204b408e822925a61ba40c4817321aa082c19a967f08f600ac0de95d70fe64814ae583cd06e254ec75f975f1e9654e409b90ff0bd106f6150975f03790a6e416812d0dd20a6c48087232ca6388491b429b861a0acc86a820b1c4259fa114c16f004e0acc002830d01f61ba41149241045a4a5c11790d52ca6031c06a814b0e5246bc3e890a7092a1afa114c027000a05bc4168755024e16d410fc21f0fa2031c120416f800a0a840b741fd8fa23f7a0b7c0270dd20acc186830702fa04d6186891680db16c49fa402d89ee00160368341000a009c2658027000a01b409a81fd0452469446b802d053a0014036802703fa00b40b782298dd20acc2c593011cc24e5c11785b883fb001401384cb005a07f4114800500da04d48d288d7058108a60fe802d053507f6013813500da00141599069091e469411289751d9e361405d80c50046487c0fe88dd2b1652ac31a822912390a76a9d81f3053a0baa09ac06d000a04d432d95f2826b001401384cb000a01b409a8533005a0a6c160c3b305820bae4ba8ebf2a762214426840729ae5e34ad0429b80da009c0b78004843349f43ad416f8dd23e7ca3c92cf1db219948d383232a760a1a09ac06d0c2a0012036c005004e1ba4036813502de089c10992972482594c06380d1180e3b643bf855103520864baf839c84330acc9bb8dcf02a24bcc7f4416f804e04d403680050dd205bc6038241136e48dc7ee82eb09822cc20b7c16f026a01b496982a12ebe08644db8241018249ac0124219804e01b400286e90cee3f7417584c10e4905be013806d02de301c0efd633048105be013813500da0014374816f136e11d20b7d2d3004e1ba433b876f1fba1ae4247849109260a6c17594890cd64a2209ac06d000a009c37482b32792121c10f85dd07ed01b609a82cf026a00b44db937b03be009c03680050dd20acc10c914d0b3a006c026805b2ce605bc915971e843300b409a8027000a1ba415982cb060e0544098805b0b75077e013800500da04d437482b323824be43af8f3107f60c8c0ef82ff04310a5631882c284333afc1c242078c6252920efc2b32792166c982406d826a0b3c01381350dd2081c036802d229a01343ac406d840e00140ef8135040e00b400284e30f3625d408e944d1882343c9ec95a100da26ec2f986372a6224aa103c027026a0014159820709ba138c10c93c71bca4c6210cd75f073a4f4c2038348840f001401386e909ba0bfa0b7c6e92c92134c1854135804e05bc603813523d6089c0029133005a1ba415982071d7e1f4c9ab81a70ece0c8c1b083930a9e123c4ba821900f241b414a4219843241b437c94d6843325d410c933287273afc002802712323cc46d18385a80a535ca3788f686c3009c37482b3259e19542a784c505920c1a103c135000a05bc7cf8206868754e41d886e6840f009c002838500464ea4bda8a01040d08666aa94a4826b00140138f9f02de3b14603813508d6086430292b50d290866235919a826b00b410c8ebf000a009c7cf816f056624648aa8c3112ea1d9c19184e3026a01e414ad4d7063217bc14a413592ea30c41a194d70f8e04d4a9443439862343a10cc005004e3e7c0b782b32c6616d41a185bb078a47fcb59869482df05bc113802d004e001415983612ebe0e4c271839d278e371c10c917e873b4f4c78c95a4872705bc1b087d3044e00b4013800505660e4c9e385510ece5ecc19b8bc1034e5efa1c9d3f92ebe3c6427195a486c305bc013836100090e1615993770686373a1b0c6e905660b241818307066a13240a884cf0e424ddc2c6841c82df05bc3ac8299879217420b7c16f27f25d7c0028f9f005a0a6420395a5069308aca6b429989c600120b7c005004e3e7c159829929120d0c698816e8533009c0028f9f056616d41a1858d0b2200147cf829923fe16ea1a1c6e91fd205440d4833706150c166cc868e84a716c4257402d89ba0016013802d180e001412989b7060a09041a0c65b22e2237a182c30504a7009c0168c07000a1ba41598129025e094c16583851bda25dc19b890109de0d049e78f2d0a95) (ReplayFast.packedGroup 6 0x465445585c5129900be00382c5062a0e042d14015800e0adc15a8ab723fe0052003c00500de00bc03d8005000e00bc0378f8b0676263409280311d9e16d435c858d2ab253f41a18065219e2e64b2f908280cb01944c681370a3e14a490b9275115e1b143e29500826f26347c588a30d8a46c2092c2a11f2601d66ba91b0805f01bc003802f000a2adc050807527da049203ac00500de001c050801d01520cec0368d4700ea5952092d3f9024902866c38ab680df001c0948136800f0014003806f01423b3c03d40a180de02840038ab7000a047476781950e0200b49fc8e2e832b408c79086c12426223440b88630e0e1aa42508bb883170c549fc833b1e4201aca5d406f814251340038005025a05640378195035205bc0c5833b062a263477c8fc52e82027450e886d157505be5918c4b287204ac0b741a98352001c0168ab68353001c050806f091204b418a82a1156e539425f41959b0e3af41c48d1a83172cd45668a4717ce2f0c5d3813b045605be04e8e9e826b2ff45918ce9287204ac0cd8f8680df001c050806f0269052e32996c32eda5cec8d985e2826b04b408e800506760c5409a898d193e08ac8464135956e00b49fc8f212dea5592037c0a11e0201ba050c007000a04dc76780a100f504ae1158d1881430284092cf21067601acab2870101db1c1c6b3822b17d101ae1ff88d311c601ac75783750e021c1c5d440a1956e4fe4016c6530b261a3c41294f1255d00ae8748fa704ca03549f24007805600143788007005a028407680fb800a01ea076c0051e420cec75f944d023a01b46a385570e161bdc3f09271257a4042050c0050de2001c0158d872c6607f4010805b07ca5092016c12f261e0d644fb402b85a204d40158005005a01ee8388f8b131a1cf2016c00505a204d4015802d032a0b4409a8005067600ac0368d47167e00141688135005601b403ac2f7204501b61ff8ced11c61ebc036947506ea2452036c3ff19da0f444698e2711c500b645b93f92ebe3afc19d8f210dea22340168d9310c500b61ff822b1f8d00ae1688135000a00ac6c38bf7156e55644c68075068a1f6479e8320800f03ec003806d005a047400286f101da01ec050812b0a0503ee016812d000e01b407d8ab7286903ee002812f0de203ea003c06d005a047400286f100de001c03dc55d06762adcaac898d10023644417406d80f600b400296f50de213bc076806d0256028455b94ed024a11c2050c359014101b600286f102624dec026805b239634ec35f806d0c064ef2076c02d289a047415080ed029604ac0c5880882974fe4baf800503565bd40ac8b0b13c503ee1ac8c9c80f700b400286f100de001c7fb80ec80df04bc3e884ab0b7100b60d580050de20b4418a802b005a05bc0a5806f026a153407d835900f6017c0cad259286e1a520b7c02b000a1bc409b800706b900b601582d1062a06ac00286f1005a052c03781350a9a02841ac807b06b2184484f805e80df0cec1b893b300de41c44c68f0280df5bd403786310bf616a20a5d75f074a22da016c0050de200b409bc2d1026b13dc18a4125aa3a049446040fb8d7e5a5430e40a18d7e126471093db290501b6036859b0c225aa4a88406da34e5ac4a88402d800e58cc135402ba2f60b4200dc5530c424dfa003c58d18b1001600284eb00360d040138005003600ac01680070fa61ba4159830d180e4a5c183806d06060c8c07d81a71c264d5c72c95cb02e605f410780a10a9e11ec09a8137004648ac1e641379d7e089ca02953920da221442681372b92238468e413799e2064c7e18be6826b4d5c113837100ba0f141cf93650d1a4a0c31a841b079e04d403c83b520da50ec430899f036d04d6a02899f161e2b8c7498b1a8143009c002830d05661ba400d8c07000e4a5c1838173005a00ac3e9806d041e0c0c07d81a723d6088c7988ea306e653ec88680a120e2009c002830d0dd20acc4cf8b0f159a1c1c27240a186465012036c5450f9225041078774800f009c002801b005a1ba4159802b1cb2572c416812d061a03ec0c48173060e301c120820b27a211dc96986b91f9601b486a81851d7e4d9434694410c6a1c7c20d83cf000e01e41da906d2a72363ca1d406d92d20f32015c005003600b401584fd004e1ba4159830d180e4d5c3e980fb0a961c8432a854f09ee1262015c0270566001418686e9105a0a6c015402d804e006c0168c07252e009c37482b3000a0c3411792ff060e05f43f296b3026900ce3668e36805b006c0138005180e077c013882d061a1ba4159802b82e60c1a00dc00509d606a401382b30dd200ac0b791a511ae54ec0de8005262e006c02e8055061a03ec3e981a7005a00cc75f823d044e01b423d8137014201e4a9c84d12922185c96d40a1804e0acc3748005061a03ec0de802d035200ac0b793170fa6069c8d288d7047a00cc4b0806d0d7254ec02e805502563afc8568227014218d42ef872127c60efc2948517120210640ca8ba103d6052c9c58548835306f40b791a5004e00ac11d86e9000a00b401982a112c20acc834858b045e2414112847b0046487c29b88a50352047414341a98a6e487c011822f223a23741b8838d078a4b6c4b5898708a244ea0a5cbb3107a22342b786f50d421a7c366948719310286a9d8ebf014254e41d8945510e21a12050d53b1766))) (q (ReplayFast.packedGroup 6 0x125674297252419124e7a08e0502c63e6a248c06100ce39321b7c6b506dd122e8608431218d11d603c887688175acc0478a0712ca102c19490ec8817102c4fd415188ea016411681511b9d11d615982d1045a08bc0a890d088e351b42d9446d9a323a748858be6826f1acc09b44679da63fe47698ec11e5d054635c858f0dde486c0a8803488c3276490c932885771bbc15d445f9bce1afa20ec76b2d3a159a1fdd4ab07f5101e2c680cc87f711a4743838d18f90fde37a88930e721a0a1f6c63507cb163449443df8c5a17cc31d8874876b18b443a43b18e021c1466a43a384260e8a1d7c5b30b6a017486843a5aebe0a841d2431984260c621d2c6731c0e44fa1cfc6590d190e763618cce80db0ca4297806d033620c21ccc6ed127d0e4e42292192a7d0e260688156870b20749cf43818afa5a0a15dc2bb2dc507561d781d486e71c1c3818a4286df1ae435e8e9a86d7190497d4135ad4e04d41a143619f5614821aec86f2e1d0d664a88f128693127435386a9109e16b21a1c489282d0c860988fdc863b199c30c40c5856600a406297bd26750c66b2992c70d250c1e07a8eb085c3155433793cc858b46849e5406d83364bb2013c5fb05c21bcc0138243058a01b217fd1630b8a435a15ac4ef05690bde8d5952728b90bae294919c85c31a8434f8294858b1c2472f42c38c6a541a160d775036e4efa15ac3e3091213741c585152e5607849b842aba6524bb40d789d8853b0f8c83e429ba31a25ca03dc8e11f3a211a032c6f3005e01940038ad300f6308c0fa8005186e0a6c59e80791ff62e7a14dc6f3000a482c61b425f86462cc203dc007005e01943798005186e01ec03c8ad32556225c3f0825f180649cca828a4e84bf001c01780650de6001461b807b00f22b4c955888d102e138c60688451c4a04744168a4e80f700bc03280070de6001461b8ab7167a01ec2fe85f5186603b4617407b865a01ea003c25f00f200bc03286f3000a18cc003947519561b3411d86f684bf00bc3798065000a08ec01780650c66001c5a7956481f70f3c12a861c800f18cc032802f000e01e4379800528ea03ec588829b09ce541454a40078de6001419d802f00ca0ffc00396b304bd0a6ea3a80fb23be33ca11dc701281103ee36087d90fb603ec431406580ca01e4318823a850f4aac135c527112d095e2c9923a80cb1bcc002824100ca25fc379800680cb17eca3a85fb005e0192121c63128e9090631785fb047708ac96c422984aa590a112c6331845088e1cb93a0843f18ac9c6421781ca2242105c1c92221080e3698d9483fb07043a841d583aa509a0f9d3690615077e3798004837b17ec2fe8d1680cb18c4032415182a2082a0dbc63513a906a63198c1c832b163430e865721d1064e38087031971062e36080a1111a1bd434f95748143205c050416f84760c2a083c48912e6041ca0b41378d723df209ac1e5284d049e12a90e8824b195487440fb8d3e513a066c3e31252378c33d843d20f1028656b886280d70f3c31a8fa6805f3b3c05086f3000a00bc06685b4805f16ec1c6838306e238cc3798005005e361c5fb813501f601ac36492ab111a205c09383c529fa095c96b40fb805e38cc1c68d870b6a0dc437980051d222fdc37a888d0f8a205c07d9475024e5b1409284a50d5e065cb5c4135988207ca035c6f3000a01aa093cc1b0ded049624f8c0480d72fdc03540fb988a1bda066c5910b1e0c344168755024e187c10f923880df5ab495a406b988a5292018d7b5156d001e00380a10061019636487010dee4fe4618806500d618cc59e406d80da1c1c37b86a1058501b659b86cf266100c6002803100da1b243808ab70d8251d444385fb23260ffc38986352a7a01ba036cab727f203342fd806c819b33b403dc737255501ae955888d0f8a5e0cbb582552d8601aa036c5f52a8a01ae3198c2e80cb18cc5cf4031956e01ac018870700c901ae93885fb0bfa551468b4065a0461bdc35086cf168e2af48ad8b868063408c5f48b37159e2ea42fd915b0d9e1a9c37b402f9b0e03da00ac62d0ae1001e00a803101f600c40178015000e0aac002898d20e2583c7c5806509e601ac3618b8517ce03340c98e1680d71c2c93a83190f9a14a4a4f8669063901964c6833b20e20c546bf908d04561b82018d0a9000d00be0028015000e0adc5918c4b013a00bc68c812b0062322c1ba833b131a3b5c9d990928063001468c86c3189618cc5918f8b0062263427994e91a0900c60ac816f289a130c9d98973026900be00a8005000e0ad435d8b23189602745cc833b131a3b3c2dc82431a464ecc11b8ee2802b001c017801500ca01b435e82ab0d6e1aec018800500f61c0455b80051e421b0435d806b263e18d483d973b0c3101ee790807b0bf65c1c5f440ed8ca653ba03dc33b1e4201ac07686f680db1af415586b70d7600c4036800500df1c04b2a406d800a01b4938833b1e421bdc15e8d8080632adc0028f2119da408c037916f00624fe2037c06f202218c4319846680df1c2455b86f510ee223431a87c50c32095418d8fed09fa3ca4563406589ee00ba018d6c32e762722017c007056a2adc0028015005e062c9f68007056a1aec55b8005002a00bc0c59483062a0cec15b8159048601b4b998d811f8a42f48a18031062a0cec0368d81167d00c679090232a2e) (q (ReplayFast.packedGroup 6 0x8ac1b883488a3b15fc2f7892e8a271404472923288ef140447284770f0e48ca19bc6dd0a0213ec27a8a6109d229bc2ac81e7066e4f3c5218373145a2a5c36d82ad06461b1423e85130a3a0dc43ec87e11b921ac42be85b3151d156654287250a521564741834a8ab31f7c2a3c8412dda286228ece83068d144e973881f0fc20c8c1a244b98a365c5a238c08726b90fbe32283d687d31a0422b439fae7643a2198c24922c10bc6164802e85330cc4731416f8c4e144a0a6c6312bcd047e31080f72b45037635e86b502dd034e0488299295a03741f783e90186034c1cf40dd85321a54a56830701ba0244178941d0a3a12e408f93c10b16017491d92ad2d560fac221814c830f18cc5d3411f89720bc408f876b295a151c0c38fd108e1151e296969d07d511c62d89179258e52b406e969d07d64294b56813f24060b242388db70076129208fc187258e047a26bd35b00ed13462988e3889730a642da8bc10d1907ce35986bb03e65b52178c4b90b6a024417888650a4112e6a5686b90b1a564429044a59c9642f4126914a85b73a9416d8ee085e3146c88682f1060e0a6406e80910d1a4b445e085b306be017491f82cf235e0a7cb6d84d711390c1e14c80910d2a1a349688443178216cc2da93e5060e103c25285471bc2367416782c91ed6407482e88a11ca50c1e28d83070af5129614c868d1782037422185b30d2a16d418b835f07d64abc271809109f60174968840f0a5244346f0923f059e0b24378899f00f212865668aef1c722c8a207d2030af50bbe8bc868e85330a64a6d840f2a850a661e2852c84db44ac71f824d2161047e164830081bb03743af86dd00090376a5683eb2b22110c393405180a216cc2c7858d29b60f32028c52d29a90136072845908aa18ac8d8404980ce0224215927a8003057c9a683cb07920f0c00091e7215a44a477991232256449485880e5084a170c293813903e25a6c3f840018786057c1e4804d079609b49a680012136426476b9085212a424c69e8403094a3d2492e82ef0e9e41d493b85c30271000602683cb04da00048b591291a7a3dc40b08fd305de092c86940018786057c1e4804d079609b49a680e50092000469e8ef3224644942d387e70b7a170c85892d32d7500060af826d00f20f2414c8051000101260f5915f22c644ac782867500920d3c69e80831eea3f5c0da925d05de1fb43a590d7023e49fa028c051094216ec06e44a184da013425082ef04964332000c26d009a057c9a6800102c23a9c12582ef1dc509b602680512bfd03762d38403186901360af934d1df203741e583c9228e45040218403009a3d9c92e874f0ea649dc3f588130786452c8a1834f0971013602684d124c10146136805109a303c488b405184da057c9a68ef909a242349308051009a45047b383cb0786451c8a59143069e5cfa268c26d02be0ef68f3911684db0ef413690ad0dbe13441e193f289a3013c85686df0786179435c939484db0c3c27d815f02b209b425284d1079212842d383bd1d7a3522250cfcf02c23db2136c15f077a13441e483cb0dbe16f49a6835b1a7a0f0c27a80c10ab217942c9859704ce09b4250455982be26dc11f426da68a09b48829101295e3bb2268d12b02be07ac69e8fd7061e056225cc13906f617ac6de43bd89f60ef2252cf4902c23e92250d34520fd0ef60f5815f061e0f2c1e48159077a3f5c69e912a877b0b840af83c30be617bc8478d492b9a16ea170c15f27110566274809782b6056405f872e808b0ef49e04025800a009427d800527fe0c4c38685bd15924b7c1b983411d9e54ec15084f52972011438587cd012e17e40d2c22b2111025e5148a3f20722a3a022ca1b0e362912012c00509ea00149ff86dd068215641e1815f05324d3476792df2a76474c15e84fb094213a42ad82e1012e1afc2ca84a507d627740d280450a5212e4268815f054200943618d491ab500960af80250bf235242b8938b184512e6a9d86dd23a6057c28b84a1054230fc2ce897b04563d140b0902a812f057c9a692df2a761b748e9851709420a8424b918f003e498405f8907034e14a425c8c3f284616740af85170942025a2cecb0d18ea1584653409792f608ac7a2809702c255e458144b9aa7612e4268d2790bf22e8225cc2a102be00944bd85f909a2058425c8d5b0ae24e2c568455ba5be54ec2ad89750dba474c0af84a10542057c2ce85f9004916766a489a71ab615c643192f10f7a326456a8b728ab725d4a11908f2af2331c5818c6d2e122f6a2acc2a102be00142508f150a2f1b744fc851728cd128625082008aaf0854132917928f5155603c92d88aa71d74376814a89a7134c2ad8caa8aa34ee41e6454f81ee1b2437b42258c6208922a6c21504ca45e440396988a971ab41148dac8a93356c4d68d428a8b14c423e8f132c2622bc45a8817108256a442245378d8a2212299c25b148d149e20191bb02710ce606080bf0671145e0f1909685832234445882b23260b02279c42307ea460a276c7690fde12dc21889352541139601e80772f42038481b44d9ad2e13ac4f844d38ab64b0a268c9251eb1133e0ec81db28cd132e545832d144d0d9e1b381fa89875cc453442a3a1ba0a3c15144c1a25638fc127908489571a2c91a44a7a4de03448de44a18dba55c20b6c0bf02d9127606080bf29cd) (ReplayFast.packedGroup 6 0x1c41dd90c10ba60682021c0e7008602cc35d86b7017e057c4688dd681cf030406180bb0a31010e2ca90c509620fbc85f80ef0086387cbd087410fde3bec07340ef8a4e010e02180e7898e4302021c3ef217e039c77080430b2a431420184b11df61fc43fe874d01dd149e264815f265a375a1f7c0bb018603041f790330a3347b485743ef87de10ce1e48e1e87df165486283e9898e0fbc86043218846430a11ac5a51ea103be0738ee101de40cc92e8f5101b202fc04f843303621414058c0b1200502ce2e880b283fb12c477d40b381660c8405d80c3018207f486081a1206647b448b41a19dc2387c01b8595218a109406c8d6b03d608d41f783e90e9e1dec3c887ff101e3ba43a0841f217e068422a8da507e60fe4283d0032ea6430a0d0c0830b2a4314212806701b235a42b487ad0a0a10cc1fc84052186146c80181b10382068442183270b5d10ce06c80bf24ba027c43e85aa883f3ba43a187e90e821fbc01b842508063bec92e84570bce18b405e43ef8962132417a8fae87d340cc2ce8e1e83fb07f42ea432181ce03ac48b430380f2009a0fec0c3016643241dd90bf098e165486280d9080642bc07a80f12066387c1908217219607f4b9995cb21861c644a7867f2369085e21483e883fb42fc2ca90c50806024c86480b301b202fc28385d7042e430c20c842308aa15a444e87ad27fe199438f85050a3203dc181900318265d245a281fd027a3eba190d033101e20343a2874d0bc6156210bc41f221902ce2ca90c5218e02cc2b583208167431c05990c10ba63b8410b8321a0660a0e07a90ae842f020c0338595218a109c06c81c7042e49ec11a85e8842f085c2f441ad835a3eba10bc1c7042e18d42ca90c5084e03640618d691ad608d4407883508aa0fcc1fc84050806430c85f835f27ca273c28282810a7614e4369931e846b01c40f58595218a02fc05d92770e8a3ba40af8dd702ce152c7a8810911d612c437784c51df61cec85f834d00b612b47478320842f019c2ca90c5084e036486590af01ea03c48198e1f042e430c1ab83f908aa3e8c407880d05061ff41f74217a19642bc0788e1f01ea40cc0338595218a02fc10b8433115a203c4058745050620cc774864b046a057c6eb8167096215c2219d0af01ea40cc0e380f11c3e1654862842701b2030c31e863f0a4e42fc141880f106a115429d83f30a0a4f92141c0bf24ee1d1421982831dd212c47d7815f02ce15c210bd0332196020c2ca90c5042e1a0486440b38baa431c2e280b30bd3387c2e8c0f1215d02ce05980d9215e03d481985d11ea2059c0da876d1dd117462ca90c5084e03642f18749102617422f1c071017e3ba40af8dd7099a23aa2e2c5c50bab3b842e9c0eb215d17162ca90c5218e109c06c80830b8a3ebc03181d11086174a2e2c0c3018202ec2e29033134642ba2e2c0830b2a431486384270baa171400845d58b2a431406c85d39016174622a8403077642fa2e2c0610b730f0c70f45ab9ea2169486145a982fa3eba2d2c1b11cce400a2d1c1c7038a070c86390bd1f5e132462e459d82be375c0b384c900fa3d422cac0f9215d15c64758f508ab713247d74559a4ba3d422a5d0331c3e375c0b3936b1ea1144e52d81f5141d143e36e9503239a1c8a251d2bb2ed50fb619292a51d750e068d3900a86371b64196863b2aad0a2e11585a484f74ec4a22411b9cda1de47588f0f023509c68478f08802f019c044801684df0644100414d97de144c58a92bd0fae464c3ec87b304de30f40a68329045618cc04e8d0b132209dc34b825504b61c4c17d8d1c84df053411383290e0e4af411587d90fae342c3e2919321de31fc79e826f0c4e0c7c18d8d1d03361a9466d83ed0e2505361948b15029a4af43ec87d70f661f148c98dcb1a3a152c7bb8c3d070233dc13d86311a161634138827304aa43a4145863519b6555c0cd8fc884e32c540a692bd0fb21f5c8c987c506521ecc6e58d1d0a960e0467b827b0c62342c7bb8c3d102e024c1388feb063e0c6c1b8839703661abc251427b8f663ddc61e88490e0e3cf413d8c7f01263fac1b883970b5a342a1c0cb15257a1f643d98f77187a372c68e87d723260ca41c08d2f1cfa336c658851d1a150e06297819b0a1d053695e87d90f66372c68e87d723260ca438689f31a3e0a848c0862d04aa09ec049814d0b1a43a47208635271e555c8d593451d8e373c5c5414da57a1f643d98d1f230209543168dcb1a3a1f7439c88491a165d7c0a683810b550fae30c83ea88c307c42304547800a381a28ec58d07c6123c71841b78a5e526c0db92fa8a2700146914477865209d2204c7012a450d26a558a76866f0b3478a41f38a6239d478941338a020cdc551840906e213ec54284e914de14c436984f514c211f41a4844b08d6080c2b68a5306460cb441e883f10760dd451688171046464c54784bd1e264f042d98e79026618d40f9868e8813140427a8a6109f62a14274840914dd0d262808337154613ec54284e914de1a3429886351e26151c45a43378a022394274833708ee144c32d86630cc20d2454786951b3a14741b883cd0aa20da42d9451d8a02144c3308349151e36ac529863309ea29842748a6f08fa0dcc96d43498a02144c32d8a97066e23943c386610cc613d453086c509d229bc28e8a5326ca367407589b10c62))))) (q (q (q (ReplayFast.packedGroup 6 0x1661e58e1e80a3432477080431dd21d043f78071122e24cc1508059009601f485f801108d6014434590cb12be43044d494d480ff10dc235868b07d5012e0258041016e042403f8173021e04c205bcfaf016e430a087c059126502de008804307960efc70f90c1016e04fc14940b780220efc86084b7016e431a085c43b2182008c0318043008203840e192e305fa1d048a887771086317413e90bd01ae0c9c0f09113200502de008843b077e4304215807d217e0f2c86483510082027c3a087ef0fc65d2c2de9151215e0ba434585ff029211e204fce1f00860a9a03ec3c50021015e02b8ee080b70104935404d81ca010c01b8ee90e861d1c3a68793013e44546d283f30a0d00f60728043101e1d1477492931dc241cc94190ae80234314021807d09d606140c481732066387c7d7805b21820eec85f90c92f421d043f1804d218e00f40089002809b010cbd08749102615ac213812d230500f6222840d03c2430c1f7855e8023010cbd087430fd21d043b48023007a43040e1806101ca01046b48d6b010a040c74692dd0db601340088843218e10a421190cb21863bd44138365217a0b5c05b872d041200d402c9073025a507a05bc35306aa4d7a026c0432f421d043b492dd0e92204c0208d691ad609f405b832b217a01342b590c7088a4c2202dc07d030a40cc0b98faf0386062470f90c501ca13ac6b482f5096e12d4863810b00b6043c80182c70e9e1dec85782831dc200dc0d8809f080a5d5c88a88f2850701f40c48282858f387c02182c6821f432470f8043081a0784861810f058f1d14153cee905273b8448b8283a50624ca087c0230082203c024827d01ae1124865821707e60fe485782a91dc1042e03e8185206643140c48e1f01ca010c0208d6b217e5e843a187490e9a204c20f82a680fb431402082010506043c85f903301ca010cbd08749102604b403e90c70ad646a203ec3e9021601f2096c04107e604b2085c04307d2130c02583e90a06070c85f804102160a9c1f480432f421d2440987430e9a03946b5841f03624304801844503c24ffc2b2410b80865e843a187e90e821ddc3b4803d00c2012c08e80411ad235ac50788bd142644dc7708053014a04c408583f301fa400c0a0819f0db60a4c904410f877643041e48e1f00b640cc02580410262042c07e810f0212400c6d88faf05ea12c425b8503218e4ffc2ae8505058e49940cf81b11dc219342098524858f387c02180410e8e3ba4153d26b1dc10a4e3f18351078250841bd83790e56160423f9329055e4dd20b6d27d083101f603e8fae82c3293c52b85ed14a1012e02590c50936010425684a9217e13dc26e816107e605b4141d2f71c3d08d60ef97991525077e2f694b482db010c071803d2f421d0c3a487e91026179c1bc837d21820d341a890c321920244b9982170b4e432c83988270bae3a3a0b0c4ad217e012c862849b008605b4860834f03be08d470f803d02c25e8211ac4f700824bda0efc4ad217e0104096416d89ea13dc25690bf0936010c02083c31c3e4324071803d2f421d0c3a487e9102604b40218a5706fa085c07b85ed0bee432c528865314a905868ba8742825b100c0528ee0809712b485f804b025a0f2c25484f709ba13d470f90c9049e41cc0b081df0a5a05b20efd0c3008603dc52b83fd1ed23b820b6d0c91d123bbcbaf4161846a05b428a404b895a04b40218041086e11e41e584f709ba0efc27a8e1f00a24324860824f20e6012c45494db27f60584141865522a2077c0a6428380b212a409a8faf096e431c14983010de24e52025c3cb008612b409690c900a213d426e84f7079e0a0c07b804b15122a840028aa914e613d4225853103e6494c31a946902990a0e1f38005046b010c2ae93fd218d05b699396b4827f4c34774412d87e6126c256812d040242fc1e58e1f027e40ca0b0ca6d054e29ca09fc0e1007a010c1df807721821d0c3f485e6822f0a442218f0e81df037c4a5809e808742bc0af8043090240ca073c3c32181030e1078fae816310a421390cb245e431a021c15f0082010c70f80b11f5e058497b8f50816343240af80b10086387c06183cb2189030e07296a7096207749f583c9191e430485f90c709163bec2b59277101e22b422a90af0d020fd4865813f218502c60218e1f02be010405880c281b30104061c72f079242fc8018f51035e4b5486383cb0786431424580e50ad6039c059d34d1dc102c60218e1f008201fa021c1671ea2010c068807100820b3c14f8e3c8087059c7a8815f03d601c46eb80430212055c701810900e2010426e813100b23efc71e404382ce3d4403882c7126501062ea8043218e0a0c81981c70b2a43142b5842701b2030c22a880d10221d343c980b103f2027c0af8041006e41cc70f91e7215d02c60778f51050640cc05980bf036202c2061c595218a100c06190be81df16548628043218e0a0c819856b084e036401f81b501ce42fc06195f9013d030e0598595218a030c1f983f927ca430a059c04301661af4290816d0165039e20195f92739010e2ca90c501ce03bc85f85d11c3e010c27287430e9a045c9ce85d4822f175407790bf0b2a039c2e880431c3e13943a087e3206602cc86280bf036208d480190c3022e465c1f7c505284103be0778432846b06d411a41a19406400a077c0e72066) (q (ReplayFast.packedGroup 6 0x447a88003217e010c0599003010a04040e081af016a02940588091008209f406b81e7217a0a2414090cb0c26561c13340b5884a019c0728047017102ce08b80a5814e10448628003217e1094031903301ca0fcc0088f510086431c05281c70ad607e422a81af101e00f480192771c3e043c77d40b1814e1044862842500c640cc07283f300223d44021844107ba431c05281c70ad607e422a81af1016400c27681ac8157476c44440a5800642fc02187910e8a5e8470f80e70f1a010c00190bf0f221d14bd08e1f24ee431c031903300223bec087810909da027e06c8fae80c7018c770809f08220f2c86490af062e24b204fc003217e02440218041218a02ac04f8e1f00c2038cbd087410eee02cc05a90c1087e0d94b9980a51f5e02c406b853d1d6206fc0ec90c72006495c85e842721220a24140832f2196184c0d1850507e102c6020804301224314055809f016a430421f9733014a3ebc00190bf1c3e5e843a280d1218a387c07180610082030c85e81cf122e02c48fe8d352141030e8f48916814b05e40eb815b014a3c3a05ac043000642fc04f8e1f2f421d2440987410fde1d1407180610156018c7708041027202d47d7820f02f204440eb815b003a400c04280c3039a072c86390bd088214f419a928681871094048804124f609f406b8443219618f46de90af07e60aa205ac425015602cc0218003217e027c70f97a10e821da43a280e300c2010495090c70aea103429e900304fa02140e4927a816700447a880fd01fe030a055c003217e010c05587412f42387c04fc18f013d02ae2588003217e1fbc3b48efb2182131c0a390c6813f02cc031c003217e00447a880630962027c0c780ab21820f2c862800901be100c77d8425036649dc801880f02f61082055c3c3013f018c0498003217e010c70f80db013e131c863814723b2098204fce1f0962000c85f80111ea2010c86084d70e821fbc3b4912d016a122cb46855a80c700440018f5100c6400c0d980090796387c85f80470122010c02583f302e9018e00190bf00223d4402181111f5e03fc05590c700c60efc860848b0025018e0888faf0156431c0e880111ea203fc0318083000642fc0218041218a037c0968427218210fc75883c304fa493404f412d884a004e95084b70ee61fe4896400380223d4402180031dc2004c1dd90c1078a431400480df036a06cc81990030792387c26b874102223ebc27680ab218d0446088820e814f010405341178a36402205bc44506ca0fc42ff91b307e602440088f5100821e9c08b80b703c2076c0f3878f0f1a1e548019033217a1d3440981af025a44e486290a10d36115421490ca822f164c06b8567063a4424b8140ef80223d440eb81dd034240ca026d30d00ed00fe1dc90c0801305cc48b81731c3e04fc0c6805d00223d440c481012006023407f8faf001203f407790c501be00fc021804100963ba41f983f90e8a430c1af92250972085486390a1084e013481981171fb6432c85e81d308e1063609f83c901de024c0208e3d2c5e4e1a0c4c1731c3e431406f80111ea200fc0498043259a135a0b9c3c9027f431485f939d0e9e1d9493b8043226e387c0088f51007e048c0088f5101fe04047d7900302fa4facb5381fd218103be09f80e70cfe43140088f51007e10940b990bf080603ba0b9c3c9027f19fc86280df00223d4401f80431c3e44dc85f8ee900961d043a483f307f21ddc40990c30122004c1dd90c1084a11642b4813f218e1034ba790030a0a3b340b99032827f010c45684ed20663ebc1078111027d051e0088f51008612c426697ad1f5d000e0208002802712c404880430082020c1dd83c9078a430470f8491218a43240718ee9084a1d043f783a9075a004c8a8818908863ebc26490c7009a40cc0a38f0e809b00447a881b50ad601320a3c14704fa063485e418980864fbc8ec80111ea2010417a97a3254240cc85e90c70a7a0a3c857417380223d440d981010e821ddc0b9819e82eb00447a890030366387c01c8061020202140218041217e44dc8628437077e15e423c90c1069e3ba486487410fde1ddc39589f5041205cc865819f033a2f04345850504b253744128265214105ce0e681cb218e42f422091e9215d04fe20190bf01be00447a890030366040401f8043008204fc8a28e1e827f05d40dd413180b243040088f5101c204c43a087470fde1e4c09f81b5029350dc770413f886e01041e290bf027e11e4864895f21961a2c857413f808615a42b981f9038e431a098c0e100223d4401c804300ed04b60088f5107e6104492e8ee0821f12c425b81092d4e3eba084c4b70b5102de0088f51008607940ed81e11f5e40cc80181af179902966cf891680b75e8497584f2806f1114b9989c70a363bbc2b34011808200440528e1f00b63b8401b80db016e15a402183bf077601dc86290c9217e1d240968813042e116c067d0af219619fc2e340b7a182010400880a51c3e010c27d84fd000a02dc8628579078a15cc2399033217e122c86480e105fa16f411a91510a5a19ca05bc0110082029470f8569084a038c86482c7101e116433f8681215e171c86540a583124bda03ec3c71c3d01461f9841306421152026c0db00863ba40268747218e1e4c067404b9dd2036c810401180960044020805108220292028c01100a2) (ReplayFast.packedGroup 6 0xb4c00484b1011a023c040808b0122008c77e8e5321fa455c80e80db04fe003c0088fcd22ba0724081842e801f002401e8615007e000c00884cd001d0046bda80c9018e00f430a84e9002100fe048802322ae022c77e97b50192023c4f5891728624d8c174885907f2456201ec029001212c4109803d0b7a0ecc23282d3092200fc046808f011602440118efd1ca643f48ab914f203a036cba5842b0fea49dc8ec93dd1f9a0be48a58041839634d201fc03d0b1600a41098dcf08c900f6014943d252e031c0a84029805216d42c88ecf0b76002401e875b2ca64fda01ec0291d9e361c2dd803d078a42e201ec4e9000900a676780291b0e13a40178546805313a46c38009054200fc89f8e49049e422a004c3c9001216ea009d66106150046002867c801342b4274801100125ed4014400980260e0c00491ae80270044274803d002500fe0028672807b14b48568029800a193c19d80310815004e004804f27750046004804f24c202ec3e885b30012013c93080bb070646ba004c3c90011003e9009310801313ac004400d931a4152004d0ad05920aec30a804f09d249848f380f30a5a0014b2b8691156e381c8904003801a387c00480032186010c1df83bb218a432485f80e32f420fd41a8803c801b0f0c004c00f001a430400490330006430c0088f51008600a486280132386387c01c80e30099004e01490c5001e430400190c30ad2004c93e8ee101be0fe4bd240138052431400190c3218210ac0098e1e805300248198579001240cc00681d7008205e40ff4013801240cc00190c300223d44021803901c6016c03b90bf0e92204c22a83f307f203a4770400f89620024819800d00220104107817900520454089811a801b4304004903300823ebc007800d096e27bc863400d8006430c8608faf001a517c0088f5101fe000c86183570856010c02087f10fea1ff48ec83d7028a4a8474697a305a6431c80190bd011a3bd44e293ae801f3ebc8608003218600447a880431c3e00e4007803f28bd003e0098e1f001a3ebc86084b1096e431c00490330aea076c0088f510072000c86190c106ae10ac021800f218a038c03b87410e921fbc3f188132e9621f41eb804b08ad003e86080092066000c86180432392003c282841510fa3b843ff87451dd1004e0088f511c3e00e40068faf01fe000c86190c106ae10ac0049033008642fc0098049218e12c42ba8051218a4724282887d0ffe49dc3f5974b06f617bc8644051801240cc0ed8003218610ac02197a101c61d043a482fd0fc6204c1e09421129e012e31b85052b72432a007c009206615d40ed90c10006430c020843b23925ad423c8505219221f401187ff0f0e49dc8a8974a801b000c86183f3001a431400790bf07fa0522024c047225a00fe3fa87f923b21d24056968c801f00341e290c4801b0fcc00190c3001240cc1fc83f51dc203a485f400980960034862856b0006430c021800f2182002485f805b0b71003e0078009217d003e00190c306ae012c00690c50ad60394216804307ea016c22a8e1f101e00fc93b873a801300340048ee1009643142b580e500820f24163880f00a1003602581c70006430c0088f510086003c85f8047001a0f2c1df8e1f2182038403b8745009100360068058807f012c008810f096e042404f400d815e00447a8800f217e011c00190c3009610b402180770e820efc86082fd09da3ebc01f90c9215e008c0069150807f000c86181dd2e2203ba007c05700c6400c046803f03ba01f400190c3009610b40e380111ea2010c02080610072038403b87410e8e1fbc3f1800f0f2609f40fc80d7087a10e486590c106ae517cba5852b0c8a0f6201fc04b00223d440218faf0796387c01c80e100ee1d04276803e80c7012c00190c300223d442848a0300f9015e0088f51036a015a028c0510c99012e02590c6801300447a881b50011012e02590c10006430c0088f510112029403184b10992517c0558fae814b00447a88089217e011c00190c3009643041ab842b008615a42b984fb09fa431407283f508aa203c93b87eb219204e41bd85bd0b3e077cbb781608113000c861804b21820d5c215806700223d440218041078a0f248628e1f2192039401c807700460b1c3a0877b0fde1da41d591511dea42f40e28d35214242740f081e520063ebc080934f21060502031c0032186012c860842b00ce02240088f510086010485f806308760f2c70f90c901c20bf4971802322a21d042d1884304fa035c0f081e520063ebc0d7810a80c7012c85f8003218643141fa80e521824324031900303c202946de880f101a49dc3fe81392842454428295b8814b008c0208681215e4c0c8654063a18a03940088f510086018c0d78101008e493a031c00321860fd40208dbd042e033a025c0032186010c1dd90bf06a20efc86280e507ea0f0c70f90c92f4200f64d08749102617e44a74037a6561572001c0111ea2018c81980371dc206d400483bf006e3b84031903300223d440da8009000642fc023804302620fcc1e5804b1c3d00de0538411218a018c8198037218e15ac21380a5218203941f98455078600f470f4037814a43040319033014e104486280e500223d44263803707865ccc8018e1f140614148f280b70ad23bbc2ae4037898e078401b40a580c640cc0538411218a))) (q (ReplayFast.packedGroup 6 0x341c523407789ee13d426e801b14e613bc5448005155214c4380838b0722295c549862f0d863d6c50e40518716279a027c0af1541001e1f98006803713dc0278077148a1c1c26e8a710126286c00d8a91004e01e437d94a5111a3cac142882b0716279c4e58a7a803713dc0278077148a286c049870709ba29c436688e9072202c437a86f7111a20ac4e58a7b005e08b414d801a809f024c26e84f7009e008c03c80f70162009c5358a29266e28fcb6188df04aa030c2518a94809f02cc27b8e33128a031426e84f5000a013c1668050816713dc05984dd14d6024c06284ef0df622544208a151a925bb47fe93330a52097c54a40c58166024c26e84f7156e1bec057888b112a225c5358a29142a464c42087e12a6e032c54a40c3947e3c9454a40b3816613dc1b982068167024c37d8895108213d427b80b3018601941138757000a296431794a4818713bc26e84f509ee4c8c1f1800527fa5bb450f40b381261bec26e84f70e1a02cc99182b5079e030c51c899314cd030e4459193111a20ac8c28d2f147502ce04986fb09ba13dc380888b232622341ce8a4b1a5e28d2049c4ef09ee02cc0578a81060613dc27784dd14d2464403b8a87016602bc54080c31db6024c44687b3276d030e27b84ef09ea02cc0578a81149a18bc0029475151502ce27b84ef01662a04b828a83128a1acc35d857d09ea137453486cd01ee1bd444591931126215c5428005151619046fe9513018621dc2e484b3144e0b5439940c38e1a19046fe951310ee08ccaf18323026a0c2a059c4f709de137453486cd01ee1bd44468849150a01dc5438fb5044e019423582c31e1901de27784f509ee01dc06184ef09ee01dc059811f150902ce27b84ef09ea01dc26e80af150218a42fb80b328ea2b22059c0b30187001454540b38bee0b14113947f0a52578c2448f9900c901de05980af01861b3403b84f509ee001454a86292e0e2922061c07709ba13d427b80c2816701dc26e84f509ee02cc061c00514e902ce07b807709ea13dc36686f511261ce405980c301ee13d427b800514b22a8c54e838b0d05030e07b86cd0dea224c39c8797000a2a8c31b8a9c816703dc366807709ea13dc059862b000a4aa455140b381ee1b3437a888f00ee19fc36084f509ee02cc795800515461c0c44140b380ee13d427b94ab000a296203bc4f70d9201dc05986f51116464c06180c501c227f4ace8a5329562a5a070c39109ba13dc5258a6f29560fdc53640c5815e030e05980c30c5251d2061c6c901661bd44459193111a20ac386807709ba13dc5278a6b247a27f4ace8635151e2a3418482b5079e530a059c70d00ee1b2426e84f701ee17c42fb80b1149e2a3415a859314f2484c160848314d502c61c88f7a80ef1b2426e84f708a201dc05885f7269229aa058c62b28e901de22884dd09ee0e447bd94f500ee14c42968a6e815f0e44296405d85664c3a015c297005500ce8f892c50a56120c2278453041600ca026c0c501864d9c23996ef01663b3c2c593c10776013435a86bd092e179413480bb11f1013602680b10186031427d84732dde02cc9e0838309fa3b3c167936723ce0174a7d858b015e5b94292923b09b24b0495683151b6e129451880b505b502bea5680ae8167031406180b30af6150c96b40af8162030c059959129b615ea026c0b10166031402685b306c6163c35c93c129fa147c2a1847325ad0136058802f016603dc37980c3000a0b3c16494fb015e013482e913109fa0b94729816728ea287a057c0b30162311405796c481b704840f7816a81b30b241b740d787a62a82067d6a50b69031606280c308e615ea062c4fb000a138c20e93668163030c23780b12dde5bf43ba934301663dfa058c4fb0f36030c3ba852908de4d0c05980c508363fac1ed835f13b63a2c22085b100ba02c4a0191cf25ae598491d8ab7131a0b3c30084a0818b11bc9418694818715e434a92d1240502e61948bd0816716346f480b2816f18cc44140b594ae027450e40b3a6ce02cc2c696ad060e11cc4ac96cf081d02ce2c6861d22f2361a058c5410af502be19486c901ee1cdc37a40ad85de43a2055d6ab26a9029e7a6902f1ffe3b74766932124b90296133955f28d5027e68281f51645022615b91af073502061b88f7a80fb11fc16040778c4218e483b40438b16010c2d940638d2a479c2d995cd06d2154202dcd632af10166267926f251a1a5202bc0052f6a5ef420540518d72094a027c22d045e0e444a286b3029e031400c404d85923daa025c0051a5501261d385850b91010e1dd8e56807f012c01f8b4b175a0c94383804918ce1b0c02191b08097010c01f8b4b175a0c94383856318dd012601f8b4b175a0c94383804b009231b42789083068a1a5c12a825b0fb631ac3df88d72d2225ba025c03f16962eb41928c710daa555c841863504aa096c8748c6a809300fc5a58bad055a261c04c88df246631ac63486350b0605ba021c03f169618c431386330c5a319c6358c0118da0124637809918e21b5402140498c5a31b43198c010c4e31ac3188c67007e2d2c367804396962eb41929083068a0fb412a87d7024a43a48c98c710c6a592a01fcbad2bd631bc03c8005050e31c201ec32d2aad00a69e083bb2bd6395a008c6270c5a33ea007c2450dca4f82004c03d0c2a00a40a8803d0006) (q (ReplayFast.packedGroup 6 0x6c51b89b3146a0f8c096925b015904b61e483cb02d902b603b803327fe0c3c16482a1092a1d6a03bc033013201dc51a8a430c4a0dcc5058033006a016e2b481f500b501de46588df148201dc521858306e600d4bdc8295147d01de04c803280bb114431580351ce228fc2c685b306e24b9c435881b079e1ce4b808fa6806b006c0198a370d8a00d41b98a4300ba28fc056812d148a17cc52094ab09f628d401e845100ee3a5452486350f4104b60568a3700ba28fc026803d006a290c1b986c5006602cc51a8625005229040968a490a621904929835907ea07ca096c625009a00f40198a0b03ea55e2014c029006502b6019808989d228e202ec05d0bf2291202ec033006a290c3118373146e1b142f784e9148228e402e8a490f820c8c8d8405d806613ec01e805d1486188c36286d300d6112c346863525f501ae2b681f3107a18d440b950705ce28d202ec5290a624f3c5244035806600d451f85f90bde291452086df127d00d629683711b0e28dc0198035148a026402680ad149200f431a84e906b228e201ac52d06e228dc01985f3148213a4803916709f628e451a8a49007a1144435806b03e500ce523812d148a17f40968a45000a29240b581610c7629042c9816f0dda00d451b803300ba28ea019c035006628da01ac16b025a29140028a4902c218ec52085930c6a054451f8089111a20ac40b803514720b9c51a8929061228ec1e78535202900ce5238089000a29240b782d3025a29140b0863f111a20ac01a8a39006613bc01e416f948e05440138a3e82d704b452280051492291c7078a4282a302244468817025a29140028a4902a2290c0b58a410c7605820b5c035147202bc9e08a3706e24b9a0b0c12d0112224c39c970f148905460968a450112224c39c8005149218e4b87412d806a28e40028a49148e0584044888b232605ac026803d02a248f438a8a430c6a0c8c7d383cf025a28ec1f280d282d705840448895108200d451c8005149205ac01e85312dda282a0b5ca3f02c20224446884902d65e34521416b81da28fc0b08089111a2124a228a4082c300d451c80051492291c07b807902c228fc2f68a41007603b4a5b803c82c3001452480351472013401e8531148e01e4a078a20806b291c0b08a3f006a03dc0b58a451032194c2fa8a4082d7291c2fe80358112224c42b888d102e058451f8a47000a29244658035148a013401e81511486163405795450a5a033c51b8a4106e20e0c03e849f14761aac9118a2121d6206201ac035146a18ac044888d148e00144f48a488113001452492ab148d00d60028a49148e00d40a88a42806b058451f858d148e232c017822d1b9e1664117803514420224a4b8a41074608dc18a800282c300145248a47048603dc2f685f714825514522415989ea28da0a8c5ff01ee189c36492a8829f17bc115827a829335cc44141478d9a1bd444a88411116464c7fe923d2b3a14c46fa864b0c92580c2b641458b7616cc35982c90dfd012636b8048827f0484230411f8bfe047a098c17d02b101160228ece81bf037c88a412d8d9a531a092c59725f9046e89e822281431b1405041178e02197a089c62d04ed044611787e4821f370c35796048217207c3f093b480b7080402d41098f8a08a2081c079255503ee34b9556816713a4059879a81df1c1c01f86c51e7a551c2d740d78db218ec196835c8103020406b40e98dea223444987b30e72039e8c089032e1d035e13c80fb066503161c193c081870e5c8c58a0880b30d14a2387d8807b03bc595803d17aa01645ee80c509d203a45dd8b9d0db618bc06b8bd701c2030c27a8bd9147a00fc17380e70b0204ec1ba847d1036205442687bb104216b425e824b0a520b7c9e788fa81af03140748b9d09d22eec2bf85ef09ea24bc01f4059807a2f540778026807b03bc084803d17ba035c9d3403d8212040c0778b2b12a6010c27a84e917ae00fc5dd85f3046e1b1423e8bdb007a55a45ce8003062628f409d840917be1b749b6809924660164ac493411a9e3eb43318f911c8a4b6c3b584ab1b3a0a7c07581671b5104260778b2b020604245ee804309ea13a45eb803f177608dc362840917be1b749ff8501092a16844c28a3c82131bcca3a800517bd03beaf58bdd000a01e45ef80ef17aa51d4081c6270c662f648038b9c81df57ac5ee8079000a090c5ef40cb8e023ca2062c0cb018903a60138bdd007b2cac2748bbb0db613d401f950726ca0a4431a803d053e2f7c19c94670a022b142948f111479039e2ff8ab717ba160401f892f09d22eea070c6531292249c34740cb8086032c5ea4075865a0cec03a40d796562f740028ab717be0cec2c980d717aa00bc3e596190fb6223cbb28bdb1bd2034a06bc02717b9032e5958bdb01962f7400286cf1fca19445ef40cb96562f6c2fc86290d8610245ef95af2f1218a436186a70b0246c482b8bd8818b2f6c2fc8b2b05162f5a061c6df283502ce1c694ab08d6140403140b1865234aa049c4fb000901de31c81f28037006c27a84f7009f01dc3188627009e2a4a03bc01b09ea13bc27b8a1d09ba29cc5448005155214c438088ed00ee260454986c31eb501de27b84f500362874277807709ba29cc5448005155214c44b98a7d0aba024c3618a93128a38cc05791650ee253ec05a80d71e15024e0028aa90e02) (ReplayFast.packedGroup 6 0x1c2a056caa914e61b4c01483291c72555c29495211f4102a6a2485370c161ce4abf4087845600145548a570d862874042c7011be1020e0428083111a021c053c0790df5021e0538087000a259a043c087210600144a340a7814e020c3ec92bc814f020c49187d92c31020e0418005015a029a041c7b3010a020c043802f044e09ca053c7b30106021c13940938c42563a042c0a7010a020c04981b90f121f7c1a540938152029c049808703ea07bc05d80c7210600f2063c0930152031c05381f503de02ec1158083010e032446d8005009a23c4473832d0c5a0162064c4ff0125031e0538083010e09cc06481ef018d03263da87dd0695031e0538083010e09cc3db87891af202a404980c7017702ec46140c7800a1ed43ee87b1251e021c8c3961912cd02ee27f8930815b0214043822b13ca255418f873f2579029e05480a711e902a6af58092814f001448f80a711fe1b1404180872c3210243ec86270c621ecc489890b04e6089c6c340a789ea024a04dc6c328e5024e04989ff0106021c089809b0f61024e48d809313a235e43c1809ba51e026a049c093140a01344f0808712c608ac31884768137258c0428087063e00145024091845618c404840078482001a048c555004d001e0038227000a026c3808cf3162207d4048409b8c66001c11386c10e16218c3f0888d1be20014588961902062ad2048c34b2bf63dda047c08f0122031c064809a814b2b640fa8c2a813336ec2494089862a080482e8063004e3522006c33b001901de30c8fb30c3901ae96985dd0c35018ea988dbe80bb35242fc8270809315fc2f78294806b00d42f785f3152100d654685f9153100ce38083de804b32ac1948bbc804332a42368cd28023118ca71862f184d003e07b86c100224aac446800f28ea189c32e4011aa9a03dc98596de801f14c429794011921001600284fb000a1404010800f00ba001427a80350402009413888cf013201da007c00f0092001427a805d006a0094031809900ee144c36283c90b7600a42878d490e0e18d42fc83b4801f0124002803309ea017401a802500c6026403b85130d8a4d3410084e9001e030406880d52e160d6c93085290abe00a4008801d0a0a1c1c10f8d49034e17e411580a680c7001402e803509ea01ac012c005092a00944db823f21c25c0a008c3c91d7a0042024c00f03ee017401082a1009208048158df9049e4142024c00507960f249a680490786018a03bc75b009201da031c0632092411c82690511d9217cc3f340358f020012007c021054200143c08035007a00143868517001e125410093ff00221d6c1668f15159240645134011800a008436e83c90a5a16ec117849d24c1003e0028517006a00f436e825113ae13d401f800f27e602241e184cf040a1d6c48380bb057e08b411784c7120a1eb2007c0050f4219c401091670022162c383944b001e16dc23d9596811300144eb86dd27e60f0c19b875a806b00cc164800500660c3c01a84950112012404c807709ea00f401093891a9209c42f9862901dd0266010800528560a8c148920c81130014187849500d700843ac403580660014187803480c717e4828405b8e0e3f62024c4cf2e6900d6165802480430d04002805d00660c3c24a802112221a52010c033057a001436e84e906ce5624010830f0626145c04c83810596125427d820100c6017433f96b30ed612ac86e890725a21a346ce86352ef60f341b8803507e6106c1e7840d1d863e1402d88cf1a923a0c024885c806b001436e96b3095600cc15e84e906ce56243b592d11b3a0f34010830f0626145c04c83810596125427a84fb0402018c02e931d034e3d0c0358034804300140198313269a13a401093652a0e198c95a40218dba4ecca1b80a9079a00840fd4077a05640c4125905080c70014019831300ba16ec1e4830f1d9e12542da85910afa01341008d87014a018cb59876b24661e1c31a80eb0a2e0eec16588cf1d0601ac014862704b6182443087b91b9601dc12582491c7501de855824f1c3501ae46782e111aa01ac12585c3049a3842035cea102ca386c6d08e0a80c701742dd83c50d290176164803280b7119c0a182dd1276180421280e325e900d62748133142a285c2f78034809335242f7973c806b284450a8a0f03322832019d3ff000900a60148a3f0c621b0c02d8a49006610245104033abd600ca014c029006a00cc505805b1492017401e81f529a657ac5104035809228d431a8a41006a541c5224049948200d4522805b1492012431a8641148600cc02e803d00b6292427484f50d1a206451c8a37089628fc298806a8093017401e8033148200d4522805b1492012422584e909ea28e451b835906e20dd451f80630b75012602e803d00b6292401981f3011100d602e803d00b6292401980350a62022201ac05b149218ec368805d007a1c0401a803311922314a5088af116222cc45a88171046215439c88410f2e006c2748a3714721b14422856f08fa4b9c0248485008e584c2c3887f0b96084416c889a80b7016c01e805d89f600ca02dc03302b21b1403b8a4500b6290c31083731106212c01a8033076a5e3431a8637147e1e84520405b80ee291401984e9003628e451b805b147e459c8038a4100ba28d202dc03300ee291450580350c5202b465d805a815b00d403b8a450066)))) (q (q (ReplayFast.packedGroup 6 0xc8c056807f1f7e4924911807908ea3a4477e8d890dee45642028172815b14b434a83c7122d01d6791816e8063000482a402b80ee00ac13191ea804700140648701015a02bc01184fb006201d40658701065a57c2065cb6701733ca4974407580ea2da2057d5eb004502b601180ad2bd62ac2056c03115e618c400280c90d86102203ac0050192032c3c584e9191900ce3178eb48047008c0188cd3000a032438080b92be100c6011800501921c04018807515f2339402b8c630d8a00cc0a694ab183e53dc6f840758062001406484f509d201d480394ab07f6556c2ae80ad015e1b1462f8c4f0be6365a057c005019202bc01980b2815f0014064870110c622bc0578cc313fa335a057c00500660322056c005019231846498cdf19b210d436286d306d501d627484f5006200140648701015a2bdc0d4807518c2324c188856114f502b631684f5015a1b1400280c9119a1024af58b2880eb0a8400280c90e022db40d4807481031b7c08640318046010c02b8c630d8a001406487012732307c44c87d9257a2f42011c02301025ee401880a7112e1f84446800501921c04794800501924af45e44031804e00c40508b688063020401880ae8103008c00280c901022f3c0a0802716da3344bc1817a828305f45e74081800a032436487010c5a4cd2005c00b29661352011c02302820194113800501921b24360870101c6153ca3a8027266a334460e808115ed008e0a0800501921c04071854f28ea052c01140818b1a0202011c023004e17d40578ccc828305fc0a08633173505fe31681a882830504983817d015f02bc55b417d814e225c3f08005257a03220bdd4ab19b105e62e785cd0e1e393a057c02f044e163400280c90b6604440578de906e206542a982550d8205e42fa8af5010a30620bcc6c10e024aaca3a889717fe1f845af817927be58645588279167105e65738279181505d60908c7682e701e456d8c2d03ea3cfa0a0c631182d028600282d3004e2e0405089c317d102865c082d3004e2adc0b98141000a2c440ba81bd0b260b4cbb696c30ca63d541f18cf3014207d48dc8cab2e7658aa0bac065044e0b4c0138b81000a2c4461b86c120463ddc3dc823b0e15050601182d3004e3434bb0865502821acc7e5825521062f820b9c6cf05a6009c37a88970fc200141ff834482df5cecbc7416d86524c4a0b5c1210725042e0f7810b273d026e1a587e1013505862fe80e882b347e48d2936081fb18b407e41478e0a218a095c005025505166a0826f1a89010eaf58145078a010c0a3876b0d1a0014b0e96a11b0e59d41c680d282a34774787414f8676034cb3a41478d2a0f140a241418d1e44d4391411f814e4f12059c1470166329431886c3000a57ac659840916b902ce0a3811f14da0504657804d000a326c659957b0e021f8427a80b318a6303c31980ba8283047c536867f0c5a0a8427d8c9b03ee13d462986c52b4e08046ae411f8282013465784ff023e05320a0c141028f05340028e91028e354c3ed4147800a32cc95e8bbe823f00bc11380051d2232cc08f85fd01d232b20a0caeb02820c445ae4141993607d41a587d723261f6400284f91966314c380940f0d8a22642239401181e0bdc65641198b820bfa086c58b073e178207ec62717e50026178800881bf18cc06f40e3814e223403c86c110c651d4b6540df8c5a3122062c09119e5020e0418146811b020c8fa408b81061cb2020c08324f500262c585b3077650b4a5583830012008c1ca921b0dda162c0928fdf20a63b3c9f4845f2a5a08f41e28041000a5a8c19f86952dd10106a2d8e408013162c2da85770b16053ca9690ad0116453c092804100120f32045c14f018a361a020c14f285900268568e53078a4564004915708860d22004c0e3084a002403385bd2e960d5c3f887f524ee1ff43a691d901160ae479382f3011a43f48a580412039022e1c8858b0dda41a407e91ff27ea022c2828efd07aa027406f40fd85a603f408a8119021a3f3480e8f6b0392058c0a040c58b160494a5586ed2f6a14b406780c5057247fc7ef845f28b601da0a7c58b077616ca0a1d2bd007904ce31486c3250104b6376952d0cf2177a089c06301223522081d333195103be4b8858b046103ae002833a81ab00145be40cb89f63302064c0a119d257ac0758a7f16e2028467480cb019213a466e8c97046e053c66a804d01aa332a075c0a10a0233a2050c9bd01421b3c3658f1f16e23374159809119aa00bcac586151b0a1762050c0a101223352050c6c10142553467180f726290286057858d0a5a31946f483711842484c31980a11119035690e8bd2819700141508ce709f6332c06583131ae635c457d862d0a7d032e00282a119ce13ec665862d14fe07dc1008d5b1aba569a064c6df000a506c01684fb09ea29fcaa68ce31996319431395b2818f1314adb40b582fe05c42748314815b13ec5d580ad09d23132056c03f000a1344632408780c60804150904e80af0e4402b931a80b31234257404f8052001455483290e02013c53186c500b22a8431391b080b3021c549804f14c61b1402c8029000a2aa41948701015a3c74026851d151228740368a7c810f00a40028aa9257a032c3ec40598052001455492bd0fb20ca452b8633010e2a4c05a899100b21a5c12a85332aae0bec55040bb8d8a) (q (ReplayFast.packedGroup 6 0x2bc449888b0e72464c0438083837a020a043c091000a501c8ca85292e2a3714bba802280430acc010406f800a02440039475186d0086004806f004202440028075a7f2029c44686c10476218a037c39900c5008603780630b261bb435f847b014e223441580090122001401086532eda03b481483cf00e90086006800500c601bc2c986ed0d7e029c445919311261ce403c80090122021c010808d0c6a020c0448936811b164c30c90291c42126408a8158811314a404384690012001404880630b26097403786ed0d7e029c449873900f2020c23a83232aaa329c29a802307c647cc291838f1d5613f4b5380dc810f0024002809100de029c445919311261ce403c80630b26021c4948635010624dcaaa8f88810f0034002806300de164c37686bf08f6029c446882b001202440118e2109a614341e78f7280eb01d40114083ae1e345a03ac4d30a1901be0318593278e0024002809107621bb435f847b00de01d436480792a8a138c69b86f680eb018c00280790012024467980ed1a2e18b4a52406f80c6164c0118005014e0b0405388970fc2002404891df16210026031802f001201d49e0806f05920a841e4891680df02ac031c063156e029c44b87e1111a0014360806f27322fdc4318d27257a03f2037c005156e029c44686c117ee218c622826b2d89019e5908cbd19124e7c5534063800a2adc04892b101ee529404881e9014e225c3f08091257a189c5f1406193da2254420888d1056205c155405f871a3dea02cd67501a60c8c8fc82fb0e25014e117802e80a342d444b402188d20f841bf401f8d661ba4066401b814e222c8c9807908ea48b4a47863505d6008a00ccb0f000a346400d8cf100322f9a00dc01b000a007c27380208037001400f8023009e07bc00d8be71d3a014c0ba90048037006c0278005003e008c68c8cf1027e31dc00690708037013c0f78005003e346402891272916006a028c05100a7001400f84db0041014602781ef000a34643808ebf02da2f9a01bd1d12421009e0909509273d007e68c8be71d3a007c65486d30e024af43ec8e392aae14a431a8027091231dc79e9071233a41b2013d2bd0fb21f143f087010a42065c78b96b91a221a747cc90710e15007e5f38d190032138c678401b8e020d1c98996c70fad00661948569068a13443ec87d719521f148c98019186a006c00f871b161d007e1948345003230d43eb91930fb21f142688ca91c5241b400f8023204a55140a6401f891e5cac7cc81970a523ee200dc3290d2e1a7475f92172c86121c29491271f3243fa00cc7d723261f643e287e106521c042b486330176218c63b86970d3a485cb5c85290cd2449a009c979010630a2007c6c32521003627a800f09de006c013800d09ba0014009800509ba003c1c589af295643bc378822d045e030c8c5801904720db48e2401b89ee13bc006800f09ba00142ae8801062a018c100905a802702842698ab516e62d6c0fa8e5c801b0014277838b12e6137400680531db5003600994ab00a20e2c277800f09ba13dc00d801f062a044c006401f804e03dc9588f212a761bda00dc1d5020d004e277838b09ee1374009934d003e0f34002801a803f13bc24484dd08ba104428a8005006d004e76d84ef071625cc27b84e1001e04bc09493bb2ebe0222007c38b09ee004c234846b0542016400784e112e6122427a82b3025e04a4037400fabd6004c234846b000a13742ae84f70402008c02c8113003e1b04053800f111a416c26984350c52051a007c2cb001d007e2ae8060801f0b2402c84f7002611a4089846b000a13742ae8201054211741c584af07960efc35c805f252a104400f8f73025a5d7c00783a480bf5b9c02f8019024a019a02cc38b135e016422690ee80b313dc26e811a80371224b998515088a00da009c01b00b20e2c00984ef09ea12244b984e109ee0acc877812f02520a84037c20102262e4c033d75f20a1006e02c801300360e2c27784f5091225cc27084f709ba549400282b3059a04a409a8b9300ce4d5cbaf806f23ce447a037c3cd281647741db4067870e46ba02cc0131db60e2c277897309ba0014029d24b1fa20d0a009c05300260e2c20b91e50799014e27b934d106d004e27a80130716105c41b8059095e014c03381292745019e1c584af254613bc27b860f00de0b3ca4481130596410a02cc4a909ee20dc1c596e709ba016402a80190426036202cc8370d7201bc0098619091a52240d584f70bfe20dc9a6801309de0804089800509ba0e2cb73841707c20504168801b09360fcc02c80cf0bb61d6a030c801010d016681580591b6638046ee8dff1bee011c033834f0202083404640598aba0184bbc8f15209e41247f7903d05da10c410681832089004e02c838b095e123420b96e7106e0f840a084f709ba004c132838902b1004e35a801f0436028c05f801280b30e2c20b96e7106e0f8427b934d00a64a8c02c84f509de095c9699339260a04a410a822102261f5202cc83700a60e2c20b96e707c2050427b84dd0d6a462c10d80530146492c009c059000a004a0a0c6bd137e486a067c38b09ba0efc887405991d601640ab400f801e41ba015c58d0055032e55691df1675032601788651fc502be4f68988815b0cb4aa996bf04e901fe6c394fb21d218d42c680cf07460014bda804d01a6) (ReplayFast.packedGroup 6 0x218c3ec92bd019e4eda009c05900a201340378013017e00fc03681f50a9249643b5943f1a7d01be02c8051009a1b14036c70100bf218c3ec92bd069600840fa803c80b3001400f800500ca014c36280510146018c38d805f009a030c6f840518c66021c05680a1009a01d4002806500fe0144037806d005d0146043800500ca0214050858d015a01349838d87215216cc1ca8111045a0dc403b86bf0d8e014440b807901de037c05d8059016e01f4b1f8298810f021c3188006810f5ee48038086805702c4015407980fe4b9c03c40df8b1a5ed41d74095a0aa392c04a816726d63d9a06ec09f06950366051804881a71b143d440cf813a00ba019c6c3184a4e2401940cda43a2fa2065c531065a043a064c5ef16b503162f985ef1705029e3808887240e06dca4d86d1079e5db405b40238a46008a052c3e3004501de24b802280d752340a84067800a31e202bc4f500ad01463ec80a50695006e2f783fe803301ac00c801b00ed0066006801880370064002808900ae490c00340198032019c3628051000a022443187d9257a006a00cc0a7010e5ee40424007800e0062061c0070255015e0038056817f001c152404f800e013a052c007014902c600380b08097001c025409f800e027a05dc007030d02de003814c815f001c12340ad800e3e4a055c007299d029e003906c8147001c7c540a1800e41c2048c0071319023e0039666811b001cb2f4089800e564a043c0072a81021600395588107001c5e1407f800e302203ec007168901e60038c1280ef001c6214075800e30aa037c00715b101ae0038b1a80cf001c6424065800e312a031c00717f901860038cbe80bf001c6824053800e322a028c00717e900be0038ba68057001c5fc4025800e2eda010c0071599007e0038b228037001c6944013800e2b8a005c007190d00262448022800f0084003800b000a029c44b87e10026008400f830d0036018c003858d00160194bda8dcf000a00242778227014e224c39c888d102e1ecc03c971d00bd007e0028021000e002c15080a7112e1f8444786c10292004e06f92bd02b90026003800b00420194053888f0d820a840048883059235ca004c007000a0024031801b2f6a008400580650b1a373c053888f00f21b0438480df0c5a007c31980131875007e05b8c108037001c0028091001601d401040078016019401080a7112e1f8403c800900c6006c16480072f6a16342d99067105200ac2a6807e800f02440378007044a477c569401b801211cc005806500c60c6402693570042029c4459193111a001404886f30d820b242ab823b10c6408c00d861900ee18d427184fd08ea1c441b783230a520d8200dc21d026e078c7fa400b8042029c446882b00f2018c005801b09fa0a742718091001a013401180050de641f41e78b270a521dd40f589a50a6a0094081401b80160084053800501224e6400d8b1100a2031200dc0630016008400f80052732029c44a88411116464c048802f00360c8c39880250a6234bc560402f8042029c44b87e10285007e0058021014e225c3f0800501224e64aa8400b8042029c4478079000a002c150801f1afa014a00fc00500c6007c005808f001a008405388930e72223440b87b300f216340178dcf044e13f402fc0e700cd007e0058063000a0084053888f003e008c382900700a702443608e2d1a2d007e006800b0042029c44a884100f2001400480630122033420386b918f2345c06290870c5a0dc40c5400b80c600140478021014e222c8c9888d001202443608701003e218c00580c91a11002e3808009003e008436080a7111a003400588630046014c0488c731a6e01845844053a00e018a005c009001a018c002800a803f018c002800d0012017c005c01f00d616340178053045a0e34005406b80460a84364802100f2001404880e3223e0c3431694c51521007e03182a108d200140478021014e222c8c982b30012033406483e3003e47cc35c859b00d6106cb00821880bf018c002808f0042029c44591930012024402f80cd01920f8c35c851f0a5251fc67780511619017ead58023001a018c048805f0b1a33bc03e8b0c80bf008c031800d0122017c8038cef00fb018463a405fa002018c02f807d2b562c0a02fd5ab15c10086043802100120214041802f044e0014ab5808900c6163400480ad2c3218cc31687db1876223c02f811e8113002403181611711021e010802f00c600149cc814e810b0084041802f044e02140439001112e1f84ad592bd1665021e010802f044e020c04285f52002225c3f0870100120014ab5804d27321bdc31980ca81070084017822700120014ab5806301062e3455e85f5200203a44468897172e1ecc3f0804d27323ddc0654083804200bc1138009000a55ac0318083009a02140b08d2081070014010802f044e0024ab58083010b17d411b92bf2001020e0048b1729be33e2010c0050012024405083ff16fe22ec1a2400980120084041800500ca089c04886c101422e1c59e80851569020e00480910042018c0068005010e0224057888d112620ac39c808d061218d4bb680a3232a020a051c09107fd02361e783e30046134c593408981220024010800507fe0024048802100c603b40438b4f012202845c187371fc9021e27180630dd60024048802107664f9c31a80052a8a))) (q (ReplayFast.packedGroup 6 0x56011870d06760a8400a8a2f166601e41949045001607dc5bc401585421c3419d8023002a00ec1ff8079001617e447d81f720a1005600a8a2900f2002c822806583ee2dca00ac5f92255004e00a863500560194346868f29de03e40094065877e1a3200ac0310c76019432087010c6a01f40108b8f16a643a46c390070d8a09541138015233d01f603780650c7600845c140138c6a1a3c38683051f7e0a3400981190e1e436a032c63500ca58643ed87bf046e0cb416f87d7232640644288007004600ac03e9537027653bc540407d800e2ef2032c32d0c8218ec2de86350542503c1a28851046e40643ed87bf10aa0b7c03285bf17ca008c169802b00fa2a7c09d8cb480fb454c7d397332165019611b832d05be0a8416986d10b7a1c340bc84b700ca454c03e90b080cb00ac0324003816a000a041c171000502067b2800280ff0afc001407d804203aa03cc0030322002c10040778e02006c5a68c75065a18b46ba931280eb002c036c031007d01ae29888fa80cb32ac65380d716b5018e01182008087007c56f40078086001a030c0e1000d017e098800680b31b8c00340538dbe001a028c2cd0005013e00f8ae0809b007c557404b803e283a017c02f009a013c029802300421c3402c8051009501660108b25000e1c340108023007613a4469816b1555013e029802300421c3402791290076390c003802300423d840b1816709d23f04933904c809f014c01180210ad21c3402c817700c2017c00380230042000c7b88e5b20c21bf406381672756013a030c0f500d5017e003870d00a6000c37e80210046031c9d5804f164a13a401180210e1a056c469939329fe151202cc02b0e1a014c02b804b004600842b4870d11a62c9401d8545013218d434684a680af0b24001404f8046008401d804e80a700849c2404d8e1a008402680530676012e025909921a6092c8b5404b8046008419d804b27e244a2025c04b1cb5014e026802100a6491c956912880a7013401180210e1a014419d804fa1a6013c72d4051a6fa479c9249128809f09348b5404d8e1a001c01084fb11f5012e84c824f22d50126010833a806313d4003402f8596000a00fc01f0042002c01f802f0f1600fc29880230a16288a017c005004600845ab800b007e007c532921d1771007e003801f09d2314401080071692010c62b800518b65434aa9831b18aa18d404080b2804357ac003401f803e002c01f401f803e001c00284e918b5007e38080b880373ca4aa4400d8a6a14bc5744003803603ac0038021003e09142808003001a00ba010c0eb00460034010802f000e275cab480028043001c4eb8020805f452c119824b094a0ef4846402180560034002800b0026452401180d1291a0084017802500060a3488b402f95062a7429880b2805713a40034025846e28cca068a2e804714040034021801a00c404a400d801a006e2888006801b001c2808007001a010c002800b11f6006c27482a1003e454c25f916d26fa2274079911a803f275c003401b800e003402182a1122e275c8a94019a95650f43cd400d801a00640038501000e00147b5803b09ea238c0908aaa8033001c002801a801b001c0028aab001623ec00680190037006c4eb83d08033002c82e81850401003600381f10a0200ea005c4fb000d00260039043061e03aa003c00700ae002a003c00d0142002c2778009000e1b0c036400980120036006800a8013001400f8065013a030c00386c3001613bc04f8df100161c1400489cd0289004e068922880170144009801900161b14002804b0e0200ac8d8401980320144010800500a6009402c88cd257a18d434e8ebf0fb20424874402180a21b1401180050041008e01180050d8a01440518f3d0fb200bc02483232a0a013c398804d017a020a026c3230e6200140288329017a0182024c005014646c2011c0510d8a0014051870b0f723cf43ec81210046013a017c0910689008e00280a3023a13c41a58091036a0c34aca8fdc8033001402f86c500a20064010c01f119a008200cc04d00be006436280930fb2008c31c802e8047024c3ec8023005f0d2ca828075013d008e049887100260144011802f00921a12011c0510e061c2c3e68093115e0ca488192b30e2e0f3c35285292d72065c0cd802280bf004c02f8018809b0064026801300bf014c055805980a2009404780fb1199013600c80510d8a013402c802101261f6402f950509d6013a02fc0510d8a008431c87030106158408b804f09fa00f202cc01900a2013412d87030c721b14054404d8d8a006400f80630e06096ca794049815e17cca5580b68027004c002805100be01340038ebf014601dc02980c300c6007c024919f016e0164046407780be013475f8051000a028c02680071e521f648d8832900420d2c0f7807589fa013a02fc005002601d4044807700a2017cbdc8ebe80ef014402986c510c61f6406e407580260014028807500a61b1403b976d2d86029412a8705233e089c76780c280ef001400980b7200e03640034075802601d403b90071d7d01de3808051011e46c203ac7010026014436288630fb201d4bb68593014a029c0a14075816e004c803800700df1c040244059aeda0f3c052819b01a5004e0098ebf00b21c0402888630fb201bc95e802080df014402c80131d7e001c380870b0f72) (q (ReplayFast.packedGroup 6 0x4c0228037000200ac0598043007600845ba810b15fd00ee2a28039800e019201bc05d0089004e0228013004600dc01d800b00aa00e4015805700ed00ee0038023006e011400985ef0056002c01d8a6b00ae01fa01bc0070042011400d807d00f600ac00580490bde032403480368093006c022807d00f6002c026802b0046008438680510092020c93396d700d6059c831806320dd01ae010870d1eea3e0c031c06b11a5014600d800b00c6092403c88d500a2190a031c02b010a3edc0b280632075021601180210106499c7ab8167207501ee0038021018a021404786310456001c0108085018a004c386808700f5023e36880130c52243c4388873109221541989168810b001c010870d17060ffca06407d808a016e0099552809b0084ab44045800e0014022801d9622001c0028021170e008c54a802503de009c00e4045806a00fc01a8851000a000c0108abd005651141c28b64807f00140118021009900d6002803500462a740108b8d162e07bc0138084807300140118021007e011400c803880ab00140118a8300fe2a2a01ec58111f600f415693591c8d006e003805b0e02015400d80750056008400780088037001c02d80010056006c047802100fa0246aa98b5a811f016c3808055001e0084003801b00b60004005802b00fa0236aa98b588037001c02d805500160004044802100fa15140108701011a07bc00d408daaa62aca044c00b000201a6003802100fa1514aa98b7280b7001c02a80050016016c00e8cf3004203345c3405b80b6019e002800280b71b0c02a8005001600ac0348ca303ee00845b28067182a18bc02d8bc480cf0004a83863500aa002c0158005194607dc36182d300ce02cc03c802d1a6632e4311928115e102060028b47185a48745d440698456000402a80210d8600143188069010200b404490e725022af2044c0050016008c3438b0700aa00140138ace810300845c6868717e101a62f7879f11c10156010800700460004002805d005629d401f847d152a015431a950714b218bc1ba82e7103621340348a9d005a2fdca8d4055800e008c02e8001000a28cc54a8067153a00b4014caa30c46001c02a86870051019e2de85ef046e39ecb928e2a80bb001c005802300560174009802100ee01fc02b803b00ce00e203fc00700422a040338a2680ef001c0108a6b144a019e2f7801880bb001c0058023000200ac025805d01662a0c02b8065804201f202ec001000e008403e802d00aa001402e8a2709963d4cafa92b280bb001c010807d00ae0166aa98a2480af1b4c298835903e63c4c1b8844b11620f3441183a08097008c025404d90a228ca018c0310099007e018801e805f00c40174055806252e2021c0310085013e0188adc808b00c452f403f8062299201dc03114b900e60188a22806f00c45a6403580623202012c03100cd00760028064800f001c0004019802608dc19691ab1cd622c43568dc0800700c400f8ae48003000400280210046012401d800300320a8413640038542008c0018059004200140248177000200ecb9c8019098201fc922821302b6055400e80ee8033008c00180210056025a001c0050002008c01080032e7600ec19d82a100324d3485696ba8033000c150800500420cec01180010076130401280550042512c06094eb00324c5a012c021000a008c000803b06760a8403c808900523ef46ba8e3f208a3bcc07f8039036a048c3b285af0e9e5dca001c2a100460004010800500760cec136800300160094895802300f20174822402580a60112001c00500420cec0118001007600a40018025153a2a64515950d2aa644ac8418a970c6a049c01a4003800a008419d8023000200ec858400180f20a8400180370242001402b802106762aac8228001098100de0058031007e07dc150815f0402013c6ae8d5b0c5a569a00ac031170e32ac6798067027605a4422400980622d340658c50800702340058005054200dc0048031000600540334003804200545c3862d000601960158caa802b17e47b1805103490026010803700121b14032862908120052032c6c50e0218b420480652a95002601882a1004200dc0af803f03ee023c5a680cb00ee31440408008811f00c401f81f70e02026a01bc03100560084046808f0c5a00dc048950d0636554c059863500a6043420486c518a90246015803116921b1431687012b4e002c5ac403780620234316808f0e02008401b80bd009900de380832d006e1a74278408f811a0a84010800500620cec015862d011e02440288d4b1eba02f447140918056057c6c38bf70126024404b80831b6a3d1c1278f62812700c405e8b56812300c419d813b1f7a000c471408f86762d945e288d309be3d743d18cb8800704ec23e8e451aa2000c6a5408d8042001419d8087054202240008f5d03024112044c4c100a23d72043d47d17f5012e018804a80fb18d4009806100fa021c38683d10e0257c2043c023151a53bc67580cb010b00ac059407d8c6a1a3418283bf2a6901863868635002a01840058b73004628a41ff81f7242a23f2030c0150c6a004c03e800b0e1a018404288fb004600ec380800e810b008c361868d089602240428a2d010e00a2044c6c316ee00f4043c6230b5d02160fb9227127101f6597802314561a3422592bd0fbe2104005893916e9) (ReplayFast.packedGroup 5 0x1800700ea008c015800b000a00045408089193100060038003000a1c0400480750d8a0004016800b0056008400780390022221c8c99645000e000c0048001005a002c008870100ea1b14369847d2a365a7c9594005801a000c0048023269a0004016800500160f0c1e483cb0056014c2de8ac919460084007873500be0354616813b02a653e44dc40098006001c004800b000a00840098cf310a20352009c0010006002c00a806d0056004c00380030075004e00180130012003c005801500da00842f7801915662cec1ba80da802b000c02a40098016001c0018023004200d43808ceb16ea2a0c0198aff001e04cc67a40038002000c00480148007006c0158005002e00240018021001e2e345b28b47005a11f4317837521ce4b6a00dc00d000a002400186c505a6006c03c802d00460f24007801d03ee311400f83751ac2552a00fc02b000a00242b4808118290076007802b000a00240018a751546296423e87030c46546200dc017001200d200bc009002a00fc004801503ee395200ac007000a0072007c00d26ca541c07887ce8013003c0378008801f0024380800f000200ac0108023007201640068001079600bc01c800900061b4c298847d1e260d64b0988af116222d41bb881710462104422810509765bb419e40098042002400a8007004628a200ac0070012000c030854500562d6a004c009000e00ac36a8003065a00542de8001004600b446c8a6b151e14c4402953704064a9c3c280e503da22bc458813d102e216c41192e70976011c09c834f084a1fc493b87e9011601041bd85890c8e100200ac05b000e00da001c0050006012c0158021003e00c4065804e802701c4006c00d004200543618013000200b400280230056002c00b801b151603546518cff2bea11f4381803c803700340098021002a000401680050046006c51990e7001d006e0068013002a00040168005004600a40098015000200b4002802b0036064c007401b83ee005c0098015000200b40028027163a003a00bc067001b0054005870100ba0034007806c801b01743808015001e000401c80210056002c046801b00ba004c039800100721c040108015005a002c0068b771566188c2b0400d88fa1b4c38080150d86004c000802d0056002c196813b021646acb028b01115e22c40068581102e216c43f82e305ce588c15782b1002d0056010801500ba00260038021002a00ac0058025001201b2012c0070002008400a80390056002c012803b80d23262012c00700560054000803b01210056003800b000a008c0158025152a00540908b10806f008c54640138016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41545 : (runProg 6 (evenMask 217) (s41545,get4 s41545 0) p41545).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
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
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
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
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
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
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 30] [60] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6211 := (m.poolC false [10, 36] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 30] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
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
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h22 h28 h32 h46 h64 h84 h90 h94 h100 h108 h116
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u24 := (R u32 (R u22 (R u20 Z1193 20) 22) 32)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u78 := (R u126 (R u94 (R u90 Z1545 90) 94) 126)
  have good : Claims4 f s41545 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3666,Z7320,(R u1 Z4 1)⟩,⟨(R (R Z807 u78 78) u96 96),Z4724,(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1936,Z5710,Z1936,Z1936⟩,⟨Z2726,Z6786,Z2726,Z2726⟩⟩,⟨⟨Z194,Z3837,Z7506,Z194⟩,⟨(R u7 Z1143 7),Z4883,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2091 57),Z5782,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2884,Z6886,Z2884,Z2884⟩⟩,⟨⟨(R u1 Z392 1),(R Z4084 u78 78),Z7653,(R u1 Z392 1)⟩,⟨Z1388,(R Z5038 u78 78),Z1388,Z1388⟩,⟨(R u108 (R u100 Z2288 100) 108),Z5850,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7003,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z583,Z4554,Z583,Z583⟩,⟨(R u100 Z1740 100),Z5495,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u57 Z2512 57),(R Z6535 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3449,Z7162,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3716,Z7364,(R u65 Z23 65)⟩,⟨(R u65 Z854 65),(R Z4799 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1977,Z5731,Z1977,Z1977⟩,⟨(R u62 Z2774 62),Z6809,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z286,Z3875,(R Z7568 u28 28),Z286⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),Z4899,(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,⟨(R (R Z2159 u44 44) u46 46),Z5800,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u57 Z2939 57),Z6904,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z453,(R Z4120 u78 78),(R (R Z7696 u24 24) u28 28),Z453⟩,⟨(R Z1472 u30 30),(R Z5055 u78 78),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2344 u110 110) u125 125),Z5867,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7054,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z623,Z4602,Z623,Z623⟩,⟨Z1765,(R Z5537 u93 93),Z1765,Z1765⟩,⟨Z2561,Z6718,Z2561,Z2561⟩,⟨Z3510,Z7202,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3762,Z7428,(R u1 Z41 1)⟩,⟨(R Z966 u84 84),(R Z4821 u93 93),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2018 71),Z5747,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2836,(R Z6833 u24 24),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z321 71),Z3990,(R Z7590 u28 28),(R u71 Z321 71)⟩,⟨(R u90 Z1317 90),(R (R Z4969 u78 78) u93 93),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u108 Z2216 108),Z5817,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6927,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z514,Z4362,(R Z7733 u28 28),Z514⟩,⟨(R Z1604 u96 96),Z5460,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2428,Z6043,Z2428,Z2428⟩,⟨Z3351,Z7077,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z707 7),Z4652,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1851 100),(R Z5556 u93 93),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2620,Z6748,Z2620,Z2620⟩,⟨Z3579,(R Z7243 u24 24),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3809,Z7456,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1049,Z4864,Z1049,Z1049⟩,⟨Z2059,Z5765,Z2059,Z2059⟩,⟨Z2859,Z6857,Z2859,Z2859⟩⟩,⟨⟨(R u7 Z339 7),Z4031,(R Z7621 u116 116),(R u7 Z339 7)⟩,⟨(R Z1363 u28 28),(R Z5018 u78 78),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 Z2272 108),Z5833,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z3047 121),(R Z6961 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z547,(R Z4414 u93 93),Z7776,Z547⟩,⟨(R u65 Z1694 65),Z5478,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2450,Z6319,Z2450,Z2450⟩,⟨Z3412,(R Z7123 u24 24),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z746 71),Z4687,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1903,(R Z5572 u93 93),Z1903,Z1903⟩,⟨(R Z2661 u116 116),Z6767,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3619,Z7280,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3677,Z7326,(R u1 Z9 1)⟩,⟨Z811,(R Z4736 u78 78),Z811,Z811⟩,⟨(R Z1945 u46 46),Z5715,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2741,(R Z6791 u116 116),Z2741,Z2741⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3854,(R (R Z7520 u24 24) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1149 7),Z4887,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2115 121),Z5787,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z2904 u24 24) u64 64),(R Z6890 u24 24),(R (R Z2904 u24 24) u64 64),(R (R Z2904 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4096 u78 78),Z7661,(R u65 Z415 65)⟩,⟨Z1392,(R Z5042 u78 78),Z1392,Z1392⟩,⟨Z2310,Z5854,Z2310,Z2310⟩,⟨(R u62 Z3181 62),Z7022,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u108 Z587 108),Z4568,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1746,Z5500,Z1746,Z1746⟩,⟨(R u57 Z2525 57),(R (R Z6563 u28 28) u116 116),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3456,Z7175,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3733,Z7398,(R u65 Z28 65)⟩,⟨(R u22 Z871 22),Z4807,(R u22 Z871 22),(R u22 Z871 22)⟩,⟨(R u7 Z1987 7),Z5735,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z2783 62),Z6815,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3879,Z7575,(R (R Z298 u78 78) u86 86)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),Z4903,(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,⟨(R u108 Z2166 108),Z5805,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u57 Z2943 57),Z6909,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u90 Z476 90),Z4330,(R Z7700 u24 24),(R u90 Z476 90)⟩,⟨(R u32 Z1557 32),(R Z5423 u93 93),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2401,Z5871,Z2401,Z2401⟩,⟨(R Z3263 u125 125),Z7059,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4614,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R Z1787 u36 36),(R Z5541 u93 93),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2581,Z6725,Z2581,Z2581⟩,⟨Z3519,(R Z7213 u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3776,(R Z7437 u24 24),(R u1 Z45 1)⟩,⟨(R u20 Z973 20),(R Z4825 u93 93),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u71 Z2023 71),Z5751,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2842,(R Z6838 u24 24),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z326 71),(R Z3995 u93 93),(R (R Z7595 u28 28) u116 116),(R u71 Z326 71)⟩,⟨(R u94 (R u90 Z1325 90) 94),(R (R Z4975 u78 78) u93 93),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨(R u108 Z2222 108),Z5821,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u57 Z3019 57),(R Z6935 u24 24),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z519,(R Z4380 u93 93),(R Z7738 u28 28),Z519⟩,⟨(R (R u32 (R (R Z1630 u24 24) u30 30) 32) u64 64),Z5464,(R (R u32 (R (R Z1630 u24 24) u30 30) 32) u64 64),(R (R u32 (R (R Z1630 u24 24) u30 30) 32) u64 64)⟩,⟨Z2433,(R Z6095 u116 116),Z2433,Z2433⟩,⟨Z3359,Z7086,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z716 7),Z4660,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z5560 u93 93),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2634,(R Z6753 u24 24),Z2634,Z2634⟩,⟨Z3594,(R Z7251 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3823,Z7476,(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1073 u86 86) u93 93),Z4869,(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u100 Z2067 100),Z5769,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2864,Z6866,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z362 71),Z4040,Z7631,(R u71 Z362 71)⟩,⟨Z1370,(R Z5022 u78 78),Z1370,Z1370⟩,⟨(R u108 (R u100 Z2276 100) 108),Z5837,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u121 Z3057 121),(R Z6971 u24 24),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4420 u93 93),(R Z7785 u116 116),(R (R Z569 u28 28) u44 44)⟩,⟨(R u65 Z1701 65),Z5482,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2454,(R Z6409 u28 28),Z2454,Z2454⟩,⟨Z3422,(R Z7131 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z754,Z4695,Z754,Z754⟩,⟨Z1919,(R Z5576 u93 93),Z1919,Z1919⟩,⟨Z2665,Z6772,Z2665,Z2665⟩,⟨Z3633,Z7293,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3692,Z7337,(R u1 Z15 1)⟩,⟨(R u1 Z825 1),(R Z4742 u78 78),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1954,Z5722,Z1954,Z1954⟩,⟨Z2758,Z6799,Z2758,Z2758⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3861,(R (R Z7529 u28 28) u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1165 71),Z4891,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2123 121),Z5792,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z2927 u116 116) u118 118),Z6894,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4104 u78 78),Z7675,(R u65 Z424 65)⟩,⟨Z1430,(R Z5046 u78 78),Z1430,Z1430⟩,⟨(R Z2319 u46 46),Z5858,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R Z3232 u64 64),Z7037,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u108 Z591 108),Z4576,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R u100 Z1752 100),Z5504,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u121 Z2542 121),Z6589,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3471,Z7189,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3741,(R Z7412 u24 24),(R u65 Z32 65)⟩,⟨(R (R Z913 u84 84) u86 86),Z4811,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u7 Z1995 7),Z5739,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u22 Z2790 22) 62),(R Z6819 u28 28),(R u62 (R u22 Z2790 22) 62),(R u62 (R u22 Z2790 22) 62)⟩⟩,⟨⟨(R u7 Z306 7),Z3883,(R Z7579 u24 24),(R u7 Z306 7)⟩,⟨(R u57 Z1251 57),(R Z4958 u78 78),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2189,Z5809,Z2189,Z2189⟩,⟨(R u57 Z2948 57),Z6918,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z488 u78 78),Z4343,(R (R Z7716 u24 24) u116 116),(R Z488 u78 78)⟩,⟨Z1566,(R Z5427 u93 93),Z1566,Z1566⟩,⟨Z2407,Z5969,Z2407,Z2407⟩,⟨Z3326,Z7068,Z3326,Z3326⟩⟩,⟨⟨Z654,Z4628,Z654,Z654⟩,⟨(R u100 Z1797 100),(R Z5546 u93 93),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2596,Z6732,Z2596,Z2596⟩,⟨Z3527,Z7218,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3783,(R (R Z7442 u24 24) u116 116),(R u65 Z65 65)⟩,⟨(R (R (R u20 Z992 20) u24 24) u28 28),Z4854,(R (R (R u20 Z992 20) u24 24) u28 28),(R (R (R u20 Z992 20) u24 24) u28 28)⟩,⟨Z2044,Z5755,Z2044,Z2044⟩,⟨Z2851,(R Z6845 u28 28),Z2851,Z2851⟩⟩,⟨⟨(R u71 Z330 71),Z4014,Z7599,(R u71 Z330 71)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5005 u78 78),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2226,Z5825,Z2226,Z2226⟩,⟨(R u57 Z3029 57),Z6940,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z535,(R Z4394 u93 93),(R Z7753 u28 28),Z535⟩,⟨(R u1 Z1666 1),Z5469,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2439,(R Z6191 u24 24),Z2439,Z2439⟩,⟨Z3376,(R Z7097 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z723 7),Z4667,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1874,(R Z5564 u93 93),Z1874,Z1874⟩,⟨Z2651,Z6757,Z2651,Z2651⟩,⟨Z3610,Z7259,Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z141,Z3827,(R Z7490 u24 24),Z141⟩,⟨(R u22 Z1086 22),Z4873,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2071,Z5773,Z2071,Z2071⟩,⟨Z2869,(R Z6872 u116 116),Z2869,Z2869⟩⟩,⟨⟨(R u71 Z366 71),Z4047,(R Z7637 u24 24),(R u71 Z366 71)⟩,⟨Z1376,(R Z5028 u78 78),Z1376,Z1376⟩,⟨(R u108 Z2280 108),Z5841,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3069,(R (R Z6982 u24 24) u28 28),Z3069,Z3069⟩⟩,⟨⟨Z575,Z4532,Z7822,Z575⟩,⟨Z1712,Z5487,Z1712,Z1712⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z6493 u24 24) u28 28),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3428,Z7140,Z3428,Z3428⟩⟩,⟨⟨Z771,Z4703,Z771,Z771⟩,⟨Z1923,(R Z5580 u93 93),Z1923,Z1923⟩,⟨Z2671,Z6778,Z2671,Z2671⟩,⟨Z3644,(R Z7297 u28 28),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3710,(R Z7353 u28 28),(R u65 Z19 65)⟩,⟨(R u65 Z847 65),(R Z4747 u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1973 u118 118),Z5727,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z6804 u116 116),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u22 Z263 22),Z3866,Z7534,(R u22 Z263 22)⟩,⟨(R u71 Z1172 71),Z4895,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2131,Z5796,Z2131,Z2131⟩,⟨(R u57 Z2935 57),(R Z6899 u116 116),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4114 u78 78),(R (R Z7691 u24 24) u28 28),(R u65 Z431 65)⟩,⟨Z1464,(R Z5051 u78 78),Z1464,Z1464⟩,⟨Z2334,Z5862,Z2334,Z2334⟩,⟨Z3254,Z7047,Z3254,Z3254⟩⟩,⟨⟨Z603,Z4592,Z603,Z603⟩,⟨Z1756,Z5508,Z1756,Z1756⟩,⟨(R u121 Z2550 121),Z6713,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3501,Z7196,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3756,Z7420,(R u1 Z37 1)⟩,⟨Z943,(R Z4817 u93 93),Z943,Z943⟩,⟨(R u71 Z2010 71),Z5743,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2827,Z6826,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z317 7),(R Z3918 u93 93),(R Z7585 u24 24),(R u7 Z317 7)⟩,⟨(R u121 Z1276 121),(R Z4963 u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2209,Z5813,Z2209,Z2209⟩,⟨(R u121 Z2961 121),(R Z6922 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z500,Z4351,(R Z7722 u24 24),Z500⟩,⟨(R (R Z1600 u93 93) u96 96),Z5456,(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨Z2423,Z5995,Z2423,Z2423⟩,⟨Z3335,(R Z7072 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4640,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u100 Z1845 100),(R Z5550 u93 93),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R Z2611 u118 118) u122 122),Z6742,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3534,(R Z7227 u24 24),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3801,(R Z7447 u28 28),(R u65 Z69 65)⟩,⟨(R u22 Z1028 22),Z4858,(R u22 Z1028 22),(R u22 Z1028 22)⟩,⟨(R Z2055 u36 36),Z5759,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2855,Z6850,Z2855,Z2855⟩⟩,⟨⟨Z334,Z4025,Z7612,Z334⟩,⟨Z1355,(R Z5010 u78 78),Z1355,Z1355⟩,⟨Z2241,Z5829,Z2241,Z2241⟩,⟨(R u57 Z3033 57),Z6953,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z543,(R Z4403 u93 93),(R (R Z7761 u28 28) u116 116),Z543⟩,⟨(R u1 Z1674 1),Z5474,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2444,Z6271,Z2444,Z2444⟩,⟨Z3385,(R Z7107 u24 24),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z739 71),Z4675,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1897,(R Z5568 u93 93),Z1897,Z1897⟩,⟨Z2657,(R Z6762 u116 116),Z2657,Z2657⟩,⟨Z3615,Z7266,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3831,Z7496,(R u100 Z180 100)⟩,⟨(R (R u22 Z1101 22) u30 30),Z4877,(R (R u22 Z1101 22) u30 30),(R (R u22 Z1101 22) u30 30)⟩,⟨Z2080,Z5778,Z2080,Z2080⟩,⟨Z2875,Z6882,Z2875,Z2875⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4068 u78 78) u93 93),(R Z7646 u28 28),(R u71 Z370 71)⟩,⟨Z1384,(R Z5034 u78 78),Z1384,Z1384⟩,⟨(R u108 Z2284 108),Z5846,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z6992 u28 28),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u108 Z579 108),Z4541,(R Z7840 u116 116),(R u108 Z579 108)⟩,⟨(R Z1734 u36 36),Z5491,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u108 Z2498 108),(R Z6511 u24 24),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3443,Z7147,Z3443,Z3443⟩⟩,⟨⟨Z780,Z4712,Z780,Z780⟩,⟨Z1928,(R Z5584 u93 93),Z1928,Z1928⟩,⟨(R u20 Z2679 20),(R Z6782 u24 24),(R u20 Z2679 20),(R u20 Z2679 20)⟩,⟨Z3651,Z7302,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3670,(R Z7322 u28 28),(R u1 Z5 1)⟩,⟨(R (R Z808 u78 78) u96 96),Z4728,(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1937,Z5711,Z1937,Z1937⟩,⟨Z2729,Z6787,Z2729,Z2729⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3839,(R (R Z7512 u24 24) u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1145 7),Z4884,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2095 57),Z5783,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2899 u64 64),Z6887,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4086 u78 78),Z7654,(R u1 Z398 1)⟩,⟨Z1389,(R Z5039 u78 78),Z1389,Z1389⟩,⟨(R u108 Z2291 108),Z5851,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7006,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z584,Z4556,Z584,Z584⟩,⟨(R u100 Z1741 100),Z5496,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u57 Z2518 57),(R Z6543 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3451,(R Z7170 u116 116),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3719,Z7367,(R u65 Z24 65)⟩,⟨(R u65 Z856 65),Z4803,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1981 7),Z5732,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z2777 62),Z6811,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3876,Z7569,(R (R Z294 u78 78) u86 86)⟩,⟨(R (R Z1231 u84 84) u86 86),Z4900,(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨(R Z2161 u46 46),Z5801,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2940 57),(R Z6906 u24 24),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4315 u93 93),(R Z7697 u24 24),(R Z461 u26 26)⟩,⟨Z1553,(R Z5056 u78 78),Z1553,Z1553⟩,⟨(R (R Z2345 u110 110) u125 125),Z5868,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7055,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z625,Z4603,Z625,Z625⟩,⟨Z1776,(R Z5538 u93 93),Z1776,Z1776⟩,⟨Z2563,(R Z6720 u24 24),Z2563,Z2563⟩,⟨Z3512,(R Z7204 u24 24),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3763,(R (R Z7434 u24 24) u28 28),(R u1 Z42 1)⟩,⟨(R Z967 u84 84),(R Z4822 u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2019 71),Z5748,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2837,(R Z6834 u24 24),Z2837,Z2837⟩⟩,⟨⟨(R u71 Z322 71),Z3991,(R Z7591 u28 28),(R u71 Z322 71)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R (R Z4971 u78 78) u93 93),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R u108 Z2217 108),Z5818,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6932,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z515,Z4364,(R Z7734 u28 28),Z515⟩,⟨(R Z1605 u93 93),Z5461,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2429,(R Z6057 u24 24),Z2429,Z2429⟩,⟨Z3352,(R Z7080 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z710 7),Z4654,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z5557 u93 93),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2623,Z6749,Z2623,Z2623⟩,⟨Z3589,(R (R Z7246 u24 24) u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3818,(R Z7459 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1062,Z4866,Z1062,Z1062⟩,⟨(R u100 Z2061 100),Z5766,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2860,Z6858,Z2860,Z2860⟩⟩,⟨⟨(R u7 Z341 7),Z4032,Z7622,(R u7 Z341 7)⟩,⟨(R Z1364 u28 28),(R Z5019 u78 78),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 (R u100 Z2273 100) 108),Z5834,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u121 Z3048 121),Z6962,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z548,(R Z4415 u93 93),(R Z7780 u116 116),Z548⟩,⟨(R u65 Z1695 65),Z5479,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2451,(R Z6341 u116 116),Z2451,Z2451⟩,⟨Z3413,(R (R Z7126 u24 24) u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z748 71),Z4688,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1905,(R Z5573 u93 93),Z1905,Z1905⟩,⟨(R Z2662 u116 116),(R Z6768 u24 24),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3620,(R Z7281 u116 116),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3689,Z7329,(R u1 Z12 1)⟩,⟨(R u1 Z814 1),(R (R Z4737 u78 78) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1948 u46 46),Z5717,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2743,Z6793,Z2743,Z2743⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3858,(R Z7521 u24 24),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1158 71),Z4888,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2117 121),Z5788,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2914,(R Z6891 u28 28),Z2914,Z2914⟩⟩,⟨⟨(R u65 Z418 65),(R Z4099 u78 78),Z7667,(R u65 Z418 65)⟩,⟨Z1393,(R Z5043 u78 78),Z1393,Z1393⟩,⟨Z2313,Z5855,Z2313,Z2313⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7024,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u108 Z588 108),Z4570,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u100 Z1749 100),Z5501,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u121 Z2535 121),(R Z6567 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3458,Z7179,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3735,(R Z7400 u24 24),(R u65 Z29 65)⟩,⟨(R u22 (R u20 Z877 20) 22),Z4808,(R u22 (R u20 Z877 20) 22),(R u22 (R u20 Z877 20) 22)⟩,⟨(R u7 Z1990 7),Z5736,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2786 62),(R Z6816 u116 116),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u7 Z302 7),Z3880,(R Z7576 u116 116),(R u7 Z302 7)⟩,⟨Z1235,(R (R Z4952 u78 78) u93 93),Z1235,Z1235⟩,⟨Z2171,Z5806,Z2171,Z2171⟩,⟨(R u57 Z2945 57),Z6911,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u90 Z480 90),Z4334,(R (R Z7703 u24 24) u116 116),(R u90 Z480 90)⟩,⟨(R u32 Z1558 32),(R Z5424 u93 93),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2402,Z5872,Z2402,Z2402⟩,⟨Z3317,Z7061,Z3317,Z3317⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z4616,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R Z1788 u36 36),(R Z5543 u93 93),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2582,Z6726,Z2582,Z2582⟩,⟨Z3521,Z7215,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3778,(R Z7438 u24 24),(R u65 Z62 65)⟩,⟨(R u20 Z974 20),Z4850,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2030,Z5752,Z2030,Z2030⟩,⟨Z2843,(R Z6839 u28 28),Z2843,Z2843⟩⟩,⟨⟨(R u71 Z327 71),(R Z3996 u93 93),(R Z7596 u28 28),(R u71 Z327 71)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R (R Z4976 u78 78) u93 93),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u108 Z2223 108),Z5822,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u57 Z3020 57),(R Z6936 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z522,(R Z4384 u93 93),(R (R Z7739 u28 28) u116 116),Z522⟩,⟨(R (R u32 (R (R (R Z1632 u24 24) u28 28) u30 30) 32) u64 64),Z5466,(R (R u32 (R (R (R Z1632 u24 24) u28 28) u30 30) 32) u64 64),(R (R u32 (R (R (R Z1632 u24 24) u28 28) u30 30) 32) u64 64)⟩,⟨Z2435,(R Z6127 u24 24),Z2435,Z2435⟩,⟨Z3372,Z7089,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z719 7),Z4662,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z5561 u93 93),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨Z2635,(R Z6754 u28 28),Z2635,Z2635⟩,⟨Z3595,(R Z7254 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3824,(R Z7477 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1074 u86 86) u93 93),Z4870,(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R u100 Z2068 100),Z5770,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2865,Z6868,Z2865,Z2865⟩⟩,⟨⟨(R u71 Z363 71),Z4042,(R (R Z7633 u24 24) u28 28),(R u71 Z363 71)⟩,⟨Z1372,(R Z5024 u78 78),Z1372,Z1372⟩,⟨(R u108 (R u100 Z2277 100) 108),Z5838,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u121 Z3058 121),(R Z6972 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4516,(R Z7789 u116 116),(R (R Z572 u28 28) u44 44)⟩,⟨(R u65 Z1703 65),Z5484,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2463,(R Z6411 u28 28),Z2463,Z2463⟩,⟨Z3424,(R (R Z7135 u28 28) u116 116),Z3424,Z3424⟩⟩,⟨⟨Z758,Z4696,Z758,Z758⟩,⟨Z1920,(R Z5577 u93 93),Z1920,Z1920⟩,⟨Z2667,Z6773,Z2667,Z2667⟩,⟨Z3635,Z7294,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3696,Z7340,(R u1 Z16 1)⟩,⟨(R u65 Z840 65),(R Z4744 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1957,Z5723,Z1957,Z1957⟩,⟨Z2761,Z6800,Z2761,Z2761⟩⟩,⟨⟨Z247,Z3862,Z7531,Z247⟩,⟨(R u71 Z1167 71),Z4892,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2125 121),Z5793,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z2928 u118 118) u128 128),Z6895,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4107 u78 78),(R Z7676 u116 116),(R u65 Z427 65)⟩,⟨(R u90 Z1436 90),(R Z5048 u78 78),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R Z2320 u46 46),Z5859,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R Z3233 u64 64),Z7040,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u108 Z592 108),Z4580,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R u100 Z1753 100),Z5505,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u121 Z2544 121),(R Z6595 u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3472,(R Z7191 u24 24),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3750,(R Z7413 u28 28),(R u65 Z33 65)⟩,⟨Z917,Z4812,Z917,Z917⟩,⟨(R u7 Z1996 7),Z5740,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u22 Z2792 22) 62),Z6820,(R u62 (R u22 Z2792 22) 62),(R u62 (R u22 Z2792 22) 62)⟩⟩,⟨⟨(R u7 Z314 7),Z3884,(R Z7581 u24 24),(R u7 Z314 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z4959 u78 78),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2200,Z5810,Z2200,Z2200⟩,⟨(R u121 Z2955 121),Z6919,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z493,Z4344,(R Z7718 u24 24),Z493⟩,⟨Z1579,(R Z5428 u93 93),Z1579,Z1579⟩,⟨Z2412,Z5971,Z2412,Z2412⟩,⟨Z3327,Z7069,Z3327,Z3327⟩⟩,⟨⟨Z657,Z4631,Z657,Z657⟩,⟨(R u100 Z1799 100),(R Z5547 u93 93),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z6733,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨Z3528,Z7221,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3784,(R Z7443 u24 24),(R u65 Z66 65)⟩,⟨(R (R (R u20 Z996 20) u24 24) u28 28),Z4855,(R (R (R u20 Z996 20) u24 24) u28 28),(R (R (R u20 Z996 20) u24 24) u28 28)⟩,⟨Z2050,Z5756,Z2050,Z2050⟩,⟨Z2852,(R (R Z6846 u28 28) u116 116),Z2852,Z2852⟩⟩,⟨⟨(R u71 Z331 71),Z4020,Z7600,(R u71 Z331 71)⟩,⟨Z1341,(R Z5006 u78 78),Z1341,Z1341⟩,⟨Z2228,Z5826,Z2228,Z2228⟩,⟨(R u57 Z3030 57),Z6941,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z538,(R Z4396 u93 93),(R Z7754 u28 28),Z538⟩,⟨(R u1 Z1668 1),Z5470,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2440,Z6209,Z2440,Z2440⟩,⟨Z3380,Z7098,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z725 7),Z4668,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1879,(R Z5565 u93 93),Z1879,Z1879⟩,⟨Z2652,Z6758,Z2652,Z2652⟩,⟨Z3611,Z7260,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3828,(R Z7491 u28 28),(R u20 Z155 20)⟩,⟨(R (R (R u22 Z1097 22) u24 24) u30 30),Z4874,(R (R (R u22 Z1097 22) u24 24) u30 30),(R (R (R u22 Z1097 22) u24 24) u30 30)⟩,⟨(R u100 Z2073 100),Z5774,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2872,Z6873,Z2872,Z2872⟩⟩,⟨⟨(R u71 Z367 71),(R Z4062 u78 78),(R Z7638 u24 24),(R u71 Z367 71)⟩,⟨Z1378,(R Z5030 u78 78),Z1378,Z1378⟩,⟨(R u108 Z2281 108),Z5842,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3071,(R Z6983 u24 24),Z3071,Z3071⟩⟩,⟨⟨(R u108 Z576 108),Z4535,(R Z7830 u116 116),(R u108 Z576 108)⟩,⟨Z1717,Z5488,Z1717,Z1717⟩,⟨(R u108 Z2485 108),(R (R Z6495 u24 24) u28 28),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3430,Z7142,Z3430,Z3430⟩⟩,⟨⟨Z773,Z4704,Z773,Z773⟩,⟨Z1924,(R Z5581 u93 93),Z1924,Z1924⟩,⟨(R u20 Z2673 20),Z6779,(R u20 Z2673 20),(R u20 Z2673 20)⟩,⟨Z3645,Z7298,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3712,(R Z7356 u28 28),(R u65 Z20 65)⟩,⟨(R u65 Z849 65),(R Z4748 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5728,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6806,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z265,Z3868,(R Z7537 u116 116),Z265⟩,⟨(R u71 Z1174 71),Z4896,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2136,Z5797,Z2136,Z2136⟩,⟨(R u57 Z2936 57),Z6900,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z436,(R Z4115 u78 78),(R (R Z7692 u24 24) u28 28),Z436⟩,⟨(R Z1469 u30 30),(R Z5052 u78 78),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2336,Z5863,Z2336,Z2336⟩,⟨Z3255,Z7048,Z3255,Z3255⟩⟩,⟨⟨Z609,Z4594,Z609,Z609⟩,⟨Z1757,(R Z5534 u93 93),Z1757,Z1757⟩,⟨(R u121 Z2551 121),Z6714,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3503,Z7197,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3758,(R Z7421 u116 116),(R u1 Z38 1)⟩,⟨Z958,(R Z4818 u93 93),Z958,Z958⟩,⟨(R u71 Z2012 71),Z5744,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2830,(R Z6827 u116 116),Z2830,Z2830⟩⟩,⟨⟨(R u71 Z318 71),(R Z3974 u78 78),(R (R Z7586 u24 24) u116 116),(R u71 Z318 71)⟩,⟨(R u121 Z1277 121),(R Z4964 u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2210 u44 44),Z5814,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u121 Z2962 121),Z6923,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z503,Z4352,(R (R Z7725 u24 24) u116 116),Z503⟩,⟨(R (R Z1601 u93 93) u96 96),Z5457,(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨Z2425,Z6005,Z2425,Z2425⟩,⟨Z3337,Z7073,Z3337,Z3337⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4644,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z5552 u93 93),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z6743,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,⟨Z3572,Z7232,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3803,(R Z7450 u28 28),(R u65 Z70 65)⟩,⟨(R u22 Z1032 22),Z4861,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨(R Z2056 u36 36),Z5760,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z2856,Z6851,Z2856,Z2856⟩⟩,⟨⟨(R u7 Z335 7),Z4027,Z7615,(R u7 Z335 7)⟩,⟨Z1358,(R Z5011 u78 78),Z1358,Z1358⟩,⟨(R u108 Z2269 108),Z5830,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u57 Z3034 57),Z6954,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z544,(R Z4404 u93 93),(R (R Z7766 u28 28) u116 116),Z544⟩,⟨Z1680,Z5475,Z1680,Z1680⟩,⟨Z2446,(R Z6305 u24 24),Z2446,Z2446⟩,⟨Z3386,Z7112,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z740 71),Z4676,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1898,(R Z5569 u93 93),Z1898,Z1898⟩,⟨Z2658,Z6763,Z2658,Z2658⟩,⟨Z3616,Z7267,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3832,Z7498,(R u100 Z182 100)⟩,⟨(R (R (R u22 Z1102 22) u24 24) u30 30),Z4880,(R (R (R u22 Z1102 22) u24 24) u30 30),(R (R (R u22 Z1102 22) u24 24) u30 30)⟩,⟨Z2083,Z5779,Z2083,Z2083⟩,⟨Z2876,(R Z6883 u116 116),Z2876,Z2876⟩⟩,⟨⟨Z386,(R Z4080 u78 78),(R Z7649 u28 28),Z386⟩,⟨Z1385,(R Z5035 u78 78),Z1385,Z1385⟩,⟨(R u108 (R u100 Z2285 100) 108),Z5847,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z6995 u28 28),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z580,Z4544,Z7841,Z580⟩,⟨(R Z1735 u36 36),Z5492,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z6513 u24 24),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3445,Z7152,Z3445,Z3445⟩⟩,⟨⟨Z802,Z4716,Z802,Z802⟩,⟨Z1930,(R Z5585 u93 93),Z1930,Z1930⟩,⟨(R u20 Z2681 20),(R Z6783 u28 28),(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3661,Z7304,Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3672,Z7323,(R u1 Z6 1)⟩,⟨(R Z809 u96 96),Z4731,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1940,Z5713,Z1940,Z1940⟩,⟨Z2735,Z6788,Z2735,Z2735⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3840,(R Z7513 u24 24),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1146 7),Z4885,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2099 57),Z5784,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z2900 u24 24) u64 64),Z6888,(R (R Z2900 u24 24) u64 64),(R (R Z2900 u24 24) u64 64)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4088 u78 78),Z7655,(R u1 Z402 1)⟩,⟨Z1390,(R Z5040 u78 78),Z1390,Z1390⟩,⟨Z2295,Z5852,Z2295,Z2295⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7007 u116 116),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u108 Z585 108),Z4562,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1743,Z5497,Z1743,Z1743⟩,⟨(R u57 Z2521 57),(R Z6545 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3452,Z7173,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3722,Z7385,(R u65 Z25 65)⟩,⟨Z859,Z4804,Z859,Z859⟩,⟨(R u7 Z1984 7),Z5733,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z2780 62),Z6812,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R Z295 u78 78),Z3877,Z7571,(R Z295 u78 78)⟩,⟨(R (R Z1232 u86 86) u96 96),Z4901,(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨(R (R Z2162 u44 44) u46 46),Z5802,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u57 Z2941 57),(R Z6907 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z462,(R Z4316 u93 93),(R Z7698 u24 24),Z462⟩,⟨(R u32 Z1554 32),(R Z5421 u93 93),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R (R Z2346 u110 110) u125 125),Z5869,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7056,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z638,Z4604,Z638,Z638⟩,⟨Z1777,(R Z5539 u93 93),Z1777,Z1777⟩,⟨Z2572,Z6722,Z2572,Z2572⟩,⟨Z3515,Z7206,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3764,(R Z7435 u24 24),(R u1 Z43 1)⟩,⟨(R Z968 u84 84),(R Z4823 u93 93),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2021 71),Z5749,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2838,(R Z6836 u24 24),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z324 71),(R Z3993 u93 93),(R Z7592 u28 28),(R u71 Z324 71)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R (R Z4972 u78 78) u93 93),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u108 Z2219 108),Z5819,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6933,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z517,Z4366,(R Z7735 u28 28),Z517⟩,⟨(R (R u32 (R (R (R Z1628 u24 24) u28 28) u30 30) 32) u64 64),Z5462,(R (R u32 (R (R (R Z1628 u24 24) u28 28) u30 30) 32) u64 64),(R (R u32 (R (R (R Z1628 u24 24) u28 28) u30 30) 32) u64 64)⟩,⟨Z2430,(R Z6063 u28 28),Z2430,Z2430⟩,⟨Z3353,Z7083,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z713 7),Z4655,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u108 (R u100 Z1855 100) 108),(R Z5558 u93 93),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨Z2632,Z6751,Z2632,Z2632⟩,⟨Z3591,(R Z7248 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3821,Z7468,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1070 u86 86) u93 93),Z4867,(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u100 Z2062 100),Z5767,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2862,Z6863,Z2862,Z2862⟩⟩,⟨⟨(R u7 Z343 7),Z4036,(R Z7625 u116 116),(R u7 Z343 7)⟩,⟨(R Z1366 u28 28),(R Z5020 u78 78),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u108 Z2274 108),Z5835,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 Z3055 121),Z6965,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z551,(R Z4416 u93 93),Z7782,Z551⟩,⟨(R u65 Z1698 65),Z5480,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2452,(R Z6363 u28 28),Z2452,Z2452⟩,⟨Z3415,(R Z7127 u24 24),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z749 71),Z4691,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1909,(R Z5574 u93 93),Z1909,Z1909⟩,⟨(R Z2663 u116 116),(R Z6769 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3627,Z7282,Z3627,Z3627⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3690,(R Z7332 u24 24),(R u1 Z13 1)⟩,⟨(R u1 Z817 1),(R Z4740 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1949 u46 46),Z5719,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2744,(R Z6795 u24 24),Z2744,Z2744⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3859,(R Z7522 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1161 71),Z4889,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2119 121),Z5790,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z6892,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4100 u78 78),Z7672,(R u65 Z421 65)⟩,⟨(R u90 Z1423 90),(R Z5044 u78 78),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R Z2316 u46 46),Z5856,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3211,(R Z7025 u116 116),Z3211,Z3211⟩⟩,⟨⟨Z589,Z4571,Z589,Z589⟩,⟨(R u100 Z1750 100),Z5502,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u121 Z2538 121),Z6577,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3469,Z7182,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3738,Z7405,(R u65 Z30 65)⟩,⟨(R u90 Z899 90),Z4809,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u7 Z1992 7),Z5737,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u22 Z2787 22) 62),Z6817,(R u62 (R u22 Z2787 22) 62),(R u62 (R u22 Z2787 22) 62)⟩⟩,⟨⟨(R u7 Z304 7),Z3881,Z7577,(R u7 Z304 7)⟩,⟨(R u57 Z1248 57),(R Z4955 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2177 108),Z5807,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u57 Z2946 57),Z6912,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u90 Z482 90),Z4340,(R Z7706 u24 24),(R u90 Z482 90)⟩,⟨(R u32 Z1560 32),(R Z5425 u93 93),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2403,Z5961,Z2403,Z2403⟩,⟨Z3319,Z7062,Z3319,Z3319⟩⟩,⟨⟨(R Z651 u93 93),Z4619,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1790 u36 36),(R Z5544 u93 93),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2585,Z6728,Z2585,Z2585⟩,⟨Z3522,(R Z7216 u24 24),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3780,(R Z7439 u24 24),(R u65 Z63 65)⟩,⟨(R u20 Z980 20),Z4852,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2032,Z5753,Z2032,Z2032⟩,⟨Z2849,(R Z6841 u28 28),Z2849,Z2849⟩⟩,⟨⟨(R u71 Z328 71),Z4008,Z7597,(R u71 Z328 71)⟩,⟨(R u90 Z1328 90),(R (R Z4977 u78 78) u93 93),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u108 Z2224 108),Z5823,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u57 Z3021 57),Z6937,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z525,(R Z4388 u93 93),(R Z7748 u28 28),Z525⟩,⟨Z1659,Z5467,Z1659,Z1659⟩,⟨Z2437,Z6173,Z2437,Z2437⟩,⟨Z3373,(R Z7093 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z720 7),Z4664,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R u100 Z1867 100) u116 116),(R Z5562 u93 93),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨Z2637,Z6755,Z2637,Z2637⟩,⟨Z3596,(R (R Z7255 u28 28) u116 116),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3825,Z7478,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u22 Z1082 22),Z4871,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u100 Z2069 100),Z5771,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2866,Z6869,Z2866,Z2866⟩⟩,⟨⟨(R u71 Z364 71),Z4044,(R Z7634 u24 24),(R u71 Z364 71)⟩,⟨Z1373,(R Z5026 u78 78),Z1373,Z1373⟩,⟨(R u108 Z2278 108),Z5839,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u121 Z3059 121),Z6973,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z573,Z4524,Z7818,Z573⟩,⟨(R u65 Z1704 65),Z5485,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6425,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3425,Z7137,Z3425,Z3425⟩⟩,⟨⟨(R u32 Z768 32),Z4699,(R u32 Z768 32),(R u32 Z768 32)⟩,⟨Z1921,(R Z5578 u93 93),Z1921,Z1921⟩,⟨Z2668,Z6774,Z2668,Z2668⟩,⟨Z3641,Z7295,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3707,(R Z7347 u24 24),(R u1 Z17 1)⟩,⟨(R u65 Z843 65),(R Z4745 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1963,Z5724,Z1963,Z1963⟩,⟨Z2764,Z6801,Z2764,Z2764⟩⟩,⟨⟨(R u22 Z261 22),Z3863,Z7532,(R u22 Z261 22)⟩,⟨(R u71 Z1169 71),Z4893,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2126 121),Z5794,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z6896,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4108 u78 78),Z7677,(R u65 Z428 65)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5049 u78 78),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2321,Z5860,Z2321,Z2321⟩,⟨(R Z3234 u64 64),(R Z7042 u24 24),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z593,Z4582,Z593,Z593⟩,⟨(R u100 Z1754 100),Z5506,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u121 Z2547 121),Z6653,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3475,(R Z7192 u28 28),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3753,Z7417,(R u65 Z34 65)⟩,⟨(R u20 Z921 20),(R Z4815 u93 93),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u7 Z1997 7),Z5741,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2825,Z6822,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z315 7),Z3885,(R Z7582 u24 24),(R u7 Z315 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z4960 u78 78),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2204,Z5811,Z2204,Z2204⟩,⟨(R u121 Z2956 121),Z6920,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z496,Z4348,(R Z7720 u24 24),Z496⟩,⟨Z1597,(R Z5429 u93 93),Z1597,Z1597⟩,⟨Z2413,Z5979,Z2413,Z2413⟩,⟨Z3328,Z7070,Z3328,Z3328⟩⟩,⟨⟨Z663,Z4632,Z663,Z663⟩,⟨Z1805,(R Z5548 u93 93),Z1805,Z1805⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z6737 u24 24),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨Z3531,Z7224,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3787,(R Z7444 u28 28),(R u65 Z67 65)⟩,⟨Z1023,Z4856,Z1023,Z1023⟩,⟨(R Z2052 u36 36),Z5757,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2853,(R Z6847 u28 28),Z2853,Z2853⟩⟩,⟨⟨(R u71 Z332 71),Z4022,Z7602,(R u71 Z332 71)⟩,⟨Z1352,(R Z5007 u78 78),Z1352,Z1352⟩,⟨Z2233,Z5827,Z2233,Z2233⟩,⟨(R u57 Z3031 57),(R Z6944 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z540,(R Z4399 u93 93),(R Z7756 u28 28),Z540⟩,⟨(R u1 Z1669 1),Z5471,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2441,Z6211,Z2441,Z2441⟩,⟨Z3382,Z7101,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z733 71),Z4670,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1893,(R Z5566 u93 93),Z1893,Z1893⟩,⟨Z2655,Z6759,Z2655,Z2655⟩,⟨Z3613,Z7262,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3829,Z7492,(R u20 Z158 20)⟩,⟨(R (R (R u22 Z1098 22) u24 24) u30 30),Z4875,(R (R (R u22 Z1098 22) u24 24) u30 30),(R (R (R u22 Z1098 22) u24 24) u30 30)⟩,⟨(R u100 Z2074 100),Z5776,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2873,(R Z6876 u116 116),Z2873,Z2873⟩⟩,⟨⟨(R u71 Z368 71),(R Z4063 u78 78),(R (R Z7641 u24 24) u116 116),(R u71 Z368 71)⟩,⟨Z1379,(R Z5031 u78 78),Z1379,Z1379⟩,⟨(R u108 (R u100 Z2282 100) 108),Z5844,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z6986 u24 24),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨Z577,Z4536,Z7831,Z577⟩,⟨Z1729,Z5489,Z1729,Z1729⟩,⟨(R u108 Z2487 108),(R Z6497 u24 24),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3439,(R Z7143 u116 116),Z3439,Z3439⟩⟩,⟨⟨(R u32 Z774 32),Z4707,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1925,(R Z5582 u93 93),Z1925,Z1925⟩,⟨(R u20 Z2675 20),Z6780,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3647,Z7300,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3713,(R (R Z7360 u28 28) u116 116),(R u65 Z21 65)⟩,⟨(R u65 Z851 65),(R Z4749 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5729,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z6807 u24 24),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u22 Z267 22),Z3873,(R Z7559 u116 116),(R u22 Z267 22)⟩,⟨(R u71 Z1175 71),Z4897,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2145,Z5798,Z2145,Z2145⟩,⟨(R u57 Z2937 57),Z6901,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z440,(R Z4116 u78 78),(R (R Z7694 u24 24) u28 28),Z440⟩,⟨(R Z1470 u30 30),(R Z5053 u78 78),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2339,Z5864,Z2339,Z2339⟩,⟨Z3256,(R Z7051 u116 116),Z3256,Z3256⟩⟩,⟨⟨Z620,Z4596,Z620,Z620⟩,⟨Z1758,(R Z5535 u93 93),Z1758,Z1758⟩,⟨Z2556,Z6715,Z2556,Z2556⟩,⟨Z3505,Z7199,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3759,(R Z7423 u24 24),(R u1 Z39 1)⟩,⟨Z961,(R Z4819 u93 93),Z961,Z961⟩,⟨(R u71 Z2013 71),Z5745,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2832,(R (R Z6829 u24 24) u28 28),Z2832,Z2832⟩⟩,⟨⟨(R u71 Z319 71),(R Z3975 u78 78),(R Z7588 u28 28),(R u71 Z319 71)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R Z4965 u78 78),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R Z2212 u44 44),Z5815,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u121 Z2963 121),Z6925,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z509,Z4356,(R (R Z7730 u24 24) u116 116),Z509⟩,⟨(R (R Z1602 u93 93) u96 96),Z5458,(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,⟨Z2426,Z6007,Z2426,Z2426⟩,⟨Z3339,Z7075,Z3339,Z3339⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4648,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u100 Z1848 100),(R Z5553 u93 93),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2613,Z6745,Z2613,Z2613⟩,⟨Z3574,(R Z7239 u24 24),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3805,(R (R Z7451 u28 28) u116 116),(R u65 Z71 65)⟩,⟨Z1038,Z4862,Z1038,Z1038⟩,⟨(R u100 Z2057 100),Z5761,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z2857,Z6853,Z2857,Z2857⟩⟩,⟨⟨(R u7 Z336 7),Z4028,Z7618,(R u7 Z336 7)⟩,⟨Z1361,(R Z5012 u78 78),Z1361,Z1361⟩,⟨(R u108 (R u100 Z2270 100) 108),Z5831,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R u121 Z3045 121),(R Z6957 u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z545,(R Z4408 u93 93),(R (R Z7768 u28 28) u116 116),Z545⟩,⟨(R u65 Z1689 65),Z5476,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2448,(R Z6307 u24 24),Z2448,Z2448⟩,⟨Z3388,(R Z7119 u24 24),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z742 71),Z4680,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1899,(R Z5570 u93 93),Z1899,Z1899⟩,⟨Z2659,Z6764,Z2659,Z2659⟩,⟨Z3617,Z7272,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3833,(R Z7501 u24 24),(R u100 Z185 100)⟩,⟨Z1129,Z4881,Z1129,Z1129⟩,⟨(R u57 Z2086 57),Z5780,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2877,Z6884,Z2877,Z2877⟩⟩,⟨⟨Z387,(R Z4082 u78 78),(R (R Z7650 u28 28) u116 116),Z387⟩,⟨Z1386,(R Z5036 u78 78),Z1386,Z1386⟩,⟨(R u108 (R u100 Z2286 100) 108),Z5848,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R u108 Z3107 108),(R (R Z6999 u28 28) u116 116),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u108 Z581 108),Z4548,(R Z7852 u116 116),(R u108 Z581 108)⟩,⟨(R Z1738 u36 36),Z5493,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2507,(R (R Z6527 u24 24) u116 116),Z2507,Z2507⟩,⟨Z3446,Z7158,Z3446,Z3446⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z4720,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1931,(R Z5586 u93 93),Z1931,Z1931⟩,⟨(R u20 Z2684 20),Z6784,(R u20 Z2684 20),(R u20 Z2684 20)⟩,⟨Z3663,Z7314,Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3675,Z7325,(R u1 Z7 1)⟩,⟨(R (R Z810 u78 78) u96 96),Z4732,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1943,Z5714,Z1943,Z1943⟩,⟨Z2740,Z6790,Z2740,Z2740⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3841,(R Z7516 u24 24),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1148 7),Z4886,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2112 121),Z5786,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z2902 u24 24) u64 64),Z6889,(R (R Z2902 u24 24) u64 64),(R (R Z2902 u24 24) u64 64)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4092 u78 78),Z7659,(R u1 Z405 1)⟩,⟨Z1391,(R Z5041 u78 78),Z1391,Z1391⟩,⟨Z2308,Z5853,Z2308,Z2308⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7016,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z586,Z4564,Z586,Z586⟩,⟨Z1744,Z5498,Z1744,Z1744⟩,⟨(R u57 Z2522 57),(R Z6547 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3454,Z7174,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3724,(R Z7386 u116 116),(R u65 Z26 65)⟩,⟨Z864,Z4806,Z864,Z864⟩,⟨(R u7 Z1986 7),Z5734,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u22 Z2781 22) 62),Z6813,(R u62 (R u22 Z2781 22) 62),(R u62 (R u22 Z2781 22) 62)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z3878,Z7572,(R (R Z297 u78 78) u86 86)⟩,⟨(R (R Z1233 u84 84) u96 96),Z4902,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R u108 Z2164 108),Z5804,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u57 Z2942 57),Z6908,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u90 Z469 90),Z4328,(R Z7699 u24 24),(R u90 Z469 90)⟩,⟨(R u32 Z1555 32),(R Z5422 u93 93),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R Z2347 u125 125),Z5870,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7058 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4612,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1779,(R Z5540 u93 93),Z1779,Z1779⟩,⟨Z2576,Z6723,Z2576,Z2576⟩,⟨Z3517,Z7209,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3775,(R Z7436 u24 24),(R u1 Z44 1)⟩,⟨Z969,(R Z4824 u93 93),Z969,Z969⟩,⟨(R u71 Z2022 71),Z5750,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2840,(R (R Z6837 u24 24) u116 116),Z2840,Z2840⟩⟩,⟨⟨(R u71 Z325 71),(R Z3994 u93 93),(R Z7594 u28 28),(R u71 Z325 71)⟩,⟨(R u90 Z1322 90),(R (R Z4973 u78 78) u93 93),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u108 Z2220 108),Z5820,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3018,Z6934,Z3018,Z3018⟩⟩,⟨⟨Z518,Z4367,(R Z7736 u28 28),Z518⟩,⟨(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),Z5463,(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64)⟩,⟨Z2431,Z6067,Z2431,Z2431⟩,⟨Z3355,(R Z7084 u24 24),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z714 7),Z4656,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1857 100),(R Z5559 u93 93),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2633,Z6752,Z2633,Z2633⟩,⟨Z3593,(R Z7250 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3822,Z7474,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1072 u86 86),Z4868,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2064,Z5768,Z2064,Z2064⟩,⟨Z2863,Z6864,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z361 71),Z4039,(R Z7630 u116 116),(R u71 Z361 71)⟩,⟨Z1369,(R Z5021 u78 78),Z1369,Z1369⟩,⟨(R u108 Z2275 108),Z5836,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 Z3056 121),Z6966,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z557,(R Z4419 u93 93),Z7784,Z557⟩,⟨(R u65 Z1700 65),Z5481,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2453,Z6367,Z2453,Z2453⟩,⟨Z3417,(R Z7128 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u71 Z751 71),Z4692,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1914,(R Z5575 u93 93),Z1914,Z1914⟩,⟨(R Z2664 u116 116),Z6770,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3632,(R Z7290 u116 116),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3691,(R Z7333 u28 28),(R u1 Z14 1)⟩,⟨(R u1 Z823 1),(R Z4741 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1951,Z5720,Z1951,Z1951⟩,⟨Z2757,(R Z6796 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3860,(R Z7525 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1163 71),Z4890,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2121 121),Z5791,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z6893,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4103 u78 78),Z7673,(R u65 Z422 65)⟩,⟨(R u90 Z1424 90),(R Z5045 u78 78),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2318 u46 46),Z5857,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3231,Z7026,Z3231,Z3231⟩⟩,⟨⟨(R u108 Z590 108),Z4572,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u100 Z1751 100),Z5503,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u121 Z2541 121),Z6579,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3470,Z7185,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3739,(R Z7409 u116 116),(R u65 Z31 65)⟩,⟨(R u90 Z910 90),Z4810,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u7 Z1993 7),Z5738,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z2789 62),(R Z6818 u24 24),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z305 7),Z3882,(R (R Z7578 u24 24) u28 28),(R u7 Z305 7)⟩,⟨(R u57 Z1250 57),(R Z4956 u78 78),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2187 u110 110) u122 122),Z5808,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u57 Z2947 57),Z6917,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u90 Z486 90),Z4342,(R Z7712 u24 24),(R u90 Z486 90)⟩,⟨Z1564,(R Z5426 u93 93),Z1564,Z1564⟩,⟨Z2404,Z5963,Z2404,Z2404⟩,⟨Z3323,Z7063,Z3323,Z3323⟩⟩,⟨⟨Z653,Z4624,Z653,Z653⟩,⟨Z1791,(R Z5545 u93 93),Z1791,Z1791⟩,⟨Z2586,Z6730,Z2586,Z2586⟩,⟨Z3524,(R Z7217 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3782,(R Z7441 u24 24),(R u65 Z64 65)⟩,⟨(R u20 Z986 20),Z4853,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2038,Z5754,Z2038,Z2038⟩,⟨Z2850,(R Z6842 u28 28),Z2850,Z2850⟩⟩,⟨⟨(R u71 Z329 71),Z4010,Z7598,(R u71 Z329 71)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R (R Z4978 u78 78) u93 93),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R u108 Z2225 108),Z5824,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u57 Z3022 57),Z6939,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z529,(R Z4392 u93 93),(R (R Z7752 u28 28) u116 116),Z529⟩,⟨(R u1 Z1663 1),Z5468,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2438,Z6183,Z2438,Z2438⟩,⟨Z3375,(R Z7096 u24 24),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z722 7),Z4666,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1871,(R Z5563 u93 93),Z1871,Z1871⟩,⟨Z2638,Z6756,Z2638,Z2638⟩,⟨Z3608,Z7257,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3826,(R Z7486 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u22 Z1083 22),Z4872,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2070,Z5772,Z2070,Z2070⟩,⟨Z2868,Z6871,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z365 71),Z4046,(R Z7635 u24 24),(R u71 Z365 71)⟩,⟨Z1375,(R Z5027 u78 78),Z1375,Z1375⟩,⟨(R u108 (R u100 Z2279 100) 108),Z5840,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨(R u121 Z3060 121),Z6976,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z574,Z4526,Z7820,Z574⟩,⟨Z1706,Z5486,Z1706,Z1706⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6427,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3427,Z7139,Z3427,Z3427⟩⟩,⟨⟨(R u32 Z770 32),Z4700,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1922,(R Z5579 u93 93),Z1922,Z1922⟩,⟨(R u20 Z2670 20),Z6776,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3642,(R Z7296 u24 24),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3708,(R (R Z7351 u24 24) u116 116),(R u1 Z18 1)⟩,⟨(R u65 Z845 65),(R Z4746 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1971 u110 110) u118 118),Z5726,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6803,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z262,Z3864,Z7533,Z262⟩,⟨(R u71 Z1171 71),Z4894,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2128 121),Z5795,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2933 57),Z6898,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4112 u78 78),(R (R Z7688 u24 24) u28 28),(R u65 Z430 65)⟩,⟨Z1461,(R Z5050 u78 78),Z1461,Z1461⟩,⟨Z2332,Z5861,Z2332,Z2332⟩,⟨(R Z3235 u64 64),(R Z7043 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z599,Z4584,Z599,Z599⟩,⟨Z1755,Z5507,Z1755,Z1755⟩,⟨(R u121 Z2548 121),(R Z6701 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3500,Z7193,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3754,Z7418,(R u1 Z36 1)⟩,⟨(R u20 Z926 20),(R Z4816 u93 93),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u71 Z2007 71),Z5742,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2826,Z6823,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z316 7),Z3886,(R Z7583 u24 24),(R u7 Z316 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z4962 u78 78),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2207,Z5812,Z2207,Z2207⟩,⟨(R u121 Z2957 121),(R Z6921 u24 24),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z499,Z4350,(R (R Z7721 u24 24) u116 116),Z499⟩,⟨Z1598,(R Z5430 u93 93),Z1598,Z1598⟩,⟨Z2415,(R Z5987 u24 24),Z2415,Z2415⟩,⟨Z3333,(R Z7071 u24 24),Z3333,Z3333⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4636,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1817,(R Z5549 u93 93),Z1817,Z1817⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z6738 u28 28),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3533,(R Z7225 u116 116),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3789,(R Z7446 u28 28),(R u65 Z68 65)⟩,⟨(R u22 Z1025 22),Z4857,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z2053 u36 36),Z5758,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2854,Z6849,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z333 71),Z4024,(R Z7603 u116 116),(R u71 Z333 71)⟩,⟨Z1353,(R Z5008 u78 78),Z1353,Z1353⟩,⟨Z2234,Z5828,Z2234,Z2234⟩,⟨(R u57 Z3032 57),Z6950,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z541,(R Z4400 u93 93),(R (R Z7757 u28 28) u116 116),Z541⟩,⟨(R u1 Z1672 1),Z5472,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2443,Z6269,Z2443,Z2443⟩,⟨Z3384,(R Z7105 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z736 71),Z4672,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1894,(R Z5567 u93 93),Z1894,Z1894⟩,⟨Z2656,Z6761,Z2656,Z2656⟩,⟨Z3614,(R Z7263 u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3830,Z7495,(R Z163 u36 36)⟩,⟨(R (R (R u22 Z1100 22) u24 24) u30 30),Z4876,(R (R (R u22 Z1100 22) u24 24) u30 30),(R (R (R u22 Z1100 22) u24 24) u30 30)⟩,⟨(R u100 Z2075 100),Z5777,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2874,(R Z6881 u116 116),Z2874,Z2874⟩⟩,⟨⟨(R u71 Z369 71),(R Z4064 u78 78),(R Z7643 u28 28),(R u71 Z369 71)⟩,⟨Z1381,(R Z5033 u78 78),Z1381,Z1381⟩,⟨(R u108 (R u100 Z2283 100) 108),Z5845,(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z6990 u24 24) u116 116),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z578,Z4540,Z7834,Z578⟩,⟨Z1732,Z5490,Z1732,Z1732⟩,⟨Z2489,(R Z6509 u24 24),Z2489,Z2489⟩,⟨Z3441,Z7146,Z3441,Z3441⟩⟩,⟨⟨(R u32 Z777 32),Z4708,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1927,(R Z5583 u93 93),Z1927,Z1927⟩,⟨Z2677,Z6781,Z2677,Z2677⟩,⟨Z3649,Z7301,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3715,(R Z7361 u28 28),(R u65 Z22 65)⟩,⟨(R u65 Z853 65),(R Z4750 u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1976 u110 110) u118 118),Z5730,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R Z2771 u125 125),(R Z6808 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z269,Z3874,(R Z7564 u116 116),Z269⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),Z4898,(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨(R (R Z2157 u44 44) u46 46),Z5799,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u57 Z2938 57),Z6903,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z444,(R Z4119 u78 78),(R (R (R Z7695 u24 24) u28 28) u116 116),Z444⟩,⟨(R Z1471 u30 30),(R Z5054 u78 78),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2342 u110 110) u125 125),Z5866,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3257,Z7053,Z3257,Z3257⟩⟩,⟨⟨Z621,Z4600,Z621,Z621⟩,⟨Z1763,(R Z5536 u93 93),Z1763,Z1763⟩,⟨Z2560,Z6716,Z2560,Z2560⟩,⟨Z3509,(R Z7200 u116 116),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3760,(R Z7424 u28 28),(R u1 Z40 1)⟩,⟨(R Z964 u84 84),(R Z4820 u93 93),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2016 71),Z5746,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2834,(R Z6830 u24 24),Z2834,Z2834⟩⟩,⟨⟨(R u71 Z320 71),(R Z3976 u78 78),(R Z7589 u28 28),(R u71 Z320 71)⟩,⟨(R u90 Z1316 90),(R (R Z4968 u78 78) u93 93),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2213 u44 44),Z5816,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6926,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z512,Z4360,(R (R Z7732 u24 24) u116 116),Z512⟩,⟨(R (R Z1603 u93 93) u96 96),Z5459,(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨Z2427,Z6041,Z2427,Z2427⟩,⟨Z3341,Z7076,Z3341,Z3341⟩⟩,⟨⟨Z705,Z4650,Z705,Z705⟩,⟨(R u108 (R u100 Z1849 100) 108),(R Z5554 u93 93),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨Z2619,(R Z6746 u116 116),Z2619,Z2619⟩,⟨Z3575,(R Z7242 u24 24),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z87,Z3806,Z7455,Z87⟩,⟨Z1041,Z4863,Z1041,Z1041⟩,⟨Z2058,Z5763,Z2058,Z2058⟩,⟨Z2858,Z6855,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z338 7),Z4030,Z7620,(R u7 Z338 7)⟩,⟨(R Z1362 u28 28),(R Z5016 u78 78),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u108 Z2271 108),Z5832,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z3046 121),(R Z6960 u24 24),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z546,(R Z4412 u93 93),(R Z7774 u116 116),Z546⟩,⟨(R u65 Z1692 65),Z5477,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2449,(R Z6309 u28 28),Z2449,Z2449⟩,⟨Z3390,(R Z7122 u24 24),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z745 71),Z4684,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1902,(R Z5571 u93 93),Z1902,Z1902⟩,⟨(R Z2660 u116 116),Z6766,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3618,Z7278,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3835,Z7503,(R Z188 u84 84)⟩,⟨(R u7 Z1141 7),Z4882,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2089 57),Z5781,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2878,Z6885,Z2878,Z2878⟩⟩,⟨⟨(R u1 Z389 1),(R Z4083 u78 78),Z7652,(R u1 Z389 1)⟩,⟨Z1387,(R Z5037 u78 78),Z1387,Z1387⟩,⟨(R u108 Z2287 108),Z5849,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z7001,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u108 Z582 108),Z4552,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R u100 Z1739 100),Z5494,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u57 Z2509 57),(R Z6533 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3447,Z7160,Z3447,Z3447⟩⟩,⟨⟨(R Z806 u78 78),Z4723,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1934,Z5709,Z1934,Z1934⟩,⟨Z2719,Z6785,Z2719,Z2719⟩,⟨Z3665,(R Z7318 u116 116),Z3665,Z3665⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41545 ok41545)
