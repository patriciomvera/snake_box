import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s16649 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9150566962934502342742) (lf 155653) (lf 155653)) (node (lf 55531042054213) (lf 936830091722391564) (lf 55531042054213) (lf 55531042054213)) (lf 17114783959) (lf 136353133035596)) (node (node (lf 14362787991) (lf 138003608223770) (lf 14362787991) (lf 14362787991)) (node (lf 6376005711) (lf 936830091722571796) (lf 6376005711) (lf 6376005711)) (lf 3408153) (lf 1144024264971190296)) (node (node (lf 11879637129) (lf 747672307484426248) (lf 11879637129) (lf 11879637129)) (node (lf 14832853197) (lf 108858631045152) (lf 14832853197) (lf 14832853197)) (lf 3277151) (lf 918833285130879028)) (node (node (lf 34638307581975) (lf 8781388844198808289288) (lf 34638307581975) (lf 34638307581975)) (node (lf 1925227) (lf 936856481612562500) (lf 1925227) (lf 1925227)) (lf 116559775957036) (lf 1026922976333267002))) (node (node (node (lf 581639) (lf 1144040757645852768) (lf 581639) (lf 581639)) (node (lf 98531217785703672605851654) (lf 6979584012) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1941725) (lf 15704342624)) (node (node (lf 10404368998033204142098) (lf 137999849963558) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 14698586323) (lf 828744798566613014) (lf 14698586323) (lf 14698586323)) (lf 3326251) (lf 7822194192156302082076)) (node (node (lf 10994736881380318601250) (lf 7305577260705321746440) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 139652943790294) (lf 7305739406784581795878) (lf 139652943790294) (lf 139652943790294)) (lf 3391859) (lf 9371999930721760002100)) (node (node (lf 66524816023607) (lf 74771757088776) (lf 66524816023607) (lf 66524816023607)) (lf 15906676941) (lf 126455917625396) (lf 9371972912422530613306))) (node (node (node (lf 9961593105864873607174) (lf 1130534357481406472) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 57729796874309) (lf 6789077440436839301140) (lf 57729796874309) (lf 57729796874309)) (lf 1040505) (lf 1026906483658555416)) (node (node (lf 4228112411) (lf 1130511270421233712) (lf 4228112411) (lf 4228112411)) (node (lf 12618104422856248672278) (lf 8191210135125922136086) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3506491) (lf 1035913683047809052)) (node (node (lf 4228259887) (lf 7674521149379438624776) (lf 4228259887) (lf 4228259887)) (node (lf 57731139018789) (lf 104460584468522) (lf 57731139018789) (lf 57731139018789)) (lf 4295163911) (lf 981884780365217846)) (node (node (lf 137451705696443) (lf 855758700957646856) (lf 137451705696443) (lf 137451705696443)) (lf 15973843120) (lf 112162668904506) (lf 1117012562409111616))) (node (node (node (lf 46732801155093) (lf 1130500273559961622) (lf 46732801155093) (lf 46732801155093)) (node (lf 12175328519692063694914) (lf 81366679289876) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 3227913) (lf 954863182198259736)) (node (node (lf 55528894341157) (lf 138001997692998) (lf 55528894341157) (lf 55528894341157)) (node (lf 16711852233) (lf 104460584468506) (lf 16711852233) (lf 16711852233)) (lf 3178833) (lf 918828887084367916)) (node (node (lf 3959873587) (lf 747672307484590088) (lf 3959873587) (lf 3959873587)) (node (lf 61029808136231) (lf 8191237178713918963774) (lf 61029808136231) (lf 61029808136231)) (lf 10469507100) (lf 9150566945342316298294)) (node (node (lf 140200551866551) (lf 936823494653067272) (lf 140200551866551) (lf 140200551866551)) (lf 9224480056518695862450) (lf 15704342592) (lf 8043744296414825070664)))) (node (node (node (node (lf 548883) (lf 9150611998930776129622) (lf 548883) (lf 548883)) (node (lf 125908377215173) (lf 91262015455244) (lf 125908377215173) (lf 125908377215173)) (lf 16712130745) (lf 119861129461846)) (node (node (lf 18143619768329) (lf 16844668960) (lf 18143619768329) (lf 18143619768329)) (node (lf 6375989319) (lf 882786895791685652) (lf 6375989319) (lf 6375989319)) (lf 3326235) (lf 117654187327512)) (node (node (lf 12416491657) (lf 891787497707765768) (lf 12416491657) (lf 12416491657)) (node (lf 14832738461) (lf 6789149506826970382372) (lf 14832738461) (lf 14832738461)) (lf 3506533) (lf 1053941275965259828)) (node (node (lf 93696104703966975552176150) (lf 7010510420318724866056) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1630361895557480490) (lf 8191291226307494019142) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 126455380754476) (lf 1144016568389730362))) (node (node (node (lf 9740205138888510980100) (lf 9150639028225121796196) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 14362935495) (lf 104457765732364) (lf 14362935495) (lf 14362935495)) (lf 2089087) (lf 136354743648356)) (node (node (lf 18143888236565) (lf 1130534359494672422) (lf 18143888236565) (lf 18143888236565)) (node (lf 1531270608053633044) (lf 82468338401302) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3375413) (lf 819740898383806492)) (node (node (lf 24741897609229) (lf 666607518621007880) (lf 24741897609229) (lf 24741897609229)) (node (lf 53332689952801) (lf 8191210143922015158310) (lf 53332689952801) (lf 53332689952801)) (lf 3539315) (lf 7822257256844736544822)) (node (node (lf 66524816023577) (lf 7305703361494888349704) (lf 66524816023577) (lf 66524816023577)) (lf 69826438324327) (lf 12214337590) (lf 963880277192015936))) (node (node (node (lf 5435957261) (lf 138000520839180) (lf 5435957261) (lf 5435957261)) (node (lf 114912455614661) (lf 7674521155976508391444) (lf 114912455614661) (lf 114912455614661)) (lf 991297) (lf 810742494416699416)) (node (node (lf 6375858207) (lf 138000521297968) (lf 6375858207) (lf 6375858207)) (node (lf 14430134423) (lf 8781541974282720559126) (lf 14430134423) (lf 14430134423)) (lf 3162439) (lf 963856088607408156)) (node (node (lf 7449468971) (lf 74768938385416) (lf 7449468971) (lf 7449468971)) (node (lf 1603338648727093284) (lf 891809488209231920) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 14227767320) (lf 1053942375476887606)) (node (node (lf 12685107373) (lf 8781505937789120135176) (lf 12685107373) (lf 12685107373)) (lf 1666396739890462770) (lf 126456320278586) (lf 128649974775872))) (node (node (node (lf 14228553877) (lf 137998776467478) (lf 14228553877) (lf 14228553877)) (node (lf 42336231399437) (lf 81368826773524) (lf 42336231399437) (lf 42336231399437)) (lf 3178765) (lf 1144016568389681176)) (node (node (lf 125906229502117) (lf 16845176906) (lf 125906229502117) (lf 125906229502117)) (node (lf 16644735176) (lf 855785088431357984) (lf 16644735176) (lf 16644735176)) (lf 3539285) (lf 1144008871808335916)) (node (node (lf 102266796671155) (lf 882780298318970888) (lf 102266796671155) (lf 102266796671155)) (node (lf 1108016365720846534) (lf 891817186803892286) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 117658213859356) (lf 1144014369366736950)) (node (node (lf 17047216310) (lf 936823496263729160) (lf 17047216310) (lf 17047216310)) (lf 2007221) (lf 116561655005256) (lf 9150566955237920948296)))) (node (node (node (node (lf 2483101701) (lf 1117012562409160794) (lf 2483101701) (lf 2483101701)) (node (lf 125358017413317) (lf 114354578210828) (lf 125358017413317) (lf 125358017413317)) (lf 2056411) (lf 136353804124246)) (node (node (lf 31338296188949) (lf 16844931104) (lf 31338296188949) (lf 31338296188949)) (node (lf 53331750395977) (lf 936830091722833940) (lf 53331750395977) (lf 53331750395977)) (lf 3227943) (lf 125351037239320)) (node (node (lf 101166211170440) (lf 5534689829625983565832) (lf 101166211170440) (lf 101166211170440)) (node (lf 69825498701911) (lf 7010555471708161441828) (lf 69825498701911) (lf 69825498701911)) (lf 3359083) (lf 9150548929844295155764)) (node (node (lf 105015642742935) (lf 7674593206973476683784) (lf 105015642742935) (lf 105015642742935)) (node (lf 137454927306978) (lf 130849266532426) (lf 137454927306978) (lf 137454927306978)) (lf 100067638165556) (lf 8043744288718243676218))) (node (node (node (lf 42333143965709) (lf 1130494775062216712) (lf 42333143965709) (lf 42333143965709)) (node (lf 15436792007) (lf 855785088431357964) (lf 15436792007) (lf 15436792007)) (lf 69826438225983) (lf 136355146301546)) (node (node (lf 12617752724) (lf 138001997414442) (lf 12617752724) (lf 12617752724)) (node (lf 14295916693) (lf 6789140491931134230550) (lf 14295916693) (lf 14295916693)) (lf 3506485) (lf 837755296893321244)) (node (node (lf 103365905588388) (lf 6124994647185017716744) (lf 103365905588388) (lf 103365905588388)) (node (lf 6913040483) (lf 91266445033510) (lf 6913040483) (lf 6913040483)) (lf 3219847) (lf 8412553067204515938358)) (node (node (lf 136351858475188) (lf 7231952413996934955016) (lf 136351858475188) (lf 136351858475188)) (lf 16040943847) (lf 12214599734) (lf 1117004865827602496))) (node (node (node (lf 3288604689) (lf 138003608223756) (lf 3288604689) (lf 3288604689)) (node (lf 114912455598217) (lf 81366679240724) (lf 114912455598217) (lf 114912455598217)) (lf 3219847) (lf 94564442800152)) (node (node (lf 53330676293661) (lf 138001460576318) (lf 53330676293661) (lf 53330676293661)) (node (lf 14430036119) (lf 104457765650458) (lf 14430036119) (lf 14430036119)) (lf 3293511) (lf 1053928081825988636)) (node (node (lf 1450033) (lf 792708304429334536) (lf 1450033) (lf 1450033)) (node (lf 1099004218327990436) (lf 7305793459875714990136) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 15435874328) (lf 9371846809433940754486)) (node (node (lf 12684992669) (lf 8191237149027105013768) (lf 12684992669) (lf 12684992669)) (lf 2023651) (lf 13422362688) (lf 1117018059967332416))) (node (node (node (lf 30238650343447) (lf 137999849668634) (lf 30238650343447) (lf 30238650343447)) (node (lf 1062970472298815684) (lf 738671705568083988) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 3244303) (lf 119852807749656)) (node (node (lf 10847144912193109417990) (lf 138003608305758) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1558297154224275530) (lf 101162049536032) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3490135) (lf 1144008871808598060)) (node (node (lf 1387139475112755220) (lf 999873890375434248) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1108016365720617126) (lf 999903577860980798) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 126454307012636) (lf 9371999931821271629878)) (node (node (lf 4362592305) (lf 81366008102924) (lf 4362592305) (lf 4362592305)) (lf 7986798679) (lf 125357748158536) (lf 9150639012831959007304)))) (node (node (node (node (lf 4630683653) (lf 9371999951612480929882) (lf 4630683653) (lf 4630683653)) (node (lf 56630687899719) (lf 108856349032460) (lf 56630687899719) (lf 56630687899719)) (lf 2056381) (lf 128657491050586)) (node (node (lf 10330428896601853558792) (lf 1130507971080994852) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1728595) (lf 82465519779862) (lf 1728595) (lf 1728595)) (lf 3195179) (lf 139646433230872)) (node (node (lf 58827831894059) (lf 666607514460258312) (lf 58827831894059) (lf 58827831894059)) (node (lf 105785658228184424664121374) (lf 855775192826593318) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3309935) (lf 1144013269855109172)) (node (node (lf 35737953558581) (lf 828737101985300488) (lf 35737953558581) (lf 35737953558581)) (lf 15906726061) (lf 112162266251316) (lf 8634058113476532584506))) (node (node (node (lf 9887652997286160605188) (lf 137997836697608) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 40136939708425) (lf 675621309711040532) (lf 40136939708425) (lf 40136939708425)) (lf 1148555360443678942) (lf 819740897712504856)) (node (node (lf 2214846491) (lf 16845176874) (lf 2214846491) (lf 2214846491)) (node (lf 9003002017000365523092) (lf 7231952421693516349462) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3522871) (lf 963856087936139292)) (node (node (lf 129754989961380) (lf 7010438362724686807048) (lf 129754989961380) (lf 129754989961380)) (node (lf 15772459235) (lf 96764002959402) (lf 15772459235) (lf 15772459235)) (lf 11543085080) (lf 900819985864589366)) (node (node (lf 1414164371814629418) (lf 8191183105831576469512) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 139654017663206) (lf 136351656640566) (lf 1144030862041055296))) (node (node (node (lf 1812127763) (lf 137998642249748) (lf 1812127763) (lf 1812127763)) (node (lf 58829979623499) (lf 936830091722440724) (lf 58829979623499) (lf 58829979623499)) (lf 3449251) (lf 98962489376792)) (node (node (lf 2617548835) (lf 1130534361105285182) (lf 2617548835) (lf 2617548835)) (node (lf 9076798001593970114710) (lf 855775192826560538) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3293515) (lf 819749694476828716)) (node (node (lf 1450157) (lf 74771756957704) (lf 1450157) (lf 1450157)) (node (lf 61029942616135) (lf 8781541992974418231352) (lf 61029942616135) (lf 61029942616135)) (lf 94568469331996) (lf 9371900852629469298742)) (node (node (lf 69823350956091) (lf 7674737322161552801800) (lf 69823350956091) (lf 69823350956091)) (lf 2056371) (lf 14630469696) (lf 1117021358502264896))) (node (node (node (lf 84023517546408279781031942) (lf 138001460477978) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 129757137707204) (lf 738671709728833556) (lf 129757137707204) (lf 129757137707204)) (lf 3162391) (lf 128649974513688)) (node (node (lf 11879637157) (lf 675614712372756488) (lf 11879637157) (lf 11879637157)) (node (lf 137453853442267) (lf 107759119400992) (lf 137453853442267) (lf 137453853442267)) (lf 3490139) (lf 7822239241346715402292)) (node (node (lf 9002857885867424759956) (lf 6493992579054663139336) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1621361843598311524) (lf 891820485338775620) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 100067101294636) (lf 954865381221597242)) (node (node (lf 5033746499) (lf 855765297221763084) (lf 5033746499) (lf 5033746499)) (lf 16712130791) (lf 119860458373196) (lf 9150548947436481200212))))) (node (node (node (node (node (lf 286725) (lf 1035945568885276758) (lf 286725) (lf 286725)) (node (lf 55531042086981) (lf 81370839941132) (lf 55531042086981) (lf 55531042086981)) (lf 17114783927) (lf 139651667968076)) (node (node (lf 18143619768341) (lf 16845176858) (lf 18143619768341) (lf 18143619768341)) (node (lf 5302214727) (lf 81370840121364) (lf 5302214727) (lf 5302214727)) (lf 3195163) (lf 1144026463994478616)) (node (node (lf 12416508041) (lf 74769609359368) (lf 12416508041) (lf 12416508041)) (node (lf 14832853149) (lf 6979928096) (lf 14832853149) (lf 14832853149)) (lf 3318163) (lf 963869282075672628)) (node (node (lf 93694038668630720082395158) (lf 747672307753074696) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 61030076604459) (lf 999906876395864132) (lf 61030076604459) (lf 61030076604459)) (lf 119858310889516) (lf 1035930175722225722))) (node (node (node (lf 1122313) (lf 1117021358502264928) (lf 1122313) (lf 1122313)) (node (lf 98531217821735768226848774) (lf 855774093314916364) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1941693) (lf 136347495694343)) (node (node (lf 10404369013426501156891) (lf 1130517866820010022) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 14698602707) (lf 855766396733489174) (lf 14698602707) (lf 14698602707)) (lf 3375405) (lf 774704904257503260)) (node (node (lf 1417261) (lf 666607516607741960) (lf 1417261) (lf 1417261)) (node (lf 17047478490) (lf 828753597881057318) (lf 17047478490) (lf 17047478490)) (lf 3424627) (lf 837769590544482358)) (node (node (lf 35737953542169) (lf 936823494652805128) (lf 35737953542169) (lf 35737953542169)) (lf 15906676909) (lf 136351522422836) (lf 8634112156672061128762))) (node (node (node (lf 1140957193) (lf 16844537868) (lf 1140957193) (lf 1140957193)) (node (lf 44535120437257) (lf 7010438369321756573716) (lf 44535120437257) (lf 44535120437257)) (lf 1040481) (lf 1035913683047514136)) (node (node (lf 6375596059) (lf 1130512369932877872) (lf 6375596059) (lf 6375596059)) (node (lf 12618104419007622332438) (lf 855766399552307222) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3522875) (lf 1053928081825726492)) (node (node (lf 7449485359) (lf 8191029983444245594120) (lf 7449485359) (lf 7449485359)) (node (lf 1603338648727339044) (lf 1071961172301299754) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 524312) (lf 100062001102902)) (node (node (lf 137451571470514) (lf 7674701293364533772296) (lf 137451571470514) (lf 137451571470514)) (lf 15973613744) (lf 119859250413626) (lf 1144034160575987776))) (node (node (node (lf 46732801187861) (lf 1130507970141470742) (lf 46732801187861) (lf 46732801187861)) (node (lf 1679437) (lf 828743699054985236) (lf 1679437) (lf 1679437)) (lf 3260681) (lf 100062001020952)) (node (node (lf 12148121765) (lf 1130534361642156102) (lf 12148121765) (lf 12148121765)) (node (lf 136353804878024) (lf 936856480001851418) (lf 136353804878024) (lf 136353804878024)) (lf 3375445) (lf 94564442964012)) (node (node (lf 12282405043) (lf 792708304429383688) (lf 12282405043) (lf 12282405043)) (node (lf 131407143526599) (lf 891817184790626366) (lf 131407143526599) (lf 131407143526599)) (lf 109961632350236) (lf 9371927874227233570870)) (node (node (lf 12819316918) (lf 999873890375778312) (lf 12819316918) (lf 12819316918)) (lf 2040053) (lf 16643981376) (lf 963880277863219272)))) (node (node (node (node (lf 548899) (lf 9371981935014948159574) (lf 548899) (lf 548899)) (node (lf 125908377247941) (lf 2818785292) (lf 125908377247941) (lf 125908377247941)) (lf 136905708437688) (lf 14362083414)) (node (node (lf 31338296188951) (lf 138000520839200) (lf 31338296188951) (lf 31338296188951)) (node (lf 7449731143) (lf 7674728321559367811092) (lf 7449731143) (lf 7449731143)) (lf 3178785) (lf 1144031961552699416)) (node (node (lf 12416589961) (lf 74771756843016) (lf 12416589961) (lf 12416589961)) (node (lf 1826911) (lf 855774093314965540) (lf 1826911) (lf 1826911)) (lf 3178857) (lf 1116991671687970868)) (node (node (lf 93696104730989123407757334) (lf 7231871349203642138632) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1126030764565946594) (lf 936857581124190278) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 128654404042796) (lf 8043681238323460374586))) (node (node (node (lf 9740205143287027277830) (lf 9371999957110039068772) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 15436677319) (lf 6979665932) (lf 15436677319) (lf 15436677319)) (lf 8523735135) (lf 128658296356966)) (node (node (lf 18143888236557) (lf 138000520839210) (lf 18143888236557) (lf 18143888236557)) (node (lf 1531270608053633044) (lf 936831191234117654) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3391797) (lf 7822239228152575868956)) (node (node (lf 26941055082509) (lf 675614712641273864) (lf 26941055082509) (lf 26941055082509)) (node (lf 6510338081) (lf 855775195645329446) (lf 6510338081) (lf 6510338081)) (lf 3252619) (lf 7896044233139708969014)) (node (node (lf 12416639157) (lf 792708306174345224) (lf 12416639157) (lf 12416639157)) (lf 69826438324303) (lf 109963377180726) (lf 109957605818432))) (node (node (node (lf 2214731785) (lf 138001460477964) (lf 2214731785) (lf 2214731785)) (node (lf 13490512069) (lf 675621314945531924) (lf 13490512069) (lf 13490512069)) (lf 794689) (lf 819749693805658136)) (node (node (lf 35736342749209) (lf 1130507972423172152) (lf 35736342749209) (lf 35736342749209)) (node (lf 14967038151) (lf 91262015504410) (lf 14967038151) (lf 14967038151)) (lf 3211591) (lf 9150548916650155622428)) (node (node (lf 4228243495) (lf 738665108095582216) (lf 4228243495) (lf 4228243495)) (node (lf 125909316706469) (lf 7305766438277950718008) (lf 125909316706469) (lf 125909316706469)) (lf 14362001432) (lf 1116992771199598646)) (node (node (lf 12685107357) (lf 7305793433487435923464) (lf 12685107357) (lf 12685107357)) (lf 2056437) (lf 128655343566906) (lf 136347495694400))) (node (node (node (lf 116560313417877) (lf 1130534358420930582) (lf 116560313417877) (lf 116560313417877)) (node (lf 44535388872717) (lf 936830091722489876) (lf 44535388872717) (lf 44535388872717)) (lf 3293453) (lf 109955995140120)) (node (node (lf 125356406571173) (lf 138004682096714) (lf 125356406571173) (lf 125356406571173)) (node (lf 1794139) (lf 882806686598234144) (lf 1794139) (lf 1794139)) (lf 3359063) (lf 918828888426643500)) (node (node (lf 1387139475112869924) (lf 891787497707929608) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1108016365720846502) (lf 8781541996272953114686) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 119857237147676) (lf 9150611981338590085174)) (node (node (lf 139650796044470) (lf 999873891047030792) (lf 139650796044470) (lf 139650796044470)) (lf 2023543) (lf 117661166649416) (lf 9371927884122838220872)))) (node (node (node (node (lf 4630585349) (lf 1144034160576036954) (lf 4630585349) (lf 4630585349)) (node (lf 125358554284229) (lf 6979534860) (lf 125358554284229) (lf 125358554284229)) (lf 2056379) (lf 139652339056726)) (node (node (lf 31337759285257) (lf 138003608223776) (lf 31337759285257) (lf 31337759285257)) (node (lf 12396644407632502259728) (lf 81370840383508) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3260711) (lf 126450683084824)) (node (node (lf 101166882275464) (lf 666607513386516488) (lf 101166882275464) (lf 101166882275464)) (node (lf 52232909938767) (lf 792723699337134116) (lf 52232909938767) (lf 52232909938767)) (lf 3441003) (lf 9150566944242804670516)) (node (node (lf 9076653869361651925158) (lf 8191102041038283653128) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1941739) (lf 999913473465630800) (lf 1941739) (lf 1941739)) (lf 102266661453876) (lf 9371909862027747311674))) (node (node (node (lf 42334217707533) (lf 137997836435464) (lf 42334217707533) (lf 42334217707533)) (node (lf 1646665) (lf 891813885987192844) (lf 1646665) (lf 1646665)) (lf 140204310388959) (lf 139653681234026)) (node (node (lf 14765236372) (lf 16844931114) (lf 14765236372) (lf 14765236372)) (node (lf 117112149942421) (lf 7305658333195195957270) (lf 117112149942421) (lf 117112149942421)) (lf 3522869) (lf 8043618171436002656284)) (node (node (lf 1062952877965025444) (lf 675614713715015688) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 7181475939) (lf 1071947978161864742) (lf 7181475939) (lf 7181475939)) (lf 3416479) (lf 8633913996089433210934)) (node (node (lf 1531963) (lf 7305739390291907379208) (lf 1531963) (lf 1531963)) (lf 17114718443) (lf 125356540198966) (lf 1144026463994478656))) (node (node (node (lf 5436088337) (lf 16845176844) (lf 5436088337) (lf 5436088337)) (node (lf 13490495625) (lf 855765297221812244) (lf 13490495625) (lf 13490495625)) (lf 3252619) (lf 1144008871808172056)) (node (node (lf 53330676293657) (lf 1130517868430622782) (lf 53330676293657) (lf 53330676293657)) (node (lf 16577650839) (lf 108856349032474) (lf 16577650839) (lf 16577650839)) (lf 3342663) (lf 1116978477548699676)) (node (node (lf 35737416622125) (lf 855758700152045576) (lf 35737416622125) (lf 35737416622125)) (node (lf 1099008066820014244) (lf 882806689014251576) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 15704342552) (lf 7896125297933001785398)) (node (node (lf 851282596235411612) (lf 882780300735184904) (lf 851282596235411612) (lf 851282596235411612)) (lf 2023635) (lf 13690830912) (lf 1144039658134208576))) (node (node (node (lf 47832447000599) (lf 16844668954) (lf 47832447000599) (lf 47832447000599)) (node (lf 120960239378628) (lf 6493992585651732906004) (lf 120960239378628) (lf 120960239378628)) (lf 3260687) (lf 6442975256)) (node (node (lf 88859811120685952352403462) (lf 1130534363252768862) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1558297154224275482) (lf 999903577189629984) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3359067) (lf 9371999926323713490988)) (node (node (lf 99517816152213) (lf 74773770272776) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076870067985174806694) (lf 8781650082664010203198) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 136349911810076) (lf 9372062982216054931510)) (node (node (lf 35737953509409) (lf 738671705165299724) (lf 35737953509409) (lf 35737953509409)) (lf 7986798647) (lf 126457259802696) (lf 9150548943038434689100)))) (node (node (node (node (lf 73735) (lf 1117018059967332448) (lf 73735) (lf 73735)) (node (lf 56630687883331) (lf 4966318092) (lf 56630687883331) (lf 56630687883331)) (lf 2007277) (lf 136354072559706)) (node (node (lf 50031738724379) (lf 137999849701414) (lf 50031738724379) (lf 50031738724379)) (node (lf 5839167571) (lf 855766396733440022) (lf 5839167571) (lf 5839167571)) (lf 3244331) (lf 1144040757645852696)) (node (node (lf 58827831861283) (lf 6789068426640514777096) (lf 58827831861283) (lf 58827831861283)) (node (lf 105785658223678075989245982) (lf 891803990382428198) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3342703) (lf 8634103146174271488052)) (node (node (lf 31339772813337) (lf 855758700152176648) (lf 31339772813337) (lf 31339772813337)) (lf 1941733) (lf 116560312827956) (lf 9371927876426256826426))) (node (node (node (lf 9887797112474236461060) (lf 1130517864806744072) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 57729796874311) (lf 675621310113693716) (lf 57729796874311) (lf 57729796874311)) (lf 1148555360443678910) (lf 85766202163224)) (node (node (lf 2214846487) (lf 138004682096682) (lf 2214846487) (lf 2214846487)) (node (lf 1761367) (lf 7305739397988488773654) (lf 1761367) (lf 1761367)) (lf 3359035) (lf 981870486714056732)) (node (node (lf 1062952877965025444) (lf 7231799291609604079624) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 15772475619) (lf 891813885987192874) (lf 15772475619) (lf 15772475619)) (lf 12080021528) (lf 918834384642506806)) (node (node (lf 1414164371814629402) (lf 828737105206640648) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 16040960177) (lf 139650191573046) (lf 117654187327552))) (node (node (node (lf 1220629) (lf 137998775828502) (lf 1220629) (lf 1220629)) (node (lf 58829979639883) (lf 81370839990292) (lf 58829979639883) (lf 58829979639883)) (lf 3514795) (lf 837769590141796376)) (node (node (lf 2885984291) (lf 138001997447238) (lf 2885984291) (lf 2885984291)) (node (lf 14430150857) (lf 828759092217905178) (lf 14430150857) (lf 14430150857)) (lf 3342667) (lf 819749696624312364)) (node (node (lf 1466419) (lf 936823494652674056) (lf 1466419) (lf 1466419)) (node (lf 61029942616103) (lf 936849884542795832) (lf 61029942616103) (lf 61029942616103)) (lf 98966515908636) (lf 9150548930943806783542)) (node (node (lf 69823350956087) (lf 8191246156226359771144) (lf 69823350956087) (lf 69823350956087)) (lf 1859795) (lf 6442975239) (lf 1144042956669141056))) (node (node (node (lf 1491095) (lf 138001997414426) (lf 1491095) (lf 1491095)) (node (lf 1062970472298815684) (lf 747678904822841364) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 3227927) (lf 136347495432216)) (node (node (lf 12416508069) (lf 74768535617544) (lf 12416508069) (lf 12416508069)) (node (lf 137453719216338) (lf 108856617779232) (lf 137453719216338) (lf 137453719216338)) (lf 3539291) (lf 7896026217641687826484)) (node (node (lf 9002839869819446395028) (lf 7305649318299359805448) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1621353597059760200) (lf 936856480001900612) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 102266124582956) (lf 963872580610555962)) (node (node (lf 1613893) (lf 882786895388639244) (lf 1613893) (lf 1613893)) (lf 16712130775) (lf 13690994764) (lf 9150566961834990714964))))) (node (node (node (node (node (lf 548869) (lf 1117010363385905238) (lf 548869) (lf 548869)) (node (lf 117111747322053) (lf 82465117093900) (lf 117111747322053) (lf 117111747322053)) (lf 16577781943) (lf 14227865684)) (node (node (lf 13745439023113) (lf 138004682096666) (lf 13745439023113) (lf 13745439023113)) (node (lf 6375989323) (lf 7305739396888977145876) (lf 6375989323) (lf 6375989323)) (lf 3244315) (lf 1144030862041055256)) (node (node (lf 12416589989) (lf 792708304429219848) (lf 12416589989) (lf 12416589989)) (node (lf 14832804045) (lf 114356189265952) (lf 14832804045) (lf 14832804045)) (lf 3514795) (lf 981883680853590068)) (node (node (lf 93696104730989123407855654) (lf 6494001586253917896712) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1630363545429098570) (lf 108858631077958) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 11543511084) (lf 1053944574500143162))) (node (node (node (lf 9739988966106397196292) (lf 1144042956669141088) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 98531217821735768159698950) (lf 90164919828492) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1810621) (lf 16643981408)) (node (node (lf 10404369013426501148690) (lf 1130525563401519142) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 186922681647172) (lf 882787994900365334) (lf 186922681647172) (lf 186922681647172)) (lf 3457325) (lf 6715425576528734748700)) (node (node (lf 26941055131685) (lf 7674512142180183867400) (lf 26941055131685) (lf 26941055131685)) (node (lf 17047478486) (lf 8781478932684030279718) (lf 17047478486) (lf 17047478486)) (lf 3473779) (lf 7379535399074901999670)) (node (node (lf 66524816023605) (lf 999873890375516168) (lf 66524816023605) (lf 66524816023605)) (lf 15906480301) (lf 139650057355316) (lf 9371999934020294885434))) (node (node (node (lf 2214731789) (lf 16844587020) (lf 2214731789) (lf 2214731789)) (node (lf 57729259970569) (lf 7305586274501646270484) (lf 57729259970569) (lf 57729259970569)) (lf 1040449) (lf 1053928081825431576)) (node (node (lf 4228112407) (lf 138000521052208) (lf 4228112407) (lf 4228112407)) (node (lf 14967038163) (lf 8191246163922941165590) (lf 14967038163) (lf 14967038163)) (lf 3350935) (lf 1116978477548437532)) (node (node (lf 3154468903) (lf 675614717875765256) (lf 3154468903) (lf 3154468903)) (node (lf 13134550210374361710628) (lf 1071965570347876394) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 13422362648) (lf 1026920777310011446)) (node (node (lf 137451705688242) (lf 8191210127429340741640) (lf 137451705688242) (lf 137451705688242)) (lf 15839396016) (lf 12483035194) (lf 125351037239360))) (node (node (node (lf 12080873621) (lf 137998776221718) (lf 12080873621) (lf 12080873621)) (node (lf 44535388921925) (lf 855765297221861396) (lf 44535388921925) (lf 44535388921925)) (lf 3293449) (lf 1144014369366392856)) (node (node (lf 15369347237) (lf 138002668585034) (lf 15369347237) (lf 15369347237)) (node (lf 14363033800) (lf 107759119400986) (lf 14363033800) (lf 14363033800)) (lf 3473749) (lf 1053936877918748716)) (node (node (lf 12550840499) (lf 828737101985218568) (lf 12550840499) (lf 12550840499)) (node (lf 131407143526567) (lf 7674737351848366751806) (lf 131407143526567) (lf 131407143526567)) (lf 112160655638556) (lf 1053942375477149750)) (node (node (lf 139650796044470) (lf 74773770616840) (lf 139650796044470) (lf 139650796044470)) (lf 2007269) (lf 17046683712) (lf 9371909869724328706120)))) (node (node (node (node (lf 9518817198302440767492) (lf 9150639020528540401750) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1026937276964864197) (lf 104457765601292) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 2089211) (lf 125358687682646)) (node (node (lf 31337759301641) (lf 138001460477984) (lf 31337759301641) (lf 31337759301641)) (node (lf 7449862223) (lf 882786897804951572) (lf 7449862223) (lf 7449862223)) (lf 3162407) (lf 119853210615832)) (node (node (lf 101166882275492) (lf 999873890375270408) (lf 101166882275492) (lf 101166882275492)) (node (lf 53332690034775) (lf 90164919877668) (lf 53332690034775) (lf 53332690034775)) (lf 3228009) (lf 1144013269854847028)) (node (node (lf 105015777091751) (lf 7305658325498614562824) (lf 105015777091751) (lf 105015777091751)) (node (lf 137454927315179) (lf 999907975907491910) (lf 137454927315179) (lf 137454927315179)) (lf 136350985551916) (lf 9371846811632964010042))) (node (node (node (lf 1638537) (lf 137997836304392) (lf 1638537) (lf 1638537)) (node (lf 126458200129735) (lf 855780690384781324) (lf 126458200129735) (lf 126458200129735)) (lf 8523735103) (lf 136354877866086)) (node (node (lf 15944730714125) (lf 138001460477994) (lf 15944730714125) (lf 15944730714125)) (node (lf 186922681532436) (lf 999881586956828694) (lf 186922681532436) (lf 186922681532436)) (lf 3424565) (lf 7896026204447548293148)) (node (node (lf 1351106279510458404) (lf 675614713043927048) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6510223393) (lf 891803990651093030) (lf 6510223393) (lf 6510223393)) (lf 3449251) (lf 8043618185729653817398)) (node (node (lf 16711622839) (lf 8781442887394336833544) (lf 16711622839) (lf 16711622839)) (lf 13503516619794991923246) (lf 112162400469046) (lf 1144024264971190336))) (node (node (node (lf 3288473609) (lf 16844931084) (lf 3288473609) (lf 3288473609)) (node (lf 14027399367) (lf 81366008152084) (lf 14027399367) (lf 14027399367)) (lf 3187075) (lf 94562295316504)) (node (node (lf 35736342732825) (lf 1130511271360757822) (lf 35736342732825) (lf 35736342732825)) (node (lf 14967038103) (lf 2818834458) (lf 14967038103) (lf 14967038103)) (lf 3227975) (lf 1026906483659112476)) (node (node (lf 7449468967) (lf 747672307484540936) (lf 7449468967) (lf 7449468967)) (node (lf 1099008066820260036) (lf 8191210153817619808312) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 14630469656) (lf 1144014369366474806)) (node (node (lf 12685058221) (lf 882780298721918984) (lf 12685058221) (lf 12685058221)) (lf 2007219) (lf 136351925076026) (lf 139646433230912))) (node (node (node (lf 116560313417877) (lf 16844587034) (lf 116560313417877) (lf 116560313417877)) (node (lf 1495239061920104516) (lf 999880487445200916) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 3162383) (lf 116553870213144)) (node (node (lf 10846928735012479320070) (lf 1130525566220091472) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 52232909840411) (lf 891813885987192864) (lf 52232909840411) (lf 52232909840411)) (lf 3408215) (lf 9150548925446248644652)) (node (node (lf 1387139475112869908) (lf 74771757006856) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1071983720075411622) (lf 104460584566846) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 10469769244) (lf 9371972910223507357750)) (node (node (lf 35738356228145) (lf 675621309442588684) (lf 35738356228145) (lf 35738356228145)) (lf 8523800663) (lf 119860189937736) (lf 1117002666804510792)))) (node (node (node (node (lf 1409392645) (lf 8634112174264247173210) (lf 1409392645) (lf 1409392645)) (node (lf 125358554316997) (lf 2818834444) (lf 125358554316997) (lf 125358554316997)) (lf 2056429) (lf 14630518874)) (node (node (lf 31338296188937) (lf 138004682096672) (lf 31338296188937) (lf 31338296188937)) (node (lf 14027432137) (lf 999880488116797460) (lf 14027432137) (lf 14027432137)) (lf 3309863) (lf 128649974775832)) (node (node (lf 32438747504683) (lf 666607513789169672) (lf 32438747504683) (lf 32438747504683)) (node (lf 69825364451415) (lf 792723701350400036) (lf 69825364451415) (lf 69825364451415)) (lf 3457387) (lf 1053941275965521972)) (node (node (lf 9076653868811560468630) (lf 8781397851398063046664) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15906726117) (lf 12080119860) (lf 981886979791339578))) (node (node (node (lf 42333143932933) (lf 1130507969201946632) (lf 42333143932933) (lf 42333143932933)) (node (lf 44535120453701) (lf 999903577189629964) (lf 44535120453701) (lf 44535120453701)) (lf 140204310388927) (lf 139654620758136)) (node (node (lf 14765490333) (lf 138002668585002) (lf 14765490333) (lf 14765490333)) (node (lf 14832804037) (lf 855766396733571094) (lf 14832804037) (lf 14832804037)) (lf 3359031) (lf 9371783744745506291740)) (node (node (lf 129754184655012) (lf 6493929528659879837704) (lf 129754184655012) (lf 129754184655012)) (node (lf 7181492323) (lf 999890383721447462) (lf 7181492323) (lf 7181492323)) (lf 3383707) (lf 9150422830154240180278)) (node (node (lf 34638576050203) (lf 828737103193374728) (lf 34638576050203) (lf 34638576050203)) (lf 17114718439) (lf 126456051843126) (lf 116554675683392))) (node (node (node (lf 1543675923) (lf 1130500273425743892) (lf 1543675923) (lf 1543675923)) (node (lf 14027399305) (lf 891794094777647124) (lf 14027399305) (lf 14027399305)) (lf 3318163) (lf 819754091852234776)) (node (node (lf 53330676293649) (lf 1130525565012131902) (lf 53330676293649) (lf 53330676293649)) (node (lf 122609976631447) (lf 114354578259994) (lf 122609976631447) (lf 122609976631447)) (lf 3195211) (lf 1144000075715575836)) (node (node (lf 1369121227842879504) (lf 882780298318921736) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1892455) (lf 7674737348549831868472) (lf 1892455) (lf 1892455)) (lf 16643981336) (lf 9150503894947532996662)) (node (node (lf 1564735) (lf 8781532959386884407304) (lf 1564735) (lf 1564735)) (lf 2023603) (lf 14227767360) (lf 1117019159478976576))) (node (node (node (lf 84022336846697872777953286) (lf 138000520839194) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 129756332400836) (lf 738671707715567636) (lf 129756332400836) (lf 129756332400836)) (lf 3293455) (lf 125351036977176)) (node (node (lf 15503646887) (lf 138004682096744) (lf 15503646887) (lf 15503646887)) (node (lf 1558295504352788506) (lf 104460584468512) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3440987) (lf 819754092523339828)) (node (node (lf 101716973625493) (lf 6125057697579801018376) (lf 101716973625493) (lf 101716973625493)) (node (lf 66527500755045) (lf 1071961172301643838) (lf 66527500755045) (lf 66527500755045)) (lf 139648446742556) (lf 900822184887844922)) (node (node (lf 4362477601) (lf 747678904554258444) (lf 4362477601) (lf 4362477601)) (lf 7986667575) (lf 136352864600136) (lf 1117004865827766348)))) (node (node (node (node (lf 188423) (lf 1144039658134208608) (lf 188423) (lf 188423)) (node (lf 56630687948871) (lf 114354578259980) (lf 56630687948871) (lf 56630687948871)) (lf 2007261) (lf 139652607492186)) (node (node (lf 50031738740763) (lf 1130500274633703462) (lf 50031738740763) (lf 50031738740763)) (node (lf 6107603027) (lf 999881586956779542) (lf 6107603027) (lf 6107603027)) (lf 3260715) (lf 6641602571436743295004)) (node (node (lf 10994520702001000833058) (lf 7010429355525432049672) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 140202699612375) (lf 1071947978161602598) (lf 140202699612375) (lf 140202699612375)) (lf 3482023) (lf 8634112153373526245428)) (node (node (lf 66524279136309) (lf 882780298319052808) (lf 66524279136309) (lf 66524279136309)) (lf 1941709) (lf 117659824472116) (lf 1116994970223116346))) (node (node (node (lf 385031) (lf 1130525561388253192) (lf 385031) (lf 385031)) (node (lf 44535120453641) (lf 6051207677487115059220) (lf 44535120453641) (lf 44535120453641)) (lf 1148555360443547838) (lf 963856087935844376)) (node (node (lf 4228128799) (lf 1130504673351368752) (lf 4228128799) (lf 4228128799)) (node (lf 52232641372183) (lf 8191183113528157863958) (lf 52232641372183) (lf 52232641372183)) (lf 3391803) (lf 85768349941788)) (node (node (lf 3288719403) (lf 7305586267904576503816) (lf 3288719403) (lf 3288719403)) (node (lf 128658297356515) (lf 891817184522125354) (lf 128658297356515) (lf 128658297356515)) (lf 12214255640) (lf 954863182198341686)) (node (node (lf 1414162721943142426) (lf 8781478916191355863048) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 16040730801) (lf 12482773050) (lf 1117010363385823296))) (node (node (node (lf 29139004497941) (lf 137998775877654) (lf 29139004497941) (lf 29139004497941)) (node (lf 58829979607107) (lf 738671705165398036) (lf 58829979607107) (lf 58829979607107)) (lf 3547567) (lf 100059853537304)) (node (node (lf 2886000675) (lf 1130517868967493702) (lf 2886000675) (lf 2886000675)) (node (lf 16711868629) (lf 891817184522125338) (lf 16711868629) (lf 16711868629)) (lf 3375437) (lf 837764092986343468)) (node (node (lf 3691421747) (lf 999873890375385096) (lf 3691421747) (lf 3691421747)) (node (lf 57731273252903) (lf 999900279326097464) (lf 57731273252903) (lf 57731273252903)) (lf 100066027552796) (lf 9371909859828724056118)) (node (node (lf 69823216705591) (lf 891787499989942280) (lf 69823216705591) (lf 69823216705591)) (lf 1859763) (lf 786496) (lf 1144050653250650176))) (node (node (node (lf 1753239) (lf 16844931098) (lf 1753239) (lf 1753239)) (node (lf 5436465227) (lf 6494001592850987663380) (lf 5436465227) (lf 5436465227)) (lf 3277079) (lf 139646432968728)) (node (node (lf 11208532105) (lf 74768938270728) (lf 11208532105) (lf 11208532105)) (node (lf 137453853434066) (lf 936857579513495584) (lf 137453853434066) (lf 137453853434066)) (lf 3211615) (lf 8043600170231632674868)) (node (node (lf 1499191) (lf 738665110645800968) (lf 1499191) (lf 1499191)) (node (lf 1621361843598311496) (lf 107759119450180) (lf 1621361843598311496) (lf 1621361843598311496)) (lf 11543248940) (lf 981886979388473402)) (node (node (lf 46734412161093) (lf 891794094777597964) (lf 46734412161093) (lf 46734412161093)) (lf 16712130743) (lf 125358016593996) (lf 1117009263874277460))))) (node (node (node (node (node (lf 286739) (lf 1144031961552781398) (lf 286739) (lf 286739)) (node (lf 125907840344261) (lf 82465519747084) (lf 125907840344261) (lf 125907840344261)) (lf 2039929) (lf 136353669906516)) (node (node (lf 31337759301653) (lf 137999849668640) (lf 31337759301653) (lf 31337759301653)) (node (lf 7449731147) (lf 828743702276407316) (lf 7449731147) (lf 7449731147)) (lf 3277083) (lf 981902372551442456)) (node (node (lf 11879620745) (lf 855758700151930888) (lf 11879620745) (lf 11879620745)) (node (lf 14832803997) (lf 122052770775072) (lf 14832803997) (lf 14832803997)) (lf 3457381) (lf 98962489475124)) (node (node (lf 93696104730989123407855638) (lf 6789149491433807593480) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1630363545429098538) (lf 1071965570347909190) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 125355869110316) (lf 1116994970222854202))) (node (node (node (lf 79791760533807327459983364) (lf 1144050653250650208) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127008023060679) (lf 90166933094412) (lf 127008023060679) (lf 127008023060679)) (lf 1126034063100707004) (lf 126459138850916)) (node (node (lf 1286173) (lf 137999850209318) (lf 1286173) (lf 1286173)) (node (lf 186922681647124) (lf 891795194289324054) (lf 186922681647124) (lf 186922681647124)) (lf 3178801) (lf 6863008536317934354460)) (node (node (lf 26941055131661) (lf 8191020976244990836744) (lf 26941055131661) (lf 26941055131661)) (node (lf 139652943790294) (lf 7305766428382346068006) (lf 139652943790294) (lf 139652943790294)) (lf 3506547) (lf 7527109351664846848054)) (node (node (lf 66524279119897) (lf 1071931485487185928) (lf 66524279119897) (lf 66524279119897)) (lf 1957999) (lf 102266795671606) (lf 9372062984415078187066))) (node (node (node (lf 3288473613) (lf 16844668940) (lf 3288473613) (lf 3288473613)) (node (lf 57729796874249) (lf 675621312932266004) (lf 57729796874249) (lf 57729796874249)) (lf 991329) (lf 1144000075715018776)) (node (node (lf 6375596055) (lf 1130525564072607792) (lf 6375596055) (lf 6375596055)) (node (lf 14430134471) (lf 891795196571336726) (lf 14430134471) (lf 14430134471)) (lf 3547567) (lf 1144000075715313692)) (node (node (lf 4228243499) (lf 8781325793804024987656) (lf 4228243499) (lf 4228243499)) (node (lf 1603336999258325028) (lf 7305739412282139934768) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 13690830872) (lf 1035927976698970166)) (node (node (lf 12685107381) (lf 855758702970912776) (lf 12685107381) (lf 12685107381)) (lf 974899) (lf 125356808634426) (lf 126450683084864))) (node (node (node (lf 14228357269) (lf 1130525562327777302) (lf 14228357269) (lf 14228357269)) (node (lf 44535388921869) (lf 891794094777696276) (lf 44535388921869) (lf 44535388921869)) (lf 3326217) (lf 102258876825624)) (node (node (lf 15369412773) (lf 138003608223818) (lf 15369412773) (lf 15369412773)) (node (lf 16644751560) (lf 114356189265946) (lf 16644751560) (lf 16644751560)) (lf 3490133) (lf 1116987273641459756)) (node (node (lf 12550856883) (lf 855758700152094728) (lf 12550856883) (lf 12550856883)) (node (lf 131407143297191) (lf 8191246185913173721150) (lf 131407143297191) (lf 131407143297191)) (lf 116558702215196) (lf 1116992771199860790)) (node (node (lf 17047216314) (lf 8191291192222633558024) (lf 17047216314) (lf 17047216314)) (lf 2007253) (lf 112163608428616) (lf 981894676372734024)))) (node (node (node (node (lf 872488965) (lf 1035947767908532314) (lf 872488965) (lf 872488965)) (node (lf 116561924391109) (lf 108856348983308) (lf 116561924391109) (lf 116561924391109)) (lf 2056427) (lf 126458199326806)) (node (node (lf 18143619751945) (lf 138001997414432) (lf 18143619751945) (lf 18143619751945)) (node (lf 1712209) (lf 891794097059708948) (lf 1712209) (lf 1712209)) (lf 3211559) (lf 1144034160575987736)) (node (node (lf 96768164659336) (lf 1071931485486940168) (lf 96768164659336) (lf 96768164659336)) (node (lf 69825498701915) (lf 90166933143588) (lf 69825498701915) (lf 69825498701915)) (lf 3342697) (lf 9150503893848021368884)) (node (node (lf 105015777091735) (lf 747672309900558344) (lf 105015777091735) (lf 105015777091735)) (node (lf 137454793089250) (lf 114356189265994) (lf 137454793089250) (lf 137454793089250)) (lf 139649520484396) (lf 9371900854828492554298))) (node (node (node (lf 24740957921293) (lf 137997836353544) (lf 24740957921293) (lf 24740957921293)) (node (lf 126458200129735) (lf 96764002959372) (lf 126458200129735) (lf 126458200129735)) (lf 8523604031) (lf 139653412798566)) (node (node (lf 18143888187405) (lf 138001863180330) (lf 18143888187405) (lf 18143888187405)) (node (lf 14295916741) (lf 82470351667222) (lf 14295916741) (lf 14295916741)) (lf 3473717) (lf 9371765730346996776988)) (node (node (lf 1351104630041640972) (lf 6051207670890045292552) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1859683) (lf 8191246172719034187814) (lf 1859683) (lf 1859683)) (lf 3187075) (lf 837769592691966006)) (node (node (lf 16711622837) (lf 7010591485112017682440) (lf 16711622837) (lf 16711622837)) (lf 13503584176538181550126) (lf 119858981978166) (lf 112156629106752))) (node (node (node (lf 5435957257) (lf 138002668584972) (lf 5435957257) (lf 5435957257)) (node (lf 14027399365) (lf 747678904554307604) (lf 14027399365) (lf 14027399365)) (lf 3195139) (lf 954857684640038936)) (node (node (lf 53328528777241) (lf 1130512370872401982) (lf 53328528777241) (lf 53328528777241)) (node (lf 16577650887) (lf 101158828113946) (lf 16577650887) (lf 16577650887)) (lf 3260743) (lf 1035913683048071196)) (node (node (lf 7449600047) (lf 74769609474056) (lf 7449600047) (lf 7449600047)) (node (lf 1099008066820260004) (lf 855785091249979448) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 786456) (lf 900819987475267638)) (node (node (lf 12685058205) (lf 7674728314962298044424) (lf 12685058205) (lf 12685058205)) (lf 2056439) (lf 139650460008506) (lf 1053967664244621376))) (node (node (node (lf 30238247673875) (lf 137999715434522) (lf 30238247673875) (lf 30238247673875)) (node (lf 121510062301381) (lf 81370840039444) (lf 121510062301381) (lf 121510062301381)) (lf 3211535) (lf 117653516058648)) (node (node (lf 10847144907794593103878) (lf 138002668781648) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 50033349713947) (lf 999900278654697504) (lf 50033349713947) (lf 50033349713947)) (lf 3424599) (lf 1116987273641721900)) (node (node (lf 1387137825643986964) (lf 936823494652723208) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1108012517094375590) (lf 936853183077679166) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 125354795368476) (lf 9150639002936354357302)) (node (node (lf 35738356162593) (lf 81365605449740) (lf 35738356162593) (lf 35738356162593)) (lf 8523800631) (lf 13422559304) (lf 1144024264971386952)))) (node (node (node (node (lf 2483134469) (lf 9371981937213971415130) (lf 2483134469) (lf 2483134469)) (node (lf 1630279) (lf 104457765650444) (lf 1630279) (lf 1630279)) (lf 2056413) (lf 126458467762266)) (node (node (lf 10330428900450345598996) (lf 137999715483684) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 14027423944) (lf 1071938082557460500) (lf 14027423944) (lf 14027423944)) (lf 3326247) (lf 136347495694360)) (node (node (lf 58827831877675) (lf 6124985639985762959368) (lf 58827831877675) (lf 58827831877675)) (node (lf 69825364418639) (lf 7305739405685070168100) (lf 69825364418639) (lf 69825364418639)) (lf 3285391) (lf 1116991671688233012)) (node (node (lf 1515577) (lf 792708304429465608) (lf 1515577) (lf 1515577)) (lf 15906726093) (lf 109963242962996) (lf 8486484160886587736122))) (node (node (node (lf 42334217805837) (lf 1130512367248523272) (lf 42334217805837) (lf 42334217805837)) (node (lf 57729259987013) (lf 6979928076) (lf 57729259987013) (lf 57729259987013)) (lf 140203773386943) (lf 774704900767711256)) (node (node (lf 120958896808084) (lf 138003608223786) (lf 120958896808084) (lf 120958896808084)) (node (lf 14295802005) (lf 7010591492808599076886) (lf 14295802005) (lf 14295802005)) (lf 3408183) (lf 954848888547180572)) (node (node (lf 129754989985965) (lf 6789077433839769534472) (lf 129754989985965) (lf 129754989985965)) (node (lf 15504023779) (lf 855780690384781354) (lf 15504023779) (lf 15504023779)) (lf 10469212184) (lf 9371783759039157452854)) (node (node (lf 32439015923739) (lf 7674674271766769500168) (lf 32439015923739) (lf 32439015923739)) (lf 140203773485287) (lf 128655075131446) (lf 1117009263874179136))) (node (node (node (lf 1812111379) (lf 134700107366420) (lf 1812111379) (lf 1812111379)) (node (lf 936859236700815496) (lf 81368826724372) (lf 936859236700815496) (lf 936859236700815496)) (lf 3326211) (lf 98960341893144)) (node (node (lf 87046200935750735069642768) (lf 138001460822078) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 122609976533143) (lf 6979584026) (lf 122609976533143) (lf 122609976533143)) (lf 3260747) (lf 7822230229749414133804)) (node (node (lf 1369129474381430800) (lf 891787497707880456) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 57731273482311) (lf 891813888269008952) (lf 57731273482311) (lf 57731273482311)) (lf 17046683672) (lf 9150539923744552026166)) (node (node (lf 35738356244535) (lf 891787497976676360) (lf 35738356244535) (lf 35738356244535)) (lf 2056419) (lf 14362001472) (lf 1144040757645852736))) (node (node (node (lf 84023517438318590189256710) (lf 138001057775642) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 129757137731789) (lf 7674584206371291693076) (lf 129757137731789) (lf 129757137731789)) (lf 3326223) (lf 126450682822680)) (node (node (lf 15436529831) (lf 666607512983797768) (lf 15436529831) (lf 15436529831)) (node (lf 1126021967399051474) (lf 891820483057057824) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3473755) (lf 7527091336166825705524)) (node (node (lf 9002857885867424759972) (lf 738665108498317320) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 57731273498697) (lf 7674737355146901635140) (lf 57731273498697) (lf 57731273498697)) (lf 98967589650476) (lf 918836583665762362)) (node (node (lf 4765294659) (lf 81366679191564) (lf 4765294659) (lf 4765294659)) (lf 17114800375) (lf 117661435084876) (lf 1144026463994642508)))) (node (node (node (node (lf 319495) (lf 1117019159478976608) (lf 319495) (lf 319495)) (node (lf 98530627489893313900199942) (lf 122052099178508) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 2007229) (lf 15435874400)) (node (node (lf 10404224882845128286226) (lf 1130507971215212582) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 6107619411) (lf 747680004065984534) (lf 6107619411) (lf 6107619411)) (lf 3309867) (lf 774704902110019612)) (node (node (lf 10994736874783114616866) (lf 7231790284410349322248) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 14967062742) (lf 7010591501604692099110) (lf 14967062742) (lf 14967062742)) (lf 3359091) (lf 9150639001836842729524)) (node (node (lf 35737953558553) (lf 891787497708011528) (lf 35737953558553) (lf 35737953558553)) (lf 1941677) (lf 12080382004) (lf 1144016568389992506))) (node (node (node (lf 647215) (lf 137997836943368) (lf 647215) (lf 647215)) (node (lf 57729259986953) (lf 675621310784782356) (lf 57729259986953) (lf 57729259986953)) (lf 1148555359906676926) (lf 85768349646872)) (node (node (lf 2080595991) (lf 1130507971886301232) (lf 2080595991) (lf 2080595991)) (node (lf 12618104422856248672326) (lf 828744801788035094) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3440955) (lf 1026906483658850332)) (node (node (lf 3288719399) (lf 675614715862499336) (lf 3288719399) (lf 3288719399)) (node (lf 1876069) (lf 104458571202602) (lf 1876069) (lf 1876069)) (lf 12482723864) (lf 963870381587300406)) (node (node (lf 1126004373065261234) (lf 7305766411889671651336) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 15973843152) (lf 109963645616186) (lf 1144031961552699456))) (node (node (node (lf 46731190542357) (lf 137998775959574) (lf 46731190542357) (lf 46731190542357)) (node (lf 12175256455500821782594) (lf 747678904554356756) (lf 12175256455500821782594) (lf 12175256455500821782594)) (lf 3178761) (lf 918834384642424856)) (node (node (lf 1351717) (lf 1130525565549002822) (lf 1351717) (lf 1351717)) (node (lf 16711868617) (lf 999903577189629978) (lf 16711868617) (lf 16711868617)) (lf 3457357) (lf 8043618180232095678508)) (node (node (lf 3959857203) (lf 74773770223624) (lf 3959857203) (lf 3959857203)) (node (lf 56631493189671) (lf 1071957873766760504) (lf 56631493189671) (lf 56631493189671)) (lf 102265050841116) (lf 8634058111277509328950)) (node (node (lf 69823216705567) (lf 8781541966586139164680) (lf 69823216705567) (lf 69823216705567)) (lf 1728691) (lf 15435874368) (lf 9150503904843137646664))) (node (node (node (lf 14362787991) (lf 138002668584986) (lf 14362787991) (lf 14362787991)) (node (lf 5436465223) (lf 792714901499232276) (lf 5436465223) (lf 5436465223)) (lf 3293463) (lf 109957605818392)) (node (node (lf 12416589991) (lf 738665108095467528) (lf 12416589991) (lf 12416589991)) (node (lf 14832853205) (lf 999907975236206624) (lf 14832853205) (lf 14832853205)) (lf 3244383) (lf 819754094670823476)) (node (node (lf 31339772698647) (lf 8191093033839028895752) (lf 31339772698647) (lf 31339772698647)) (node (lf 1621361843598295112) (lf 8191291225207982391364) (lf 1621361843598295112) (lf 1621361843598295112)) (lf 112161729380396) (lf 102261024358458)) (node (node (lf 55530505183301) (lf 81368826675212) (lf 55530505183301) (lf 55530505183301)) (lf 17114783975) (lf 126457528238156) (lf 8486484176279750525014))))))
set_option maxRecDepth 524288 in
private def p16649 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x3745ee8bc30922096c295849b024130ce026828308a530ae42688ed081a104c45b8c33018230aa619c84d11ce0974617cbbf11a9126613e801b03f230ba12ec40d081e0ee41aa827d009e006c0a3804108de11c4298852b09061264266849104ba30c446f877117ba2292618c01b185f08f41104c27809a010c42441f1808211b429784a703e2055a426c40d109a309a60dc3290b8921361768c21083210542098c1b077a22cc462884d026e049c2bd46dd824e1b7260dcc1b028e0bb4061801b081a103c472804f0502010423684710a5e14ac27084cd09220ee41aa8c2d11b61dc45ee88a0985b0a04027801b047a0a4c1868222984b0aec03e4c21984210342098c251857079c46a4c2785da309a610cc2105da30a62068c278826079c4684c25836a22da611c3d7079e1034207841303d60ee40c8836e984306d46064c1f877230761aa8bc298370bb445948dd8ee2230c1de88dc983322ac1de88b4885710ac4684c1590d6305446c4c1788620c643e1c44b0f85305602c81b50149304e23985170a0211bc29884d5115a22c44598889116e22ec12f843104c60c6419488b5049a0a5a396c4310e593046208840d115a222445b88bb08620c6406887c288ef11dc0204c05836a103420784131809219e43382ed10c91c8639081470292233c3b888d88e4322b445887710e41302e3908c0a981f235417688d0981b22cc17688b6981722b40a488d898130104236852f08be00a25fac01b011201da442c11517ea2212603c38304c11c860a38720980b0e0c21687a48ee31034207877084bb051c0da80090016029412e812088a708fc00d845285170a2c471828311d5300e23680408dbb07bc0da86dc98031f3c0a088ac913301040aa846d0a5e129c23c88ad024a22625ffc87301ba2f0a5fec28510f92fae02081ef17d52fee0da879497f30a144684bf797ee05340a7889e97ef22a40a588d897b311ec5d14bc987061e625e1cbc901dd10ae1c1842a8a670e0c45645218a6614841e4447b88221034209847b03ae076c3cd4ba38822103420987410f8607743be482b85760c823e7c147027a22fa3b8c36707711cb61c188e68e43053c45d447983de055a232c3290525009600d80250a0612540768007000611e2012c01b08ca11fc012428d851a2f0a38fcbd901e111ee208840d08261d8c0ec872c889f0034020847b089d127e281849e89a71314269448b836a0104245809e8e3b22ac0da88be8e37016403a46f3836a047225ec533097911ae24f850308d51b962258824891b11d4020444d82be05b20ddc15f0375045622681150832105420781370b15113608a844d081a103c22281590de5113620781590dc9045608a8ba3081e104c22287848797057c0b5437591a20a1c46c411597ee21cc0ea811517f61c840ec837507962fe407d8105105a21c443a801b009a2f1c226848c88170914009802887970dd41ec83cf081e2ff407c81930e910dd620c83cb07b20f5c1e78415081e21bc3e781771056064c07a840b11060d3c3b8871b0e3a0dd438f4771881e1dc2415c40f0e911f3e1e583d7082a103c1a7874903561c243b8c0e10f9d1c861e583d7081a1054207877117fe21bc41581ab0e4120ae20c83cb07b20f5c2068415081e05dc390c721069e03844154bff83aa0f641e7840d081e2ffc0c9887701f221d40f687da97ff04145fec875024e210a5fdc40d081e07740eb87da97f3042c0848875024a21ba5fbcbbf10f12fd6439838310f92e865d0882c97e710445f8c40d06452fbe1eb83cf081a103c1b783b897db1034209818f03d52fa60c7807a90bb2fa442d80b910b91186295846097d711b4226c44d094e055a25dc53509752fa605d80bf10d92066450836111b510ae215881897cf14c424c4bd997b212425eac01f17b911a605c80ab0077010401d846d0a5e11a2145c2870516236a22ac48d092a113422a845f09a22f525f2c4710081114e020846d08e21134229845f099a2f565ea802897c70104110847117c314ac2664bdf892a140c2684bdd81ba03ba5edc1f9057a089216bc411081a0b5c1934155808211b422684a702a90096012800100e92f66295847097af02fc061886697ab001411040d7803a035a243c517090d2f4e297848c97a314c42414bcf8a5e1322245c48308f714c42374451882a0f0206bc059008211b42378471089a1144229848b090611ec06b80a1061a01da5e6c47d0a2e124a23cc075004a11e4297845e979711fc06e80ed08aa12525e4c4950082115423a4bc781ba03b25e2c2cd064d2f0e14288ea97830adc0344bbf88262ef620681e689730ed421d445d88ba12e25ddcbbb097512ae29984aa857f0fc410c82be896b14d425a4bbb8a6a12a25dcc29d054d2ede03981868a47148c1e44bb5881a0fdc21d44f987ee13061f1840a85e70bcc0dd84f90a0a1302279c53509e5116627782f108b213d25d9c2bf09d7138c29a84ea88b705b4258845b09ce0a9a256c52d09592ec61fa8baf80e60b025d6c29b054905ce0b980648387104c0e481c29757104c0e14ba9899e2e9e28b847c82eb05d40324ba584aa00b25d1c40d081e104c3d24ba190720bb441e4b9f87d2039c1a94b9d849208aa128c25100592e6e184842685eb096417a4b9982c2075c0dc4b7396e62d9c1b08b28972f0c345cac29f05e1) (q (ReplayFast.packedGroup 6 0x55c14588cf113e037460f8b9d119a102c46b428b824213520abc21b04ba006c0c882810f9e0104238852b092211b429784a70056048445188d3178e05f423d8156850322b412e802b00360504020846d0a5e129c23c888880af085c5f7402b8322114402b821b0322006c206840f082607ac1dc88ab02fa0d5401588dd113a2fcc0a288c701861c7a015c8c5081a103c1dc8355082607ac464801b07ae0f3c10b823f03f2308c1b7822110c2063426488bd0a5e02340154057832211440c888bf0182086c02b88dd11560a0411f88c880af064445f80c10242006c208840d082623c4020846f0a62120c02b88c317ae1c743c588c680af064445f80c1024222ac38e8281014a028c11c8057014e230442a82b700cd0a0600d81910f9e0104238852b099a11bc298848302421c74052800900b2087c612886084370a3c0c88415078906460908411081a103c0a8821b03220a0414588dd085611d430e83ab0c3110ae146872085170a0410b828908560ef4145442b8822103419188ec850310442068323050106460c88bbf04bb2fcc4574191881a104c0f3825d0322086c0a8812111ba14cc390842b09ab104420988a68857104420688bb10a622b218cc411081a104c0da84310f3509765df81910242006c18c8c0b008211bc29884d51032225400d81910632302c02081210822104c453825c8633054400d840d081e0ee41de8c1906aa234c42e88ef028e08fc5f1425d88e6145c28081210822103460b88ba8323086c12e80c1032109765df821b04ba0c64215872111aa2f5c4674721824210442068499864610442078413116e23cc0da8bc911cd10ae3b88bf311bd0c6600d821b04ba1c84020846d0a5e13840908411081a103c24c8319115a10ac23a449984361dc44708329111d097600d849904ba302c020889588de14c426a8411081a0c8c09088f3116e2fb4473425d97e6235445b825d11cd1266090801b0932302c020846f0a62135418c8819915a11d45f688d0863311cc28b850106160484208840d08262254218879b063206d419488888bf3099c2fc4499881a103c1dc83550242006c5fd8819093201025fdc41117ef0ca430a4bed83f2301a015c45f00552f76208840d08261e6c3ca83110f2122be06080c311a92066446814711111266238852b099a11bc2988483093230c461088d084372efc10d471f8e3e0102396cbf311a9086e10d872d11a604841de853388ea2344208840f0a66186230bc475113e10441eb83cf042e0d841b986168e5b086c3968bf310320a34479828711cd20661de88ed050a2392396cbf30182086c40c8121082210342078413115e22d40da87990e5a1e6a45ac8b7024210442068852915f048420884131176229e0da85c2910f10c445b4819877a228c45a814b01ba2fb23c5c42f0f35086e5f9821a88cb132c149c53109a9086e090801b04360a0414988d5113e233c06188d108ca2fdc23a804108da11bc297853108be1354614800b17ba08cc40c4465881a103c1dc835511ae22b4123814518550a06140827d11cd0a4e10d8121082210341498bf708ca1e2c45288a910a710c430e478b8822030400d804108de14c426a8121081a104c3c588a7110e06d43cd885301820484237853109063054168807c910f11cc28b850108de14c426a80c10242221c45d48a78466030400d800b10333074115478b88de14c4241846d0a5e117c0608121003620643c581b5014a00040144853980e2fea3c5c41108de14c426a8121081a22ec45b84310fd622cc12f824b04ca22ba232c411081a104c46f88e308621e6c0da88b085270304090801b08221034207841317de0ee41aa846510a62294453889b048e051c0da80410f361e2c23682270a5e1e4427083110525214e06081210036052c020846f0a621354615824711d2097c13388529857006c020846d0a5e117c014800317851196060801b185622944538247113611940a3804088cb11b429784e108c930ae00580c10036052c5e14c29980e22b25fdc43111cd221e45b843106320a4412f88b2903311b4297845f17b9086e090801b08220f5c1e7840d042e09fc11e8bef17ee0dcc10d88d5113e11d406183610082205c23684710a5e14ac27084cd05260c4440c421b842e2fbc5fb827f0036030410d8040909b2134454421b803609fc11e821717de11c429584cd103211bc298848308da14bc270845f01820f3c1eb8373112a08f413f821b18620d84452846588ca221a44ac1210822104c479889511760ca45fd421b8242006c2088005001207e410d802701422244067880e9033085c10f822303f220644754c218182048400481f9014a06d44594bf1848e179a42ec1f911c904862088bf102410646206841301722174446819103d523860a888dd0ee20a4c12388e0983f006c60e4bed803610342078c1e97bb006c002802897af104420688f585960c9a012c181004923c60a0814b1139236645288f307ae0f3c207841311be0dcc24dc3610f45048624d88e7185e048424d88f3180a22da426c35d11e911d65df88d8875f010423a85030a320eba24dc12105da23ac61488b3081a104c0da84310b9d0486615884d11ce3084011840d08260ef446388f1116e04840608bd711aa2fb40f581910225048609e804d081a103c1dc8355003630cc46f8771114a) (ReplayFast.packedGroup 6 0x4040158833043620ec41b883f028e09f401081f902af08ec5f1409d80ae00ac04e8115820220d2079c1011071027602b809d020203ca04ec057077a04040158833036a027202bc15710fa015c43c88f110ea21b40f9887910e204541ec83cf05a20a0c12d887b04ba0b5c0ca42d180a202f400f8bea83e7015c0ab887510da014443c80bd10e2007c478888117fa2faa0abc15700ae234445f888d05a2232c0f9872d08220bb42ec42d1913e2fcc44680b911aa0a140158835117e014400f813f02122262077c01f01dd0a3622186c682af015c0ab81ef916606d44628411081a22440f783230822104c3be840d0f12239c187877e82af1044206832302ad07c6239804082af015c090c419082e10542098137016a04840da815703e20bb444986dd10a107c620884130efa1b7c0f781271089055e20884131116212446380ab05da1aca090c4111156211c44488b7015607bc17686ba81e700ac4208ba1107a0c64419409d805610442098ba1107a20ec41783290f29015e1eb83cf081e104c02b80f3110a030405f88af11a2227c456847510c60b5c1c18373119e055c1b0809d0f4503ce0f88879018a0484079885a83e3030405f88af10c603ce16b8bee80af015c01583d9079e07c40ca828d110a0b44079883511a2227c23a886307060dd402c801f08221034207875f181e0c9c15d8bcb00f103ce1ec83cf032a015c208840d081e104c0da831711422194475801f01ba01640c087370e6610c41d488e701e60c9c24a82bb0a0611fc03c431787b20f3c0ca842b062e0604602886a885706d420985a688171a9c0ed86b0862f301445442d1851a22141ec83cf03e2065402b802b0822103441988ad1136217c45d801f00b206041688327057601e423e85170926041c44b80d901d90b46208840d116e30342188762851b0f641e781f1032a105c20a83bd062e045443c887d10e2216c43f818105a20a3218bc1f1062e2fbc5eb83bd07b20f3c0ca84170822105413b840b11a2303c46985f91095102e208840f082606d42d385c30b9617044338259030222821bac17f0216232a18bc3bd07b20f3c0ca84170822105420788ad1166226c42f81810b6e16bc168c27704b216b20f8c1f1062e2214205842b05a20dd2215c411081a10ac46888cf0c2e0bb45e288d488570f3c1eb8373082606d421588a111b623ac1b085c8885710442068bc5036a1034207841308560e0c3d2843111b110ae1e783d706e6238c47982ed0822104c0da8319109a1e5a205c02b08220f5c1e7840f082620c441a8839108206d41c1879917420b5c1b9849b106d0dd61ec83cf0102042c0c94317877a105c20a8317022a21f443f886d17de0b5c146888104ee096419485fa862f0ef40f88057081a103c5f783b905ae0d5418b88a511ce224c476801f01ba09f40298bc2862f0ef416b8413062e303c17681b511ca306c4484317877a104418b81b511a62fdc446431785a22f72145c8e500a6224210dc02b105e014c41d41f1916607c445d82871136007c43980571112086c0208045108d086e45d82871136007c208840d08e214ac266821b05ae0c9c45882bb03f20c5c112421b88e6145c280846f0a62120c45d8287113622b445b82ed1822028410d8009182507c60158833081a103c5f783b9005a089c03e405780ae051c0a2889e80af0a2c456402b88262ef4015805710f1077e1418771119d015e1ba802b0816077c02b840b11e200ac208840d10f623d40158875009a006c090888117fa07c2205c05700561044206840f10ea21f40a083b906aa220c619832302410eae3e78c011155015e02b83758056221218bc8bb06c2226a02bc3bd005621fc02b83bd00560a3620b8411082a210c13b85f910f90a2e0a5889a80af00ac43c83bd005621fc015828d00ae077e3b8887a80af103c20683bd00ae0ee41aa828b028e00ac08a801b082e1054209887110fa09dc13e82590b82180c0ef8bfe851b103c20683bd00ae0ee41aa828b028e00ac00d827f17e60484020846d08e214bc29584e1099a30b4440428b805621ca140cbcf08bd0486064888080572efc01580430242212a0abc89f08ea10441eb83cf081e0dcc467836110290486140812102ae1044206828b06321262145c4110826048414081b502ae10343cd8323085e23ca140c02b0086212c5f98157116a22ea10dc41107ae0f3c206821706c20dcc443881683232f44265415782ae0ef4613802a82af00ac02bc04f0086213a015cbbf00560484208840d081e104c02b8191051a086c0da87990f360eac0ab421b80560dd40c8c057005606443b8828b119e0a0c468419180561044206821b03222fe446a88f5119d0646208840d06460a0402b8191036a104c09084110efa07bc44942818436015c0da841302421044206879b00560c5c3c8828511b62f641ec83cf05a2065210dc02b05120a0c14041918056086c0c8842b08162372215c191117e00ac09083d9079e10ac46188c5050a231c16b819517b110ae015819108170a0c462428197e6239a12ec1ef1745055e19188f280af00ac459828517e622da015cbbf02ae0974015819100ae3004206840f05020a2c1dc877106aa233c22988d68503103420783b90ee20d5445884531171015e02b81578322114202bc25d0322006c02b82810f9e0104236852f08be))) (q (q (ReplayFast.packedGroup 6 0x5c2418c14509dd20be0a28bd4905b078c4df482b846e273a1b8c33705f500960a5802486db0dc41e8836c90332ae40448aea902b2cec0938b468f9f1f3c56980ad14311f3e05780a9141d1ac61f286b089bf0d2448a88f70156244a1a4c34911fa02b44a44349815e02a447d428181c20d22006c00d09a60892005c1ad09bd000e0058003050114060e585008f4b0e6c138406f80e201bc22747a3847a08ec4f5479b811624423ccc083126d024e04980950112023c52040938126298c0468a3a812702140498aa08f2f250404189248f2b02245774791835e01a23c5c4ab02d91e26044808f149113ae030802709c314cc2264463866e0dba217c05d0b81053614d802709d62ec2013c06109c1001623184cf047a087c0028026827f04fc21c40ef885e03ba06cc0d9029a03ba0f6c33b03d91df620182f68ee3072c5cd476385da029201cc13d007101e605f805900f113de1c884f68ebf0e2c254473780fa0652325c64b006e18e2399c3b507fe0b5a396c423084202d2390c33704e11c7e0e883a5026d03a61d180e902711c761e8845685fb0ffc17e471b87f61302304c6090c160c3c30946df87f2130236ecb4d158205fc59446bb87a60fdc19281328d670d341d582a48d630e6c21346a78a52143c0da852c86870d0c1c6c38d095d187607281308c2f05740b643af850e0eba296c52d0a1d180e0948125145917ee5118127162114a629485fb015602b453045fb8a5227dc0548a1483d710340f580408bf309641c245dd8666045c1c345cb84b20bc2298c2ff0a61166e2e5859b0a76018c2a4459b80be01742cd45cb8a6e156c03085668b8328e44f680ab147516de1fa8bb68b5f12c41d584e08b0b0a74030845a8a6b05b4299c3cf09d111f623e80b08a630a8413f452d8a5a060451c8a99015e2812297c625088618d2296cacb149e02bc504452b873e04da294ca0b159a02bc52845278a4e16ec0ec85a88a4f075c292c1dd0bc9148e00784998506126228fc2a3063a04ca287c50f0a1b143453280ad142d12f625e84b68a1f143c568451d888e177228dc43b030d14662f185178896189228ac44b0b89144605780a91421143e52980af1419143605480ab13f1123618785c288cb04f42464261850607e4112846504c103260a580c917c91286023805111f9124e199834688d7099c13289fa878f124c10f418b958e2b241ad8ab28307060c1e3818a8073049c01c437586ea128201cc03908d60472283c36701ed141605f8059013d140e2be844b0b09140618180b689e3251c1c1893e89df036c094811c89cf0b2c11744e185360a9a26fc3fd09811376151827c89b70e6c1e244d587a20bea266c1651755132615081f2898f2eec22644c58672077a261c38b09b912e6150827c89670e3c27b41bd82be06f2252c24b0451126e25280bf093512962528a9b018e2b7a252c0c50182032454e449b81860304560449983f208fc140c221050200a224ac01d057a02ec5d4807889270a040134491892225b40218a1a8923012c022890a89170e9413c445d872a1172241c33d07c111fe21183be860f0c1c213445f8186117a08ac147091503b60c08115179a03b223ec06908f70c1c05a4479849a08ba23ac41709ea0bc2239c33904e111c61c983b303dd11be0f4846d82ce2eaa15cc33b057111a60e581c088bf0a2421c445d86720ae222bc393057111560af81b888a70f8c21342cd859a020209ac317095104c609a84230261114614a83c4887f10dc0f443c987920d3221ec45d069d10ee25a84a881af030c06b4439803e2f0a218c04508d110be01084548857050423c40bb850a2f6a02ac0bb00a9106605d8bf48053006c01440278036009a076c01f01d908860108220843f008410f422580420892111c021044503c600f80f080f3007403c4077803a01da20bc52d0a45105629684ee881f14ac28643d98a5e300a1ebc4c709850f3e26384b28793141427843ab8a0a139a1c8c51d0a290e3e28e84de871b147428343178a6a0c5a1c5c5350a210dd6262851a86e7131428743538a0614621a8c5170a010d3e29483c8869b149c1e443198a4a0f2218bc51f0791003622b800c85fb103425c42fb87ca0d3a0bdc3e902f50be6206843e85ef103421d42d7881a10e2168c40d08790ae6207838e8517104417c427f88220bea13ec41105ed09c61f2834c84bb0f941a9421b87ca0d420f9c3e7057107be207838c83db103c1c841df881e0e2a0bcc3e902f105de1f48176838b104c0e241c1882607020dfc413037d04ce20882fc805700ac41b40b38a3a1292058c0b3084a02c2090c121015602a44ff4121943602b453441158182007c0c0871a81e70c8c19282a305f5027626284da80eb0a541384057977e010202ac055010601d2020c02b0832103420a8057008221e44168873013a21d408180fd17e621dc4378133110207b4092842f0dd10276020805700560404416404180ae010404e88d108a222fc4468051017200ac41a83ab0ee2077c467802101fa226204ec04103de01045f981208083015c015811500ae00ac079804100ae04040158841180a20ca020c0570056045402b840d081e02741dc83550ee20ef420880c103e622cc472828b11b623a40a3802104fe08ec02084710a561334415822283e7030402b840d081e0ee41aa8771077a) (ReplayFast.packedGroup 6 0x3c20c9c3d3032523865ef882e91bf04a413486e091bb010c0144053817a014c23b48db91b22cc45c283611721236646c8b2d06b22cca46cc35d06b62e1a46bc8d713f9235646a89f491af299c0558a5491ab293c0558a5e91a729bc50180ab14b502be05780ad15ad2346314858d01c2168a467c56f0b0e04a4294479b80b20282367c9db05da275a321ca95057a2a3a124c2490451024604886428d7328e404489128c87024c3cd879886f71b3c32180d30d8103661ad80d9092e0dcc1bd463d8d72034c068863c8d7319bc06786b88f171e2c3e6867d019e1b1a3c5c78b0daa033434c478b81a60344323435386b208941a983ac8e0301843c546f78e021cec0d286f68e0306840ce8700913b018c30b46eb876a0da2370c6eb08961b8226ac1af01ce22740bb842309a91e9e21182fa86d70cec1b544d589aa130201fc1290f4d00f61b0835b16ad003601f803d0019233600d8c0891970a0c0fc821e9193095414b479581be043a2d7c5af0c2d1d06075810e883302140478aac878f2af43ca89b884eb08243d24273810a020c4b94001857a00020f5c3b303d501d6104872080df0c1403a4009803a01ba002c275084209ca000c089000a08f45d38419001200041e341cd839a038c0bb470587720efa37ec6fd0e821c12448c1b505da170a3a0c19d0e811bf60d281a10df920062aa85e30346168a3eec88b1121148e02185228cb7076432d4405880a0dba3b9c7730fb91fee0e780b4825b045c0964799812625943cc891a8ebf1d7c1c347a7944a2c4c0938b0c8f0f0e6c17d40c981922cdc514812b16150a2e079828a8373045c0dc47738f4e075c3b94493892620043fd47358e6a1e1a392c1d90e490e2e1c58386918f2e343d18b9290bf08ec12389b28f0f1e1c0ee874a83270f7c0c9472b83b2076c395466983ae19a2346c6870d1a0c54344468f8d1e0c3434547798ef2077439e473583b6076439a448b8612122a22cc3f5053e096418a8459062a0a7c5d744f780d202da259c4b3108504d61fa813510bd124e14e829f0ff10bd627b82f4840b124c0b54075873a081403a48c58f8206643b048c388020b9a45bc39d04f51dc61ce87708dcf112c3734465827a11923b8c3b510d50f363b883cd116d1dc61ce8770855714cc155434d87ea05741a648c182ba066c29a4493871a124a259c509092509b6259826c89eb096427a48bf863e045209ac15d026922f607b810e917705740cd806102d9105e0ae83f5082d1a1e18783110d0d22e61ce8452895712ac24048b783962eaa45ac4f7070916160ae819b0b0922ce12c826c9163038443a48af835e13e2456c3c5020e095a22dc15d053a116a455c10511530a5c1e248a780c2180a452c3f105361aca43cc39b0f4a0bec12788789147228c44d4415882a2e5a451c1cb0999228626083fb05c9227e14f830d176122761ea84c08a6b018429a489b839611f244cc3370435225e1cd8370912b0e6c12e489384da0e3c2724339863a0ce2448c70703421bfa447c20704e1222e445888e911b223433181a30e85223e3b381990f9522360cc819b0ce5222e0ce81a50e852116114836e8f6b0e8442244f5853e1ed220ac41509e92226408844b0f81221e1cd83be910b0f8c209816707fa0f82441c1670389200614d88009027206c3e8c44b0fa1134622384490f890d4e1a984d08f871f0c409488180c20a9a3b8c4130ee111be23781c090ff112422386e290fb112c3d9487b81ea0db243cc105078921de0ae83f3062d21d60ae816a881f103c5f2487387ba2eaa438c83f0981217642e828d0d792176222885c90df110c3a1486d8016110229ac535004d21ae14a83be90cf06b4260486587ee0b5a430c15d033205aa42fc15d033203840b5485d88961b5242dc19709810ab60b682ad096121560ae816e8d8b1b1422384490d79212e0c2843b0c2d0ab61d582ac8ec7212c22387628d8b1b4c22586c490a71ec422587f490a3078420182d0909f05641e2469181a2033434847b5862a0bc233ac6750d7d191606886448bf717ec3da44418a5e111c22484410f992136222844b104d212e3ec844b10451c2e385844708921c1a385c71708961c2a424cbbb08a914261d58508908b081c390482b866e0fe41b44803862a200a31dc06300c218ea38cc719088a112c40e47198fa6110c3e241bd837a2eec1e54715892a1c6422287068dcb1c5422286e48e2b20ac3e447098e12112c38a48338332185a415c4430fb51ede0ac84508f6b1ff422487b48ec711243e44675819e19d2301c833055917ee22584470f6d125622584430e1904561fb82d0809f030408a4005809e001201cc0470071032630185fa803f007c06440c7818e1252076c14b01d91bce1ee81c48d770a3c42244dd847e20aa061c0c30ec511461ce8450898b051c379442b80a210aa05dc021017512e617f84b889430fec35d404d809a128219cc30309b9015600e805483d70e5426240e9839a03a20dfc41303d504be070812e82cb0ce41ca82fa81df05940e381be8007000c0774847863a1372422c23d1079113e02c80bf089d210e14e82a488cb047424f8464908308e45c0483d907a090c1228b8a907f041417d4025818a0092415c23b105520f65bb824716f120ee1cd87209073244411f8a4a906f045c5cc48358112299a419c4e9079e)) (q (ReplayFast.packedGroup 6 0x18b42da80410c1e01fc49880730aa1010616f82dd0be6084c11b898a806b253402c8034802b03dc00a803580f624c200ac0f7131e0a0c480894d130610a40108059017e00d44c984371312051c0da801505760c7c17580a5090e07c40238049130a0ef44c84015930625344c481b5028e02fc02c898f050624040108015008208cc4658be117ca01144b04041930625344c481b500820ddc11b86290c1a262c16e8212808317d42d585eb0b7e03bc16e85450b2e16142f44015931e07e4141894d014a12142448be1013a005201ac94d017e263c0fc8283057a0bb418d84ff09fa2f841498015843e097c119823704c608444c5400d80f603dc1c083b9001a0054017835d006316d431781dd0b9100be4c18383132900564cd83831391003607b89c1127e263c46c81810b69001e003800d03d2002c2974009856e084a003c00d06aa00ac0108071013e01ec01a80150936002449588f91266250c49f82ed028e0a240fc80311282001c12f826304d224ec1278210800f051c17681b509b2135c04e849f090e11dc06180a3005e001c2624031804201240ab4015813e01ec01a8041064614c400a805312062684079832506020b7c14b82150062268a029c355028e06d44ac81f905060c8c01080f3064a0c0415d82df052e08944ad894909a6014a00ac3230a6201040798325084a0c0416f81c1052e085426e85be8013027c36f807b006a0d54004890d12ba26940da8147002a132c5f38bd109de14144bf80a7015a05d4493401593c607e4141895d121a00841108233046e2744108821304c60adc4938015086225c2004c0c506aa0a2415e800912b226840da814700ee089411181f704662734109853105ba182203bc9a112160a2401084cb17c22f9c5f284ef008e25f408289aa80130d5405d84cb17a201dc00488fb036a016406140778176133c1a88ba7057a0a24062894f00b20bb403c80d503ba0c6a004c35501762f8414480c50042051c0048be5008e01244a8895b01fe0ef41b6403586aa241c4e08953133600d449c8009138900d64e08907008203cc1918325060214c416f8297042a270c018c4dd04ce179a004c0bf00b207e414182bd05da031c05d82610996133c5e88293174e030c050825f00ee046408d8031006a002204fc3f910cd01c6006852e809b076c0cc89ae801b003417e403f83920702006c00d09f200fc2d18039009a078a01fc00d09f200fc2dc804d876a21ea01fc03f001a13e40cc85e2807f027c00684f90c6226644da83b5070626f201cc1c709990036015803f007210a41aa8021009a00340d681e300e206cc07d80ff00f6032c21b80d7129e265c4d380b902860eba06bc0db1296260405c8149075d032e00380d501b6252c4bf80cb125d03564a78933134a032e05d81910185013603880ff002f005c0268904802f011c0228962801b00e40fc8283004200344a7890301961ccc21b836d134e03ec4bb80ff002e01ec4cb89330286113a065c35502fa06340c7836d126610dc02c80c71349003601c81f905060d540068071876a0db2006c021031a03ec0f180ff00f604c40388951120a25e449a80170252016422785390af201cc006407180e2049c09288fe80e301ec0d985390afa15e423280cb00e224b201cc90b1342124406a818d01f625f407f801701b604a40f18131135606cc29c857d007203344b640d5934225641aa898f06da051406e843708be278a01fc09f0c620ed41b680fb01fe04c42c6803f01aa0e0c48189770256265a06ac90f135a04ac4c0403f921600fc4d0409f87fe0cec1db402b813e035401583ff076a035a076c1b5137d035e4cf89d713be0da41c1833b0c6103561fc84c107f2267c0d781ad01ae03fc07d80d5135204c44bd81250a71035e1aa8957133e26341b780dd105e0f742478be701ae25ec07581230386131441640d7933e03744ab8909025220c426281b3105903560d6807b127a06bc4cf80ff01f626a4098897b024a161c1a080d71395027e04f851907fa05cc0d781ad00f603dc49e898d06b6277c06a80d792d6020c5e0892081ab267c06e814500f624f44ab890913ae03b42a189bf0a9e10fc4b589db01aa02ac14280d682e724244eb89cb04d20a8c0028957073a0a5413c842506020c240b983770ade02ac4b5417392ae24242f885ed0ac60d0404d80ad12f616fc490817317550a8e2fe83770bce06b416f807b0a8e16b42fb8073127900ae31a86290056189415180f306460c042988601042a181c10189ca8547255c4ed86cf0622186c30882a302650ff627c84c10e3a0ff41dc80f71057277c1ad898c813f18b44ab899f001603dc2da898d105e123c5e8855100f624f40c08059017e26fc0f181b312d6187c067809e8d2f11744cf89d713be0e0c318882b0c5519ee211884e84f70a542128423040e09ea330c3a104e1144e1cf8452882f0a7c12c84170a260e1232ac697089619ea31cc6550cc2018c31c419d833a069439f48f5900a23ce22587bc91e3018c36940b780b6107420f83e707d202dc2cd48ef8896207a3a5c7670d1f112c3a5468d8d1a1a3c34c48ed87ce074418343b7876e0da2475c4490ce523a607283a305f506c60d8810c8037006c00e8021127902e605f80b91259239e5d6829b1765239614f85ca91c70e8412e414b96960d7458f40f18296) (ReplayFast.packedGroup 6 0x15c42a88349019a245205cc0ed01760d744cf897b0172248205dc98312ea245c05cc12906921562020c007002a005c07b84f90b7218b42d185e30332261c1ae89b28037056400a4017802e03a4474810b07ba0f440e1801a802f03dc22e81070216005c26a80390b7218c42c685cd0c5a01ec0f181170bc6075c0a58ab502fe2c6200bc39b05f60f741e88017003713040f180f70b72178c2d185cd0c5a06640eb814a802f07140f484f90a31005600380150082005c0f1801b007207540f480bb09f202e4084802d0846094c5d583dd043502ee07b85b90bc6168c2c6862d07e605740cc81b101be042443084a9096a06141ae8815146502963e788d680370e8c0644017800e187400a804103c602ec0d980f708ba01ec00b80c50b12035c00d89a91356265c4a88985126a0a0c0a280dd017e10e200dc01b000e117419f8153024e02944a789a112660de405f8283081d035e481890b121223ec482890111f2037414180bf027d031606b80c501db24241ae890081af26a41ae8984818b006c052835d1306263c4a68931024e04f414180bf02a9029600d89d7133e255c4c6893d028a037409380bf00b2162c08e8465093a096c24380a48177010407b801503aa001c01c80bb0bc616a42ca85df09f205741f981970c3a043c2be80df02d612a425a818506ba267c4848127135102ee0f480148143118c1ff81e88083001c19b801503d20ffc3754015802a1462015c0c503ae0d744c44015800e010400a80c701ee177c01084f9022a065c05085bd018a0d74015898881430e6c01c81c50382228c379859507be10942b082fb04e209fc1a480df03f60c7c30182dd0ba9005600380410176035c1fb84f9022a2ed400a833706de030c07d842309aa07040b480a0802b13e403d80f707360054076844b0ada11a42e240ed88ba029c1a4844b0b6218842e283f3066a00e40e281c10de6167c1ef815b084a0bec419827f02ea12a430a852d12460bbc18b40d7800e035622e80c70772032e1cd83c08043001c22e83b901ee008441540bb800e01040d980bb018a0034063c39b01850036003845d001a008431540c5933e03b44ab402186ba0082061c33707f20dbc1b880fb098102ee5da811509f20fdc0d981bf09aa05a4050839b078a02ec1a580c3052e0b7c17080690162166c04f892311ee09a448f40c384f20c1418480690b36246448981b5123902ee1cd83e507c221e413882af058a0b92050c1bf07ca043c07b836506e222641f0842108460e8415782c509ee083c034859b049e027c49188f704ce2492020c0a1008213e41cd80b88083010405d84450b76030c30e858e8187075c22e8633022e2e645148b37097e04ac2568b0b10c2039c2d240bb80820e6c05d85a709aa164c0cc80b909f213042e783f903b603dc0a585c8808302ec02085bc817707140e083d507ba108c260810905f501062d4861d073611742f0857d022e010405cc109005a094c12e40418bc213e426085e507f2077402085de8143028407b80fd112d02862f185b9014218b419b836f07fe2132050c5e3014204340cb80b903ae17340e281c107ba1e9a050c45d0c620cd42f180df0212039c2d1819910c202e425784a903ae076c1c888770b9a18d414c81c503820f5421282f704fe0e9c30d838505de2b6c0fa8ace800f001c01780a10b72155405d862d01ee030c06385e3033e02e40eb85cd007200fc06240b98296042405c40c783c600e406380eb073e03260e48136818f00e40d840c3814202ec31680f700f615542dc810702b2042c2f1819f0186052c0f1803911a22c5c1ae8b088187075c2e6803911a22ac40c08b088177028405d81e9018600b2062c0eb0361030e1da836d0202114446483c281770bf429740b9826203242c640a3816216cc2b786a70b8d028601680a1035e22bc26083d507f21c7412a83b908fe0f0c0838176814300b416f8233014613e426083f90e3a0b8412a80f7077211fc38283c308fa0e7c083859b0141028e01680a301620b8403440a3821604240988103005a0b7c11980a105c2166a050c06500f602842ae856f0ab6156429b856901c201cc51e40a18a52235446b835d105e0df41b98496813f019403d85ad0bee15942a3859900e610ba04ec0b114ea2a241a088cf13fd01e6235804880ef15e42c185390aee16142c0407193e60d044fd4049800a0122029c0530b52066c2a140538332068c29e404994ee2a0450088df151501061dc83a9168500d60058516806707844414007800e00be00585188057260c0da894c802b112c30f4007800e00ac00a802106ba18bc22285de804303dc4c1894d00420ee422b83dd03d226240e281b50b7a169c0ed85ce804303dc4c78283120225344c18021005e26541ac862b03de0e641cb85890bfe07a401a80370066013c4c4401581ee0054020898f005e26541ac84710c5501061ae862d0b6a010415d807f08e21544315807309e224ca020c35d0c1e0b7c16e85f3042608dc4ce89cd13aa051414181f907060d4a00ac01506ba189c31680410c1e0b7c16e85f3042601ec11b899d139a13744aa893b028a037414183bd017e005c21c404186ba16d407b82bb00fe01042a88073126624fc14181f911c20882020c4f9032e08dc11d81af08e215442d0862b00e605744a08205077a1e5200ac0f7002a)))) (q (q (q (ReplayFast.packedGroup 6 0x1c403b408781261e640488915010e24b203bc47100ee1eb422587ee80ef111422187aa80e301c41c983bf0762139c03b802d09ba01e45c0823913d101e611e823513a501de001802d13ba20f4038c45d0036084a02cc9e7047e2e22027c3350bf1013644b88bc809307040e2842507be09fa020c3a10081000e001804588921472020c305041609e201fc03f0a7600fc0d48594807f06940d38542806b14c4033806906061fea017c15901d5007612c88b505e1000e0018518802f0e74435400588220a2a001c003000a003e11582df046100161fc84c1000a000c007822901620b743c8400f8006001411482dd0016019c002802d000608a41fc835507c606fc00784c1058e0b2c0d787330266166c0f48017003a0a5c1ce83c106ce0d8c08783e102d200fc03b80eb067e0de42858bd3105e29f409389f4803b136c1e283c3073e0d9c3a0400f800a000c114800f03d20b2c399400f80ce0fe4002802d001e166c00b807b000608a417e815909820b1c16580ff020a04cc00e889704260274017846f0846109413c829700f22fc4024402f802e01ec00e8035014600bc038403594ca29b4526889114d100be0f3878b005e294c064804103b214fa017c04d006900764918913122a23dc4888927123a0a1402280ab003a016402740178a52298429b856101a615b2002c0dd0009003e0d784c0800b0b840028003044e005c01780690162166c007851502be167c2ad80d10a5206dc52640358156157a017c5950bae150c2ea84eb0b79003e03480b10b36003c011816d0962112c1d5854f0c0a009c30540238896167a00bc3f910b5003e2ca85d70a8614d42ea4005800a000c12680070a05001601c8003044e048c0078363049a0b842528069000a02c42cd87a501d6027403c85fd0ba6151c2b2859901c200ba007c1230006228c00740158252049c539400f8072089c170824d094a01942cd888708fe0014075846d013e01e404e400782b219ec29540038006001c00585e2800f00d4001c0b9000600e403d80f703c6001c2e685bd0b4e172426a81af0b8e13e41bb85cf0b7e031416f814b09821714192819f09421a1c36e4007800602e40038023001e178c00a85de801f02e400180070046003c28b80158072078c07b81af09f2044406380e3017613041fd871d09420c9c1dc88db002a2dcc17680170b05003e001803903c602e407b8007004618b42da81af03ae044400780e30b12045c315871d098102e600180b901bb06bc36f40c7818e14942d440c7818a075c2dd40b986aa000c01c80070046173405c85b9018e0db406e80e90b1a078c2f181d703da18c408b800f9452003c0218b3f09322cf2074c0e3039a03fc09840dd87aa0f741b440d782b204c2063c5e3076a213205cc0390b9a06ac0b180f5039a0db42028113022216341d3832f0676054406f8631025a045c1c584a28007001c00185e3000e000c28b40a1801e0dfc46e837308cd00ae5748089156d000e001800b014200ac44d807b00ca010429b80a5047e1514170854f0b36034452640418046031c042808f153100ae050800b00f6000c0f180d700ca01042cd80b90056031454d850f010a14da015c0650b4a173c2ab802b0ae9010602089ef14ae294c52a8a4d0086003c0a380bd047e0a0c46640d78016078c050807b000602c403480b905ba11142e785bb0c26155c0eb807315350286005807b0006008c064847d0162072c02d80a100d103262a1859500ca158402e80c78d722932062c1d903b6169a05dcadd06ba2b62001c00308fa02c40e5805b00d2002c0f180b905ba028405d84450b7616942ab86130b9e05840eb844d07ea01cc28d40bb80a614ec0cf85908143078c05c85950a8616a42de85e500a6057c226843b014102e600d811481430fbc0ee818705ba01cc2eb4021847e20f2001c0650006166c01082dd00f9008629882e10036028429b80210a890286042808f08322aa455382ed0141000e0328003014a048405c854f0896150a05cc23f0172165c16f807d0b3a024c2e081ad00e6164205cc23f0172174416f82e100fa175c2ea80930b820af40a681ad0b5102e60d180cd13e2298c021800f035a12641aa835d01ee297a001c0650ab6158405c855f001614dc0d1807b0aba01040ae816d095212c425a83ab000607540ed81c5038215d41ef8425022a09fc00d856b1772159a001c0230176031402580890306291c5228839028a0a0c00140c594ce27c42918a6881770fcc0c2818706ba20d205cc1b3001601ec0f1804c814308fc2f6404d808206d402640418a5229840208a3e809b14345328a430083022429b402f819a017452e402b819a01745268a61036a2992010c23f0149006e29882dd063d005e2e181170c31005600a835b06b22c6a00acb4506ba2c72006c35d13bd001e0178007002a003400b8107112d005e00b889701f2028200bc89705fa041407380c70b72168c2f1804d0c69003600a800708ba03dc00b801b0172078c28c84d5001a0104082802101da02ec06281290af215ec015857c818b25ec1ae89748177267c1ae89828043078c2e485b50bbe18ac2c4811703ae266a006c0b903c6001c00a801708ba0ee4010800d0d2d02e60038015073602e428c81c507aa0f7443840b9800e006c00a88a30072005c07b81e90082041403280b90bbe) (ReplayFast.packedGroup 6 0x9e413b829504250236069808c8127078c17b408d819a1a8a045c1450172040201cc0ef03ea24a2015c039084a108c045802b052a09da015c02b11421102015c039038e00aa045c0ab0072073c049808b038e110416f807f04a6021c04640b589721a32055c0dd0126084407380b4812700e40e781c703ca022c088842501ba05e422082df0206130417783d502f6037c049850f10b9024e0dd80930192046c02f81d7040602ac1544179852a22da081c11105c2040a088c08b0072109422084c107a607cc4504103811600e40e381e5039e0114081850f0ae5022e01c81cf011502d60168110805700b401540ab815607740ed877681571c9c0ec873a807300e40bc81e503ce000c03d80b5084207bc17483bf04aa039406480ab0aa50ba60bc847b05d10aa643e814484e72dd45b5823f139109ae1ad8359164d079e22084c107a20fe422b83b883af046c049803101220a6c198826b055105163cf87cd03ae1da204ac9c7169e025457a4091812205140ee872b0ef504fe09f827280b3016412387a313b506c64e38b6f047a2da2049c0930ef207640ed8728822303dc08841ab88961a620d2c445036105e622081790117022c03340dd81ba110209ec1a501c900ae0f285310055022e04582e10881022e01c81e7005a022c01a802b80f60c8c0d5802b027a149c2e2848d0b9d022e03d8087011502360f2808b8192143c31f84430c8d00ae015808d012a022c49c408d954602344b342e985ca1c6c17442fd84da19da072c0e513762bc40448abe827f04fc40b830d101509ce09f8820834b00340d281cc83ef0bb44f241b5960a08f458040ef836a023c0448a4a81db03b40778a8883eb09cc4a241cd839a0d6c1ae8b58839b2c841ac8b24801b00344c68359132906960728095011a2a9c1ae8a9e801b0d6c00640e583ea07da03cc0e5034a07343f74021804201e2142c28513762d6c11e8b56857f09644494265876a099209bc2bf108503a61cf80e9026d0bd606786e282c718ec0b1866c85e701fc04342f18892111c3d742ef87362e7a167c40d031d0ace16786910cea1f1205ec2b300d1014602880bc859f1afc32080d30d9906060ee8180857f07ec24542b98412225208fc287023d04fe09f830f10050a8e14e85ca8533110c33e42938c96197a145c2030f650a2603182ac8043008426e89cb04822762142c85f136e08fc5aa428388861d3a105c20b0cc109b61bd80cd01a21a4a135c509068d099e21183c084cb08a41b6415188420f02072c1a5061e0c543f1409b81361ce404d81510ee9026e07281d701361d420a5c0cd0295098e00d873284c3174422585ee84bf0ecc1df425b8a3e0b92113c84705c9089614d83f106621aca111c64314950886335844b0cfd047614e8061023a220210fc1590e3d086e165836c83f32e0c5be82ed15c907de4a28095155d07d6046808b12e5074617f84c8827707441d2813a81e703cc4d841f181e624ec045896880ef0a7c03b407980f227a44208b8a80f31aec03c89dc82c305840af86fe81572dd45b68383168100065ae8b5705122d5c5788b5b157e00044dd40a9815202b40558a6a815304e40548a1c83cf00e40f3414d829a2c0a0f6c39f0781070615b806c837707040dd86b4839b0c3c18687e4807b2d7c01e8b22802b005409c41c38096010c50c41bf837e1302072c09b0f1902be0578a210152284a06bc0e501ad070620581bb83761b1c0ee86a8805308cc01441bf832e13845dc41bb83b2075c35741b788861eca0daca6f04e62aba0d5c1ab036719f40d8c4430ce506ae22584450d31064637b870f0f6206643aa416f83221f2436880cd0d290476299816e8237046c08e410d861a0a440864079847601e20d4c39508e5069e1c982b8807f00fc40041a58fc21fac18887e683471bf446287128323064406780d30d8506463228678831f0e7c476418d833e075c0c0418983aa16da0c2c3f908c603ec1b8418383a2144a0c0c1610b6d05fe105883a80e301c4382402b805626ba0bcc4c107aa05e20bbc073031105ce12c82f50709058e02e80610d6d055e10388e282ab018c301415383c60b420a8c1d703ba1eb20a6ca2104d22be20a5c05d0336025c25586168293002c3b44147861a0a7c20a82be828b1cac39f41438fba222c38b4141860a22e2093c38d068904960938a2f144e0494515413f8ffe0c44407413d878e04f4556808d12e104f604a808b1285043612c826d11c903c60e5841307ce0c1a064c0c9021a076c0ee866680ab060402a8bcd01e1049e0938b3902522c52093c12b024e2c3a000c04b0001047e1c1811e817b02f40a083d8823f052408f8375075904e60018a028267131c0dd4131888e23aa091c4d11025048637386ee823b1db43e981d70f41046e08d874503ba1e0208dc1db03b21cc208cc2cf058e0f82086c0c90cd219f2064c0c90cc9040e39a877282031d0c0ee877e81fb03f408086a100c21a72080c05d00be1b5a07ec64f0c6e018c32440f5853e0072079c819012a023455240ef88d62a2a076c0ed152209a450040ed84d609944ff40e9805e04e2071c3f907620daa064c65b0cb9031e11f80a0818b002c0f440bb88961da205cc1d903b61cba051c0ff0781027600580f68137076c39240938eb21e3c0eb87b881231e4c3ae81d70f7d01de04d82f280e3)) (q (ReplayFast.packedGroup 6 0x13c03081b8809f09b42e2844b0e4500de01582e5046601740368139052600dc0278027007f00fc302404f89ca13a41c883cf02e204a41c38a8301b229ea01bc6ad006e1d4a020c1e1008a04443a5804f008201d406e839b03f6097406f887509521e94197804f008a21dc14e851f111101d61cd804f008207ec3d2832f04ba037c01580450e1621d42548877053623d2027c01d0bf501060f5804501ba05740208763066a229447a404183d6011406e815d05121b1419c876302ba0fcc19a81930d6500fe225873c807b21fc090401d803a00ee02282dd0a31007602081eb00560e6c01d801d009e09d41e0832f074e00fc01e805b00ca03c402285cd0b1a18c413685a2803b00741cd804f00ea082415c8231115a0ef416b8531063d013e01d82e6807b14c402280b1015500ee1cd803b007a013c12e4051810a00e40da82470476075c490403d89f20b84020803c809f0adc058403b87360b84020840d0076114c15a825d1152041427c403b84c60b8411784f9008200ac0e9803b0382013c07f810b01de020414b8003007208840548536809f0e6c454403d873622aa01dc425073613e4138825d02ea0c3a00ec3ff07ee07ac201804502220f4413a802b0736082c13882fb045607ec29880f7003a0f041df88db020a064401e401d87fe0fdc20180450222100401583a7086a0074027803b033a06440a380fa809f011408883a7003a099414783bd111201443f9880d1166130c0274051808a00743b18219066a04bc07a810d0c460a7c0b982ed06262d245b1805115f5007616887f1066a007201ec0f9077a00f2132c4db020e0414142425f8fa60a2c3dc425788961bd210dc6df01fe0ed4399821b04c9089e070834310c108362ec844b0c29081e164807e83eb0b4c04041ef8a6201b200ec7df0fd21fc400e87ec83cf0184302419b80be066c01f819709820fdc24a819e810b051404241e1801604020ecc2df020107560ec88b081a30c6c16a815680bb18e402e86ab00c21a92046c08d0c6e19340688650811b023417a869e837b112c36d41b983de1972079c1e701e5068e0ae884a8313038418d41578a2a199a0a7c1550635050e1d5834c81670e6c41d86df061202ca03bc1f500ed011e1d88046826304ac446412f85e2214a05fc0bf0f3504b61c9825e80a704ac02940fb8256068a05cc3d10171038e141875081830ad410640b387f2130407d8896815b0b7c098815681470e7c0ac88a8808f0fe407183930146130201dc12b02850066070833302be045c1e581bd040a12bc254801901660e4425d812f025a0e1c1c48455008e02b4134814f050e030401d416782be03841e584af09520e4425d85dd085a06e2098c2070f6a0a5412b407796022be411c897280df0b840378531111101be03782e100ee1d8c1708471088101de09882db05c2059c3fa880504b20a7c11381890ece00ac38b844100ee0e9c1da80f5070a207c185839107e2214418c815f0f3901de201877d05ae07540f0830b0f3a2e540af807709f61b4c1eb82cf03721bba0c4c459104e00ac0c48716844f0b84197833304ea206a0c4c15d03360fd414f8259082e11d429083a7061612dc0c482f882cf112c17085e2826304c4170865481df0784379888503c2059c07782f683bf25ac0ebc0831279070e04781d68087070c0258043143e0af450341cd8cda11143424191808a071c0d1819104b21c240cc876e8157000c2c685730c6218040ef861a807b073401e400581560c0420886b104f60c9c150822700090c9e180827e81570e7418080aa86430e7413b41f1860200120cfc12b111a00ac02f8659033e1c1a02fc12b00be223401586fe80bf112c0cb803f09f204ac221874c80bb017c02e86f8807f00ac01f41b1836207c45b2823f13850c6e18d865684af136c08382568637112c32c431188961812187c3db069607ca184c24b030906360c684bd106d01462158051094d0c1e396845281270fdc04942fd90b2215c21342f788061cda067c0cf05f90676095819d0e221d6c0cc87bc85df00ac38a42eb881a0464118401d853e007206ec02b0e15005600a80dc836b06d4175823f047625ba175cafd048e25aa174c2eb06410b56424844c81f70cdc1fc80fb10890b463d4844b0fc509b608b875f089906d60da897280e30e6c03840cf86f609b406787c684af08c412b42a98ed206643e641f583ea08dc122896a85031f1c13cc4430fad076e34c866303b619ca12ac807088a1eea109c63d0d1107d657b823f12d107c6123823b137d0216535896f010a2aaa0f7c44b0cc502a626f80a9047a02920f1c6810d360864345412b8056078a054c0a915aa02a42888a58803b0c3400e405980b2231a066c0cd0d91005609c8015025629fa0f3c19703e1078e005803e83432da41b08b2a802f0ecc00b419d833a1c0c0d086fa83bf00dc12c8a3683b30e3414041d7810a2a9a0e7c0630556227204dc0910136086401841958042095c1304193853a2222077c403032603bc0ca41c78f621f6412c87c083770fd41e4889e835f1ff410187f4820710f40c640ab8a6202aa015c103005622bc080402b90da00aa0bdc1e3117d05e642982030bf505163c487968237000c01c411191de1f52081c1af0203011428c40ef85aa2fa416840e7849e1c1206ec01514e102e621981de8157) (ReplayFast.packedGroup 6 0xbe1da80a102020b8400083550056000c01780690162166c53c8a93152e2a0c09c812901b6047a04ec09d0ee2028610d8100813b0e741da83c081370fd4081409585220982022c0450221022602285b880f301142f1407586ee0982038cae116e20bb45b6406f85420832036c1d1041901ae01c831a80bf09f4106405d8972083202cc1fd04c1015e280820c80ab255417689cc80430084130401d803a0baa029c01d0905013600e83e080870fd40bb403f95822bcc04489c4806f011403740358636066402f40278536050c01340258402098200ec41d083e0f9c20d83e9000602dc27b806b05f9005e022801707a60c9c1fb8403003a1d9c1fb84030d1d00761fb8401004a201430283ff02220f4400e881b0f4a07ac0fd8823066a00da00ec3f7004a10044028605003a05741ff8111066206bc4524025804a0fdc2fd4025804a00741fb83ff02220f4401a87a503d61e1c0fd80df175a13a41e78861006e0cd43ec4035804a00d41fb83ff02220cc40bc8037853600740ae83eb0d6500d61fb87d0804b0fdc20088f2802f00741fb83ff0222100c20083eb07a2124c00b80250ff21d6c0ae80350d660cc419a880903d6203201ac7f303f6080c3d28808804b005c1fb84010926100c1e880250eae1d9c3b08755061a00d415284e309e60a8c238876e806b07ec10187a50ed5009610683f707fe044401a8331004a00740ae80170802124c1f5830d08ea0fdc238844b038d00d61fb85fb041a0fdc09183f7003a05742008493006a0e6c1fb83d107fe04441f5827103f61acc19a8762806b0fdc00e8025061a0574200849307fe044420183eb072a06a40fd80f70d66239c05c835f06ae2cd2012c01d002e0fdc200849307fe04441f583d10c0a1fd40128331066a206c0f58822804b057435981fb04061e9440d401787ee1004249801d07fe0444015840307d6005c01a803f008600dc30287671036204401286ef026a1f2a021c4930ff21d6c404815d10ee1acc25484e303f60a9c03186cb0916067445886ec806f0fdc1ff8111002e00d401f8403006e1a3a01fc331066a20a201bc01d07ee1004249815d041a06ec32a403587ee10041e883a1111e0b8a00bc3f70802005c17140258ece0d341d582a7026e23c200ec02b07ee1c2a000c02b01ae009400e800b00020b3427c8197006a0b7c18e8003005a01a401c80b10636152429e854d0b36116a01ac0d7004a007427c81970086016401b80ad006a17542a185d711821652012c001064a00fc02182df03e20092021c001073602cc36f82cb030900fe1918000804b000414b8070801b112c4034001807e0e6c005800105be0b741fd88a1020a20fc44b83db04560132000c0b300020034029800100ae0452006c001016600fc08284f909820f443d2824f00ea221a000c00109720b92000c059001607a402c839b001602cc1178001007e03dc172802d00aa0ef402e8081001a1a3406481db13b62b1457f8b2f01e218f40218024801b01b409f813d0316041412e82b7007200340e1883480db276c562808915fd015601f839b05ca00b402c800b016608bc000806d020a097415b808100aa088416880e300f201cc562406d801602cc172802d00b208bc26083d10f4a0adc040808700aa088202ecb6b16ce017409f40018002002c02b81e900b3035c00e82e480af002c059803f073600ac06b82e1015a020406284f907ee065c082810b04ba00dc01a81531146000c2a181c10071014e1cd816501ce0972000c39b007e02cc08a8001020a059412e80e7073600fc000883f07ba042c08a800b016603dc203833f05ca12e402981c50135015602c80510d190036006813f124e264c4b880551285014e10b80528003085c01f800b005613041e887870f4a041c02b800080a7014c0d883bd04e6017409f806c80a701e40504001812a0b9403f831b049e000c0298000812b2f041794057807e13041e88787020e1e9408a800b0166101c19f82e1056e12e402b82f303b6110c0f1405780ae0884346806d938a08fc5b840578056066c04a89af018e28c201fc39b078a2e9401f83e507360f1412683c10016141c087806d04560cdc114872100ae04640ad8733058e09bc13e817f022607ec06f819700820bbc301806102d612c41d588430f861114338406d87360f1412688a8807f0e6c061809d08120f0401f80751146002c0a9403f807e0b7c17084510736002c061809d01ae00ac0cb806d01aa020401b80350baa000c01c831b0cde058c2d7403f8736030c01f83c101ae028c172801d00e902a63ed874903ba1e12051c39b04e20f6c00580c3013a1024026c07b05b100fe22e839b013a10240cb83c5049e07ec005802b0782035c02683b901be045400e8be905ca0b6410780bd007e02c429b814f0a91027604e8112814328d44e280a116e1024e0e4887311d101d622e83b880bb09ac0d0404f85be028a020c6050896175201ac3110056008c01581e109f2065c0ae80410a3e000c01a80b1013e166c1568a9304d204e2020c15d09f2065c1cd804f01be09740fd82ad00c20102027c15d0082047410640418896153a01fc02b015a000c016807b00d200e201bc04109f200741728879065e02b40f080f703d600ac19f803704ae167a01bc03f006e06f436c403f8e92112c3b24037806e228c04983a7007e))) (q (q (ReplayFast.packedGroup 6 0x1341948b71006a2d9a026cb6516de01344e14045813a051404980388003022c01d8255006e025c2e281e5007600ac000859f01aa01ec02d806d05d202cc5b08b71008a08a45b3407b80f612a425a84450e86033c33940d580760ad4124800316d20c945b880b3057a002456140978b8a014c38c8037005600042cf8161088a001c3a186730dc6026421d809681a3078443740af824e02ba00bc03b03b200942ea4009802e0022013c02703a9010e0138042819f009c0c040cd804e0b52065c02701a1031601381668033009c00c40c3804e068a05ec027026502e601381ce815f009c43a40a3804e0ab204dc0270511026601385b6812f009c4584089804e0552043c0270e01020e013860280f7009c2264079804e025a035c10b001101a6013816c80a3009c04c4049804e061a01ec03d00f20144490403d925201a4547403580f201344f34033914e009e0cb800983c20022011c5d7042618f4066401b811202ba004c00903ea006a004c05300110056019809a8013030c0048023017a00ac00a803d006a175c2ea84430b3e1f1c3e28331004d00f6011886f006b11140114015834a008a004c0ab001200dc01180bd002a01d42228676802b005400480370076008c05e84430d261a2401a80c4802b0024011802b0636110c098400980122e9401d80bd006e08bc015819b002a01ac5ab8049007901ae015819b006e00ec03c807b157e2bc45a98083056e028a01ec02b03362aec5a88aed056e020c5424009806e021c00480f3007a005402480e4807b00ac01b8087001203cc0cd803b017a11e40728045007a26ca011c005019602e40158023017201ac0d580b900d6076400680b900d602ec01b80b911820c42065c00b017302e406185d6817302e4002867c817302e405e80050056066c03982bb0fae1c343e98331004e175401b8035045e2aea05cc0050e9902ce18683150001013e02781008137060c080407f837e0402035c4f90201017e1fd8100803713040804017820206b4166805e802b005400b802b000a067c00d8298808f01ac34440178056066c00ac00316b5002e225800182021f34000881d002a01d441086df008e002c0158197104a1da42cf86990666057400b803b100e01cc0a586d5114617140c6809b0de20a7c05c40178c0a009405940158202000440e8017002a1fdc065803b100e00ac2cf87cd0d32002c3b4807f00e621a40a581410daa072c04581e51585005e08080cb0056167c0a481010d3200ec4038017000220743e6817d03aa01cc378814b073e1b5447680f101160794040886281970404000881d0c0a0094015859f002e002c3b4815d0d3202ce30280b30b3d031e0028714815f02bc46940b381660ab2062c1010dbe08bc5ab40c38e360402059c1e70b3d02b601d822880cf00ec03f405580ce02cc02a80c3007a02b44ad40c396f60bb4571405580a2012402a40b38166014402489d08167279c01e8b7e80cf027c0fc8067016502f636f8100817300740c740b785360fb418b405980b2210a059cae717260bb45c740ad93c20bb44f340ab800a1c62052ca93152a0bb452d405f840e017a051ca87045a2a14026802d123502860128224813f27ac0fb895e813b027457e8b05009a25ba04ec09d00d201e44b9409d92d60144580409380a201e40ef408d938a01345b3408989be0134052407b846a098203cc23b04c101de11c826080d308f4130406784860982028c24704c1013611f8260809309041304045846e098201ec24504c100d610c826080670c0c106402f85fe083200ec4110419006e0cd8034802f04ac154401583fe0982007c07704c1001600781e10009003e0078045000d003e0078017006e003c1fb88c2801f00cc022812d005e00ac00e83dd002a0f14007810b020e13043c3803c801f01140178033025a00ac00784c100a600f2007c045025a00ac00a83c5003a0f74019802f107e00f40228015078a00741ee883f032e04b4015815b0066228c017807b001e07ec0e0801b04c208ac028401b80560114451800f038200cc03d8015077e0b7c170824b003610dc02488be803700ac001859b0072088c2a5400f808a00bc0078194802b011400e802f00660f7c07b842107360e740268015013e0eec16b827f0036085418f82cb032901460da8051056602340c48068802b0134260804511460e74015810b0212000c0168065024a094c1708014809b0114096839b005e00cc015803c803b00742118baa803b014c022812d006600bc015840d078a2eac01e833d084a1304026801d04ee042c0ca82af04290116019809d00ce2e9402240678056024c0e480e8808b00cc2388003005e00ac451809f077a014c01e88650036166c0338a6f15062a5c549838302dd00f600180450ec6048c01e870b00f2022419a8226813f00ac08780eb00a70004080400582020014029817a80d7112c2eb401581fa0052029c10107ee014c162815280a704041fb802b005e0004206847102d2014a034c261056605bc067820506ee01aa00ac01501da1b82002c02b02020284170800500d202c2002c10101420b8416f8005000200ac0f780030b360854549809f027209a454640a18a62096a04ec0f7005f0ed401780cb03da00bc1da83c3005603ac001802f013a0ed4206829702a2099c092857f007a0c1c127808d0299) (ReplayFast.packedGroup 5 0x3e00081d90bae175414d84430d8e02e400e4007800600140048007001e0044140800103b2175c2ea81a7175a138c27980130f5e1f3427a87c88027110c5cb87b304b21f6a008c0010156001400885d4800f000405580050baa001c008c20304be110c3d74007800e069c0098010800f0024140400381560014001828f000e02540db40078002175401280090f8e069c00380108007000405585d5004a002406380030f8e1ebc0d387c90022005435e800f057e210a00ac0010baa026c0ae81e10e85004600087c90bb6175406386e301c2020c04484b300b6006435e80570b89000e00080ab0baa009400281b7002600042ea8025018e004404d815d0886000a008c0010baa009400881a7002a003c14640158002175402c84e5071e22cc37240138002175406384430dd219f407080328023002413c400d8bae02dc2544009818e006c0ae8021001a0044050800880230024010800d0036031c00881a50042003403a80c700360094013833102ba0014009868b0ca60564057809b01be191c09d804e80270084006801b018e0046030815d00290036000802100360014063800d039a00140d9801106620fcc222829b02ba001409a86b30ca6080c3db868280230764023400d83b2006c06380090022175c22281d90bae0014006401180c20fcc0ae829b00e6021c24084b709da014403c809900860b04161804b043a007c23080290022004c15588548043014c055401b8036007600281e101761d3200dc44501a1005601280a2801f007400a400980020102001c1e10e99000600080370076014c00280030012108401780c1078a0ba40358054801300040018053004600dc010821103e5000e18283208003000401b802c800300dc01d8229006e003c18280050076014c060832500ba00040018008801f0004010802303e6094401d8037015a01f400d800f0a6d008e01580650003228c0004021856200dc03782af0076000c01680b104520014004400f856e046a000c00503c20002004c2e9001e008c0598b8d170601dc4f54001806e00b401a803b0002079401e82b7056a000c010803900120294038809f0122023c1868b068043008401e80030076092401a800103ca032401f832b15e900f601a81e5007600f40648045045200fa022c03b016900fe0468b70807b00ec02280350002079406985d7007a0174033830d007d0116114800e807b032401d80010452003c06985270b7900d601d8324804300b401d8035000208a416681e50042027415b803d01920cb4026403d815a00b401e4035807602b401a80c9005a008415b8081007b011401e8084806b00040f2802d013a)) (q (ReplayFast.packedGroup 3 0x17540f08163001e001c33c800d0e91003e0008163000a175433e874d001b0574460800f0bad001e000833302c60784006815d10dd000e00180a7079a001c0d38010801b00042ea8069001e0032008c005000602ac1e680c703c2087c00980110db21d343a480c50e45004e063864d0cf2055c2a080c9022e0064065401180021754030815d000a22ec25483cf096a003c2eb829b01320fd41a783330151003e00085d5002e028a003c0010baa00240638783000a07840af87d70cee1d1c01883ef00c222ec05e80c3019a12a441784b5091e033c0248bd10bae02fc02f807e8007001c0018005018e004400780150d79) (ReplayFast.packedGroup 2 0x530056000c22280070056031c00281d900121a64000880711820072004c0530056112c00140078056014c0018005000d00060008604800f11140054003800202ac2ea8009018e000c00386c103c2018c33b800d0e8d001e0638001034e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16649 : (runProg 6 (evenMask 217) (s16649,get4 s16649 0) p16649).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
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
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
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
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h64 h69 h76 h79 h84 h96 h108 h112 h116 h120
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u71 (R u69 Z318 69) 71)
  have u87 := (R u71 (R u69 Z325 69) 71)
  have u103 := (R u71 (R u69 Z326 69) 71)
  have u80 := (R (R (R (R (R Z809 u72 72) u76 76) u79 79) u96 96) u112 112)
  have u20 := (R u84 Z970 84)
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
  have u128 := (R u64 Z3264 64)
  have u70 := (R u71 (R u69 (R u65 Z221 65) 69) 71)
  have u77 := (R u71 (R u69 (R u65 Z231 65) 69) 71)
  have u85 := (R u71 (R u69 (R u65 Z232 65) 69) 71)
  have u101 := (R u71 (R u69 (R u65 Z233 65) 69) 71)
  have good : Claims4 f s16649 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5794,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1726,(R Z6896 u70 70),Z1726,Z1726⟩,(R u121 Z3056 121),(R u69 Z4548 69)⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),(R Z6284 u77 77),(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,⟨(R u7 Z1986 7),(R Z7113 u85 85),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3433,(R Z4848 u76 76)⟩,⟨⟨(R u84 Z1002 84),(R Z6718 u70 70),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u126 Z2382 126),(R (R Z7472 u80 80) u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3754,(R Z5341 u96 96)⟩,⟨⟨Z1358,Z6805,Z1358,Z1358⟩,⟨Z2719,(R Z7810 u116 116),Z2719,Z2719⟩,(R u69 Z4216 69),(R Z5515 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5846 u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1788,(R (R (R Z6944 u70 70) u80 80) u116 116),Z1788,Z1788⟩,(R u126 Z3207 126),(R (R u69 Z4660 69) u112 112)⟩,⟨⟨(R Z621 u5 5),(R Z6428 u101 101),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R u121 Z2115 121),(R Z7192 u80 80),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3525,Z4927⟩,⟨⟨(R Z1049 u5 5),Z6741,(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨(R (R Z2450 u79 79) u112 112),Z7590,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,Z3835,Z5414⟩,⟨⟨Z1401,(R (R Z6823 u85 85) u101 101),Z1401,Z1401⟩,(R u126 Z2815 126),(R u69 Z4296 69),Z5576⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z6028,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨Z1830,Z7043,Z1830,Z1830⟩,(R u64 (R u62 Z3265 62) 64),(R Z4745 u76 76)⟩,⟨⟨(R u7 Z719 7),Z6504,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z2212 u44 44),Z7262,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3595,(R Z4986 u96 96)⟩,⟨⟨(R u7 Z1137 7),Z6759,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2576,(R (R Z7658 u85 85) u116 116),Z2576,Z2576⟩,(R (R Z3997 u76 76) u96 96),(R Z5435 u96 96)⟩,⟨⟨(R (R Z1497 u77 77) u85 85),(R Z6850 u101 101),(R (R Z1497 u77 77) u85 85),(R (R Z1497 u77 77) u85 85)⟩,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R u69 Z4380 69),(R Z5630 u96 96)⟩⟩,⟨⟨⟨Z456,Z6192,Z456,Z456⟩,⟨(R Z1897 u5 5),(R (R Z7070 u80 80) u85 85),(R Z1897 u5 5),(R Z1897 u5 5)⟩,Z3353,(R Z4803 u76 76)⟩,⟨⟨Z882,(R Z6648 u116 116),Z882,Z882⟩,⟨(R u108 Z2282 108),(R (R Z7368 u77 77) u116 116),(R u108 Z2282 108),(R u108 Z2282 108)⟩,Z3689,(R Z5236 u96 96)⟩,⟨⟨(R u57 Z1248 57),(R Z6780 u80 80),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2632,Z7773,Z2632,Z2632⟩,(R (R u69 Z4072 69) u96 96),Z5486⟩,⟨⟨Z1592,(R Z6869 u101 101),Z1592,Z1592⟩,(R u121 Z2964 121),(R (R u69 Z4456 69) u96 96),Z5672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5805,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1752,(R (R Z6919 u70 70) u77 77),Z1752,Z1752⟩,(R u108 Z3107 108),(R u69 Z4592 69)⟩,⟨⟨Z551,(R (R Z6304 u80 80) u85 85),Z551,Z551⟩,⟨(R u7 Z1995 7),(R Z7146 u101 101),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3449,(R (R Z4869 u76 76) u112 112)⟩,⟨⟨(R u84 Z1010 84),(R Z6724 u70 70),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u126 Z2394 126),Z7491,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3782,(R Z5348 u96 96)⟩,⟨⟨Z1365,Z6809,Z1365,Z1365⟩,⟨(R (R Z2744 u54 54) u61 61),Z7824,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R u69 Z4236 69),(R Z5520 u96 96)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5858,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R Z6973 u70 70) u85 85),(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R (R Z1813 u67 67) u97 97) u103 103)⟩,Z3211,(R u69 Z4688 69)⟩,⟨⟨Z653,Z6448,Z653,Z653⟩,⟨(R (R Z2160 u44 44) u58 58),(R (R Z7196 u80 80) u101 101),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,Z3563,(R Z4953 u96 96)⟩,⟨⟨Z1082,(R Z6746 u116 116),Z1082,Z1082⟩,⟨Z2463,Z7602,Z2463,Z2463⟩,Z3841,Z5421⟩,⟨⟨Z1413,Z6832,Z1413,Z1413⟩,Z2836,(R (R u69 Z4320 69) u96 96),(R Z5589 u96 96)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z6060 u70 70),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1845,Z7048,Z1845,Z1845⟩,(R u64 (R u62 Z3277 62) 64),(R Z4768 u76 76)⟩,⟨⟨(R u7 Z725 7),(R Z6528 u116 116),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u108 Z2219 108),Z7277,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3642,(R Z5022 u112 112)⟩,⟨⟨(R u7 Z1145 7),(R (R Z6764 u77 77) u80 80),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7712 u101 101),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,(R (R u69 Z4012 69) u76 76),(R Z5439 u96 96)⟩,⟨⟨(R u126 Z1535 126),Z6855,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R u69 Z4404 69),(R (R Z5634 u96 96) u112 112)⟩⟩,⟨⟨⟨(R (R (R Z490 u66 66) u73 73) u76 76),(R Z6228 u116 116),(R (R (R Z490 u66 66) u73 73) u76 76),(R (R (R Z490 u66 66) u73 73) u76 76)⟩,⟨Z1931,(R (R Z7076 u80 80) u101 101),Z1931,Z1931⟩,Z3372,(R Z4825 u76 76)⟩,⟨⟨Z908,(R (R Z6668 u101 101) u116 116),Z908,Z908⟩,⟨(R (R u108 (R Z2294 u76 76) 108) u112 112),(R Z7444 u80 80),(R (R u108 (R Z2294 u76 76) 108) u112 112),(R (R u108 (R Z2294 u76 76) 108) u112 112)⟩,Z3715,(R Z5246 u96 96)⟩,⟨⟨(R (R Z1282 u73 73) u81 81),(R Z6785 u80 80),(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,⟨(R Z2660 u116 116),(R Z7780 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R u69 Z4088 69),(R Z5493 u112 112)⟩,⟨⟨(R (R (R Z1604 u79 79) u87 87) u96 96),(R Z6876 u116 116),(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,(R u126 (R u121 Z2998 121) 126),(R u69 Z4476 69),Z5685⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z5821 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1761 u66 66) u97 97),(R (R Z6927 u70 70) u77 77),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,(R u126 (R u121 Z3156 121) 126),(R u69 Z4616 69)⟩,⟨⟨Z558,(R (R Z6328 u80 80) u101 101),Z558,Z558⟩,⟨Z2041,(R Z7158 u101 101),Z2041,Z2041⟩,Z3501,(R (R Z4883 u76 76) u112 112)⟩,⟨⟨(R (R u84 Z1020 84) u116 116),Z6731,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z2407,Z7513,Z2407,Z2407⟩,Z3801,Z5388⟩,⟨⟨Z1384,Z6813,Z1384,Z1384⟩,⟨(R (R Z2771 u85 85) u101 101),(R (R Z7842 u101 101) u116 116),(R (R Z2771 u85 85) u101 101),(R (R Z2771 u85 85) u101 101)⟩,(R u69 Z4256 69),Z5551⟩⟩,⟨⟨⟨Z262,Z5980,Z262,Z262⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),(R Z6992 u70 70),(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z1817 u67 67) u97 97) u103 103)⟩,Z3231,(R u69 Z4716 69)⟩,⟨⟨(R (R (R Z699 u70 70) u77 77) u80 80),(R Z6468 u85 85),(R (R (R Z699 u70 70) u77 77) u80 80),(R (R (R Z699 u70 70) u77 77) u80 80)⟩,⟨(R u108 Z2166 108),Z7205,(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3569,(R Z4966 u96 96)⟩,⟨⟨(R (R Z1123 u70 70) u85 85),Z6751,(R (R Z1123 u70 70) u85 85),(R (R Z1123 u70 70) u85 85)⟩,⟨(R u57 Z2509 57),(R (R Z7621 u101 101) u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3868,Z5425⟩,⟨⟨(R (R Z1443 u76 76) u96 96),Z6840,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,(R u120 Z2852 120),(R (R u69 Z4344 69) u112 112),(R Z5606 u96 96)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z6092 u70 70),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1857,(R (R Z7056 u77 77) u85 85),Z1857,Z1857⟩,Z3320,(R (R Z4777 u76 76) u112 112)⟩,⟨⟨Z774,(R Z6580 u101 101),Z774,Z774⟩,⟨(R u108 Z2224 108),(R (R Z7298 u77 77) u80 80),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3649,(R Z5038 u112 112)⟩,⟨⟨Z1182,(R Z6768 u77 77),Z1182,Z1182⟩,⟨(R Z2610 u116 116),Z7741,(R Z2610 u116 116),(R Z2610 u116 116)⟩,(R (R u69 Z4032 69) u76 76),Z5453⟩,⟨⟨(R u126 Z1546 126),Z6860,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u121 Z2955 121),(R (R u69 Z4424 69) u96 96),(R Z5641 u96 96)⟩⟩,⟨⟨⟨Z499,(R Z6244 u77 77),Z499,Z499⟩,⟨(R Z1971 u101 101),(R Z7083 u85 85),(R Z1971 u101 101),(R Z1971 u101 101)⟩,Z3385,(R (R Z4830 u76 76) u96 96)⟩,⟨⟨(R Z942 u20 20),(R Z6704 u116 116),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z7451 u80 80) u116 116),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3722,(R Z5297 u112 112)⟩,⟨⟨(R (R Z1314 u30 30) u58 58),(R Z6790 u80 80),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R Z2664 u116 116),(R Z7794 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R u69 Z4104 69),Z5505⟩,⟨⟨(R u64 Z1615 64),(R (R Z6886 u70 70) u80 80),(R u64 Z1615 64),(R u64 Z1615 64)⟩,(R u57 Z3032 57),(R u69 Z4492 69),Z5703⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z5834,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1773,(R (R Z6939 u70 70) u80 80),Z1773,Z1773⟩,(R u126 Z3199 126),(R u69 Z4636 69)⟩,⟨⟨(R Z570 u44 44),Z6368,(R Z570 u44 44),(R Z570 u44 44)⟩,⟨Z2083,(R (R Z7173 u77 77) u80 80),Z2083,Z2083⟩,Z3519,(R (R Z4888 u76 76) u112 112)⟩,⟨⟨Z1038,(R Z6736 u85 85),Z1038,Z1038⟩,⟨Z2425,(R Z7569 u85 85),Z2425,Z2425⟩,Z3824,(R Z5402 u112 112)⟩,⟨⟨Z1395,(R Z6819 u85 85),Z1395,Z1395⟩,(R u126 Z2807 126),(R u69 Z4272 69),Z5562⟩⟩,⟨⟨⟨(R Z268 u5 5),(R Z6008 u101 101),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1822,(R Z7037 u77 77),Z1822,Z1822⟩,(R Z3258 u128 128),(R Z4736 u76 76)⟩,⟨⟨(R u7 Z707 7),(R (R Z6488 u85 85) u116 116),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z2187,Z7249,Z2187,Z2187⟩,Z3579,(R Z4982 u96 96)⟩,⟨⟨(R (R Z1127 u70 70) u85 85),Z6755,(R (R Z1127 u70 70) u85 85),(R (R Z1127 u70 70) u85 85)⟩,⟨(R u121 Z2538 121),(R (R Z7641 u85 85) u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,(R (R u69 Z3984 69) u76 76),(R Z5431 u96 96)⟩,⟨⟨(R (R Z1469 u30 30) u61 61),Z6845,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R (R Z2877 u87 87) u103 103),(R u69 Z4364 69),(R Z5616 u96 96)⟩⟩,⟨⟨⟨(R u1 Z398 1),(R Z6164 u116 116),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1879,(R Z7063 u77 77),Z1879,Z1879⟩,Z3333,(R (R Z4792 u76 76) u112 112)⟩,⟨⟨(R u1 Z814 1),Z6600,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2241,(R Z7323 u77 77),Z2241,Z2241⟩,Z3668,(R Z5209 u96 96)⟩,⟨⟨(R u120 (R u84 Z1221 84) 120),(R (R Z6773 u77 77) u101 101),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z2619,Z7753,Z2619,Z2619⟩,(R u69 Z4056 69),Z5472⟩,⟨⟨Z1557,Z6864,Z1557,Z1557⟩,(R u121 Z2960 121),(R (R u69 Z4440 69) u96 96),(R Z5648 u96 96)⟩⟩,⟨⟨⟨Z519,(R Z6260 u77 77),Z519,Z519⟩,⟨(R (R Z1975 u70 70) u101 101),(R Z7093 u116 116),(R (R Z1975 u70 70) u101 101),(R (R Z1975 u70 70) u101 101)⟩,Z3422,(R (R Z4834 u76 76) u96 96)⟩,⟨⟨(R u84 Z997 84),(R Z6714 u70 70),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z2345 u77 77) u101 101),(R (R Z7466 u80 80) u116 116),(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,Z3739,Z5317⟩,⟨⟨Z1337,Z6795,Z1337,Z1337⟩,⟨(R (R Z2688 u20 20) u56 56),(R Z7801 u116 116),(R (R Z2688 u20 20) u56 56),(R (R Z2688 u20 20) u56 56)⟩,(R u69 Z4196 69),(R Z5511 u96 96)⟩,⟨⟨(R u1 Z1672 1),(R Z6892 u70 70),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z3046 121),(R u69 Z4524 69),Z5759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5797 u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1729,(R (R Z6899 u70 70) u116 116),Z1729,Z1729⟩,(R u121 Z3057 121),(R u69 Z4552 69)⟩,⟨⟨Z547,(R (R Z6288 u77 77) u116 116),Z547,Z547⟩,⟨(R u7 Z1990 7),(R (R Z7116 u85 85) u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3443,(R Z4858 u76 76)⟩,⟨⟨(R u84 Z1004 84),(R (R Z6719 u70 70) u85 85),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u126 Z2384 126),(R (R (R Z7477 u80 80) u101 101) u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3756,(R Z5343 u96 96)⟩,⟨⟨Z1362,(R Z6806 u85 85),Z1362,Z1362⟩,⟨Z2735,(R Z7815 u116 116),Z2735,Z2735⟩,(R u69 Z4224 69),(R Z5516 u96 96)⟩⟩,⟨⟨⟨Z141,(R Z5848 u112 112),Z141,Z141⟩,⟨Z1790,(R Z6950 u70 70),Z1790,Z1790⟩,(R u126 Z3208 126),(R Z4665 u112 112)⟩,⟨⟨(R Z623 u5 5),Z6432,(R Z623 u5 5),(R Z623 u5 5)⟩,⟨(R u121 Z2121 121),(R Z7193 u80 80),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3527,(R Z4930 u112 112)⟩,⟨⟨Z1076,(R Z6742 u101 101),Z1076,Z1076⟩,⟨(R (R (R Z2451 u79 79) u103 103) u112 112),(R Z7595 u116 116),(R (R (R Z2451 u79 79) u103 103) u112 112),(R (R (R Z2451 u79 79) u103 103) u112 112)⟩,Z3837,(R Z5418 u96 96)⟩,⟨⟨Z1406,(R Z6824 u85 85),Z1406,Z1406⟩,(R u126 Z2816 126),(R u69 Z4308 69),Z5577⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z6040 u70 70) u77 77),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1831,Z7044,Z1831,Z1831⟩,(R u64 (R u62 Z3267 62) 64),(R Z4746 u76 76)⟩,⟨⟨(R u7 Z720 7),Z6508,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z2213 u44 44),(R Z7263 u116 116),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3596,(R Z4987 u96 96)⟩,⟨⟨(R u7 Z1139 7),Z6761,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7659 u85 85),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,(R (R (R u69 Z4000 69) u76 76) u96 96),(R (R Z5436 u96 96) u112 112)⟩,⟨⟨(R (R Z1498 u77 77) u85 85),Z6851,(R (R Z1498 u77 77) u85 85),(R (R Z1498 u77 77) u85 85)⟩,(R (R u120 (R Z2929 u116 116) 120) u128 128),(R u69 Z4392 69),(R Z5631 u96 96)⟩⟩,⟨⟨⟨Z459,Z6200,Z459,Z459⟩,⟨Z1924,(R Z7072 u80 80),Z1924,Z1924⟩,Z3355,(R (R Z4806 u76 76) u112 112)⟩,⟨⟨(R u84 Z901 84),Z6652,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R u108 Z2289 108) u112 112),(R Z7372 u77 77),(R (R u108 Z2289 108) u112 112),(R (R u108 Z2289 108) u112 112)⟩,Z3707,(R (R Z5240 u96 96) u112 112)⟩,⟨⟨(R u121 Z1265 121),(R Z6782 u80 80),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2651,(R Z7776 u101 101),Z2651,Z2651⟩,(R u69 Z4076 69),Z5487⟩,⟨⟨(R (R (R Z1600 u79 79) u87 87) u96 96),(R Z6871 u101 101),(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,(R u126 (R u121 Z2992 121) 126),(R (R u69 Z4464 69) u96 96),(R Z5673 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5810,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1755,(R (R (R Z6920 u70 70) u77 77) u85 85),Z1755,Z1755⟩,(R (R Z3119 u116 116) u128 128),(R (R u69 Z4596 69) u112 112)⟩,⟨⟨Z552,(R Z6308 u80 80),Z552,Z552⟩,⟨(R u7 Z1996 7),Z7147,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3469,(R Z4875 u76 76)⟩,⟨⟨(R u84 Z1013 84),(R (R Z6725 u70 70) u101 101),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z2401,(R Z7503 u85 85),Z2401,Z2401⟩,Z3793,(R Z5350 u96 96)⟩,⟨⟨Z1366,Z6810,Z1366,Z1366⟩,⟨(R Z2766 u101 101),(R Z7825 u116 116),(R Z2766 u101 101),(R Z2766 u101 101)⟩,(R u69 Z4240 69),Z5524⟩⟩,⟨⟨⟨(R Z166 u20 20),Z5859,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R (R Z6980 u70 70) u85 85) u116 116),(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R (R Z1814 u67 67) u97 97) u103 103)⟩,(R u64 Z3219 64),(R u69 Z4696 69)⟩,⟨⟨Z654,(R Z6452 u85 85),Z654,Z654⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7197 u80 80),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3564,Z4956⟩,⟨⟨Z1088,(R Z6748 u77 77),Z1088,Z1088⟩,⟨(R u64 Z2464 64),(R Z7603 u116 116),(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3854,Z5422⟩,⟨⟨(R u84 Z1422 84),(R Z6833 u101 101),(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2839,(R u69 Z4324 69),(R (R Z5591 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z6068 u70 70),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u108 Z1846 108),(R Z7051 u116 116),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u64 (R u62 Z3280 62) 64),(R Z4769 u76 76)⟩,⟨⟨Z764,Z6536,Z764,Z764⟩,⟨(R u108 Z2220 108),(R (R Z7294 u77 77) u80 80),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3644,Z5027⟩,⟨⟨(R u7 Z1146 7),(R Z6765 u77 77),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2596,Z7734,Z2596,Z2596⟩,(R (R u69 Z4016 69) u76 76),(R Z5441 u96 96)⟩,⟨⟨(R u126 Z1536 126),Z6856,(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u121 Z2950 121),(R u69 Z4408 69),(R (R Z5636 u96 96) u112 112)⟩⟩,⟨⟨⟨(R (R Z491 u66 66) u73 73),Z6232,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,⟨Z1937,(R Z7077 u80 80),Z1937,Z1937⟩,Z3378,(R (R Z4826 u76 76) u96 96)⟩,⟨⟨(R (R Z915 u66 66) u81 81),(R Z6672 u101 101),(R (R Z915 u66 66) u81 81),(R (R Z915 u66 66) u81 81)⟩,⟨Z2295,(R Z7445 u80 80),Z2295,Z2295⟩,Z3716,(R Z5261 u112 112)⟩,⟨⟨(R (R Z1310 u30 30) u58 58),(R Z6786 u80 80),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R Z2661 u116 116),Z7781,(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R u69 Z4092 69),Z5497⟩,⟨⟨(R (R Z1605 u79 79) u87 87),(R Z6881 u116 116),(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,Z3018,(R u69 Z4480 69),Z5686⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z5822 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1762 u66 66) u97 97),(R (R (R Z6930 u70 70) u77 77) u116 116),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,(R u126 (R u121 Z3157 121) 126),(R u69 Z4620 69)⟩,⟨⟨Z560,(R Z6340 u80 80),Z560,Z560⟩,⟨(R Z2055 u56 56),(R (R Z7161 u101 101) u116 116),(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3503,(R (R Z4884 u76 76) u112 112)⟩,⟨⟨(R (R u84 Z1021 84) u116 116),(R Z6732 u77 77),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z2412,(R Z7516 u101 101),Z2412,Z2412⟩,Z3805,Z5395⟩,⟨⟨Z1389,Z6815,Z1389,Z1389⟩,⟨(R u126 (R u120 Z2800 120) 126),(R Z7846 u116 116),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,(R u69 Z4260 69),Z5558⟩⟩,⟨⟨⟨Z263,(R Z5984 u85 85),Z263,Z263⟩,⟨Z1818,(R Z6994 u70 70),Z1818,Z1818⟩,Z3254,(R u69 Z4720 69)⟩,⟨⟨(R (R (R Z700 u70 70) u77 77) u80 80),(R (R Z6472 u85 85) u101 101),(R (R (R Z700 u70 70) u77 77) u80 80),(R (R (R Z700 u70 70) u77 77) u80 80)⟩,⟨Z2171,Z7220,Z2171,Z2171⟩,Z3570,Z4971⟩,⟨⟨(R Z1124 u85 85),(R Z6752 u85 85),(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨(R u57 Z2512 57),(R Z7622 u101 101),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3875,Z5427⟩,⟨⟨Z1447,Z6841,Z1447,Z1447⟩,(R u120 Z2853 120),(R u69 Z4348 69),(R Z5607 u96 96)⟩⟩,⟨⟨⟨(R u7 Z343 7),(R (R Z6096 u70 70) u116 116),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u108 Z1859 108),(R Z7059 u77 77),(R u108 Z1859 108),(R u108 Z1859 108)⟩,Z3322,(R Z4783 u76 76)⟩,⟨⟨Z777,Z6584,Z777,Z777⟩,⟨(R u108 Z2225 108),(R (R Z7300 u77 77) u80 80),(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3651,(R Z5040 u112 112)⟩,⟨⟨Z1184,(R Z6770 u77 77),Z1184,Z1184⟩,⟨(R Z2612 u116 116),(R Z7746 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,(R (R u69 Z4036 69) u76 76),Z5455⟩,⟨⟨(R Z1547 u96 96),(R Z6861 u116 116),(R Z1547 u96 96),(R Z1547 u96 96)⟩,(R u121 Z2956 121),(R (R u69 Z4428 69) u96 96),(R Z5642 u96 96)⟩⟩,⟨⟨⟨Z503,(R (R Z6248 u77 77) u85 85),Z503,Z503⟩,⟨(R (R Z1972 u70 70) u101 101),Z7084,(R (R Z1972 u70 70) u101 101),(R (R Z1972 u70 70) u101 101)⟩,Z3386,(R (R (R Z4831 u76 76) u96 96) u112 112)⟩,⟨⟨Z943,Z6708,Z943,Z943⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7458 u80 80),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3733,Z5309⟩,⟨⟨Z1322,(R (R Z6791 u80 80) u116 116),Z1322,Z1322⟩,⟨Z2665,Z7795,Z2665,Z2665⟩,(R u69 Z4116 69),Z5508⟩,⟨⟨Z1623,(R Z6887 u70 70),Z1623,Z1623⟩,(R u57 Z3033 57),(R u69 Z4496 69),Z5723⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5841 u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1779,(R (R (R Z6940 u70 70) u80 80) u101 101),Z1779,Z1779⟩,(R u126 Z3204 126),(R u69 Z4644 69)⟩,⟨⟨Z609,(R Z6404 u85 85),Z609,Z609⟩,⟨(R u57 Z2086 57),(R Z7179 u77 77),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3521,(R Z4897 u76 76)⟩,⟨⟨Z1041,Z6738,Z1041,Z1041⟩,⟨Z2427,(R Z7571 u85 85),Z2427,Z2427⟩,Z3825,Z5404⟩,⟨⟨Z1397,(R Z6820 u85 85),Z1397,Z1397⟩,(R u126 (R u120 Z2809 120) 126),(R u69 Z4276 69),Z5565⟩⟩,⟨⟨⟨(R Z269 u5 5),Z6012,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1824,(R Z7038 u80 80),Z1824,Z1824⟩,(R Z3259 u128 128),(R (R Z4738 u76 76) u96 96)⟩,⟨⟨(R u7 Z710 7),(R Z6492 u85 85),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z2189,Z7250,Z2189,Z2189⟩,Z3589,(R Z4983 u96 96)⟩,⟨⟨(R Z1128 u70 70),Z6756,(R Z1128 u70 70),(R Z1128 u70 70)⟩,⟨(R u121 Z2544 121),(R Z7645 u85 85),(R u121 Z2544 121),(R u121 Z2544 121)⟩,(R (R u69 Z3988 69) u76 76),(R Z5432 u96 96)⟩,⟨⟨(R (R Z1470 u30 30) u61 61),(R Z6846 u116 116),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u120 Z2908 120),(R u69 Z4368 69),(R (R Z5618 u96 96) u112 112)⟩⟩,⟨⟨⟨Z440,(R Z6172 u77 77),Z440,Z440⟩,⟨Z1885,(R (R Z7066 u77 77) u116 116),Z1885,Z1885⟩,Z3337,(R Z4799 u76 76)⟩,⟨⟨(R u1 Z817 1),(R Z6632 u101 101),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u108 Z2270 108),(R Z7343 u77 77),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3670,(R Z5215 u112 112)⟩,⟨⟨Z1235,(R Z6774 u77 77),Z1235,Z1235⟩,⟨Z2620,(R Z7761 u116 116),Z2620,Z2620⟩,(R u69 Z4060 69),Z5479⟩,⟨⟨Z1560,Z6866,Z1560,Z1560⟩,(R u121 Z2961 121),(R (R Z4441 u96 96) u112 112),(R Z5649 u96 96)⟩⟩,⟨⟨⟨(R (R (R (R Z540 u67 67) u73 73) u76 76) u79 79),(R Z6268 u77 77),(R (R (R (R Z540 u67 67) u73 73) u76 76) u79 79),(R (R (R (R Z540 u67 67) u73 73) u76 76) u79 79)⟩,⟨(R Z1976 u70 70),(R Z7095 u85 85),(R Z1976 u70 70),(R Z1976 u70 70)⟩,Z3425,(R (R Z4836 u76 76) u96 96)⟩,⟨⟨(R u84 Z998 84),(R (R Z6715 u70 70) u77 77),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z2346 u77 77) u101 101),(R (R Z7468 u80 80) u101 101),(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,Z3741,Z5318⟩,⟨⟨Z1338,Z6799,Z1338,Z1338⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z7803 u101 101),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,(R u69 Z4200 69),(R Z5512 u96 96)⟩,⟨⟨Z1712,(R Z6893 u70 70),Z1712,Z1712⟩,(R u121 Z3047 121),(R (R u69 Z4528 69) u112 112),Z5766⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5800 u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1749,(R (R Z6901 u70 70) u77 77),Z1749,Z1749⟩,(R u121 Z3059 121),(R (R u69 Z4564 69) u112 112)⟩,⟨⟨Z548,(R Z6292 u77 77),Z548,Z548⟩,⟨(R u7 Z1992 7),Z7130,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3445,(R Z4867 u76 76)⟩,⟨⟨(R u84 Z1007 84),(R Z6720 u70 70),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u126 Z2391 126),(R (R Z7481 u80 80) u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3763,(R Z5344 u96 96)⟩,⟨⟨Z1363,Z6807,Z1363,Z1363⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z7821 u101 101) u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R u69 Z4228 69) u112 112),(R Z5517 u96 96)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5849 u112 112),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1791,(R (R Z6953 u70 70) u101 101),Z1791,Z1791⟩,(R u126 Z3209 126),(R (R u69 Z4668 69) u112 112)⟩,⟨⟨(R Z625 u5 5),Z6440,(R Z625 u5 5),(R Z625 u5 5)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z7194 u80 80),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3531,Z4937⟩,⟨⟨Z1077,Z6743,Z1077,Z1077⟩,⟨(R (R (R Z2452 u79 79) u103 103) u112 112),Z7596,(R (R (R Z2452 u79 79) u103 103) u112 112),(R (R (R Z2452 u79 79) u103 103) u112 112)⟩,Z3839,Z5419⟩,⟨⟨Z1407,(R Z6826 u85 85),Z1407,Z1407⟩,(R u126 Z2818 126),(R u69 Z4312 69),Z5583⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z6044 u70 70) u80 80),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1834,Z7046,Z1834,Z1834⟩,(R u64 (R u62 Z3268 62) 64),(R Z4747 u76 76)⟩,⟨⟨(R u7 Z722 7),(R Z6512 u101 101),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u108 Z2216 108),Z7275,(R u108 Z2216 108),(R u108 Z2216 108)⟩,Z3613,(R Z4989 u96 96)⟩,⟨⟨(R u7 Z1141 7),(R Z6762 u116 116),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2584 u58 58),(R Z7672 u85 85),(R Z2584 u58 58),(R Z2584 u58 58)⟩,(R (R u69 Z4004 69) u76 76),(R Z5437 u96 96)⟩,⟨⟨(R (R Z1499 u77 77) u85 85),Z6853,(R (R Z1499 u77 77) u85 85),(R (R Z1499 u77 77) u85 85)⟩,(R (R u120 (R Z2930 u116 116) 120) u128 128),(R (R u69 Z4396 69) u112 112),(R (R Z5632 u96 96) u112 112)⟩⟩,⟨⟨⟨(R (R (R Z487 u66 66) u73 73) u76 76),(R Z6212 u101 101),(R (R (R Z487 u66 66) u73 73) u76 76),(R (R (R Z487 u66 66) u73 73) u76 76)⟩,⟨Z1925,(R Z7073 u80 80),Z1925,Z1925⟩,Z3357,(R Z4812 u76 76)⟩,⟨⟨(R u84 Z903 84),(R Z6656 u101 101),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R u108 (R Z2290 u76 76) 108) u112 112),(R (R Z7375 u77 77) u116 116),(R (R u108 (R Z2290 u76 76) 108) u112 112),(R (R u108 (R Z2290 u76 76) 108) u112 112)⟩,Z3712,(R Z5243 u96 96)⟩,⟨⟨(R u121 Z1268 121),(R Z6783 u80 80),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2652,Z7777,Z2652,Z2652⟩,(R u69 Z4080 69),(R Z5490 u112 112)⟩,⟨⟨(R (R Z1602 u79 79) u96 96),(R (R Z6872 u101 101) u116 116),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,(R u126 (R u121 Z2996 121) 126),(R (R u69 Z4468 69) u96 96),Z5679⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z5812,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z1759 u97 97),(R (R Z6923 u70 70) u77 77),(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u126 (R u121 Z3151 121) 126),(R u69 Z4600 69)⟩,⟨⟨Z554,(R Z6316 u80 80),Z554,Z554⟩,⟨(R u7 Z1997 7),(R Z7150 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3498,(R (R Z4876 u76 76) u112 112)⟩,⟨⟨(R (R u84 Z1018 84) u116 116),(R Z6728 u70 70),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z2402,(R (R Z7506 u85 85) u101 101),Z2402,Z2402⟩,Z3795,(R Z5351 u96 96)⟩,⟨⟨Z1372,Z6811,Z1372,Z1372⟩,⟨(R (R Z2769 u85 85) u101 101),(R Z7830 u116 116),(R (R Z2769 u85 85) u101 101),(R (R Z2769 u85 85) u101 101)⟩,(R u69 Z4248 69),Z5531⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),(R Z5968 u77 77),(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76)⟩,⟨(R (R Z1815 u67 67) u97 97),(R Z6983 u70 70),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,(R u64 Z3220 64),(R u69 Z4704 69)⟩,⟨⟨Z657,(R Z6460 u85 85),Z657,Z657⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z7199 u80 80),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3566,Z4957⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z6749 u80 80),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u64 Z2474 64),(R Z7612 u101 101),(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3861,Z5423⟩,⟨⟨(R u84 Z1429 84),Z6838,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R Z2848 u56 56),(R u69 Z4328 69),(R Z5597 u96 96)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R Z6080 u70 70) u101 101),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u108 Z1849 108),(R (R Z7053 u77 77) u80 80),(R u108 Z1849 108),(R u108 Z1849 108)⟩,Z3318,(R (R Z4771 u76 76) u96 96)⟩,⟨⟨Z770,Z6572,Z770,Z770⟩,⟨(R u108 Z2222 108),(R (R (R Z7295 u77 77) u80 80) u85 85),(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3645,(R Z5036 u112 112)⟩,⟨⟨(R u7 Z1148 7),(R Z6766 u77 77),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2607 u116 116),Z7738,(R Z2607 u116 116),(R Z2607 u116 116)⟩,(R (R u69 Z4020 69) u76 76),(R Z5442 u96 96)⟩,⟨⟨(R u126 Z1544 126),(R Z6857 u101 101),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u121 Z2953 121),(R u69 Z4416 69),(R (R Z5637 u96 96) u112 112)⟩⟩,⟨⟨⟨(R (R Z492 u66 66) u76 76),(R (R Z6236 u77 77) u80 80),(R (R Z492 u66 66) u76 76),(R (R Z492 u66 66) u76 76)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z7079 u80 80),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z3382,(R (R Z4828 u76 76) u96 96)⟩,⟨⟨(R Z938 u20 20),Z6680,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2310,(R Z7446 u80 80),Z2310,Z2310⟩,Z3718,Z5283⟩,⟨⟨(R (R Z1311 u30 30) u58 58),(R (R Z6787 u80 80) u101 101),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R Z2662 u116 116),(R (R Z7785 u101 101) u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R (R u69 Z4096 69) u112 112),Z5498⟩,⟨⟨Z1611,(R Z6884 u70 70),Z1611,Z1611⟩,(R u57 Z3030 57),(R u69 Z4484 69),(R Z5691 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5828,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1763 u66 66) u97 97),(R (R (R Z6934 u70 70) u80 80) u85 85),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,(R u126 Z3197 126),(R (R u69 Z4624 69) u112 112)⟩,⟨⟨Z563,(R Z6348 u80 80),Z563,Z563⟩,⟨(R u120 Z2068 120),(R Z7170 u116 116),(R u120 Z2068 120),(R u120 Z2068 120)⟩,Z3505,(R (R Z4885 u76 76) u112 112)⟩,⟨⟨Z1025,(R Z6733 u80 80),Z1025,Z1025⟩,⟨Z2413,(R Z7520 u116 116),Z2413,Z2413⟩,Z3806,(R Z5399 u112 112)⟩,⟨⟨Z1393,Z6817,Z1393,Z1393⟩,(R u126 Z2803 126),(R (R u69 Z4264 69) u96 96),(R Z5559 u112 112)⟩⟩,⟨⟨⟨Z265,Z5996,Z265,Z265⟩,⟨Z1819,(R Z7006 u70 70),Z1819,Z1819⟩,Z3255,(R u69 Z4732 69)⟩,⟨⟨(R (R (R Z702 u70 70) u77 77) u80 80),(R Z6476 u85 85),(R (R (R Z702 u70 70) u77 77) u80 80),(R (R (R Z702 u70 70) u77 77) u80 80)⟩,⟨(R u108 Z2173 108),(R Z7229 u85 85),(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3572,Z4978⟩,⟨⟨(R (R Z1125 u70 70) u85 85),Z6753,(R (R Z1125 u70 70) u85 85),(R (R Z1125 u70 70) u85 85)⟩,⟨(R u57 Z2518 57),(R Z7630 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3881,Z5429⟩,⟨⟨Z1461,(R Z6842 u101 101),Z1461,Z1461⟩,(R u120 Z2856 120),(R u69 Z4352 69),(R (R Z5610 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z389 1),Z6128,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u108 Z1862 108),(R Z7061 u77 77),(R u108 Z1862 108),(R u108 Z1862 108)⟩,Z3326,(R Z4784 u76 76)⟩,⟨⟨Z778,Z6592,Z778,Z778⟩,⟨Z2228,(R (R Z7302 u77 77) u80 80),Z2228,Z2228⟩,Z3663,(R Z5041 u112 112)⟩,⟨⟨(R (R Z1205 u20 20) u56 56),(R Z6771 u77 77),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2613,Z7749,Z2613,Z2613⟩,(R (R u69 Z4044 69) u76 76),Z5462⟩,⟨⟨Z1553,Z6862,Z1553,Z1553⟩,(R u121 Z2957 121),(R (R u69 Z4432 69) u96 96),(R Z5645 u96 96)⟩⟩,⟨⟨⟨Z514,(R Z6252 u77 77),Z514,Z514⟩,⟨(R (R Z1973 u70 70) u101 101),(R Z7089 u101 101),(R (R Z1973 u70 70) u101 101),(R (R Z1973 u70 70) u101 101)⟩,Z3388,(R (R Z4832 u76 76) u96 96)⟩,⟨⟨(R u84 Z952 84),(R Z6712 u116 116),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z7459 u80 80) u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3737,(R Z5314 u96 96)⟩,⟨⟨Z1328,Z6793,Z1328,Z1328⟩,⟨Z2668,(R Z7796 u116 116),Z2668,Z2668⟩,(R u69 Z4120 69),(R Z5509 u96 96)⟩,⟨⟨(R u64 Z1626 64),(R Z6888 u70 70),(R u64 Z1626 64),(R u64 Z1626 64)⟩,(R u57 Z3034 57),(R u69 Z4508 69),(R Z5736 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5842 u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1782,(R (R Z6941 u70 70) u80 80),Z1782,Z1782⟩,(R u126 Z3205 126),(R u69 Z4648 69)⟩,⟨⟨Z615,Z6408,Z615,Z615⟩,⟨(R u57 Z2089 57),(R Z7185 u77 77),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3522,Z4921⟩,⟨⟨(R Z1044 u5 5),Z6739,(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨Z2439,(R Z7577 u85 85),Z2439,Z2439⟩,Z3830,Z5408⟩,⟨⟨Z1398,(R Z6821 u85 85),Z1398,Z1398⟩,(R u126 (R u120 Z2812 120) 126),(R u69 Z4280 69),(R Z5570 u112 112)⟩⟩,⟨⟨⟨(R u7 Z312 7),Z6020,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1825,Z7039,Z1825,Z1825⟩,(R Z3260 u128 128),(R Z4742 u76 76)⟩,⟨⟨(R u7 Z713 7),Z6496,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z2207,Z7254,Z2207,Z2207⟩,Z3591,(R (R Z4984 u96 96) u112 112)⟩,⟨⟨(R u7 Z1132 7),Z6757,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2556 u81 81) u97 97),(R Z7653 u85 85),(R (R Z2556 u81 81) u97 97),(R (R Z2556 u81 81) u97 97)⟩,(R (R u69 Z3992 69) u76 76),(R Z5433 u96 96)⟩,⟨⟨(R (R Z1472 u30 30) u61 61),Z6847,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u120 Z2914 120),(R (R u69 Z4372 69) u96 96),(R Z5623 u96 96)⟩⟩,⟨⟨⟨Z452,(R Z6176 u80 80),Z452,Z452⟩,⟨Z1888,(R Z7068 u80 80),Z1888,Z1888⟩,Z3339,(R (R Z4800 u76 76) u96 96)⟩,⟨⟨(R u1 Z823 1),Z6636,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u108 Z2271 108),(R Z7363 u77 77),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3671,(R Z5222 u96 96)⟩,⟨⟨(R u57 Z1239 57),(R Z6776 u77 77),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2623,(R Z7766 u116 116),Z2623,Z2623⟩,(R u69 Z4064 69),Z5480⟩,⟨⟨Z1566,(R Z6867 u116 116),Z1566,Z1566⟩,(R u121 Z2962 121),(R (R (R u69 Z4444 69) u96 96) u112 112),(R Z5652 u96 96)⟩⟩,⟨⟨⟨(R (R (R (R Z541 u67 67) u73 73) u76 76) u79 79),(R (R Z6272 u77 77) u101 101),(R (R (R (R Z541 u67 67) u73 73) u76 76) u79 79),(R (R (R (R Z541 u67 67) u73 73) u76 76) u79 79)⟩,⟨(R u7 Z1981 7),Z7096,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3427,(R (R Z4837 u76 76) u96 96)⟩,⟨⟨(R u84 Z999 84),(R (R Z6716 u70 70) u80 80),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z2347 u77 77) u101 101),(R Z7469 u80 80),(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,Z3752,Z5319⟩,⟨⟨Z1341,(R Z6800 u101 101),Z1341,Z1341⟩,⟨(R (R Z2691 u20 20) u56 56),(R (R Z7806 u101 101) u116 116),(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩,(R (R u69 Z4204 69) u96 96),(R Z5513 u96 96)⟩,⟨⟨Z1723,(R Z6894 u70 70),Z1723,Z1723⟩,(R u121 Z3048 121),(R u69 Z4532 69),(R Z5772 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5801 u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1750,(R (R Z6902 u70 70) u80 80),Z1750,Z1750⟩,Z3071,(R u69 Z4584 69)⟩,⟨⟨Z549,(R Z6300 u80 80),Z549,Z549⟩,⟨(R u7 Z1993 7),(R Z7135 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3446,(R Z4868 u76 76)⟩,⟨⟨(R u84 Z1008 84),(R Z6722 u70 70),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u126 Z2393 126),(R (R Z7486 u80 80) u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3780,(R (R Z5345 u96 96) u112 112)⟩,⟨⟨Z1364,Z6808,Z1364,Z1364⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7822 u101 101),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R u69 Z4232 69),(R Z5519 u96 96)⟩⟩,⟨⟨⟨Z163,(R Z5852 u112 112),Z163,Z163⟩,⟨Z1799,(R (R Z6957 u70 70) u116 116),Z1799,Z1799⟩,(R (R u126 Z3210 126) u128 128),(R u69 Z4676 69)⟩,⟨⟨Z652,(R Z6444 u116 116),Z652,Z652⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z7195 u80 80),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3545,Z4952⟩,⟨⟨Z1079,Z6745,Z1079,Z1079⟩,⟨(R (R Z2453 u79 79) u103 103),Z7598,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,Z3840,Z5420⟩,⟨⟨Z1410,(R Z6828 u85 85),Z1410,Z1410⟩,Z2825,(R u69 Z4316 69),Z5586⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z6056 u70 70) u85 85),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1837,(R Z7047 u101 101),Z1837,Z1837⟩,(R u64 (R u62 Z3276 62) 64),(R Z4750 u76 76)⟩,⟨⟨(R u7 Z723 7),Z6524,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u108 Z2217 108),(R Z7276 u116 116),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3620,(R Z4990 u96 96)⟩,⟨⟨(R u7 Z1143 7),Z6763,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7690,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,(R (R u69 Z4008 69) u76 76),(R Z5438 u96 96)⟩,⟨⟨(R u126 Z1533 126),(R Z6854 u116 116),(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R u57 Z2941 57),(R u69 Z4400 69),(R (R Z5633 u96 96) u112 112)⟩⟩,⟨⟨⟨(R (R (R Z488 u66 66) u73 73) u76 76),Z6224,(R (R (R Z488 u66 66) u73 73) u76 76),(R (R (R Z488 u66 66) u73 73) u76 76)⟩,⟨Z1928,(R Z7075 u80 80),Z1928,Z1928⟩,Z3359,(R (R Z4813 u76 76) u96 96)⟩,⟨⟨(R u84 Z905 84),(R Z6664 u101 101),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R u108 (R Z2293 u76 76) 108) u112 112),(R (R Z7390 u77 77) u116 116),(R (R u108 (R Z2293 u76 76) 108) u112 112),(R (R u108 (R Z2293 u76 76) 108) u112 112)⟩,Z3713,(R Z5245 u96 96)⟩,⟨⟨(R u121 Z1274 121),(R Z6784 u80 80),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2658,Z7779,Z2658,Z2658⟩,(R u69 Z4084 69),(R Z5492 u112 112)⟩,⟨⟨(R (R (R Z1603 u79 79) u87 87) u96 96),Z6875,(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,(R u126 (R u121 Z2997 121) 126),(R u69 Z4472 69),(R Z5680 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5818 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1760 u66 66) u97 97),(R (R Z6925 u70 70) u77 77),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,(R u126 (R u121 Z3155 121) 126),(R u69 Z4604 69)⟩,⟨⟨Z557,(R Z6324 u80 80),Z557,Z557⟩,⟨Z2030,(R Z7156 u116 116),Z2030,Z2030⟩,Z3500,(R Z4882 u76 76)⟩,⟨⟨(R (R u84 Z1019 84) u116 116),(R Z6730 u70 70),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z2404,(R (R Z7510 u85 85) u116 116),Z2404,Z2404⟩,Z3800,Z5371⟩,⟨⟨Z1373,(R Z6812 u101 101),Z1373,Z1373⟩,⟨(R (R Z2770 u85 85) u101 101),(R (R Z7835 u101 101) u116 116),(R (R Z2770 u85 85) u101 101),(R (R Z2770 u85 85) u101 101)⟩,(R u69 Z4252 69),Z5550⟩⟩,⟨⟨⟨Z261,(R Z5972 u80 80),Z261,Z261⟩,⟨(R (R Z1816 u67 67) u103 103),(R (R Z6990 u70 70) u116 116),(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,(R u64 Z3221 64),(R u69 Z4708 69)⟩,⟨⟨Z663,(R Z6464 u85 85),Z663,Z663⟩,⟨(R u108 Z2164 108),(R (R Z7200 u80 80) u116 116),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3568,Z4965⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z6750,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2507,Z7615,Z2507,Z2507⟩,Z3866,(R Z5424 u112 112)⟩,⟨⟨(R u84 Z1435 84),Z6839,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R Z2850 u56 56),(R u69 Z4340 69),(R (R Z5601 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z6084 u70 70),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u108 Z1855 108),(R Z7055 u77 77),(R u108 Z1855 108),(R u108 Z1855 108)⟩,Z3319,(R Z4774 u76 76)⟩,⟨⟨Z771,Z6576,Z771,Z771⟩,⟨(R u108 Z2223 108),(R (R Z7297 u77 77) u80 80),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3647,(R Z5037 u112 112)⟩,⟨⟨(R u7 Z1149 7),(R (R Z6767 u77 77) u85 85),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2608 u116 116),(R Z7739 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,(R (R (R u69 Z4024 69) u76 76) u112 112),(R Z5447 u112 112)⟩,⟨⟨(R u126 Z1545 126),Z6858,(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R u121 Z2954 121),(R u69 Z4420 69),(R Z5639 u96 96)⟩⟩,⟨⟨⟨Z496,(R Z6240 u77 77),Z496,Z496⟩,⟨Z1961,(R (R Z7080 u80 80) u116 116),Z1961,Z1961⟩,Z3384,(R (R Z4829 u76 76) u96 96)⟩,⟨⟨(R Z940 u20 20),(R Z6684 u116 116),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2313,(R Z7450 u80 80),Z2313,Z2313⟩,Z3719,(R Z5296 u112 112)⟩,⟨⟨(R (R Z1313 u30 30) u58 58),(R Z6788 u80 80),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2663 u116 116),(R Z7789 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R u69 Z4100 69),Z5504⟩,⟨⟨Z1614,(R (R Z6885 u70 70) u77 77),Z1614,Z1614⟩,(R u57 Z3031 57),(R (R u69 Z4488 69) u112 112),(R Z5692 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5831,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1765,(R (R Z6937 u70 70) u80 80),Z1765,Z1765⟩,(R u126 Z3198 126),(R u69 Z4632 69)⟩,⟨⟨(R Z569 u44 44),(R Z6356 u85 85),(R Z569 u44 44),(R Z569 u44 44)⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),(R Z7172 u116 116),(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,Z3506,(R (R Z4887 u76 76) u112 112)⟩,⟨⟨Z1032,Z6735,Z1032,Z1032⟩,⟨Z2418,Z7524,Z2418,Z2418⟩,Z3823,(R Z5401 u112 112)⟩,⟨⟨Z1394,(R Z6818 u85 85),Z1394,Z1394⟩,(R u126 Z2806 126),(R u69 Z4268 69),Z5561⟩⟩,⟨⟨⟨Z267,Z6004,Z267,Z267⟩,⟨Z1821,(R (R (R Z7025 u70 70) u101 101) u116 116),Z1821,Z1821⟩,Z3257,(R Z4734 u76 76)⟩,⟨⟨(R (R Z703 u70 70) u77 77),(R Z6484 u85 85),(R (R Z703 u70 70) u77 77),(R (R Z703 u70 70) u77 77)⟩,⟨(R u108 Z2177 108),Z7248,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3574,(R Z4981 u96 96)⟩,⟨⟨(R (R Z1126 u70 70) u85 85),Z6754,(R (R Z1126 u70 70) u85 85),(R (R Z1126 u70 70) u85 85)⟩,⟨(R u121 Z2535 121),(R Z7634 u85 85),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R (R u69 Z3976 69) u76 76),Z5430⟩,⟨⟨Z1464,Z6843,Z1464,Z1464⟩,Z2862,(R u69 Z4356 69),(R Z5615 u96 96)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R Z6162 u116 116),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1867 u116 116),(R (R Z7062 u77 77) u101 101),(R Z1867 u116 116),(R Z1867 u116 116)⟩,Z3327,(R (R Z4786 u76 76) u96 96)⟩,⟨⟨Z780,(R Z6596 u116 116),Z780,Z780⟩,⟨Z2233,(R (R (R Z7305 u77 77) u80 80) u116 116),Z2233,Z2233⟩,Z3666,Z5198⟩,⟨⟨(R (R Z1207 u20 20) u56 56),(R Z6772 u77 77),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2616,(R Z7752 u116 116),Z2616,Z2616⟩,(R (R u69 Z4048 69) u76 76),Z5471⟩,⟨⟨Z1554,(R Z6863 u101 101),Z1554,Z1554⟩,(R u121 Z2958 121),(R (R u69 Z4436 69) u96 96),(R Z5646 u96 96)⟩⟩,⟨⟨⟨Z515,(R Z6256 u77 77),Z515,Z515⟩,⟨(R (R Z1974 u70 70) u101 101),Z7090,(R (R Z1974 u70 70) u101 101),(R (R Z1974 u70 70) u101 101)⟩,Z3390,(R (R Z4833 u76 76) u96 96)⟩,⟨⟨(R (R (R Z969 u67 67) u81 81) u87 87),(R Z6713 u70 70),(R (R (R Z969 u67 67) u81 81) u87 87),(R (R (R Z969 u67 67) u81 81) u87 87)⟩,⟨(R Z2342 u101 101),(R Z7461 u80 80),(R Z2342 u101 101),(R Z2342 u101 101)⟩,Z3738,Z5316⟩,⟨⟨Z1336,(R Z6794 u85 85),Z1336,Z1336⟩,⟨Z2669,Z7798,Z2669,Z2669⟩,(R u69 Z4192 69),(R Z5510 u96 96)⟩,⟨⟨(R u1 Z1663 1),(R (R Z6889 u70 70) u85 85),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z3045 121),(R u69 Z4520 69),(R Z5737 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5845 u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1787,(R (R Z6943 u70 70) u80 80),Z1787,Z1787⟩,(R u126 Z3206 126),(R (R u69 Z4656 69) u112 112)⟩,⟨⟨(R Z620 u5 5),Z6416,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R u57 Z2095 57),(R Z7189 u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3524,(R Z4924 u96 96)⟩,⟨⟨(R Z1046 u5 5),Z6740,(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u112 112),Z7588,(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R (R Z2449 u79 79) u103 103) u112 112)⟩,Z3833,Z5413⟩,⟨⟨Z1400,(R Z6822 u85 85),Z1400,Z1400⟩,(R u126 (R u120 Z2813 120) 126),(R (R u69 Z4288 69) u112 112),(R Z5571 u112 112)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z6024 u116 116),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1828,(R Z7041 u85 85),Z1828,Z1828⟩,(R Z3261 u128 128),(R (R Z4744 u76 76) u112 112)⟩,⟨⟨(R u7 Z716 7),Z6500,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z2210 u44 44),(R Z7255 u116 116),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3593,(R Z4985 u96 96)⟩,⟨⟨(R u7 Z1135 7),(R Z6758 u101 101),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2560,(R (R Z7654 u85 85) u101 101),Z2560,Z2560⟩,(R (R u69 Z3996 69) u76 76),(R Z5434 u96 96)⟩,⟨⟨(R Z1495 u85 85),Z6849,(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R (R u120 (R Z2925 u116 116) 120) u128 128),(R u69 Z4376 69),(R Z5624 u96 96)⟩⟩,⟨⟨⟨Z453,(R Z6188 u85 85),Z453,Z453⟩,⟨(R Z1893 u5 5),(R Z7069 u80 80),(R Z1893 u5 5),(R Z1893 u5 5)⟩,Z3351,(R Z4802 u76 76)⟩,⟨⟨Z864,Z6644,Z864,Z864⟩,⟨(R u108 Z2276 108),(R Z7367 u77 77),(R u108 Z2276 108),(R u108 Z2276 108)⟩,Z3675,Z5227⟩,⟨⟨(R u57 Z1242 57),(R (R Z6777 u77 77) u116 116),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2629,(R Z7768 u116 116),Z2629,Z2629⟩,(R u69 Z4068 69),Z5484⟩,⟨⟨Z1569,Z6868,Z1569,Z1569⟩,(R u121 Z2963 121),(R (R u69 Z4452 69) u96 96),Z5661⟩⟩,⟨⟨⟨(R (R (R Z543 u67 67) u73 73) u76 76),(R Z6276 u77 77),(R (R (R Z543 u67 67) u73 73) u76 76),(R (R (R Z543 u67 67) u73 73) u76 76)⟩,⟨(R u7 Z1984 7),(R Z7107 u85 85),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3428,(R (R Z4842 u76 76) u112 112)⟩,⟨⟨(R u84 Z1001 84),(R Z6717 u70 70),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u126 Z2380 126),(R Z7471 u80 80),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3753,(R Z5320 u112 112)⟩,⟨⟨Z1349,Z6803,Z1349,Z1349⟩,⟨(R (R Z2692 u20 20) u56 56),Z7809,(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩,(R u69 Z4212 69),(R (R Z5514 u96 96) u112 112)⟩,⟨⟨Z1724,(R (R Z6895 u70 70) u101 101),Z1724,Z1724⟩,(R u121 Z3055 121),(R u69 Z4536 69),Z5791⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16649 ok16649)
