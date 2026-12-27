import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s32647 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8264916047727113371672) (lf 155653) (lf 155653)) (node (lf 12215181474) (lf 1008905281033994292) (lf 12215181474) (lf 12215181474)) (node (lf 5436465227) (lf 123153356161114) (lf 5436465227) (lf 5436465227)) (node (lf 2007221) (lf 134705073471582) (lf 2007221) (lf 2007221))) (node (node (lf 139271) (lf 83569729634328) (lf 139271) (lf 139271)) (node (lf 11216124826914795126800) (lf 100064014680118) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 8191327264458147414166) (lf 1103473177297993736) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3211529) (lf 972862189290061850) (lf 3211529) (lf 3211529))) (node (node (lf 12282175639) (lf 954848891365916700) (lf 12282175639) (lf 12282175639)) (node (lf 34638576050203) (lf 14228062292) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825364451415) (lf 1130512368188047382) (lf 69825364451415) (lf 69825364451415)) (lf 3506491)) (node (node (lf 8117288054694580748428) (lf 8634040091381441675308) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 954875284410613892) (lf 112157703061580) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1941613) (lf 1103503965637296166) (lf 1941613) (lf 1941613)) (lf 3482023))) (node (node (node (lf 872488965) (lf 7527091320773662916632) (lf 872488965) (lf 872488965)) (node (lf 90067113590792198824411146) (lf 837769593094619190) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1728595) (lf 123153356193888) (lf 1728595) (lf 1728595)) (node (lf 2056315) (lf 7969849198544423469064) (lf 2056315) (lf 2056315))) (node (node (lf 1812111379) (lf 8633850931400998748188) (lf 1812111379) (lf 1812111379)) (node (lf 12282388627) (lf 12483231802) (lf 12282388627) (lf 12282388627)) (node (lf 12691792317210438565912) (lf 1103503963624030216) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3195157) (lf 855777395071238186) (lf 3195157) (lf 3195157))) (node (node (lf 5972893719) (lf 85770363519004) (lf 5972893719) (lf 5972893719)) (node (lf 4094124061) (lf 1032282) (lf 4094124061) (lf 4094124061)) (node (lf 12986944728738600452128) (lf 1130517866014703642) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3391821)) (node (node (lf 1318945) (lf 94566053871660) (lf 1318945) (lf 1318945)) (node (lf 1630345) (lf 116555078385748) (lf 1630345) (lf 1630345)) (node (lf 69826572574827) (lf 1130507971886301232) (lf 69826572574827) (lf 69826572574827)) (lf 3391869))) (node (node (node (lf 13221798021) (lf 128653061865496) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131661) (lf 918834386253217846) (lf 26941055131661) (lf 26941055131661)) (node (lf 51133264076869) (lf 8456700004) (lf 51133264076869) (lf 51133264076869)) (node (lf 2056381) (lf 972854492708667404) (lf 2056381) (lf 2056381))) (node (node (lf 83417800140907063963435012) (lf 819740902544556060) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1098977826827436180) (lf 102263037837370) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 52232909905995) (lf 855760902866583564) (lf 52232909905995) (lf 52232909905995)) (node (lf 3244321) (lf 8191291221909447508030) (lf 3244321) (lf 3244321))) (node (node (lf 972865490711134344) (lf 837764095536480300) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1432213954964668462) (lf 15704391786) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 1859683) (lf 1130512368859136032) (lf 1859683) (lf 1859683)) (lf 3359067)) (node (node (lf 2885984291) (lf 837768492777685044) (lf 2885984291) (lf 2885984291)) (node (lf 99739700883462732043010058) (lf 116556689096788) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1007735) (lf 1130514569895690302) (lf 1007735) (lf 1007735)) (lf 12080021515))) (node (node (node (lf 352267) (lf 8265105198911463276568) (lf 352267) (lf 352267)) (node (lf 8707655931444491223180) (lf 963870384271835190) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 9003002018649834291348) (lf 137999850315814) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 14093884496544902529118) (lf 7969714098252183502870) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 117110136283269) (lf 10469965852) (lf 117110136283269) (lf 117110136283269)) (node (lf 1107989974220161174) (lf 117661435084876) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510321693) (lf 1130493676355878932) (lf 6510321693) (lf 6510321693)) (lf 3211569)) (node (node (lf 18143888236557) (lf 7822338316140471222316) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161633475) (lf 963882478497087564) (lf 14161633475) (lf 14161633475)) (node (lf 13208400242012121219142) (lf 1103490771363348516) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3424613)) (node (node (lf 55528894341157) (lf 918833288083767348) (lf 55528894341157) (lf 55528894341157)) (node (lf 100344827939109294114947084) (lf 1008923972731666518) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2056439) (lf 1130517868967493702) (lf 2056439) (lf 2056439)) (lf 1008923970718318603)))) (node (node (node (node (lf 286731) (lf 774702706844860440) (lf 286731) (lf 286731)) (node (lf 11879637129) (lf 1053941275965571124) (lf 11879637129) (lf 11879637129)) (node (lf 5302214727) (lf 8053882970) (lf 5302214727) (lf 5302214727)) (node (lf 8121147479) (lf 7674476113383164837896) (lf 8121147479) (lf 8121147479))) (node (node (lf 1140957193) (lf 83570400739352) (lf 1140957193) (lf 1140957193)) (node (lf 1466419) (lf 100063612108854) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 1130500272620437512) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178765) (lf 855771897513099296) (lf 3178765) (lf 3178765))) (node (node (lf 118209782145171) (lf 85768752807964) (lf 118209782145171) (lf 118209782145171)) (node (lf 94905178124558541550600218) (lf 14362116182) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12913288357932669026382) (lf 1130525562327777302) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 3309887)) (node (node (lf 8117414157133615890572) (lf 1053936877918961708) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12027736550504854511622) (lf 1053954471044661324) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 7315742765) (lf 1130500274902138922) (lf 7315742765) (lf 7315742765)) (lf 3473779))) (node (node (node (lf 1409392645) (lf 819738703118647320) (lf 1409392645) (lf 1409392645)) (node (lf 102815948431523) (lf 116560447045686) (lf 102815948431523) (lf 102815948431523)) (node (lf 6107586579) (lf 1053965466160939104) (lf 6107586579) (lf 6107586579)) (node (lf 1007675) (lf 7674728314962298044424) (lf 1007675) (lf 1007675))) (node (node (lf 10403094675) (lf 98966515908636) (lf 10403094675) (lf 10403094675)) (node (lf 3557187621) (lf 918836585410691130) (lf 3557187621) (lf 3557187621)) (node (lf 14564384981) (lf 1130485979237498892) (lf 14564384981) (lf 14564384981)) (node (lf 3277079) (lf 8191210149419573297200) (lf 3277079) (lf 3277079))) (node (node (lf 48929945329673) (lf 85770363666460) (lf 48929945329673) (lf 48929945329673)) (node (lf 12685107381) (lf 15033303136) (lf 12685107381) (lf 12685107381)) (node (lf 141302345490641) (lf 1103472079396962336) (lf 141302345490641) (lf 141302345490641)) (lf 3342673)) (node (node (lf 53328528744465) (lf 94566456541228) (lf 53328528744465) (lf 53328528744465)) (node (lf 14564237449) (lf 116556688998484) (lf 14564237449) (lf 14564237449)) (node (lf 69826572574799) (lf 1103492971191943216) (lf 69826572574799) (lf 69826572574799)) (lf 3506557))) (node (node (node (lf 319495) (lf 918817892907712536) (lf 319495) (lf 319495)) (node (lf 33538124898317) (lf 918834387595395126) (lf 33538124898317) (lf 33538124898317)) (node (lf 102762974726248130400632900) (lf 8456634470) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2105533) (lf 7969687075554907602964) (lf 2105533) (lf 2105533))) (node (node (lf 99516339626131) (lf 8633913981795782049820) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228309043) (lf 102263037919290) (lf 4228309043) (lf 4228309043)) (node (lf 104576584825608357357961290) (lf 1103489670241091596) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3195173) (lf 999903578263633982) (lf 3195173) (lf 3195173))) (node (node (lf 50031738724379) (lf 837764097147093036) (lf 50031738724379) (lf 50031738724379)) (node (lf 4765294659) (lf 1032304) (lf 4765294659) (lf 4765294659)) (node (lf 15772442819) (lf 1103500666699710496) (lf 15772442819) (lf 15772442819)) (lf 3490139)) (node (node (lf 11208532131) (lf 117659824472116) (lf 11208532131) (lf 11208532131)) (node (lf 129206375243971) (lf 116556689178708) (lf 129206375243971) (lf 129206375243971)) (node (lf 1007715) (lf 999903578733396030) (lf 1007715) (lf 1007715)) (lf 12482723851))) (node (node (node (lf 80999653353768227677749252) (lf 963853891597418520) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288719403) (lf 1053942375477100598) (lf 3288719403) (lf 3288719403)) (node (lf 52232775721031) (lf 138001460928574) (lf 52232775721031) (lf 52232775721031)) (node (lf 2105568) (lf 7969849206241004863510) (lf 2105568) (lf 2105568))) (node (node (lf 7822230218758660702340) (lf 8265060165114212745244) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3691421721) (lf 13691043916) (lf 3691421721) (lf 3691421721)) (node (lf 15101305045) (lf 1130500273425743892) (lf 15101305045) (lf 15101305045)) (lf 3309875)) (node (node (lf 18143888187405) (lf 8633995055385167888428) (lf 18143888187405) (lf 18143888187405)) (node (lf 55530505150531) (lf 112157031874636) (lf 55530505150531) (lf 55530505150531)) (node (lf 59930564976683) (lf 134701181157412) (lf 59930564976683) (lf 59930564976683)) (lf 3408231)) (node (node (lf 12148056227) (lf 954862084565925940) (lf 12148056227) (lf 12148056227)) (node (lf 130306155323595) (lf 117656200708182) (lf 130306155323595) (lf 130306155323595)) (node (lf 2056403) (lf 134703462858822) (lf 2056403) (lf 2056403)) (lf 85772107743256)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8264952076524132401176) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1450149) (lf 1053941276905127988) (lf 1450149) (lf 1450149)) (node (lf 7449731143) (lf 8456552538) (lf 7449731143) (lf 7449731143)) (node (lf 8523800631) (lf 5903633718300100444168) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214731785) (lf 83570937692184) (lf 2214731785) (lf 2214731785)) (node (lf 3959840787) (lf 116560715481146) (lf 3959840787) (lf 3959840787)) (node (lf 48934106603545) (lf 1103490769484300296) (lf 48934106603545) (lf 48934106603545)) (node (lf 3293453) (lf 7969849213937586257956) (lf 3293453) (lf 3293453))) (node (node (lf 18143619768341) (lf 1008892085149630492) (lf 18143619768341) (lf 18143619768341)) (node (lf 9224227824150620029098) (lf 14362280022) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843297) (lf 1130494776270176282) (lf 1843297) (lf 1843297)) (lf 3227973)) (node (node (lf 1826977) (lf 1008900881242652716) (lf 1826977) (lf 1826977)) (node (lf 14027382981) (lf 8265105231896812109908) (lf 14027382981) (lf 14027382981)) (node (lf 7315693645) (lf 1130514568553513002) (lf 7315693645) (lf 7315693645)) (lf 3408249))) (node (node (node (lf 4630814725) (lf 837753101628162072) (lf 4630814725) (lf 4630814725)) (node (lf 102266125508770) (lf 12214632502) (lf 102266125508770) (lf 102266125508770)) (node (lf 14430134467) (lf 7517028452) (lf 14430134467) (lf 14430134467)) (node (lf 1007709) (lf 7453160222693544607756) (lf 1007709) (lf 1007709))) (node (node (lf 12013756563) (lf 810733702887145500) (lf 12013756563) (lf 12013756563)) (node (lf 3557072917) (lf 918836587021303866) (lf 3557072917) (lf 3557072917)) (node (lf 14564384921) (lf 720652914447876108) (lf 14564384921) (lf 14564384921)) (node (lf 3244315) (lf 882809987951788094) (lf 3244315) (lf 3244315))) (node (node (lf 5972959257) (lf 810742498980167724) (lf 5972959257) (lf 5972959257)) (node (lf 12685058205) (lf 15704342628) (lf 12685058205) (lf 12685058205)) (node (lf 123709622460577) (lf 1103478676466827296) (lf 123709622460577) (lf 123709622460577)) (lf 3473749)) (node (node (lf 1297089471455625232) (lf 94566456623148) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1712265) (lf 1008922872817385556) (lf 1712265) (lf 1712265)) (node (lf 69826438324271) (lf 1103503966308384816) (lf 69826438324271) (lf 69826438324271)) (lf 3408255))) (node (node (node (lf 9739988966106397196292) (lf 7896161310237346398232) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 97318390292645) (lf 954863183272247350) (lf 97318390292645) (lf 97318390292645)) (node (lf 102762974726248130400518164) (lf 128651317149802) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1941725) (lf 855765300443332628) (lf 1941725) (lf 1941725))) (node (node (lf 99516339658901) (lf 116558702215196) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228309015) (lf 102263037935674) (lf 4228309015) (lf 4228309015)) (node (lf 104576584825607806998102042) (lf 1103500665357533196) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3309863)) (node (node (lf 10404369013426366930954) (lf 11543461932) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 6644392003) (lf 954875277900152908) (lf 6644392003) (lf 6644392003)) (node (lf 55531981545509) (lf 1103473179177041956) (lf 55531981545509) (lf 55531981545509)) (lf 3318163)) (node (node (lf 11476983971) (lf 12080431156) (lf 11476983971) (lf 11476983971)) (node (lf 15705137346) (lf 1053959967663145046) (lf 15705137346) (lf 15705137346)) (node (lf 811059) (lf 134702925987902) (lf 811059) (lf 811059)) (lf 14227767303))) (node (node (node (lf 112710479093893) (lf 83570400641048) (lf 112710479093893) (lf 112710479093893)) (node (lf 3154468903) (lf 1008906380142968886) (lf 3154468903) (lf 3154468903)) (node (lf 65427317907527) (lf 1103463281693196296) (lf 65427317907527) (lf 65427317907527)) (node (lf 3227907) (lf 7674728322658879438870) (lf 3227907) (lf 3227907))) (node (node (lf 47832447000599) (lf 918820093944234012) (lf 47832447000599) (lf 47832447000599)) (node (lf 171527438237720) (lf 13691240524) (lf 171527438237720) (lf 171527438237720)) (node (lf 14832803997) (lf 1130491477466808342) (lf 14832803997) (lf 14832803997)) (lf 3522869)) (node (node (lf 85837127663780156267462668) (lf 8265096202707324796972) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11953940561512599404548) (lf 1008918473428697164) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 109412288176133265261609034) (lf 1130500274633703462) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3391851)) (node (node (lf 12148056197) (lf 963869283820683316) (lf 12148056197) (lf 12148056197)) (node (lf 114912724033677) (lf 1053959968065929302) (lf 114912724033677) (lf 114912724033677)) (node (lf 1728691) (lf 1130525565817438282) (lf 1728691) (lf 1728691)) (lf 8633778871607937433624)))) (node (node (node (node (lf 1335443) (lf 810731503327019032) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 7527109351664846848054) (lf 1400875) (lf 1400875)) (node (lf 12396644407632502292496) (lf 8053981274) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16577650871) (lf 7010456377123196321800) (lf 16577650871) (lf 16577650871))) (node (node (lf 5436088337) (lf 94568469331996) (lf 5436088337) (lf 5436088337)) (node (lf 12148170915) (lf 12483067962) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769429) (lf 1103496267042521096) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260687) (lf 7969849215037097885734) (lf 3260687) (lf 3260687))) (node (node (lf 2214797335) (lf 85769423978524) (lf 2214797335) (lf 2214797335)) (node (lf 9224227823600260169882) (lf 835674) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332689952801) (lf 1130507970409906202) (lf 53332689952801) (lf 53332689952801)) (lf 3293511)) (node (node (lf 1564823) (lf 1008900882987483180) (lf 1564823) (lf 1564823)) (node (lf 14564335815) (lf 963886876543598676) (lf 14564335815) (lf 14564335815)) (node (lf 15906726061) (lf 1130525563669954602) (lf 15906726061) (lf 15906726061)) (lf 3506553))) (node (node (node (lf 11074117765) (lf 10201284632) (lf 11074117765) (lf 11074117765)) (node (lf 128655344099490) (lf 12214796342) (lf 128655344099490) (lf 128655344099490)) (node (lf 51133264076883) (lf 128650914381924) (lf 51133264076883) (lf 51133264076883)) (node (lf 14020074998952721350716) (lf 7969849200743446724620) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 46731190542357) (lf 819740900799725596) (lf 46731190542357) (lf 46731190542357)) (node (lf 99517816152213) (lf 963872583295090746) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101272217) (lf 1130494775330652172) (lf 15101272217) (lf 15101272217)) (node (lf 3490077) (lf 891817187206545470) (lf 3490077) (lf 3490077))) (node (node (lf 720660063086346376) (lf 8633895976193365557292) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 69823216705591) (lf 15704342630) (lf 69823216705591) (lf 69823216705591)) (node (lf 9445746397716005191840) (lf 1130507970812559392) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3424599)) (node (node (lf 123705863938201) (lf 819754094939258932) (lf 123705863938201) (lf 123705863938201)) (node (lf 50032947060803) (lf 116556689080404) (lf 50032947060803) (lf 50032947060803)) (node (lf 1657386792662171696) (lf 1103489673596534846) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 3539327))) (node (node (node (lf 1122437) (lf 8634031073187070640152) (lf 1122437) (lf 1122437)) (node (lf 97318390243469) (lf 954863185017077814) (lf 97318390243469) (lf 97318390243469)) (node (lf 9003002018649834406084) (lf 137998776573974) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69826975227999) (lf 972858890755178516) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 117110136316053) (lf 10469802012) (lf 117110136316053) (lf 117110136316053)) (node (lf 65425170161687) (lf 102262635364410) (lf 65425170161687) (lf 65425170161687)) (node (lf 6241869901) (lf 137998105427980) (lf 6241869901) (lf 6241869901)) (lf 3309867)) (node (node (lf 12550627475) (lf 128654404042796) (lf 12550627475) (lf 12550627475)) (node (lf 15235326147) (lf 954875279242330188) (lf 15235326147) (lf 15235326147)) (node (lf 13134604253569890156580) (lf 1130500274499485732) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3514795)) (node (node (lf 8338730055520019054755) (lf 12080627764) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 42336231399437) (lf 1008923970986836054) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056437) (lf 1103503967650562116) (lf 2056437) (lf 2056437)) (lf 15704342535))) (node (node (node (lf 112160656171140) (lf 1008889886260592664) (lf 112160656171140) (lf 112160656171140)) (node (lf 7449468967) (lf 100063612010550) (lf 7449468967) (lf 7449468967)) (node (lf 119311441748119) (lf 1103469878763061256) (lf 119311441748119) (lf 119311441748119)) (node (lf 3318163) (lf 7010510430214329516058) (lf 3318163) (lf 3318163))) (node (node (lf 10256777044238889312262) (lf 954848889755303964) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 34638710399003) (lf 14227898452) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332690034775) (lf 1130496975025029142) (lf 53332690034775) (lf 53332690034775)) (lf 3359035)) (node (node (lf 88521223348365) (lf 954857687056285740) (lf 88521223348365) (lf 88521223348365)) (node (lf 14295867589) (lf 1053954470105088076) (lf 14295867589) (lf 14295867589)) (node (lf 1126029664987136202) (lf 1130512369261789222) (lf 1126029664987136202) (lf 1126029664987136202)) (lf 3375473)) (node (node (lf 10846928735012479320070) (lf 98964502954036) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8707800064226900869260) (lf 117656200872022) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958565) (lf 138002668830800) (lf 958565) (lf 958565)) (lf 94568200896536))))) (node (node (node (node (node (lf 286725) (lf 774702705502683160) (lf 286725) (lf 286725)) (node (lf 11879637157) (lf 98962892423220) (lf 11879637157) (lf 11879637157)) (node (lf 5436465223) (lf 123153758814298) (lf 5436465223) (lf 5436465223)) (node (lf 2023543) (lf 138003608354910) (lf 2023543) (lf 2023543))) (node (node (lf 385041) (lf 83570400722968) (lf 385041) (lf 385041)) (node (lf 11216124826914795126800) (lf 1053942375879884854) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9076798002144061571222) (lf 1130494775062216712) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3227913) (lf 7674701306558673305632) (lf 3227913) (lf 3227913))) (node (node (lf 14429659287) (lf 8634040082585348653084) (lf 14429659287) (lf 14429659287)) (node (lf 32439015923739) (lf 14228111444) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825364451407) (lf 1130514567211335702) (lf 69825364451407) (lf 69825364451407)) (lf 3522875)) (node (node (lf 8117414157133615939732) (lf 963864886311043116) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1630279) (lf 112158239932492) (lf 1630279) (lf 1630279)) (node (lf 7584194667) (lf 1130525563401519142) (lf 7584194667) (lf 7584194667)) (lf 3359091))) (node (node (node (lf 1409359877) (lf 819738701776470040) (lf 1409359877) (lf 1409359877)) (node (lf 90068884478223274941366282) (lf 8633913996089433210934) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5839167571) (lf 123153758847072) (lf 5839167571) (lf 5839167571)) (node (lf 1040507) (lf 8191210127429340741640) (lf 1040507) (lf 1040507))) (node (node (lf 1812127763) (lf 774704905331245084) (lf 1812127763) (lf 1812127763)) (node (lf 12550824099) (lf 12483280954) (lf 12550824099) (lf 12550824099)) (node (lf 12691900407449987498008) (lf 1130525561388253192) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3162391) (lf 8191327239711350259754) (lf 3162391) (lf 3162391))) (node (node (lf 18143619751945) (lf 1053928082765594652) (lf 18143619751945) (lf 18143619751945)) (node (lf 4094074925) (lf 15033204832) (lf 4094074925) (lf 4094074925)) (node (lf 12986944727638820388896) (lf 1130522264061280282) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3457357)) (node (node (lf 18143888220177) (lf 94566456524844) (lf 18143888220177) (lf 18143888220177)) (node (lf 1712325) (lf 1053958868151517268) (lf 1712325) (lf 1712325)) (node (lf 62129856929871) (lf 1103489672657010736) (lf 62129856929871) (lf 62129856929871)) (lf 3416479))) (node (node (node (lf 7231862348606289805445) (lf 10201464856) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 59926672416811) (lf 918834386387435574) (lf 59926672416811) (lf 59926672416811)) (node (lf 51133264076821) (lf 128650914381926) (lf 51133264076821) (lf 51133264076821)) (node (lf 2105589) (lf 5903633724897170210836) (lf 2105589) (lf 2105589))) (node (node (lf 86321931657363) (lf 102265050841116) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002857884217955877012) (lf 1008908579568877626) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232909905947) (lf 1103486371706159116) (lf 52232909905947) (lf 52232909905947)) (node (lf 3277089) (lf 936853183480332350) (lf 3277089) (lf 3277089))) (node (node (lf 972865490711117960) (lf 8633913990591875072044) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12819325111) (lf 15704457322) (lf 12819325111) (lf 12819325111)) (node (lf 6913040483) (lf 1103492970118201376) (lf 6913040483) (lf 6913040483)) (lf 3391835)) (node (node (lf 2886000675) (lf 837768494790950964) (lf 2886000675) (lf 2886000675)) (node (lf 99740291179273090748661770) (lf 1053958869091172436) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974947) (lf 1130517868430622782) (lf 974947) (lf 974947)) (lf 12214255623))) (node (node (node (lf 614411) (lf 963853889852588056) (lf 614411) (lf 614411)) (node (lf 8707709976289488486540) (lf 1008906378532306998) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1761367) (lf 138000118751274) (lf 1761367) (lf 1761367)) (node (lf 14093884496544902529086) (lf 8191075027137100775446) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 6641530511650192507012) (lf 10470015004) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1107986125593821334) (lf 13690945612) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6241820749) (lf 1130494775867523092) (lf 6241820749) (lf 6241820749)) (lf 3244337)) (node (node (lf 33537319477275) (lf 7896125292435443646508) (lf 33537319477275) (lf 33537319477275)) (node (lf 15235375299) (lf 963882478899740748) (lf 15235375299) (lf 15235375299)) (node (lf 13208400242012121219110) (lf 1103500666968145956) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3457381)) (node (node (lf 55528894275589) (lf 7896161325630509187124) (lf 55528894275589) (lf 55528894275589)) (node (lf 100344827939107644646129676) (lf 117654590095446) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2023651) (lf 1103500669249847366) (lf 2023651) (lf 2023651)) (lf 7517011975)))) (node (node (node (node (lf 286739) (lf 774702707247513624) (lf 286739) (lf 286739)) (node (lf 1450151) (lf 98963563528244) (lf 1450151) (lf 1450151)) (node (lf 6375989323) (lf 8456536154) (lf 6375989323) (lf 6375989323)) (node (lf 8121147447) (lf 5534689829625983565832) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214731789) (lf 83570937610264) (lf 2214731789) (lf 2214731789)) (node (lf 3691421747) (lf 100064014762038) (lf 3691421747) (lf 3691421747)) (node (lf 1777753) (lf 1103486371437723656) (lf 1777753) (lf 1777753)) (node (lf 3195149) (lf 999887085589217312) (lf 3195149) (lf 3195149))) (node (node (lf 14429905047) (lf 85769423896604) (lf 14429905047) (lf 14429905047)) (node (lf 94905178115550791936065562) (lf 14362132566) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12913288357382577635406) (lf 137998776516630) (lf 12913288357382577635406) (lf 12913288357382577635406)) (lf 3350935)) (node (node (lf 1319067) (lf 94565516918828) (lf 1319067) (lf 1319067)) (node (lf 98531217821735768159698950) (lf 112158240014412) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584194661) (lf 1130507971483648042) (lf 7584194661) (lf 7584194661)) (lf 3506547))) (node (node (node (lf 2483134469) (lf 819738703521300504) (lf 2483134469) (lf 2483134469)) (node (lf 129204227498147) (lf 117659958689846) (lf 129204227498147) (lf 129204227498147)) (node (lf 14430150867) (lf 123153356292192) (lf 14430150867) (lf 14430150867)) (node (lf 2056427) (lf 7674755336560062316552) (lf 2056427) (lf 2056427))) (node (node (lf 12013707411) (lf 810733700873879580) (lf 12013707411) (lf 12013707411)) (node (lf 3557187605) (lf 8633995063081749282874) (lf 3557187605) (lf 3557187605)) (node (lf 119311441764505) (lf 1130488178260787212) (lf 119311441764505) (lf 119311441764505)) (node (lf 3293463) (lf 7305793463174249873470) (lf 3293463) (lf 3293463))) (node (node (lf 5972893717) (lf 6715425585324827770924) (lf 5972893717) (lf 5972893717)) (node (lf 12685107373) (lf 15033368672) (lf 12685107373) (lf 12685107373)) (node (lf 123709890961617) (lf 1130493677161185312) (lf 123709890961617) (lf 123709890961617)) (lf 3375445)) (node (node (lf 1297054836503805968) (lf 1053936878321745964) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 1613961) (lf 1008922871475208276) (lf 1613961) (lf 1613961)) (node (lf 69826438324327) (lf 1130514568956166192) (lf 69826438324327) (lf 69826438324327)) (lf 3539325))) (node (node (node (lf 581639) (lf 918817893578801176) (lf 581639) (lf 581639)) (node (lf 33538393350181) (lf 918834387998048310) (lf 33538393350181) (lf 33538393350181)) (node (lf 102762974726248130400632852) (lf 8456700006) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007277) (lf 7010483405318030360596) (lf 2007277) (lf 2007277))) (node (node (lf 117108525670547) (lf 837755300114546716) (lf 117108525670547) (lf 117108525670547)) (node (lf 3691405351) (lf 1053944574500454458) (lf 3691405351) (lf 3691405351)) (node (lf 104576584825608357357961242) (lf 882782501033508876) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3162407) (lf 8191327257303536304202) (lf 3162407) (lf 3162407))) (node (node (lf 50031738707987) (lf 112161729380396) (lf 50031738707987) (lf 50031738707987)) (node (lf 5033730115) (lf 1032312) (lf 5033730115) (lf 5033730115)) (node (lf 15772442787) (lf 1130522264463933472) (lf 15772442787) (lf 15772442787)) (lf 3539291)) (node (node (lf 11476967587) (lf 12080332852) (lf 11476967587) (lf 11476967587)) (node (lf 13691871426) (lf 116556689244244) (lf 13691871426) (lf 13691871426)) (node (lf 1007699) (lf 1103503967247908926) (lf 1007699) (lf 1007699)) (lf 1053944574500093959))) (node (node (node (lf 81000833945388945089052676) (lf 1008889885857890328) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288719399) (lf 100063611928630) (lf 3288719399) (lf 3288719399)) (node (lf 52232775720983) (lf 138003608412254) (lf 52232775720983) (lf 52232775720983)) (node (lf 3187075) (lf 8191210135125922136086) (lf 3187075) (lf 3187075))) (node (node (lf 7822230220957683957892) (lf 918820092602056732) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8120623157) (lf 128656551526476) (lf 8120623157) (lf 8120623157)) (node (lf 15101305037) (lf 1130507970007253012) (lf 15101305037) (lf 15101305037)) (lf 3424565)) (node (node (lf 33537319477261) (lf 918828890037256236) (lf 33537319477261) (lf 33537319477261)) (node (lf 55531042021443) (lf 112157702963276) (lf 55531042021443) (lf 55531042021443)) (node (lf 61030076801099) (lf 137999716040740) (lf 61030076801099) (lf 61030076801099)) (lf 3424615)) (node (node (lf 99517413499043) (lf 954862085102796852) (lf 99517413499043) (lf 99517413499043)) (node (lf 114912724082829) (lf 117655261200470) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056371) (lf 138001997742150) (lf 2056371) (lf 2056371)) (lf 7822122132363240767512)))) (node (node (node (node (lf 1204357) (lf 810731502521712664) (lf 1204357) (lf 1204357)) (node (lf 1351817) (lf 98964100481076) (lf 1351817) (lf 1351817)) (node (lf 7449862223) (lf 128650377511002) (lf 7449862223) (lf 7449862223)) (node (lf 7986798679) (lf 7010438362724686807048) (lf 7986798679) (lf 7986798679))) (node (node (lf 3288473609) (lf 83571340345368) (lf 3288473609) (lf 3288473609)) (node (lf 92484965266054652776169490) (lf 117660227125306) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 66526963769431) (lf 1130512367248523272) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162383) (lf 855774096536354852) (lf 3162383) (lf 3162383))) (node (node (lf 13745439023113) (lf 1008892085283848220) (lf 13745439023113) (lf 13745439023113)) (node (lf 9224227824150620029082) (lf 14362329174) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690051105) (lf 1130496975293464602) (lf 53332690051105) (lf 53332690051105)) (lf 3162439)) (node (node (lf 1269911) (lf 8634085127377715462188) (lf 1269911) (lf 1269911)) (node (lf 14564253893) (lf 963886875201421396) (lf 14564253893) (lf 14564253893)) (node (lf 7315693613) (lf 1130517867088445482) (lf 7315693613) (lf 7315693613)) (lf 3424633))) (node (node (node (lf 9463472261) (lf 112160387203096) (lf 9463472261) (lf 9463472261)) (node (lf 128654404575394) (lf 12214648886) (lf 128654404575394) (lf 128654404575394)) (node (lf 14430134419) (lf 8053899364) (lf 14430134419) (lf 14430134419)) (node (lf 893021) (lf 7674521151578461880332) (lf 893021) (lf 893021))) (node (node (lf 7748434236364146507923) (lf 100066027552796) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538661720085) (lf 954865381624414266) (lf 33538661720085) (lf 33538661720085)) (node (lf 15101272277) (lf 1130491476795719692) (lf 15101272277) (lf 15101272277)) (node (lf 3277083) (lf 7674737351848366751806) (lf 3277083) (lf 3277083))) (node (node (lf 5972893705) (lf 100067101294636) (lf 5972893705) (lf 5972893705)) (node (lf 12684992669) (lf 917604) (lf 12684992669) (lf 12684992669)) (node (lf 141302345441441) (lf 1130500274231050272) (lf 141302345441441) (lf 141302345441441)) (lf 3490133)) (node (node (lf 10805813401) (lf 94566456688684) (lf 10805813401) (lf 10805813401)) (node (lf 1777801) (lf 1008922873220038740) (lf 1777801) (lf 1777801)) (node (lf 69826438291535) (lf 1130525564072607792) (lf 69826438291535) (lf 69826438291535)) (lf 3441023))) (node (node (node (lf 1188959098322862084) (lf 8265096191712208519192) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 97318390292621) (lf 954863183406465078) (lf 97318390292621) (lf 97318390292621)) (node (lf 119311307530389) (lf 8456700016) (lf 119311307530389) (lf 119311307530389)) (node (lf 1941693) (lf 7969903248337021779988) (lf 1941693) (lf 1941693))) (node (node (lf 117108525703317) (lf 117658213859356) (lf 117108525703317) (lf 117108525703317)) (node (lf 3691307031) (lf 1053944574903140410) (lf 3691307031) (lf 3691307031)) (node (lf 1810525) (lf 1103503963892465676) (lf 1810525) (lf 1810525)) (lf 3162411)) (node (node (lf 10404369013426299748362) (lf 123156845821996) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 13356277955) (lf 954875278034370636) (lf 13356277955) (lf 13356277955)) (node (lf 59930162274341) (lf 1130494776941264932) (lf 59930162274341) (lf 59930162274341)) (lf 3408225)) (node (node (lf 15235080355) (lf 128654940913716) (lf 15235080355) (lf 15235080355)) (node (lf 1679437) (lf 117655261102166) (lf 1679437) (lf 1679437)) (node (lf 679987) (lf 138001460871230) (lf 679987) (lf 679987)) (lf 14227767307))) (node (node (node (lf 112711552835717) (lf 83570937511960) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228243499) (lf 100062404050998) (lf 4228243499) (lf 4228243499)) (node (lf 52232641372183) (lf 1130484879457419272) (lf 52232641372183) (lf 52232641372183)) (node (lf 3252619) (lf 7674755344256643710998) (lf 3252619) (lf 3252619))) (node (node (lf 10256632912558071889926) (lf 918820094346887196) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 171531867439128) (lf 117661971955796) (lf 171531867439128) (lf 171531867439128)) (node (lf 14832738461) (lf 1103472078725873686) (lf 14832738461) (lf 14832738461)) (lf 3178809)) (node (node (lf 85837127663781805736230924) (lf 954857685714108460) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 13758931139) (lf 8634085144969901506636) (lf 13758931139) (lf 13758931139)) (node (lf 109412288176133265261609002) (lf 1130507971215212582) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3441003)) (node (node (lf 99517413499013) (lf 963869284357554228) (lf 99517413499013) (lf 99517413499013)) (node (lf 121510062301325) (lf 1053959968602800214) (lf 121510062301325) (lf 121510062301325)) (node (lf 9224480056518695862450) (lf 138002266177610) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 702645112806801432)))) (node (node (node (node (lf 1597587) (lf 810731503863889944) (lf 1597587) (lf 1597587)) (node (lf 32438747504683) (lf 7896044233139708969014) (lf 32438747504683) (lf 32438747504683)) (node (lf 12396716465226540220432) (lf 8456634458) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16577642678) (lf 7010483398720960593928) (lf 16577642678) (lf 16577642678))) (node (node (lf 5436219409) (lf 7895981168451274506268) (lf 5436219409) (lf 5436219409)) (node (lf 12148170899) (lf 12483084346) (lf 12148170899) (lf 12148170899)) (node (lf 53332287332377) (lf 1130517864806744072) (lf 53332287332377) (lf 53332287332377)) (node (lf 3293455) (lf 8191210143922015158310) (lf 3293455) (lf 3293455))) (node (node (lf 48930482233367) (lf 85769960849436) (lf 48930482233367) (lf 48930482233367)) (node (lf 1548349) (lf 15704342618) (lf 1548349) (lf 1548349)) (node (lf 53332287299617) (lf 1130511268944838682) (lf 53332287299617) (lf 53332287299617)) (lf 3195211)) (node (node (lf 1826967) (lf 94564845912108) (lf 1826967) (lf 1826967)) (node (lf 1712327) (lf 963886876946251860) (lf 1712327) (lf 1712327)) (node (lf 15906480301) (lf 134701583810602) (lf 15906480301) (lf 15906480301)) (lf 3187075))) (node (node (node (lf 13221601413) (lf 123155503644696) (lf 13221601413) (lf 13221601413)) (node (lf 1417261) (lf 12214845494) (lf 1417261) (lf 1417261)) (node (lf 48933972369477) (lf 128651317035108) (lf 48933972369477) (lf 48933972369477)) (node (lf 2105595) (lf 8191210129628363997196) (lf 2105595) (lf 2105595))) (node (node (lf 46732801155093) (lf 819740900933943324) (lf 46732801155093) (lf 46732801155093)) (node (lf 103915996881045) (lf 1008908577555562554) (lf 103915996881045) (lf 103915996881045)) (node (lf 1008925627905638552) (lf 1130496974353940492) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3522845) (lf 7969903271426765963326) (lf 3522845) (lf 3522845))) (node (node (lf 7969714099905612644488) (lf 819749697698054188) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 69823216705583) (lf 917606) (lf 69823216705583) (lf 69823216705583)) (node (lf 9445746397716005126304) (lf 1103489671583268896) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3490135)) (node (node (lf 123156108116120) (lf 819754096281436212) (lf 123156108116120) (lf 123156108116120)) (node (lf 58829979623499) (lf 1053958868151615572) (lf 58829979623499) (lf 58829979623499)) (node (lf 13577312605488510795824) (lf 1103490773108179006) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 10200743943))) (node (node (node (lf 1253513) (lf 954846691403137048) (lf 1253513) (lf 1253513)) (node (lf 103915460010125) (lf 8265105215404137693238) (lf 103915460010125) (lf 103915460010125)) (node (lf 9003002018649834406036) (lf 137999447662624) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 69826975227967) (lf 7010456384819777716246) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 99516339626117) (lf 10469818396) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015642742935) (lf 102263038017594) (lf 105015642742935) (lf 105015642742935)) (node (lf 6241869853) (lf 1130485979774369812) (lf 6241869853) (lf 6241869853)) (lf 3457325)) (node (node (lf 102265051635858) (lf 11543642156) (lf 102265051635858) (lf 102265051635858)) (node (lf 13624729795) (lf 954875279644983372) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076771388835266596) (lf 1103486373316771876) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3539297)) (node (node (lf 1351717) (lf 7896125296833490157620) (lf 1351717) (lf 1351717)) (node (lf 59928551710733) (lf 1008923971121053782) (lf 59928551710733) (lf 59928551710733)) (node (lf 2007267) (lf 134703328641092) (lf 2007267) (lf 2007267)) (lf 983047))) (node (node (node (lf 112161729912964) (lf 1008889886931681304) (lf 112161729912964) (lf 112161729912964)) (node (lf 7449600047) (lf 1053942375477198902) (lf 7449600047) (lf 7449600047)) (node (lf 122610110881991) (lf 1130491476527284232) (lf 122610110881991) (lf 122610110881991)) (node (lf 3482023) (lf 7969849208440028119066) (lf 3482023) (lf 3482023))) (node (node (lf 10256777044238822162438) (lf 8634031075386093895708) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 33539064422427) (lf 14227914836) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332690034767) (lf 1103478675795738646) (lf 53332690034767) (lf 53332690034767)) (lf 3391803)) (node (node (lf 103914654638221) (lf 954857687458938924) (lf 103914654638221) (lf 103914654638221)) (node (lf 13758931077) (lf 112157703045196) (lf 13758931077) (lf 13758931077)) (node (lf 1126029664987136170) (lf 1130514568285077542) (lf 1126029664987136170) (lf 1126029664987136170)) (lf 3408241)) (node (node (lf 10847144907794593103878) (lf 1008905279423381556) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8707854109071898132620) (lf 123152013983834) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 958549) (lf 134704670818392) (lf 958549) (lf 958549)) (lf 7822194189957278826520))))) (node (node (node (node (node (lf 548869) (lf 8633850929201975492632) (lf 548869) (lf 548869)) (node (lf 11208532105) (lf 98964100382772) (lf 11208532105) (lf 11208532105)) (node (lf 6376005711) (lf 6845923418) (lf 6376005711) (lf 6376005711)) (node (lf 8523817079) (lf 7231754255613330292744) (lf 8523817079) (lf 8523817079))) (node (node (lf 385035) (lf 83570937593880) (lf 385035) (lf 385035)) (node (lf 1369155862660497424) (lf 1053942376416755766) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 9076770979996205891734) (lf 1130496974085505032) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3260681) (lf 7969849211738563002400) (lf 3260681) (lf 3260681))) (node (node (lf 118209782161559) (lf 963856090218020892) (lf 118209782161559) (lf 118209782161559)) (node (lf 94905178124558541550665770) (lf 14362034262) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 69825364418639) (lf 1130517865746268182) (lf 69825364418639) (lf 69825364418639)) (lf 3244351)) (node (node (lf 8117414157133615939724) (lf 963864886713696300) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12027664488512300269574) (lf 112158642585676) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7315742821) (lf 134701315375142) (lf 7315742821) (lf 7315742821)) (lf 3391859))) (node (node (node (lf 2483101701) (lf 819738701910687768) (lf 2483101701) (lf 2483101701)) (node (lf 90068884532267570048622602) (lf 837769594705231926) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6107603027) (lf 123153356210272) (lf 6107603027) (lf 6107603027)) (node (lf 1007723) (lf 855758703373565960) (lf 1007723) (lf 1007723))) (node (node (lf 3422773267) (lf 774704905868115996) (lf 3422773267) (lf 3422773267)) (node (lf 12550824083) (lf 918836584605384762) (lf 12550824083) (lf 12550824083)) (node (lf 12691900407449987481624) (lf 134699302109192) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3211543) (lf 972870985383084074) (lf 3211543) (lf 3211543))) (node (node (lf 2214797333) (lf 85769960947740) (lf 2214797333) (lf 2214797333)) (node (lf 4094074909) (lf 15033221216) (lf 4094074909) (lf 4094074909)) (node (lf 123710025212113) (lf 1130525562596212762) (lf 123710025212113) (lf 123710025212113)) (lf 3490125)) (node (node (lf 53328528777241) (lf 1053936877919060012) (lf 53328528777241) (lf 53328528777241)) (node (lf 14027366537) (lf 116555749474388) (lf 14027366537) (lf 14027366537)) (node (lf 62129856929839) (lf 1103490772168654896) (lf 62129856929839) (lf 62129856929839)) (lf 3441021))) (node (node (node (lf 73735) (lf 10201530392) (lf 73735) (lf 73735)) (node (lf 33538124898341) (lf 8633995060882726027318) (lf 33538124898341) (lf 33538124898341)) (node (lf 48933972254741) (lf 128651317035110) (lf 48933972254741) (lf 48933972254741)) (node (lf 2105581) (lf 7010438369321756573716) (lf 2105581) (lf 2105581))) (node (node (lf 99516071190675) (lf 837755299309240348) (lf 99516071190675) (lf 99516071190675)) (node (lf 1098981675319459988) (lf 102262098395194) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 52232909840411) (lf 855760903269236748) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293473) (lf 8191327250706466537534) (lf 3293473) (lf 3293473))) (node (node (lf 1269787) (lf 837764096207568940) (lf 1269787) (lf 1269787)) (node (lf 12819316918) (lf 15704506474) (lf 12819316918) (lf 12819316918)) (node (lf 7181475939) (lf 1130514567882424352) (lf 7181475939) (lf 7181475939)) (lf 3440987)) (node (node (lf 3422904355) (lf 112162266251316) (lf 3422904355) (lf 3422904355)) (node (lf 99740291233317385855918090) (lf 1053958869493825620) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 974931) (lf 1103500668712976446) (lf 974931) (lf 974931)) (lf 12214255627))) (node (node (node (lf 1155085) (lf 963853889986805784) (lf 1155085) (lf 1155085)) (node (lf 8707709974640019669132) (lf 100062269751350) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232775721043) (lf 138000521404464) (lf 52232775721043) (lf 52232775721043)) (node (lf 14093884496544902398014) (lf 7969741119849947774998) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 7822122132367603810436) (lf 7822338307344378200092) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1107989974220062870) (lf 123158993305676) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6241820701) (lf 1130496974890811412) (lf 6241820701) (lf 6241820701)) (lf 3260721)) (node (node (lf 51129505521691) (lf 8265060173910305767468) (lf 51129505521691) (lf 51129505521691)) (node (lf 8338874188302428700867) (lf 1008918473160212556) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61030211084363) (lf 1103503965503078436) (lf 61030211084363) (lf 61030211084363)) (lf 3506533)) (node (node (lf 10773132750418740527108) (lf 954862083089530932) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 100344827939109294114897932) (lf 117655261184086) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2023635) (lf 1103503967784779846) (lf 2023635) (lf 2023635)) (lf 7517011979)))) (node (node (node (node (lf 548883) (lf 98966247473176) (lf 548883) (lf 548883)) (node (lf 1368201) (lf 98964100399156) (lf 1368201) (lf 1368201)) (node (lf 7449731147) (lf 128649974825050) (lf 7449731147) (lf 7449731147)) (node (lf 8523800679) (lf 5903624711100845686792) (lf 8523800679) (lf 8523800679))) (node (node (lf 3288473613) (lf 83571340263448) (lf 3288473613) (lf 3288473613)) (node (lf 3959857203) (lf 100064014827574) (lf 3959857203) (lf 3959857203)) (node (lf 53332287348821) (lf 1130507969201946632) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244301) (lf 7231979450987862016036) (lf 3244301) (lf 3244301))) (node (node (lf 963870386017198226) (lf 85769960767516) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 94905178124557991190806554) (lf 128657222615126) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15101321431) (lf 1130491477735243802) (lf 15101321431) (lf 15101321431)) (lf 3547567)) (node (node (lf 1319063) (lf 94566053789740) (lf 1319063) (lf 1319063)) (node (lf 14430036163) (lf 112158642667596) (lf 14430036163) (lf 14430036163)) (node (lf 7584194637) (lf 1103490771766001706) (lf 7584194637) (lf 7584194637)) (lf 3252619))) (node (node (node (lf 4630618117) (lf 102264782405656) (lf 4630618117) (lf 4630618117)) (node (lf 129205167038635) (lf 12214550582) (lf 129205167038635) (lf 129205167038635)) (node (lf 14295916739) (lf 123153758945376) (lf 14295916739) (lf 14295916739)) (node (lf 2056379) (lf 7010429357724455305228) (lf 2056379) (lf 2056379))) (node (node (lf 14161191059) (lf 8264952078723155656732) (lf 14161191059) (lf 14161191059)) (node (lf 4094074917) (lf 918836586081779770) (lf 4094074917) (lf 4094074917)) (node (lf 15101272279) (lf 720652914045222924) (lf 15101272279) (lf 15101272279)) (node (lf 3162395) (lf 7969876249829001691198) (lf 3162395) (lf 3162395))) (node (node (lf 2214797321) (lf 98967589650476) (lf 2214797321) (lf 2214797321)) (node (lf 12685107357) (lf 15033417824) (lf 12685107357) (lf 12685107357)) (node (lf 123709890961569) (lf 1130494776672829472) (lf 123709890961569) (lf 123709890961569)) (lf 3391829)) (node (node (lf 10625756950164750401552) (lf 1053936878858616876) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1777873) (lf 1008922871609426004) (lf 1777873) (lf 1777873)) (node (lf 61030076833871) (lf 1103496269726875696) (lf 61030076833871) (lf 61030076833871)) (lf 3359103))) (node (node (node (lf 1122313) (lf 918817894384107544) (lf 1122313) (lf 1122313)) (node (lf 26941055082509) (lf 954863182601158710) (lf 26941055082509) (lf 26941055082509)) (node (lf 102762974708232082422267924) (lf 128650914431082) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2007261) (lf 7969849205141493235732) (lf 2007261) (lf 2007261))) (node (node (lf 117110136283283) (lf 837755301054070812) (lf 117110136283283) (lf 117110136283283)) (node (lf 3691405335) (lf 102262098411578) (lf 3691405335) (lf 3691405335)) (node (lf 104576584825608357357895706) (lf 1130512367516958732) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3227943) (lf 972888577569128522) (lf 3227943) (lf 3227943))) (node (node (lf 10404224881745549475850) (lf 116559775957036) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 5033746499) (lf 954875277229064268) (lf 5033746499) (lf 5033746499)) (node (lf 128658095751330) (lf 1130525562998865952) (lf 128658095751330) (lf 128658095751330)) (lf 3162463)) (node (node (lf 12013838499) (lf 123157382692916) (lf 12013838499) (lf 12013838499)) (node (lf 15705145547) (lf 117654455795798) (lf 15705145547) (lf 15705145547)) (node (lf 1007667) (lf 1130525565012131902) (lf 1007667) (lf 1007667)) (lf 13690830855))) (node (node (node (lf 81000834017446539126980612) (lf 83569595334680) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228259887) (lf 100064014581814) (lf 4228259887) (lf 4228259887)) (node (lf 48934106488855) (lf 1103458883646619656) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195139) (lf 855766399954960406) (lf 3195139) (lf 3195139))) (node (node (lf 7822230220957885309060) (lf 918820092736274460) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8120623129) (lf 13691125836) (lf 8120623129) (lf 8120623129)) (node (lf 15101304989) (lf 137998642298900) (lf 15101304989) (lf 15101304989)) (lf 3473717)) (node (node (lf 85837127663781805736280084) (lf 7896161321232462676012) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 55531042086981) (lf 112158239834188) (lf 55531042086981) (lf 55531042086981)) (node (lf 61030076604459) (lf 1130496976098770982) (lf 61030076604459) (lf 61030076604459)) (lf 3457383)) (node (node (lf 12148121765) (lf 963869282344288308) (lf 12148121765) (lf 12148121765)) (node (lf 112713566560397) (lf 117655798071382) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859795) (lf 1130517869235929162) (lf 1859795) (lf 1859795)) (lf 8264843990133075312664)))) (node (node (node (node (lf 1335429) (lf 810731502655930392) (lf 1335429) (lf 1335429)) (node (lf 1450121) (lf 98964503199796) (lf 1450121) (lf 1450121)) (node (lf 1712209) (lf 128650914381914) (lf 1712209) (lf 1712209)) (node (lf 7986798647) (lf 7969669054559328321544) (lf 7986798647) (lf 7986798647))) (node (node (lf 5435957257) (lf 83571340410904) (lf 5435957257) (lf 5435957257)) (node (lf 12282405043) (lf 12482986042) (lf 12282405043) (lf 12282405043)) (node (lf 53332287348761) (lf 1103492968507588616) (lf 53332287348761) (lf 53332287348761)) (node (lf 3211535) (lf 7231979452087373643814) (lf 3211535) (lf 3211535))) (node (node (lf 1677910037) (lf 1008892085954936860) (lf 1677910037) (lf 1677910037)) (node (lf 9224227824150619963546) (lf 15033172058) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332690018385) (lf 1103478676064174106) (lf 53332690018385) (lf 53332690018385)) (lf 3211591)) (node (node (lf 1564827) (lf 1008900882047959084) (lf 1564827) (lf 1564827)) (node (lf 1630405) (lf 963886875335639124) (lf 1630405) (lf 1630405)) (node (lf 7315497005) (lf 1130522265135022122) (lf 7315497005) (lf 7315497005)) (lf 3449251))) (node (node (node (lf 10000343173) (lf 116558433779736) (lf 10000343173) (lf 10000343173)) (node (lf 128655344107691) (lf 128655075131446) (lf 128655344107691) (lf 128655344107691)) (node (lf 963886882651390098) (lf 8456552548) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 892989) (lf 7010456379322219577356) (lf 892989) (lf 892989))) (node (node (lf 1220629) (lf 7527091322972686172188) (lf 1220629) (lf 1220629)) (node (lf 93091568025196665124454420) (lf 954865383637680186) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 123709622493337) (lf 738667312957390860) (lf 123709622493337) (lf 123709622493337)) (node (lf 3293467) (lf 7969885257028256448574) (lf 3293467) (lf 3293467))) (node (node (lf 84122774184073) (lf 7822239236948668891180) (lf 84122774184073) (lf 84122774184073)) (node (lf 851282596235411612) (lf 983140) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 9445746397716005191888) (lf 855771897982861344) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3539285)) (node (node (lf 15100813469) (lf 100067638165556) (lf 15100813469) (lf 15100813469)) (node (lf 972891882010476680) (lf 116555749556308) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 62129856716849) (lf 134701986463792) (lf 62129856716849) (lf 62129856716849)) (lf 3473791))) (node (node (node (lf 1188963496369373188) (lf 954846690597830680) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 95119232770189) (lf 954863184077553718) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510599237781) (lf 137997837049864) (lf 121510599237781) (lf 121510599237781)) (node (lf 1810621) (lf 8191264177221939052564) (lf 1810621) (lf 1810621))) (node (node (lf 99516071190661) (lf 10469720092) (lf 99516071190661) (lf 99516071190661)) (node (lf 34638307680279) (lf 1053944575440011322) (lf 34638307680279) (lf 34638307680279)) (node (lf 6510321755) (lf 1130525561656688652) (lf 6510321755) (lf 6510321755)) (lf 3195179)) (node (node (lf 12550643867) (lf 11543543852) (lf 12550643867) (lf 12550643867)) (node (lf 13624713411) (lf 8634031101774372962380) (lf 13624713411) (lf 13624713411)) (node (lf 13134604257418382426180) (lf 1130496975964553252) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3440993)) (node (node (lf 12013887651) (lf 12080513076) (lf 12013887651) (lf 12013887651)) (node (lf 44535388921925) (lf 117655797973078) (lf 44535388921925) (lf 44535388921925)) (node (lf 111830139851395718072385586) (lf 1103490773510832196) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 14362001415))) (node (node (node (lf 112711552966797) (lf 83571340165144) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449468971) (lf 1053942375477182518) (lf 7449468971) (lf 7449468971)) (node (lf 103367511432038939215151174) (lf 1130485978969063432) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3260675) (lf 972859990266806294) (lf 3260675) (lf 3260675))) (node (node (lf 10256777027746147745798) (lf 8265096193911231774748) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1531963) (lf 14227816532) (lf 1531963) (lf 1531963)) (node (lf 1008927826794610844) (lf 1130493676490096662) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3211577)) (node (node (lf 88521223397517) (lf 8634031084182186917932) (lf 88521223397517) (lf 88521223397517)) (node (lf 14295802051) (lf 1008918474234003532) (lf 14295802051) (lf 14295802051)) (node (lf 109412288176133265261412394) (lf 1130511269750145062) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3457387)) (node (node (lf 810742502000967812) (lf 963869284760207412) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8707854109071898132676) (lf 117655798153302) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2007157) (lf 1103500669920936016) (lf 2007157) (lf 2007157)) (lf 6715389545532692463640)))) (node (node (node (node (lf 1597603) (lf 810731504266543128) (lf 1597603) (lf 1597603)) (node (lf 58827026571307) (lf 837769592289312822) (lf 58827026571307) (lf 58827026571307)) (node (lf 15101206733) (lf 8456699994) (lf 15101206733) (lf 15101206733)) (node (lf 8121147481) (lf 7969714090555602108424) (lf 8121147481) (lf 8121147481))) (node (node (lf 1204243) (lf 774704904525938716) (lf 1204243) (lf 1204243)) (node (lf 12550856883) (lf 128655343566906) (lf 12550856883) (lf 12550856883)) (node (lf 66526426865689) (lf 1103500665089097736) (lf 66526426865689) (lf 66526426865689)) (node (lf 3326223) (lf 855775196047982630) (lf 3326223) (lf 3326223))) (node (node (lf 1677910025) (lf 85770363502620) (lf 1677910025) (lf 1677910025)) (node (lf 4094124085) (lf 917594) (lf 4094124085) (lf 4094124085)) (node (lf 12986944728738600517712) (lf 1130512368456482842) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3260747)) (node (node (lf 1827007) (lf 1053936877919043628) (lf 1827007) (lf 1827007)) (node (lf 14027382921) (lf 1008922871206723668) (lf 14027382921) (lf 14027382921)) (node (lf 130307833036972) (lf 138000118693930) (lf 130307833036972) (lf 130307833036972)) (lf 3219847))) (node (node (node (lf 11074183301) (lf 10201366552) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131685) (lf 918834385582129206) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933972369429) (lf 8053981284) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056429) (lf 855760902396821516) (lf 2056429) (lf 2056429))) (node (node (lf 46732801187861) (lf 8633895967397272535068) (lf 46732801187861) (lf 46732801187861)) (node (lf 1098981675319574692) (lf 102261293006906) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 52233044189259) (lf 1103478675124649996) (lf 52233044189259) (lf 52233044189259)) (node (lf 3178785) (lf 909831585716060222) (lf 3178785) (lf 3178785))) (node (node (lf 972865490711134356) (lf 102266124582956) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1432179320012849198) (lf 983142) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 9445746397715736690848) (lf 1130511269347491872) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3178841)) (node (node (lf 1335331) (lf 102266661453876) (lf 1335331) (lf 1335331)) (node (lf 58829979639883) (lf 116555749572692) (lf 58829979639883) (lf 58829979639883)) (node (lf 1657386792527724592) (lf 1130512370872401982) (lf 1657386792527724592) (lf 1657386792527724592)) (lf 11543085063))) (node (node (node (lf 106507) (lf 954846691940007960) (lf 106507) (lf 106507)) (node (lf 6936768500368374268044) (lf 963870382527004726) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 9002984002601856041108) (lf 137999716098084) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 69826975096895) (lf 7969687076654419230742) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 117108525670533) (lf 128653330300956) (lf 117108525670533) (lf 117108525670533)) (node (lf 855784546461073558) (lf 102263038083130) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510321749) (lf 1130488178797658132) (lf 6510321749) (lf 6510321749)) (lf 3522861)) (node (node (lf 1286173) (lf 11543707692) (lf 1286173) (lf 1286173)) (node (lf 14161600707) (lf 963882476483821644) (lf 14161600707) (lf 14161600707)) (node (lf 13134604257418382180388) (lf 1130507971080994852) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3375461)) (node (node (lf 55528357404707) (lf 918833286070501428) (lf 55528357404707) (lf 55528357404707)) (node (lf 59928820162629) (lf 1008923971792142422) (lf 59928820162629) (lf 59928820162629)) (node (lf 2007251) (lf 138001863524420) (lf 2007251) (lf 2007251)) (lf 983051))) (node (node (node (lf 112161730035853) (lf 1008889887468552216) (lf 112161730035853) (lf 112161730035853)) (node (lf 1450033) (lf 100063075156022) (lf 1450033) (lf 1450033)) (node (lf 135804250415255) (lf 1103472077786349576) (lf 135804250415255) (lf 135804250415255)) (node (lf 3514795) (lf 8191210137324945391642) (lf 3514795) (lf 3514795))) (node (node (lf 100615582834835) (lf 954848890426392604) (lf 100615582834835) (lf 100615582834835)) (node (lf 34638576115755) (lf 128657088397396) (lf 34638576115755) (lf 34638576115755)) (node (lf 69825498701915) (lf 1130500273559961622) (lf 69825498701915) (lf 69825498701915)) (lf 3440955)) (node (node (lf 121506572181645) (lf 8265105209906579554348) (lf 121506572181645) (lf 121506572181645)) (node (lf 14295801989) (lf 112158239916108) (lf 14295801989) (lf 14295801989)) (node (lf 9224435015574619766954) (lf 1130517866820010022) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3441009)) (node (node (lf 10847144912193109417990) (lf 1008905280094470196) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8707854107422429315212) (lf 123152148201562) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 958517) (lf 138003205701720) (lf 958517) (lf 958517)) (lf 7895981166252251250712))))) (node (node (node (node (node (lf 286727) (lf 774702706307989528) (lf 286727) (lf 286727)) (node (lf 1368229) (lf 98964503035956) (lf 1368229) (lf 1368229)) (node (lf 7449747535) (lf 7517012058) (lf 7449747535) (lf 7449747535)) (node (lf 8121147495) (lf 7453115184498247565320) (lf 8121147495) (lf 8121147495))) (node (node (lf 9961593105863934033926) (lf 83571340247064) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 1450156) (lf 1053942376819408950) (lf 1450156) (lf 1450156)) (node (lf 9076798002144061472918) (lf 1103478674856214536) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3293449) (lf 8191210140623480274976) (lf 3293449) (lf 3293449))) (node (node (lf 12282159251) (lf 85768618590236) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550665754) (lf 123159664394326) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12913153249393756520526) (lf 1130522263792844822) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3277119)) (node (node (lf 8117414155484147122316) (lf 94564711612460) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12027736546106338197510) (lf 1053954470507790412) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315742797) (lf 137999850258470) (lf 7315742797) (lf 7315742797)) (lf 3424627))) (node (node (node (lf 4630585349) (lf 819738702581776408) (lf 4630585349) (lf 4630585349)) (node (lf 90068884532267569981440010) (lf 112162400469046) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6107619411) (lf 123153758863456) (lf 6107619411) (lf 6107619411)) (node (lf 1007707) (lf 7453367386077380771848) (lf 1007707) (lf 1007707))) (node (node (lf 10134659219) (lf 6715425576528734748700) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 8265060181606887161914) (lf 1482805) (lf 1482805)) (node (lf 123709622509781) (lf 137997836992520) (lf 123709622509781) (lf 123709622509781)) (node (lf 3227927) (lf 7969849220534656024624) (lf 3227927) (lf 3227927))) (node (node (lf 1677893641) (lf 85770363600924) (lf 1677893641) (lf 1677893641)) (node (lf 4094009373) (lf 128657893703776) (lf 4094009373) (lf 4094009373)) (node (lf 123710025179345) (lf 137999044952090) (lf 123710025179345) (lf 123710025179345)) (lf 3178833)) (node (node (lf 53328528777233) (lf 94566053888044) (lf 53328528777233) (lf 53328528777233)) (node (lf 1777861) (lf 116556286345300) (lf 1777861) (lf 1777861)) (node (lf 69826572574823) (lf 1130512369932877872) (lf 69826572574823) (lf 69826572574823)) (lf 3473789))) (node (node (node (lf 188423) (lf 10201579544) (lf 188423) (lf 188423)) (node (lf 24741897609229) (lf 918834387058524214) (lf 24741897609229) (lf 24741897609229)) (node (lf 51132995510293) (lf 8053981286) (lf 51132995510293) (lf 51132995510293)) (node (lf 2105565) (lf 7010456383720266088468) (lf 2105565) (lf 2105565))) (node (node (lf 117108257235091) (lf 837755299443458076) (lf 117108257235091) (lf 117108257235091)) (node (lf 1499191) (lf 102262635266106) (lf 1499191) (lf 1499191)) (node (lf 50033349713947) (lf 1130507969470382092) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326241) (lf 972881980499361854) (lf 3326241) (lf 3326241))) (node (node (lf 50029725442067) (lf 837764096744439852) (lf 50029725442067) (lf 50029725442067)) (node (lf 1597507) (lf 983152) (lf 1597507) (lf 1597507)) (node (lf 7181492323) (lf 1130517866417356832) (lf 7181492323) (lf 7181492323)) (lf 3473755)) (node (node (lf 6644129827) (lf 116560312827956) (lf 6644129827) (lf 6644129827)) (node (lf 99740291233317385788735498) (lf 116556286525524) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974899) (lf 1130522266477199422) (lf 974899) (lf 974899)) (lf 100064014286859))) (node (node (node (lf 42334217805837) (lf 963853891194765336) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709976289488437388) (lf 100062403969078) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48934106587207) (lf 134701986570288) (lf 48934106587207) (lf 48934106587207)) (node (lf 14093884496544365527102) (lf 747680008897871894) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 7822230220957885309074) (lf 918820091930968092) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9076653868811560468630) (lf 13691027532) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241755165) (lf 1103478675661520916) (lf 6241755165) (lf 6241755165)) (lf 3309873)) (node (node (lf 15944730714125) (lf 918828888695078956) (lf 15944730714125) (lf 15944730714125)) (node (lf 1613893) (lf 112156897656908) (lf 1613893) (lf 1613893)) (node (lf 59930565173323) (lf 1130525563267301412) (lf 59930565173323) (lf 59930565173323)) (lf 3359079)) (node (node (lf 11611185315) (lf 954862083894837300) (lf 11611185315) (lf 11611185315)) (node (lf 114912724082885) (lf 117655798054998) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023603) (lf 1130525565549002822) (lf 2023603) (lf 2023603)) (lf 6346382606463792283672)))) (node (node (node (node (lf 548899) (lf 7822230218754297856024) (lf 548899) (lf 548899)) (node (lf 11879620745) (lf 1053941276368257076) (lf 11879620745) (lf 11879620745)) (node (lf 6375989319) (lf 8053899354) (lf 6375989319) (lf 6375989319)) (node (lf 8523800663) (lf 7010429355525432049672) (lf 8523800663) (lf 8523800663))) (node (node (lf 5435957261) (lf 1053925883742339096) (lf 5435957261) (lf 5435957261)) (node (lf 3959873587) (lf 112162668904506) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882133) (lf 1103489669972656136) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260685) (lf 7674701308757696561188) (lf 3260685) (lf 3260685))) (node (node (lf 1253401) (lf 85770363420700) (lf 1253401) (lf 1253401)) (node (lf 105015911211163) (lf 14362214486) (lf 105015911211163) (lf 105015911211163)) (node (lf 15034212566) (lf 1130493676758532122) (lf 15034212566) (lf 15034212566)) (lf 3195205)) (node (node (lf 1564833) (lf 94566456442924) (lf 1564833) (lf 1564833)) (node (lf 14362927298) (lf 112158642733132) (lf 14362927298) (lf 14362927298)) (node (lf 7584194605) (lf 1130512369530224682) (lf 7584194605) (lf 7584194605)) (lf 3375481))) (node (node (node (lf 2483200005) (lf 837753100285984792) (lf 2483200005) (lf 2483200005)) (node (lf 129205167022243) (lf 123157516910646) (lf 129205167022243) (lf 129205167022243)) (node (lf 14295916691) (lf 123153759010912) (lf 14295916691) (lf 14295916691)) (node (lf 1007725) (lf 7231799293808627335180) (lf 1007725) (lf 1007725))) (node (node (lf 12013723795) (lf 810733702350274588) (lf 12013723795) (lf 12013723795)) (node (lf 4094074901) (lf 918836586618650682) (lf 4094074901) (lf 4094074901)) (node (lf 123709622509721) (lf 1103469879031496716) (lf 123709622509721) (lf 123709622509721)) (node (lf 3195163) (lf 8191237178713918963774) (lf 3195163) (lf 3195163))) (node (node (lf 48930482233353) (lf 8264952087519248678956) (lf 48930482233353) (lf 48930482233353)) (node (lf 12685058221) (lf 835684) (lf 12685058221) (lf 12685058221)) (node (lf 141302345441489) (lf 1130496975696117792) (lf 141302345441489) (lf 141302345441489)) (lf 3424597)) (node (node (lf 1297089471455658000) (lf 94566053969964) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 14564335753) (lf 1008922872280514644) (lf 14564335753) (lf 14564335753)) (node (lf 69826438324303) (lf 1103500667773452336) (lf 69826438324303) (lf 69826438324303)) (lf 3383707))) (node (node (node (lf 9739988966106397196292) (lf 918817894920978456) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 90673421238057828838834188) (lf 8265096208204882935862) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 102762974726246480931749908) (lf 128651317084266) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2007229) (lf 8191210134026410508308) (lf 2007229) (lf 2007229))) (node (node (lf 86321931657349) (lf 112160655638556) (lf 86321931657349) (lf 86321931657349)) (node (lf 4228309031) (lf 102262635282490) (lf 4228309031) (lf 4228309031)) (node (lf 104576584816600607743361050) (lf 1130514566540247052) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3260711) (lf 999917871914795096) (lf 3260711) (lf 3260711))) (node (node (lf 10404368996933625331722) (lf 117659287601196) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 5570650179) (lf 8265096220299510841420) (lf 5570650179) (lf 5570650179)) (node (lf 59930162520133) (lf 137999447605280) (lf 59930162520133) (lf 59930162520133)) (lf 3277151)) (node (node (lf 15235063971) (lf 12080414772) (lf 15235063971) (lf 15235063971)) (node (lf 128656552321218) (lf 117654590013526) (lf 128656552321218) (lf 128656552321218)) (node (lf 811091) (lf 104461457276990) (lf 811091) (lf 811091)) (lf 13690830859))) (node (node (node (lf 95118293049477) (lf 1053925882802683928) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449485359) (lf 1008906378800791606) (lf 7449485359) (lf 7449485359)) (node (lf 52232641470535) (lf 1130480481410842632) (lf 52232641470535) (lf 52232641470535)) (node (lf 3219847) (lf 7453367393773962166294) (lf 3219847) (lf 3219847))) (node (node (lf 1237015) (lf 918820093407363100) (lf 1237015) (lf 1237015)) (node (lf 8120606745) (lf 13691191372) (lf 8120606745) (lf 8120606745)) (node (lf 14832804045) (lf 1130488178931875862) (lf 14832804045) (lf 14832804045)) (lf 3506485)) (node (node (lf 85837127663781805736280076) (lf 954857685043019820) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11953868503918561476612) (lf 112158642487372) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 58830516477995) (lf 1103478676869480486) (lf 58830516477995) (lf 58830516477995)) (lf 3359083)) (node (node (lf 11611185285) (lf 8265105214304626065460) (lf 11611185285) (lf 11611185285)) (node (lf 130305886871693) (lf 117656200724566) (lf 130305886871693) (lf 130305886871693)) (node (lf 1859763) (lf 1130522267282505802) (lf 1859763) (lf 1859763)) (lf 702645111464624152)))) (node (node (node (node (lf 1597573) (lf 8633886957998994522136) (lf 1597573) (lf 1597573)) (node (lf 96768164659336) (lf 102266795671606) (lf 96768164659336) (lf 96768164659336)) (node (lf 62128917192781) (lf 128651317035098) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986667575) (lf 8191029983444245594120) (lf 7986667575) (lf 7986667575))) (node (node (lf 3288604689) (lf 6715389547731715719196) (lf 3288604689) (lf 3288604689)) (node (lf 12550840499) (lf 123157785346106) (lf 12550840499) (lf 12550840499)) (node (lf 66526426882073) (lf 1130514566271811592) (lf 66526426882073) (lf 66526426882073)) (node (lf 3244303) (lf 7674701309857208188966) (lf 3244303) (lf 3244303))) (node (node (lf 18143619768329) (lf 1008892086491807772) (lf 18143619768329) (lf 18143619768329)) (node (lf 9224218816401005428890) (lf 819290) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332690018337) (lf 1130500273828397082) (lf 53332690018337) (lf 53332690018337)) (lf 3227975)) (node (node (lf 1826971) (lf 1008900882584829996) (lf 1826971) (lf 1826971)) (node (lf 13356277897) (lf 963886876006727764) (lf 13356277897) (lf 13356277897)) (node (lf 15906726093) (lf 1103503965905731626) (lf 15906726093) (lf 15906726093)) (lf 3473785))) (node (node (node (lf 10000375941) (lf 117657945423896) (lf 10000375941) (lf 10000375941)) (node (lf 1053944578930204834) (lf 12214730806) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1744981) (lf 128650377511012) (lf 1744981) (lf 1744981)) (node (lf 761917) (lf 7010483400919983849484) (lf 761917) (lf 761917))) (node (node (lf 29139004497941) (lf 819740900128636956) (lf 29139004497941) (lf 29139004497941)) (node (lf 103915996995733) (lf 963872580879171642) (lf 103915996995733) (lf 103915996995733)) (node (lf 14564368537) (lf 1130493675819008012) (lf 14564368537) (lf 14564368537)) (node (lf 3440925) (lf 8191246185913173721150) (lf 3440925) (lf 3440925))) (node (node (lf 119307817394327) (lf 819749696892747820) (lf 119307817394327) (lf 119307817394327)) (node (lf 1564735) (lf 1032292) (lf 1564735) (lf 1564735)) (node (lf 8302034753247350751392) (lf 855771898385514528) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3359063)) (node (node (lf 15100813465) (lf 7896026217641687826484) (lf 15100813465) (lf 15100813465)) (node (lf 1663051) (lf 116556286427220) (lf 1663051) (lf 1663051)) (node (lf 1657386792662171728) (lf 138000521347120) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 3506559))) (node (node (node (lf 1188963496839159814) (lf 954846690732048408) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 103915460059277) (lf 954863184614424630) (lf 103915460059277) (lf 103915460059277)) (node (lf 121510330671253) (lf 137998105485324) (lf 121510330671253) (lf 121510330671253)) (node (lf 9445858999802391134396) (lf 8191327227616722354196) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 117108257235077) (lf 123155772080156) (lf 117108257235077) (lf 117108257235077)) (node (lf 34638307581975) (lf 1053944575842664506) (lf 34638307581975) (lf 34638307581975)) (node (lf 6241869909) (lf 134699570544652) (lf 6241869909) (lf 6241869909)) (lf 3244331)) (node (node (lf 102814874558611) (lf 11543560236) (lf 102814874558611) (lf 102814874558611)) (node (lf 14161584323) (lf 954875278705459276) (lf 14161584323) (lf 14161584323)) (node (lf 13134604257418382426148) (lf 1103478676735262756) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3490145)) (node (node (lf 15235113123) (lf 12080578612) (lf 15235113123) (lf 15235113123)) (node (lf 44535388921869) (lf 117656200626262) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023669) (lf 1103500669115629636) (lf 2023669) (lf 2023669)) (lf 14362001419))) (node (node (node (lf 94568470126724) (lf 1008889886126374936) (lf 94568470126724) (lf 94568470126724)) (node (lf 4228243495) (lf 100063075139638) (lf 4228243495) (lf 4228243495)) (node (lf 103367511432038939215151126) (lf 1130488177992351752) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293443) (lf 7010483408616565243930) (lf 3293443) (lf 3293443))) (node (node (lf 84023517546404981246148614) (lf 954848889621086236) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638710399019) (lf 123159530176596) (lf 34638710399019) (lf 34638710399019)) (node (lf 1826911) (lf 1130494776001740822) (lf 1826911) (lf 1826911)) (lf 3277113)) (node (node (lf 86322065875085) (lf 954857686519414828) (lf 86322065875085) (lf 86322065875085)) (node (lf 117111747289283) (lf 1008918474770874444) (lf 117111747289283) (lf 117111747289283)) (node (lf 109412288167125515646877738) (lf 1103490771497566246) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3285391)) (node (node (lf 1368103) (lf 1008905279020679220) (lf 1368103) (lf 1368103)) (node (lf 8117504253868195217548) (lf 117656200806486) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 991349) (lf 1130525566220091472) (lf 991349) (lf 991349)) (lf 6862963498122637312024)))) (node (node (node (node (lf 106663500726404) (lf 100065759117336) (lf 106663500726404) (lf 106663500726404)) (node (lf 58827831877675) (lf 8264979114614571089974) (lf 58827831877675) (lf 58827831877675)) (node (lf 15034097868) (lf 123152819322976) (lf 15034097868) (lf 15034097868)) (node (lf 1693419988264583256) (lf 8191075019440519381000) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1543675923) (lf 774704904660156444) (lf 1543675923) (lf 1543675923)) (node (lf 12282388643) (lf 12483166266) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769369) (lf 1130522262853320712) (lf 66526963769369) (lf 66526963769369)) (node (lf 3178773) (lf 7969849217236121141290) (lf 3178773) (lf 3178773))) (node (node (lf 48929945346057) (lf 85769960865820) (lf 48929945346057) (lf 48929945346057)) (node (lf 4094124077) (lf 983130) (lf 4094124077) (lf 4094124077)) (node (lf 12986944728738600517664) (lf 1130514567479771162) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3342667)) (node (node (lf 999903581619568790) (lf 94565517000748) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 1777863) (lf 116554944168020) (lf 1777863) (lf 1777863)) (node (lf 62129856929895) (lf 1103486374122078256) (lf 62129856929895) (lf 62129856929895)) (lf 3375485))) (node (node (node (lf 13221666949) (lf 10201382936) (lf 13221666949) (lf 13221666949)) (node (lf 33538393350187) (lf 8265060179407863906358) (lf 33538393350187) (lf 33538393350187)) (node (lf 46734814781461) (lf 8456634468) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056413) (lf 8191327223218675843084) (lf 2056413) (lf 2056413))) (node (node (lf 46732801122309) (lf 819740902141902876) (lf 46732801122309) (lf 46732801122309)) (node (lf 1098981675319574676) (lf 1053944574500356154) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 51133398212635) (lf 1130500272888872972) (lf 51133398212635) (lf 51133398212635)) (node (lf 3211553) (lf 7969930293024530235454) (lf 3211553) (lf 3211553))) (node (node (lf 972861642219094152) (lf 837764095402262572) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1432213954964701230) (lf 1032294) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 9445746396616225063072) (lf 1103490771094913056) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3277145)) (node (node (lf 2617548835) (lf 7822257255745224917044) (lf 2617548835) (lf 2617548835)) (node (lf 58829979607107) (lf 116556286443604) (lf 58829979607107) (lf 58829979607107)) (node (lf 974965) (lf 1103492972131467326) (lf 974965) (lf 974965)) (lf 12080021511))) (node (node (node (lf 221195) (lf 963853889181499416) (lf 221195) (lf 221195)) (node (lf 8707709976289488486564) (lf 963870383869182006) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 9003002017000365523092) (lf 134701181263908) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69826438225983) (lf 7010483406417541988374) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 117110136348821) (lf 10469900316) (lf 117110136348821) (lf 117110136348821)) (node (lf 1107989974220161190) (lf 116561923440716) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510321741) (lf 1130491477332590612) (lf 6510321741) (lf 6510321741)) (lf 3178801)) (node (node (lf 18143888236565) (lf 11543756844) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235342531) (lf 963882477154910284) (lf 15235342531) (lf 15235342531)) (node (lf 61029808136231) (lf 1103489671851704356) (lf 61029808136231) (lf 61029808136231)) (lf 3391845)) (node (node (lf 55528894275619) (lf 8265060178308352278580) (lf 55528894275619) (lf 55528894275619)) (node (lf 44535388872717) (lf 1008923972329013334) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007219) (lf 1130514570432561222) (lf 2007219) (lf 2007219)) (lf 1032203))) (node (node (node (lf 918828892453707908) (lf 1008889887871205400) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1369121227842879504) (lf 100063612026934) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 9076798002144061571270) (lf 1130493675550572552) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3178761) (lf 8191327230915257237530) (lf 3178761) (lf 3178761))) (node (node (lf 118207768879251) (lf 954848890963263516) (lf 118207768879251) (lf 118207768879251)) (node (lf 34638576115739) (lf 14227996756) (lf 34638576115739) (lf 34638576115739)) (node (lf 69825498701911) (lf 1130507970141470742) (lf 69825498701911) (lf 69825498701911)) (lf 3473723)) (node (node (lf 6936696433977169445004) (lf 963864884968865836) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 117111747289221) (lf 1053954470105104460) (lf 117111747289221) (lf 117111747289221)) (node (lf 1126029114627145898) (lf 1103500667102363686) (lf 1126029114627145898) (lf 1126029114627145898)) (lf 3457393)) (node (node (lf 12282290339) (lf 1008905280631341108) (lf 12282290339) (lf 12282290339)) (node (lf 8707854109071898083468) (lf 123152819290202) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007253) (lf 122053643321438) (lf 2007253) (lf 2007253)) (lf 774702704831594520))))))
set_option maxRecDepth 524288 in
private def p32647 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7ec7c3c1bd04713e063158f589edb001c79ec62d1e7926261a6847307150b6e2af8386810318ac20684111b563c1c6d3400787822624040818f1eda3d6c3168345058e0b6c0ce8195000e3e0465f40078c8218fc0c2827500c23e1c1208f8908260184120808d000d3e2e7838de6931302047b68f5b078232ec0c78d89011a0174137862d1a5e0d1416d819d032a33e46cc89891a253e266a68d2502c222627c3ccb3195233546558097008e04642098f7381463dca7c2c04f000203ca141c283010d3e0e034827f0d161b863ce86e09f0309d4030862d1a660d1404582db033a065467e8db31a2e262608c841302c22622040c20701013dfe7bc80869ee73dcc0434f7d8f1a1a9a59dc62b16922d042d58b3a9ef7025c7a54f798d4e3dd63c686969ee71a6478180f29ee311cc5e842838d360a0c373c6790dcd1b4e0028386800f09bc315827f1e961b7c0038047009619ac67c8d010da63c1c111856d1a053dae02f80611a253d260bc8f448de70bc407986f30ce71e6c35140818c8218f4356825f078206740cc8195031e19cc03082750102356467a8d0f1a56359c04b84131e9204644c44f4982ba057c03b803719c102061e086ad0ce609d4030818f033206740408d3319fa36cc20987bd041a32224c4c0471ed51ef602380250122045c337c04f010e3d2433f408187821ab433981c1031e06540ce86410c7a097c11e87bd0c56020404b809b0cde351c7ac8d448f7b09d403089890dbe19ac34986d304461ef44af85af010d262613a827e8ce7063c0ca8199033a18b46c48d1319f23664697826f00be028c0238413012e021c34b86730d4e3dc41a2466f84ea0184315840d0ada262411186d50cde1a5404380971a1a13146a646ad8c5a18ac7bb43c18c8218f4316862b07821ab47b98f7504be3dde0e882389eeb18b41a28f73031e353c3568d6b058e0b6c685804702323dd407986a30cd619fc1048ca7004a02440274f75814606546934f738c5a066479e46ad8d5a0f0412a8d9d00c209646db8269033a380c7a181991a16011c0c78d4f012e021c349866b0dbe08ec13f4f71858e04640794f519e963d0c7a84f698f361b2a356ccd907823db40c78d4f01160174320863d0d5a3674132819d033206547018d0b1a4e05847b481171ee13da60238f431ed2021c13882031b0d3dc61078ca69edf1e7435746ad99b20f047b6818f1a9e022c02e823b0c5a18ac12882391ad6007401581951a4e058403486890cd61ab40ce819907a2380c6858df3014613140a74f6d8c8218f4316862b04c6377613381cb04710f060c783c08e271e6c389489b8806012c04386930d2e19ac33987270e2e106427c83848e3b1e7434a46b38762329a1e0c89b1eb636740308d4f033a06640ca8e031a16349c7a1811919da028c7b6808b0122026466c8ca71bf200cc03d83d307d60fc46f98ddd098a0d2c0a783c10d661ddc38e4f6d8146011c030862d0c563da4043821b043a2b5c0a68abf0d5a13f433586bd03593da605180471ed13dae05180871ed31a4c34a86970cd619bc33986bd0d5e1a9c0d6814f09f203d27b3c1f91ecb1aa47b1c7770d9d3d86079804f1ebf1a8c3cd867e9137254444d895e9e7b3cf41a24f5d8f5e1e0a7adc62d0c5608d27acc3eb079925f635581c303f219e4368489b8c8218fc31d862b0bd217840ce8199032a063c7018d271a9e140427e84c519da37cc78383cd0912226c4be818507d614ea7abcf0709113d563d887718f461dc27a9c6d1010e19e434d4f518322380a7a7c1c303f13d36365866b0dbe09fa7a5c27f010e1b7c7a4c79b0d253d1e315809b04fe1b7c3358693010e10042018f4099db05740af816119da33647a2c03700ed3d0e315840f08163d066f58f071be51dfe2dc867b8cf61dfa79fc6050cc63b7e76f861e9e7b17ac2f082e29e7718b41a24f398bfe0de427784588cfb19f43cc4f37820a0b8a79ac14902d93cce3028f289e630cc40688f2d8c020a5415f45218c72148479687a09e5f18443324f2d8f461d4a795c5ff085612ac27880d308b53ca631186649e4f17fc14b80d9057d1e1e3c385d48d6f1adc397c7950e5d3c963a487590e013c8e39587418f5e1d02790c7410f5e1e3a78fc72b0e6f1ebc39b4f1d8c5a0c4c18a82a304651bae3ca86ea9e37006400d854c9e33185c24a8f1781e211da78ac6230cc216dc3d687af0ef13c4e30f8f118a3a1d563c987950ea93c3e7828f0d839608ca785c2b90156038a784c35b07953c1e1ad83d0862f18b419583169e0b18b418b4f038eee1aa2780c329052e0af277fc58b1dfb17e42ae81cf8c721d843ca87a4839b07340e785f2886b02b421a4efb89d60fea77cc5e30bda120a3a6c79b0e993bde05380e49deb13ac1ff452992ba0cac55044878f361c9a240c4870bca1202292c5290a4a195a779cc97098a328a1c8c39109013bc627986569ddf136431383bb0b0e3bb626486390e823bae3d7879e9dd307441184ee78f221d7e3d1875e9dcb18e436d87810f4d1346313850309a210343304ee38c4e13641dd84ce9dc313542654edf8f1e3b763d787ac972f2e5c5d7848f17b92e5e2498499172d3b6e46f8321153d3b66193895a9daf10b4217801e8b4b168c2d280869dab3b2475b855f1d353b4e0e882009da3135431384f9084e132230fc5f70c3d) (ReplayFast.packedGroup 6 0x340c7fbccf91feb15b46854ff383263fc46548021032e3424675819519fe09dc0c58cf1012201147f7866e9fe3064c0cb8d0919d6065467f8277031633c404880451fde021c349879b0cfe3f3c66d80230246013a7f7c06100ba33e47f6cfe3195133ae315840b081e340c7838d00810b062c0ca80450c5618b416b8fd11a72024408b804f0cfe1a043cd879d0d261a8c3458ceb010a09ac1388da11b163d6c7f182390476331c00c80691fd705740ad4ceb832a062c69c81170122065c6e680450c563fac675809f01ea11cc6de8f071b82018c20580869fd706540c58d390122065c6e680450c5a3f3c0548cc702b601740ae8087081610142078fbf1b813fa66d082d719f93f9e0cc82de9fcb3f946934251839609427f2c3011b391c463c687109fc718ac316825304693e5e7cb80869fc31e747e5c695010d121e0438419090e1a4a060c023008a02440af80511f9603027efc091031634b27eec0a1013e34440c98cf69f7736241808da084a318ac3168251046d3e6e0898f9a950f3eec0d5411b82362a1a7edc045011201a40288fd99f721a327ebc0a301e53f5626a842709f2132a7e2c06104413ef634d8691010e1014205840f1f7e351237dc7a30df53df60228091035603cc7be86c09f37048c6784f498b6a2d0279dc78d0e2e0e1a42cc5eb0bc20b7a12cc2591f351fc63f880b7017623ea3f8c859017a1fc236cc6d900221d4433b4d4b8326065c6848d078cbe342a66ec6390f221e8c3d0411b823633c40978c748237047c08d8c7a950f341c6a58117193d19f633e873294d31ec43a1c7a30e851e4e3ca87928e5b1a6c04346f39a32064c67f46a18e761d643db469f8f461cb210dc62b0c5a086c14886a10d3e064c3798da119fe011c0c58d39032e37345348d8b04721ab400e8d7307a209ac6e0806308163dea534cdd3082609a40308f7a8f7308e46c546f383260c242f585e105c10c26315862d06122a72362c0490c5618b47a781f91f0e344a148c2910d43065434f429185221a7e59d8d268a0718ac4ac43098c561bcc7a44291832617ac2f082e1052218ac51a8b45067233fc169820b1ae5086e10d82918c5618b454e421b86120654315821b19ba2a1c18485eb0bc23f141058f6c843708ec1848f5b1a26086c7b58cdd0d3e0a44381870d0f72140c11e82471a2e32ac0c78d0d033233bc02381190d421d443688f4f1a22082463b8091004a1ef4027867f0f3606743518d250a0a03e2350c18f1a1a33bc08c80470bd61784310862d0d561b147de80f9006e01dc0ae8665035a02441a28c7704120b8a332c60f09fe1992281c23b06123d6c689821b1ed63374687819919de17ac2f0862b033a063c6928d0d0232140c3508a688a07011c280850301f21aa43bb86990d9e021c7a780911a22081463b43098d3e33741848d1899bb1a7c66e8f3b032a064c1698cfe9fa737042068dd29e7706546b98f3b1f87081c6ae4f3b8326065467f823b0c8217642f5862b0c5a076c15e818b046a34e46c58119047a091c6d08cc704123f3c09c8ceb0562205a66ec69f1a320b1c79d469f8c561bcc34f833719b90a4618f862105220cdc34f830b051e3376184823b0c5618b411a8d128d3f0cdc34f8cdd1f8617ac2f0862b146a081c16f4fc38bd61784687823d1a2e3d2410582de9e9318ac51a4cdd8c561bca34fc62b0d3e1bce19c8b448d3f0cdc184c1930bd6178431582e114690a4618f8621060e0c24148828f051a086c34f46a185c6080c003469f84761a8434f819518ee1bcc66e8cab048e0904687820f1a2d1bce0cc8cef008e1bca66eccdd033233ba66ec11519ba3d2408c8d0c8d3f08ec68c8c8d032633fc7e18cc71f2a3f3c0ba8ceb1a7204440c98cff1f9e33ac02380f30d461aa43cd87770d3e1b3c7e98f4f005e35cc1028d5c9f87091c1208d5d041e3682350cfc31a321a840c58d388d43064c67f8091022e3f44022823b009e19fc340879b0f3a1b2c3508f4f1ae63f4c6638247048235741018da09fa718b47e78ceb018205740ad801300ed3f3e3168fce9fa318b40108023198e33ac7e7c0a902ee056a7e1c04500c206540cc819d031e33bc6928d0d0122045c07986a30d521e6c3bb867f0d32021c207840b080a3f0c68f4fcd851e0ce418347ad8f5e1eb47994fcb8d421e743404fc99a2615b468f4ef39de631da7e3c98d0a02260a7e2c19905c53ede207840b1f6d3386670811119e93ef607980a3013e337238ec223010e1c7436a4fad9f7a3eb465d4fc38c563c1c7d98d010042045c0274fc18c5636447838d8e9f7f18ac1e68fb307a600840354fbd849a09046aa4fbb8d823ee63c686829f6f35ec7838d789ef3011c0438f7901f51be63d786f89f6b0b4c53d4fb38c563c1c1e68ccd07d637827d8c097012631ea59dc62b16722cec2d38b449f5f11ac5e84fad847a32da7b6c1991ed93eae6bd855f1bbd3ea63ce868a9f4f18ac6888d1f0abe3c1c68e4eeb8baa18e477587829f4b3e843324fa38bee3ccc7d0c6391dd61eb27cfcedd0eb93e762ab8f5d8baa3d743ae4f9b807201da7bacf750d993e660b0808700d63e5e349879b0d113e5601980768da716d459d4679881a10446ef466b8d961b4433586790cfe1c643694f938d2e021a369c6d300a53e463c687169f1f1b443a887189f1b01240258d789f13)) (q (ReplayFast.packedGroup 6 0x351c1cc8d408a4f18ac3168f0707a2350400e8473047203ec69786a904e23d8c7a744879b9a063c6a641fd890e07f436887510d36021c2d78e02890f16ac701447b85ae09dc0778045009a064423d811b0d9e3f5a23dc1910146017c022847b1a82121c6a385270a1e118c07d86cf8d521ddc36786c0890f064402280950806021c34b878d0d9a1b0223dc19100be01143158f0708f6351428783bd077614442938d47012a121a371cd250322343235fc4f701de178431685e9144a13f42808a1f143612b424141ad80a234b40c88d8301de063c6b985eb0bc20b9c0048d110c5618b40d68d6d047200741e88d7b098a1a8e3168a2d16421a2e19c8a94835b014469681911b0603bc0c78d73001234442f0862b0c5a17a41808aa3152a13142808d7b1eae2a4a028c05101de3cf20cfc0450f79014608b809100120114371819f0d1606b468c8da101463f5c7be86a302ba05843cd8cc70cfe014412c80251ab906b6371819f022e024413b8112833f1b8c0d080ef0012067c08b8091008a34446b980a31fae06b47be86a7197205740af878d19c61c147a286bf1ada09cc3dcc30106791b8e16987c88d7f08ec0228fe304aa35c46a9826d004a09fc027868f9f721b8a0d6c0091a22017c08b8091008a18ac3168161035606b436183010eee35b434782350476008403441ad8146017c0d6814c8d6318ac31681bd03861ee20d6c6b10d5e1e343ce86a70d7e03d40d684630a22143a3e4c2d11ae51ef6012804e81f3008407c468b822e0244135811281f30584034409d9b3a09446b54085808a0142004c62b0c5a065c0c58009010a1a2c04e8d831a5a3e1c6b68f5b047208ec00c801d02b60f440ae8d7b00c6045c7c28fdf03563df43618fdd0eee338c3478fcf00d232e204ec0850316065c0c986ad0f7a03e43e3809c81f318fc2f0863b0c5617a4030805d00c634bc65d8d911f823c1c7c08473091214ec6c985190fc10276356818b032a011404e8d8b1a5e02443e480f9010d1f26356827b1b3903e6042818b0d5a34bc048868b0f910276042811d1eca1a2c0428195008a02740008fd101e609cc7bf409d9eca1a2c04280450c5a03e40ad809d1ec13d960448f64843b09cc1348da081f305743de8195008a08747b280f9010e09cc13a8dd281f31a2c042818b032a064c02285eb0bc21a4c34b86990f361e343bb86bd0d4e03cc07c809f19be3fec0d684ff05c229b266fccb31f9e337a7b2c1450436062c04880951a8e32cc7c08f651a8908760ae8145043601140448fdb043a19ba3dec6ad0d1602140c58197032a01146e68d4d1b32024403082730f7a021c3e4c6930d2e1e6c3c686bd0d4e1f223dec1970c561ef46f88f071bce1044701468b810a065c0ca868b05a237323dec40d1c051a2e042800903160654022862b0c5a1ef47ef8d731a5a045c7ba8f851f0e35b47ad82390476006400e815b07a205746bd80631f361e74345806919723f8c6b8826d1e953e6e35f81aa9f0f00247c28f75010a062c6968117032a35cc7ef804500c209cc3374f858042008c65c8fcf19c53dd63158fb68f7b1f1c3de4f658ada353a683c2d11b811ef61638085032a1ef416886838c561a0c6e047bd8d5a02140a2821b032a1ef42b682d11b151ef616387bd1a0d352e1688dd29a0f08040e48d6a8f7b018c3568085031606546e98d4f1b3a09cc3de40858012051410d819319ee1ab467c8085058e341c7fa8d029a0f18ac341c3d1003a0802042c193032e3424675819519fe002467b86ad19f209cc0c58cf10122011403080870d321ddc3838d07068100260c58197032a064c0228085001233c467f8d09012209dc67586831fde021c34b878d0d9a336e315862d1e9e07e47c38cf88d07064c0ca800919fe09dc0c58cf1012202142f585e103ee0b9c0a2821b008a33f43e28d4a8013062c02680090d0602447d88d328d0702140c5819703260114316868304ee044c7cd811719be35347e780a91966056c02e815d0d821b443a88fbc8d8318ac3168f4f03f23e1c6974113808a1b043a886d103f2002c0018f60801302140c58197008a18ac316868304ee044c0048d4d022e1b043a886d11e9e07e47c38d988d83011434386ab1f09044e3418277010a062c0228091011232cc7e78fe319be34bc089809f1e9e3d9407940098d0609dc04280450d821ddc34c86cf03f2002404387c788263d0a360c68304ee02140c981950bd617840fb82e7028a086c0c580450d823fec66d87c71516353c2cf85a51eea07f266dc18b19b51b060428193032a17ac2f081f705ce28b2341c085032606542f585e103ee0b9c0c58197008a18b47e88d391b9a024408b804f0cfe1a0c342879b0f1a1ddc35186c11ff603cc07c8a6d013a13fc7fc4ffd9a8a3c1c6a04ffb8d861aa4022862d022e03cc07c809d09f23fe60ad815d03593fce04383410d323fc63bb87069fd734bc1288d2a99b7197c6a747c9808a18b408b80f3035602747f54085810a051410d818b032a064c022862d19e233fc048827719b63fa46a587c906721f7a6a5c193032a33fc0cb8d0919d618b47a5823b1eb633e410f8d4b1545336e0c981971a1233ac0ca8cff04ee062c6788091028a086c022862b0c5a3fbc04386930f361a247f88ca900423fcc7cd8cdb0152056c0ae806b00d20f4c11d83cd1eb6) (ReplayFast.packedGroup 6 0x89c2b68df11e0e0f446f3834705b5044e0048d2500be0114315862d047200740e583d11ace37c4012840d08dd03e60d680510332011420980f90226059402f80870d2e1e3438b841904e235cc6bd865f050109c613881990c5618b40de86b10472197c6c88281898a2c82138c413008a017c04386990eee1d3c349879b0dbe0664138855f08e2104c315862d1b8236f46c58da1098a08e411a801d04760e3c14084630b4e142a238c65f00be104c59087e1098a36aa0b2c0510332104c004862b0c5a344468c8d171a26197c11c87df037a1f82089c0f90826002403081651a22345c0e187e081f3104c0d68009008a18ac07c821b08e23dac6898fc9010e15b478383d10d2e3e9c0898d1c88e300240228fe319560174010846f810e1a4c3cd867f00a503e620981ad00a206340cc80450c5618b402f80870d261a5c34c879b0f1a1ddc33f87170d9a1d3c0b2841901f234b469c8d451a5e3fac32f84c50472067c28580190d82043c23182c7021903e620981ad008a017c04386970f1a1c5c0b284190d321ddc3a786930f3619fc3448051033218ac316846f0a12197c23884c51b2208d47f1823b01f2333a284c05f0c5618b46c582351fc608ec07c8cc688e306b4028818d0a12145c28c84711b1e36541cc8d9288e30024320863f1fc609440c2890f034a05840cf8cb688df104c0d6804500be021c34b878d0e2e059420c86990eee1d3c34a879d0e3601440cc86210c5a1aac6308d731af6197c262834d078e2b0428585091822151c2b282ff05f211c423785131dd51aae209804500be021c34b878d0d9a18ac316855f1f121aa66c58d910cbe13146084419808a18ac31683b707a200741a382391ada0b6c7e04165882606b4022805f010e1a643bb87070d2e1e3438b86950f3a1c6c36a86af0d261e6c3448051031a066431581651e0e0f341e883d3068e10641aa84151f021aa435f86ab199a05847df46bf80be35d465c802702c201aa355c04505b51aa602286a8883318ac0288199031a104c022805f010e1a543ce86af0daa1c6c34c87770e0e05941e883471e0e1a5c3c6871708321aa669682db1a811066028818d0c560664209804500be021c34a879d0d5e1b5438d86990eee1c1c0b283cd07a61a4c3cd87270b5a370c28c841882cb017c20986210c5618b408d85ad1ae61ac46348dc1098a15b455f8223182e0f141e382fb060619640b245ad8cbe0c0419f411b8c5618b408d8d388a4f15b455f41ad80a206340cc80fb001218ac31680910126022404a8d0d1a7235346a78d331966351c7f18f811a5e046e6a283010ada131455f405181f6014400480450c5618b46778cf71a12017c08d8ceb035a33e411c801d1a1609e42938271012602247f68cfc8a4f17842f4855f1a020e3c23dc39f090509c67a981fa835b0144685805119ee09c407d8d0919d6046c0048cef00be316402286210c5618b40d68d03098a15b460b8abf0cb2197c17d830319fe063c6788091010e1a543ce86af0daa1c6c11183c5078e05962ca800d069e0d447758165029d06b608d80450c563c1c1e88d01068e157c1c387190ea21b440fd4113868e3cea07dc051033633dc08d800919de017c0ce8cff04ee064467880910bd6178417380450c5603ec0fd81ad19fa342c2af8d011e0e340c20680870d261a543cd879d0d121b540898cf9060215b411341ad82360024677805f19fe0c2468585ad0fc1046e315862d037a070c11c8cf881f70114028819b033a33fc0048cef19ee0644678809101f6017c13b85eb0bc20b9c36886cb0ea21e6c34d86df02363fa414283090b4a342a08dc19b00a206446788091001233bc02f8cf7033a33fc13b80450da21d4434d80870d9a1e3438286d70d22044c67c81c306020cfc11385af1a15044e004819b19de017c0c88cf1012218ac31682351fc608ec07c8ca881f7017c13b862b0c5a336c36886cd0ea21e3434d8705010e0cf41808cf9047200741e88d03081a342a028c5eb0bc203bc02881ad0a4e0cdc16b82e70d7e046c089808908f60b5c13b804501f636cc66a811d1fc63f5c4be8d9881f7028c16b8277008a18ac31686a9060203ec0fc81bd0472367432f8a3a81f71b4436687510f1a1aac38280fb06821404351411385ae09dc08e811283fb18ac20684111ff9046e02881ad0a4e0b5c07785eb0bc20cdc17386bf008a024c08d847b03fa380a23dc2d70d7e18ac351847b146907f602f82770c5618b450d8d99060228940fe8a22943718ac3168239046a007411d83d11e9610346f8411b808a09dc16b80930d7e017c004811b0d52286c32f84131fe5286e315862d1ea23f94362c23b04691afe13b80090dc61b14366878d0e0a0d0432f8d268d5318b435f8a1c8a4f00242938d1900a234e40d680ef0bd6178417387850d52121a3f0c279008a024c04386930d2e1e6c3c686df0d9a0a140fd859f1675149e0288785090e00240c785271a191f2611c8d2e8f0b06440ce8d388d530b4c35446cf8f461e142ea46a98d62028c02f80450c561aa40fc86d10ea21a6c3558fd701f6047c2398dc71b7a3c1c6e0840b098a021c536809509fe370c2988a628d5309e46e94527835a0144316818f068a0b1c08d82791a9d046e02280a30a4e3514205805f01de013436086d10ea21a6c35580871fae03ec04a811b08e6))) (q (q (ReplayFast.packedGroup 6 0x20c0a5804d0322063c0c686ad1b16363c67c8d991b3a364c32f820317ae11ac1a742038002001c04a80830d5a01340c8818d1b26363c0b2c5e10bd20e64241414b800e022404a80831f6601340c8818f031a000435685e10c5a17a416a828107720c0416c814b1be2197c0b284831bde11ac55c41658106001c04480951f66052c6f683991bbd052e041804d0322000416c86ad0502063c16a811b860218ac316856d1539020e0268191031e063400380950112000435685e10c5618b42f483830912020c08d816506022afc55b8ac1044615b432f820302963422111ce0308e6342a0b2c5e90bc20e0c244862b1b9a33fc6e98dc3198e11cc7c0824317a1046e2f485e1070612246c58cf91b323674239865f17ad020e2f4804d032217840c683830912063c00380950112024c00086ad02360ee40b283010296080c26280831b65052e111814b19aa3e046fb414b8c5a052a111ccd91f0237e2101cdf31be2197c111408380021ab40038089012a01340c8811b031e0594180818d0772028c04180091ed60d342628e030ada0d441018d6682cb37346e18cc7098a05921dcc30319523e04682411b9b3232ec6c984c51f023642026c007012a022404880010d5a01343158d2f1966351c7c08d451a9e15b41e28d4102360cdc0cc805119e2131408e886f0732050208dc0070122022465980951a8e3e046a280010d5a34bc6a7856d0c5618b469c811b06020d2c55f8d3d07720fc455543c5800e02440448cb3012a351c7c08d4500021ab46978d4f0ada178431585e907060d3408d8337033206740288cf1091213147b8411b800e02440448cb3012a351c7c08d4500021ab46978d4f0ada024c699808300123dac69c811b060235340cd8cf101460d441018d2a86a3011401281c10db2089a1a7c3991b290d0632f8b20867f1a7404343039a12131468142d99c06131416c42fb8f1a19c216dc04508dd0b663158f4085ab18ac6de8dcd1e0e13146e042819f8213146cc42438ada3702003c0010416001a111c5e909ee17841c184890c5a2b0455c84c508e6340a0fec0010d5a00240a8c21b1f92349a0a7c56d078d045e17f82f91dd5020632f84c5121d01463c28486800f00040288081000e3682040c051022e02046db411780021ab40288d8904e6002468b830118ca3dac02286210c5618b404386950f3a1abc36a871b022e369c7838dab001a36dc2b68ad7157e089c11283c30cb612fc263800b038e07142ca814d064e3baa006c273060200340078153077e089a08bc00900021ab47b580511b1209cc02280870d321ddc38386970f1a1a9c00480511a2e00043568d89060201146db814f1a6605446d9819b19fa045c05182d101e505463568d8904e616b20a7c3830bc218b42f4818d032233f42448db3029711cc32f8ab880a3052c00480010d5a3dac02286210c56001c08982430f0a34e468c8c691ba6362c6e6818d03fa33fc04380a30d2a01443ce856d098a1abc36a871b02a6053c1e28c17078e0c0c17d84e70cb2003c1a8834f02a2088a121c0010d5a001c089814b00123dac022862b0c5a0a040fe808705aa1a5c6868d2f0f1a0c045518a9d0e2e15b412141fd881a07f216ac191031a052c00080070d5a044c14080091ed6011404386990eee1c1c16a865f0dc63664684830105a20cf216ac00900021ab47b580070226011404386990eee1c1c0c6833f05aa33e41808cee85ab002400086ad1ed6001c0898045010e1a643bb870705a20d02140c00900021ab47b580451a9e3f940c681911a16380c7a180870d321ddc3838d4b0679090e0fe80450c56197c2d582810322351478383d104863502140c0450c5637c478383d11bce090e1a3838683fb18ac0fe8413048509c616c82d51dd5090e208819104e105461218eea80a301443158dc10d063c1c1638dbd08e63de20a5c0010c56001c320814b05021ab408980091ed6011431e862d08320b6c6938d9d1fca054454a8a9d04c63d2c7a383bd1bf23e046f942db801200043568f6b008a0b6a20cc00900021ab47b580451ba60b6e7a5862b0b4616a45a2428180021ab41408d8b047a3f0a140c62b00021ab4004862d05022a7459d8fe485030004356862d05022a8c2d08d9d047a081c6b54281801200043568f6b008a3f9410f85a50d26081c3cd8d550cfe04b43de414b800218ac00386ad001218b41408b49163a2a7c5a0821f1b3a344c6c5865f0296052419c8d99033633e408b8f7c850300043568007022600240228f6b0c5618b41418b49153e2d042d78fe51ba5088633c8deb081237ca0e1cdcd033633fa0d6c693010d05967c08dc080af011402b4151860224f2089c21d04da362a07dc62b0c5a06f40e187c880a318ac205840f1b823c1c6de400180a2066400080f981f209e413d8d7281f3361c13b8dd2800306b4028818d033203ec00480450c5618b407c8d871a4e353c6e98e031e86017c04386930f3619fc0008d9d0472072c6b5812d033d00060048d2700be01147a180870d2a1e7436a86af0c560c040e18221047633b40a68151001a00042628df31e0e0f346f583d31f3233647c0889b1bf103e60d68051033203ec004862b01f2360c6e68d25022636641808165081a1044138cf8b1be105960898d9903860024692805f008a18ac04386950d2e1e743c686d50e2e) (ReplayFast.packedGroup 6 0xac0b0808b117a3e641dd88b6810318b4315809d046a08ec7f182510102013204ec5eb0bc2002c173804d0742080a028c5eb0bc2002c173804d070618ac316805104a23f8c11a823b01020e740008c8318ea329c7798ca305ae11ba040c05f074219e2028c051060216a404040519b3a35b467c82d70b59002e026818d0336002c1ce8050810318ac3168a23143a15b416c40518002190431f8ca71de6328c63d83b9190a3f8c0c2808118dd002e0cd818d01f201341c186410c7e18f442c800b1fc60fec0c284c100a1002e02f862b0c5a027418081c31c060d446a68df7081a15b400580990f3a1a543e58086838713141dc85a280a31a8c02881491165059625c853e813b18ec31f853b0c5a364c69782811b3214645318c0306722aea028c62b0c5a288c50e83bb1431013602f8f8d044203e40268dc11ae6020c6de86b1069a157c04e8cff014605942b68d8b044e09446ae802b002219b43ce86950e2a021c4c4808b00a1059604e8cff0bd617841738d73010636f42af862b1f6902766b980831b7a157c320863f01de06340e18d39098a0f1c2b68d8b044e3f8c0b08185121101362f085eb013a35ec6f98fab038a37cc7d586410c7e06340cd8df10cbe01346088301029236444908fe30309027604e85e11f1a017c320863f0bd618ac31681fd05ce05940c8822505fa08641288fe3046a08e40c2823b037a0c0c1e08d7919ee34b416a8d53069a028c0b0802b0116004417d80688783000416b83b118e90c0e00083030762320a181c3b10002324c6378c7b0abe058445d42fd8762080a112c0010d6505960b2809c83fb02740cd816587620f0204ec5e10bd602746bd8df31f5605940e2c2e71a060b5c51941659bda18fc31d818d0336351429d8df10a32197c613409d81f217841108f8d00be17ac315862d03fa0b9c0e28191013a01947f1822505fa059416a8d7d1a5a0c042b680990b4a2afa0b2c2d702ca0c0467c42fd8c5618b417e81c78602071a101c001190a0c041014225800218fc31e862b0c5a329c6c38d0b1fca0b5c5118659143902761108f8d0c8218fc31e83fb030a02741818d7d197234b41eb822502c222d419c88f2860718f431f83fb0d521a74344409d8c5a361c6858df919b2027416b83d7060228620e2c5eb0bc207f41738f8d0c7e18f4315862d0a4e07147f1823504720fec181823b037a1a0c168868c83fb03e41108f8d00be17ac2f0818d03360f040fe81c504a20b7c35184c51ace37dc6a68fe30d5633520e2c50b1b31027602f8df9038a02746a786ab87ae023c0158f988cf30004653840d1906012433c46a98c7a18fc1fd82d71a0a32a468083d7044a157c19c8b848d1b3f8c10c862b0d121a7416a868d1af91a26315868914cd1a76315855f1bc23334346c3d7148a16ac525468994f60eec521468380be342c6fc81c5013a37ac05186828cb70bfc17c865b1dd50f060008c83194e324c77983c119451a0e1a6802b07ae023c036801105f70bec34643038c7a18fc1fd862d0606341465483d7154a2dbc19c8a3c8cf300046418c9b18fe31bc13b802b07ae023c32ecf9700d916a632e8351077216a232ec4c506060b5c6c141658c5618b416b8d011a163fdc0b24659877628641d583f484070004315862d190631d41018ca68a4f0c042f585e105ce1a8c26285271c0516b66cc828108df197c53642fd9b3a318c310862b0c5a363c2378a2114ce2a0453d82ff05f2131c25f865b05ef15ac2b28eea843b197417b82fd0439168e701863f0c76168a0fec3010c5618b42d6856d15ae197c0fe45ad8c7e18ec70184c50762168e29d85a31bf116a61678d868b4b3f8400545a38c5a0c041dc8abb0a32353a293c56d03f9144e26283c48a1736746c7846f0d51142610a8c8c89830b1c3518009098a0b3c6c144879b5636242b68db688e30ef4351421d898212f47754113843a044c6c4446f9b3a157c6b644198e2619fa1e3cd73010618ac6de855f18190f1642c86a28783197c2af8c10877318b4180865f15810d46315862d1bce36647018f070602149c6f8408182c202021a7c79d0e350b566b68fe31971089e6638fe31b15001604386930d2e1e6c3c6867f0e2e0e140028052844b18fc31e806507ae0fec315862d15562ac42d58aa884070b5c0e3c56d144507166ce8fe319b1002e35786d50e36002a006c05f0405002e180827300be1884315862d098e12fc006856d0786089c1128ad707a6165400581c1038e071411d865b029a057419380671dd6315c62e8243807201fa111c26d04ee35c2101c0a305ae3de20fecd831c0618ac3168de702cb157c565414b8ad63baa041c3c11ba501366f9862d1f562b42004c2cf1af5001e04386930f361c9c20d40018012001c0448095000232ac6908f8103f900060038095011218ac316804d031e06440418fb3029600040b28dcd1be2380c180852682cb00040a58007011202540418fb3009a063c315862d04062afc56081650cbe090a0b2c14b0c5a080c5608007012a01340c68d0b1bf2059455b846b09fe37f42988aba82cb01340c68007012a020c6fc8deb03220592101c001000e0254041814b01123ecc0268191031e06342f0862b0bd20c0467f8dd31b8215b410184831f5e371a101c04d031e001c04a808300020c046e183991b7900060008007012a)) (q (ReplayFast.packedGroup 6 0x3c9a15fc03d1e150af630082c08523180416142838c5615ea140c62d062509c62ff845a84a318ac2be42418bfe1182113c5ff08b908962ff8458844717fc22f42218c5615fa10ec62b0af1086e30082be8413180416242038c020af20fec62d0631071e3168314838b18b418841c38c023c02000c001193d06be0008c7a83030004637417f800231da08dc0011919013e543804e8227152400f41118cd2195a07dc7810db502760c0865502fd021e136809704fd014637086d4809b1d44384400b8e161c7a004c0010c8217ac2f0863d0c5a00240a2819300160b8410d804d192e340c6838a1700a21ab46c8821f1266081412f405180120134028818b1a890146026800b1b5635ec2f585e10012064c1708d031a0e370451d862d142e1f14023826d028a086c04b80511b223d6c11d8f7b0b5e37ca028cf4f043e3d32026c009031600240a285eb0bc2064c170821b0016013469c8da100a235cc3568d8b0ada020a028c1450de6011c031821b0c5a0b4c1358a2d142e0ef47bd823b043e3d6c6c5404d8012002c0d78063028a17ac2f0819305c2086c320863d0d460ef41dd80510d5a0814089825f01f602740268d2b1a5e0b4411e8932809b011c08981450bd617840c982e1043601347e78086813b18b46c482d10139021e02382d1010d03ee03181930386071a028c009001606bc1098050810f18b404b8f4b010e285c34b821f0f1a3394353811a81f30ecc09e4051832601442f585e105ce06bc03181450436088c35183bd077e0eec0e381111a6634b469582d701f61b0436887510d3619dc043808d19be027c07c41118446064c028804d1f9e07f404b80871e961a4c11d879b1eb63e5435e815d0221013602681c504063eb47a54203997e35646c4824700561972088c1ab0222338411e8ce483fb01446b88ce91ab23fa40df8f670235071e0c98cf119fa33d404b8f4b047608f47ad8cf8835f018c0a2821b032600042f585e1191a322463a818b04da011c7d881af1eb61ab411d82e708e23d2a0e1c6ad0c563fdc3ec41af80c6064c0008c891f6231d463d8047035e31cc04f8111032e328c20580870d261a5c3cd878d0d7a1a9c0d880f301ea0b1c27c86a2835f00046428c8918aa1904310863d0c5a3f3c63782630482140c4a8819712be24f42b4856f043a328a08dc09f022203ca005c009028a002c148820900161ab40008c97190a15b4653411780360e0207cc02f0021002e004818b0002142400481930bd6178417382150015027650b821f12650146023804919ed002e0a2821b032600046418c9718f631d4024827700c60b5c653840d0ada32147ad82511fc608ec63f8c6f011600ac32e83bb032e29b432f8ca280130004004800b041a31da006c01d0701002e0068051001a370400486ad1b16002c041856d1b4218ac7a48dc2801b0024356862b0c5a00346c8830115462a741018df2801b0024106800c809b025c0458cbe80170024000800b009a000464b8209001101360048209001b000465380010d5a046c642400b84123232004c009001600346938d170da63482006c001076231da004c00b001200340c88da11ae60134028c00107623232026cdcd04d6012402f8dc3013a1a5c3c686cd031a33fc16986b103f100360048d730016368413580490002323402f8d39012e020c7e980870d261e6c36f82850b6a0ec46e14009801a06442f585e1009a37cc6f8865f05be002451d404d8bd6178411085131b0631ac16f82cf00a10036005822300be17ac2f0862b0c5a00346bd8dab1be635140248097035e37c40cd82e71a060c2416b8a1714760c042d785a11b221b14141400d801617ac2f0862b0c5a01340cd82e7001a08d407c8d2d18b6353c67882d700a103e611d85eb0bc20b9c35184bf098e088c02f86210c5a045c04b8309077a070c2b5856501f2318467b8051008e0a0c2d0827105f22a8a0e1c0f91b0d045e2f585e105ce35c46328db71fd2014635184bf098e188431681fd061100362f585e105ce088c315862d038600346968d2f1a9e33c416b81c6801b1a8c25f84c700be1884316809706120ef47fb8047010e1a643bb870700a215b42b5856518c635b416b800d142e28ec307811680a3361c6ce82d70f710136005804d00a106be0008c971a8a37cc02f862d0f8e197c0438b2115461a4c0a4879b0d7a06bc28c85171bda0ebc6f742038b422a7a0fec56b0aca285c32d8a3a809b002c10181fd009a08841e2805f012e0124111840d010e1a5c3c687170a260e8425f84c718d6103402486210c5618b46f3834d0abe0e2c54d8b3f1672183c17f82f905ed08862898e02840700046538ef30682328a0fec5131a990716320863d0c5618b46ee8234838718ac31684871f762a720a8c09b1e9503e60248f4a813b026c202808681031a6404340518a2636ca026c5131b05002e00085eb0bc218ac31685e90016346468f8c771a22018c024827702a2349c1288fe3046a10346878cab047600ac026865d011e022c69086e31a1a13dc32f818d075e0b9c6778d2309060b5c2358a60809b000463b83d907ae346c1d28d208017002c0008c8d07420132005c04d0002002c1d08c96801703e402686410c7e17ac2f0800b05ce01440c8809d04a23f8c0c28081073a017c000862b190631d46538c7b18fe31bc02482d7081a) (ReplayFast.packedGroup 6 0x173c21f855a8e5313743944c59864e165403382fb078a0f9262bc61908fd1c8e2c585a10a8a1c8c2b84c5589aa13f42644c178b3e151c2b84c0382e61adc22741178026045a5e8c5090ef92cee1b38226959739b41678e66957f13742fd828f0672075a484c58712112ae62a185f91dd52ade55b8e3307aa38ba55bc3d707b239c2555c3ab04492aa63ba851e950f107429f4a7b88be1122536c05b027d299e1dd8ed094c313cc1fd4a4b896e09c2522c149060d289602d81408ddb0f043764a23816a061a510c4e9094e1bda50fc309090e05c250ec5450aad286e1dd84c89433126c4c4c425089525f621184910895243e272861701e2124405c84771e3e112a484c545043e0eec2bb48bd85f619ec2db46ff88b21bfa3bfc77f05f522ee17d83c10aa9226e22c85728f7b3e842b741d78c520c7c0eb47b98f721ef2437ce4d02ce38e23dcc7b91c96059c71b47bd8f7a39da42cc45f08951f8627e84ca8fbf39ec74281611c7119f633e844a8fb3149c3d946cd8d9a0be23e5c71b08911f262fb861f0f221f1e3af82ff0b92155a3dece4702d238d23dcc15f02c238b23d7c03b00f51eb6082842b044a0e5424247ab8c4616242d582ff0f621e6a0ebc589043e0bf437c830483ab07540eb85f28f5317cc0eb8f048f4f1d0c3a9851e8f4b01ec19980788f4709dc7c947a1837e07923cfc0d504111e76129807a8f3718342b747958b161d223c6c7ad0f1d1e2e1c6801e8f1315142ad47878b721e1633d87968f0729a4265478188061a541c4477780420f5c035414d814605323bac47106051dbe2cb82828edb010400f405184d209fc0288fc48ed70a54198821a8ecf15cc3b1c337043207123b0c46f0f6e1d1c22c85a10ae21d662e1857a8eaf087c2d08ea08ea313cc03a81888e9f0b4473247498a86155a39fc423091a112a39dc5630e730ee43ae47338a860b62394c4230e511cb62a18f9c8e531234161844b0e5e1eca393c0d1043503b6274822481cf03b400980e68e4b16842b747238aaa1c8628487728e3f0bec33d85bc8e37117c181471989fa1c5e26a851e8d5f161435747158d3e1d7c2aa85cf089115d62c185748e1f0a5c10d470d8c321222385c2950dd11c2630c82e08e0f10ac113470580b6050a381c2fb08b215da37bc42b04e11bce14a82bc8de312cc11246e98c32041417046e3845a0c5a2bac5a10ae91b8639786fc8dbb0cdc14046db88b60c0a36cc619020a12c424146d58c32041425584828da713f426646d18e8a1b36397844a8d97105c2c683e08d93037411146c5877e0bf2361c4990896112405a836703120ffc0d084150a451b0619586568d4f135c35346bf817a05c20b7c1a102dd1af611682828d770bf414686f906151ae666e861e8d6708b40e246b1851a0c2a357c06300c21aa2356c0df04111aae3c987728d5315142bb46a7884a133a351c6530caa0fd234ec03b00f11a6e1e683d106aa3bd234ccfa90e291a5e1c386958832014a026c72d009a0cf2349c4ed03111a3601980788d13166c1fe453d897214de29e86470a6d00b6047802d07be01b2089c54b02250d761af835d0be51a0e19882028cf30a54101467780420f7c04286759fb201aa338c59704a119b60448021010919ae27786568ccf039407680ab04051996254842b1e71198e1a4838481e70b4c07943f382fa0fcc03c4661819207a400f4261839a07d212ec2610ca6097232ec58b05fd196e01c825b02f705ec03b46598b2e195a31ec1cf0ab502be00c80af043607d231dc59904c50d5e1ac83570be518e60428f5f01e50b96135805d811a00ac126805c85bb0b742f382e48c433e3c1c3405d80ba3e0a2f0c05d0cb917563118fa48b5b012c335428584da0a120a7c063029d030605080c08b53188c7d145a580ba3f6a2d1c6291f9915fe3118f3e8afb188c7974053808a014a02ac04500a915d631285748aef18942bb45738c4a15ca2b8c6250ae1133631384cc8993189c26445598bf215622adc5f90ab5053602f814c83f301240fc406d80ba01b20a9c05f02a50e1e025838680d3017403443c380c60f0a1c2c04b07090e26025838883f701240fd40f5808e03d207bc04701ed01ae02e806a856b17f415a444d8bf61132228c5fb08a1113e2fd844e889717ec225457b8c461982182c6290609133e31384ce8997189c26545798c4e3b82186c62906190c2e314830a860f18a418344498bf611222b7c6230cc515ae31186668acb3b6446f455d8bf215722aac5f90aa9155e2fc85568a4f1e543c345138f2a1daa285c7950e7114263ca876085ff1e8c17f45038f461c8216bc78d05ad06b63cd81ac898f1c3438144c18e1a1bc225fc70d0db9121e38686ba88e31d643ab446f8eb21d22230c7590e75117e3ac873288bb1d64392445b8eb21ae222cc7810ee90f1e3c0876c878b1e0439143c18f021d8a16cc7af05b10efe3d7876e87731ebc3b3438b8e161ca2149c75105250d463bb874e86831ddc39f43198eee1bda18ac7770d850b563ce82d486271e7438743118f3a1b22184c7ab0c710c0e3d4863885ff1e8431c42fd8f3e18e217dc7a70c710be63d2863885ef1e2c2ea42e78f12175216cc7830ba90a4e3748292802319d400842d78ce2004216ac66d0021013e0488045009d03ce051804701e50b163138fd48587188c33242c18652)))) (q (q (q (ReplayFast.packedGroup 6 0x11225b2c4d709c613745b24f5f828a071a7adc58912a93d5e28487489ea708643544f5185f60be41e086eb056a17442ab445188a21d927a7c4ff0af53d3627182fa9e931aac2b84f4785d624ca7a1c28b0c2a0b627a0c3830ac11f2e2fd87ca9e7f0c8c44c4f3d89ba235a79dc619020a120a79ac145066e07f2797c7630add3c9e50a85ab14193c8e50589d89e4307446854703878231821f1c36d0b0e17ec18182f90e06117428483e3048e33d21b1c36106c53c1e17d84591e0d3c7e247849917b13c562fd8f0b83c238aa772c5851dc93c1e2a385ab0ae13c061b68cd49de70c9c4964ef185f2142466a4b79864625324b4cb790b2616444b44b79933a16545bc4ee58b12161c4b348f59dca093a474caf709c22342472c8e91de2239426f88f49de313842738b4e91d3138c26e84e511d13b7e01c807891cf239c76f4ee191fe139c5ac4edf95be139c4684ed9960237be6f789c69cef1bb415a4d599ab222a2738c58515cd399e2c3858516f9399666a8ee718b5392e2c3858511d5114622f84509c8f18245894e4385d628ea6a2c36d0e2a3512377c6ef0982117c18485cb089d1c6e38d84509c6f30842468be69c6b1e44247861e9c6713fc5544e2f853a0d0c0e24e2d832a0712715c6250a8a1614708c1cf0aad31be31285450b0a31ba360c62d0d8138361d686969c170bbc41d4e098c1e14042ea4d2f9a5e23626fec51f0eab1d5430f4d399a72274a5e6c4ff179937e63b9850918c137de2fb85f9140937ce18e8aa09be30bbc41a4def85d628a26f6c2ef108d37ae17788389bcf0bac5164de185de21026efc431003d34b62288449056210fa354c5850d511b0e27987910f321a7c23886c29a37346c6964ddd937a05244544dd39eba15626e6c44f1b8f117c3b24dc39b66275a6e0c4af08fd36f62f685e308fd36de2d3857e9b670c944704dab9b12109424c86d09b4f1b6c0b94da188be113a6cec5430b1622ea6ccc77b0b6d365630685a70af5364e5a085a71671364619288d49b1f0c9446f4d8b864a238a565c0f11595282e2d085ab141536262128c549b0f109462a84991e42316a21ac4350be5360e21985f29afb0e9c29a4d7b884a1a9c791844897b714045ed4d79817a02ec3f44d75985213f460a46b1863a1ac26b9c59f178135c62d08ce09adb123c2258d6b88be1e6462d4d678f32187a6aec5a10afd356617588b29aab11643da856e8d8b188c3624d53924a02f45e34d4f8bee17ec4f54d4d8b4e1e6a6a5c32511ad344e2498d129a8f188c17f8d458f22316a6a0c7210aad34f62c18c3c8d8b15d42c186c49a730c9446e4d338f22187a697c1a5107934b64de8d2b864222a2693c13d075204e2692c9c7064a2342691cb351a430bac5184d1f815203aa428c49310a10dee1bd83fe9a3b160c2c28bb48e0718942c287028d770c7435d47038a8a1c0a35dc6290d75346e18e83251185287e2fd8325017a287a68cc2eb1469345e626858b1871344e2d384ff19c1344624c848d13e5300e2728c0298b3139c62c466183e21982057c0a7015d01a604b8068998f183466347a380921e8a3c0c0950f011eb625587ac99eb161467a4ce38642338a66dc59919b501b6015806c9433135c50c4c5d8b423172631c5ff18c51d862c187608f4300943d0490f8846243a369c4d50da519de0478676850b025c142414f881a053a060c12301811bc627486f08d2f13cc34b47898b0a1e2260bc583182d1c9e19887268e7f137439f4d0f8c5a056c00d862b07a206540044d05852e34121f9c03707e5000e2af80029a1b07841274d0b853a0b7a684c4a90449341e25884809a0b0ca40e24d038b161552680c5f105c5008e0918023009d07ee14b83290501000e00181fa99ff0c744064cfd807a03aa67cca910642234267bc32111a5239e26b88e699eb0db43c44b8796f62e1c2c6858b16f12e1e5bd8c370b222e1a5bdc5830b0e16145bd48e789ca138c4734cf1864a0c9c498486f90de39ea677c4e904e133b630986090c1e312a675c58b0f2a155c2a28b7e99d32efc1b68b828b4b00842d24ce597a216e20fcc1bf04ee07e209ac035014e04d40724ce389b63cd2670c6051dbe15ea0e8c1d10465337e2cb85490792087266ec48f1655336e116825e8e77150c3ca85a70e75336601d8076892b124424a8497176133562c8855498ef157c63b4ccf89e60622034c16900d1333627782228eeb135c21284488a5f1dd4291452b8a5614bc32b4069849a01a2036c24d00d9331e2d385608f5b18643d64cbf805617821ecce2b07b238224c4c4d7131132ee16c878e997315142c28556996f17b42f184848b5b18042d64cb38a861552655c6050af51a5e2cd807507fd003e0f085930ab9000e00780030d2d32a605a81a10271329e19b8728994713542ea4c9f8cfe1c4c1c24c9b8b162aa264bc4230891324e30685a70b163c52646c1211c21322608c8e0a990b384408a8e0c990704b4093811d1c851d4619987508b5b0cc477841fb8b5a07ea63fc29d18f70cac1404c7784f207ea63ac355079531ce1968ef082a713140a9436386c617ca637c2fb08b215c2635c4590e8d31a63c8875f0aa9300e033832718053196303861e98c710ac30c85f298c315142aa4c5d8b0613f462e85cf0b8a15c47aa857a98bb13f42c1876118a9316e302861e887f) (ReplayFast.packedGroup 6 0xcdc80f81450fc211bc3a187b70ea615ac0d4c51f0a3a16842d885af0352001a4d6c5930b0a26b2534cb0114722d0c5348d0504322d2c2a28b1f09fa3d545a34a69852e0cb419b81c31e1e05145a58b1f09ba13f43f08a690af93d562d08b9d1eaa15ca82ccf5d0e91415e7a3892c9bcf379c4e55021943a40843b24e2b8c1609166bd9050847f164c2fc823f05fe0bf4715877b077e16e411e903e847f08fc3bd875f0ee22874122903e9bf337e481f502994520bb48145055a0623d1a65dccbb0c3d414e2c9858512e9414630f8ee71439413e24e848f10c1413630f8791208b1d7c34f8a1d208a112a4d5c9ab09950f8e31283e286a302041a885069e430a7479047838c1e109c28087831e513f3e7e789cca0970cb44fa4ccf80e2333a824c5090f29185e14586170a4d2ea626e84d51751411e81f8f550ad50f8e1dd83e2a08b02d40ed82909a8313f426a81c51e0a0cdc0a285d50b8a15e2297c4170a5d1d6624d8730849713f42fd82ff04961ec43ac4b5d83b6080a125c4fd09aa0bfc17e87b10e820efc2b587e10ae60cdc5ae423f8a8a16e411f824b1a8240fa821cf0b13b126767ad899c9fdb3fb44ec4bd389fa13fc5e9424f83c2093a820c4fd09fe217a7f4c4fd1fd135566aa903f8a8a15ca81ec32312a91ea631687a9115940ee31281cf18c140e626e84d5173d27e619689f891370bec2a2889aa06f0de47f549ab935611da81acc6b0ae13d4e2278dc718c135ee0ed81c28e630eec1b687751af61cc40a284591ea63c12819caf9138e2534818c5f91e1540be1ae838ea05b17e4715502b86da1dd46e3855c960b108c58250298e4e20d2813c49d10754096218838d06c9408622f9020a037406c50c5023886217ca3a2c4fd084a137414b849920461d143d987e11e66051419b81faa0471cbc810d01b0895407e14b832d1e1e070a80ec7410995406e05a821a9f8b1d143978774944713fc6ca47798776305a3b3c77b0ef21dc476e857b0ad6170c3b345758ef61de43b88edd0aea1d8c5114b9d8b4218442bd4a8385fe1ec42bd478585d62a0a36bcfdf0f0a319216bc1c105ae1b5c7e24b6592a22c643d585ab0a8e1d9a5aacb65169925864b085950b0e25d24b0cb550b1225825b9c4250af12d3e2128ee2969b2d3c26f84d516992d3e5a784d91739264e2e287ca8fc310943f049659326161c2c4896493272dcc2ca8992a0333f044eb4ba38c4e18945d150178bee181c2a38cbb18c94056305860714a5404e26e84d718014046174880c9af7135c6bd500fa0060712806c4d5174d2a06302860b0c0e2a023d7c4f101a61ebc0c3500b8a8e167c2b949b78c1618244db49f9852e27d606f821a93db27b44fc84f913e927b627f84fd13d940261dd8c54a00f137c26a89dca00b400c140498d931a0b144c14e839d063b0428d8e869d07145c28a8e829d7f3a1475f85191d89400e15182a5003d4006305860914553ffe249849f106d3ff6313862518293fee313862516353fe626f84d514790ba67db8a3905d221127fbc3d107f93fd62d08caa9a1310ac2788d089fe70eec62e4fef885634227f6c32312bd25a677289689ee7011c7b94fd98a8e16ac3b3879a9ebf3f642c48583135d2d7610c8f5e9093124c24f8b5d1e5621227f5c4f101a612dc1204fe989fe2c127f2c14505011b1631183bb09b21b1417d82fd0432116476e81c5066e288a7f1c5a10f221e3c3b88edd0aea12f46554fe18a0232aa7efc5a70b6d3eae59582eb145d3c760ce8f1c98ab135431282fd0e820bec22c84fd0da631540a285cf0b8a15dc2ea82191f553f7627f849319c128fe53184d9147d288e2d085710b8615ba127c5fd05f20bec37580fb056a093c0328a229fb7105c03383e09fb331342c789ac996b019c65a4fd78a861e543ae83c11dba0ee43cb8d95198e11a46324c3786aa0f3a4d5c50b0e8926764d5858f0b1626724d5cc370b2626aa7eac32312b13f4e2e682b4861f0c3c16f4fd18646255a7e7c32312a53e7619181e11f392f3627e8bcc9f9b3f3426c84d516ed3f3660084df16d93f262e882b4914b0c8c4524f219e4207127e1cb1f09aa2caa7e0c32312b93efe60484d518413ef628084fd17bd277e4ef84d913ed3eee277807106fe0ffa456c2331e0922ae45588ad09b627da455c4d509c222aa7dbc2eb05de207a7dac2ef0ff13ece26a84df15c53ec6773861e9f5f174c7cb4fad91aa135446b46b98bee1ae27d5c337038d3e9e2808bd89f4b17bc0e24fa389b6138458a4f9d85f23e5e3758509056a3e5c2ad4f8d9f1a2caa5c2c6050c0e2e127cdc2ef10793d6e2c28f5a9f330bb44da4f9786ce02d41114f8d89c223827c5cf8b11e2137c48b4f8b89ce13845bb4b7196e2137c27088ea9f133e2457284e711ad3e2626f84e1119d2dc65b884e712211b7679981450db93e1e5d084d916a53e165d484d916b53c467888c5a859b124c1664f838b260bfa53dca7b0ec93e0626b8f0a9eff10942118bd49e7f0db45774ef39de622a279ec3251e7d3b462728f3c859b13e476887450a16149c166847696cf135c2718b669efb0c8c0f08efc9ef7164c4ac4f798b220db43e54f75816a0ad2639c62d18e53dc60d085369ed7135c26e8b149ecf0c0c775845f0556112a7b2c5ab0c1a15ea7b1c36d0e293c2e1918f0a9ec30db4381c7030e62)) (q (ReplayFast.packedGroup 6 0x29414e8fab014a0a5c0a689cc8353135c531414d814a05340d482e9053a3462174c14d16850b360698a4a83530534052829713a5053616681a9014a0a740a68f2b05d20a7414b89b51e560a5c176880c829b02940d4829d029a3d1c0a680a503520a7414b85f91bce1354785414d814a0a5c0d4829d1bce053424c89c6829b05342d842cd861e13c40d485450b0a1894052829d052e0a242f882cd1bce13547a385f91f390b3618781a9014a0a7414b8de705860b32187c1a9014a0a7414b830f09aa379a187c30f0352029414e9054861f06a4052829d052e1e244f688490b6106ae03d8184835325740d58fc1035213c42a285850c4a029414485f10bf207847cb82f909aa2c7a0d5c0a5052e275a052c0a5164e1a841878f2b0d8e06ac0528e0a861f1b1c0d5830f0d420a9c0528fcf162a17e458384270a023bbc57286d3092e40dc41d46d39ae22ca2363c0a516551ad621383031c1211bc19b8fe509951a860528b27035602942fc8af712a63e0458a44cd891e2f820d5c1ab014a27320d5d04b014a2c9c05281ab1399106e26b851e8357106c2c281ab061e029419682030e4e076c50e875d1dba0efc7ec90271759106e0d5830f0b0a1814196824b8496080a1f1c50104890f3e24b887e877b0ddc111430f814a2cb20d5c0a5035627fa127c6a108ed06ae19689f503510296196824f061e135405281ab0926127c24c83bd079e13f41f18981100a3cac4ba43e38c0a189c2fc859303c20c8c2ea82f906060cdc284846f0502051426585cf0aad0f3e5a283bd849e06ac24c849f014a0c3c26a83e320620ef43fc8f2b12990ef627e8585093e124c26a85f9065a284428787fd1fd6034c81b83670f5e0dd44b183cf028a0eec80484cd056639521c5c0b50e8d06ae052830f049e06ac1c583bd09fa135419689591faa164c17586dd0b5228d419b86e8877b0cb42fc8fd51ef613f426a86270b520c0c586833708de3f94162438b968a06ae052830f049e0f8c369858509aa13f419686b5021e3cac0d5894d084a09146328956835713542c284fd1ae2189c2fc832d02ba0c8c17f8c5520122aa43a983bd0a3a02640d5841b07161b1a35ac4d509fa0cb435a86dd8b520ba419b87b68da70cb426a84fd0da6253c213824518b51b4e26a90308d6b0c8c7da43e387c6029418786b509aa189c4af85450b0a17e40f0832305f21424534855a8d6b02946f6824e8a171094122c7910f1e1d0c76e86dd099506f610c8771207d001e04c8006814b093c052849f048a06f41618f2b10190b0e24989c8837b093c0528499048a271a052c24513a602940de842b0bfe0c3c1278245065a142c27e82c30c321ea40a286b50eb23cca35ac7b10e861b4c1dd86651389142e12289d885873cac149cf99101906f6187824f048a0f8c0a6c4fd10910296187824f048a26dc163854509aa17e419689ed13b218144e48427014a0cdc0e2828103a205144d580ef05b9029621384d50c4e0cb40ae82f50f060b0c0a287b10f6622b4367850b037a029423b82930d6a05324dbc30f049e09144f182cd936a26dc2a286270bf2272427c8427059a0eec4e2861f0f1e40dc39b8f191019278e127824507c627b4424cd7113a9054613681508f13124c68889e2861f0914196830f1a0a272c59089510b260c8c2fc87890cca3eca3c4c62305f611645b2430f92a234141278d4109be0c3c3c4903710910c3e18781e10b262c84127860520a22c6a6a0c30f0646164c59085f90c460bec22c832d16cb2d9458d4d05861e254468284dd15e934161918af51e2a2c6a508c493093225b2187c2451395093e0d4824f08562c7c26a86270bfe26b4122832d0bf2341430c87a9169628447e0830308de35040e8830e9423284480c90090cca2782682c1a9049e3cac122898d85d2275a127cb1f09aa189c0d484f1135a09142fc832d13ae3f0417c82fd0e822d2c27e8d410432093c0a2898d0af2078421085cf1f5d093e2fc862705fe1ec41968281066e382479489830b8e093a3a3c3670481091682581a907c609143a3485f8b0a41423c4c493093e217a266c78907761d743a084cc975312a437b4a6986ce3faa3f0c1e903e2007a122c32d0e8a2c6c24c86050b0a09123a3c74715f91ede30c8f208e8f06a41f190291e621d1c24f88348e8f414c302824487c706a45d483e3168a17dc4ec8f0b12bd16c672189d887c72c0c5d483e30b622d147988ffb0bee0cb42c282f90e5e1d1a3acc3371e411d1e590901b108d16c65a28b0316422ea4212863509320cb40e181db20410f8e5a284990b0a38ac51d424b83b641420d4cb351656257458081a9135a3ff42d88289053a2d2c5a184dd163e17e480c82fd0e821f840a28425065a15141f18eeb09e6315412586110ada093c4dd45b196862c0426e81a907c62c044d681a920322d2c2fc8ffd09ba0bf43a085b1028a1f8458f45b1960206a45a589ad1ffa16c21f1d019163e0f8c57745b18a8a17e426e901905fa0efc1968f05043215cc17f87b105020cdc7ec84f3181e13f42ea85c7049e3c9a2d7c6191e6d06a60d48b2a8a3f168411f41a9960226b45348b4b16863cc426e8297135a0cb43ee87db163e211427e849b0eb2147c0fd8d05028a08643f087470e8611643a981a9207d147e1968297163e3cc44228759093613f43ed87dd09ba) (ReplayFast.packedGroup 6 0xcac66d406d811a01b2387c3290e1d31de3118aa69577188c55d46218bfa37da1fcc5f919350fde1fc865107ed07e616781f88abf157c3108c769f0717e47c147c78bf21f1a7eac4d905f13f3e30484970c3d3f1619781ed04053ef619786569f6f076c2ae4fb5896a33ba7d9c1ed03851ade26d84250172112c35b8ce29ccf016c08284b1027d2e267338c4d0b1a2e223c6c78d18b53ebe27e857c9b07263c6c14f9d8c3226327ccc0fd05c53e5e0828f3b0be21c227c2c5e50bce02ca4efd00713bd2b5e56b8ae309c62bd27c0cfab13992636149898c9ef707fc0ec49b78c0a26da7b3c425089d3666081814081d300fc0744c019f7a36646004f49803e055c8024f4788620d9279bc61920453cce06981b9096a14e40cb809c9b133f146c44ad789ae136456f4abb8c52189456b4aa78c4e18a45604aa5954a2aec26c8aa6954b135426f8aa49e4f3c9c5d884df16b13c9e26e84e316ed3c8e0cb819d05013c864a684dd12a53c760e582369e330d5400f4f1784463c562f8821a9e173f9c1714d4f8bfa353a4dbcced136d12f62f184bd196d093e077824e9c5738ac4d94e55863e168a721ca2d09fa28ba715cc51043e2b726c1c6191b0537be064801e93330a6414d801e931f0a7c6f7447d8336050223cc47d08f217ca4c2c999131e13e44c24def8542007a2bdc57b0c1a2cf26f6caa1067228e26ccc4ff17a935c651a85ab1465351679189d2837b27d40de4d418c3210cc15085f29a4313c476b801f019609c22b5c56b0f36303c27e8c2494c301d45304d05820a0b7265dc0d1041131ae62b86190be20b7a62ac84716960bbc4ec46bb8bfa1aea5ecc1b90a6d2e8e3068a7e90d72a0430f4861a08221ac2808860972721d427c886896cb2a4419c8a288e1b042c3864b05963e13f45954a87815602b42f947678c0a1d9a344c4f30d1129a626c8e0894c7272c28089c8941f163435c49f593ea123c4fa849d106d25b60dc810514491a6e34d8efa8ffb25b4247849d0ff925b64b684970ff527d65798497106926ae21284d70f6d260e0c9813a900b05d424580a5083a27d4402853692eb25e44c18491101106f65808b11092221120bac175014a13b44ba81bd0be20a744d5827101a6283a4d2c485097b066c23f41bd92ea05d44d581bd133a029427684bd0dee09041b38a4b0f221d7c6308555001e150c4d24a4b98b6391c30f44bd82ea25d40de899d097a05d406981bd1bc225d225ec0d305de1fe425e8846943b18143058a8a9423064c0c146c589da0de420e8f39048210b4508864507a20fd20dec6c513a626744ba86c5065a27640de89d4942313b429f817907a20fda507c6c505273edc1494577843215da4bac97502aa0a741968343050127d60da80a492eb05d436289ab014a13b44fa897503262634069813c92eb0cb44ba818293eb02940dc898c93c721cc26c884e936f18345f649ab82ea12cc0524577876e15da4c0c9a703c228324bac0d313191e160dc853e8e6315142b846c593f205d22bac785141d106e2808974848b13dc1224175883605d414b829d049615d40ba829d052e0a2420d90570bf2379c26b84251e16151431285f9136a182c65d4575883605d414b829d1bdd12f630281e120a1092e68c89d282eb106c196899d02ea12f47fd85f913aa2bfc1258b491682256c19184d7084a18142a28f66897b106c0ba832d1ff626742fc824b097a135c21286c50bf215d4496895f0c0a351c62d9051056619f22bac5f90a3e410a25ec99d15fa25342ba84bc8d8b274c7ea8d47168912f68198afc82eb267420d832d02ea12f44d5832d04961b145758d4516891b162128731170a413225ecffb02ea17e419684bd0c6e3e1456f8af515fe1b1457e44bd93022bf20bac32d097a05d44d5c4d7049515fe3f0820284972c8458d8b1d037b16842bf8c5b066e1e440de81c482eb0cb40ba8b491682181412541759ff6029419689ab168a2c6c62d84250f22091434f87430e2a14042258367161a02d42568291083a05d478749ab9356257c4a88605084a41324d5c51f029a2cfa4bdc4d7163525be2128b04897b2bf45d18545130226ac4b7897712f635c42d08c5b097a3d224d5c32d0ae91e1e2d0878718b515d657a8aff160615d430285a118b641442dc823d1fc526064a68aff0a3e2c0a4bac4271e2d258e2568a86915b1d9c5a548498ebe366220dc41b168505d621284d709da051426586a709ee0edc29b817507ed106e580895d1ffa2d2c58f841b168d201619681551e391ede80e82fc849f183c127857a8ecf183c3088a5e8aeb16843b384bd0ae91ebe7d08d4c8f531ea426b84d916b11ea65d384e316d91e267ae87948eb31e5459e474587821e5236ec41d02c905362cf823e814b02940a68b228da713c413846b590ee125c5ec46a198d63b8a0a6c14d014a2cc2187c4930db905360a680a5061e029436986b5029a02943508f2b0e8a1d1e7cd89ce8e8b412c350c6b5029a029419686a105d23d6c30c85f712aa273c59b8b170646181427e87590ba91ad605286b50da7135458b46b59eb605342fb8625014a0cb435a904b0da51b7624f88628da7053431280a51eb617dc19686a10d6b273c81e8b3716122c5c7f486b48d430cb435046c789262e4a350caf9166e1d1458b430f853a0a5c174cd21139d053659a80a5829a))) (q (q (ReplayFast.packedGroup 6 0x132a847c42b094e1212820c6f91fc940460f68cba9f63031c07f84ab027d3eb6312858709ce0bfa7d1cfb118c137d619582531ba70654782491791fe137448b4d7f89c2137447b4d5187fe0fec1b383b70e4533ce7d18fac94bf08b4195889380f209923bfc5f70efd067e19384e105fd02fe05f889314be0ac4157819f087a02d42ff888916122bcc02d8143161e12e482b84dd160d297e0cf80bf016a222458848938c02272405f819f016a222625887049033041440c488186da318240ec58b0b712066258813c833f02fc21e8819024e04940cf4819903210f42ff881d11120abc15888809113180440648198c022064444881a903302fc0938125087a067e6a483b318f102fe05f8819017e067c444c5ff108a02ec580419f833e12c484d819e903318044eb419f817e18044f985ff173202ec84e886703722f7c26e82b1055e2f9c5fa858b17da1e541e090a0817f02fc40c819f087a02d430089c9139e12c46fa8daf00b6399c4ea89b50b6a182c30f87910f2e1d7c1e389d10a861e063ca856303b6111e0fb8216817f206405a82eb017e2c3c7338a36817f0bac40c80b5017e2c247338a30817f0bac40c80b50bfe02fc5798e67145102fe21e82af0562415c2c58819017e1374223855d07821e5c6328781096212e458347819bea375c1ca83ab1bc61e0464e4881908620d482b84d7107121d60fb8562903b20f430082ef139d20662eb85df0c0226340c7818d05c10b7e0c78708833f067c16f88190562175c2ef8211041633cc1718d51102a0b4c52f48198c02272216fc19f05be180409b89c9087a0ac41088d628b4b1694668481585d628aa16fc43d0c02084441b8127102a0ac44e4419f8bae177c300820b033e063c16f898c833f082c1088215087a02d408784b11bea35fc09f8c9d1ac602540cf867f1ed207e40cc8dc4902b31f41d98d62902702540498dac81ef027c07b443da14e423c22288130176205440c80bb088610f4222881d1102222431182b1213d20762fa8875103a220a43ac6050c46150c15882ab1ba5207631185f5055e42a441e4819a14e423c2228443102602ec2fa888710ea224c446858b0c4e3d5a40ac88510ce222c2a188910b1615543ae8edd102a13dc6ca8894902b22142a1858b0aaa1d741dc848b0bae177423f8383198e2252409c48b0bae18042ee881313e628145098a0d142a162c2a1860d0b4e15543ae8edd077236548558560902718042eb85df093a204c40c88150c3a207482090109eaf0abc1588f5705f1429e847812b214d42b63c78edd0f2e0f1c2eb85dd198e3654855c38309ee11fa854c58b05f60f041588794a14f17fc41a4f5d9eba155284fc2af1dfd423e24580b500b6423c0a144198832015234ec3f10d39423e05a848b00b6423c84f50a58c02281405e891aa147080410b48bb8a8622ea850c5f505f6189c5ea509f8bfe2bcc0db8b0709322c4284ec601213941062a19040a13306dc84c503b8b0a40ea84ec9f30bfe2e6405e8904a137175c2ee8191031a120a84cc50d0a71425e5d6849f10ad425624c849d10f1424e47f80bb1161424624c849d10f5423e2eb85dd0206120c0c8813a972721845c9887ea11b1844311833906421ef2828c59f20a2305a768c27d1da10d861b083d0a1171c546995089806e01fa6c1cd83003d0176136805ca10f19443298184a10b0e1c0cf50838856420630c810509093c4e30484f91e2541fe25a8240a0fb13c48254033806601ea83dc03900f51b5621586d4a0f3288427484a7007e089250dc427143515ce2d08572a0ef13c41115075a0462252839cbed111612445df5071967e2a6c19c8a3280071044001506f8112014a70ac4ef0481157e2fd84e505fd06fe20881bf0692157a372c3150dc9343e08c812d02623852347c0a301e90e1e347827e82ff343c0bf434d869a10241c3506d896633ba835c28f060d322609281a11906322275fc1c1047a0142035c161005601aa741ce831d7d41a612c825303b1419e1ad838e8a3b2cb442381a511c5101e20984070a394196053810ca0c7289c17589c4a0c304140a0505f81b2082238bc4f90e2d0036020800d03e941764cc801f018a086a82dc329052135b62118d6ca0af162c82ac5f90f92170c2e08e10a0a7036425b822692e3037c3b547d98fb23ca23fdc971100212643fd497592f2265c24d880892e3127c24e89708ffb1ff44ba505187aa16da672c5a719ca1e52826c069059e408a825ced7044910162028150a087195413850418b16169c2aa875d1dba0ee46a68563207f0cdc0fb82dea0670f1c3da502988661212811cd4d1f3e1e52810c4b917b1407e19082fe9da315141e084591da2155a80ec0411e31406e1f5841e9e4b3c94265489b8bf2226a1a5c75f0d3e0bfc2ae82b3089d00461a58031002140262078662870b10241a68384a00f0fac03c801707953fa620881bf0abd3f9e0a482c4859b13c41664fe5851a0c741834fe384fa085a778c5430b223bc2285c4fd0a153e962f785e305c53cf6314828d05b13bce14482d89dcf1d247738c648cfb19f430f4ed19bee076c10c825e8d670cac3594d8b8d7a08b47d246bd8b321af239dcd8b13b101a6306873a805300a4034468980ea1a2265dc33119751cc62c287309bef161481f48e99da223a266dcf3d1de531862c28c609937) (ReplayFast.packedGroup 6 0x1f6c42284d70292109485086b70d9a1cac39a81a30e821be424384c1099e132c7f286bf220e102c19d83db197d00ae89c86231a9e0c6c30282ef10721eec41a882d09ae052421280bd08961b3439587351dba1d0437c84870982133c2688fe519c61afc883833b07b600ac04585e0a1271954324818b0a71206e40d9093017202dc4f5481b90ba1fcc05e881aa27f26f42d189b4922b137c2738914a27b3b743cd513b9856126c5e3513991521fa417788e0a26f2bec2d58afca26b2ccc2c28b40a26701cc071484d9096162c4265131a0c62bba897c39b090111ee23d84889cc3398459b512d8b164232058c0b102b544ae6008c1ca247031c06b801e9ec716447b14d19864a3462850c4d7214131ce8818c729e9f183c7a746d189ae1b422b9c5830ae5286e26c8a1a80d7022c03546c589661b12686c3231a191afe27286bea10712dc89150798806198a1dec4ef077941be010906ea01312ac841417988d2402203cc17900f132ae2159078941f181c507457b995615ea7a4c32d1e9135562c28d54a08f16148234f618b0a3d8211fc625047d147e311851e9eab160c7aa4fdb89c23f6a377c5fb0ddd1c0e2c287029a8f17dc6a34a1f89ca287a799c4ed1e65106e307841a829b18940a6502b8b2240aa30bc5fd0c2d34362c98d0c9b5713746d546bf864a1afa057c013015d391e3028e468dbb13ac36e496389d6258a365c4df0d9537e62c28df8a253379c58f4d018bca340238bc543091e1c5a845c4df06da126484550d981b21bda291c4df0a45371e13e84150b7931ae2a190d91b8e3c020fbc38303ee31aa639c0a50b3631ca893c3391b6d449627f83390ba9445630385930d711c5e88a8c9682c70b140b1871698d31ae430f85c918d1448e06b837d044d43862c690e0a24317ec366511f86ea089288ec0d30285446e26d81490f6d3d8e2718f62972317ec5c85119817219f2360c59b0d81445e193858f05f144566e3855498070db421180b91805444e2c187869a3302f4272816c8ddb1bb48834a7d983605244934a0b93aa282651b82eb168d15d688885750b42169c68c8a088aeb15d450585ab05d629f2888d111188e16ac62651118b42169c62145b18b622d2a887cc4b18a6167c628510d91b2162c46f50338a8636548198cc6a217169c5e8471d89de0892030c0610e39442611781d8a20f0a3418e82b49e7713dc79d51058a863c02881c59718e544060688142a1ff10ec77550fd8c520a3c367478189ee36523bec1db1975145628a8d948a27150c303858b0b6e1dec3be875f0a261e0286cc48d21b143ee05b80bb11a1315e2418c5702121e2a87cc899063e230a714c32712a51c6e2fd871a9c4f38a41eb8e269cdf2adc73750f7802a00640724b9d973a3e7c630501f8c52407a864c5a11bed327e8648403193d43d634a8384a1e7087c80550f185f217242aa4f5386da3d4a6efc0ad1bbd43be27480d921db09c4875c5f1085a10bc3f082bc8db70c8436d8ce280f300dc03c47a789aa13f43d384caa1d3300461750e7803a08c2872c4990d71438e2cc822d06560992870c4170b6d226e2c2889aa1bf0cbc4cc8290a1330dfc66650978c8e0ffa84ac29501aa0af2827c5c50b8213943664e638666060a70fc6490caa426270bc2950b5d369e3028b20972313945c84bff852a3f125c8c0b90d99125624a8bff093a127c5c84817a12a425a3f8c7f1102d2ffe24a8bff17bd343e20e8ef497ff125424d8b9897fb13e45fb4bcf979e13fc5fe485397fe2f4c60d485190a221f442e848d10cd2146428904f10a5214624c8850996332c4731811d1c3d32c609681191c2d32b66568cb11b4d2f462c585430b6e2f442aa4c8d9a1e323286ec3671f451bde25586f691eb0c9c2ca806709ce23d27dec6011f79402e2c1900a9c2b0de470a43e3884e0f8a182c21f051e0ce418f8304a1b7123c86c4fb786ce3eda86cc42306da138c2244a11942204e286bc599045a094248bc91709ca13845d850138b2e166c052500da02640345d850d58c8e191403b83fc9357189c2fd89aa94c3166c5304169903e211c19c882c80bb05a402e505b852e416a1c4c40f0e260e22869c49309322bca1c3c025047a0e1c02950d1864e22f263dc59904cd07f663d81d103f90216048812f0109433e0ea8238a19b3c0c3428056a19709b40d6476d86ae1db2864c09500a509e604d800384f2000a3f6c7eb0fda12643f950c7906627141778aee8ad715bc302856aa1832c0c5518b210d6e238a6b3cd67218224b2862c49d093e2eaa512c4b11449430e591849915f143066b3831f13793986518833915313876499893d0672257a646cc8d1c3a04747304c8d8266323285fcded169542f66f68b65093228bc19c8a96a1772c0c5968499169532261958c88a1732c0447080bd13ad25d64a68953093225723fdc7fb12e942de081813ea16b042c241c6190905359e191831d127933fe27983f488ef33fc416446188ee11846b34c3399d230ca859c03701d542c601f80eaa15f0b84059c195016532267168316990b06dc29b46d1884a1b442644c83990632246424b5389ca139c5a950ab817a113a297c4df0a5d148e20b8522a1530c8c03380bd02e5429e211848f0895428621280b908953afe04d8ebea13f0d9c7f750358776161c81a84c898df17e4637509d884e)) (q (ReplayFast.packedGroup 6 0x49c709463b865608b431d46db865e07b41044699922a23bc2708b74805b41e434c802c8cdf024c022826f082219ba36cca010a0227ba35fcfa7184515c62a4854b22450f761ee83d50ae119ae2ff866a8d573194355900a8d773b8427284e311e11ac64d089af1366408c4d346a78ca20942352c90f17e91a765e5849b185d15d62ba85b08d1f194432287848cc7444488744198cc6009c20c445189c60db42288f0087f70fec66c83f48bc301d42cd8ff68ba7174c5be85951341174e2c9859112d515a62c98591129514a6115854b1ef513ee11581d88983016c1da433b885e44ca180c4b71c2905c6115854b03b104ae245813c80c3183427e8f2880570ec41ff401180560044595802b163e00ac5a3802b00c22c0459e86550666189c0088cf3067617f418d8b35213e3672030c06109360cec0158011066608ec29488e1108a052409581d316e61d2c24383011a3104ae015823b0a520cec19988e1029210dc19790b902e23f94008832b1bda42ea030c33b00560044199832f04760184294814911c101866798425086e17f418d852911c21f6c85c8171131204ac7f286b10e561cd41398741090e130426586a71a32441c27d8569034e070403045798b162ae22b6c1a509361ada2b3c6270c52270228bc5f90b16407a267cddd13950f6e2fc903a86770cbc01589d6860f1bec3a183070ba615e20e9cb05169505c637e87010e5e116c23789891a32145c5b9412b884a052431489ab0d9a145c36d4125884a19f205bc33b0f2100d65188591144d00ae008833319e60f6c0928629006a02dc2fb832f0caa193c320831b05d600ac7f78ba906ea1994095898d225228c44598a27018e05242c880f7203e0c0c35d877b08b608640b8806504ba09f450581a3882e16f2095c6651fde0dd45d4837d05de33cc31485f7025644e47cd883901c6431c0a4898f014e164438481a305f900ae1ed803505de00441998cf3024a18a405b85f7065e133c01588d11db220d457c80bb03421b6c2c58afe8057133c01a82eb00220ccc67981250c5202dc2fb832f06560c6c11d84250932074c3668735090e159c0d0802b017628c42c58a36805700ac62a45678666338c88644cf806a0bbc008833319e6049431480b70bee0cbc18d8de7162e2bd441c849900b612c483081a1099e162c58e44cf8d9a2aa42108f3a87b70044591801107b6162c59443db806a049405b8011066633cc31485f705de3eac58a88d710761b6c180c4b100b60684830412580220cac54b832b15360cac05b81251522126454a81d308be1e64632412586560ccc01a832f0caa193c32082eb05de285c095882c806b04941978011016e0cac01a89bd139a272c24f81a519c6121c3ad871913b100d61978035101905b632a8ba8806b0cbc19589bd024a00441978333115602dc32a864f0c820c6c25889cd13960524180812b138e074c39587350e82121c5b9816d09ee068436c843300690c06092832f1396052400889cd0c520ccc45580b70bee194c18d89b50c160a3c1808ed9084a12640e986cd0e561d0437c82d90d4e0c2c2a08567076e08642b64301865e04944e581490c52004419988ab0bee0cac18d8665138a273c2c88309098e44fc2d841d389322622095c42b0dee3fbc84183750602448c4c781d30b5d04961978333115102ee0828a24816f0044199832f0176133c1ed8125016e22a2092c0b50256178424c8e67101d02de09280b68bc3399c4084125824a06841ed832f017602d440c880c816f133c1978011017602dc4e689cb138e052421287a713b115b612889d287b70cbc05d83db136913464c7801f0a96318a262c4f70db102ee1ed8333098a02f445980bd01761fa405a8e66898b1314267c655016a2ea2262c33307b602d487d8a291cce20d2200c5410d9d011e0478046816f0cac1998655065e02d446189bd017a02dc54886f710590f6e05a832f058e2634258805b216d0f5e46b849911a10e566f589ca81d7143485a4035820a04f4830803501d50c066a08c6301c60c044c7439189b620e2180c3532011004628680110caa192424585390a6a0634897425b8b1a162c573415389ca05242128f2520d500460a9801084af12bc20583952011027e04f88c282a712bc70f40f783ce07bc00f40e7812e09fc37281b0813f238c19c88b280230044199832f095a288465580e3014e102c1ca8f9d211d00462868010808f0f5c2004011865e0ccc073839107b612b4231832b0caa192411d90930a6a14e40c6818f098a133c02f809f1cd221bc02380a30d1e401c12b825b0d3a3c0c75d8e9f1d223ab40e08010813f0cac25683912126192432a8535066614e40c6818f04760cbc1ed84c5099e3be4073865302d20b1c04f8ecf1cae059c71f900704ae3b2c10e8ea30ada1fc204fc4630666197c72c8e7502ce027c07b8e410d4a401c12b8f6f1d9a3a941808152899f39fc73d865f1d01131632a86490a72063407384c51cba045472444c58caa192429c818d090214d407384c5029200ac4e544c5899e131454a44cf816e02e44df44c59cae1314729841d1e110e46256833306561954324850d0a6a14e40d0818d108e0e44860440b885603b2200c4010bc10f6e199832f22710e46215839101d90cee34f898883470cdc820402ba272188c6a7831b00562c7c580881b0a52) (q (ReplayFast.packedGroup 6 0x2f3435f41fb82aa07ea4b2ced304bd13364b2849909994056589848f1605040e0818f231a0d3de61cc836492a30eec4a84b6796ce2d4426c8b9e97b7424452848f7a0722c8a475c8eb11ed290e2e2860b0c0e40545ed8a429e3f0db457d46c79e3e1b1a5edcf7914e52f3e5e784fd17b542e686d8b0a9fab2bec24e883e91ef3f5447b494196a623e2267c4cf227d231e85c88d8913f231c44f83211281231e193831f118d452e51982eb13a1431646d832712ad21568628854a2930c7c54b514781be0cc46a091458436450e1be8375133137be149805b01a612dc75d4305860a207a5adcdef03e207a45ad51419db213747c0510180b64402899c5f1134937be19886830412036c4cc4b5b866226646f7821a9203285c18f893291e72d6c48084e311e52d6e27284e716b5447688882ed22331fa42728834a22322cc2728a2891d7139427188eaa21f0bb445950efa1de2532182c8410ff20c14416510d80b6441e06c8a75896e24e60a1818d027d24de53a89370b0a24e253ac5890b2629d287cc2971e1b0ca40e18f0d032a3c3a877ca91060a2bf2786c2970652070c78681c485230a641484f6f89ce22a26bfcae709ce23625d5cd7f1ede2eaa86ac2ed107d098e131825e86170a3c10f81490615434e51b82ed108529f653e8adaa19b12ac21584ef1c4e1bde89186f6947b139c26d8a3ca183427c51850b9864e255254fc95b063e2a7a803c4e5200d23be27284e311dd42d62e58448a13f0bb441e4a7785da29da84ac2eb139d424e26b8b16a123135c532508f80660622543ca8701c93e861928fac9e9f137c7d08f4ea1172bb42ca895aa0d7123c5874baf853a3f6242dd091175e127c42d50459dae41126f8cdf1138d41168918fb4a083254419388d4973704041a182dc92cb2ecc2498b9a922b434c48a496192ca12644b0503ba0ce0fda131cedf04c52e5678d8a8690cb20fc17789d090971fbc42580671005215e4328b95092e215a432c49d091e2192476c4e311d93c1e2c383bb1e0d405e4aa831f1531402e4ab831f1535401e19280bd224121de24f849310c9215643b849910a93f961ba8d20927b43e4190832712793f562738b508d7f1afc5fd46d997260bbc36c46c78d8e2eaa7ccc0e11f313a8e2778d0b97c209c4112837722452f86277842d1dae448c1bf824083fb0a746858ea303f921a66f7876a879f0f3c5f0849f10d10f3e24983ce9f5706e488e415b8152056a781c6291e051b2627885f1131e0df436444d18c5613424b6c4ad12d93e66066801e9723108c5c842a185423e627d3c0cb10a114be2c6852e9f3b0c944e74f9b8c461ef27bdcb310e4a2cda7b9c1f121293dbe6bf84e51221362e1958d8a9e7702a40724f378792435275fcebf0b6d3cce24e9118860f0c8419c8faf09fa052418387b09e4b12d4877440b894e102a789c3271f05153e212854e8a7f13ac29f4f03863e3e0a776c0df013a33ba770c33300ea13cc0c24d55843e3552651c4fd1945168e0a484db0b45396e2d08e5a8b470bf437c85a29da313b40dc8ecf8306064c09e4ecd9d8e3ab474c8e91037e3ad20eac1d5046d32b60338cac8d5b0cc435646a18292109c35089089bef1d741df8df69c0f19441334e0581b21bca40cc1130b3907ce197905f043607cc0f585f1077a41721ecc4f11c810f5640c811d1c0a0f641ea83df1c0d390672081869b8f371c34b4ecb89aa3c4a75dc1b3028539761998e5c9d4b0eac10b4a118426284204ec33101be3c5201dc4f11e66034c25a81b9156e14fc29c803b07e2065c04e4291a1ee0a42751c19305c13a7e6bd8cb89d03166c7de4e7f83b632e273dc28905791e262a186130f11340e31b836d1ce6170c2e28a7b1a0539e606887509ceb173c7804cd589c60db46a785c30b8a29ec66a4e739ec634ca737c1db016a1bca731c49d17211b860a490a10dc241aa2a7d0fd0a9e1dd272ec59b00ea099272dc67b0b163b442dc4e5983b60af272bc28f0c16149a4fbc3bb13ed394e247867c9c93387c0ed80b520b53916062857e9c83062c0c44e3f8c4e3bb2718d0b3003e3b5c713c3770e3937be06d8dee9c0b389c702436f86920dba70fc5c10b9619f2707c7a5052114ee1d6853a9bdb10945c847a58be233ba04ec1830f4a02726f5c6271fa9377619980750b36099a6c1c625202d353e2c8908a990b13946424d4181be0cc478a907699c716148224cd98b06167c2db4cbf89b6407a642c48f192d308e1178f04972f17e46ce4b7589c21ae25b9ce7905a6396a55bc4f104812aa62cf83dd87ba16da512c4e50172429a507c2a10dd1198600d876b0cc219e24fbcc610e431c8439849ed895e321236cc9ed0db227da02fc05f1ee5280630c8485196e17a42f8847293df17e42fd8bb6938312cc274824090a33b5c11144739e6e360a236c49510a111ae236847308d63ad2236ceb708da3b124dfd123044d26ae2138af4922b2c1c2478af6921f13d432b48ab837213b4731481b89b62bd240ccab71cde38c41ef8e729023166c68745358a7e064429a480f9e720de420e842d071e0ed23f8c62709b236723ddc4e3091e283a3d3c9c5064a233a3c2c84305de27523adc6230c522b723a5cb9718562fd42468bc68e6b307c5f284ff187d1c062cc854b023f08ac14140f5823e433407a46fd823a045470746e59c8a) (ReplayFast.packedGroup 6 0x434a41bc43714c20bb441b82930bee1fa441a883d09ca16147e282971faa434c416859f211a211a41bc837052610dc2458fc50be2450c076483785da0a4c21b883b092637ac41b4a61886e122c149809d037a3f1436d80db197d294e14590f4949f173c33e4a3b9f6e1ab251bc1db197228c2519cd7921f620d23e1c6971e3229822dbc9c9138a436c4e34437886e16dc51a46ab9b8e37722dbc4370b6e1aac3128933146222cc8ce8a33222a136c51646ab886e16dc8ba8933146e28cc3558a168b6f10dc11d886b0f2e1e3c33d8edd0f861f1451b85b7147529364998a2f145228cc51884dd222901865278a5314b201845264d5d9ae228ea2dbc5830b42444c6ae8ff5080a16da21bc43722e52e565ca80e4a1bb2b7c1dd8af4a04f253457f8afb21e62a42351c7f905de24b221bd09f0c16187c3c890dd086e267435186252342157c81388dea1bb437484f50f5851e26f286ec43702ea0bb486a90d30ff220b4355c21f0d552a3e463899d0abe2362419c94b063e2a3a21bd09f0d460a4c0f688330b0a10dc30585f70c3e1e44176911d21ea070c80f882ca04f1e1c471483385261a8c0f6860b05da3f140e18299047239cc41946a38d46409a5bacaa915fd1a8e14991350c4a182c351899d05da427c8d690f5233e2dd486e840a96eb2dd441d51ada1ba3502185cb1506162a5a89ac6a31bd73f1436d80e1095232fe2f39133071a266245bc585116d1a8e3518a350d4645ca51ec289040522de42f85451f46076c1b385768d474004351861f116e1e42512d19b22e122de34f875f200218942fb8293116e28a440f8a2b1466108c51285470d9e43d414486831f8a076c49b8749146122de3af86250bee43541768547106a20dc21186cf21fa0a244168fc503861fe40ed85890e92427a223c27d088d210631285f715fe2ca489a884106360e1a420c78f0f22189457f8b2909ba338c59946a3a002187c3c88841146a0a4c8a390f50bee1d7c5188cb90b0a076c0e18a17197e28b21b0c41d0de20d8435148b5947a22d46f588b69083400430f87930f2217dc14982ed21aa21042a3909f0c4a451c3f4875f1972161463081db06ce070c779882d05f243f427084210de220ea8b3c94f11a62c1c2c4819ea1eb443c3f44d2f9a5e2c8a84cc5f1213143c68b38cda9c8b0a5c7224fa18bfa3e8279ec5fd1e793eae25a8faa99ab126466a466186621982765c4931d9543962c58cb293db14344f649ef8bee27ba1dec42d07790d2e2fe834a800b012c0024f578bfa3d5a361c4dd0d85413e2fc90f08fb3188c3ec4f538b223d4a2dfc5bf209d0e1e26e90e484d309a41c344bd8bda12f2865c02721e9226e312889aa153025c865507389ce42a281ac4d92069297e2cc8a5e90af215c8395085812642127a1c5fd1e8546ae8a58b3c99cb162c6724f6189c63d827edc5951fb546a619189328aef39742bb8688928722cc0d28a2e919300fc33348a191420c9c18f88c89143250c19088a090b3217c3b285c510b1469e4a6831f1521027606f809d0da546966719192a347466c24b919ea3430bb48cfc7e9064e1fe28cec8b3064e24ca714ce2911ad466e4a7832711a5338e2a28ce2a3330bb48cbca17064222ca779c7e9064220b267bc8d706422a5a481ccf7152523ee47d90a71205338e2118ef319c546564ac831f1539464e4a6832711a1464646783271295257e471832712bd463e4ac832711b946368c58e7319f1462e5478321119d462654e832111b9461e42082ed146946161b98d0e847308e472e51839cc2164c70e5181a2d61bc28bfcb65160541ae8358afe9f6f3edc6a0517d9652126457f490789aa1384483517b96b60ddc6a04a659172136c532517991b2136c58b51779f321f84104509985323e6484c8998a2eb05d4518517385da21020d4c4dd0351409e17688349d7f409c41a4e6394a2157c45c47878c16187c3cb867b0f221dc442f85451aba16843c3857306723afa460c5f705fe1e4462d86b90b8a182c4158a591cc623028b8caf30abe234a8b6c6b90b8a182c8b6516f89ca234a4d5c9ab15e53dee7308f7a8aff26642bf4821a0021ae2366c5f705f2142417f87910c3e170c2e2860b22de28a478086cd104202e445a516f8c16171452888231cc622e28b6c2030436076c05a9057224229428b5c37d06ea3e64836ced720d945a62698225048210b47cc4fd19fa227425bccb79138d459e0528d66a07b40f44e7516591fa0c9c4bb450b8c6e0c6c28548c5a2ca2314193893ea2cb0c7c190889c8d6b1ad454c516384320c5a8b0c0a5202d232e8b088cb063e228a8b0c321064e251276dcfb31db51ad619088d8861f0c3c35a515f897244060dc9100a04f126481349fb93f613744f3457fa0ba00642bf515d81b22882776c4b31dd933be0869065085e33ba88dc4270a02446a722c3291c8a1c3a8adc199028143be1448eea96af43bc5814b539392123c4e34941816a244e25c870491f323e426e84e5122523e65d684e111f123b64a08b5311d923be4778b56a2b302f48534a6f94de138445c51578642168a8aaca51091e29728a9cbb5091e2f928a8c9d1064a236a8a7c143014e05028a6cf9d11b12d5e5ab84e711f944fe2548706a23f3e6410d509186fa00f412050399dae2f34071801f06ea21425e6c4b704e212dc88f91228d7f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x436438386552289146e77288a9138a24b4033851b06ce0f6c4e7451b89161c1c05a89cb02e60eec28d83e08b6f24f466d8e2909320b048c942c382d6051c052809d02c63cac16189610b6e2bdc57284e3058628f631285f705f2142444090c28b6f18942fb849913062b7c06884df05f214242db42c3a34e126441b4147956e051c51e8163002205ac312860b0bee3e245a683d721860b0c2c2854507b640b43bd82fb05f2076c22c82030512149c21d8adf16eb2dd457d4b4d84ea027255bc147147a05ac04e8275085212647d98cf688533ecc67c427581b21b6a0a3ca3d1f12051c1759063212a272c1dd8c6f13a2167c5054147947a453451e827502d61df424c8d250f4e18d40b1823b09160274175805b1f62051c3bd90b700b609d44de842b210620d45e6801f08ae0e341da9151082a33644ea41478a8a1d7c2aa8cb900620da40a34275863a34aa0a3c7710e8622a43df89cb077609d421481471dc528f604e9011013a058c795898302d52896144916293073e0424c8ed885af1ae416b8b4c8efb352c4e642d78bee0bfc1c384e315c905ae312860b013a05ac16b899d0efa2c8c57384df0d724584463477d8c161df47c488b7232224f4714885f19aa076c8c980d920b51df6305877d10bd0b5e30589831f1222dc4c1816302d6027416b86b59f661ad216bc60b0c3e1e4442f81db05ae070c8c642d789560b5a4c1c16b202202720b5c16b0c163e0484a8ed91a9e418a0b5c1630c1602747958f8902d622de31285f70c3e1ae43c882c31c9505ae04e81631e56182c3d3861f0f221e64281847105d63e046f388a913aa0eec291816b0d951abe0dc8e788d532ee42478be885af0cbc2fb80d9147a22da13ac6af0e621aa413a82d6831313a425a80d903720cc40c481830ff200ce019898292232fec26d8910918703641de90990e4d203e25a805b101d1c0e41a9122860b135c46a4163860a18943058703156e058c58488d915f2108c24784e5165e2ccc2c18d830d720a247e288c6888f1a7c2fb8423214e1b3c05a8e7a82c72adc3818163060a182c04e85f7088e34cc46187910c3e123c469894f161e13940a68b0a918715142c28625144a338c211831b065243f42af88c29a6715142c2860b0bee2bcc57f894d15f605342cf88e70972016c20e8d330ed21e442b085630c3e0e0c23382cb076a0d9c4204d338ebe1dc465c8d7b204d111e2a285850c4a02742fb832f088e338c3c8861f091e234c7d98fc509ca240c14490ff07b5338e2c286250ebe2d7465c842303b645c40e18902888f0cbc2a285850bee2bfc0f68afb0b3e016c67187690ef6158c22385b899c725bc5aec5450c4a1d7c3678cb905122d7259dd067076926ae72d8b0292df25bc4d54ab78e06058c530cf25013907ae0f590de8e07058c182809d14c20bac84a8ed91152272421184e5091e1c0c7b083670972016c89884eb083a0ed48338a0b22960fd40a6859b1259298684a82eb060a22a40b1809d00b62adc530892d1bce282c26d814d22952ade25a8a67836e050a530c09d0a8a161417583051152058c27484b50c4a2984533836706f20f6c273906294cf0bac06b80c7207222a430585f7044a379c21084db1dd620d45294a6181ae13a4063903911520c8441a89bc908318942a28f5c82c70c140b1860b0c4a02742fb910d122a23a430f87910f1e21044ce8a6122cd210648a861f0f2223a44208b09161e234c7d985171525210630f87910d3e23a431285f71082160c17f86db1f6602d48538cf894c30bfc18d91a5118d0b0e31282ff1f5a39c20b1c30505d63e0445482c314160bac4e4860b0c3e1e443a1879908e2189427085830d72058c6f348b78a8a18943af86cf18c2108459d42c38586273241ac2a304523222182c09d060a06e4276883501a20cc40c18193097204f241ac2eb013a0c1430589c9086f06e425c84371bde016c05a8ed90282123c211819b0cfa14f4271841d226100ee324803a8ff327048b581eb1c1d10de27681b9097204f40c981830c92066c29c439183b61aaa182c60b086e0c14312809d0bee2bdc5838f8108460344198821b04121b6c14481db164a2674591854720b10c1621b89150c16027430f87910ebe1a7c1c887f90c4a182c2db83870b0a0c147ad45b79db22be41988e7f04110e463058437122a187c3c887710ebe02742db8835072232e445b81db197643c22dbc60b086e245430f87910b6e1be458445b7813a10dc53086370636182c48a861f0f221a7c3c782eb0c4a17dc39f80b50722338c2db4a619db2034438786db234d20de8a48952906b1a7c3fcc0b501a20bac4e3873f13911be65708f6315e510de04e80d3086e122c02d8eba8b1334cc7f583670ebe1d0c6308588886f0274069860b0c3e1e443a18437156e0d9c7d18589a06e2b9c5918b0914ce2c5a21bc4b701390e468b083058db6425204ed187013a207c04e8437093a28a421b849f092e02745158a2f1462102c3328367144e35744fb8a2c813b0c1417687e9013a20d427288370ff216248cf8437107a151431285f705f240b41ed829303b610ec0e18e5710590c16176809d106e10dc24587f9037a1624423829316b60cc400b8fd5197e1a0c0ed883d19721d7476e86f9077e3f64182409d85da20f441b82ed0ff210dc2458293013a1fa441f8391029a) (ReplayFast.packedGroup 6 0x28c42af919703861c3c0ed8a37016a21622afc0d103661d420f9c42903e600d2125c24b233910a62bb862505d23e0476c8585085215dc4c180350066157c3c88c65229515de01a80331f02161c24985768b0f0ba42c280350066189404e858707b61ae41b386090d1628aa2c3c0350066157c3c8861f0c1215de3328a2a8abf1dc43af8635146243c42a28c6119720d9c0ed857704e910a61c3860722950fee5178499145109d64da8325116500d601980351ff228fa01ac033006a0fea0a3ca430d7100d6019809d006a051c21482c104ea18942fb81eb05f611645138a311266285c4848a2c88530fec160919687f728bc5138a3119aa28a20a3c033028e0272125c0a51201051e5138147146107ae2c28587148100d60198625013a17dc5138035146226d40a388b3064a0bec22c8a2d077635743984147945e33545148f2b1456400424985888067051c59881eb133a00cc1258959013a0fec0a48afd0852463c46e860b15762a742af87b116722d045a283391a99182e0a48afd09ca17dc14b832916822d1431191170a12080c0ed854f8e922ce2214c147013a07ac125803302922bf42758805037203441988183028a25ec0a38a9d157607ac8ca89590bee0c242638e5516890fee0a38b31049607ac4ce89590c162c9c1fd8afd09ba126430f87911e062a74052918f0dfd0fee0a38b3103d62674019824b03e702740a4c0d9060100ce0a38aeb049607ac305809d0bee05245308afd09c60db4739848f161a00cc8c78b3903e632cc55d81ce83e7070c0ed8ffb1df905be3c887930ebe413a0a4c9590c1617dc59384df1a9e2bf406c82c1232a2aec54e830905f61ae424383c1092628ec58688dd11122c6c033814902dd07ae0a38429049607cc1fd809d0bee23745988b450e3a2a740f58afd09ca2d046c9912c83d7036425a8fb503d600545f041eb81b212d47da83bd03d62f820f9c147049610a41fd860b013a17dc5988b270d861c7455d8a9d03e62bf424c83870c3e1e4458d869f0a9d07ce06c81f28e3b3ecc12546ff89320e1c72487c68d873ecc8c4458389ee3dc2214c3fb028e237457584e7013a2cc421485830496457457e836d1f662ce455d9189172e2d0234dc5550b9e113a2c1c429028e2bac598859107f62374273809d161a092c2c18afd06da1c5c59c4583865e12d406c87f88853051c5758b310c1602745938d4f15fa09d412543fb813a4044125434b9cea0d2a125c14704950b9e2478e7282c7108c3614147885202740b1814705ce10e4312860b0e3a22dc3c386ff07f62ccc54787b11ef50fee275893d133a160c329841d0d360fec03b801707a1160e18285450c4a17dc81686b903b6160c87782028dff2d5c37f9026916f1c74214899d013a058c0a382e70872189430588e90f0e24f445b86b912ea45f40a68b2509322bea45bcaf9070e2c8a3c3c2e7085243e238ec2e70662051c04e80d102c61c9c2f78b5b09e612c402d8373071a0ed47a38f591c810c162728304885302740a3816308521ad620e89ec8b07109421d8a9511aa0c841ed4429813a058c0a382e7202210e4312860b11d210a459990c30d6a160c35c4429813a058c0a382e70872166c80888e9085218942c285450e3a17dc24c8b291f662c9467b8a97172e0be421d8e568e3b1614008860b0bee187c42f879103b62d743c8842503861c72214c0110c4a17dc57c8aff1a3a10a44d582fa8ef3262458b471d91aa407c54a443989de43621c8c36707210b9e0a3816305ce10e41758a0b212a16c449688a90a3e139433289c68873058c0a3809d1e560b9c7ad860b0bee0bac50590951db216c449688050f0e147c529844108722102349cd67100a40f2173c1470b36058c00886250c1617dc1758a0b212a15142d88e5b0b421ed42b782c905ce199476c842513951a2e255842b0e39146e2d8841d1aa105ae6c889ca828f058c0a38961013a05ac019851b12d2457431285f70d260bec1e08a3d0d161de4573894b0a3e2bc2349d19120820eec8c991910aca257c463836d0e4500ce25781b909da034419886930066060a3bcc62511022c5c59b8f07165d1a2e57c90dd160644dc637451b813a4574473416b8d16146c0b586250c1602742fb8b7b2022239c45b82ff05f20bec3bd87b10a1211647d98fc5147a0a247bd854507b63bac21d8adf15522bea345c16b0a362b5c5bd86250bee0bac17c89c7138a273c28488808a37146c55b86b50d163ecc8c5468b956e146c76d816b08520db4440875d1dba0efc3058fb30ef2168439289f70d152d3638780b51ea5146e55b816b0f4e146c8a64ab7813a40444b04a3d95fe2ccc4408aec8ef32c845a48779167d2586898816b0a3642522dbc4152041146e76c830b8b62379c505836d0b4227da0b5c16b028e058c2058367013a3cac8ae830a878b139c26c88d486170bac83190951152139c1ed416b828e058c2058367013a3cac8ae87a70e7605ac8a642c39b1e27520b5c2eb13aa1c8c1dd8de6828f02740b58147058616dc7c48ee506160f145728a3d15ed0f160b5830b028e3b941618f89013a16dc31285f709320bfc17d8adf0ef61164861854516ea0f6a185c1471dca0b0c7c4809d02c605ac2db83c511ae254c31285f706123e0426382c106150f16772848b0c4a17dc175830905f6121c1e2851b01b2)) (q (ReplayFast.packedGroup 6 0x22845ac4a1997622ddc6108451184926c64b389b10f2a22124d8c9670f2a30246108a19176d25d65468a5714d6228453847f596aa31dc43581470f221e3c3af869f1dba1fd44ba89b113460c7c56447f58fea28dc18f8749159928f631388f48937222c5df849b184928ee89d8890946b240451d891b183a24a444a8bcb0c4e28d251dc90113de27b251bcbb51312301a48dc9ef0c46247c6a690230f6230840cf891a923f247c4458bbf181e28d61938dec93db24946238c1918a630ac193860d194525a64748a8110d61e443c7875f0d3e3b744b48975130726c44c18bb89363162c4f64975950236dc4ba858f0b16266a4b4c86b0f221d7c540896912f630fc2c989b092d31a7c47486230f1a13dc24485e3043a0edc3fa89690d723e0c53b88fc944f2e2c61e8c4708a22f1a4f6c7950aae293c5e049ab86da2f1a4c1c989181525ee6248749187d25d66db80610cfa26242e78557180901860308bad1f5e2e824b4c32722ca2624485464790b622421d7c6470c8a3e541d783a907fd259e6078989177d258642a888492bf23046a3862915912566845858f0b1a162c4b3481b903631024a5cc7711d2232c460893489f32f3c60884f917dd24de5e78c26926b24945e38c1915b222442b68c2a92331604141899c9203163c2c98c3c8fef1fdc47e87e690173004874912b09f22fe2400c9af189a2b646158a89178e2afc62947ff8bce17c423d47f791ba1fd42c589871322268c4b98dab13411fd64d8899512ee22844c547e78fea1f9c3fb88010ffe0c1c40548fd8b1e164c44148dd8b1e164c48c8c1f158a2ed42b68c0691ab16a41e748c98bce0eb41cd913284bb09741338599219d230e1ae8484916f29c46158c29185e2e7461048a189fa1b4240dc91b18122b1c8ab8a788f0f314454288a11aea1e1a34cc81b150903d634c88cb0d71028e05180f48d6f246c6048ac70d6e2eda407cc75043901060208355101d206e55d8c511872248c56a881b182922d6448860b196121667e389b290a7219c43985011129206e2fc9156901f266488f47f99e2a089a1fec4ef07f91f1e1e4857e8e9f044c14142d38e9e0b4c1678e688e9f1d3c74c478792462f0c56a815318291c86190911a8e3b006c00b80e48dff199c10446e18cfe3da40fc46dd8e4232e2020c03f00820822305cbf51832140462945bf8b7e182a361c5ef06c91abe3f98829211a20c2349c895185e069449440f190fa03c4538421f843e25e2345c4e509ae2432305cbdd185a140442945bf97a62ff442945898406086c01e8ef68b0f0c84370457791920822228c54308a115d65d284db11f9151e2a385ab1eca11a42b04447888e2be20d4c05b083a06a22afc8e309b62c8228dcb5f091e2d42223c48f16110f161e28ae309b6233a21cc81b11a110de8b78af287f7424c57c436186f20d82185c5bf0d71092e572836d15ed062630484930d7100d675f849f093a2bda019c033006a28d20a4c1a120e504ae05a867c813b46a44da4035806a092c0a4809d025600cc0c49111095e4402095c09d006600d40a4824b0312444404e8033006a0524125818917b6092c1988035013a4004095418989a618cc31b85f7096a03641208367031229946308509060222d20c4c6c50311092e0a48033013a092c1858ed909ae379a185cf2b1166139c33290628497052401a8033013a28ac304824b1db2139421b88b2849737bc0f9c8b309b6379a0f5ca2709ce22ca0a4c033146200d404e824b0292189401985850a8a07ac1ed902d06ce076c0f9830b07f605ec1448a81085317dc87f86b882f7080c15e86530c920354687817b0db90fee49a8a590a3e2952185d02d03b60f6c2fb85850c4a0bf42a2832f04060a2451485770876187416c41f383d617dc2c2862505f60f040a4803303e507ae01a809d03d6092c0a4803307f60c2c8ce8fb3232d0fee01a8033013a0c6c5148a2707f6465c5a6842514590fee25781b909da034476741eb849605243128033013a17dc80081eb14ba29448aa84230c3e29cc3c885470d9e111c14481ed0e4e24dc8ce8e6283d707ac125900102921894019858507f61ae4514848f14550fee8008035006602742fb831b061628a45158ce31c6907ae0198a31006607ac1259001029200d4312809d0bee0fec17d83c103e50fee18d812b232e28a43878a2b144e02d42118f52825706e427680d11976060c0ed81930256217a185c6af100a2402125c2e90a8a16140a48ed9006a1894019809d0bee092c831830b095e0fec1ed82ff06ce1da420e805b22960ed430385751e810fee01a84eb05d200cc13a86930b3601d428d8a0a861716143128a2b0c12123c35c843704e9092e18582e883e7289c4408a28829300d404e8f25006a027401982e90292418c019809d006a37bc13a83db06ce102c40741a9876a166c83383f482930ba46f78275096a17dc1ed8367081603b451584211bce3bbc28085b0806b00d4019809d049606a40a483fa835307cc01984290352157a214c24b03e600d4019809d0872036480083bd118629bc42f90991cb1092e0f98035006602748a08f8109c240dc45941f38c4a07cc214803304960fec526455f806628a2214c033145e02740198035085207cc2af8a29065e126451885778c4a161481686b903b6171410480b52241157e5148a2f0932) (ReplayFast.packedGroup 6 0x205c445466780ee199a3f3ca591182150c4454667932a0e9c25d839f075a122c07280ad016a0d140b486b7127a19a44f781bb0c021b341fb83b70fce199c23d85970cb213dc4b484d30fee1a923f3c48b0c0623a43f387f712961f2448d88948d9b23944ac86cd109e222c228885c903324f41a281db0376206410d8c830536064c0868cbf00ee122c42688638f7225da426ce61217e23a44264819837602d415c8589191a122c2be455396262e445814519961e1464311862915b514665c88afe84bb046c37f8203052215dc43080590bd6146412e884503860d140b486b71de619a40198a81218216647de84d3006a3a4475685530d71097610486ff006e070c1a282030bce17ac2f881bb0c023234832819b1192097413e8819025a3a0c01a8b2a903342fc431849d22fd146608d86ff041200dc101829110c201640e181bb091612ec28c87ff09ee20640e1834514aa42fc431803304fa31ea28cc11b0dfe080c14888610cd217ac0e1851902d23bcc42283450d6e122c0198a81218216647de84d310d91cce2c6858b16f91ade0dd86230a3a34da28cc11b0386082405a82030aee0a4437f8861006e122c30085e70be217ac12e827d10c6066c1d689ef068a0a240dd88e918ee14641fb83b710f624d42c389750c221adc2c5888719f22c7c212898911421cac3998c248d6f34bc35b488785fe0be43d8872f1a9a259a43dca8121824664436c6b90b16434a28cc66909ea195c2cc80330cc628647648e890a323b0a431c09f1cc242fc838917f10d613943c887970d3e19ec8508b1d103a145c2d38ac090c301644a248278376122c25d87ff09ee15f440cc1690fdf211431cc78d108d15f649e834514aa115604f8e1d1cc242fc2c9917f09ca08fe70f830a8237209c0f481f1023605fe76b91808237209c109811b104e07c40f681e90c0205fc10d80cd047e18b47cc8ed71c4e0dd487c841f022623142f9838d0c3508fe06681bb068a24f47cc8ed71c4e0dd4121895922d2056c63b823f021a143c64681690fce2e4c3f78f831d5e39f47438e231cd61ec428e8091004e15f431c423f86ea08943288e27071a26942f1823106ca21ec1e6417f8572450c3fc411b876605fc10d8453019a12a4413811b0c5a07c40f686010c3617cc08990f8823712a40bf821b08aa114c066848b104e07b449e83450436419433481bb03e2076c300861b0236196463b850f00663d7c34c8663217e22d47c686b1047e218a08dc2430236195c40c85f282ff450c41381ed052e12a414d810d057217c40dd8f17199a134c63b8959127a122c1d98c8302fd209e10185f1053246041048203038603844368cbf20ca209c2f88f3910c21a341d582151c0e0892430c1bb0be23ce41a28299191a450c0b48ef3109645a45c9897311aa2112413c203053217c48c0820310da082441385f11e72179c14c895903763ce4070807f038624f41a2820d07420eac1d88215134a45a4832815b0a1e209474182e501e20f3c46a888310c103c62878bdf101603c47354883892e2c1a172ce911c723a6475387df05c920960b490bf104a125c176849f14b521b61018209096612a422a906510da06ec0e183450bd619a47de8e810b02166401990bf1f160ecc3318a551b9e1abe357889490db0ecc4154863837634bc6108c4117ce34d4719482b8406209e14c8944904b31dc85f83c51041208e41388251046408c415484da0ae434a425c84d0b1a1644441482f8b1616445238b8d06722ab2333c6010cce039403b82b9015a3c6c08d85f28cb318ac32c47ef98ee212c43187ef105e221c4368cc122351e961ea8aee835f1e9410d4181830239a408e8e20830304840998e1282ff2084422412d9c4204b4742416180663e2c4188829051e00cc0b488091062221444785f903ad046e1a2811b02fe06bc0c08161013d295652a812d0232384a52ace5f023a386a4ccc2971332439c52a4a598bf238423f4c7df0fd12656442909f1045264631583771e6e19aa41cc83909fa20ea40fc2d3103d262e0b48972930f064c0cc828092ef443c47049738a1e2e4c7624945850e428a433ccb90f2a310a350c88f0fe6219c4398831110a213c3508808927f3dfc890490f8b3a243a479c9af11e6224244ed16d20ae189c70f8b9e8adb163c2c58803127e25cc4c389910ada227246ec8dd11f9228e40388a3128a25dc4ca856d131529562f786711331294e3138629157929468168efd19d61d241b68bba8fe30db43f84a4f852e0a040c9818b028128f660e8b8f147a24a243dc549050503d64ac900110f603d24b2c965042d249e11882828b0f30745468587179521f643e800891e72e2c5e38925187a300c5fa487b8c3e1ae43c8875f10f51a9635288949197215c4b346a58baa18445d145a98c161a920a9c8cb0b522b6c4938c1b1792054c54546a5978e2a24352892491df2fe45c78c411796300c49448ed91d623bc476902311e5161e494858715b929361769110948712b465f49b1983a2e3c620902b1795231610983b4913f24044f7900d0ad61ec43af869f05fe26c418f8ad890fb08447b64671879219c243dc8c50f2a227a43cc87d10f621fc6db8878948315241104a3f8ebe1e523a9c3b707921d4c6158bc7187a2e2c60c8c5306da36223a9ca19146e148c3a9875f0d3e26c251bcb8f16da))) (q (q (ReplayFast.packedGroup 6 0x152408d43058d162e9c26d88fe84bb0c1421c407f868a02bc0a3807f04ba39841ce80b1035e23ac4ac893d13de0bf476e8507966e2ccc6a68b2e84bb02bc05881af11ce0972261cabb006617e433190bf05f20bf42848edd02b21e6c6288bcb11022e3a12ec959015e051c03f80b1035e24f41a2825d03b612841ce841b8bf20be42848efd14b21d242e185d119d21ae420d8afa894341c42a18c7714b1106e21d836d08362ae4574441b970a33a430a8a48871317e42a880311dd61194250873d06821d3434280551c32130c283428f8bf20be428490bf20e245fc5408543085232ca0d7c4b501b206ba0a3c1f10f3d02c6058893d04ba076c4f7814700663ff448b90bf02a626b417c850919721e1a0a3c147015e09740f881e90f8e046c2a4905c82b300cc59e4153958e29e461c828f02b1051e12e80b103b6051c49e90bf0ba61d6c4f7881b11ca0be428486b113da3bfc3ca8ce8828f02bc12e81f103d24174058825d12b20d14121841b073a24f40a990c311ca051a0a9c0b104ba02bc02d89590a660d14121841b073a23940ed893d02a627bc17e8edd05f214243a48b25093201820a9c39d13de23944ac82f90f2638e4710853120ae31948378463071a054c33f83891d6914ce1a2825d0486106c05880af127a122c2588531a0020e7447289590d71106e05888e504ba076c49e91831cc2106c311862916062ac466a8ac2883739844f782f90a121d24838439d8c4618a466288cd1562019c4a44271a0ae28743e4425d815e016c41541d7957e30e20accac703ae268208dc597043902c649e8345015e036482f821b03d20a6c08d90bf22ee0ef41218f8b0ba602c40ac84ab06ea1fe20acc80b0a1e372473e8e4f1c76059c48289291c12243208dc0af01b2417c0f48033096e086c2f785f104e21fe43288041043902be08d8159015e0a5c0e1870f130e3f140f88f3b1e1e0a047828f23031e097488c919f108a070c38780b503b60a5c7e28987073a14dc20e8959225e06f420d439d89160e7447e841b913a210a1cec80720ae200a12ec2971f8a070c3878219031e0cdc7a280b504ba0e7420e87e7074e14da1cec39d042632321cec1db13de14c44ac848b095a16a43b3839d118e467458f919123260db43ba872b1dba1cdc794841b10b20c9c482439d8916076c109839c8a6328f44d9439d8f5232c442c8a3d0c46221a12ec1c30e1e063c14b8fc51e8a076c2988c8d0a6e10741ce8481149a06f412e4531a23a14c41d387e68a63122c0e181db052e3f1412ec25d0aca231c8c88d032325146631187c90fd502be0ac811b015e3f140f686db0aee1bfc38e89ef006e20442988ef3109614643ad8831105222543f985a310e5146640880330b321462298c159023602bc0f685770db61bfc01b881100b21c747e283450b1242fc29990650302295429883cb0f4914ce2568181031a066c46485368a5b14cc2968fbc8b13056405780330b323f1436d811b03da15dc38e86ff006e204428cc5ef05230f2c10e40af852202bc28c45538aa6447442e84e50fe5154e49e8845037a210c82b89948a3305a40ed815f82be0ebe448888b20ea22120afc82321a6265486a9023108d02be14881db068a046c0af85190b1202bc019897709ca2c02057c0af0fee134c05781f102b2046c30087ed0d7619641d785528fdb046c88e458982360a440ed815f0a3227bc49e858900663d7c7fe82ff0f6206f47fe87ed10321d9c3928bf312462e445e1481997ea2f1c5c889248fdb2fe45e58b91125102be057810c8d9b1d9c3de425d85da09748694589823605641a2829102be076c0f885190b1227bc49e82130d9a06840c680770302122c1d387e70fda1d6c35888ef11e61d9c3de87ff8b4e2cf23f6d0010f92257a2c4c1f10c02256427586591332162410985538d9a14cc0c04519927a027c70e8e61217e164c0de85190c6213945b285528a33415c28c415f82360a440f881db068a0564256815f0fda1fde1098180824300cc3318ec7024239b23f6c9ef127a027c70e8e61217e41c42c986070e920f04176911d05f628a42e58f328eaf223c418889110121d5c44a429182360a423f3c41d0b2e3bd2148c6ff00b20a444a2406180c22f023dcc32711c11ebe1b68b008d9b29540c98589057201dc431469d893a205c42a849f10b6408c5d9466792ee06960d28b2a8c8f240448b849b0d3a1ebc51d42d385a6250c7424639a17e45fc24e893d013e387473090bf22fe164c272847b817208fa12ed0571461057e2c480af197e04320acc25d03e207b40f481db02361804109820702be0a5c3878987016a03940ac8f23015a43e4140833708f618e432387f7108e408c4b046398cd221e433388470c72188c27e8995233e1b3432c84d320ae21c223dc1bb191a122c1cf84bb08f6180c333886b0f221d7c3dc8bab118e1f9c4608d470fd7387c5dc47e78b0225a23dcc3f90e9223e486287c88ccf28d435843f98b26162c4ad415f83b606ec1a2893d103205a441186b7132a1fb443c8667043617bc3dc82d302d221e44ca83450d6e24f425d88270ffe13dc0cb863916e6245c3f9889102be0fe23dcc193046201dc48c87b90fce13743f5466783b624f440c8169068a1adc4ca87ed10460ae42c4866705a51fb63fd86470fda23f43fb854320462964270887e8fef) (ReplayFast.packedGroup 6 0xd5603f802d16b6005c52141ed857207b4720899900f50d4e1b985970792107467f4347983a135c5e5428f863e2a8213cc88f1062221444a8d551011099630f82790f21092627680d1197606e450842398a9208740ca9086820716fc1c490230d7d00b601681c3042601fc14b8fc5014a2d6c66f872713f218b430081030976186c1ab835d035f107c1da4103805a070c14b807f13f21c9c3878b5b1f8a029466f898703b60e340d7810303f73c8c24041af8c020a5c31680a50a9210c42f9860316aa0e344ac8987016a0edc7918481091607ec19b81af136221ac3c8875f0d3e260c4bd41d78ef22be20d7c1af03ae1e343688b1e83af20e458282ed1c8506be57f8b011b6e2bea016c07f005a2d6a0a9cacf134e310c6258c25157e29fa041c3db188501862a185610e72155a016c06106e606bc030807f003a337c0a990e700660d146a0899d03ae19a4331880101063a842d68e2b04720e3401642398ece15bc3d887b50ebe19ec43385b903b608f465d87fb09763b1a016ccdf0cc63ae48738ea11c563ac46a081d71576118c01682651e8e1a0c393821b097a076c05a848b0aed00b61f483ef201a15ac7618e3d0f6200b41248f82843f2f0c10f8ab4846344dc27c41af80c2337c01990be82a707b411c406180fe01841a98d4106be0d6c1a2838d073e0e6c0a98033217e198c7588ec31d8e06bc222846d01a239420beca9f232a167c8054153803a05f204ac2cf00d10186118807f00c200cc1a29147217e198c75c8ebd02a60d9c1d583a7074638947638ec3012a04cc0d780570cfe1c4c1c2848d08d222da0a9c0330cc642fc4f78f27003a0d141328eb11f8a1a0c61982371002054c0ed8ea1204638aa132c5f10d8508c61aa807f00c200cc85f8d41076e0d1c00e83450cc63ae475882311f8a07b480885e71d2600c41328ec7226611b2132c3b3075a12ec7128ec308c6327a118c033217e198c4f78f2717120d1411b880102a63a842618e2b106e465462e8b1e80c300742a4806102fb087452085990461040e8a38549074e3d1c1b287270975018603f83550cd235041db862b068e0d1408181ed0db6166413280b51f7a3b4c0be8267042a107c1da848b00c242fc5138a19146e105c7598e971d1e3fa4761406190d61e443c78edd04f2018443587910d3e2a044c4828f1ce628c46038c05157a449c605428f96d62da46db8b6e80c32bfc0308db7160509e634f8e6122fe3d8c4c48ae2820701fc1aa8d4116aa31dc1a28959083e040c3938cbb00b60a241088207118a122c258828f0a1e080c4058eb71d363aa47648e2304f23b02101ca8110d61ae43c89017234e3d8c419410380fe107c1aa89591a822d5463b8017068a040c46283b5040608341448cbf08da0a3c766410380fe16a41aa8d410976122c4ac8b55076e152431586010d06086c081847903b602d430185250fea0ebc0d087528b5301fc1d980170b5219442de82b90bd701ec72045bd803a25122d4c549003a249a1adc35b16b5075e5638c4114f226845db81d7184110fe17d871b0f960f0421f45a38d1216265ad85490a33439c33843658be217bc1b28b5a851f398485f917f051e2a0428c426584ca05f47de4525a30614922bbc89f0d610ebe5aa89590916076c1a283b30a4a1fd452a83ae8a4b398485f917f09421466739883282070d8c31583cc815f10741fb407f80fe02bc72281031f66337c87c4517883a0dcc46244f9979235cc5e244f58c462a0a1c4c4f9126d051e5e490571771040e057807f020612e402d81468643146435c43118c4e2c82081c0af00fe3ecc0e18e45042619a438780b50386076c16082970c5a180448785490206186c0a385f30842122c4ac88e50622112c395845f1dba1e644358a271362202c6ca8b3c862323948c98b031a8e2c02081c38d020506be5d88bc7082e2d620a3ca4f013f063c8ad407f80fe02bc0a381af013e13ac2bf805b097210741b983b5071a06a204fc07f03da08ec1a280af021e0a9c02d809f006642fc188409f815e06bc02d807f03da417c36d8fc50bde179c14485eb0be20d140a386010b32224c2bf815b013e3b4c10b827d11ce146c190880f1da60d1c25c810f076a10542928dc11d9a0e2463b89ef18663b5430584f50e6616f42d3881b0ef624a428b8adc8643146c40783208a370d6c10e43219da60d1c25c8511068a043c1da84150a4a3704766832107133aac7468e951fd23ac2190c3450a3615dc63b89ef06423b5427a84130e3e454c2a183888a37056428d858d22a515de67c848f12050e265408c77068a106c214838889eb389475c8469081e1062190cb0b091e2bea0e0c58b0b222e2a04fcc7713de0a2404f8e61217e20bc473917f20e22a04147854323160c841b68a95084a3d720d7c0af028e01fc0d7859b0afe3f140f6823b068a043c153805b06e613d401990bf0cc63a4c7588e250062070227ac5ef0f8e08720d7c0af00fe07b411d8345021e0a9c0d78033217e016c188c6631d2638940f2c02503830154340831103ca1e840e08e9d1da63a820d7c0af00fe16640f6905f1f8a17ac33484f51f7905662c5859115d902c601990bf02a501fe05780b100fe10e40d781588a67027c272917e8a63150c5dd4159933a2aec019893d13de198c85f830505fe1ec40ac879b169510e60a387c70afe)) (q (ReplayFast.packedGroup 6 0x28e00a801b0ca60ca41a2832f0662195418d80c103b60aec06f80f101463e5407a40a38036030432a82bb01be0054051833106520d1419782bb09721c1432d831b0ca6076c07880f59a1e0462051c01b06360ca4198832f0182076c32a82bb01be03c400a83450c92043408e80a3037a063407a411d803619541948331065e005406082bb01be0c6c08e86490ca6343c32d8962823b076c0788345048604664ac839d13de23b417f87b10836141a086c4ad0146066c0c6853a818300ac00a801b0caa192406083b3076214d2060c01b056e0054329832f06620ca4060801b002a0cbc1948653096603b42f681ec8183024406280d502f6094c00e854b052102be726811512ee39a40c9886e8147076c1a281810aa5005600d8329068a0cbc198865506360054019899d0cc642fc6e7802d1fde037c1948033217e0d141978331019a036408681bb1cda3a2428e81190ece09e2016c033217e2aec48b802d05fe054c3d8879b043501ee7f780d9023a222c44a860d04f1005600d8329068a0cbc1988655002a037c05180af00b606ec1248213057a030414d820d08da043403d40c1857a179c1d09132815f028c00d8655002a037c1948345065e0cc418d802b03b603c40578939037611b407a40af802a00ac0f881e90146006c19783290ca602bc09f80ff04a502be00d832f0caa005406f83290056076c18d833101e203042a080af068a1adc4f788e914b20d1435b90c1103503d6096815e8183006c194832f0ca6005401581e9124d02be46e856d1145028e00d86530caa005406f8329068a0cbc198831b0916028c25d805b0056076c0f480f1015e04e432d89270a820eb41ff895911ca0e7407a8a59166902be25d848b054e064c09b8c7711d2143c060880b015e2082060ce4f1d0e39f40608e2281e339848c185330941028e00d8655002a037c03fc01b06520cc419784b10492122c18d802b03b6057c03f89350b0e1ac42b6891a80ff23a4860827120ae2374451402b80360cbc194865303f5005600d8329068a0cbc198831b016a08dc015807f014600547ca805900b63cec0dd846d0fd21f7c4bb40a380360cc40158237002a04d405183a1196d028e00d8331002a0164015805b1e7604d418d8329065e194c05a807f046e0aec1a286550c82180454382870c06016c0dd8f9513de0ec41d0820d07fe1204172895911ca13dc2ea90ba802b006c19782bb014600544a240a38056006c15d8653065e0cc41948091018a04c43a74091a1ee251203fd17f217e115424c90bd165900ae11b801b0576194c1948345065e0cc432a831b1fde036411281bb20ca10b40ad807f050e00ac7ca850f03760ec41068e8305ca20ec44180f080573e54015820280ff0d142878c8d02d201fc5c9838f1d0e39ac73e8e23012211ac051423780360aec15b865306520cbc19886410c0208dc11c84bb0c36031406a8253003a152c21a42538226249a11cc4b121ee08e443080e4847312c487b80b5014e02b41d98238849318e40b44239896206ec2458927073e178c2be848902d213dc3f74237856e190430084a901c20334229861b022617ca10dc03316950826070904a84072564412411d9c4a047409390651ca107ee15e85ef0532249a0f6c28302633ba4081c287042d037e8758222815f16fc081858f130901fe1a2898a80f70b4c40f402d9786469c5e58bbf0f5625e200dc02d00fe180400d862d052e070c3878b5b1f8a037c30d836306ae01ec7878177015e01fc00d870f052e3f140e1807b1e1e05dc393802d00662114316860116b6037c30d835706c6261c0da859d042618b4646848b0a5605d41ea8b7c80f7006c31682970c0201fc5ad802d01be186c1b181c3036a07c47e2835300f60554140407b80f608e206fc01b00fe00b414b898716b612b41c681fa81a30e342568516803701fc5ad802d00fe457c00e80df01a21b6c11b8033217e0d143318e51003604c43ab810d022a39b2068c07f01be00cc85f834501a204c483288450066198c09083b3023904c606f8033005a42fc1a28663002e007452184ad1f8a3b1c11b8757024204c40c68e8883031bf4372411d9cda047471240df80fe060410d820916b61c9c30d80df0d0627bc05a81db1f8a18ac300835706c6168c63b895903da080c3d486b1051e0c0c17d845f07822cd4124874910ad09265a3879512cd082603f820916b507b685f8a8103d9082603f802d095a0e341a9807f005a06047e2868309da41ec104850d090108260c9818d030907b685f917f02d212741324181805a01fc124807f16b600b4276801703da17bc03f8b5b06b6166428d802d06a61ab410480b506aa0d140c083b30756083412990bf06bd094e1a28a81037a0994766418180fe2d6c1ad85990c5600b41a986ad041202d414d8355021a0a241a28253217e21140c0852d14a9094e2cc810d002e0d142768a81037a21ac13287910df61d3c10c8ed3042e06d4129818514aa0514186882c86b701fc0168b5b06a61ab41aa8345040642fc1ad83b307560e84106835f837a3b321adc07f0d5a00b45ad835306aa080c3d490bf12b227bc14d810d068a0d6c24587fd03020a3c42986a486b701fc01683550d5a082405a8b5b06a6080c513829b021a0a641008345167a28e44228b4b1622169c565420392b206f463b8ad70405) (q (ReplayFast.packedGroup 6 0x11ca0f2c15302da0aec0ed80151e6202c421c825d12b231dc49e81a58bee0be428484471dfa1d2478f8ae882a705b40f480151ee602c42458f2d0ca6054c129416d802a3dcc3798679018a194c089892702b707fc0984153825a178c493413180b6040a096c0fd0542081409f40b1802a02c44b88295025a18b419481c30e1e076c0f481f1019a0434089813318c6391c30f87910ebe06941e289591a8e1f2459b412d802a02c44b8815b03b607a40f8812d133a07942af91790c0a054a096c1db12e205b415d8131025906360898c62826303341e28131003d05b60ed89711e5a1954428836702da391c30f87910ebe04b4319855d22f104b609681e482b700540588971127a063455d899d03f6056c67983610cf1056e0ad86b883f724f41e2899d157617dc35c82fd1a8e181c5c283bf040631145688c11121226a20f6c4b30a69063600a86790c8202c437980cd01c225c414a811318c6075c4ac818c83af1bcc14a85191f3207fc78585e51e720a1c1d98216831b391c1e2861f0f2224f42fb82ff1a8e2a9a0c0c5430237046c2ab41478c12181c5f1411b87821e5c52540c99e1607fc76b40b1802a0a54058868303d2076c3b580db016a0324300814710d204b408d8175041a1e4434f81d6823718b408984731c8e187c3c8869f03ae1d7c2ab87490b9e06040c683c90235060634f8180828f02c40a3899d0b1225620a3c015052a02c434181db0ed602d40a381ed0b1207ea106cc5b18ca30d2101cc35187e2b244d190f31875054e30f885f0f221d7c2a7414782a6405c0a341fb87f607ec3038da709ae2bea0fdc61f10be1e443af8749181a135c5dd41ed83ca06347738b6683cb054c80b8a530d72181c597415382a6170c2e08607201629620a9c61f0f921e443af8152831b3e1c26b84e316d1054e54f90170f2a402a058c12d031a054c0e1870f03b602d412e80b10b82181c86281e48163187c0588320828f351c0a341e58bee351c17c86b90e5e181c608888d17824284490415b9a8e181c59f4153831a005449e825d0bee056c3c88c650c3e170417c872f02a507562a18562831b00547b9818d0e1e02d40e181e903b63914194862d052a1804086854908e6391c30f87910ebe069412e832119be25620a3c321028e17042e29120834b231c2b2879521890636096825d18ee24f400a85f70612351c35c84c70b8e391c3038da70e162b444908337148906062258afa82b71d7c34f82ff0b9218a452985571cde056a0bdc57509ca135c485416f96760fd20b4c2d70f2105862c9893a82bf21dc592415b8c4e172c2258ab282a72c6457d883f2142236a09bc843093a2bfa09acaf9093a20f2099c32901c23e64098c597132104b6096858f0b262cca096c95b0b162552093c591061104863118627183904763dc895c823317e445d4117908a0694470410d846601ea07acb43029a2572078c6ab06ce4392060c36d1b9a3c0203fc07f220502c63c88565118e28fc86240af8936247c4d340a3967a2bbc1b68d9c812301d41b9881080ff0d4c334407b9ba60712016c3751f3100ae48089af0b16268200dc28f12b9005603d802b0972016c533801b00f6016c883810f002a0ca41a2832f0662194c15382bb007e031403b802d0066198c85f8e251d2638f40f28247046a3a82016c253022600741438381042e3b4c3b7402b803601ec02d802b057624e41d380148057006c18d832906620cbc03d805b220e27bc01680150ca600ac01f80c500fd00b60198f5f0cc600b203fc253022600741c081310edd01ee00a801b06520d1419783310caa192403d807f014602440198663217e389405782bb108a049c72840af815e0a6487b82bc815f01fc4a240918146006c32486550662005403d807f065e0ca4329831b0122076c15d81e903e203c408680af022e192432a841d0a6902be80e811304390246051801b0c921954198801500f601fc19780910055028e00d86490caa0cc400a807b00fe0ca41a2832f09660de44ac80a30066198c85f8dcf1d8e389409989e30d5d028e00a837d00f6006c05182bb03d241b2051c01506fa0de400d8653014600aa03fc3a9074a14d203dc01b06520d141978331063601ec03f80331ebe198c85f8dcf005901fe03d801b06520d14197833106360924058807f0056076c0af86b7037603040578f95025903064f787fb0d3a191a03fc0b100f601fc25d40b1802a006c15d807b066243dc19783ab128901ee00d8331037600541b38329068a0cbc18d837912b201ec05880330cc605843338e888163006c00a865501620e9c87640b1803600541bc837d0ca6028e0668113101d01ee85f81691f1239840b782ed10d6127c51740158036194c1948345065e0cc432a831b002a028c019899d0cc642fc6e7807b1f2a016c68780c10d76130c05840c1806642fc1a284b31fde33bc09086a080f7028c00d8329068a00cc85f86631d620cbc00a86551c4a01ec15d8f1d01be39447508127043e1d5c22284b91d8d01ee051801b06520d1401990bf0cc63ac471280271b9e0cbc4ce8abb002a144418d807b021e12e402a8ec70d0a0d0425184a508c61104366821a80f7028c019866300360ca485f83451c4a0cbc320860100f60af472885f10bce049c0ea875680f7006c19480a3006642fc3318345065e0cc432a807b0121) (ReplayFast.packedGroup 6 0xfe00a8bff005a00fc020816d015a0054016803f17fe0102056c0df015a0aec0f480a301c213bc016803f0cc600545ff80af0c8a045c20e81ec815f00b40bf86690a1e202c701866a815b005433c80df01b200b401f866317fe3d7c49e80a306c206ec7c6850f101637fc7458693136e13d2020c30501e900fe00a829517fe028c01685970162010430c80c5026a03f40f285ed007e076c0f880af09d602b201fc01517fe028c2cb80b1018a1864020813501fa07942f682950cf21954056803f006e0ffc1d6839b021502b687b86190b2e039405680a705c2067403b870d07260e641ff40c5802a186431582950c021bcc0f481f108e617b408381128163028c2cb801517fe00b406f80b1019a031406a811303ca14643f08130819b27bc01580b5127a1d6c1828b4705f20bf45a5872f1dba232c6ca817b10a502c6051801517fe03340708113016207a40eb40df81be00b400a8bff0de600ac0ed893d02a5041e08390ae8407162c5a340af93de00ac49e875b060a24d459a80af039f412417c416d8cca028a0a9c9ef0eb62cd41828b47039e1d6208bcf8d01e9028e0518117038607c40f482971f8a2d6c31683310c0200540a984730a9204320afc9ef127e0bec5df8bb70e8a2f1a0a9c0a3022e0a5c393870f005a02d44fc815e822f045c0518331005a00545ff876b0cf2256405a81db003631dc3d48202822f451c051c02d0242054c08b86bb052e3f1408e80a2822f00b40a982971f8a070c2e9870f03d202d412181f10582045a07ec0fd0029054e016801517fe054c0b6420393de0bec1e08b35033630cc3ca81a482a700540168bff02a624f463b86bb0145054e016801517fe037c06c80e1019a044c2e99089016a054c0f4811782fe045a0a9c01517fe19e43298927003a0a4206fc0151e5a1bcc32a81e903e2037c76b83a702a507ee2fc863c83cb07fc49341a593562e2a0cdc30305f6117c1e0855b0b9e150c2278bbe831b1ebc577417d97da2efc2468c24814727bc0518b4682f72c444be8b00822f06ec7c5811d022d05b61e280f5968e2cd407a8b3c822f045c4ae40a3966a028c580415f966a06f459e8aef08a22c0208bc8e115de045c656402d805a2ffc00a410989624202059c20703e207a431582950c02186423982e30a9204243f04041852a1c2c0828041018a10cc059412da3263d8c8c8410b821632da07ec2951e1502c60898519003d01067b9862b052a180470b81ff03f500b600a80fd005a02c4245812d091610ac0a982bb03d2033430c82950c023e640af804110fa1db20afc42b0c32122c14a8601044a18fc63188c306ba066c6de4135819a038414a862b031904b62158153019a038414a86790c821954631822502260d642a681ff050e3a92016c13503e207a4058801501fa122c76b8153005a03f409a81f103d23b5c058848b002a054c0968f991c4e25640ed8971234603b48b4830f079e188c52c854302bd054e8218f2c826b02c400a80fd09160a5433c8655026a07fc1438f0b042e17945554135802a02c424580fd0de619e432a802d041104b600a80fd0162122c06c8f2d0caa43b207ec0b1002a0a54300815301fa27d430c812d0c5a0ca40e1870f1e1e07c40aa8b94825b005405880fd13ea054c14a812d0ed61a0c06d81db03d204d40bd816d10a905ee00a82950162054c07e89f5025a1dac34181e901b6076c09a817b02da216a0bdc0150162054c07e8295025a1a0c0ed81e513ea1dac0f480db026a186409b881702db03445ad4137a04640fc0344135826a18dc54f9017201605f48ca88330dba05344a8413589162aec4ce813516ce377c09b84f718ad04d656b816c825b054c05880fd133a04b40ed8135127a2aec12e816d94b2150c7ea412d802a02c407e89f509160a5433c86490caa00d4286853902160b7a07ec153002a0a5478680151ee602c424582950c0203f430c870b1c2e0414096828703fe280400f8f6d06b903f600a80b102a63cc42238915127a2674245817b03b605b47b98f3101fa01dc0d2416d957609740b6902d14b23bf42228530834b10741b9903b118905b655d85f702da09740e78a5081fb07a47b9857f003e0aec07e417b802a02c40a98f31088e24547b9899d0de619e40ad80b5018a007c329817b00ee46120bdc93d091605b40d2841502f506960d285450a862ce20bdc6550c9214d20b6ce47157617dc0bd82ff05f20bf43b487b10e5e1d040b68203041a151c587420d8bee05ec17c872f182623ec5f8911b15a5080e6278c1b179229f45a78b8c834b24f455d85f7202a097417c88bd0a1208c42d085a71e022dfa07ec0fd14d905b65c08beb21b62ef2096c295018a04b415e41538162122c00a82950c0218ac0a981c30e1e07a40f881a513ea11cc6ef8113021205b424141a58c02005414a80b10c56054c0e181e903e2076c7988e450a9211cc66f820312b20834311825d034908362fb86a91606123c5f78b6317ae1fc45fb4203a326123c8cd41538c020054058815313ea0a54315820303d207c423985ed091603ac01a4203802a02c40a989f509160a5437986790d0643dc3298035124e17b4075413792b217dc17f8fd50f6207946ca813683cb211c24e8b02815b004c056810918ae05b60ce870882a718ac00a82950c023dcc0b681e902a603140f281fb8226))))) (q (q (q (ReplayFast.packedGroup 6 0x150c52c82a91572109c58a425384c2086c2c883111c8e1ae210dc1eb043602ec129829b83221b52129c0e704c242ec0f5821b01ce02ec0d0859104a62bdc1328afe84c3039c2c8862304c209e42c885f70c460bfc6a3829b03122c2c1488b0e8537039c2c88d470bee188c17c850905fe1ec43b4860511ae2c1c59285470e922c9c0f0829b0e422c5213cc9cd03122722130c1eb0436098436a81910175098607385911a8e0f5c2fb862305f21cbc28482ff0f621dec15e82bb04c209e210dc01504363152170c2e10d710ade70589cc8437039c2c88d47022e0bbc41d85f70c460bfc43282910f09045e406849f1399039e1e281eb01ce0adc17185f711c638144ec8591167e2d2408b8b450c4a3e841ed82fd0ef60efc10d4117967e12d4176836706fa0dd445d898f208a18a42a5811715450b8e073801518a90b863138394856f039c2fb82b6847300542c88e470472271c57d854315fe25bc57a862705bf29641548578847316442fb8253091e2724469823916150ade1888b03015e2cfa073c01501cd05a61b6844e81cf0f1416f82b705c605a408786230b2217dc17c85090dd6351c24584e90a220b841b38225138210b438182e5048e22644ab80e712b50b9649689d30a3e2752170c3db11762ce20b4c6230b2217dc17e83bf05fe1dec0a9854507b605a43c242b7878a07ac15b82e5051e0b8431185910bee0be42848d4709160bb41b388bb13a2003c4ab42b783d60b9414782b685db016c2748225138217b42f8842d224607fc098810285cb0f14171c2df05c216440f58d470916181431185f704ae0b8c5858a9b11b61c8458c42e38c460be428482fd09d2150c45d874906ce089421082d9055222a44de89cb0e422722170c1eb0c4617dc2c882ff0ed2351c24584e90c0a21942a188bb06ce08942f285f10f0a3c2c2d3887485bf0adc0f588e705a616446a3848b05ae0b04075c5f101d50b5e11d86230bee164417f87b10ef60b5c13cc7d10fa62bec13c8afe85af188c2c885f705f21cbc05790b885a7188c2fb8df1015e2192160c6e9031e02ea15bc8e7056e188c2fb82bb129a02bc4ab42bb8c4616442fb82f90dd60af40f082bb1f92296215ec9c7015e274215dc623017a3d5c57d42b78c4616442fb82f90a122344454889906da003a147c29d032b1b8c0ca86b283d7005401981eb19b6005c68d41eb802a44c42c881eb1f023e244c680330bee0aec175805b1416105c1478599002e0af450b428f802a44c41758a0b1166335476c859112660adc03e828e857700540f58f8122623e242c8898d006617dc02d8a0b082e0aec4968599002e26f415ec62903121c7c14c827d0022259215dc0151f02282c4548cd51db2164415d82b7882e00544c684b700b600cc2fb830303121c7c62c845d053209f41b38fdb0e0e085c7f783b70ae23b4c353429b952e005c4a9429580ce34320f5c015052a0adc17581eb0b62005414d898c856f00548988f6f002a0adc2d842bb8c4e272a15bc015131a0a5414dc4b51416452c2c585f70c460bfc3bd87690a8622ec7ef8cc706ce10541c184c0852b00548988ed911ce0a5214cc81513910a5600a82950c4e379a14ac0150bee02bc8a542918f621dec28a8fde851f078465a42798c46169c7ef8d4d1b2a10143bf40e78bee188c17f877b0606116c17e8edd0b4e3f7c5cb8f571a9a1dfc1ef80e702e509c62d3851284d3078482a42658bee14bc29185c10ea908e62a180af017a08e2130c49906da3c0446b85cf2155094e1b680e4849336542348cc6848f07840078a5906ce17447ba89c08473172c06042378c62387a119c5490ce108c62168e26843f1894783421b8b1a4142106c5f91eb90826307912483e312445c841e989ca3cca0f2c01504c1075e01b8e30837717e43c441a3812609a207ac0f511ad05fe10c8d0c82f7109c81a416d8b32068c26f841704fa099c380806500de1b2c1f28ed7076e0d9c10e90770196044a0afc4e302bd005e1168a5f002e05b42f78c8882db0f2c86b415f8b221d7c0af41698b420f720afc36d0695054e6f089d2826b05a430f40ef81de037a086c61f026a1e443c7831b0ee23b7408641358d72351c3128b44826710ac25589be826307fc27d411783fe4422072c5f701ca1e4430f85c11325039634f80e4821b18d469c873b1a362ebc8a8410b8bee18143de4109874635f2083c3ab074e050c8a790b081fb0c94191889681eb0c9c192892e81cf09b407340e5a16a0bfa06fc60908c103565be8c09077630e2066cdf7197103165c08591186102ce059890d09b223c2059c4e709b62db2058ce37176d02be1b68ef0814728ac7f38a1680ff005c1c7403f920e2442016c4f30bc10056051802d0c0200fc3168329052e00545ff867903d207c403f84730162198408980ae816300fc19480150cf207c40f48601052e18b403f84731e5a377c30c80a3016215341ae81090cca1c72058c03f002a0ca433c80b300ff00fc00a8bff014600b430080b116b601fc05740b1807e0ca400a867903d22ffc14b810d007e0054016832917fe19e40f481db1e5a028c09980b119be3912058c11d005602d40908305037a057a057c805166902b668b85851a790106116807a807f00b4020803f002a2ffc056403f807e00545ff8589014502b65808b1f09ae03d2020c0a322f6) (ReplayFast.packedGroup 6 0x39c2ff85f90cd21b0468d81310f0a219462a86d90b16169c67984f48263166c277837900b612dc18082250462031c2f685f117c203dc0ff8131042e41a47fb4041802a056405b820703de079c0ed8041095210ac0c0878510ca315c3a484f70eba3b746ca8c54830340242d7838d131d010600a8159016e076c0208227091606044324227896e02dc1038041042702ec0c78d04808302dc109821103b6039c00a82bf00821cec3d382c322a209c47eb8417160d010617380b703b63e240a8902d0b22415477e82df06ce089c11280b50caa09e414e804085bf2c342498b2684f317e463b8a5905f2174437582b504f10afe217842d05bd039e2598015057e0b943c2886501920d9c1d5837d06ea1b2469081ff03ce085c0b8827d02a6167c2c580e71965032637889c10bca17c406442e580b63eaa15fc2bf05c712cc27480150cca0de479c8e15102206a419d42bf85c613a400a80b7078a076c15f82e50e760b0c8a88fd704c10afe0ed861917521eb415f878510ca04dc62a42e583b600540a8859105ca0bb61b38efd05cf188c18842e5896617fc37888c50bca17a42f8902e85c70e8c20e86f1138217942f8842f085a0b7c064c0dd01910b7e07b80b682cb13b40dc81648593034c1ec41b5865a165c7dd81b501a10b062cb83c906e633fa12bc32d09e6095a0dac59706ee0f2467f40e9802a1a5c0da8075066613cc3a880e903090aee279807106f50a4e1e4801e845708c427983791e72385414980dd1cba08ac76b429383ce07bc7d380f684eb2bd426a8af684af03d40f980fc84370f241b98549204907e662d87970cf60f1c3c8875f0c0a150c3a48cb31fbe36dc2d385630ac207e47c7907883e7055c061818281d302a4074416b874e38320b0c5a5193903f666f876f045e007a07ac0cf199d03460b58f48812b0254051c0150b61025600a80950066165c2fc8de701a23e0427e84d501460bac45482bb01ea3b640b0862318b61e343c883371e26362c49640f589fa181431184991b0e109462d878d076e1e4416484010439028e6f380d11f02135427e8033012a03f405181610f1a0cdc6c580f48147379c26a84fd0526346c05181618926199414c40a3806618143118c5b0f1a1ae43c891830e861c0486680a281a3379c14980950066165c31185f909d6058424581f305d622a426d80d11db2282c2c59157137a095c20590cd06ce20d466d821a81a30bac45484db0066181404a85f9091e109414c91ab1416169c2c5908d137a09d418d8cdb051e08b40ed81ef01a2403c19b902284eb188c2fc8ab905921ef20f9c1610916025427582930066165c07e81f304af0de40d483011e8a343a0f9c0fd141607cc311840b06ce26d4459832504372e5c8d540fd81fa07cc6f386050c463b6421291ab0a8626d44598325033f086c55c41619bce00cc311809518b61e4437d816105d622a412b84db1e2624b4195828f045a07bc11990030081058607e81f304ea351a07ec58b141503d62fc8161002a18143118c5b0d721e4407e80f5114e067c49541618b16058215ec4ef096e342a15dc9d9137a273418389ca851f0cac1168c9b21c608cc03990031bea403a051ca2d014622ca12bcd1b099e27620f5c5431e8505ae117900e812b005404a41498e9244f43ae4095a0c616c46ac84e70b2202dc0ed8623012a0c940a44095816e076c31184e70b2226d40a4914b0e921d7476e80950585052652c85432295025604a8d4c816f02dc573801503d6052405b816b16e223645848b231f3a0a3c0c4416b83d6052405b8d7f11b22c247ce816b0e8e095c5988b37139e18247ce8d471f421da43d88547165d095e0a480b71afe07ac12b8b36851f189c58b42578c46351c245844705da016c597837d06ea2ccc82285a70efe07fc7f141eb8b1a02dc599416b816e0ba20a4c015029210ac05b816b00661d1c8048e6721060e34063898f003e05ee0ff85ae82d702dc0a4816b05d240242158e6721060e3406384d082d702dc3a34149802a02dc6bf88d91f3a052459885f7165e2c5c10f8b36829302dc6bf816b05d22cdc3118149051e25520a4c9cf11b23e7457c82ef107a17dc2ca8309090e052405d416b816e273c46c8f9d1afe2be4177883d017a2a6431482e901d6430c185858d166503ae16084af01d502de0f580b7063605ac33c87a682d702dc18d81eb0cf202dc68d8cdb04ae098400b873b058634e42a285a102d614040bd429b8c120b9a130c9c9064a234a12bc0b719b6346c12b877d002e34e4161873b1fe605aa12bc0b71a36336c0f5828f1a721cec0b583bb04c23494205836704ad09861dd836d04af1c8c16140b7802a02da092cae115e235b456f40b7878a02da073c75f0ef6207205bc12501ce391c05b8ae515c2124c576858b0d72189c5714125816e039c86381eb0176399c14d80b515be2b945748ae30932181c09240b781ce02dc0a8ce47021717dc3e787cd138a2b845788ae915da188c2c585a71fae042c27a88bd0efe0784282815084a7233c56f89c515c225bc05e8e52816f039c86381eb04ae039c05b861d15be27145788ae315d22bb431184250a86162c16f421b8552296205bc0e7119e2b7c4e28af115c602f405b8c5a81cf039c7c4801501ce098410d859104a6187415d849316250aee4e68b07164a0aec3138b148577)) (q (ReplayFast.packedGroup 6 0x10c3a485571fa22bec59285c9070d010e02181e11e4104463af8cb313f61c52081c55d02061552086c02d096e3a8c79c804183fe0404680402d802a00042b4802d0082336c05b88e703b6415430e823904a50106016804100020434723805b037212e40a180b50ad204448358b53202a04943118059091e0db40858b0a8223391c2b48a4b0f221d7c0888043138e3d8c4e2410d805a2b5a085c5a719662f443ae84151dba1e0481041038b9e0784158844d1299010600080411e62391c48a8569016e239430f81db20aa04b43c840419c8e00042b489150082187c3c8875f0222010c081816116f1040e0208915000215a409a8c690c4e04341b689e480870ab40f0810b129900b600a802d0002040c0ad8cdb0ad2010c05a80b703b6336c2b485f9078a0b9c17c8a590dd617442a182b513a1056e27481b901a6423c7d54103805a000401d8335016e13a425a9091027a07245cd4043816e076c4e083c505d900b600a802d0caa000402180b71fd60df40ad8180818b07fc0814043896e00b432a8653063600044ac85f903b6424472381f50032072c0218feb059a0cb41b38421018a0f043cb861f0e9e2aec16f8efd1082277c1468aa4808700040fa81cb0032076c3a78042805b00040b181db0059058e05b80d309e23fac1be85ea805b12dc103802d0002256405a803d01a607d466d8f89053e072c03d827882bf199405b41599ffe0ada021cf89008640b416f413d89d2060209bc191031e3e5a08dc6d5095606740c88d05040a4182088c74915d239cc57d40f5a06e089a074c1630c3d010e0ac9054808318dc319863102bd00b6080813d031e0b72000c001008200b400a804301e237c43c2886501ea0adc20e80e881eb162c26e849918ca1e443cb875f0e2a19ec1c887488087186400a804312da37c43c28865218e138c1b6854318aa3994169849d101a11dc156829d026d010e00a804301e306cc05d4001808200b400a80011c8e37c43c2886513ea39cc2c5861f0a86046c86387910f2e076c3af867b01e1000602d8041066600b472380010b02162c0ac906b00ea05ac30f80f516522bfc0b18b0e8003016c0208333005a005400081d90b3601d40b5817101eb06e420e80911df6453c07a811082e3391c48a861f0f221e5c3af867b02e227ec0db8749196613740ed83670d5627f20b8c7910ebe1e3c31885f902e213745928b070a861d2421182a905b105c63cb867b0f221d7c57d817115fd076600086310c6e391c02d8041005a057c25c81b90202050202cc5f915f601645798543055205b4367846508ce40ca0b6c7690f6209220afc9150269000602d804102da12e40dc914f0286033c0af816d0972016c02081b9028602d400a80011c8e00b45a9861f0f221a7c4e38e73214e276a0b6c0150002391c0208333005a245430f87910f2e1d7c33d816d0b3601d40db871506ce0764587816313f9076635581db0e9227420dbc9e913ce05c63a48391196505b67238915138e058673989c4821b189c4ee400180b6010400084b90372453c0a180cf021a057e2cd8075083a024477d81118f8603dc4c7852907a1043625c805b008206e40a180b51c8e00b40928111021a39ca088cb0315fe016415682d6821b08ec83590150c460b5c156805905360db40af87d70faa2c2c88587b1204633942028d9480b32bec7eb8af28003016c087804106660574016823b122a0164279859b00ea05ac0b080010221042e35c9055056208da02cc0151c8e245430f878f1dba1e4434f86f900b20a6c85382af0215016657d8b0315fe043457b4041808200b400a805902da162c073878482db01642318041005a00540b686b51be244e43c2886518aa188c0fc849d101a181c2a184e5064a2e5c52c82a9085105b602c8463008200b400a80e71be21e1443282b7093207e462a410794660c9411f40e78022166c00a80bb1cce084c105820704ce42cc0c78a0e80b3010401680151c8e016427581070c66162c3c284b903520d9c835861f0f221a7c07389f1115e32144f441518bf20be445d872f1616236c8ac8afa820f0054723802d020e37c489c878510ca27d462a81f90c46108c80381e91019041e016804100b213ac00a84b9035206dc083410d944607e202cc015005a2454723861f0f221d7c34f817100b2076c474810d02a2082c64d816c82a3005448a861f0f221a7c0b888e902a20a7437186bd03263e920b8c8e90b16039c4ea416d91d2054668d89150c3e1e4434f86b90c52159c1588a93152e1cfc54840e791be2c3c8ac8afe80b31d248a888f920a9010601680b7040e02dc0ed801502b2239c02c861900821e14432854318aa188c09b8a59053a346a02cc01511ce016411c815080b31e9c692829b04c1010e6f890c719aa0ada020c619002a399c1508cfc805b0104021816b06f208c4115802c808701040738227066600540ac878510ca431c2a18607056e105c021848b0952187c08d87910f2e076c281867b02da33640a94043808613c400a8271053e07fc0f3817102a6167c15f85e50bc608940ec8367043237e2021c06f03de01641be80dd00850afe14f81ff1e1509c67f2907c844f0ccc02d8feb096e0b341be83750bda17c42178d2101ee07fc0ec82170f3a0b22062c5590aba150c2c580c483033b5c5e64041802a01043328e4709de) (ReplayFast.packedGroup 6 0x2d437780150bf2045c4c081148237162c000811b025b43945cb87650c4e172c22f8449091a2f5208dc5f9130205f408d41258002403208dc43f0b92172c53d855a820703140068015000230ac5e384dd188e040c02c807f022e039c01541179cce02d408341159fa6066a083c5430bf2155445d87650b963682081c54300022f1c61584dd142617e43a58bf50846184c64b872b08be3cf456c829d020618bc01580ad05ee1acc1558ca718a5040e0008a13020617e438d82b1087d03160068001031a00040068015020e370c59e8b2b01e20312083c00d020e0004793810d022304845cb410d80022cf2083c00103823c9c2fc8c471176040e3118c52820313fc27a40c596222c046358aee817327fc68889ea808317e417d82f907821cbc05c90e5008102e65098d2d178d020e090806480832efc6968a0c805b2e3c1b68bca801b00340169037026100b601680010382003400a80f51b86013406b813d053e03147fe808300821bc2041c5f906ce02cc041404d896a13a47da8241085a0df40209044801b00b400684b51d460164026400d800200b405c80d7016a0b9400a90190056016c09e81ff050e02cc090800c81730c0409084b509d209041b382e5002a406401580b300c9003600a800d042d00b601680b9026200040e0810101ae031c0868f8b002a370c2fc81070cc63ff417e8edd1016040c1958e2f0432226c6268c431b2a3142081cf8b038217e47fe82fd0e823b743318b43020631ba086c0590f164022081c80b020615ec0864107896e016c2cc8571020e0dd428d81ae821b0eec60e4107818e035c89180f7131e14a2080c4b700b6040409f40839176020a062c1e70a5102e605c802d002a336c00084b700b60c0479c80b501ae04847c6802b018a00360ed800c820b01dc1fe40c5818a3b5a081cb6116ee2abc4788fe716d902e6000802d002a336c4ac8f8b017202d409080d1801a030c4ae400d8bf20bec1e08749001a2832061c1e113ad02e602d8a7480cb17e403288bb134d00b607a802d206e2562016d037005901962fc811111762832016c00112ba000400a90191f9a04844eb84f1096e00b2026c05b06f2010a01ac5f90e5900b60f08111071600362fc8f508003005401680010bf200d40618cdb227202e406881031be21a8c2c9800d009a122c24e880d18aa28cc81881e10c46054c52c8efd06060e542e7836708b61074275859707ea1f9c1db80651c7e160c0b9400d8b2637c489c8cdb016e431c0ed800d0486019c1b68ccb1df9040e6558a2101c600640fa815e81a344e427384e5218e19946f840b9805a030c89c800119b600d4351859301a2040c6f881bd020e20344e480b9046e07c2081c0010d46164c66d85f902060e5431382f90dd61424123810c82070004351859319b6040a068c02d018644e426d8394818700b400085f90d46164c08a8df10186034424e880d18aa0c8c0f0862305f2296477e86eb0ba2111415a40d1818600b408a8df1020a00043518593006a013418d8d6702ea31543028e73218e165c10d841d05760d0c0684115820a000401686a3006a32ac510840b019631541b38623072a199486384d902220dd426881531a8a27da088c5931ef90416000802d0d46030c0828df1037a044440689c91f9e108c3c8869f12fa045406f8a6318a904160618001005a1a8c2c980350bf20414064836718aa219431188bb0646043640684971391041600086a3022220344e48fcf0f223c0c4de829d065a31541f18394818700b40618df109ae0e52061c02d006a03241bc90c709b20e52026cd4718a900d60168001056e030c0268cdb227213843518593020a37c401a810708f62032082c0010d460adc89c84e10c3217fc21581050916045c81881530cca18ac05b81e506fa00f4383410580021a8c2c9913909c2336c82a81db02bd013601682b700020b1c0828df1006a13743518593056e31540268394820b000401686a30186043408d81170646041208dc02d072a043400086a30b260adc163804d18a904462c9832304d101363028c5b1a8e13f43cc831f064633843c68f111bfa11c43e087bf080e09ec04c804c821b030c01682b709be1994863410589e200b46848ba906ce0dd41be80cb07b613440a940c3805a0adc00081590186336c89c84e10d46164c081d05503c2272430482e0818700b40ac82b70002315452586230c0a1a8c2c981031be20e1c6b38323053a030a081c001005a0adc62a815914961e44351862302063e0c36c878d1e22041419b84151ace06d4878410582b20adc78890c7082e1e12081c02d056e13541ca40c38a16272a016c02d017612c409b40a19ed609d203fc1050c32399c25880c3019e007c6ef838d0909016614f817a805f1994795811b016d00b600a810d005a043c00082c700b600bc1fc804306ce01644e889c9138e27544ec810b0e2e1394454405987f2391c03f906b202a01fc3118059091e2c2c4a7810b064610dc0a8407f8c3e1e443af869f0205010e20e84b909d605bc1da868f20ce0fdc03f8076805f391c48a861f0f221d7c34f8743008627444e687c1139224b43df82f1138e150c39f85930dea04442ab802f06d6077416a80a1058a272a021ce47122a187c3c8869f0bf2010c3178593129a254c4ab894f0e7e150c21182ab0d9d010e30f87910ebe))) (q (q (ReplayFast.packedGroup 6 0x2e0c5c58d95171d03ae06e8ed6801b003467888b080c7012c03184091f2503a6322909681cb000404a40d580022632066c001006502ee00091aa8173162c0e740af81723652041c5fd064a0bea03fc5fb1e9900261a2800880b3034c83f403f89663852000c0150001001e07c81388003001c07280cd000e00040808059007e399c05d807f16662c8c8a68ae70106068457c849904c900fe003810100b2033400090cd1cce02ec03f803f165e2c8c57c80b50342181c24c867d1bfa10842624083a0120e34891404d815e37cc4e140078002001c59b40439872035460b400780020404041800715f22c2459980430c462cbc2d380cd15ce1eec2478ce10b1a3e7436b84f70b6e2362003c08309d200040808007008603d402680d70302079c05b8b348107010c0008b3316122c8c59a8ae7162e105c76540438202001c000804309d612e458481a906ce0de40418b37166a236457c8c85091e35aa021c0070202166c0008043066601d481b8b09165e2c8c30980cd122a03a457c4043800e0404000803f02622c245978613166a236448a8af9084619f405e89ce805f108c01784ff01dd001e003804301cb03ac080404380862564021810100b6001c25c80cd00022c24573860901ca0b940dc8af90286123c21184e3025503960008ae70002033446c84e7207a2ccc2fb8b370c460bf476e8b2f0b4e3f8458b40438202016c00384b9019a000420e8b331612255481e858f00860de40728af911b2123c2118b2f0372408459b814109ee169c127404380b6010a072c36706f22be424784e501c9040606680010e8d03c620e84eb03d9039e6238c5318322e2c10f8c4c800f001c0008b22805f181427f8d6d195237f2003c0cd000240f459b8b330c4618144aa858f070e00bc59b8747207a039c00384e109be23dc46c903715cd001e0a380f10b1e165439a87e50fc62f9461884930f1a33846fe8f1104f616cc00340f18c46051c2fb86b905fe06245f2829117c5039e4cf89a312fe344c4cd402f80021d1c0178af8819b000459a40c9923a281c05e8bb881070ccc25c84ed037201d420e8185032e2f62037d037006b00ec0ad400d99e22292000c001002a00d46e19019015e2a840378b430002005400680af15420a7459e8c5501060ab44eb406f853a1b8c03786bc815f0c744eb40838b5618d418d81490ec60332037c54902ae044c07b806f21c5019673b87948083168430784f4806b000401a8b01001a005462a8001002a2d1c2c58623167a183458f842509ae04344eb4035806a01042058367001a005462a84a700022d1c59e85430c1a169c872875d1dba0ee46a68d95198e075419b84f703ed0106000800d0082005462a8b11167a184c58f850118aa17e45a3858b0b4e13d2020c035001a00540008b1f09b6136489c90c706f2032201ac001001a00d400a900d167a315430685f9168e162c2d381d309e900d60008015001a2cf459585f9168e162c01a8fc30cca431c20b80e718a900d60008015001a2d1c2c58b2b0bf23f0c62a8b1102022cf2007c2311a420dfc06e8240801b010400780150002370c0dc80bb000200540078041167a2d1c6e184ed001a2c0480c863509722d2c085836706da06a4577400f810600540068041001e016c075806509720a7400080f1006a13ac0d48367015e040c3118115172e02b45fa86b30dc60cdc0a287831831040e0888c52815f312c62386230b16045201ac5f9006a040c31180af15dd040e2fc8b8f024202ba078c4b90c66134c26b8c0f0f5206a41b38347060a042c60c4083801a03c2032c001020600ac25c806500860d9c0414065960200ac01a8f3f00ca041c31180b5142a050c05e81b9125100d662586230069040e58084e509ae1ea40218367181e23840158c1902160d1a068c593020500d60e08ce90229003e006804109720054000875b01d6003c5808117006a13ac0d483670406045201ac75b03822bbc1b68114801f016c00a8b0100561d6c08d8aef00860d9c5888065084633b427280d1001e2854506810b1161003e67684230eb600d4221800f0a8632cc106875f051a05b456e400f959e269c4c086ed001d046e271836d00c904562fc88bb022a283208bc4d7163d03465098ad901a2311a08ac5f91dfa0be415885090e5e1a6a01ac75b0c6600d44d3894701a3150c146820c806b18cc3ad81e1001e1d9422f844d055600d459e40c5818a24c418f89c2818b0c8c18e89468083005400080d10082016403f8dc28083000402080d1168e0d9c06280152032370c5958697167a10545a58c9309fe2c42081c1e114b1039e31185a711790346062800d0002040c02c8e6700fe02d448b80e70056048400a80d08207003400a8001022a162c08b810313fe30945ef84230c264034090810d8a86067a081c1150002043409080150002275c26e858b0bf20c0c22f854314b200041588102822f162c00085f917622e645df900d1796040630985a7020104560008b4681e3000458040b99f3e4392020c00d002a00040208dc3168e2cf4872876508be03c45958b010c6e045405c8c9713e5045615781038e7e2c42020c0011656005400680c5020600045808125022a0104073c05900fe039a020c58b000204b40be80410c46312a08ac015001a000458081250b16046c73380b5022a041c50641159cce) (ReplayFast.packedGroup 6 0x372a014c09304da056c0d18d8d081e365a011c0b10746009420a85ff0bea0e6c1d68191006200a4011841d0142017404980530d021a143438fb91f520c54373806318be35846ad8d29025e0a14043804f02da163c868406381260f4c036807d04da01ac69f8caf07d6018c6a1407d9b7236ec66183eb1b7e432c231850e80d704bc04985ff0c02021c0d881110932030c59a405d883a17fc05083d3073602c40128c8f18f2322c6488c7d012e09b40cd804b069231b41f58c950812018c04c8139023e3e44388834f069a0dc40a683c2804702c4012839b075a00c4014802300ba009c647405d873610542ff85f50126014c34386e700ba317c6af8d611ab634a41428087025e05b4088817304b61104868405d810a024c02986870dce1a1418a805d004e36e202ec12f012617fc13681b10222060424c807d166a2bbc21d8551018100a664e8dc51bc6024c136815b082237ea011c0291ac632746e28d4904da01740118123210a01ac6684029804a17fc0cf80290252323a0cfc5ff1abe04a62228110805300a4042c0271a7500a604980530d0e1b9c3408fa9025200a4013807d9b723324027808700d7057411d807c8063001c1d6839b016200946d18da5190e36bc6988d57004e001c6d180850d020c4c7d4867f0e260f4c20e836f0062406c6d48385091a3372018c3d3000e32f403581971a2900960128c8f006231f20cdc06d0d221b9c0c0418d8bb6192c10e40b183b61804071819b016104de06686628163105430080e30086162c05d88490f29009e2ff86010086041c1b68102804b009c0128d5e800738046c080031bc9015636380b0800f03540d4805b041608440c6813700b6001c300805501c6066e0cd80ba800f066400380b5033d04de3268643097204dc29c41a981aa016c10582110c0202ec071816b031e169c02a41a18c02038a0cfc3370bfe180407a810701e21ca40b540559ad236146528dd1025600943708054831b085406a84b10319067630080428337169c0b5418da13636620c4c5a10ee61ecc79790c883030234126827e82fb0a8c611417b805e03e208dc6270f6d026604c811a82db02643374005813200120b1c09906a1056e04c82da828f02643d1413f81320cfa040c099010104e604c8fca826702640d6412781323e4a08fc0991e95037e09c837904623fda04cc099002a1f0204cc7dd00020bac3e2405f8bf2049a017c00100be005408380f10932028405186230066025406a805b01be0db40b184f318b600bc3c880f5096205b42a180e30cd20264856831b0cb1037e00a805f020e03c424c80a318b61e4434f877502bd017e0008095228e000404a80d51e56028c08780f101ea0b342498c5b0f3211c43c787370f221d0c7ee84ff0f1a09ec3028421028e037c23a815f08220b14765805f0e3104564e2910516f1042e00a80e281ef40dc06a40c789e6165c67f83ff00e20a4a059c41d0a7d010e07c81151409004679580d4801303540048fef0856414c310805b023e1994254913f02160f34328840b02ae3cac00080110066370c59e8ffd171202cc1c69025076a15041f9826705fa076c1df8a59008630f2059c10b00123fbc332800100662e2421590531e56370c31080110ca244fc063840b0952055c841813301ee20d40598892823f042c0048fef0ca210ac829840b0952055c8418f2b0cca0004008811f071a18845c380330422370c4498133045202ca08fc27d021600242159053081612a40ab8f2b0cca000408f84150c422e1c0198dc31ffa1c7c5a3411f89520024260410b801212a4215810b0e0226fa085c05b0012102c2548665071a06ba07fc09501f10026215908306ea002408584570e0203fc08f81911a4d03fe07f801e823f12a400485990cca3be46838f090439042e5d4800906ea15c437b80090b32047a059c2190216056c331889a801300241ba842b210602cc06c90de81673cac004866506ce02ca004c00906ea10ac84184a90bfe05f40e6801f224603fc0bd813e82fb12a40be80ff018e3e140cb8d0703160e5c09d417d86ea03da085ca7918423024620810b158d002633280010c5a18ac31f8fef186e00220bdc397075240a20bac32301a105ce097804e82e30784032415789a608940504119937202f445c40e78a860302059cffb170e188405b8b3d0166370c073811905fa0efc021411782ae044c3b740d18a86034204cc5f90cb9017e04c805e8043008408b408f811e1dda007c4f1001d05be19681f282d3138c0b4416d8002452a0b5c0010b61058e0009062822b000469140ab815604520b0c4d71ecd0166278805881470004051415f800244a20adc0ad0d310566313872082a7188c7a740c189c603020a8c63b0422438a0a4c761143503c60008f8081d30de420e80f11e8a03a20a3c0df05a21e320a1c4b901a904f60dc80d4827312dc06a4137897211f2080c101137504d632b85df038904c609c80d4825b000451c412b821e035600a80d480ef01dc7fb4125866e31fa071c001141500de01b80a902ee038a090c5f90b2638fa08dc28521521b7a009c013054a1b8c03b4085804e021208bc66d011219d208ac2b919f9044600080151db104366a98a128217184419c8ca280f70a5c03d410780023b62081c0012261040645f80bd14ad03e600082e881eb000414c8b1081df)) (q (ReplayFast.packedGroup 6 0x40c1b6816b01c6105488580ba8053001c153802b00820ccc06a80290076041a014c4b5005101062c580e28077000451c8001217e0a9c0b58df3000e17e40718611006e1ffc7cd402b854e03540dc84ed00560c6c324832d0076041c153816b000228e4308800712ba164c85f85f9028614e427b85d5006f135c013402b806e00ac06a8007054e3f0402084ed037205540c14041804e034c08380cf016a05ac31184ed037205bc2fc842509ae0be43978169020620140898256806f0a9c06a8001000e17e4062816b0eb642fc071802b097200a4083802709ae0bfc3d88d4d017500960dc84ed1226016c067847d028240840c9841d035500763118e3f029613d2007c01501e9000e0018c72801b035418080d9001e0004332817b13ae22b4006800f060203640bd8aa1004e003407b800f060203641bc817b00863e3468d84ef096e08942108627051a038c2bc8b3c801f03dc1718024801b003401b800f06f2404c2778223077a17b4217801d10a2010403a80fd014901067fb803f845e1d3a00ec4ef065a01c40aa8186801f0de400680370196037400e800f01d6007c01f8075014a0f2416081131ef100fe00684ef06f200dc809801d01ba032c1fe829301bd007606e8379202613bc196801d007e3fdc117811702f900fe196807502ee05f40524037801a0cb41bc8feb0d8a00fc20e8eed0fce032c063803702f900361bc800d096600fc01286f10462166c1958811106a10bc02581d6801b0004027859700660354332880b1f1a0004456804f0b2e166c3298581004e189c1bc84ef096e0c0406b80d9044a08c4310800d08420c0c17e82f9008211bc76e84cb028a401419b8f29142a2fe46288a8d0a8a185a027c665004e189c1bc84ef008a3e3440580d5096e0c0406b82bd044a20d42108105076e1324237802b01b200343108302809703842778f99004220d403b4045805e001a020c80b188230e461e8be71f7e010201ec015020500c600a80f8805b01bc06a402981a63b42002c2970009009e00a815e804b03a401f4023812a001a010c22f054638b40be4007802a010a002c72701a9000e06a805b0342001c0018021000a085c06a80071026043c02b86850632043c0ed86430c02010c05d802305e641340b540238002009a010c60101c6000c0108c990b6a3292010c02302ba000c0038dad190e00140958c670c86180406a821702ca076c02180e301e202ec017841700520084081901900ea32f2011c0250006001c64380051ade204c09580230cfe19cc2ff8601042e00f467e8d1f014e34540798cfa804b000c0038dad190e00146b78813025600b40188ce70bfe1804000804b008a025401280c90342046416782eb1b6e280a018c007197a008c3408fa902ba19dc010808f1b460f4c63a8da8805b001c67380d5005a00c4022804b8bfe18040834045808a17fc0008601020204340018007000a35bc63380bf0596085c21181db03762cf2022c5ff214a2eda018c02d0006001c6d6800518ce190c2ff85f50c020594050819d01e2038c10b841703b6040c05d8075203202e2016c0030c861804016816502f500b6300800101fd0096247843c800b00940008ed3000a001c327864b04be000c06a86430c02010c4ae8027812a05940174005804a00040138004805317fc05085f50c02038c05c8042800b3b4c00385db0c960a0c00240278c963b4c2ed82830065009600081c90401008e0958056800b198c6da8d69047a366a001c3ad0006027c06a40038046000c32180b1000e19341cd83ad083a042429c8025004e00b40028db11bca09b40038db10126056c2088e00800b001c0148da31baa375c049826d081e11a4002402d800e367c01880930d2900a600380291b5e378c049826d081e056a014c0070052014c33f871302f2369413680451bd100a60038093010a369403c8469087a339a013c007190e323c6458c9d1922328413684690096103c0bc843d1f22049c638808d00f231b2001c5d7004617fc2ee800307460eb41cd847f004e323c6458c9d1942329402a865f099a00b2013c0b1074600941cd83ad0052406c04280530cfe1c4c018806304f601140138dd880530e6c2ee85d7075a11fc05883a3004a0634014809300d500a60038db1019a202a001c0b1000e193c325800304ce097c1f8901b031a175c01180b1000e0e6c027802900fa024c0438db480533ddc0fe8ed280070f4c32180230162001c32685df0c9e17643258029026a0a041d1839b075a00940018c8703160172001c5dd0bae11fc00385ff0006368c6d28daf1b6236d42088469092a1062001c09300a619fc34087131f5200c4031826d008a3594049806d19a6000c80d818d03a10116209815a8053176c011864b0052087480d83e707a602c41cd83ad008a1dbc0038ee91b0a36d46b48dd119ae09dc0cd4045804a176c32582831dd2021c044826f008902266478c9118fa06fc6404045810a014c33f8fb90e2600c40228de51aee104c0a34045808a10440994087800e368c6d28d57037e35ba042c0070126022465e407d81620e8c1cd83ad004a01ae029867f0e2604dc031cde91bf6376c0bc8e00805308d401180b1000e0e8c1cd83ad004a013c01481371b69013e09b8ca48053024c029867f0e2600c40148d5f1ac2358c0bc8d64806336e46dd8dc502f2) (q (ReplayFast.packedGroup 6 0x12c0468055000e0784000802f0066001401e85910146188c2fc88f50432003400980d4801b001c002803d0b22028c31185f900660bf43a080010012003c2f8802714d2140400e8f352139002e036800b082e042a005c02f011a00cc025805b00da16440008009001e13fc2fc86230a4201dc0d381530c1e175413d8067060611741f0840d01023fc409f800b18b20da402f84bf052a053c2138159001a0a2c19e401d800e17e40008009001e00bc051815900dd00660168000802f034c02c81b9096a22ac0c9819702760e9429e40138bf20be437584b51f6a03b405a836700520ad2006c1e10b26188c2fc82fb05f2048408d801d1dd603ec37583b7004a150415a822102ce05fa002c00d00030b9c02d800100a6001403f85fd0066004c17e8017000e07ac04840178222109401340058002000c02d82a7020e004c02d82a7000a021c2fe810b00a6028c01b8611012e3e6a009c10b0b16001a008c0010032008c008822d0b32001c019832b0026326c13181db007200841199003003e1b8c05480270122189c387805500fa026450440138032005c0118011002608b403d8df504b2063c152828f033242cc34681308033005c0118011002608b4871863b031e32240cc820f015604c200bcd8b0021004e1168599032a17bc1288151002e0f2400940118002009408580110012001c2a280791ff617e401180330656005402a807d005e020c17e82f908b23b7400c8041004d0046000802b0146001c011807d052e009419580110a123a7a015c0010216001c012854500f23fec2fc802300660cac11d82f505f60bf417c830908b219ec76e86eb090e028c2d0857318de086400a8055005e044400c80bd056a078c0ef802b066e071c0a282731a32287c045807700a2011c2dd402b8f360242008c10b0022014a014c5d103f500662e882890b8e0a2c039803a802318440c440098012003401480b50022102c1b3800701220054042803f003200d40194011802a00240428007012200a405a800d095210ac008803f06ce055c02780e312b202440038085007e188417d867b005643842d3804901a200c2008c007012200a405a8009007e00640088032807f188c2e68049008605c40184029801212a421587070da6001c1b38033004e189c00a8cdb012200665cb80e2800b013401180848007000c02e80db0e1d000e00a806103b6001c0488543000a000c0148023014a015c2c985f9065a02140fa817d028a009c3138019060602640fd865108de01141b38089058a3fbc03a4019803200fa030c1c300bb024400280030052001c02b805505ce05d2001c005000500a604d8026800b0014014405b802a0152027c045009e27340f0809880af012c011c1550045010631380950a4e109c0074023804604f4196802309da06140118041052e00a2020c023062e0954341802980520152011c0270216000c0518155000e026c02d80250b42008c02b83bb011e1cc463780710ee60024284872f04962bdc67a816103b602d4159905b00a9008e01285a1000e15142fc832d09fa3fcc020805d001201ac212802304323d54823812500d1008e27e81c71e0a0cdc144829d0fb2184401140419fe6188c213860f00821ec43b886cf144a15ca02dc1550dc617bc35e40038cd2000a015c06300b600ac03083230002019414580688137135426c8056813317e405c407b865201ea047c3bb0a02052201ac03501a901ce2b987630e49010602084ff011d00ce1e2800d04b900ae03081e100c5005e76f801680270cac010807307da007c01980a90025008e011802a8053008c014409780461ffa04ac0231159024e011812c8123008c59e408f804603ba026c02300990236011811c8113008c0d2401b8046006a043c023217d0216011901880ff008c6d9407d8046370a03cc023015901de01187da80eb008c5fa407180462f7a037c023154101b60118b2a80d7008c5ac406980462922031c02312d5018601189e080bb008c5b0405b80462e2a02bc02316ed015601189d680a7008c51c404f8046265a025c02312b9012601189b2808b008c61540438046314a020c023171d00ee0118a8c8063008c50a402f80462382012cb430047001c00080d5005e025425c91010002009404a802f01aa06e425c805b1226453c7d580cf022200c401e829b004603d2019c4ef10a100c603a859b083a024477d87c30e020f42012c0e5005e00cc01885f70146035431181b900de0444012803d00fe0db427183c10aaa0be42e7872f128205a2012c0d5037212e40598649004900ce2c5810a8063005418d8cdb1fda181401780310c3e0354245802480630004019802f0076336c6b38fed16f218dc18d87910062165c06a841d06a60aec01384b9037214dc8018425048900c63af803b00620004175809c8077005466d802d005d00c608a8fd0804700040188f2b004500c60008a810062076c01d8889016a00542318007014600f408380e30176010467285a719aa16441b680692216026c1358061015e01242018162806300ec44480b5002a02dc79580270062010601e810701761094073403b8002008c0dc804480572a245428ff3149100a615380d500520b94083402981aa12e4015802901aa06e401d81551dc100ee15380d502d6038c003810306da00ec5ec84f7015e02ea01dc007054e) (ReplayFast.packedGroup 2 0x3002200040038005007a164400e8026800300040018009002e0352004c0010012003c051806d000a00f426f8003002201bc00385910bf2005402680128007001c002803d0b22028c0008009001e17e4005800300de006c006806d09be004e1048092801b0064005c015000e028c002803d0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32647 : (runProg 6 (evenMask 217) (s32647,get4 s32647 0) p32647).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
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
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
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
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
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
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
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
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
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
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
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
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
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
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5911 := (m.poolC false [23] [57, 60] 1 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h64 h79 h84 h96 h100 h109 h116 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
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
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u100 (R u84 Z2702 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2708 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2711 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2712 84) 100) 116)
  have u119 := (R (R (R (R (R Z2876 u87 87) u103 103) u115 115) u120 120) u127 127)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s32647 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4777,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z969 u67 67) u87 87) u115 115),(R Z5402 u127 127),(R (R (R Z969 u67 67) u87 87) u115 115),(R (R (R Z969 u67 67) u87 87) u115 115)⟩,⟨(R u7 Z1981 7),(R (R Z5821 u109 109) u124 124),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6706 u119 119),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4889 u114 114) u115 115),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z1205 u20 20),(R (R Z5502 u115 115) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2237,Z5978,Z2237,Z2237⟩,⟨Z3352,(R Z7394 u119 119),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z525 79),(R Z5020 u127 127),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1461,(R (R (R Z5615 u32 32) u96 96) u124 124),Z1461,Z1461⟩,⟨Z2413,Z6208,Z2413,Z2413⟩,Z3595⟩,⟨⟨Z700,Z5281,Z700,Z700⟩,⟨(R Z1763 u114 114),(R (R Z5744 u115 115) u120 120),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2772,Z6438,Z2772,Z2772⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4802,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1044,(R Z5426 u115 115),Z1044,Z1044⟩,⟨Z2083,(R (R Z5841 u114 114) u124 124),Z2083,Z2083⟩,⟨Z3124,Z6852,Z3124,Z3124⟩⟩,⟨⟨(R u1 Z392 1),Z4933,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1277 121),(R (R (R Z5519 u32 32) u96 96) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2264 u36 36),Z6018,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3413,(R Z7659 u119 119),Z3413,Z3413⟩⟩,⟨⟨(R u28 Z556 28),(R (R Z5050 u115 115) u127 127),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u62 Z1510 62),(R (R (R (R Z5631 u32 32) u96 96) u109 109) u127 127),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2478 u64 64),Z6276,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3672⟩,⟨⟨Z758,(R (R Z5301 u114 114) u124 124),Z758,Z758⟩,⟨(R u116 (R u100 Z1854 100) 116),(R (R Z5763 u109 109) u115 115),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨Z2827,Z6500,Z2827,Z2827⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4834 u32 32) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1079,(R Z5458 u114 114),Z1079,Z1079⟩,⟨Z2147,(R (R (R Z5862 u114 114) u124 124) u127 127),Z2147,Z2147⟩,⟨(R u126 Z3199 126),(R Z7033 u119 119),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z461,(R Z4965 u127 127),Z461,Z461⟩,⟨(R Z1338 u92 92),(R (R Z5565 u109 109) u127 127),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2306,Z6065,Z2306,Z2306⟩,⟨Z3471,Z7788,Z3471,Z3471⟩⟩,⟨⟨(R Z597 u92 92),(R Z5230 u115 115),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R (R Z1578 u15 15) u32 32),(R (R (R Z5647 u32 32) u96 96) u120 120),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2507,Z6324,Z2507,Z2507⟩,Z3733⟩,⟨⟨(R u1 Z817 1),(R Z5332 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1893,(R (R Z5782 u115 115) u127 127),Z1893,Z1893⟩,⟨(R u57 Z2938 57),Z6580,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R Z4263 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4869,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1125,(R Z5480 u127 127),Z1125,Z1125⟩,⟨Z2188,Z5902,Z2188,Z2188⟩,⟨(R Z3232 u64 64),Z7198,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z486,(R (R (R Z4989 u32 32) u96 96) u124 124),Z486,Z486⟩,⟨(R Z1390 u92 92),(R (R Z5599 u32 32) u96 96),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u62 Z2364 62),Z6116,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3546⟩,⟨⟨Z654,Z5258,Z654,Z654⟩,⟨(R u65 Z1703 65),(R Z5723 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2634 u52 52),Z6374,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3778⟩,⟨⟨Z882,(R Z5371 u124 124),Z882,Z882⟩,⟨Z1948,(R Z5801 u127 127),Z1948,Z1948⟩,⟨(R u121 Z2954 121),Z6636,(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4782 u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z1002 84),(R Z5408 u115 115),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1990 7),(R (R (R Z5826 u109 109) u114 114) u124 124),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3021 57),Z6726,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4895 u115 115) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1235,(R (R Z5506 u120 120) u124 124),Z1235,Z1235⟩,⟨Z2241,Z5988,Z2241,Z2241⟩,⟨Z3372,(R Z7460 u119 119),Z3372,Z3372⟩⟩,⟨⟨Z535,(R (R Z5031 u109 109) u115 115),Z535,Z535⟩,⟨Z1471,(R (R (R Z5619 u32 32) u96 96) u114 114),Z1471,Z1471⟩,⟨(R Z2425 u15 15),Z6224,(R Z2425 u15 15),(R Z2425 u15 15)⟩,Z3611⟩,⟨⟨Z704,(R Z5288 u109 109),Z704,Z704⟩,⟨(R Z1790 u36 36),(R Z5748 u124 124),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u62 Z2781 62),Z6452,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3839⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4811 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1054,(R (R Z5433 u32 32) u96 96),Z1054,Z1054⟩,⟨(R u57 Z2102 57),(R Z5848 u124 124),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6858,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4939 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1290 28),(R Z5537 u115 115),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u100 Z2270 100),Z6036,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3427,Z7702,Z3427,Z3427⟩⟩,⟨⟨Z561,(R (R Z5056 u124 124) u127 127),Z561,Z561⟩,⟨(R u126 Z1533 126),(R (R (R Z5635 u32 32) u96 96) u120 120),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2488,Z6294,Z2488,Z2488⟩,Z3696⟩,⟨⟨Z776,(R (R Z5306 u115 115) u127 127),Z776,Z776⟩,⟨(R u100 Z1859 100),(R (R Z5767 u109 109) u127 127),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2833,Z6510,Z2833,Z2833⟩,Z3878⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4851 u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1084,(R Z5462 u124 124),Z1084,Z1084⟩,⟨Z2157,(R (R (R Z5867 u115 115) u120 120) u127 127),Z2157,Z2157⟩,⟨(R u126 Z3203 126),Z7064,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z472,Z4975,Z472,Z472⟩,⟨(R u28 Z1342 28),(R (R Z5576 u114 114) u127 127),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2316,Z6070,Z2316,Z2316⟩,⟨Z3489,(R Z7795 u119 119),Z3489,Z3489⟩⟩,⟨⟨Z609,(R Z5234 u127 127),Z609,Z609⟩,⟨(R u1 Z1663 1),(R (R (R (R Z5651 u32 32) u96 96) u120 120) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2550 121),Z6334,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3739⟩,⟨⟨(R u65 Z840 65),(R (R Z5343 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1903,(R (R Z5787 u120 120) u127 127),Z1903,Z1903⟩,⟨(R u57 Z2942 57),Z6589,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R Z4371 u32 32) u96 96)⟩⟩,⟨⟨⟨Z268,(R Z4875 u127 127),Z268,Z268⟩,⟨(R u7 Z1132 7),(R Z5484 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2194,Z5918,Z2194,Z2194⟩,⟨(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127),Z7261,(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127),(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z490,Z5005,Z490,Z490⟩,⟨(R u28 Z1397 28),(R (R (R Z5603 u32 32) u96 96) u115 115),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u126 Z2386 126),Z6128,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3560⟩,⟨⟨Z663,Z5264,Z663,Z663⟩,⟨Z1718,(R (R Z5727 u109 109) u115 115),Z1718,Z1718⟩,⟨Z2729,(R Z6398 u119 119),Z2729,Z2729⟩,Z3786⟩,⟨⟨(R u84 Z892 84),(R Z5379 u120 120),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1953,(R (R Z5806 u114 114) u127 127),Z1953,Z1953⟩,⟨(R u121 Z2959 121),(R Z6650 u119 119),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4738 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4792,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5413 u124 124),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u7 Z1996 7),(R (R (R Z5831 u109 109) u115 115) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3031 57),Z6749,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4901 u120 120) u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1254 57),(R (R Z5511 u32 32) u96 96),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2246,Z6002,Z2246,Z2246⟩,⟨Z3378,Z7535,Z3378,Z3378⟩⟩,⟨⟨Z547,(R Z5036 u114 114),Z547,Z547⟩,⟨Z1495,(R (R (R Z5623 u32 32) u96 96) u124 124),Z1495,Z1495⟩,⟨Z2454,Z6244,Z2454,Z2454⟩,Z3635⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R Z5292 u114 114),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R u100 Z1845 100),Z5754,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u62 Z2789 62),Z6472,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4824 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1070 u69 69) u87 87),(R (R (R Z5437 u32 32) u96 96) u114 114),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u121 Z2123 121),(R (R (R Z5854 u114 114) u115 115) u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u62 Z3182 62),Z6911,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4950 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1302 28),(R Z5541 u127 127),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u100 Z2277 100),Z6043,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3445,(R Z7775 u119 119),Z3445,Z3445⟩⟩,⟨⟨(R u28 Z565 28),(R Z5206 u124 124),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u126 Z1545 126),(R (R (R Z5639 u32 32) u96 96) u114 114),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2498,Z6306,Z2498,Z2498⟩,Z3712⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z5311 u120 120) u127 127),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u116 (R u100 Z1863 100) 116),(R Z5772 u124 124),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨Z2840,Z6522,Z2840,Z2840⟩,Z3882⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4859,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1103,(R Z5467 u114 114),Z1103,Z1103⟩,⟨Z2162,(R (R Z5871 u124 124) u127 127),Z2162,Z2162⟩,⟨(R u126 Z3207 126),(R Z7144 u119 119),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z478,(R (R Z4981 u32 32) u96 96),Z478,Z478⟩,⟨(R u28 Z1347 28),(R (R Z5580 u115 115) u127 127),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2321,Z6086,Z2321,Z2321⟩,Z3505⟩,⟨⟨(R Z623 u15 15),(R (R (R Z5239 u32 32) u96 96) u109 109),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u1 Z1678 1),(R Z5711 u114 114),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2570,Z6350,Z2570,Z2570⟩,Z3756⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5347 u32 32) u96 96) u115 115),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u109 109),(R Z5792 u109 109),(R (R (R Z1923 u69 69) u103 103) u109 109),(R (R (R Z1923 u69 69) u103 103) u109 109)⟩,⟨(R u57 Z2946 57),(R Z6598 u119 119),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4429 u32 32) u96 96)⟩⟩,⟨⟨⟨Z291,(R (R Z4880 u109 109) u120 120),Z291,Z291⟩,⟨(R u7 Z1141 7),(R Z5492 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2206,Z5958,Z2206,Z2206⟩,⟨Z3321,Z7267,Z3321,Z3321⟩⟩,⟨⟨Z503,(R Z5010 u124 124),Z503,Z503⟩,⟨(R (R u28 (R Z1415 u20 20) 28) u32 32),(R (R (R Z5607 u32 32) u96 96) u127 127),(R (R u28 (R Z1415 u20 20) 28) u32 32),(R (R u28 (R Z1415 u20 20) 28) u32 32)⟩,⟨(R u126 Z2393 126),Z6176,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3570⟩,⟨⟨Z677,Z5270,Z677,Z677⟩,⟨(R Z1735 u36 36),(R Z5732 u114 114),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2740,Z6408,Z2740,Z2740⟩,Z3803⟩,⟨⟨(R u84 Z904 84),(R Z5387 u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1963,(R Z5811 u120 120),Z1963,Z1963⟩,⟨(R u121 Z2963 121),Z6664,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4747⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4796 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,Z5420,Z1023,Z1023⟩,⟨(R Z2052 u36 36),(R (R (R Z5835 u109 109) u120 120) u124 124),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z3060 121),Z6770,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4924 u32 32) u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1270 121),(R (R (R Z5515 u32 32) u96 96) u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2254,Z6010,Z2254,Z2254⟩,⟨Z3386,Z7601,Z3386,Z3386⟩⟩,⟨⟨(R u28 Z552 28),(R (R Z5044 u114 114) u120 120),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1499,(R (R (R (R Z5627 u32 32) u96 96) u109 109) u115 115),Z1499,Z1499⟩,⟨Z2463,Z6260,Z2463,Z2463⟩,Z3649⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R Z5297 u127 127),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R u100 Z1849 100),(R Z5759 u124 124),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u126 Z2807 126),Z6484,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4830 u32 32) u96 96) u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1075 u69 69) u87 87),(R (R (R Z5441 u32 32) u96 96) u124 124),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨Z2137,(R (R Z5858 u114 114) u124 124),Z2137,Z2137⟩,⟨(R (R u62 Z3194 62) u64 64),Z7005,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨Z453,(R Z4960 u114 114),Z453,Z453⟩,⟨Z1322,(R Z5558 u127 127),Z1322,Z1322⟩,⟨(R u100 Z2286 100),Z6052,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3456,(R Z7781 u119 119),Z3456,Z3456⟩⟩,⟨⟨(R Z593 u92 92),Z5218,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1566,(R (R (R Z5643 u32 32) u96 96) u115 115),Z1566,Z1566⟩,⟨Z2503,Z6316,Z2503,Z2503⟩,Z3719⟩,⟨⟨Z797,(R Z5321 u114 114),Z797,Z797⟩,⟨Z1876,(R (R Z5778 u114 114) u127 127),Z1876,Z1876⟩,⟨(R (R Z2900 u52 52) u64 64),Z6570,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩,Z3886⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4864,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1114,(R Z5472 u127 127),Z1114,Z1114⟩,⟨Z2183,Z5886,Z2183,Z2183⟩,⟨Z3228,(R Z7169 u119 119),Z3228,Z3228⟩⟩,⟨⟨Z482,(R (R (R Z4985 u32 32) u96 96) u114 114),Z482,Z482⟩,⟨Z1360,(R (R Z5584 u120 120) u124 124),Z1360,Z1360⟩,⟨(R u62 Z2356 62),(R Z6100 u119 119),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3524⟩,⟨⟨(R u79 Z637 79),(R (R Z5243 u32 32) u96 96),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u65 Z1695 65),(R Z5715 u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2584 u52 52),Z6360,(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3763⟩,⟨⟨Z859,(R (R (R Z5351 u32 32) u96 96) u127 127),Z859,Z859⟩,⟨Z1931,(R Z5796 u114 114),Z1931,Z1931⟩,⟨(R u121 Z2950 121),Z6618,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4453 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z4884 u115 115),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u7 Z1148 7),(R (R Z5497 u114 114) u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2219,Z5970,Z2219,Z2219⟩,⟨Z3326,Z7323,Z3326,Z3326⟩⟩,⟨⟨(R Z518 u15 15),(R Z5016 u115 115),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1450,(R (R (R Z5611 u32 32) u96 96) u114 114),Z1450,Z1450⟩,⟨Z2402,Z6188,Z2402,Z2402⟩,Z3589⟩,⟨⟨Z689,(R Z5275 u124 124),Z689,Z689⟩,⟨(R u100 Z1749 100),(R Z5739 u114 114),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2766 u119 119),Z6424,(R Z2766 u119 119),(R Z2766 u119 119)⟩,Z3826⟩,⟨⟨(R Z938 u20 20),(R (R Z5396 u109 109) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1973,(R (R Z5816 u124 124) u127 127),Z1973,Z1973⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6688 u119 119),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4771 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4778 u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z997 84),(R (R Z5403 u114 114) u115 115),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1984 7),(R (R Z5822 u109 109) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3018,(R Z6708 u119 119),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4891 u114 114) u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1206 u32 32),(R Z5503 u120 120),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2238,Z5980,Z2238,Z2238⟩,⟨Z3353,Z7456,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z526 79),Z5025,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1464,(R (R (R Z5616 u32 32) u96 96) u127 127),Z1464,Z1464⟩,⟨Z2415,Z6212,Z2415,Z2415⟩,Z3596⟩,⟨⟨Z701,(R Z5283 u124 124),Z701,Z701⟩,⟨Z1765,(R (R Z5745 u115 115) u124 124),Z1765,Z1765⟩,⟨(R u62 Z2774 62),Z6440,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4807 u114 114),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1046,Z5427,Z1046,Z1046⟩,⟨(R u57 Z2086 57),(R (R Z5842 u114 114) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6853,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4934 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),(R (R (R Z5520 u32 32) u96 96) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2267 u36 36),Z6020,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3422,Z7682,Z3422,Z3422⟩⟩,⟨⟨Z557,(R Z5052 u124 124),Z557,Z557⟩,⟨(R u62 Z1518 62),(R (R (R Z5632 u32 32) u96 96) u114 114),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R Z2480 u64 64),Z6280,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3675⟩,⟨⟨Z769,(R (R Z5302 u114 114) u127 127),Z769,Z769⟩,⟨(R u116 (R u100 Z1856 100) 116),(R Z5764 u109 109),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨Z2828,Z6502,Z2828,Z2828⟩,Z3875⟩⟩,⟨⟨⟨Z87,(R (R (R Z4835 u32 32) u96 96) u120 120),Z87,Z87⟩,⟨Z1080,(R Z5459 u115 115),Z1080,Z1080⟩,⟨Z2149,(R (R Z5864 u115 115) u124 124),Z2149,Z2149⟩,⟨(R u126 Z3200 126),Z7038,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z467,(R (R Z4966 u32 32) u96 96),Z467,Z467⟩,⟨Z1339,(R Z5571 u127 127),Z1339,Z1339⟩,⟨Z2308,Z6066,Z2308,Z2308⟩,⟨Z3472,(R Z7790 u119 119),Z3472,Z3472⟩⟩,⟨⟨(R Z598 u92 92),Z5231,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u79 Z1591 79),(R (R (R Z5648 u32 32) u96 96) u124 124),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u57 Z2509 57),Z6326,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3735⟩,⟨⟨(R u1 Z823 1),(R Z5338 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1894,(R Z5784 u124 124),Z1894,Z1894⟩,⟨(R u57 Z2939 57),Z6584,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4317 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4870 u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1126,(R Z5481 u109 109),Z1126,Z1126⟩,⟨Z2189,Z5906,Z2189,Z2189⟩,⟨(R Z3233 u64 64),Z7199,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z487,(R (R (R Z4990 u32 32) u96 96) u127 127),Z487,Z487⟩,⟨(R Z1391 u92 92),(R (R (R Z5600 u32 32) u96 96) u109 109),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u62 Z2365 62),Z6120,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3547⟩,⟨⟨Z655,Z5259,Z655,Z655⟩,⟨(R u65 Z1704 65),(R Z5724 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2635 u52 52),Z6386,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3780⟩,⟨⟨Z884,Z5373,Z884,Z884⟩,⟨Z1949,(R (R Z5802 u114 114) u115 115),Z1949,Z1949⟩,⟨(R u121 Z2955 121),Z6638,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4681 u114 114) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4783 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5409 u115 115) u120 120),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u7 Z1992 7),(R (R (R Z5827 u109 109) u114 114) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3022 57),Z6731,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4896 u115 115) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1239 57),(R (R Z5507 u120 120) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2242,Z5994,Z2242,Z2242⟩,⟨Z3373,(R Z7487 u119 119),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z538 79),(R (R Z5033 u109 109) u120 120),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1472,(R (R (R Z5620 u32 32) u96 96) u115 115),Z1472,Z1472⟩,⟨(R Z2427 u15 15),(R Z6232 u119 119),(R Z2427 u15 15),(R Z2427 u15 15)⟩,Z3613⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R (R Z5289 u109 109) u120 120),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1791,(R (R Z5750 u120 120) u124 124),Z1791,Z1791⟩,⟨(R u62 Z2783 62),Z6460,(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3840⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4812 u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1056,(R (R Z5434 u32 32) u96 96),Z1056,Z1056⟩,⟨(R u121 Z2112 121),(R (R Z5850 u120 120) u124 124),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6869,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4944 u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 Z1291 28),Z5538,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2272,Z6040,Z2272,Z2272⟩,⟨Z3428,Z7769,Z3428,Z3428⟩⟩,⟨⟨(R u28 Z562 28),Z5193,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u126 Z1535 126),(R (R (R Z5636 u32 32) u96 96) u124 124),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2491,Z6296,Z2491,Z2491⟩,Z3707⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z5307 u120 120),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u116 (R u100 Z1860 100) 116),(R Z5768 u114 114),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨Z2836,Z6512,Z2836,Z2836⟩,Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4853 u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1087,(R Z5463 u127 127),Z1087,Z1087⟩,⟨Z2159,(R (R (R Z5868 u115 115) u124 124) u127 127),Z2159,Z2159⟩,⟨(R u126 Z3204 126),Z7073,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z473,(R Z4976 u120 120),Z473,Z473⟩,⟨(R u28 Z1343 28),(R Z5577 u115 115),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2318,Z6071,Z2318,Z2318⟩,⟨Z3498,Z7837,Z3498,Z3498⟩⟩,⟨⟨Z618,(R (R Z5236 u32 32) u96 96),Z618,Z618⟩,⟨(R u1 Z1666 1),(R (R (R (R Z5652 u32 32) u96 96) u124 124) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2551 121),Z6336,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3741⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5344 u32 32) u96 96) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R Z5788 u124 124) u127 127),(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R (R Z1919 u69 69) u103 103) u109 109)⟩,⟨(R u57 Z2943 57),Z6590,(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z4405⟩⟩,⟨⟨⟨Z269,(R Z4876 u109 109),Z269,Z269⟩,⟨(R u7 Z1135 7),(R (R Z5486 u109 109) u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2196,Z5942,Z2196,Z2196⟩,⟨Z3318,Z7262,Z3318,Z3318⟩⟩,⟨⟨Z491,(R Z5006 u114 114),Z491,Z491⟩,⟨(R u28 Z1398 28),(R (R Z5604 u32 32) u96 96),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u126 Z2388 126),Z6136,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3566⟩,⟨⟨Z666,(R Z5266 u124 124),Z666,Z666⟩,⟨Z1720,(R (R Z5729 u109 109) u120 120),Z1720,Z1720⟩,⟨Z2731,(R Z6400 u119 119),Z2731,Z2731⟩,Z3787⟩,⟨⟨Z895,(R Z5380 u124 124),Z895,Z895⟩,⟨Z1954,(R (R Z5808 u115 115) u120 120),Z1954,Z1954⟩,⟨(R u121 Z2960 121),(R Z6652 u119 119),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4793 u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5415 u120 120) u124 124),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u7 Z1997 7),(R (R Z5832 u109 109) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3032 57),Z6755,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4902 u120 120) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1256,(R (R Z5512 u32 32) u96 96),Z1256,Z1256⟩,⟨Z2248,Z6004,Z2248,Z2248⟩,⟨Z3382,(R Z7538 u119 119),Z3382,Z3382⟩⟩,⟨⟨Z548,(R Z5037 u115 115),Z548,Z548⟩,⟨Z1496,(R (R (R Z5624 u32 32) u96 96) u127 127),Z1496,Z1496⟩,⟨Z2458,Z6248,Z2458,Z2458⟩,Z3642⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z5294,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R u100 Z1846 100),(R Z5755 u114 114),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u62 Z2790 62),Z6476,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4827 u32 32) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1072 u69 69) u87 87),(R (R (R Z5438 u32 32) u96 96) u115 115),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R u121 Z2125 121),(R (R (R Z5855 u114 114) u115 115) u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u62 Z3191 62),Z6912,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z436,(R (R Z4953 u32 32) u96 96),Z436,Z436⟩,⟨Z1305,(R Z5543 u109 109),Z1305,Z1305⟩,⟨(R u100 Z2279 100),Z6044,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3446,Z7777,Z3446,Z3446⟩⟩,⟨⟨(R u28 Z566 28),(R (R Z5209 u32 32) u96 96),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u126 Z1546 126),(R (R (R (R Z5640 u32 32) u96 96) u114 114) u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2499,Z6308,Z2499,Z2499⟩,Z3713⟩,⟨⟨(R u79 Z785 79),(R (R Z5312 u124 124) u127 127),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u116 (R u100 Z1864 100) 116),(R Z5773 u127 127),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨Z2842,Z6524,Z2842,Z2842⟩,Z3883⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4861,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1105,(R Z5468 u115 115),Z1105,Z1105⟩,⟨Z2166,(R (R (R Z5872 u120 120) u124 124) u127 127),Z2166,Z2166⟩,⟨(R u126 Z3208 126),Z7159,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z479,(R (R Z4982 u32 32) u96 96),Z479,Z479⟩,⟨(R u28 Z1349 28),(R Z5581 u120 120),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2348,Z6090,Z2348,Z2348⟩,Z3517⟩,⟨⟨(R Z625 u15 15),(R (R Z5240 u32 32) u96 96),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u65 Z1689 65),(R Z5712 u115 115),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2579,Z6352,Z2579,Z2579⟩,Z3759⟩,⟨⟨(R u65 Z853 65),(R (R Z5348 u32 32) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1924,(R (R Z5793 u109 109) u120 120),Z1924,Z1924⟩,⟨(R u57 Z2947 57),(R Z6600 u119 119),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4431 u32 32) u96 96)⟩⟩,⟨⟨⟨Z292,(R (R Z4881 u109 109) u124 124),Z292,Z292⟩,⟨(R u7 Z1143 7),(R (R Z5494 u114 114) u115 115),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2207,Z5960,Z2207,Z2207⟩,⟨Z3322,Z7278,Z3322,Z3322⟩⟩,⟨⟨(R Z514 u15 15),(R Z5011 u127 127),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R Z5608 u32 32) u96 96),(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R u28 (R Z1419 u20 20) 28) u32 32)⟩,⟨(R u126 Z2394 126),Z6178,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3581⟩,⟨⟨Z678,(R Z5271 u114 114),Z678,Z678⟩,⟨(R u100 Z1739 100),Z5734,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2741,Z6416,Z2741,Z2741⟩,Z3805⟩,⟨⟨Z907,(R Z5388 u124 124),Z907,Z907⟩,⟨Z1965,(R Z5812 u124 124),Z1965,Z1965⟩,⟨(R u121 Z2964 121),(R Z6672 u119 119),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4749 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4797 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1025,Z5422,Z1025,Z1025⟩,⟨(R Z2053 u36 36),(R (R (R Z5836 u109 109) u120 120) u127 127),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R (R (R Z3069 u115 115) u124 124) u127 127),Z6784,(R (R (R Z3069 u115 115) u124 124) u127 127),(R (R (R Z3069 u115 115) u124 124) u127 127)⟩⟩,⟨⟨(R u7 Z344 7),Z4928,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1271 121),(R (R (R Z5516 u32 32) u96 96) u115 115),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2255,Z6012,Z2255,Z2255⟩,⟨Z3388,Z7602,Z3388,Z3388⟩⟩,⟨⟨Z553,(R (R Z5045 u114 114) u124 124),Z553,Z553⟩,⟨Z1500,(R (R (R Z5628 u32 32) u96 96) u109 109),Z1500,Z1500⟩,⟨Z2472,Z6264,Z2472,Z2472⟩,Z3663⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R (R Z5298 u114 114) u115 115),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R u116 (R u100 Z1850 100) 116),(R Z5760 u127 127),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u126 Z2818 126),(R Z6490 u119 119),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4831 u32 32) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1076,(R (R (R Z5442 u32 32) u96 96) u127 127),Z1076,Z1076⟩,⟨Z2138,(R (R Z5859 u114 114) u127 127),Z2138,Z2138⟩,⟨(R u126 Z3195 126),Z7006,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z456,(R Z4961 u115 115),Z456,Z456⟩,⟨Z1331,(R Z5559 u109 109),Z1331,Z1331⟩,⟨(R Z2291 u124 124),Z6056,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3458,Z7783,Z3458,Z3458⟩⟩,⟨⟨Z594,(R Z5219 u120 120),Z594,Z594⟩,⟨Z1568,(R (R (R (R Z5644 u32 32) u96 96) u115 115) u120 120),Z1568,Z1568⟩,⟨Z2504,Z6318,Z2504,Z2504⟩,Z3722⟩,⟨⟨(R (R Z810 u72 72) u96 96),(R Z5325 u124 124),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z1879,(R Z5779 u115 115),Z1879,Z1879⟩,⟨(R Z2902 u64 64),Z6574,(R Z2902 u64 64),(R Z2902 u64 64)⟩,(R (R Z3997 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),(R Z4865 u120 120),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z1119,Z5474,Z1119,Z1119⟩,⟨Z2185,Z5894,Z2185,Z2185⟩,⟨Z3229,Z7179,Z3229,Z3229⟩⟩,⟨⟨Z483,(R (R (R Z4986 u32 32) u96 96) u115 115),Z483,Z483⟩,⟨Z1384,(R (R Z5585 u120 120) u127 127),Z1384,Z1384⟩,⟨(R u62 Z2358 62),Z6104,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3531⟩,⟨⟨(R (R Z650 u69 69) u109 109),(R (R (R Z5244 u32 32) u96 96) u120 120),(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R u65 Z1698 65),(R Z5716 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2585,Z6366,Z2585,Z2585⟩,Z3764⟩,⟨⟨Z864,Z5364,Z864,Z864⟩,⟨Z1934,(R Z5797 u115 115),Z1934,Z1934⟩,⟨(R u121 Z2951 121),(R Z6626 u119 119),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R (R Z4461 u32 32) u96 96) u124 124)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z4886 u120 120),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u7 Z1149 7),(R Z5499 u115 115),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2220,Z5972,Z2220,Z2220⟩,⟨Z3335,Z7366,Z3335,Z3335⟩⟩,⟨⟨(R Z519 u15 15),Z5017,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1455,(R (R (R Z5612 u32 32) u96 96) u115 115),Z1455,Z1455⟩,⟨Z2403,Z6190,Z2403,Z2403⟩,Z3591⟩,⟨⟨Z692,(R Z5276 u127 127),Z692,Z692⟩,⟨(R u100 Z1751 100),(R (R Z5740 u114 114) u120 120),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2767 u119 119),Z6428,(R Z2767 u119 119),(R Z2767 u119 119)⟩,Z3827⟩,⟨⟨(R Z940 u20 20),(R Z5398 u115 115),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1974,(R (R Z5817 u109 109) u114 114),Z1974,Z1974⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6698 u119 119),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4780,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z999 84),(R (R Z5406 u114 114) u124 124),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1986 7),(R (R (R Z5823 u109 109) u114 114) u115 115),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3019 57),Z6723,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4892 u114 114) u124 124),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z5504 u124 124),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2239,Z5984,Z2239,Z2239⟩,⟨Z3355,Z7457,Z3355,Z3355⟩⟩,⟨⟨Z529,(R Z5027 u124 124),Z529,Z529⟩,⟨Z1469,(R (R (R Z5617 u32 32) u96 96) u109 109),Z1469,Z1469⟩,⟨Z2418,Z6216,Z2418,Z2418⟩,Z3609⟩,⟨⟨Z702,(R Z5284 u127 127),Z702,Z702⟩,⟨(R Z1787 u36 36),(R (R Z5746 u115 115) u127 127),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u62 Z2777 62),(R Z6446 u119 119),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4808 u115 115),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1047,(R Z5430 u127 127),Z1047,Z1047⟩,⟨(R u57 Z2089 57),(R (R Z5845 u115 115) u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6855 u119 119),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4935 u124 124),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u121 Z1280 121),(R Z5534 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2268 u36 36),(R Z6026 u119 119),(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨Z3424,(R Z7684 u119 119),Z3424,Z3424⟩⟩,⟨⟨(R u28 Z558 28),(R (R Z5054 u120 120) u124 124),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u62 Z1519 62),(R (R (R Z5633 u32 32) u96 96) u115 115),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2482,Z6284,Z2482,Z2482⟩,Z3677⟩,⟨⟨Z771,(R Z5303 u115 115),Z771,Z771⟩,⟨(R u100 Z1857 100),(R (R Z5765 u109 109) u120 120),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2829,Z6506,Z2829,Z2829⟩,Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4836 u32 32) u96 96) u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1081,Z5460,Z1081,Z1081⟩,⟨Z2151,(R (R Z5865 u115 115) u127 127),Z2151,Z2151⟩,⟨(R u126 Z3201 126),Z7044,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z469,(R Z4973 u114 114),Z469,Z469⟩,⟨(R Z1340 u92 92),(R (R Z5574 u114 114) u120 120),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2310,Z6067,Z2310,Z2310⟩,⟨Z3473,Z7791,Z3473,Z3473⟩⟩,⟨⟨Z599,(R Z5232 u120 120),Z599,Z599⟩,⟨(R (R (R Z1601 u87 87) u96 96) u127 127),(R (R (R Z5649 u32 32) u96 96) u127 127),(R (R (R Z1601 u87 87) u96 96) u127 127),(R (R (R Z1601 u87 87) u96 96) u127 127)⟩,⟨(R u57 Z2512 57),Z6328,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3737⟩,⟨⟨(R u1 Z828 1),(R (R Z5341 u32 32) u96 96),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1895,(R Z5785 u127 127),Z1895,Z1895⟩,⟨(R u57 Z2940 57),Z6586,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4319 u32 32) u96 96)⟩⟩,⟨⟨⟨Z247,(R Z4871 u115 115),Z247,Z247⟩,⟨Z1127,(R (R Z5482 u109 109) u114 114),Z1127,Z1127⟩,⟨Z2190,Z5910,Z2190,Z2190⟩,⟨(R Z3234 u64 64),Z7223,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z488,Z5002,Z488,Z488⟩,⟨(R Z1392 u92 92),(R (R Z5601 u32 32) u96 96),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u62 Z2367 62),Z6124,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3548⟩,⟨⟨Z656,Z5261,Z656,Z656⟩,⟨Z1706,(R Z5725 u109 109),Z1706,Z1706⟩,⟨Z2722,Z6390,Z2722,Z2722⟩,Z3782⟩,⟨⟨(R Z885 u20 20),(R Z5374 u109 109),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1950,(R (R Z5804 u114 114) u120 120),Z1950,Z1950⟩,⟨(R u121 Z2956 121),Z6642,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4683 u114 114) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4786 u32 32) u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5410 u115 115) u124 124),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u7 Z1993 7),(R (R Z5828 u109 109) u115 115),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3029 57),Z6733,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4897 u115 115) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1242 57),(R (R Z5508 u124 124) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2243,Z5996,Z2243,Z2243⟩,⟨Z3375,Z7531,Z3375,Z3375⟩⟩,⟨⟨(R Z543 u67 67),(R (R Z5034 u109 109) u124 124),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1473,(R (R Z5621 u32 32) u96 96),Z1473,Z1473⟩,⟨(R u79 Z2434 79),Z6236,(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3620⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R (R Z5290 u109 109) u124 124),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R u100 Z1793 100),(R (R Z5751 u120 120) u127 127),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u62 Z2786 62),Z6466,(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4813 u32 32) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1058,(R (R (R Z5435 u32 32) u96 96) u109 109),Z1058,Z1058⟩,⟨(R u121 Z2117 121),(R (R Z5851 u120 120) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6892,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4945,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1299 28),(R Z5539 u120 120),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u100 Z2273 100),Z6041,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3441,Z7772,Z3441,Z3441⟩⟩,⟨⟨(R u28 Z563 28),(R (R Z5195 u32 32) u96 96),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u126 Z1536 126),(R (R (R Z5637 u32 32) u96 96) u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2493,Z6300,Z2493,Z2493⟩,Z3708⟩,⟨⟨(R Z780 u15 15),(R Z5308 u124 124),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u116 (R u100 Z1861 100) 116),(R Z5769 u115 115),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨Z2837,Z6514,Z2837,Z2837⟩,Z3880⟩⟩,⟨⟨⟨Z141,(R Z4856 u120 120),Z141,Z141⟩,⟨Z1088,(R Z5465 u109 109),Z1088,Z1088⟩,⟨Z2160,(R (R Z5869 u120 120) u124 124),Z2160,Z2160⟩,⟨(R u126 Z3205 126),Z7141,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z476,(R Z4978 u127 127),Z476,Z476⟩,⟨(R u28 Z1344 28),(R (R Z5578 u115 115) u120 120),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2319,Z6076,Z2319,Z2319⟩,⟨Z3501,(R Z7839 u119 119),Z3501,Z3501⟩⟩,⟨⟨(R Z620 u15 15),(R (R Z5237 u32 32) u96 96),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u1 Z1672 1),(R Z5709 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2556 u114 114) u115 115),Z6340,(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩,Z3750⟩,⟨⟨(R u65 Z845 65),(R (R Z5345 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u109 109),(R (R Z5790 u109 109) u114 114),(R (R (R Z1921 u69 69) u103 103) u109 109),(R (R (R Z1921 u69 69) u103 103) u109 109)⟩,⟨(R u57 Z2944 57),Z6592,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R Z4425 u32 32) u96 96)⟩⟩,⟨⟨⟨Z270,(R (R Z4877 u109 109) u114 114),Z270,Z270⟩,⟨(R u7 Z1137 7),(R (R Z5487 u109 109) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2198,Z5954,Z2198,Z2198⟩,⟨Z3319,(R Z7264 u119 119),Z3319,Z3319⟩⟩,⟨⟨Z492,(R Z5007 u115 115),Z492,Z492⟩,⟨(R u28 Z1404 28),(R (R (R Z5605 u32 32) u96 96) u120 120),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u126 Z2390 126),(R Z6168 u119 119),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3568⟩,⟨⟨Z675,Z5268,Z675,Z675⟩,⟨Z1729,(R (R Z5730 u109 109) u124 124),Z1729,Z1729⟩,⟨Z2735,Z6404,Z2735,Z2735⟩,Z3789⟩,⟨⟨(R u84 Z901 84),(R Z5382 u109 109),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1957,(R (R Z5809 u115 115) u124 124),Z1957,Z1957⟩,⟨(R u121 Z2961 121),Z6656,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4744⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4794 u115 115),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5417 u124 124) u127 127),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z2030,(R (R Z5833 u109 109) u124 124),Z2030,Z2030⟩,⟨(R u57 Z3033 57),Z6760,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4903 u124 124) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1265 121),(R (R (R Z5513 u32 32) u96 96) u109 109),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2249,Z6006,Z2249,Z2249⟩,⟨Z3384,Z7597,Z3384,Z3384⟩⟩,⟨⟨(R u28 Z549 28),(R Z5039 u120 120),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1497,(R (R (R Z5625 u32 32) u96 96) u109 109),Z1497,Z1497⟩,⟨Z2459,Z6250,Z2459,Z2459⟩,Z3644⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R Z5295 u120 120),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R Z5756 u115 115),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u62 Z2792 62),Z6480,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4828 u32 32) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1073 u69 69) u87 87),(R (R Z5439 u32 32) u96 96),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R Z2131 u109 109),(R (R (R Z5856 u114 114) u115 115) u127 127),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u62 Z3192 62),Z6923,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z440,Z4955,Z440,Z440⟩,⟨Z1313,(R Z5549 u124 124),Z1313,Z1313⟩,⟨Z2281,Z6047,Z2281,Z2281⟩,⟨Z3447,Z7778,Z3447,Z3447⟩⟩,⟨⟨Z574,Z5212,Z574,Z574⟩,⟨(R Z1547 u96 96),(R (R (R (R Z5641 u32 32) u96 96) u114 114) u124 124),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨Z2501,Z6313,Z2501,Z2501⟩,Z3715⟩,⟨⟨(R u79 Z788 79),(R (R Z5314 u32 32) u96 96),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u100 Z1866 100),(R (R Z5776 u114 114) u120 120),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2888,(R Z6530 u119 119),Z2888,Z2888⟩,Z3884⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4862 u114 114),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1108,(R Z5470 u120 120),Z1108,Z1108⟩,⟨Z2175,Z5874,Z2175,Z2175⟩,⟨(R u126 Z3209 126),Z7160,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z480,(R (R (R Z4983 u32 32) u96 96) u109 109),Z480,Z480⟩,⟨Z1353,(R Z5582 u124 124),Z1353,Z1353⟩,⟨(R u62 Z2351 62),Z6092,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3519⟩,⟨⟨(R u79 Z628 79),(R (R (R Z5241 u32 32) u96 96) u114 114),(R u79 Z628 79),(R u79 Z628 79)⟩,⟨(R u65 Z1692 65),Z5713,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2581 u52 52),Z6356,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3760⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5349 u32 32) u96 96) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1925,(R (R Z5794 u109 109) u124 124),Z1925,Z1925⟩,⟨(R u57 Z2948 57),Z6602,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4433 u32 32) u96 96)⟩⟩,⟨⟨⟨Z293,(R (R Z4882 u109 109) u127 127),Z293,Z293⟩,⟨(R u7 Z1145 7),(R Z5495 u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2210,Z5964,Z2210,Z2210⟩,⟨Z3323,(R Z7289 u119 119),Z3323,Z3323⟩⟩,⟨⟨(R Z515 u15 15),Z5014,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1447,(R (R (R Z5609 u32 32) u96 96) u109 109),Z1447,Z1447⟩,⟨(R Z2396 u109 109),Z6180,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3582⟩,⟨⟨Z680,Z5273,Z680,Z680⟩,⟨(R u100 Z1740 100),(R Z5735 u120 120),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2743,Z6420,Z2743,Z2743⟩,Z3806⟩,⟨⟨(R Z915 u114 114),(R Z5389 u127 127),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1971,(R (R Z5814 u120 120) u124 124),Z1971,Z1971⟩,⟨Z2965,Z6674,Z2965,Z2965⟩,Z4769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4798 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1027,(R Z5423 u109 109),Z1027,Z1027⟩,⟨(R u100 Z2067 100),(R (R (R Z5837 u109 109) u124 124) u127 127),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u28 Z3081 28),Z6789,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨Z387,(R Z4931 u114 114),Z387,Z387⟩,⟨(R u121 Z1274 121),(R (R Z5517 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2258,Z6014,Z2258,Z2258⟩,⟨Z3390,(R Z7604 u119 119),Z3390,Z3390⟩⟩,⟨⟨(R u28 Z554 28),(R (R Z5046 u114 114) u127 127),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u62 Z1507 62),(R (R (R (R Z5629 u32 32) u96 96) u109 109) u120 120),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R Z2475 u64 64),Z6268,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3666⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R Z5299 u114 114),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R u100 Z1851 100),(R Z5761 u109 109),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R (R Z2821 u114 114) u120 120),(R Z6492 u119 119),(R (R Z2821 u114 114) u120 120),(R (R Z2821 u114 114) u120 120)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4832 u32 32) u96 96) u114 114),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1077,(R Z5456 u109 109),Z1077,Z1077⟩,⟨Z2140,(R (R (R Z5860 u114 114) u120 120) u124 124),Z2140,Z2140⟩,⟨(R u126 Z3197 126),(R Z7008 u119 119),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z459,Z4962,Z459,Z459⟩,⟨(R Z1336 u92 92),(R (R Z5560 u109 109) u114 114),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2297,Z6058,Z2297,Z2297⟩,⟨Z3469,(R Z7786 u119 119),Z3469,Z3469⟩⟩,⟨⟨(R Z595 u92 92),(R (R Z5222 u32 32) u96 96),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R (R Z1574 u15 15) u32 32),(R (R (R (R Z5645 u32 32) u96 96) u115 115) u124 124),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2505,Z6320,Z2505,Z2505⟩,Z3725⟩,⟨⟨Z811,(R (R Z5327 u32 32) u96 96),Z811,Z811⟩,⟨Z1885,(R (R Z5780 u115 115) u120 120),Z1885,Z1885⟩,⟨(R (R Z2904 u52 52) u64 64),Z6576,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩,(R (R Z4201 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4866 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1123,(R Z5475 u114 114),Z1123,Z1123⟩,⟨Z2186,Z5898,Z2186,Z2186⟩,⟨Z3230,Z7184,Z3230,Z3230⟩⟩,⟨⟨Z484,(R (R Z4987 u32 32) u96 96),Z484,Z484⟩,⟨(R Z1388 u92 92),(R (R Z5586 u124 124) u127 127),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u62 Z2360 62),Z6108,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3534⟩,⟨⟨Z652,(R (R (R Z5245 u32 32) u96 96) u124 124),Z652,Z652⟩,⟨(R u65 Z1700 65),(R Z5717 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2586 u52 52),Z6368,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3775⟩,⟨⟨Z871,(R Z5365 u109 109),Z871,Z871⟩,⟨Z1936,(R Z5799 u120 120),Z1936,Z1936⟩,⟨(R u121 Z2952 121),(R Z6628 u119 119),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R (R Z4463 u32 32) u96 96) u124 124)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R Z4887 u124 124),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1182,(R (R Z5500 u115 115) u120 120),Z1182,Z1182⟩,⟨Z2225,Z5974,Z2225,Z2225⟩,⟨Z3337,Z7367,Z3337,Z3337⟩⟩,⟨⟨Z522,(R Z5018 u120 120),Z522,Z522⟩,⟨Z1458,(R (R Z5613 u32 32) u96 96),Z1458,Z1458⟩,⟨Z2404,Z6192,Z2404,Z2404⟩,Z3593⟩,⟨⟨Z696,Z5278,Z696,Z696⟩,⟨(R u100 Z1753 100),(R (R Z5741 u114 114) u124 124),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2770,Z6432,Z2770,Z2770⟩,Z3828⟩,⟨⟨(R Z942 u20 20),(R Z5400 u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1975,(R (R Z5818 u109 109) u115 115),Z1975,Z1975⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6700 u119 119),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,Z4775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4781 u120 120),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5407 u114 114) u127 127),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u7 Z1987 7),(R (R (R Z5825 u109 109) u114 114) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3020 57),Z6725,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R (R Z4893 u114 114) u127 127),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R (R (R (R Z1232 u72 72) u87 87) u96 96) u120 120),(R Z5505 u127 127),(R (R (R (R Z1232 u72 72) u87 87) u96 96) u120 120),(R (R (R (R Z1232 u72 72) u87 87) u96 96) u120 120)⟩,⟨Z2240,Z5986,Z2240,Z2240⟩,⟨Z3357,Z7458,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z531 79),(R (R Z5030 u109 109) u114 114),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1470,(R (R Z5618 u32 32) u96 96),Z1470,Z1470⟩,⟨(R Z2423 u15 15),Z6220,(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3610⟩,⟨⟨Z703,(R (R Z5286 u109 109) u114 114),Z703,Z703⟩,⟨(R Z1788 u36 36),(R Z5747 u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u62 Z2780 62),(R Z6448 u119 119),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3837⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4810 u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1049,(R (R Z5432 u32 32) u96 96),Z1049,Z1049⟩,⟨(R u57 Z2095 57),(R (R Z5846 u115 115) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6857,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z415 65),Z4937,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1288,Z5535,Z1288,Z1288⟩,⟨Z2269,(R Z6028 u119 119),Z2269,Z2269⟩,⟨Z3425,Z7701,Z3425,Z3425⟩⟩,⟨⟨(R u28 Z560 28),(R (R Z5055 u120 120) u127 127),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u62 Z1520 62),(R (R Z5634 u32 32) u96 96),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2485,(R Z6292 u119 119),Z2485,Z2485⟩,Z3689⟩,⟨⟨Z773,(R (R Z5305 u115 115) u124 124),Z773,Z773⟩,⟨(R u116 (R u100 Z1858 100) 116),(R (R Z5766 u109 109) u124 124),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨Z2830,Z6508,Z2830,Z2830⟩,Z3877⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4837 u32 32) u96 96) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1082,(R Z5461 u120 120),Z1082,Z1082⟩,⟨Z2154,(R (R (R Z5866 u115 115) u120 120) u124 124),Z2154,Z2154⟩,⟨(R u126 Z3202 126),Z7059,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z470,(R Z4974 u115 115),Z470,Z470⟩,⟨Z1341,(R (R Z5575 u114 114) u124 124),Z1341,Z1341⟩,⟨Z2313,Z6068,Z2313,Z2313⟩,⟨Z3475,(R Z7793 u119 119),Z3475,Z3475⟩⟩,⟨⟨Z606,(R Z5233 u124 124),Z606,Z606⟩,⟨Z1659,(R (R (R (R Z5650 u32 32) u96 96) u120 120) u124 124),Z1659,Z1659⟩,⟨(R u57 Z2518 57),Z6332,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3738⟩,⟨⟨(R u1 Z830 1),(R (R Z5342 u32 32) u96 96),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1897,(R (R Z5786 u120 120) u124 124),Z1897,Z1897⟩,⟨(R u57 Z2941 57),Z6588,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4367 u127 127)⟩⟩,⟨⟨⟨Z267,(R Z4874 u124 124),Z267,Z267⟩,⟨Z1128,(R (R Z5483 u109 109) u115 115),Z1128,Z1128⟩,⟨Z2191,Z5911,Z2191,Z2191⟩,⟨(R Z3235 u64 64),(R Z7226 u119 119),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z489,(R Z5004 u109 109),Z489,Z489⟩,⟨Z1393,(R (R (R Z5602 u32 32) u96 96) u114 114),Z1393,Z1393⟩,⟨(R u62 Z2368 62),Z6126,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3550⟩,⟨⟨Z657,(R Z5262 u114 114),Z657,Z657⟩,⟨Z1712,(R (R Z5726 u109 109) u114 114),Z1712,Z1712⟩,⟨Z2725,Z6392,Z2725,Z2725⟩,Z3784⟩,⟨⟨(R u84 Z891 84),(R Z5377 u115 115),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1951,(R (R Z5805 u114 114) u124 124),Z1951,Z1951⟩,⟨(R u121 Z2957 121),Z6644,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4734⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4789,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1008 84),(R Z5412 u120 120),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1995 7),(R (R (R Z5830 u109 109) u115 115) u124 124),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3030 57),Z6739,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4899 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1248 57),(R (R Z5510 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2245,Z5998,Z2245,Z2245⟩,⟨Z3376,Z7534,Z3376,Z3376⟩⟩,⟨⟨Z546,(R (R Z5035 u109 109) u127 127),Z546,Z546⟩,⟨Z1487,(R (R (R Z5622 u32 32) u96 96) u120 120),Z1487,Z1487⟩,⟨(R (R (R Z2448 u103 103) u109 109) u127 127),Z6240,(R (R (R Z2448 u103 103) u109 109) u127 127),(R (R (R Z2448 u103 103) u109 109) u127 127)⟩,Z3633⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R (R Z5291 u109 109) u127 127),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R (R (R Z1817 u67 67) u103 103) u115 115),(R (R Z5752 u124 124) u127 127),(R (R (R Z1817 u67 67) u103 103) u115 115),(R (R (R Z1817 u67 67) u103 103) u115 115)⟩,⟨(R u62 Z2787 62),Z6468,(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4820 u114 114),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1067,(R (R Z5436 u32 32) u96 96),Z1067,Z1067⟩,⟨(R u121 Z2119 121),(R (R Z5852 u124 124) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 Z3181 62),Z6909,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4949 u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1300 28),(R Z5540 u124 124),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2275,Z6042,Z2275,Z2275⟩,⟨Z3443,Z7773,Z3443,Z3443⟩⟩,⟨⟨Z564,Z5201,Z564,Z564⟩,⟨(R u126 Z1544 126),(R (R (R (R Z5638 u32 32) u96 96) u114 114) u115 115),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2497,Z6304,Z2497,Z2497⟩,Z3710⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R (R Z5310 u120 120) u124 124),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨(R u100 Z1862 100),(R Z5771 u120 120),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2839,Z6518,Z2839,Z2839⟩,Z3881⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4857 u124 124),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1101,Z5466,Z1101,Z1101⟩,⟨Z2161,(R (R Z5870 u120 120) u127 127),Z2161,Z2161⟩,⟨(R u126 Z3206 126),Z7142,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z477,(R (R Z4980 u32 32) u96 96),Z477,Z477⟩,⟨(R u28 Z1346 28),(R (R Z5579 u115 115) u124 124),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2320,Z6080,Z2320,Z2320⟩,⟨Z3503,(R Z7850 u119 119),Z3503,Z3503⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z5238 u32 32) u96 96),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u1 Z1677 1),Z5710,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2566,(R Z6348 u119 119),Z2566,Z2566⟩,Z3754⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5346 u32 32) u96 96) u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1922 u69 69) u109 109),(R (R Z5791 u109 109) u115 115),(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,⟨(R u57 Z2945 57),(R Z6597 u119 119),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4427 u32 32) u96 96)⟩⟩,⟨⟨⟨Z290,(R Z4879 u109 109),Z290,Z290⟩,⟨(R u7 Z1139 7),(R Z5488 u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2200,Z5956,Z2200,Z2200⟩,⟨Z3320,Z7266,Z3320,Z3320⟩⟩,⟨⟨Z493,(R Z5009 u120 120),Z493,Z493⟩,⟨(R u28 Z1410 28),(R (R (R Z5606 u32 32) u96 96) u124 124),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u126 Z2391 126),Z6172,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3569⟩,⟨⟨Z676,(R Z5269 u109 109),Z676,Z676⟩,⟨(R Z1734 u36 36),(R (R Z5731 u109 109) u127 127),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2738,Z6406,Z2738,Z2738⟩,Z3801⟩,⟨⟨(R u84 Z902 84),Z5383,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1960,(R (R Z5810 u115 115) u127 127),Z1960,Z1960⟩,⟨(R u121 Z2962 121),Z6660,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4745 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4795,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R Z5418 u32 32) u96 96),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z2044,(R (R Z5834 u109 109) u127 127),Z2044,Z2044⟩,⟨(R u57 Z3034 57),Z6761,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4922,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1268 121),(R (R Z5514 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2252,Z6008,Z2252,Z2252⟩,⟨Z3385,Z7600,Z3385,Z3385⟩⟩,⟨⟨Z551,(R Z5040 u124 124),Z551,Z551⟩,⟨Z1498,(R (R (R (R Z5626 u32 32) u96 96) u109 109) u114 114),Z1498,Z1498⟩,⟨Z2461,Z6252,Z2461,Z2461⟩,Z3645⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R Z5296 u124 124),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R u100 Z1848 100),(R Z5758 u120 120),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u126 Z2806 126),Z6482,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4829 u32 32) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1074 u69 69),(R (R (R Z5440 u32 32) u96 96) u120 120),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2136,(R (R Z5857 u114 114) u120 120),Z2136,Z2136⟩,⟨(R u62 Z3193 62),Z6937,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z452,(R Z4958 u109 109),Z452,Z452⟩,⟨Z1320,(R Z5551 u109 109),Z1320,Z1320⟩,⟨(R u100 Z2283 100),Z6048,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3454,Z7779,Z3454,Z3454⟩⟩,⟨⟨Z579,(R Z5216 u114 114),Z579,Z579⟩,⟨Z1553,(R (R (R (R Z5642 u32 32) u96 96) u114 114) u127 127),Z1553,Z1553⟩,⟨Z2502,Z6315,Z2502,Z2502⟩,Z3716⟩,⟨⟨(R u79 Z791 79),Z5318,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1871,(R (R Z5777 u114 114) u124 124),Z1871,Z1871⟩,⟨(R (R Z2899 u52 52) u64 64),(R Z6532 u119 119),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩,Z3885⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4863 u115 115),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1110,(R Z5471 u124 124),Z1110,Z1110⟩,⟨Z2180,Z5878,Z2180,Z2180⟩,⟨(R u126 Z3210 126),Z7167,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z481,(R (R Z4984 u32 32) u96 96),Z481,Z481⟩,⟨Z1358,(R Z5583 u127 127),Z1358,Z1358⟩,⟨(R u62 Z2354 62),(R Z6098 u119 119),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3521⟩,⟨⟨Z631,(R (R (R Z5242 u32 32) u96 96) u115 115),Z631,Z631⟩,⟨(R u65 Z1694 65),(R Z5714 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2582 u52 52),Z6358,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3762⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5350 u32 32) u96 96) u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1928,(R (R Z5795 u109 109) u127 127),Z1928,Z1928⟩,⟨(R u121 Z2949 121),Z6614,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4435 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z4883 u114 114),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u7 Z1146 7),(R (R Z5496 u114 114) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2212,Z5968,Z2212,Z2212⟩,⟨Z3325,Z7298,Z3325,Z3325⟩⟩,⟨⟨Z517,(R Z5015 u114 114),Z517,Z517⟩,⟨Z1449,(R (R Z5610 u32 32) u96 96),Z1449,Z1449⟩,⟨Z2401,Z6184,Z2401,Z2401⟩,Z3585⟩,⟨⟨Z683,(R Z5274 u120 120),Z683,Z683⟩,⟨Z1743,(R Z5736 u124 124),Z1743,Z1743⟩,⟨Z2744,Z6422,Z2744,Z2744⟩,Z3823⟩,⟨⟨Z917,(R Z5390 u109 109),Z917,Z917⟩,⟨Z1972,(R (R Z5815 u120 120) u127 127),Z1972,Z1972⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6680,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4770⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4800 u32 32) u96 96),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1032,Z5424,Z1032,Z1032⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R Z5840 u114 114) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R (R Z3092 u52 52) u64 64),Z6790,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4932 u115 115),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1276 121),(R (R (R Z5518 u32 32) u96 96) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2261,Z6016,Z2261,Z2261⟩,⟨Z3412,Z7656,Z3412,Z3412⟩⟩,⟨⟨Z555,(R (R Z5049 u115 115) u124 124),Z555,Z555⟩,⟨(R u62 Z1509 62),(R (R (R (R Z5630 u32 32) u96 96) u109 109) u124 124),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2477 u64 64),Z6272,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3670⟩,⟨⟨(R u79 Z754 79),(R (R Z5300 u114 114) u120 120),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u116 (R u100 Z1852 100) 116),(R (R Z5762 u109 109) u114 114),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨Z2826,Z6498,Z2826,Z2826⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4833 u32 32) u96 96) u115 115),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1078,Z5457,Z1078,Z1078⟩,⟨Z2145,(R (R (R Z5861 u114 114) u120 120) u127 127),Z2145,Z2145⟩,⟨(R u126 Z3198 126),Z7031,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z460,(R Z4964 u124 124),Z460,Z460⟩,⟨(R Z1337 u92 92),(R Z5562 u109 109),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2304,Z6060,Z2304,Z2304⟩,⟨Z3470,Z7787,Z3470,Z3470⟩⟩,⟨⟨(R Z596 u92 92),(R Z5229 u114 114),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R (R Z1577 u15 15) u32 32),(R (R (R (R Z5646 u32 32) u96 96) u115 115) u127 127),(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨Z2506,Z6322,Z2506,Z2506⟩,Z3729⟩,⟨⟨(R u1 Z814 1),Z5330,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1888,(R (R Z5781 u115 115) u124 124),Z1888,Z1888⟩,⟨(R u57 Z2933 57),Z6578,(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R (R Z4261 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4868 u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1124,(R Z5479 u124 124),Z1124,Z1124⟩,⟨Z2187,Z5899,Z2187,Z2187⟩,⟨Z3231,Z7193,Z3231,Z3231⟩⟩,⟨⟨Z485,(R (R (R Z4988 u32 32) u96 96) u120 120),Z485,Z485⟩,⟨(R Z1389 u92 92),(R (R Z5598 u32 32) u96 96),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u62 Z2362 62),Z6112,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3545⟩,⟨⟨Z653,(R (R (R Z5246 u32 32) u96 96) u127 127),Z653,Z653⟩,⟨(R u65 Z1701 65),(R Z5719 u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2632,Z6370,Z2632,Z2632⟩,Z3776⟩,⟨⟨Z873,Z5366,Z873,Z873⟩,⟨Z1937,(R Z5800 u124 124),Z1937,Z1937⟩,⟨(R u121 Z2953 121),Z6632,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R (R Z4467 u32 32) u96 96) u127 127)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z4888 u127 127),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R Z5501 u115 115) u124 124),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2236,Z5976,Z2236,Z2236⟩,⟨Z3351,Z7392,Z3351,Z3351⟩⟩,⟨⟨Z523,(R Z5019 u124 124),Z523,Z523⟩,⟨Z1459,(R (R (R Z5614 u32 32) u96 96) u120 120),Z1459,Z1459⟩,⟨Z2407,Z6200,Z2407,Z2407⟩,Z3594⟩,⟨⟨Z699,(R Z5279 u114 114),Z699,Z699⟩,⟨Z1756,(R Z5743 u115 115),Z1756,Z1756⟩,⟨(R Z2771 u119 119),Z6434,(R Z2771 u119 119),(R Z2771 u119 119)⟩,Z3829⟩,⟨⟨(R u84 Z945 84),(R Z5401 u124 124),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1976,(R (R Z5820 u109 109) u120 120),Z1976,Z1976⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6705 u119 119),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4776 u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32647 ok32647)
