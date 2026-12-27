import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s43949 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16040911023) (lf 7674737335355692335136) (lf 57349)) (node (lf 1279039888305586188) (lf 774702707851493400) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 65424633159703) (lf 1008908577555349562) (lf 65424633159703) (lf 65424633159703)) (node (lf 101553901283135817486237712) (lf 1103496271203270726) (lf 101553901283135817486237712) (lf 101553901283135817486237712))) (node (node (lf 13490069641) (lf 925793) (lf 107758448476228) (lf 13490069641)) (node (lf 2885984291) (lf 7895909108658213191704) (lf 2885984291) (lf 2885984291)) (node (lf 12819325087) (lf 8486484168583169130568) (lf 12819325087) (lf 12819325087)) (node (lf 1108003719927611542) (lf 747672310840082440) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 10805715085) (lf 3162411) (lf 10805715085) (lf 10805715085)) (node (lf 15637733513) (lf 1053925883742339096) (lf 15637733513) (lf 15637733513)) (node (lf 98531217821735768159698950) (lf 1053967664647323748) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 123709890896033) (lf 720652912099065868) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 100615985504407) (lf 3424599) (lf 100615985504407) (lf 100615985504407)) (node (lf 3288719403) (lf 981879284820557868) (lf 3288719403) (lf 3288719403)) (node (lf 120410282221763) (lf 1103486372645683226) (lf 120410282221763) (lf 120410282221763)) (node (lf 135805189808295) (lf 7305631311597431685142) (lf 135805189808295) (lf 135805189808295)))) (node (node (node (lf 1204359) (lf 679987) (lf 936838888352776228) (lf 1204359)) (node (lf 8117414157133615939732) (lf 963864887317676076) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 105015642841239) (lf 1053952271081603136) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728595) (lf 134706147213400) (lf 1728595) (lf 1728595))) (node (node (lf 81000834017453136196747268) (lf 3326217) (lf 114355518242896) (lf 81000834017453136196747268)) (node (lf 29140078338053) (lf 810731503863889944) (lf 29140078338053) (lf 29140078338053)) (node (lf 14161584323) (lf 981896877006602316) (lf 14161584323) (lf 14161584323)) (node (lf 66526426865737) (lf 8560172030501967134728) (lf 66526426865737) (lf 66526426865737))) (node (node (lf 12013707411) (lf 3506485) (lf 12013707411) (lf 12013707411)) (node (lf 58827831877675) (lf 837755300114546716) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535120453701) (lf 1103490769484300296) (lf 44535120453701) (lf 44535120453701)) (node (lf 15369789603) (lf 891789697939456012) (lf 15369789603) (lf 15369789603))) (node (node (lf 48930482233367) (lf 3424613) (lf 48930482233367) (lf 48930482233367)) (node (lf 16040452267) (lf 7896107282434980642868) (lf 16040452267) (lf 16040452267)) (node (lf 1495239061920104516) (lf 1103473179177041956) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 66527500738633) (lf 792716003695263766) (lf 66527500738633) (lf 66527500738633)))) (node (node (node (lf 4630683653) (lf 2023543) (lf 8560081977201117233194) (lf 4630683653)) (node (lf 10805829783) (lf 8053587975) (lf 10805829783) (lf 10805829783)) (node (lf 105016045559979) (lf 117655261069376) (lf 105016045559979) (lf 105016045559979)) (node (lf 14698569875) (lf 6493920521460625080328) (lf 14698569875) (lf 14698569875))) (node (node (lf 647185) (lf 3211543) (lf 647185) (lf 647185)) (node (lf 15369412773) (lf 8265042148516679974936) (lf 15369412773) (lf 15369412773)) (node (lf 97926681115943860034904068) (lf 1008922872280514644) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1558295504352788506) (lf 6051198665889813790732) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 83417800140907063963435012) (lf 3375425) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 837765199746654370) (lf 954848890963263516) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 57730333810761) (lf 1103492968776024076) (lf 57730333810761) (lf 57730333810761)) (node (lf 130307766132933) (lf 6051252713483388846100) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 10268876937) (lf 3506539) (lf 10268876937) (lf 10268876937)) (node (lf 97318457409680) (lf 8486529193584326639668) (lf 97318457409680) (lf 97318457409680)) (node (lf 121509793800333) (lf 1103496269055787046) (lf 121509793800333) (lf 121509793800333)) (node (lf 1630361895557480490) (lf 936831192174034966) (lf 1630361895557480490) (lf 1630361895557480490)))) (node (node (node (lf 319495) (lf 2007277) (lf 1044931877553242160) (lf 319495)) (node (lf 87046201075363972785569808) (lf 116557293224020) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 12684992669) (lf 128650377510976) (lf 12684992669) (lf 12684992669)) (node (lf 9003002017000365523092) (lf 8559964864919107715080) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 1433759) (lf 3490077) (lf 1433759) (lf 1433759)) (node (lf 12282290339) (lf 8486466127796380549144) (lf 12282290339) (lf 12282290339)) (node (lf 8412670172896167502018) (lf 1026938370301657174) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 53332690034775) (lf 6272568601973985820684) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 7822230220957885309074) (lf 3375437) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 130304007577771) (lf 837764096744439852) (lf 130304007577771) (lf 130304007577771)) (node (lf 936859236700815496) (lf 1103496267847827476) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 108203214782563847118798886) (lf 8560081965106489327636) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 120409073885339) (lf 3539315) (lf 120409073885339) (lf 120409073885339)) (node (lf 1482805) (lf 918834387058524214) (lf 1482805) (lf 1482805)) (node (lf 6375989319) (lf 134701986332720) (lf 6375989319) (lf 6375989319)) (node (lf 15906480301) (lf 891797394520850458) (lf 15906480301) (lf 15906480301))))) (node (node (node (node (lf 548869) (lf 7584211025) (lf 1044923081460219936) (lf 548869)) (node (lf 86322065875085) (lf 918817895927611416) (lf 86322065875085) (lf 86322065875085)) (node (lf 11437512780695877238806) (lf 900822188109135930) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123709085573325) (lf 1103512763877933126) (lf 123709085573325) (lf 123709085573325))) (node (node (lf 221195) (lf 3187075) (lf 909835982286176326) (lf 221195)) (node (lf 11476967587) (lf 774702703086764056) (lf 11476967587) (lf 11476967587)) (node (lf 35738356162593) (lf 1026930673720262728) (lf 35738356162593) (lf 35738356162593)) (node (lf 48934106603593) (lf 8560054936911655288840) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 11879456905) (lf 3375405) (lf 11879456905) (lf 11879456905)) (node (lf 1351817) (lf 774704902110019612) (lf 1351817) (lf 1351817)) (node (lf 118211393167559) (lf 128650914431082) (lf 118211393167559) (lf 118211393167559)) (node (lf 15101198496) (lf 747674509863337996) (lf 15101198496) (lf 15101198496))) (node (node (lf 118209782145171) (lf 3359067) (lf 118209782145171) (lf 118209782145171)) (node (lf 3154468903) (lf 1035922480349102124) (lf 3154468903) (lf 3154468903)) (node (lf 129207314800843) (lf 1103472079396962336) (lf 129207314800843) (lf 129207314800843)) (node (lf 9076843046387410583718) (lf 6493992586751244533782) (lf 9076843046387410583718) (lf 9076843046387410583718)))) (node (node (node (lf 1597587) (lf 2007251) (lf 7305703377987562766374) (lf 1597587)) (node (lf 1302559) (lf 963869285364187188) (lf 1302559) (lf 1302559)) (node (lf 9076653868811560468630) (lf 112158239719488) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6107619411) (lf 5682227753418909384712) (lf 6107619411) (lf 6107619411))) (node (node (lf 112710479126669) (lf 3293453) (lf 112710479126669) (lf 112710479126669)) (node (lf 10773348923200854310916) (lf 819738703118647320) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15235342531) (lf 1026932873280389196) (lf 15235342531) (lf 15235342531)) (node (lf 53332287234073) (lf 891787499318853640) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 14161207443) (lf 3522871) (lf 14161207443) (lf 14161207443)) (node (lf 90068884478223274941366282) (lf 1053928081825726492) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933703852103) (lf 134699301978120) (lf 48933703852103) (lf 48933703852103)) (node (lf 15772442819) (lf 936825694213242892) (lf 15772442819) (lf 15772442819))) (node (node (lf 48929945329673) (lf 3359079) (lf 48929945329673) (lf 48929945329673)) (node (lf 8781505959783715651750) (lf 900818889574252596) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912724082885) (lf 1103489671851704356) (lf 114912724082885) (lf 114912724082885)) (node (lf 13282196226605860044872) (lf 7305793441184017317910) (lf 13282196226605860044872) (lf 13282196226605860044872)))) (node (node (node (lf 11074084997) (lf 7986798679) (lf 1044928579018358826) (lf 11074084997)) (node (lf 12819095703) (lf 963880280480464968) (lf 12819095703) (lf 12819095703)) (node (lf 105015911276699) (lf 119854284357696) (lf 105015911276699) (lf 105015911276699)) (node (lf 48933972254741) (lf 666607517547266056) (lf 48933972254741) (lf 48933972254741))) (node (node (lf 385031) (lf 3326231) (lf 385031) (lf 385031)) (node (lf 125905692565637) (lf 900803496411463704) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907840311491) (lf 1026937271326900308) (lf 125907840311491) (lf 125907840311491)) (node (lf 990912328639266970) (lf 7010429357724455305228) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 99516339626131) (lf 3227973) (lf 99516339626131) (lf 99516339626131)) (node (lf 1053944579064422562) (lf 981870488727535644) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 99135754527527676485877828) (lf 1103509461450686476) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9003056068993060733092) (lf 720657310145576980) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 50029859676187) (lf 3260783) (lf 50029859676187) (lf 50029859676187)) (node (lf 3959873587) (lf 1035926878395613236) (lf 3959873587) (lf 3959873587)) (node (lf 8707800064226900869260) (lf 1103512761730449446) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 131407411765419) (lf 6125039693076896153626) (lf 131407411765419) (lf 131407411765419)))) (node (node (node (lf 1368199) (lf 1941693) (lf 891817185730150462) (lf 1368199)) (node (lf 88521223381137) (lf 117656804786262) (lf 88521223381137) (lf 88521223381137)) (node (lf 35738356244511) (lf 918844282663174216) (lf 35738356244511) (lf 35738356244511)) (node (lf 52232775720983) (lf 6493974564656153624584) (lf 52232775720983) (lf 52232775720983))) (node (node (lf 1187857) (lf 3244321) (lf 1187857) (lf 1187857)) (node (lf 15503646887) (lf 981868289167409176) (lf 15503646887) (lf 15503646887)) (node (lf 8412670172895966150788) (lf 1053959968602800214) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 12913153249393756520478) (lf 7674521151578461880332) (lf 12913153249393756520478) (lf 12913153249393756520478))) (node (node (lf 1237015) (lf 3490125) (lf 1237015) (lf 1237015)) (node (lf 97318390243469) (lf 94566053576748) (lf 97318390243469) (lf 97318390243469)) (node (lf 1044949476249731208) (lf 1103469879702585366) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 135805726957799) (lf 891794095985967124) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 837756402579759250) (lf 3449251) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 169328347742228) (lf 963870383332311094) (lf 169328347742228) (lf 169328347742228)) (node (lf 14027448519) (lf 1103496270666399806) (lf 14027448519) (lf 14027448519)) (node (lf 62129856929871) (lf 7305649331493499338784) (lf 62129856929871) (lf 62129856929871))))) (node (node (node (node (lf 286739) (lf 62129454063665) (lf 8560054952304818077732) (lf 286739)) (node (lf 88521223348365) (lf 1035911486239457304) (lf 88521223348365) (lf 88521223348365)) (node (lf 12282388631) (lf 963872582892437562) (lf 12282388631) (lf 12282388631)) (node (lf 123709085556881) (lf 1103509465611436106) (lf 123709085556881) (lf 123709085556881))) (node (node (lf 42333143965709) (lf 3318163) (lf 8560226107782356140102) (lf 42333143965709)) (node (lf 12013854883) (lf 8264916047727113371672) (lf 12013854883) (lf 12013854883)) (node (lf 1441187619047604256) (lf 1035937873511891016) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 66526963769431) (lf 792708307113869320) (lf 66526963769431) (lf 66526963769431))) (node (node (lf 14027202705) (lf 3211569) (lf 14027202705) (lf 14027202705)) (node (lf 1908913) (lf 774704905868115996) (lf 1908913) (lf 1908913)) (node (lf 127008023044291) (lf 1103466580228128776) (lf 127008023044291) (lf 127008023044291)) (node (lf 7181475939) (lf 7305703363693911605260) (lf 7181475939) (lf 7181475939))) (node (node (lf 7896026202252887867526) (lf 3162463) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 7449468967) (lf 819754096281436212) (lf 7449468967) (lf 7449468967)) (node (lf 1053962173398221003) (lf 1103489671583268896) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 62129454243941) (lf 7305658333195195957270) (lf 62129454243941) (lf 62129454243941)))) (node (node (node (lf 872488965) (lf 2023603) (lf 7674737338654227218470) (lf 872488965)) (node (lf 6375612447) (lf 963872583899070522) (lf 6375612447) (lf 6375612447)) (node (lf 12215287960) (lf 1026937269984591936) (lf 12215287960) (lf 12215287960)) (node (lf 14430150867) (lf 6493884492663606050824) (lf 14430150867) (lf 14430150867))) (node (node (lf 112711552966797) (lf 3244303) (lf 112711552966797) (lf 112711552966797)) (node (lf 15369281699) (lf 954846689523925016) (lf 15369281699) (lf 15369281699)) (node (lf 1613893) (lf 8412679184486756958292) (lf 1613893) (lf 1613893)) (node (lf 103972048106303450790821912) (lf 936823495592640520) (lf 103972048106303450790821912) (lf 103972048106303450790821912))) (node (node (lf 1220629) (lf 3473723) (lf 1220629) (lf 1220629)) (node (lf 129204361732267) (lf 7896107269240841109532) (lf 129204361732267) (lf 129204361732267)) (node (lf 48933166964745) (lf 1103466580496564236) (lf 48933166964745) (lf 48933166964745)) (node (lf 57731139264581) (lf 6493929535256949604372) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 88520954929301) (lf 3211625) (lf 88520954929301) (lf 88520954929301)) (node (lf 62125695672337) (lf 8412670159695316156468) (lf 62125695672337) (lf 62125695672337)) (node (lf 121509793849541) (lf 134701180977188) (lf 121509793849541) (lf 121509793849541)) (node (lf 15638241481) (lf 8560172038198548529174) (lf 15638241481) (lf 15638241481)))) (node (node (node (lf 13221601413) (lf 2023639) (lf 882802289893998640) (lf 13221601413)) (node (lf 18143888220177) (lf 954875280248963148) (lf 18143888220177) (lf 18143888220177)) (node (lf 855787295844155546) (lf 123153356161088) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1531270608053633044) (lf 5903633718300100444168) (lf 1531270608053633044) (lf 1531270608053633044))) (node (node (lf 81605370723245044590002182) (lf 3195163) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 30239724199971) (lf 7896161310237346398232) (lf 30239724199971) (lf 30239724199971)) (node (lf 112713432342661) (lf 116556286525524) (lf 112713432342661) (lf 112713432342661)) (node (lf 14832853197) (lf 7674512144379207122956) (lf 14832853197) (lf 14832853197))) (node (node (lf 117108525703317) (lf 3260743) (lf 117108525703317) (lf 117108525703317)) (node (lf 24741897609229) (lf 1026906485001322524) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107132035271) (lf 1103472078591655956) (lf 128107132035271) (lf 128107132035271)) (node (lf 57731273482279) (lf 738671708655091732) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 50031738707987) (lf 3408241) (lf 50031738707987) (lf 50031738707987)) (node (lf 12148170915) (lf 837769594302578742) (lf 12148170915) (lf 12148170915)) (node (lf 1695823) (lf 134701583630378) (lf 1695823) (lf 1695823)) (node (lf 1071986469458493610) (lf 7305658335394219212826) (lf 1071986469458493610) (lf 1071986469458493610)))) (node (node (node (lf 9739988966106397196292) (lf 2015470) (lf 104459913592894) (lf 9739988966106397196292)) (node (lf 725166411895472272) (lf 123153356161035) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 34638576148511) (lf 8412670170690432434248) (lf 34638576148511) (lf 34638576148511)) (node (lf 52232641372183) (lf 720650713075810312) (lf 52232641372183) (lf 52232641372183))) (node (node (lf 5435957261) (lf 3227941) (lf 5435957261) (lf 5435957261)) (node (lf 1368229) (lf 1008889886931681304) (lf 1368229) (lf 1368229)) (node (lf 56630151028807) (lf 1053962167626055770) (lf 56630151028807) (lf 56630151028807)) (node (lf 1843297) (lf 7010456379322219577356) (lf 1843297) (lf 1843297))) (node (node (lf 47832447049751) (lf 3342673) (lf 47832447049751) (lf 47832447049751)) (node (lf 130303739076749) (lf 918828890037256236) (lf 130303739076749) (lf 130303739076749)) (node (lf 58829979623499) (lf 1103486372377247766) (lf 58829979623499) (lf 58829979623499)) (node (lf 135805324288167) (lf 936830092259754004) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 981886983952621714) (lf 3219847) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12685058213) (lf 1026920778115612726) (lf 12685058213) (lf 12685058213)) (node (lf 16040714439) (lf 1103490773510832196) (lf 16040714439) (lf 16040714439)) (node (lf 13503521126143398363182) (lf 7305703374689027883040) (lf 13503521126143398363182) (lf 13503521126143398363182))))) (node (node (node (node (lf 1106053) (lf 974931) (lf 7305766427282834440228) (lf 1106053)) (node (lf 121506840682637) (lf 954848891969896476) (lf 121506840682637) (lf 121506840682637)) (node (lf 12282290327) (lf 102262635364410) (lf 12282290327) (lf 12282290327)) (node (lf 941365585509941392) (lf 1103509466014089296) (lf 941365585509941392) (lf 941365585509941392))) (node (node (lf 42334217805837) (lf 3211529) (lf 1044943972181196870) (lf 42334217805837)) (node (lf 8338730055520019054755) (lf 7379508360984463310872) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5033746499) (lf 954875278705459276) (lf 5033746499) (lf 5033746499)) (node (lf 66526426882073) (lf 7305793433487435923464) (lf 66526426882073) (lf 66526426882073))) (node (node (lf 1812111379) (lf 3375413) (lf 1812111379) (lf 1812111379)) (node (lf 1400875) (lf 810733702887145500) (lf 1400875) (lf 1400875)) (node (lf 8486466154191170060422) (lf 1103475376321282056) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7181459523) (lf 7305793435686459179020) (lf 7181459523) (lf 7181459523))) (node (node (lf 18143619768341) (lf 3342687) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819243183) (lf 1053941275965259828) (lf 12819243183) (lf 12819243183)) (node (lf 44535388921925) (lf 134700912541728) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129454243913) (lf 7674611229068567592982) (lf 62129454243913) (lf 62129454243913)))) (node (node (node (lf 1409392645) (lf 1108019663920054450) (lf 91265774059558) (lf 1409392645)) (node (lf 4228112407) (lf 126450682822667) (lf 4228112407) (lf 4228112407)) (node (lf 32439015923739) (lf 981902372551442496) (lf 32439015923739) (lf 32439015923739)) (node (lf 14698602707) (lf 5682263782215928414216) (lf 14698602707) (lf 14698602707))) (node (node (lf 918828892453732493) (lf 3178773) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12148121765) (lf 83570400428056) (lf 12148121765) (lf 12148121765)) (node (lf 55531042054213) (lf 963886876543598676) (lf 55531042054213) (lf 55531042054213)) (node (lf 52232909840411) (lf 8781695088973470040072) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 46731190542357) (lf 3244351) (lf 46731190542357) (lf 46731190542357)) (node (lf 102816082649251) (lf 7896161312436369653788) (lf 102816082649251) (lf 102816082649251)) (node (lf 44535120437257) (lf 1103475376589717516) (lf 44535120437257) (lf 44535120437257)) (node (lf 1603336999258325028) (lf 6051225691885624573972) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 10805780631) (lf 3359083) (lf 10805780631) (lf 10805780631)) (node (lf 11216124835161333678096) (lf 963869283820683316) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 130306155323589) (lf 1103478676869480486) (lf 130306155323589) (lf 130306155323589)) (node (lf 58830516477995) (lf 891795195900248086) (lf 58830516477995) (lf 58830516477995)))) (node (node (node (lf 7231862348606289805445) (lf 16577650871) (lf 8560181059691454447664) (lf 7231862348606289805445)) (node (lf 53330676293657) (lf 981901276059746388) (lf 53330676293657) (lf 53330676293657)) (node (lf 12685107373) (lf 125352379449408) (lf 12685107373) (lf 12685107373)) (node (lf 121510330671253) (lf 7453160220494521352200) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 1695889) (lf 3326235) (lf 1695889) (lf 1695889)) (node (lf 10847144912192639614982) (lf 954846691403137048) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 125908377247941) (lf 8412724221582542372950) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101304989) (lf 8781316788803793485836) (lf 15101304989) (lf 15101304989))) (node (node (lf 117110136348821) (lf 3162443) (lf 117110136348821) (lf 117110136348821)) (node (lf 1351104630041640972) (lf 85769960947740) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 114912455598217) (lf 1103486372243030036) (lf 114912455598217) (lf 114912455598217)) (node (lf 61029808365607) (lf 7674611227969055965204) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 102815008792731) (lf 3391859) (lf 102815008792731) (lf 102815008792731)) (node (lf 12282388627) (lf 1053942375476887606) (lf 12282388627) (lf 12282388627)) (node (lf 7449747535) (lf 1103490772168654896) (lf 7449747535) (lf 7449747535)) (node (lf 15906726093) (lf 7305793443383040573466) (lf 15906726093) (lf 15906726093)))) (node (node (node (lf 9740205143287027277830) (lf 16510730430) (lf 8560181070686570725444) (lf 9740205143287027277830)) (node (lf 1008894837821472912) (lf 8053981195) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 11732412989545260630046) (lf 8265105225299742343240) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 135804116066455) (lf 7305649318299359805448) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 3288604689) (lf 3227943) (lf 3288604689) (lf 3288604689)) (node (lf 11879637129) (lf 1026904285978066968) (lf 11879637129) (lf 11879637129)) (node (lf 98530627489893313900199942) (lf 1053965465624068192) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 53332689952801) (lf 8559982881516640485388) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 84023517546408279848181766) (lf 3473749) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 8707709976289488486540) (lf 954857686519414828) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 99740291233317385855918090) (lf 134700241502230) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 127008828350631) (lf 7305604289999667413014) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 15944730714125) (lf 112159246352395) (lf 15944730714125) (lf 15944730714125)) (node (lf 1499191) (lf 1053942376416755766) (lf 1499191) (lf 1499191)) (node (lf 62127843418185) (lf 134703328510020) (lf 62127843418185) (lf 62127843418185)) (node (lf 131407411994799) (lf 7674728328156437577760) (lf 131407411994799) (lf 131407411994799)))))) (node (node (node (node (node (lf 90117) (lf 1076488969238724782) (lf 891800693055733792) (lf 90117)) (node (lf 88521223397525) (lf 810731504870522904) (lf 88521223397525) (lf 88521223397525)) (node (lf 11437260579116744491030) (lf 1053944574500143162) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 101553901350691461298454544) (lf 134703462678598) (lf 101553901350691461298454544) (lf 101553901350691461298454544))) (node (node (lf 13490135177) (lf 925761) (lf 1044942872669519940) (lf 13490135177)) (node (lf 2886000675) (lf 8412417942723020161048) (lf 2886000675) (lf 2886000675)) (node (lf 12819292335) (lf 1008916275747618888) (lf 12819292335) (lf 12819292335)) (node (lf 135254360244374) (lf 6494019600652427411464) (lf 135254360244374) (lf 135254360244374))) (node (node (lf 11879456909) (lf 3195179) (lf 11879456909) (lf 11879456909)) (node (lf 1450149) (lf 83570937692184) (lf 1450149) (lf 1450149)) (node (lf 113812943986883) (lf 1053967665184194660) (lf 113812943986883) (lf 113812943986883)) (node (lf 15101296848) (lf 738667310608580620) (lf 15101296848) (lf 15101296848))) (node (node (lf 118208171548823) (lf 3490135) (lf 118208171548823) (lf 118208171548823)) (node (lf 3288719399) (lf 1008900882047959084) (lf 3288719399) (lf 3288719399)) (node (lf 129206375243971) (lf 1103489671180615706) (lf 129206375243971) (lf 129206375243971)) (node (lf 9076870068535266394310) (lf 720658409657204758) (lf 9076870068535266394310) (lf 9076870068535266394310)))) (node (node (node (lf 1335431) (lf 1666396739890462770) (lf 8560226089090658467876) (lf 1335431)) (node (lf 8117414157133615939724) (lf 1008900883591462956) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 105015642742935) (lf 109958679560256) (lf 105015642742935) (lf 105015642742935)) (node (lf 5839167571) (lf 134705744511070) (lf 5839167571) (lf 5839167571))) (node (node (lf 86321394720901) (lf 3178765) (lf 1044949469739286608) (lf 86321394720901)) (node (lf 55528894341157) (lf 7379517368183718068248) (lf 55528894341157) (lf 55528894341157)) (node (lf 15235326147) (lf 1008918474234003532) (lf 15235326147) (lf 15235326147)) (node (lf 48933972287513) (lf 7453376393276635529224) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 14161191059) (lf 3522869) (lf 14161191059) (lf 14161191059)) (node (lf 58827831894059) (lf 954848888547180572) (lf 58827831894059) (lf 58827831894059)) (node (lf 48933166964805) (lf 1103492968507588616) (lf 48933166964805) (lf 48933166964805)) (node (lf 15772475619) (lf 891789698342109196) (lf 15772475619) (lf 15772475619))) (node (node (lf 48929945346057) (lf 3457381) (lf 48929945346057) (lf 48929945346057)) (node (lf 12819226791) (lf 8265042163909842763828) (lf 12819226791) (lf 12819226791)) (node (lf 1495239061920104460) (lf 1103475378200330276) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 66528037642313) (lf 7305766419586253045782) (lf 66528037642313) (lf 66528037642313)))) (node (node (node (lf 4630814725) (lf 8121147495) (lf 7674737340853250474026) (lf 4630814725)) (node (lf 12819112095) (lf 9060679744) (lf 12819112095) (lf 12819112095)) (node (lf 105016045559963) (lf 117655797940288) (lf 105016045559963) (lf 105016045559963)) (node (lf 8043744303020015894674) (lf 7231790284410349322248) (lf 8043744303020015894674) (lf 8043744303020015894674))) (node (node (lf 253963) (lf 3227927) (lf 253963) (lf 253963)) (node (lf 15369281669) (lf 8412616101106624823320) (lf 15369281669) (lf 15369281669)) (node (lf 117111478853827) (lf 1008922872817385556) (lf 117111478853827) (lf 117111478853827)) (node (lf 120960977617098) (lf 6124985642184786214924) (lf 120960977617098) (lf 120960977617098))) (node (node (lf 83418980732527781374738436) (lf 3547567) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1053937981860438178) (lf 8265105201110486532124) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 48933703852041) (lf 1103496267310956556) (lf 48933703852041) (lf 48933703852041)) (node (lf 128108474179749) (lf 6125039689778361270292) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 10805780617) (lf 3539307) (lf 10805780617) (lf 10805780617)) (node (lf 1466419) (lf 1026919678603984948) (lf 1466419) (lf 1466419)) (node (lf 130305886822541) (lf 134701315194918) (lf 130305886822541) (lf 130305886822541)) (node (lf 131407546245291) (lf 82469681037334) (lf 131407546245291) (lf 131407546245291)))) (node (node (node (lf 581639) (lf 2007261) (lf 1071953475720118320) (lf 581639)) (node (lf 88521357631641) (lf 981902375571374166) (lf 88521357631641) (lf 88521357631641)) (node (lf 851282596235411612) (lf 128650914381888) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 1098999269653250196) (lf 5903651732698609958920) (lf 1098999269653250196) (lf 1098999269653250196))) (node (node (lf 1695903) (lf 3522845) (lf 1695903) (lf 1695903)) (node (lf 15503515811) (lf 8634040080386325397528) (lf 15503515811) (lf 15503515811)) (node (lf 7822338331541218279556) (lf 1026938370838528086) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 52232909938767) (lf 6493929530858903093260) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 7822230218758660702340) (lf 3391821) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 103915460059301) (lf 963864884029161516) (lf 103915460059301) (lf 103915460059301)) (node (lf 8560226109437932765320) (lf 134700107235348) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 131407277777123) (lf 855765298966937620) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 120407194820755) (lf 3252619) (lf 120407194820755) (lf 120407194820755)) (node (lf 169328347856932) (lf 918834387595395126) (lf 169328347856932) (lf 169328347856932)) (node (lf 7449731143) (lf 1103509463866605616) (lf 7449731143) (lf 7449731143)) (node (lf 1067481769849749676) (lf 8560181047596826542106) (lf 1067481769849749676) (lf 1067481769849749676))))) (node (node (node (node (lf 155659) (lf 62129856716849) (lf 7305658340891777351716) (lf 155659)) (node (lf 103914386186389) (lf 954846692946640920) (lf 103914386186389) (lf 103914386186389)) (node (lf 11437512784544503480342) (lf 918836586618650682) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 123709085573321) (lf 1103496271471706186) (lf 123709085573321) (lf 123709085573321))) (node (node (lf 352267) (lf 3195139) (lf 8560199086184591867974) (lf 352267)) (node (lf 12013838499) (lf 7379472332187444281368) (lf 12013838499) (lf 12013838499)) (node (lf 4362592305) (lf 1026930674257133640) (lf 4362592305) (lf 4362592305)) (node (lf 66526426882133) (lf 7231916385199915925512) (lf 66526426882133) (lf 66526426882133))) (node (node (lf 14026940553) (lf 3440941) (lf 14026940553) (lf 14026940553)) (node (lf 1908901) (lf 7895981168451274506268) (lf 1908901) (lf 1908901)) (node (lf 127007486189767) (lf 1103458883646619656) (lf 127007486189767) (lf 127007486189767)) (node (lf 123709823778976) (lf 7305676342096147333132) (lf 123709823778976) (lf 123709823778976))) (node (node (lf 118209782210711) (lf 3440987) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228243499) (lf 1053936878858616876) (lf 4228243499) (lf 4228243499)) (node (lf 129207314768067) (lf 1103473178908606496) (lf 129207314768067) (lf 129207314768067)) (node (lf 9076870068535266164902) (lf 7305649325995941199894) (lf 9076870068535266164902) (lf 9076870068535266164902)))) (node (node (node (lf 1597603) (lf 2007219) (lf 7305793449980110340134) (lf 1597603)) (node (lf 2214846491) (lf 1035926879402246196) (lf 2214846491) (lf 2214846491)) (node (lf 1499317) (lf 963886874261880896) (lf 1499317) (lf 1499317)) (node (lf 5839151171) (lf 5903588682303826657288) (lf 5839151171) (lf 5839151171))) (node (node (lf 112711552868493) (lf 3326221) (lf 112711552868493) (lf 112711552868493)) (node (lf 10773348927598900822020) (lf 837753097870065688) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14161633475) (lf 1053954471044661324) (lf 14161633475) (lf 14161633475)) (node (lf 66526963769369) (lf 8560181037701221892104) (lf 66526963769369) (lf 66526963769369))) (node (node (lf 12013756563) (lf 3359035) (lf 12013756563) (lf 12013756563)) (node (lf 90068884532267569981440010) (lf 85769423683612) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 57729796874311) (lf 1103509461182251016) (lf 57729796874311) (lf 57729796874311)) (node (lf 15772442787) (lf 76972122898444) (lf 15772442787) (lf 15772442787))) (node (node (lf 48930482233353) (lf 3408231) (lf 48930482233353) (lf 48930482233353)) (node (lf 1450033) (lf 918833288083767348) (lf 1450033) (lf 1450033)) (node (lf 121510062301387) (lf 1103490771363348516) (lf 121510062301387) (lf 121510062301387)) (node (lf 128108608659657) (lf 7453367393773962166294) (lf 128108608659657) (lf 128108608659657)))) (node (node (node (lf 13221568645) (lf 7986798647) (lf 7305766433879904206896) (lf 13221568645)) (node (lf 1318945) (lf 1008916276754251848) (lf 1318945) (lf 1318945)) (node (lf 105015911211163) (lf 119854821228608) (lf 105015911211163) (lf 105015911211163)) (node (lf 1531272257522516036) (lf 666607517949919240) (lf 1531272257522516036) (lf 1531272257522516036))) (node (node (lf 385055) (lf 3408153) (lf 385055) (lf 385055)) (node (lf 125906229436549) (lf 8265060162915189489688) (lf 125906229436549) (lf 125906229436549)) (node (lf 125908377182403) (lf 1035944470044786772) (lf 125908377182403) (lf 125908377182403)) (node (lf 120410617757850) (lf 7231790286609372577804) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 117108525670547) (lf 3162439) (lf 117108525670547) (lf 117108525670547)) (node (lf 1417261) (lf 1008892085954936860) (lf 1417261) (lf 1417261)) (node (lf 114912455614661) (lf 1103512759985618956) (lf 114912455614661) (lf 114912455614661)) (node (lf 9003074083391570215076) (lf 8560009907512451268628) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 50029725442067) (lf 3285391) (lf 50029725442067) (lf 50029725442067)) (node (lf 3691405347) (lf 1053941276368257076) (lf 3691405347) (lf 3691405347)) (node (lf 8707854109071898132620) (lf 1103478677137915946) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 129207851638955) (lf 7305631313796454940698) (lf 129207851638955) (lf 129207851638955)))) (node (node (node (lf 1630343) (lf 1810621) (lf 891817186132803646) (lf 1630343)) (node (lf 123705863938201) (lf 117656804851798) (lf 123705863938201) (lf 123705863938201)) (node (lf 35738356211759) (lf 918844283200045128) (lf 35738356211759) (lf 35738356211759)) (node (lf 48934106488855) (lf 7231844327605877866504) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 1140957193) (lf 3277089) (lf 1140957193) (lf 1140957193)) (node (lf 127005875298467) (lf 981868289704280088) (lf 127005875298467) (lf 127005875298467)) (node (lf 8412670172896167501956) (lf 117655798153302) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 12913153249393756454942) (lf 675616915825278988) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 30238650343447) (lf 3178833) (lf 30238650343447) (lf 30238650343447)) (node (lf 103915728511117) (lf 7822320301741961707564) (lf 103915728511117) (lf 103915728511117)) (node (lf 1663051) (lf 1103472078725873686) (lf 1663051) (lf 1663051)) (node (lf 131407277777095) (lf 891794096388620308) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 981871590655615122) (lf 3473785) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12685058227) (lf 981884782378696758) (lf 12685058227) (lf 12685058227)) (node (lf 16040730831) (lf 134702925807678) (lf 16040730831) (lf 16040730831)) (node (lf 13503521126143666995246) (lf 738678305724858400) (lf 13503521126143666995246) (lf 13503521126143666995246))))) (node (node (node (node (lf 548883) (lf 7583965233) (lf 7305703376888051138596) (lf 548883)) (node (lf 103914654638229) (lf 83571944325144) (lf 103914654638229) (lf 103914654638229)) (node (lf 12819292327) (lf 1008908578629353530) (lf 12819292327) (lf 12819292327)) (node (lf 123709085524113) (lf 1103512764146368586) (lf 123709085524113) (lf 123709085524113))) (node (node (lf 42334217707533) (lf 3482023) (lf 108857960104006) (lf 42334217707533)) (node (lf 15235080355) (lf 774702706307989528) (lf 15235080355) (lf 15235080355)) (node (lf 1597507) (lf 1053952271484534856) (lf 1597507) (lf 1597507)) (node (lf 53332287348761) (lf 8560081958509419560968) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 7674638256168252833928) (lf 3244337) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 15637815433) (lf 7379508363183486566428) (lf 15637815433) (lf 15637815433)) (node (lf 127008023109831) (lf 1103469878763061256) (lf 127008023109831) (lf 127008023109831)) (node (lf 6778806307) (lf 792710506137124876) (lf 6778806307) (lf 6778806307))) (node (node (lf 7896026205551489900678) (lf 3211615) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 7449600047) (lf 963869282075672628) (lf 7449600047) (lf 7449600047)) (node (lf 1053962173263995074) (lf 1103490771094913056) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 66527500755045) (lf 747680007421476886) (lf 66527500755045) (lf 66527500755045)))) (node (node (node (lf 1409359877) (lf 1859795) (lf 891803991590617126) (lf 1409359877)) (node (lf 2080595991) (lf 109960223064128) (lf 2080595991) (lf 2080595991)) (node (lf 1531963) (lf 1053958868151468096) (lf 1531963) (lf 1531963)) (node (lf 14698586323) (lf 7305541231908302716936) (lf 14698586323) (lf 14698586323))) (node (node (lf 774704907479523460) (lf 3260687) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 99517413499043) (lf 963853888912883736) (lf 99517413499043) (lf 99517413499043)) (node (lf 46734143692867) (lf 8486466160781729382484) (lf 46734143692867) (lf 46734143692867)) (node (lf 103972048137830297584074776) (lf 8560226073697495678984) (lf 103972048137830297584074776) (lf 103972048137830297584074776))) (node (node (lf 29138736029715) (lf 3506491) (lf 29138736029715) (lf 29138736029715)) (node (lf 102815948431523) (lf 8265042150715703230492) (lf 102815948431523) (lf 102815948431523)) (node (lf 57729259986953) (lf 1103469879031496716) (lf 57729259986953) (lf 57729259986953)) (node (lf 57731139018789) (lf 7305586274501646270484) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 84122774184073) (lf 3228009) (lf 84122774184073) (lf 84122774184073)) (node (lf 62126769446929) (lf 954862084565925940) (lf 62126769446929) (lf 62126769446929)) (node (lf 112713566560397) (lf 134701181026340) (lf 112713566560397) (lf 112713566560397)) (node (lf 128108541542600) (lf 7453376400973216923670) (lf 128108541542600) (lf 128108541542600)))) (node (node (node (lf 11074183301) (lf 2023607) (lf 8560172052492199690288) (lf 11074183301)) (node (lf 35736342732825) (lf 963882479503720524) (lf 35736342732825) (lf 35736342732825)) (node (lf 846779546229620890) (lf 1035953265466703936) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1531272257522401300) (lf 6493929528659879837704) (lf 1531272257522401300) (lf 1531272257522401300))) (node (node (lf 1187975) (lf 3244315) (lf 1187975) (lf 1187975)) (node (lf 56628540203047) (lf 8265096191712208519192) (lf 56628540203047) (lf 56628540203047)) (node (lf 125908377215173) (lf 8486484176279750525014) (lf 125908377215173) (lf 125908377215173)) (node (lf 14832853149) (lf 666609716570521612) (lf 14832853149) (lf 14832853149))) (node (node (lf 117108257235077) (lf 3293511) (lf 117108257235077) (lf 117108257235077)) (node (lf 26941055082509) (lf 1035913684256079900) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912455614601) (lf 1103473178103300116) (lf 114912455614601) (lf 114912455614601)) (node (lf 61029942616135) (lf 7305658332095684329492) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 85231410240267290920763402) (lf 3457393) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12148170899) (lf 963870381587300406) (lf 12148170899) (lf 12148170899)) (node (lf 5436465227) (lf 1103509463463952426) (lf 5436465227) (lf 5436465227)) (node (lf 1062978719843958954) (lf 7305676349792728727578) (lf 1062978719843958954) (lf 1062978719843958954)))) (node (node (node (lf 79791760533807327459983364) (lf 16510730430) (lf 7674737355146901635140) (lf 79791760533807327459983364)) (node (lf 8264866511433774596240) (lf 126451354222603) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 96111964126363120197550110) (lf 8634031099575349706824) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 103367511432038939215151126) (lf 8560009900915381501960) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 2214731785) (lf 3309861) (lf 2214731785) (lf 2214731785)) (node (lf 11208532105) (lf 1008889887468552216) (lf 11208532105) (lf 11208532105)) (node (lf 56630687899719) (lf 119854821408858) (lf 56630687899719) (lf 56630687899719)) (node (lf 53332690018385) (lf 7305604284502109274124) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 84022336846697872777953286) (lf 3375445) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 6936768500368374268044) (lf 7896161321232462676012) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 58829174300739) (lf 1103489670912180246) (lf 58829174300739) (lf 58829174300739)) (node (lf 128108608413863) (lf 81370169409556) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1286173) (lf 3416479) (lf 1286173) (lf 1286173)) (node (lf 12685058197) (lf 1026920778652483638) (lf 12685058197) (lf 12685058197)) (node (lf 1071971074416656582) (lf 1103492972534120516) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 13503516619794991923246) (lf 792721501253402656) (lf 13503516619794991923246) (lf 13503516619794991923246))))) (node (node (node (node (lf 1204357) (lf 974899) (lf 882795692824231972) (lf 1204357)) (node (lf 121506572181645) (lf 963856091224653852) (lf 121506572181645) (lf 121506572181645)) (node (lf 16577388711) (lf 954873077803057216) (lf 16577388711) (lf 16577388711)) (node (lf 1008921229322190992) (lf 1103512764549021776) (lf 1008921229322190992) (lf 1008921229322190992))) (node (node (lf 80999653353768227677749252) (lf 3227913) (lf 8781695123058330501190) (lf 80999653353768227677749252)) (node (lf 1351717) (lf 7896017195049270280216) (lf 1351717) (lf 1351717)) (node (lf 97322144410151951708749891) (lf 954875279242330188) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 53332287332425) (lf 7674728314962298044424) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 1812127763) (lf 3391797) (lf 1812127763) (lf 1812127763)) (node (lf 32438747504683) (lf 819740901605031964) (lf 32438747504683) (lf 32438747504683)) (node (lf 8486466157489772093574) (lf 1103478674856214536) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15504023779) (lf 882782498684698636) (lf 15504023779) (lf 15504023779))) (node (node (lf 13745439023113) (lf 3514795) (lf 13745439023113) (lf 13745439023113)) (node (lf 16040468655) (lf 98963563216948) (lf 16040468655) (lf 16040468655)) (node (lf 44535388921869) (lf 134700912590880) (lf 44535388921869) (lf 44535388921869)) (node (lf 66527500755017) (lf 765694405930991638) (lf 66527500755017) (lf 66527500755017)))) (node (node (node (lf 2483134469) (lf 2007269) (lf 1044926379995103270) (lf 2483134469)) (node (lf 6375596055) (lf 7516717063) (lf 6375596055) (lf 6375596055)) (node (lf 1414164371814629418) (lf 1008923970718318656) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14430134467) (lf 5903624711100845686792) (lf 14430134467) (lf 14430134467))) (node (node (lf 918828892453707908) (lf 3195157) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11611185285) (lf 83570937298968) (lf 11611185285) (lf 11611185285)) (node (lf 55531042086981) (lf 981901275053113428) (lf 55531042086981) (lf 55531042086981)) (node (lf 1558297154224275530) (lf 5534689831825006821388) (lf 1558297154224275530) (lf 1558297154224275530))) (node (node (lf 29138736029701) (lf 3277119) (lf 29138736029701) (lf 29138736029701)) (node (lf 129204361715875) (lf 8265096193911231774748) (lf 129204361715875) (lf 129204361715875)) (node (lf 57730333745221) (lf 1103478675124649996) (lf 57730333745221) (lf 57730333745221)) (node (lf 1603338648727093284) (lf 6125012668180596998164) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 10268893321) (lf 3391851) (lf 10268893321) (lf 10268893321)) (node (lf 11216124835161333661712) (lf 963869284357554228) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 114912724033677) (lf 1103486373450989606) (lf 114912724033677) (lf 114912724033677)) (node (lf 1630363545429098570) (lf 8560181045397803286550) (lf 1630363545429098570) (lf 1630363545429098570)))) (node (node (node (lf 1105927) (lf 8121147497) (lf 936845485422542896) (lf 1105927)) (node (lf 87045020344130017658339344) (lf 1026937272333533268) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12685107357) (lf 1053968763756265536) (lf 12685107357) (lf 12685107357)) (node (lf 1098999269653364932) (lf 7674521149379438624776) (lf 1098999269653364932) (lf 1098999269653364932))) (node (node (lf 1302663) (lf 3375389) (lf 1302663) (lf 1302663)) (node (lf 10847144912193109417990) (lf 954846691940007960) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 117111747289221) (lf 1008923971792142422) (lf 117111747289221) (lf 117111747289221)) (node (lf 14832804045) (lf 5682272791614206427148) (lf 14832804045) (lf 14832804045))) (node (node (lf 117110136283269) (lf 3195211) (lf 117110136283269) (lf 117110136283269)) (node (lf 97318390292645) (lf 810742498980167724) (lf 97318390292645) (lf 97318390292645)) (node (lf 128106595131529) (lf 1103489670777962516) (lf 128106595131529) (lf 128106595131529)) (node (lf 56631493189671) (lf 7305703368091958116372) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 120407194837147) (lf 3424627) (lf 120407194837147) (lf 120407194837147)) (node (lf 12550824099) (lf 100063074844726) (lf 12550824099) (lf 12550824099)) (node (lf 5302214727) (lf 1103492971191943216) (lf 5302214727) (lf 5302214727)) (node (lf 15906726061) (lf 882790195266093082) (lf 15906726061) (lf 15906726061)))) (node (node (node (lf 10268778629) (lf 991345) (lf 909834882774548548) (lf 10268778629)) (node (lf 1008894837687255184) (lf 6715317487938654404632) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 105015911309487) (lf 8634040106774604464200) (lf 105015911309487) (lf 105015911309487)) (node (lf 135254360342726) (lf 738665111585325064) (lf 135254360342726) (lf 135254360342726))) (node (node (lf 5436088337) (lf 3260711) (lf 5436088337) (lf 5436088337)) (node (lf 15637815463) (lf 1035911484695953432) (lf 15637815463) (lf 15637815463)) (node (lf 98531217785703672605851654) (lf 123153356292192) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6510338081) (lf 6051252709085342334988) (lf 6510338081) (lf 6510338081))) (node (node (lf 84023517546408279781031942) (lf 3490133) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8707709974640019669132) (lf 954857687056285740) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 99740291233317385788735498) (lf 1103509462121775126) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 135805726941383) (lf 693636811892932630) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 18143888187405) (lf 117656804573195) (lf 18143888187405) (lf 18143888187405)) (node (lf 34638307680295) (lf 100063612108854) (lf 34638307680295) (lf 34638307680295)) (node (lf 62128917192781) (lf 1103509465208782916) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040943823) (lf 882793493800976416) (lf 16040943823) (lf 16040943823)))))) (node (node (node (node (node (lf 155653) (lf 62129856913489) (lf 8560181050895361425440) (lf 155653)) (node (lf 88521223397517) (lf 83571943931928) (lf 88521223397517) (lf 88521223397517)) (node (lf 11437512784544503578662) (lf 102262098100282) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 101553901350691461164236816) (lf 134703462727750) (lf 101553901350691461164236816) (lf 101553901350691461164236816))) (node (node (lf 7379382255801213173892) (lf 794689) (lf 1071964470836396100) (lf 7379382255801213173892)) (node (lf 6644097059) (lf 702645112269930520) (lf 6644097059) (lf 6644097059)) (node (lf 12819292319) (lf 8486529204579442917448) (lf 12819292319) (lf 12819292319)) (node (lf 1108003719927611542) (lf 7305676339897124077576) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 14026940557) (lf 3244331) (lf 14026940557) (lf 14026940557)) (node (lf 11879620745) (lf 6715389547731715719196) (lf 11879620745) (lf 11879620745)) (node (lf 118210990497987) (lf 125352379547748) (lf 118210990497987) (lf 118210990497987)) (node (lf 15101296800) (lf 8560027917512914272268) (lf 15101296800) (lf 15101296800))) (node (node (lf 118209782161559) (lf 3277145) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228259887) (lf 1008900882584829996) (lf 4228259887) (lf 4228259887)) (node (lf 129207314784459) (lf 134700509888538) (lf 129207314784459) (lf 129207314784459)) (node (lf 9076870068535266394278) (lf 8560009908611962896406) (lf 9076870068535266394278) (lf 9076870068535266394278)))) (node (node (node (lf 1597575) (lf 2023669) (lf 90166262431780) (lf 1597575)) (node (lf 8117414155484147122316) (lf 1026915282100977708) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 135802505322663) (lf 109959216431168) (lf 135802505322663) (lf 135802505322663)) (node (lf 6107603027) (lf 1103512766159634536) (lf 6107603027) (lf 6107603027))) (node (node (lf 95117487743109) (lf 3195149) (lf 8781695128555888640080) (lf 95117487743109)) (node (lf 55528357404677) (lf 7896026202248525037592) (lf 55528357404677) (lf 55528357404677)) (node (lf 13624729795) (lf 1008918474770874444) (lf 13624729795) (lf 13624729795)) (node (lf 66526426865689) (lf 7674737322161552801800) (lf 66526426865689) (lf 66526426865689))) (node (node (lf 10403111059) (lf 3359031) (lf 10403111059) (lf 10403111059)) (node (lf 58827831861283) (lf 963856087936139292) (lf 58827831861283) (lf 58827831861283)) (node (lf 57729259987013) (lf 1103496267042521096) (lf 57729259987013) (lf 57729259987013)) (node (lf 15504007363) (lf 8560181039900245147660) (lf 15504007363) (lf 15504007363))) (node (node (lf 18143619751945) (lf 3506533) (lf 18143619751945) (lf 18143619751945)) (node (lf 16040452263) (lf 8486403092794760036404) (lf 16040452263) (lf 16040452263)) (node (lf 1495237412451287052) (lf 1103478676735262756) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 13282160193960349040712) (lf 855766398478565398) (lf 13282160193960349040712) (lf 13282160193960349040712)))) (node (node (node (lf 9463472261) (lf 8121147479) (lf 891806190613872682) (lf 9463472261)) (node (lf 10671579287) (lf 8053587979) (lf 10671579287) (lf 10671579287)) (node (lf 103916399583387) (lf 1026940568519524416) (lf 103916399583387) (lf 103916399583387)) (node (lf 1744981) (lf 7305577260705321746440) (lf 1744981) (lf 1744981))) (node (node (lf 385035) (lf 3277079) (lf 385035) (lf 385035)) (node (lf 99517413499013) (lf 8633977029991542095896) (lf 99517413499013) (lf 99517413499013)) (node (lf 125907571876035) (lf 8486529211176512684116) (lf 125907571876035) (lf 125907571876035)) (node (lf 120960977617050) (lf 6272559594774731063308) (lf 120960977617050) (lf 120960977617050))) (node (node (lf 83418980840614172431630340) (lf 3457347) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1053944579064430763) (lf 963856089681149980) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 57729796874249) (lf 134699570364428) (lf 57729796874249) (lf 57729796874249)) (node (lf 9003074085041039229124) (lf 6493974571253223391252) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 720660063086346376) (lf 3162479) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3691421747) (lf 1026919679140855860) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898132676) (lf 134701315244070) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 131407411962059) (lf 1044917583902081046) (lf 131407411962059) (lf 131407411962059)))) (node (node (node (lf 1122439) (lf 2007229) (lf 7305793463174249873470) (lf 1122439)) (node (lf 123705863954589) (lf 1008923973335646294) (lf 123705863954589) (lf 123705863954589)) (node (lf 1564735) (lf 8053981248) (lf 1564735) (lf 1564735)) (node (lf 1761367) (lf 7305604282303086018568) (lf 1761367) (lf 1761367))) (node (node (lf 1695919) (lf 3178785) (lf 1695919) (lf 1695919)) (node (lf 12282355879) (lf 963853890657894424) (lf 12282355879) (lf 12282355879)) (node (lf 8412634141899923931268) (lf 1035945569556414550) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 12913153249393756520526) (lf 7305586270103599759372) (lf 12913153249393756520526) (lf 12913153249393756520526))) (node (node (lf 7822230220957683957892) (lf 3440973) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 95119232770189) (lf 1053936877918748716) (lf 95119232770189) (lf 95119232770189)) (node (lf 1044945627757707400) (lf 1103509461987557396) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 128108608643271) (lf 882786896731209748) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 120409073901723) (lf 3375481) (lf 120409073901723) (lf 120409073901723)) (node (lf 169328347856916) (lf 954863184614424630) (lf 169328347856916) (lf 169328347856916)) (node (lf 7449862223) (lf 1103512762401538096) (lf 7449862223) (lf 7449862223)) (node (lf 1957999) (lf 909811793030365210) (lf 1957999) (lf 1957999))))) (node (node (node (node (lf 286731) (lf 7584161873) (lf 7305676355290286866468) (lf 286731)) (node (lf 103914386186381) (lf 963853892201398296) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819292339) (lf 954865383637680186) (lf 12819292339) (lf 12819292339)) (node (lf 123709085556937) (lf 134703731114058) (lf 123709085556937) (lf 123709085556937))) (node (node (lf 614411) (lf 3227907) (lf 936857580050448454) (lf 614411)) (node (lf 15235063971) (lf 7822194189957278826520) (lf 15235063971) (lf 15235063971)) (node (lf 4362592289) (lf 8634112164368642523208) (lf 4362592289) (lf 4362592289)) (node (lf 48934106603545) (lf 7305703361494888349704) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 11879587985) (lf 3457325) (lf 11879587985) (lf 11879587985)) (node (lf 15637717129) (lf 8264916049926136627228) (lf 15637717129) (lf 15637717129)) (node (lf 127008023060679) (lf 1103463281693196296) (lf 127008023060679) (lf 127008023060679)) (node (lf 1859683) (lf 765688908372852748) (lf 1859683) (lf 1859683))) (node (node (lf 6715326495144419672198) (lf 3473755) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 7449468971) (lf 94566053969964) (lf 7449468971) (lf 7449468971)) (node (lf 981897982156300482) (lf 1103478676466827296) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 9076870067985174806694) (lf 7453223278585886048278) (lf 9076870067985174806694) (lf 9076870067985174806694)))) (node (node (node (lf 873787397950718084) (lf 2023651) (lf 882796792335859750) (lf 873787397950718084)) (node (lf 2214846487) (lf 98965107179572) (lf 2214846487) (lf 2214846487)) (node (lf 1499289) (lf 981901273039798336) (lf 1499289) (lf 1499289)) (node (lf 6107586627) (lf 6051162634893771505672) (lf 6107586627) (lf 6107586627))) (node (node (lf 95118293049477) (lf 3162383) (lf 95118293049477) (lf 95118293049477)) (node (lf 11611185315) (lf 837753101091291160) (lf 11611185315) (lf 11611185315)) (node (lf 15235375299) (lf 112158240014412) (lf 15235375299) (lf 15235375299)) (node (lf 66526426767385) (lf 909801897425715208) (lf 66526426767385) (lf 66526426767385))) (node (node (lf 14161240211) (lf 3391803) (lf 14161240211) (lf 14161240211)) (node (lf 96218878664867) (lf 85769960554524) (lf 96218878664867) (lf 96218878664867)) (node (lf 44535120453641) (lf 1103512759717183496) (lf 44535120453641) (lf 44535120453641)) (node (lf 8634112179769926238370) (lf 1044912086343942156) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 10330573015638421454868) (lf 3424615) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 62125695688749) (lf 7896161325630509187124) (lf 62125695688749) (lf 62125695688749)) (node (lf 130306155323595) (lf 1103492970386636836) (lf 130306155323595) (lf 130306155323595)) (node (lf 15638257893) (lf 7674728322658879438870) (lf 15638257893) (lf 15638257893)))) (node (node (node (lf 10000375941) (lf 7986667575) (lf 7305793455477668479024) (lf 10000375941)) (node (lf 18144022470681) (lf 1026930675263766600) (lf 18144022470681) (lf 18144022470681)) (node (lf 855787295844221098) (lf 1053965465221333056) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1531272257522515988) (lf 8559955857719852957704) (lf 1531272257522515988) (lf 1531272257522515988))) (node (node (lf 647199) (lf 3522841) (lf 647199) (lf 647199)) (node (lf 8412526040113556504708) (lf 918817894384107544) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111747322053) (lf 1035944470581657684) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101305051) (lf 7305577262904345001996) (lf 15101305051) (lf 15101305051))) (node (node (lf 117110136283283) (lf 3211591) (lf 117110136283283) (lf 117110136283283)) (node (lf 26941055131685) (lf 1008892086491807772) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595147973) (lf 1103464382010146836) (lf 128106595147973) (lf 128106595147973)) (node (lf 9003074085041038983332) (lf 6272631656766815633428) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 50031738724379) (lf 3309935) (lf 50031738724379) (lf 50031738724379)) (node (lf 3691405331) (lf 98964100481076) (lf 3691405331) (lf 3691405331)) (node (lf 8707854107422429315212) (lf 1103489672254357546) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1071986469458690250) (lf 720660608680460314) (lf 1071986469458690250) (lf 1071986469458690250)))) (node (node (node (lf 1122313) (lf 134156258083004) (lf 8560181067388035842110) (lf 1122313)) (node (lf 123705863938193) (lf 123154362925152) (lf 123705863938193) (lf 123705863938193)) (node (lf 35738356211743) (lf 7896161336625625464904) (lf 35738356211743) (lf 35738356211743)) (node (lf 52232641470535) (lf 7305631303900850290696) (lf 52232641470535) (lf 52232641470535))) (node (node (lf 2214731789) (lf 3178789) (lf 2214731789) (lf 2214731789)) (node (lf 8486322024707295297670) (lf 8412724187497681911832) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630279) (lf 1008926170815397978) (lf 1630279) (lf 1630279)) (node (lf 12913153249393488019486) (lf 6051225687487578062860) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 47830836387863) (lf 3211601) (lf 47830836387863) (lf 47830836387863)) (node (lf 130304007577741) (lf 7896107278036934131756) (lf 130304007577741) (lf 130304007577741)) (node (lf 50033081294923) (lf 1103473178237517846) (lf 50033081294923) (lf 50033081294923)) (node (lf 131407277777063) (lf 8560181044298291658772) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 981886983952629915) (lf 3539321) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12148170917) (lf 1008906379606097974) (lf 12148170917) (lf 12148170917)) (node (lf 13893198023) (lf 134702925856830) (lf 13893198023) (lf 13893198023)) (node (lf 110620845065368920025317422) (lf 7305658338692754096160) (lf 110620845065368920025317422) (lf 110620845065368920025317422))))) (node (node (node (node (lf 548899) (lf 13577312605488242360368) (lf 792723700276658212) (lf 548899)) (node (lf 121506840682645) (lf 83571944390680) (lf 121506840682645) (lf 121506840682645)) (node (lf 12819292311) (lf 1026922977675739194) (lf 12819292311) (lf 12819292311)) (node (lf 1008921229322191048) (lf 134704133767248) (lf 1008921229322191048) (lf 1008921229322191048))) (node (node (lf 42333143932933) (lf 3547567) (lf 1044943972181147718) (lf 42333143932933)) (node (lf 12013887651) (lf 774702706844860440) (lf 12013887651) (lf 12013887651)) (node (lf 4765294659) (lf 1053952272021405768) (lf 4765294659) (lf 4765294659)) (node (lf 66526426882121) (lf 7305766411889671651336) (lf 66526426882121) (lf 66526426882121))) (node (node (lf 1204243) (lf 3309873) (lf 1204243) (lf 1204243)) (node (lf 1908873) (lf 8412526031313100505116) (lf 1908873) (lf 1908873)) (node (lf 7896134315035445444742) (lf 1103472077786349576) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7181492323) (lf 8560081960708442816524) (lf 7181492323) (lf 7181492323))) (node (node (lf 7896026205551422750854) (lf 3277151) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11879702699) (lf 1008905279020466228) (lf 11879702699) (lf 11879702699)) (node (lf 1053962173398212802) (lf 1103492970118201376) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 57731273498697) (lf 6494019608349008805910) (lf 57731273498697) (lf 57731273498697)))) (node (node (node (lf 2483101701) (lf 1859763) (lf 8560181054193896308774) (lf 2483101701)) (node (lf 4228112411) (lf 116557292929088) (lf 4228112411) (lf 4228112411)) (node (lf 34638576115755) (lf 116555749425216) (lf 34638576115755) (lf 34638576115755)) (node (lf 14295916739) (lf 630578720528236552) (lf 14295916739) (lf 14295916739))) (node (node (lf 918820095555379332) (lf 3293455) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 125905692565667) (lf 1035911484024553496) (lf 125905692565667) (lf 125905692565667)) (node (lf 46734412161093) (lf 8634040113371674230868) (lf 46734412161093) (lf 46734412161093)) (node (lf 103972048137830297449857048) (lf 74773099642888) (lf 103972048137830297449857048) (lf 103972048137830297449857048))) (node (node (lf 46732801122323) (lf 3522875) (lf 46732801122323) (lf 46732801122323)) (node (lf 129204227498147) (lf 900805695434719260) (lf 129204227498147) (lf 129204227498147)) (node (lf 48933703852101) (lf 1103472078054785036) (lf 48933703852101) (lf 48933703852101)) (node (lf 1603338648727339076) (lf 675621313871790100) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 10268893333) (lf 3309929) (lf 10268893333) (lf 10268893333)) (node (lf 11215908654132681342992) (lf 954862085102796852) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 130305886871693) (lf 1103509463061299236) (lf 130305886871693) (lf 130305886871693)) (node (lf 1925227) (lf 7674737329858134196246) (lf 1925227) (lf 1925227)))) (node (node (node (lf 13221666949) (lf 16577781975) (lf 7674737344151785357360) (lf 13221666949)) (node (lf 53328528777241) (lf 1026932874287022156) (lf 53328528777241) (lf 53328528777241)) (node (lf 855786745484361882) (lf 1053967664244621376) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 121510330785941) (lf 7231799291609604079624) (lf 121510330785941) (lf 121510330785941))) (node (node (lf 1302673) (lf 3277083) (lf 1302673) (lf 1302673)) (node (lf 10846928735012479320070) (lf 8412670144302153367576) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 117111478853765) (lf 981902374027870294) (lf 117111478853765) (lf 117111478853765)) (node (lf 15101305045) (lf 666609716973174796) (lf 15101305045) (lf 15101305045))) (node (node (lf 99516339626117) (lf 3342663) (lf 99516339626117) (lf 99516339626117)) (node (lf 1351106279510458404) (lf 1053928082228723740) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 128106595147913) (lf 1103475377126588436) (lf 128106595147913) (lf 128106595147913)) (node (lf 61029942616103) (lf 747678907909849108) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 85232590957989897410068490) (lf 3482023) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12550856883) (lf 1026920777310011446) (lf 12550856883) (lf 12550856883)) (node (lf 5436465223) (lf 1103486374122078256) (lf 5436465223) (lf 5436465223)) (node (lf 1071985919098699946) (lf 7305703371390492999706) (lf 1071985919098699946) (lf 1071985919098699946)))) (node (node (node (lf 9740205138888510980100) (lf 2015422) (lf 891820484265033796) (lf 9740205138888510980100)) (node (lf 1008894837821505688) (lf 8053981191) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 11732417495893935505438) (lf 954873079682203720) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 103367511405016791359471638) (lf 6272631650169745866760) (lf 103367511405016791359471638) (lf 103367511405016791359471638))) (node (node (lf 3288473609) (lf 3162407) (lf 3288473609) (lf 3288473609)) (node (lf 15637733541) (lf 8486529178191163850776) (lf 15637733541) (lf 15637733541)) (node (lf 56630687883331) (lf 1026943868396666976) (lf 56630687883331) (lf 56630687883331)) (node (lf 53332690018337) (lf 7453178237092054122508) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 84023517438318590189256710) (lf 3391829) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8707709976289488486564) (lf 8265096202707324796972) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 99739700883462732043010058) (lf 1103490770423824406) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407143526599) (lf 1044916484390453268) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 18143888236565) (lf 3383707) (lf 18143888236565) (lf 18143888236565)) (node (lf 12148056213) (lf 1035927977370370102) (lf 12148056213) (lf 12148056213)) (node (lf 1712209) (lf 1103496271069052996) (lf 1712209) (lf 1712209)) (node (lf 16040943847) (lf 7305766425083811184672) (lf 16040943847) (lf 16040943847))))) (node (node (node (node (lf 1335429) (lf 811091) (lf 7674737337554715590692) (lf 1335429)) (node (lf 6936696433977169445004) (lf 1008892087498440732) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 16577388695) (lf 963880277192015936) (lf 16577388695) (lf 16577388695)) (node (lf 1008921229322158224) (lf 16442441816) (lf 1008921229322158224) (lf 1008921229322158224))) (node (node (lf 81000833945388945089052676) (lf 3260681) (lf 111056983359562) (lf 81000833945388945089052676)) (node (lf 29140078338083) (lf 8412526029114077249560) (lf 29140078338083) (lf 29140078338083)) (node (lf 13356277955) (lf 963882477960216652) (lf 13356277955) (lf 13356277955)) (node (lf 66526963769429) (lf 882780299661443080) (lf 66526963769429) (lf 66526963769429))) (node (node (lf 10134659219) (lf 3424565) (lf 10134659219) (lf 10134659219)) (node (lf 58827026571307) (lf 819740902141902876) (lf 58827026571307) (lf 58827026571307)) (node (lf 8486466157489704943750) (lf 1103486371437723656) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15772459235) (lf 7453376395475658784780) (lf 15772459235) (lf 15772459235))) (node (node (lf 48929945346069) (lf 3375461) (lf 48929945346069) (lf 48929945346069)) (node (lf 11745452199) (lf 98964100087860) (lf 11745452199) (lf 11745452199)) (node (lf 42336231399437) (lf 1103509462792863776) (lf 42336231399437) (lf 42336231399437)) (node (lf 66528037642341) (lf 7305703369191469744150) (lf 66528037642341) (lf 66528037642341)))) (node (node (node (lf 4630618117) (lf 2007253) (lf 7305703380186586021930) (lf 4630618117)) (node (lf 6375858207) (lf 9060614208) (lf 6375858207) (lf 6375858207)) (node (lf 1414164371814629402) (lf 1026938369496236096) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14430134419) (lf 6051198663690790535176) (lf 14430134419) (lf 14430134419))) (node (node (lf 253969) (lf 3227925) (lf 253969) (lf 253969)) (node (lf 15369347237) (lf 7822320290746845429784) (lf 15369347237) (lf 15369347237)) (node (lf 97926090784102505085681668) (lf 8412724220483030745172) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1558297154224275482) (lf 5682263784414951669772) (lf 1558297154224275482) (lf 1558297154224275482))) (node (node (lf 46732801155093) (lf 3309887) (lf 46732801155093) (lf 46732801155093)) (node (lf 129205167055019) (lf 8412670146501176623132) (lf 129205167055019) (lf 129205167055019)) (node (lf 48933166948361) (lf 1103489670241091596) (lf 48933166948361) (lf 48933166948361)) (node (lf 128108474425541) (lf 7305604288900155785236) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 88520954912905) (lf 3441003) (lf 88520954912905) (lf 88520954912905)) (node (lf 11879702701) (lf 1008905280094470196) (lf 11879702701) (lf 11879702701)) (node (lf 121510062301325) (lf 1103489671985922086) (lf 121510062301325) (lf 121510062301325)) (node (lf 1630363545429098538) (lf 909809594007109654) (lf 1630363545429098538) (lf 1630363545429098538)))) (node (node (node (lf 73735) (lf 8121032793) (lf 8560226095687728234544) (lf 73735)) (node (lf 87046200935750735069642768) (lf 1035944471588290644) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12685058221) (lf 126451354222656) (lf 12685058221) (lf 12685058221)) (node (lf 1098999269653364884) (lf 675614716802023432) (lf 1098999269653364884) (lf 1098999269653364884))) (node (node (lf 1433735) (lf 3440925) (lf 1433735) (lf 1433735)) (node (lf 88859811120685952352403462) (lf 8265105198911463276568) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125907840311429) (lf 1008923972329013334) (lf 125907840311429) (lf 125907840311429)) (node (lf 14832803997) (lf 5903633720499123699724) (lf 14832803997) (lf 14832803997))) (node (node (lf 6641530511650192507012) (lf 3244363) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 103915728511147) (lf 819749697698054188) (lf 103915728511147) (lf 103915728511147)) (node (lf 128107132035209) (lf 1103490770289606676) (lf 128107132035209) (lf 128107132035209)) (node (lf 61029808136231) (lf 7674638249566820237332) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 102814874558611) (lf 3473779) (lf 102814874558611) (lf 102814874558611)) (node (lf 12550824083) (lf 100063611715638) (lf 12550824083) (lf 12550824083)) (node (lf 6375989323) (lf 1103496269726875696) (lf 6375989323) (lf 6375989323)) (node (lf 15906676941) (lf 7453376403172240179226) (lf 15906676941) (lf 15906676941)))) (node (node (node (lf 13490004101) (lf 991329) (lf 936856480538820676) (lf 13490004101)) (node (lf 1335331) (lf 6862891440528599253016) (lf 1335331) (lf 1335331)) (node (lf 12819325111) (lf 963880278936961096) (lf 12819325111) (lf 12819325111)) (node (lf 118211594469526) (lf 8560027915313891016712) (lf 118211594469526) (lf 118211594469526))) (node (node (lf 5436219409) (lf 3309863) (lf 5436219409) (lf 5436219409)) (node (lf 1368201) (lf 1035911485232824344) (lf 1368201) (lf 1368201)) (node (lf 98531217821732469624815622) (lf 1035953266137808996) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 53332287299617) (lf 6125039685380314759180) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 100615582834835) (lf 3539285) (lf 100615582834835) (lf 100615582834835)) (node (lf 8707709976289488437388) (lf 963864885774172204) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 120410416455883) (lf 1103512760656707606) (lf 120410416455883) (lf 120410416455883)) (node (lf 135805726941351) (lf 693636812295585814) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1279039888305635348) (lf 123154362793995) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 30239992635415) (lf 954865381221597242) (lf 30239992635415) (lf 30239992635415)) (node (lf 62128917192777) (lf 1103512763743715396) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040943791) (lf 8560172043696106668064) (lf 16040943791) (lf 16040943791)))))) (node (node (node (node (node (lf 286725) (lf 62129856913457) (lf 936836689329520672) (lf 286725)) (node (lf 103914654638235) (lf 900803497418096664) (lf 103914654638235) (lf 103914654638235)) (node (lf 11437512784544503578646) (lf 102262634971194) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 114912858317001) (lf 1103509465343000646) (lf 114912858317001) (lf 114912858317001))) (node (node (lf 106507) (lf 3162371) (lf 8781695121958818873412) (lf 106507)) (node (lf 11208532131) (lf 702645112806801432) (lf 11208532131) (lf 11208532131)) (node (lf 860289795624386718) (lf 8634103157169387765832) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 53332287348821) (lf 765686709349597192) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 10805715081) (lf 3309867) (lf 10805715081) (lf 10805715081)) (node (lf 15637815461) (lf 6862963500321660567580) (lf 15637815461) (lf 15637815461)) (node (lf 127007083520195) (lf 126451891175526) (lf 127007083520195) (lf 127007083520195)) (node (lf 123709823778976) (lf 7305658327697637818380) (lf 123709823778976) (lf 123709823778976))) (node (node (lf 100615985488019) (lf 3342681) (lf 100615985488019) (lf 100615985488019)) (node (lf 7449485359) (lf 1026915281094344748) (lf 7449485359) (lf 7449485359)) (node (lf 129206509461699) (lf 1103509462390210586) (lf 129206509461699) (lf 129206509461699)) (node (lf 8781695141208057757862) (lf 6272631657866327261206) (lf 8781695141208057757862) (lf 8781695141208057757862)))) (node (node (node (lf 1335443) (lf 2007267) (lf 1044925280483475492) (lf 1335443)) (node (lf 8117414157133615890572) (lf 954862086109429812) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 135801968320663) (lf 112157702848576) (lf 135801968320663) (lf 135801968320663)) (node (lf 5704933443) (lf 5460866824533992112136) (lf 5704933443) (lf 5704933443))) (node (node (lf 95118293082253) (lf 3244301) (lf 127550328914008) (lf 95118293082253)) (node (lf 10773132750418740527108) (lf 819738702581776408) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14161600707) (lf 1026932872743518284) (lf 14161600707) (lf 14161600707)) (node (lf 66526963769417) (lf 891787498916200456) (lf 66526963769417) (lf 66526963769417))) (node (node (lf 12013723795) (lf 3408183) (lf 12013723795) (lf 12013723795)) (node (lf 90067113590792198824411146) (lf 1026906483658850332) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 40136939708425) (lf 134699301928968) (lf 40136939708425) (lf 40136939708425)) (node (lf 15504007331) (lf 909804096448970764) (lf 15504007331) (lf 15504007331))) (node (node (lf 48930482233365) (lf 3539301) (lf 48930482233365) (lf 48930482233365)) (node (lf 16040583343) (lf 900818889037381684) (lf 16040583343) (lf 16040583343)) (node (lf 1495239061920055308) (lf 1103486373316771876) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 13282196222757368004680) (lf 855766398881218582) (lf 13282196222757368004680) (lf 13282196222757368004680)))) (node (node (node (lf 10000343173) (lf 8121147447) (lf 8560181056392919564330) (lf 10000343173)) (node (lf 12819095707) (lf 918844284206678088) (lf 12819095707) (lf 12819095707)) (node (lf 105015911276715) (lf 1053962166686400576) (lf 105015911276715) (lf 105015911276715)) (node (lf 48933972369429) (lf 7674512142180183867400) (lf 48933972369429) (lf 48933972369429))) (node (node (lf 647179) (lf 3293463) (lf 647179) (lf 647179)) (node (lf 125906229502117) (lf 900803495874592792) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747289283) (lf 1026937270790029396) (lf 117111747289283) (lf 117111747289283)) (node (lf 120960977551514) (lf 6493920523659648335884) (lf 120960977551514) (lf 120960977551514))) (node (node (lf 117108257235091) (lf 3195205) (lf 117108257235091) (lf 117108257235091)) (node (lf 1053944578930204834) (lf 963856090218020892) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 57730333745161) (lf 134699570413580) (lf 57730333745161) (lf 57730333745161)) (node (lf 9003074085041039229092) (lf 7305631310497920057364) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1269787) (lf 3244399) (lf 1269787) (lf 1269787)) (node (lf 3959857203) (lf 1035926877858742324) (lf 3959857203) (lf 3959857203)) (node (lf 8117504253868195217548) (lf 1103509463195516966) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 131407411962027) (lf 6051252716781923729434) (lf 131407411962027) (lf 131407411962027)))) (node (node (node (lf 1237127) (lf 1941725) (lf 7674737351848366751806) (lf 1237127)) (node (lf 123705863954585) (lf 1026938371845161046) (lf 123705863954585) (lf 123705863954585)) (node (lf 35738356244535) (lf 8043699260418551283784) (lf 35738356244535) (lf 35738356244535)) (node (lf 52232775721031) (lf 693629115311538184) (lf 52232775721031) (lf 52232775721031))) (node (node (lf 927837191354318982) (lf 3211553) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 15503581351) (lf 963853891194765336) (lf 15503581351) (lf 15503581351)) (node (lf 8412670170696942895236) (lf 1035945570093285462) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 105784551419033653416149022) (lf 7453160222693544607756) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 7822230220957885309060) (lf 3457357) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 103915460059277) (lf 94565516705836) (lf 103915460059277) (lf 103915460059277)) (node (lf 1044949476249747592) (lf 1103512760522489876) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 128108608643239) (lf 7674737328758622568468) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 120409073868947) (lf 3408249) (lf 120409073868947) (lf 120409073868947)) (node (lf 1387137825643986964) (lf 8486466144289054965814) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14027448523) (lf 1103489673596534846) (lf 14027448523) (lf 14027448523)) (node (lf 62129856929895) (lf 1044919782925336602) (lf 62129856929895) (lf 62129856929895))))) (node (node (node (node (lf 548875) (lf 7584161841) (lf 765702102512386084) (lf 548875)) (node (lf 121506572230797) (lf 1008889888475185176) (lf 121506572230797) (lf 121506572230797)) (node (lf 12282388647) (lf 963872582355566650) (lf 12282388647) (lf 12282388647)) (node (lf 114912724066449) (lf 134703731163210) (lf 114912724066449) (lf 114912724066449))) (node (node (lf 1155085) (lf 3252619) (lf 936857580453101638) (lf 1155085)) (node (lf 11476983971) (lf 7895981166252251250712) (lf 11476983971) (lf 11476983971)) (node (lf 4362477601) (lf 1035937872975020104) (lf 4362477601) (lf 4362477601)) (node (lf 53332287348809) (lf 7674638242969750470664) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 14027071633) (lf 3178801) (lf 14027071633) (lf 14027071633)) (node (lf 1450121) (lf 774704905331245084) (lf 1450121) (lf 1450121)) (node (lf 127007486173379) (lf 1103464381204840456) (lf 127007486173379) (lf 127007486173379)) (node (lf 6913040483) (lf 8560054939110678544396) (lf 6913040483) (lf 6913040483))) (node (node (lf 7895918115861830975622) (lf 3490139) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4228243495) (lf 819754095744565300) (lf 4228243495) (lf 4228243495)) (node (lf 1053955576194228418) (lf 1103486373048336416) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1908841) (lf 738672808166719510) (lf 1908841) (lf 1908841)))) (node (node (node (lf 1089541) (lf 2023635) (lf 8560172046994641551398) (lf 1089541)) (node (lf 4228128799) (lf 954865384644313146) (lf 4228128799) (lf 4228128799)) (node (lf 1482905) (lf 1008922871206674496) (lf 1482905) (lf 1482905)) (node (lf 6107586579) (lf 6272523563778688778248) (lf 6107586579) (lf 6107586579))) (node (node (lf 112710479093893) (lf 3211535) (lf 112710479093893) (lf 112710479093893)) (node (lf 12148056227) (lf 837753101628162072) (lf 12148056227) (lf 12148056227)) (node (lf 8338874188302428700867) (lf 8265105231896812109908) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 103971162662587912732344344) (lf 936823495189987336) (lf 103971162662587912732344344) (lf 103971162662587912732344344))) (node (node (lf 7748434236364146507923) (lf 3440955) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102816082665643) (lf 7822320292945868685340) (lf 102816082665643) (lf 102816082665643)) (node (lf 57730333745223) (lf 1103463281961631756) (lf 57730333745223) (lf 57730333745223)) (node (lf 1876069) (lf 5903633724897170210836) (lf 1876069) (lf 1876069))) (node (node (lf 10330573011789929414664) (lf 3457383) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 62126769446957) (lf 8265096207105371308084) (lf 62126769446957) (lf 62126769446957)) (node (lf 114912724082829) (lf 1103496268921569316) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638257865) (lf 882787996242837526) (lf 15638257865) (lf 15638257865)))) (node (node (node (lf 11074117765) (lf 2023655) (lf 7674728336952530599984) (lf 11074117765)) (node (lf 35736342749213) (lf 109960223457352) (lf 35736342749213) (lf 35736342749213)) (node (lf 855787295844221082) (lf 123152819290176) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 12544182333624451366932) (lf 5682272789415183171592) (lf 12544182333624451366932) (lf 12544182333624451366932))) (node (node (lf 647215) (lf 3162395) (lf 647215) (lf 647215)) (node (lf 1368103) (lf 918817894920978456) (lf 1368103) (lf 1368103)) (node (lf 125907840344261) (lf 1053958869091172436) (lf 125907840344261) (lf 125907840344261)) (node (lf 14832853205) (lf 7453151215494289850380) (lf 14832853205) (lf 14832853205))) (node (node (lf 99516339658901) (lf 3227975) (lf 99516339658901) (lf 99516339658901)) (node (lf 26941055131661) (lf 1026906484464451612) (lf 26941055131661) (lf 26941055131661)) (node (lf 110514274869385) (lf 1103469879568367636) (lf 110514274869385) (lf 110514274869385)) (node (lf 1892455) (lf 6493992585651732906004) (lf 1892455) (lf 1892455))) (node (node (lf 50031738740763) (lf 3342703) (lf 50031738740763) (lf 50031738740763)) (node (lf 12550840499) (lf 837769593765707830) (lf 12550840499) (lf 12550840499)) (node (lf 8707854109071898083468) (lf 1103490771766001706) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1071986469458690218) (lf 7305649328194964455450) (lf 1071986469458690218) (lf 1071986469458690218)))) (node (node (node (lf 40133852209157) (lf 16577847487) (lf 936853182003937342) (lf 40133852209157)) (node (lf 123705863905425) (lf 123154362990688) (lf 123705863905425) (lf 123705863905425)) (node (lf 34638576148527) (lf 8265096218100487585864) (lf 34638576148527) (lf 34638576148527)) (node (lf 65427317907527) (lf 7674566185375712411656) (lf 65427317907527) (lf 65427317907527))) (node (node (lf 3288473613) (lf 3195173) (lf 3288473613) (lf 3288473613)) (node (lf 11879637157) (lf 8486511163792654336024) (lf 11879637157) (lf 11879637157)) (node (lf 47834058006599) (lf 1026940569861783642) (lf 47834058006599) (lf 47834058006599)) (node (lf 12913148743045081579550) (lf 6125012663782550487052) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 47832447000599) (lf 3244369) (lf 47832447000599) (lf 47832447000599)) (node (lf 103915460010125) (lf 900814491527741484) (lf 103915460010125) (lf 103915460010125)) (node (lf 50032947060803) (lf 1103478675795738646) (lf 50032947060803) (lf 50032947060803)) (node (lf 135805324288199) (lf 7674755343157132083220) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 981886983818403986) (lf 3187075) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12148170901) (lf 8486529194683838267446) (lf 12148170901) (lf 12148170901)) (node (lf 16040714443) (lf 1103509464806129726) (lf 16040714443) (lf 16040714443)) (node (lf 13503521126143666798638) (lf 7305676353091263610912) (lf 13503521126143666798638) (lf 13503521126143666798638))))) (node (node (node (node (lf 77978150488493595035746308) (lf 974947) (lf 8560081973902582349860) (lf 77978150488493595035746308)) (node (lf 103914654638221) (lf 810733703893778460) (lf 103914654638221) (lf 103914654638221)) (node (lf 16577454263) (lf 1053944575440011322) (lf 16577454263) (lf 16577454263)) (node (lf 8265082710607389065360) (lf 134704133816400) (lf 8265082710607389065360) (lf 8265082710607389065360))) (node (node (lf 42334217674757) (lf 3178761) (lf 1071965570348023878) (lf 42334217674757)) (node (lf 15235113123) (lf 810731500105793560) (lf 15235113123) (lf 15235113123)) (node (lf 5033730115) (lf 109959216758856) (lf 5033730115) (lf 5033730115)) (node (lf 48934106505241) (lf 855758701897170952) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 1543675923) (lf 3326257) (lf 1543675923) (lf 1543675923)) (node (lf 1044931881714614408) (lf 810733702350274588) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 8486430125394151096454) (lf 1103473177297993736) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6913024067) (lf 7305766414088694906892) (lf 6913024067) (lf 6913024067))) (node (node (lf 1253401) (lf 3318163) (lf 1253401) (lf 1253401)) (node (lf 11879702695) (lf 1026919677798383668) (lf 11879702695) (lf 11879702695)) (node (lf 1679437) (lf 1103496268653133856) (lf 1679437) (lf 1679437)) (node (lf 66528037642343) (lf 7305676347593705472022) (lf 66528037642343) (lf 66528037642343)))) (node (node (node (lf 4630585349) (lf 1728691) (lf 936839987864404006) (lf 4630585349)) (node (lf 6375596059) (lf 117656804573248) (lf 6375596059) (lf 6375596059)) (node (lf 34638576050203) (lf 116556286296128) (lf 34638576050203) (lf 34638576050203)) (node (lf 14295916691) (lf 5534689829625983565832) (lf 14295916691) (lf 14295916691))) (node (node (lf 918828891648401540) (lf 3326223) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 125906229436579) (lf 1053925882802470936) (lf 125906229436579) (lf 125906229436579)) (node (lf 55530505183301) (lf 963886876006727764) (lf 55530505183301) (lf 55530505183301)) (node (lf 1794139) (lf 1044909887320686600) (lf 1794139) (lf 1794139))) (node (node (lf 29139004497941) (lf 3162431) (lf 29139004497941) (lf 29139004497941)) (node (lf 129205167038635) (lf 918820093944234012) (lf 129205167038635) (lf 129205167038635)) (node (lf 57729796874309) (lf 1103473177566429196) (lf 57729796874309) (lf 57729796874309)) (node (lf 1603338648727339044) (lf 8559964871516177481748) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 88520954929289) (lf 3342697) (lf 88520954929289) (lf 88520954929289)) (node (lf 11216124826914795126800) (lf 8265105214304626065460) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 121510062301381) (lf 1103512761596231716) (lf 121510062301381) (lf 121510062301381)) (node (lf 61030076604459) (lf 891795195497594902) (lf 61030076604459) (lf 61030076604459)))) (node (node (node (lf 13221798021) (lf 16577781943) (lf 891809489148756016) (lf 13221798021)) (node (lf 35736342700049) (lf 963886877550231636) (lf 35736342700049) (lf 35736342700049)) (node (lf 12685107381) (lf 125351842578496) (lf 12685107381) (lf 12685107381)) (node (lf 117112149942421) (lf 7305586267904576503816) (lf 117112149942421) (lf 117112149942421))) (node (node (lf 1433745) (lf 3293467) (lf 1433745) (lf 1433745)) (node (lf 10847144907794593103878) (lf 8486457120597125791768) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125907571875973) (lf 981902374564741206) (lf 125907571875973) (lf 125907571875973)) (node (lf 15101305037) (lf 8559955859918876213260) (lf 15101305037) (lf 15101305037))) (node (node (lf 117108525670533) (lf 3408201) (lf 117108525670533) (lf 117108525670533)) (node (lf 1351106279510458380) (lf 1053928082765594652) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 128107132035269) (lf 1103478675661520916) (lf 128107132035269) (lf 128107132035269)) (node (lf 57731273252903) (lf 6494019607249497178132) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 87421711769747) (lf 3359091) (lf 87421711769747) (lf 87421711769747)) (node (lf 12282388643) (lf 1035927976698970166) (lf 12282388643) (lf 12282388643)) (node (lf 6376005711) (lf 1103489672657010736) (lf 6376005711) (lf 6376005711)) (node (lf 15906726117) (lf 855768597904474138) (lf 15906726117) (lf 15906726117)))) (node (node (node (lf 9740205143286557491204) (lf 1949886) (lf 891820484667686980) (lf 9740205143286557491204)) (node (lf 1008894837821505680) (lf 9060679792) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 11732417495893667069982) (lf 954873080219074632) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 118211661586583) (lf 6493992579054663139336) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 5435957257) (lf 3211559) (lf 5435957257) (lf 5435957257)) (node (lf 1450151) (lf 1026904285441196056) (lf 1450151) (lf 1450151)) (node (lf 56630687948871) (lf 1035951067651424352) (lf 56630687948871) (lf 56630687948871)) (node (lf 6510338129) (lf 693631314334793740) (lf 6510338129) (lf 6510338129))) (node (node (lf 84023517546404981246148614) (lf 3424597) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8707655931444491223180) (lf 8412670155297269645356) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 99740291179273090748661770) (lf 134700241453078) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407143526567) (lf 7010456384819777716246) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 18143888236557) (lf 83571943604235) (lf 18143888236557) (lf 18143888236557)) (node (lf 9002857884217955877012) (lf 1053942375879884854) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53331750395977) (lf 134703328460868) (lf 53331750395977) (lf 53331750395977)) (node (lf 131407411994831) (lf 7305793446681575456800) (lf 131407411994831) (lf 131407411994831))))) (node (node (node (node (lf 1597573) (lf 811059) (lf 891802892078989348) (lf 1597573)) (node (lf 8117288054694580748428) (lf 954857688062918700) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 105015642841255) (lf 1008916274136809536) (lf 105015642841255) (lf 105015642841255)) (node (lf 1008921229187940496) (lf 134705744511064) (lf 1008921229187940496) (lf 1008921229187940496))) (node (node (lf 81000834017446539126980612) (lf 3293449) (lf 1044946171204403274) (lf 81000834017446539126980612)) (node (lf 55528894275619) (lf 810731503327019032) (lf 55528894275619) (lf 55528894275619)) (node (lf 13624713411) (lf 963882478497087564) (lf 13624713411) (lf 13624713411)) (node (lf 53332287332377) (lf 882780300064096264) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 10403094675) (lf 3473717) (lf 10403094675) (lf 10403094675)) (node (lf 32438613270563) (lf 837755296893321244) (lf 32438613270563) (lf 32438613270563)) (node (lf 1646665) (lf 1103489669972656136) (lf 1646665) (lf 1646665)) (node (lf 15369789635) (lf 7674737324360576057356) (lf 15369789635) (lf 15369789635))) (node (node (lf 18143619768329) (lf 3391845) (lf 18143619768329) (lf 18143619768329)) (node (lf 12819226795) (lf 7822320306140008218676) (lf 12819226795) (lf 12819226795)) (node (lf 44535388872717) (lf 1103512761327796256) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129454227529) (lf 7674638250666331865110) (lf 62129454227529) (lf 62129454227529)))) (node (node (node (lf 2483200005) (lf 2007221) (lf 792726998811541546) (lf 2483200005)) (node (lf 10805829787) (lf 7516717067) (lf 10805829787) (lf 10805829787)) (node (lf 1414162721943142426) (lf 1053959967663112256) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14698569923) (lf 6124985639985762959368) (lf 14698569923) (lf 14698569923))) (node (node (lf 385041) (lf 3162391) (lf 385041) (lf 385041)) (node (lf 12148056197) (lf 7896107267041817853976) (lf 12148056197) (lf 12148056197)) (node (lf 97926681079912863791333380) (lf 8486511196778003169364) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1558297154224209946) (lf 5903624713299868942348) (lf 1558297154224209946) (lf 1558297154224209946))) (node (node (lf 46732801187861) (lf 3350935) (lf 46732801187861) (lf 46732801187861)) (node (lf 129205167022243) (lf 954848890426392604) (lf 129205167022243) (lf 129205167022243)) (node (lf 57729259970569) (lf 1103490769752735756) (lf 57729259970569) (lf 57729259970569)) (node (lf 125909316706469) (lf 693635712381304852) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 10805780629) (lf 3457387) (lf 10805780629) (lf 10805780629)) (node (lf 11879686289) (lf 1008905280631341108) (lf 11879686289) (lf 11879686289)) (node (lf 130306155323533) (lf 1103490771497566246) (lf 130306155323533) (lf 130306155323533)) (node (lf 1630363545428901930) (lf 936831191771381782) (lf 1630363545428901930) (lf 1630363545428901930)))) (node (node (node (lf 188423) (lf 1693419988264484952) (lf 96763332198448) (lf 188423)) (node (lf 87046201075363972919787536) (lf 116557293158484) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12685058205) (lf 126451891093568) (lf 12685058205) (lf 12685058205)) (node (lf 1098995421161226388) (lf 675614717204676616) (lf 1098995421161226388) (lf 1098995421161226388))) (node (node (lf 1695879) (lf 3473693) (lf 1695879) (lf 1695879)) (node (lf 11745419427) (lf 8412679151501408124952) (lf 11745419427) (lf 11745419427)) (node (lf 125908377182341) (lf 8486529212276024311894) (lf 125908377182341) (lf 125908377182341)) (node (lf 14832738461) (lf 6051207673089068548108) (lf 14832738461) (lf 14832738461))) (node (node (lf 7822122132367603810436) (lf 3342667) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 97318390292621) (lf 819749698234925100) (lf 97318390292621) (lf 97318390292621)) (node (lf 1044949476249747652) (lf 1103492969312894996) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 108203214782563847118798918) (lf 792714904183635988) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 120407060603027) (lf 3506547) (lf 120407060603027) (lf 120407060603027)) (node (lf 6863008549520194945170) (lf 900819989085880374) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 7449731147) (lf 134701986283568) (lf 7449731147) (lf 7449731147)) (node (lf 15906676909) (lf 7674737332057157451802) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 10268844169) (lf 991297) (lf 8560226106682844512324) (lf 10268844169)) (node (lf 2617548835) (lf 702645109048705048) (lf 2617548835) (lf 2617548835)) (node (lf 12819325103) (lf 963880279473832008) (lf 12819325103) (lf 12819325103)) (node (lf 135254360342678) (lf 7305658325498614562824) (lf 135254360342678) (lf 135254360342678))) (node (node (lf 9731940489) (lf 3326247) (lf 9731940489) (lf 9731940489)) (node (lf 1908903) (lf 1053925883205468184) (lf 1908903) (lf 1908903)) (node (lf 98531217821735768226848774) (lf 1035953266674679908) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 6510288929) (lf 7305631306099873546252) (lf 6510288929) (lf 6510288929))) (node (node (lf 118207768879251) (lf 3359063) (lf 118207768879251) (lf 118207768879251)) (node (lf 1433647) (lf 963864886311043116) (lf 1433647) (lf 1433647)) (node (lf 129206509478091) (lf 1103469879971020826) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407143297191) (lf 6493974572352735019030) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1279038238836817932) (lf 702645113813434392) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 34638307581975) (lf 963872580610555962) (lf 34638307581975) (lf 34638307581975)) (node (lf 101553310987325458780586000) (lf 1103492972668338246) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16040911055) (lf 7453376406470775062560) (lf 16040911055) (lf 16040911055)))))))
set_option maxRecDepth 524288 in
private def p43949 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10dc89b847911f2278c49c495f927e257a467c9ef119d43e689b832121f148162f585caa407021c07783530076026a900c117033205ca8ffc02909d147f6441825ea3f71c1430e51f980d2090420c818ca3ef090407351f5805613a28c8d191065515660258558916745bc16bc06105ad034645980d0a3e701841ff915ca3e304448f7c5e901cd45d68ba809ea3db202c30051eb9296225a8f4c3110f09479e468894ca3cb1d7c8f1c9d913551bde37b8602a2bb457406851e1871244da8efc11123b547764a6895b93e2256a8edc39501cd22b602e80d1115a27bc44b8075000e44ea8afc6f70dd5253e068915f02e922c606888ad116227bc4f18897129e01cc00484f8a3a7034445688b113de278c44b894f23a613e28ecc069072e039a8ebc5390bfd473e11a8089239d475602e91d3801201d28e8c3ff228d473e08d83ff23094736018809ea3971bc437651c9a31224128e3c0f50bb646e28e1c5d300ba126429684fa9137226c4f18913238547164b58600a387122c1dc48b7916e03428e0c0d1115a27bc44b8074a37f01740cf8174a37b1edc2bd51bb8df2435a8dcc533111f0174447519b833e466a8dbc8ad01a144ee89d82d693b327cc4ec8822a36301748d851b5a312244a8d9c0f300f3017403c51b1806a01c28d7c19f01e60e0c8a351ad80ba00dc29f8072a35712241dc51a98df2180a8a3c05d22d2265c47e82d50022001c8a3516980ba227c4639168a2bb457416d493b939624ea8d3c8c311a5452e00b80d12296222a483c997120d25264f18948a34b04748c94955927e255246bc99711ad468e8959196a2eb45d406848af915e03428a6c43701a245340e950d781a2180c86b88ac84b7462c12d51a180ba03ac04d8073233f4624453519d823605ca35ec6290dc21af2193c08b064d24b64f9892ca3370174079822d04b605cc46188e8915725c449f88aaa2f7040c1b4917a916b22d4068497593e625d28ccc3c707c943de1e3843c9203240487b83b4a32f0f1c1f149d38202274a45dc8bb13e222628cac5eb01cd23d607f88f4a327019c12484150319460e1e39182a32303448a58902a31f27bc480518d93c623e28c5c8e92313278c44d517f80c245fa8c3c19f04b5461602f80d122be05ea8c1c3e3224e10f2495c9f5125546064819165076d06f602381bca2ff00cc03848a593e22292899d133076d45f639b913f904644fc4ce517b809e02ca8bcc9f1120545768ae88f8a2db01848b6517781a202748bac8ad13de228a8acc0ef06a60eda47ac0450165224602280470449222647a88fd1112224444b895322b145ce45880d0911f034445688b11112223c44b894f22b3456403a517193c6253a8b7c8fd132e254a8b6c28305ad45ae24c86710a0145a6038800502e5459e452916593e224428b1c5e701cd45868af80d0a2b7456c06848c393c6230a8afc8c322bb278c458515b916643ac0b94915912224528acc00909f5274e10889d2917f27bc45f515780be00d4079819f22ab01c4898c0d12262225a46ac9cb11a943e687c83b4a287450c47a5153846605ca8a8c9ef11e923464f888d0929727bc4a5514f81a24536468914b93e222ba8a4c11d0319231646289cb11f5451e0b98071228b22fc8a1c9ef112d45064f888baa27f27d44eb513d912223f24ddc9f3137544ee47e80d1112222d289cc39f068944de14182d4a26b04940f8513381a2243c898c9ef1159274e02680b29127224c4e94929907a133436d865a912b22544945127a24e24aa897c291052620e2896c1cd03f944ae4f3891b93e6246a894c28b005924964fa8924a24f27d448c51258c4a1932891c16f080d276e4ed882291bb23744bbc9e912ed263e096812b107124ce4c7899b126544864b9898993ea262288fc1cd087d447635e8823131627a44ed511b92e625fe4fa897ea2330f9488bc8dd123b27a448e51158c521af2889c02700521cb2888c6df015209b4111510f852e0e841a1510d909a1a4c0b78672a2170e7c1a0461f873a0d0a30ac61501b2187a884c689220f188c3255105803600a42715103889e114c1449101873e0d0a1b1c28906c60d02341c4a50d0543fe2f684a50b2943f687e8eaf0a563a9a87ed0f11d6614bc7524001800e00041c182d721f70edc87cc8f521ef27bc48750f588b2114a879c9ef126d43c62a085291d5543be035851710aa14520dec065020e06f404250ed92a243ae4e588c4a1d3145c3b2876f1071439e06f802c85170a2c1468838a1cb01ac2f68514a1c72e3422c8c18a1c3048c32150df8dae172a86ec82d106619fa4c8c9ef1321436e36b85ce84f7034c06d827684eb09ec06a8274a1b304341e050d793de25aa86ac84f0f651a0e2f6858c8cfb1a0c417867ca1a71c0443650d1907e0b043a650cd893e4332867c5e900d6152c24e8516a19717a4865455980ca042c2ac8084a19b16a42f3858ca197154c30e42b785960adc01650c98fc220a4863c6df08c221b2862c6df10d9430e1d08344a1830a3c1a050bf8ae21efa4cfc9f3133d42f636b886ca17715c436050b98efe42b285bc60b0c26039a85ac12d03d542ce8598cc10d16336a859c6910d3a32da858c6350c6e00b2857c3c908ce10ea856c28f073a0bb261dc6290d75307e61d86910d2a307a61dcc1d0d4e30ea855c3af06a942a62fc85fd1949) (q (ReplayFast.packedGroup 6 0x18e436152cb848a04940f452c98fc2173290ec489045e096a8c1c42d0329189e11c83ff02e5051690e838905060174045803322fe045c44b8899110e45448c7914123c245b4195884b07fa0ffc38b9183087a0514497862713894b1e31c86cd0d854b1608f823f040607a2906c7d724194b0e0f481ed025a1b0a8c0c34d05024602960c24104f14afe334817aa57b00d403a52138e56484a95dc7750ef620e24c1c629130619d295cc6dd10d94ade4298870895312a42538838a56b255427c514d81160e2c8a6519181160e2c21b9190a567450c16b52b187fe467446282d4a5130ffc94452afa39e138a956c21710d94aae2f48516a55319a40ba52a7938a262c35d52a580d6039a951c27f2362450c16a52a18a9a145a94fc0670492039a94ec39907814a6e4288874a53300c429c859f252f01cc94ad19f01394a4e45089710c054a460dc8270a51f1f643e9528d8ff621c2945c71d0e89492e1c48283011601849255289822e05cc463913d23c147de03391f6a50f1c3c39c528581d600c40385283821a1862940c6b703a924161408329120a0aa293fc49509f148661248067243149f612e809d114a239a93dd1cf09cd49e61fc82daa4ef0e0c3aa88070fd9126e24d8944a4eb231416d527390161fba938c5430dfa01e4937d18b04b949b61e3843aa4d7167c04e526987f2121a933c6db0cb949962f48514a4c71bf412e51a182024682930c49d09c5497e2a38078a1f70e0c3aa880721f60b5a92ec175117e22e292dc67102f547164cd91c4a4b324d44115257804e0b3292ad2270655492e45a913d120e492a929c5970c0148f691e8486a4a31f4c38e872b0599493e24e851ca49b0a0c8a8918f24970b5419583f9244d492633292478e9e1472922d18900e9490e2f8849d0a2d487607a8381069a4872920c83f086148fe4468918a47b0e9c43851c7882a471a91dc5e90a3948e61249237823a063291ac3a706ef17c4073437386ee21a41b95233824624a28c0c38123020ca2918c49d0a9a139a917c04f02020dbc916c217016548ae3a184e69307260c4eb5229917e454a913c433090d48968c48070a447101444ac8951045488608285bb016d487e24e84e6a43b0a0401a8329239201c2480c08b069a0a04480521b876e482e44183b4a403451403851f9a39201d28f8c217043221b28ebc6d704ed473e25184a110710dc602783710b8602da8e6c071228a454a8e3d1930326049c22991bf890e0e9c8dec85110e146de4928918920b23c448251af8c4a12d432551ab8e3e00b28d4c19f22a5468630e920b0c3145be16d916f09f543e603090f892030e044805175810e45d289dc06122754576030915ca1d301ac874516b811a471a444c0631111455e116915691f3018447c50fd81ee475a878c5d7235127d61c291aa93e702348de49f18bca1bba4f7c38f239d27a62ee916a93c7021c8d049e18f1e43f24efc22d2401277603591f093b708b48df49d5845a46ba4e7c087239927362a190f080eb017403a407180ba01c203bc05d00ed01ce02e807283a702240e942d580c20b5204fc087013d028604380a08653022c19441d58112075227ec06309f913ee03184fa8137021c04d4577811a15da27cc06309f11406031850089ff018c27f42d980c20b6216ec06105b90b6e03082da82f7017c0bd417580be05d20bbc05f02ed05e602f817882e7017c0b94575811a15d22bcc08d0af10276043809c8657022c195457b811a15ea4e5c1b923f127164f489da935b27a44d6498193d226024d0c9e91341258e4f98962802f278c00b49b393c626ca478c9e311e122f64f188bc933727bc8db488793de221a4acc9ef1389250e4f78958926b250c49a49239286248a471c94311c523364a188cc9307266c4c1497b933625ea4b4c99b12d123864cd88e08937275424d49bf93aa26fa4d7c9d5135d259e4ea8966934727544d1488d93ea22324dcc9f5137126a64fa89a8927f24fc4e749b7927e26da4ccc93f1331261e49f898692e324fc4b84997932e27324dac997136923ce4cb88f2932b272c4ca498593962612475c9cb11d5222e4f8888a928f27c44a348ef93e223ba411c9e11045275e4ef8822928b2774411488d93ae208a24dc9450935005e44680169117222c00b4887910e005a12dc0f300ba096a8f0c06123c1454e08d805f22a548561159214a197042c865474790761d1a1fbc83f07ed42e603490b885db01a4176465d907a197228bc06b0a2d0636033818c8327019c0c9419580ce0652042c065010906460338190831f019c0c7474590761d123a6c83b0e991d2641d87488e9720ec3a54663907a198a32fc83d0cbd196e41e865a8cc320f4330451980d6146228dc06b0a3514560358514a34b06d48d250e5894a4392856c069215948661d39194920324041945217835609728a4c0670482452212dc25b00e145260dc818c8363090403381b122914856044811903ea074a909c729005948463ec886c87531ff41d4520f923e24364ea890c926f27bc49b8474a2ff03d48bf520d8e3a1f4a905c5bf21a5087e3ee886c836f019c12081b70319087610f886b043948263f08374a2cb0e1407c84890769240e8b28902a33b08d403083ff23391476035851ca40f230c49c5137821e186249ed16911fb265c49e48d791ae23f247cc38f046a) (ReplayFast.packedGroup 6 0x2a0e4df898c9037210c42288471036205c43e887b10fe2a0c4e18935189e310454e929b08ca31245ed86cd26a611f40e3843d18092a7694d91bd074e119451e8c5d17b61ffc3fa848508fa039c6308c05087610f419081c7039a2d9c5958461014e1b6498682229507313c6208a83253646f41d387e5147a31745ed87ff0fea121423e80e718c230143dd87bd0ae215ac1908c2716ce1b5c30880ab0fc2172a541d1bd0fca317462487f5258e31842b587ba8e632464491888d13da1cc442f4a27944e2a74541813d16792a7609b813f15a9289e54e8b1502722ec2501c9ff141604fc5014a17944e285c09e8a18944f04e409b8a26a23b0f240e6911ca8370264a0d5437909e21c2a1ac63110b220e291dc565247615a2a19c4b928631c4439a542f90b219fa40cc81910364f6aa16c6d90e0d50ae25b87a10e6950a6121937ca84f12e499c542590d2219c1118221009a02daa08c71b28214d163a3874500ae4d12275c71109d61eeaa11c3d3029a0fdaa10c711133a26e43dd541f8fce1c543dd541d898a135c016541b8402237432851ff803647faa0cc0510175505e388873726874d0c4d3541585720dca959d2b300e9504e09c93e2a8231eac3a2540f88ca21caa06c3891335502e318940990a219faa03c60d0e15501625d940393ae50064bd864aa7ff25ec4eb53fd8a1a15929fdc73727f3268c48f53f7878a04dc1f253f5878a0f929f9c6d526594fc62ef87f1132e22d29f7cf4103ee3b029f6c56d0ade452a778cedb1dde0ffc77853eb8e221cda9f4c5710f754f9e38883210f794f962b886baa247213489153e38c461a3432653e1909a05bc34681390ce6446e88d864ca7bf1c4419093dd8ae21f029edc64d27b30f949ebc92312f91d8e3b18838a7ab26fc49853d393461cd2976c5db25d94f464968926a44b489447453cf806201cc8cf89cea79b07e478053cba28a05ca14ac295052e20e29e4c08b070222d29e3d34908c202d28eec5db093214048ee857aa78b018413f8886a543127495053c38bbe12643ae8500a7831d7427f53bf8236253a9dec58f0b2a1b449a953bb811a17744cd53b9871e08f48b953b78dea1bf475853b584fe0a9a9d9c6f30dd94ec6123844b03d14ebe0869372a75b17c428d53ab872a0d6c9d4c28906814e0e801906920ae090c9c153a7823608cc02f88af22e64614445918d09ea0b72024c04901094a9695291bc991f1e843ce8c8e99131e5c3cd879319114e660339398a54b090c1388279237e1b641d388510e0617ac0738067254929563888738949b42b418b4a47949a291c25c8a54949b12ec25a8a4ca74b166c2cc8ecaa747220c68453a1910633ca9cfc97713794b5696a84f8a73b3b4c0d18ebaa737066c0d48fa0a54b11fc43887030cfa17ac952539980d619f29cbc5f110e14e5608781011da1102e2ea852d25d213fa201c4031036102a9c9c34d064d4e46405938f8f6e46029c6c0310b3602729c5c5430a723eba9c4c05302c54e1e3bf82eca70b1edc2bb41d38466046c0e953838732121a9c0d225114d4dfe8cf809a8fdf1edc3f7537d873e039a9bdc7d90f9d4de607a8070917714f432488bb00e54dde08b811b1d7922ee45d8142a6eb222c44c53738486039a4a7c05f129d469e08b81f90466074c8d38174a39347241935371869e4dbe1418326a6db015c016536b90ae20e2481c381076a240c19353698e961f743ef80baa6cf0e04140834d06514d962f1875309f54d8e40583b8a6c309140928194a69717b49a55161845a45840bc535f848e112c1cf8486a6bb112c88548df8132169c46f81fe86db0db408180b6a6b71c3c39b517d8e1e45f29acc6d90e094d5e36a886ca6ab1b5432d53538c721b120b3c11f03d105860b3801b02c14d464198744a69f18cc494534d8c66196a9a5c4a50a2d13ae39a89a113791386270801f09d54d2608280b6a68f01442d99345893e138a9a1c92307c54d0641a874aa67f092c382533d8d9e4cee319865ca67325d44cf8735103a192a99bc6330cc14cd616383f6a6672164342533189a6198a997c8330e8e1d1402b84a109c54cb6318865ca65713643a55329a24e4662993c33721e94c964bb892ea6471c743e653218da21614361531f8da64c6a98ec0830ad14c6e0f086c4a6331c840165317899e173a98ac1570cc146ae39091aaa62718cc3615311905e1b0a987c45910d94c36136826501cd4c2e0ac83f6a613054432e5307874e200a539c13f03fd28e653988831471236e49588daa60b0cdc3e753038e3a1d1a980c33708994bfe4b3898ca5fb0f1c21f52fb85120d0a97cc7110f814bde31286c091bf259c46f52f590a221e2979c06112a645c489e9173001a0b5a978c10101cd4bbe434886b0b89478e8f187609faf014405a4f7d8b22165424f90da9eef3ddc11992ee9eef3df47bb823b1fad3df611c8235047a3df2977c237046a3e9a976c4990a664bae27d92e9a3d601d2973c05f0ce227a4876817aa5cb00e402f80ed25ca277c45f88a2a5cb07ec04d4473870a122423952e3806e03d429f8074a5c31c8c3e652df870a122445a88fd08e54b76077859d007a027a96dc0ef0b3a00f48ba52d98db2089a96bc0370a4e13ec96ad1eb00e5413696990570a7a4132969c5270a624142968c04501694b3e1cd85eb100506de09281b6a59b))) (q (ReplayFast.packedGroup 6 0x34c035806900ce019402d8e411c8a38dc71f8e490bc208ec33883830a5e148c7268e43146e186453485970b760ecc1d78e2722ea0c2c01d8e3c842701ac03282131c8e3914724852f06223932723c2131c8e14cc29883111ee9391e0358f690a8e0c447b645b780d616dc7b98f668b6f01ac0328e471c89084e2db82131f8147ee37a8e6e8427147c06f80d3042647ea74fc06b00ca392c4f08e9f0a523aca528ca5120ea151c83c4a518a7a14fc84a45b78a3e037c069806b0b6e294475881bf29a21c1430e94baa9c7380c29e8df0a9bf149c2998531210552ee9db852d0a4e14c483e53b79c0214e46f845b78a3e16dc38294731f81392e2988e4aa5074e6403380651ce23abc72e86f90ce22992925d39900d6019c0328e6d1d4e4edc72b866914c93f061d5806b00ca0c447e089cd2496538c752524b8a5e14c47594fc19d3e392ca714e9f80d601944f08eb69c9714b429990a28b6f21b406f80dd01b6034c0df82790e064a0c3f083c08417147c7e08e4b29763a7c2db852d0a4e14cc29894df2496082c18890a28417147c293853129be531429994e714b621b410980dd01b6034c03383030622409c8048fc5006a03cc0cf822d00e22274475825d078211641b5820b1e5a07dc7f354e78622420aa6fd4df2101492e72594bb1d3e16dc92594e584261c12a70c2832275532615183e927034fe439d524b8a3e149c29894c52702492aa62ceb11bed4e0629885270a3e21b452d9080a49714c429985270a5a147c034806700b6009400c90a3206e385483e8fbf20b61c2c436830b01ea06fc3a094c320421394a6480350b2e1f842e18f2906a65384a6945b79c9652ec2db8e9ea2db0e248b64a5f8f6e492a52dc0df01a6296a500c3af140128d651a83af14bd298634a868914c1423e3fa92e0a01703d4035806920163c1c01a83532702273a2dbc51f01be034c03590931c0a14f42a19077211e16dc38282132989538e0358f6b062241542a19056a0bf429c188905ea9c328040b68a20842706fc010801907e6084c0ae54df804a006432c94dd8dae138aa6dce6529b311640f454d791de2442a6ac0d301be1862755ceab0a463a8274fd4bb1d3e392aa69c38304fe0d4c8ba809f09e2229c8c682d6a9a301ac0328d271a42148c68f54cf9a4e14bc69054cd94d228dc1d78a20a9971fd443954c9a90e1eca758c025003220f441d84e69d3f147c03580651d6a3aa429485231d623a7ca6485b7804a00642db865909c55326032806b1d523ad42918e9f0a523ac4694851f298f037c06d80d30e0a06fc1388213298b21b452dc5b90c3129460108019107e20f40b14a47948e294425b8a5aa8ef214ca3b45ad81be034c2d68618a987009400c84e70fba138a7fccff70a5a3fe2a60c83b142f1f7450b54bf81b6034ca5ec1bf04f152ee7e08a6d94da29ba525c06b00d240cc5259030a123407c2a1901c9ed73dac2a1854521293dae8468547212129b643d8a6c9ecf3d9c2a18f689c9701ac7258f6aa973147ca394f738a6214b47b84e4b9c9614c47b94e4b80ca392aa4dc85f111a2792723ce490a52391a7e0c6f11f82147c06f80d30c3a526aa5bc71b0e8d52d641f8a16a9375264032949b1d5d52ce1c791d09f83526428f8fc0a963019c7df80db01a6065c0cf8279200d521e42a9486a95f10bc0b2478b92360fa23c3c78b105a1e1aa56c6db2659526e353869b0d1e2984a4d8a6aa457009400c922a9f97003c2804ef39de63f2c0fc8efe9de707ec0fa8ef2a95721b40f98217013a3c82a54c8bf02e5529e0cf8f34a94b01ac0338f8103363d1aa51c5850f9952861ff838f22c152662fe9498a93f09fca36549d84664efaa4dc851290d38e643e8885148538a67148e3b1c4e07dc71c4e299c5238ac0fc8e629c5307ec0fa8e28a93321f453b5497a6ea01ca975c015000e4baaa4ac4bf128e2262a49c70f0e6952463ef886ca91f01ac033852d1f6e067c80152d7892a4b5a525c06b00d2019429485431cfd292652586870d362922525ca4b0d122992a46d23f07c54d0e9a1935aa91746d41db54899f1e39ec0cf8fea940f281ca448a650d522922a44c6930d2e292a503ca0f140e1a3c506548780d6019c3188680a90b01ac03380651d6a397c3358ea89f83019c035867d01be034c30e90a11f82423c298866b1491520e16e88c502f5520606d80d304f151fe48d83e4a18b0a6c1d58316942f117c8624a03942e280aa3ec6d310d951ee09e9199124225ec9f15479a7ae4662a3bc06900ce11f41ea8428a8eb1c6c3c4547381be034c30e5471913a254429684f9001201caa37c7c90f961e0a239c22f08e551b61c1913a9113222416b546b906620dc14c546986920d0c1ea946788b2113aa32c4950a4613e2a31c27f28c30e4416b545f89f6033c16b545d8bfe4916922896ea8b7011407f8084a8b317c428b54578b66515624f858ca8a7214c439545188b64312a27c6b903a9513611e839308f1512e119811b02f5512602f823b1169511e0808205016551162568838a8870e2416e544180aa159c272543f872e0d7c1478342a87b04a433b8194a87708e40bd420b8416059aa1cc703273242daa05c11f03e12ec662e87f518c12cf62f787c5095a163a58ad1bd25364fcc382940b0e0606c42108631107a19ec32d90cf0eea20e254ed30d2859) (q (ReplayFast.packedGroup 6 0x395c28f80db01a6009400c819d041e19143248e9909c60dc40a091d701410506032806b00ce395c0ce8131038a19f450640a1a98601940358d2110da019403580671cae045c0348e7f01b600848fd8175118e23f40508e6503d245d42198e95071e0ffc23c40a180ca01ac0338e57022e05d44609141114a009400c84e30b2e01a473f80d30112028471993470b7602cc7518ea506ce0dac2e98e8d14c203f49df40a1822e00e48d381f901420504219834b07c2118a1b8c51f041e1914012801900d601943248e9909c6165ca61869b00ce395c0ce81170262037401181f30dbe0dc47198039117216f473282250466116c23081750682230474288a5013a02840778f32917301940358e33026239b411380ed1ee516f6032806b1a42081c43643718a3e009400c84e300d201ac0328e7f00ce395c9a385bb01623a8c752808d139a174c1888e8d070603f44a7822d046639b4a238e64841f019403580671cae067409880db0042492c45c8e3306e239940f5820f040a0714505932d14190dc6032806b00ce395c0ce8131249622e47198d2101a600641b880b501661f8445e85bd1432298c0e6930f146128663f094ad14b207349878a2e8b7b01ac03285bd0b823a9429a8e98917b286ca568a1886e3019403580671cae067408b823302ea23048a088b91c6604c40f98143008200fc74c8e7906e207145058a0d0dba4cb21b8c0d306e201940358d2123e122e6032806b00ce395c08b88b91cca08cc92e9214917300e4032806b00ce395c08b80691cfe036c01081eb03e207cc0a188b9117a22fc453862702ea3a5405e844b01363d4c742524b80d6019c99e867d14ad485601c81f9028545d606d802122e947ee032806b00ce395c06d8021047208cc74a8e6522eb081c22181e89ff7009400c86d529b93dce032806b00ce395c116811700d239fc06e80db00b63dcc12e88e911ce230c46889df0c4e0fe474a84870866110c90a8e649ee701ac03281fb1c66036c069806b00ca008400c81f303ea536c0594f6d83f649f2754c06500d6019c72b8ea90cd23a9a7b3c8330cc13d96347869514dd39be3ab838301f24bcc280800f002a51b2735ce6b1cde14847364f5b9e3621b27a9c34f1e670d4474683031cf13c6e06f80d30b7e1862530c38314c129a62908e5a948f147c5234a6187123a0a524c3ff13a928860cf8a07a4de01c2500c89700e127f61a9809e8b6f09fc16a45ad864242ba1d9c0db004207c422d81ea84e725f449183e8842b1b1c35c8a62842723244cc86ec8417084c9cc851f004a008400c820b0dae1b6436a84e304e608540b2842f02bd09ce5308a570d4229aa10ac06b00ca39247b485271ec9082e28f94730426082c9cc851f00d6009401080190b6e0ecc10a8273249616b484690030a72523c37c9075141e196427186df295d16b628f806b00ce292429e854320e63ed432c866914ad09ce1d982152732147c0328273149214c429486670a46295c32c8e9a84e73a7c9cc806900ce4a0c29690371f7e401c0cf8e3f0622416a10ac0db01a608540df82728767008400c87090db21b540df815e8427082c10983b30b6e16b44fe8a010e06036c06994bd250528064fe93990a3e019429486670e06281c53281bf23f527f603580652732019c7528ea71cae1bcc334870314c916b69cc806b00ce16b44fe85431f6a068c3348a0d037e29ac38486a714c927f60358f6b1496019c84690571f6e175c1c1830b21221c0ca5f90030df227f48ab45ada73201a403385310a5a40dc7df905b1c7e1c0ca5843b38426082c28f80df01a6019c02d83b3297216b429385330a6253145008a211e6a3e847d78fc529ca03d452d830b21a63e3c30c8f83006a165c2dd823129a63baa510c51f0416084c1d994b90b5a149c2998531140253149cc8a2121063dd48308a5b29ca38fc869819f2011288610585ad0ce2147c10983b32972149c2988a01298a4e6406d80d314d23d7c7b28e3f14b6065c0cf830b1e9209c47a890d308c2085c51083531da529a611d851f0a62149ca62939901be034c02d94e50c32165c53492d301ea38fc037819f06163fec80d91a129a63c6a500c0691eaa40b4a728a688b5b0ecca5c851f00d601a42d690331ea614f4a728a69205516b61058213076652e428f80df01a601ac033805b0b5a35d47db8f331f3a14f42a394e501ea0e0c7d48fbb14b60c2c86986191f163e042d48035035608c47d980712776225a2d6c213076652e428f806b0b5a3d6c8268dd9298d16b6105823b076652e428f80df01ba034c035805b00460e0c50081a3033e3da4701900329ca434c52d9075234216b430c92c91e4242243ec85dd06864b6c51bc34f2089280610594b9273228043348a05946e21fc5354a018a3e01ac7b48e0329ca1c1443681bf140a037c06986190fc228045094e3f8bc2016c11d867113f638f607a83831336253c44b800500e10ecea5c83b30426082c9cc851f01be034c035806700ca539471f8e911d4e397433886191c7a391e0328d2710d938fe10583b3042638fa722ceb110d9390e297853b1d3138fea7293990a3e037c069806b00ce019430c8e431a423a3472b86691c7d390e069851f01be1864a7280650cce148c53494d11d164e6471fc86d1c7b1f84a664a699d62296c43643b38426082c9cc851f01be) (ReplayFast.packedGroup 6 0x16f41aec06b0046027404f81f913fa0d2c1a7835d1f9e4d7480645bd80d6016c7918f1d0ae708ec9dd44b381ea00cc035851f00ce3edc2a181a90a8e3ed40388fbb113222941fe8ee529aa165c04f835306163e2a1feceb101be034c00c91a10b764f1a1b5c35304fe0e0c1b588a711e246349da82d507c20fe4218436b86a6026a1aec06b00ce3e2c80c81170c4d09ee0a280a1041601ac1ae81d300d604c428f80df01ba034c011904d29721c04331939904f63c6c30c87dd0fc21f641a194cd06d6289450f84b90d1241d21b5c06b146a1a2451b8f2084f7074c019806b0a3e037406d806900ce016c82680f529c60dac7db90330336045c8bf8383112e226445f88cf114a189c834827b21a645d48498fe1046e02248a9899b02ea0fe437184870866075213dc06b01be034c30b827b0b2e0ff4a55436b81ea00cc035851f01be034c0348067035214f47d4902b022e45fc44b8899117e22941b5861704f6165c1fe81f310da027410b8f1886d701ac0338fa900d240ac313906521a645d483b8fd9046e4aa20e9c4b303a60c441b544b38622126e28f806b1ed6296c528440186061d1a1aec35d0a8614f4839435da0ea14e484641d38622074c1d5824b00d6147c06e80db01a601a403380211ed612cc24d8271032e43641ae8459085a07a424384011eee151c81a8fbb208e4a24836449b88c2126a259c0df01a6434c30e449b81ba034c1e0440180d601a40338fb71e424e0c81980eb049d074e03581d306220db21fec0db01a61b7c8eb436d9ed616ec528436b8a3e01ac7588e07043314fc6f841d38a3e034c0358019016a0db405b821908c221b441e883b1d62291c6f84145814201ac0a281d31fe20dac035854720050dae1889004849f08e4a5941d3841601ac03381451f02045c0348fed02620284a5280db004245fc1c18897231e22fc3138ff503a607cc1278eff1de64ec40f48fef08664dc2127c20b0142051403581d303e604c4a5280691fda45fc44f8915070603d4069801901660d2c90d41d380d6019c7c08117026252940348fed22fe225c45f86271fea22644779141114a03d4019851f028619140e99001049e3fdc29f84b50966401404e8eff06163fa49e2808d13f216bc7ff424f80d6009400c84e30b2e16ec04e8efe83a701a40358fed01ea147c06e80d3004a006401185f50a7215147fc90052456138c2738fe90b2e1cbc13f809d05523bfc1a5834d0b8202cc7f7834126ba116c110414584160284035806900ce03cc0d2836b028a074c127822d1f223ed47ce949922fe2274475848f04c1093e050820b034a03cc019806b00d2019c12790311f6a415408b917f112e288445f86f113b63d94846424f8142082c0d280f300665264503420d8c8a050a0e9c36b1f8105161b580a10416069407980db01a601ac0348067004200640f981fb03ea05148188fb51e3e3f7c11680b303d20d2c21981d322f60d7c80e9043236209fc1c491c883a7008406d81e90866019c0358fb500d240c482a844522fe474444b9067231e4ec49b79042828b082c0fd81f301420694079806b01a601a4033805b003214e42a2820d028a3e447728fa91f7602d405985b306960c447d98f9d088a02342e9917f112e227c4cd8915049e0ed20a2c36b149608b4105811703e6008405085390a8a08340fa81fb034a03cc019806b00b6074c79283111e2211148bf89d523a2225c44c840107fa3c5c45f93b113b63c2c0458145041e266c31585730e32126a0e9c1d306d602842de80d3003202d405987e101b600840f586d100d616cc9db886c8b7b034c00c80b501661f8406d802103d61b4428f8e450b891116035802107060e3c1c4904b276240f2106c1f503e60694079806b01a601a4033805b00323bcc7e88f791fb23f8c05a822d0b663f74188808d0ba63f548bf83832261074e1b5886b0e160dac10680a104160694079803301ba036c035806900ce016c0388897117e233c1b890311f6a3f7c4ef81f503a646741fc8433090e419a1b8d49914d90836050820b034a03cc0358069041a0dc411684451e3e3c1c2a28f2506223c444ea83f908860e0c8e88f168887037406d8443090d111610581fb041a0dc411680a1034a03cc01980db00d601a40108479293240c42de81e9088a110c8219067071247422dec06900d640c411681a501e6037406d802308b611841a09043071247448a3926920cd11e611680f314410dc6105806b00ce3ed4772949906e1083606d80d30042006410694d901650dc606e806b00ce008c0fd8a1d08b611841a08a231f2e0d3c1a88f9d06063e2a1b5c06b00ce0dac11682311f710dae28f80df01a61874050820b034a03cc01992250de2028410581a501e6036c035806900ce008412e81f303f60dac7838ef31dca07a41b88443088a3c5c9448f0a86e3036c0f9802100d6082c050836b1de607ac36681fb0a3e0dc452d8f190a7a3c821b8c06b1a7e21b21b5c1f300d6147c0698019016a1b5c2dd85af06d60dc46f88f5a86e301ac29e8e0301a6006405a86d70a3e3d6a1b5c0d303e6006405981f5034a03cc01980db00d601a4033805b00420d9c1b7845903d23f747e78fd31fb23f447bc84972362045c1078898814301ac032820b1d520284753414183f60502107c08b0506222a0a0c0ed01390286032806b00ce)))) (q (q (ReplayFast.packedGroup 6 0x115c2274a23892a13f2510c1050171287e1a69164943b17bc1d087c910052226975888894330a0ca214a1780a60592509c623141e1a2c88d4a1189762952507c68b0c4619d20b6c16d279a3f32505c6d50cb9282657b8acd09762b62502c79f0f321e8c67f49e1940a2782503c45306b6440a4e6ca051d66273475b4a059c963daa4ffc7910f3e1e7464849fb9916322464245bd806216f24fcc5430dfa180a4fbc8c502f1277e13f838f05a923c607f92d0918318cc36248bd9072473c45cc7270059221e24e92648aeb125c2cc85748e331daca2c462b8f924ef230fc10b0aba021230bc28f0c3d16f6075937f00e115ce02185370e6612fa278d2b7090d13be092919289671f6439485830f99126e019937887670a1c1764213866e0dd2106c38501fa204486b420b84fe0b5415588ef11ed028634686930d32330a02dc75d28c10066033851f0416028400c849b0a6214b47df947300ce0064050820b093614c47e1851f00ce126c29885271f5e3fec382851f093614c4033852d1f7e149c7d78a5b1aee01a47c985331f8a0c447d0820d1dd603ac01980db01a6434c1858f8f00b609c40f9836a80b7019c034849b0a623e4c2998fc50a4e3ebc1858f8f04fe4e6428f852d1f7e0c447d08383041a3bac07581310b7a3ef424c85db011a00cc02d819722fe225c4cd8213046e4cf41d98f7a8937019c03281310a3e397429485231cb639542de8e5929724e6472f866714d6019c0328e5d01b6008435086ad2496283453181c50d7209ac0f58e4e842f229c47882a88427016c8a882d70e9e13cc10b89fb110e10bc09a8212888b1b6c33044438c4a192a200c0391ed90ff647b82d686e30c44200436388820d8a1aec22d01f2253a168c327120e4f2213dc3f926bd0836758820c842f295c2798a5c842728a42798a2a81bf190c41c40198416045c0508069003214c4296819b01be3a7c81b831120b645fc44b88bf03a642820b6c1fb03ea3bda06fc0df2732082c00c819b014214cc293853100d240b484094e71c7e4b4a06fc20b0262037c378851f014200642988527298a066c08b85bd041a05b40508533041600cc2988069214e40e4795909d20be021c24c917f112e4f14185902482db08ec2f086710426074a06fc0df1c7229ba06fc51f01be034c30e806b00ce19f405080190a5a14c40b68671214105b643e8a6480330064050866b2732281200cc20b022e0284098851f00ce01940b680191ce2071411682170baa13c427785db1d5e284450681751d5a521c46085bd1416229474e84b5008228240a085af1c69085e0b68065041604c40338019038a27dc7388d2700d23a04050851f01be034c02d821707f20ffc74b835d05a23adc2928e9d0b7a08347568e35093209ec0fd859713fe185c96c844304390d76032820b0262019c0e280a10a3e3abc29094991d3a283c7fd870a85a308b403480651d02045c1888e91070603e4168421793ee08b40328d27022e147c02d821722b603ec07680f91d5e38d4748820d1d3a14941888eb6842f01a40328e8107063a441888eb714261e8c50a40198a3e019405080191d5e148474e82171ff61c0a168c94f0ce2521210bc01900ca0dc475740198a3e037c069820b014205b430e811701b6034c032802100321bc49cc8eb50476178433881d3141a2324135899914361b9c35b81eb1cce07e435c8e351d5a16bc05a416d80ca349c050820b0262036c0698197033239c40b68e9d0a423abc13c82710e02198c9cc8eb50ce2295c25a813d0972294c5148a1714cd05b6032820b033239c40cb80db01a605b413c4215905e20dc214416d8a3e3fec0508065041604c40cb81991ce2085475785d51d3e01a474080db01a6016c012801904e207cc10b8e470622530c3a08e910cba4cb4272838301fa43242cb85c3299a38d40b68087007245da10bc1f30baa01a40328e81022e037406d805b0046085c103846108b638d47338341010e00e407882331d0e0e24141914d274e49a474b421580ca349c06d80d30b7a296c75694811ff6434c9cc8eb50ce209c410382151ccd09ee01c8087022e08b40a080ed114e228c461801713360b440b9420d94b6037c06980190b76185c9e38ffb10d9074e11d81458ce205d2050c1450142082c28f80df01a601ac03381d304f608349cd90570a86151c82a90590c3201ac1fe8f1101d600cc2cb835d06db2264038435d81d601ac0338f9d00d240a40198021114a027404f830b03e607e48098fd506a2111481e92a327620ffc825420d8a3e09ec758814504160284019806b01a6009400c84b30336045c1ae836d07fa292c1c1917f112e22648a8914111de0c2c848827f05ae1d3c10685c10b86126c273872f05520d2c95680b28937083426c87b2841b034c0128019016a138c0f9820c86db01ac28f80df01a600641b68f6b0936185c9e390d286bb12cc0cd80f50262147c035806900b60d747b585bd0c56151c81a908b070645fc44b8573213118ae0cd80f500d601a402d903321120e0c8bf88970ae6424a2dec025003216a4866933d09c50d76259819b01ea00cc28f806b0b7a292c8bf8897113222fc45288ef061642441ae8f1f0a863c821aec27f004a00641ae83530b2e0aa439784e48b7b037c06986190b52165c0cd80f5006601c444b8899117e2294185900b0706) (q (ReplayFast.packedGroup 6 0x320a228c45b089e11441ed80dc97472e8c5d48bbf0d362ed25d1cba31e561a9c5cf4ba397461a845d74fed95e62b2434d8ada9eef50d47bb8fed280151169cf844ca86b511ca22943481bb03749dc5447995e330c34a8c6ea88b1a2c3508c78a88714543c3543599061a2466e540199721a3c63b53e183ba440a9ecc7150fce1ef206ec0dd06854e1e22d9387089e4f361218220974b1e8c5d253c7a73e113a9e0c6ab0d221a9c55f53bf8c6242429dcc45b273e00b49dac1dd22014ebe22d931b03ba4eba9d9d3b30d321ab463c53b395821a5456e53af88b64c6c96881d9031d4e9e0dc92d0a73f0f6c1ee802ca7371c8414c4bd3908e21145e95387844208940808278a7070e541a15379874221ca968c3d508fa214c96884289c8f11347238838a6e3127c2c7536f90760f6c3908838a6c7215c174871b0f5a1e129a6c7890f0a4ce62f885149fff1f747ff532390761f74a284357811e0d5a98dc3d508fa113a886c3d508fa11324c5c8f50ac522f642788bc9303262c4c0910c9a03127c2c94c939302262a643cc930f3a1e8c6434c939a021e8464953198d9e4d3298ac4d90cb54be65c091a117d54b9e38a8cfea5b7215c969c72710714b4630b844ca203114c880844ea2330f1409b911903fd4ac64e189c111c625a495852c58d9e18cc32d933d093e015427252c18e420ac43a352bf90aa20e2958c0990b4a07fc25881310cc14ab642b88bca55321fc619529987aa1152944d43128022692941c62524fb188c66b527199ea221462c526f89763f7a935c05709cd497625d9338a49704040594c91904a209c3c14c898ce23b52536c86714da3224648522d86324be2915d3d90ca5446e88d89a4a44b07942408e390d89485e1e2923f27e9485638a91fb878a212c44651f18e9a1d1c26e9318a3af0384138435d822e0d728bdc45b03c245ea525d3d9149547260b7897d119a06b28e2c855234f143433d51a1878a0a8c1f1519d809e02ea8c8c3c507c5299e369845b14cd45fe255944499b31a2c34e8cd8a2f71b14414886c87cf248c1f35175878a0f9a8b0c6210c9945369fc83e6a24f26944d3892312f6449c1f351318bce1c0a893c8210ca1448608280b4a23725ec329510f8fca119443b50f18c82079c36250d78bce163a869c47d2193214c43a50c199ea1a1c67150a78976441a850c8550f05427625285ed0b1d42662af804b0acd296e52d887496871a2c5a15093a1ea113412381eaa123214441c508b8f3a1e7c64a50818db6136c98a49a1937a2684a185077a58a1c12527c019149d24ce499843ea0cf419c440887b1985419e660887d19a1417e82f888310fe41964428cfaa0bf417c43e887b189d417e632888118a1413638a8fcca09700a400f8162a08f26fc97c5043a7ae192a81ec02703e140e643f8c608c1f183c07350358c7600b2818c1850cf940ae13180e6a053043c1115025904a21c280ec8550cf54066893926ca0271944806c97b134940162f783a12009402e427878ca00b0d240158594a00720cc416867a9fff133ca084ffb848a3fde09281ea9feb279c48d897507ca20843264ff1a73e19327f7c2bd0e993e764258f9c9ee71a7c7b94fed8d221a9c6364fe9a1c220e27f0c02d07ba278631e8838939b27844e64fdf8c4a4bdc890864a831318f40c493329fbb03f48e24fd9904a21b27eac0e104f13f4e97e9127232d3f4638a92589f9f13cc3af4fcd938a26f43e04fc39f86220c4428bbc9f872e544408b9a99f33f0c442888319f13f0e626888118c13f06267874a89a313442e74fbd89ba3ee6164874a9f6f2d6409f8cd09f3b27144de4bcb9732220c5e54f97847e039a7c8c05f22c13e2e49690ae9f031a6c34e8c8a9ef709cc3294f79851e0e741a44f778d361a743438c7e9ee71a6c3438abe9edb1a445684f6b877e0df27a9cf530de61bf46cd4f65937e507a7adc69d0d0e2eea7a9cd990df23872799c82510e93cae34d869d17513c9634e869f15413c8e3c893429e3f03dca2e4f1d846a453278dc0f724e13c6611a91909427211450949f981ee27e2315c5ef0c55100607684009e2f03dca384f1181fa4d8a785c06127713c1e07992169dff175c9d9440b81ee102a77bc23b25cd3ad61c792b0941f211450742138fb6084a758c10d258127f601d89fc841f01841074a51a9be2942756c237289d3aa641e94349d4708ec95f4e9f84d64d6274ac03527693a1e2f193c0991f1e4c6474e8581e249aa73fc399275d39e631193e09cdb03c494c4e6781f643c24fac0f913e927ce2ef89f293e308f44f849e980c627a24f1c03113c529be3698a6e8aeb174c2ba41418072050258ac851162939963c8935a9cbf0e949c34e5b820a4f1a4e7c0eb139d28de1e78a369c971f5c9914363873e0d8a723c7c7221d39161ce90c09c7f013c1664e39905e21d2719c5910b1e18cc24f8660992316442c7802b09564c6c1a34c898bde219c4388877105e112c3624c85874221da37dc75d1111097644e88eb0df60972537c1e10d8d29b6434886714cf0784532c6c5106e114a531c08901164bf2530c0d701b20d0c015858e94bb0e840734a5b9062113252cc2a306b1294e40f83e2949704f49f14a4789624d5251bc457089922c64588003001e4b5251ac101245928c697582d8945f1c743eb8746945745140394a25879e) (ReplayFast.packedGroup 6 0x417c36c845b2a2a417c5f5837787aa0f7441888370db2116c8de929b08fe1204224911106ee51de135870486ef1b640c694390d0a293c1bb523f88ca4a6a5f5c3d5079e0f0c41b905f263e2fac9d0517b9106318a5f5c4ad28ee1b643888beb2a8a53d41359407247e45eaa7ad4f507c60f94151813d152953d648c888d103248fc09e8aba97d7335c3118beaa8ef32e45bd8ccf17ca32ec31494f49f9f1f9c7e753af9852220c65652d18db2116c0ec8c85287100969688024a74f2e341518bcca747545c221517b98963194612862522f54e869d18c62a5a3417c94d90d325a129de4418a76a51309ac94452d18db23a7c382928984da4a928bdc4b90f3e4a22485c45b20be078488091110046039c2be8a6e804b417c36c845b004a209443687e3109e214c42086e125f25514485923f18c61c448bd523f87c2220c91f517b96d22f746328c5f05460f14821d13f1cc9242e37092f92a8a554442790431106242c6315043a086076622d848103b2113a821ca771fe3417c36c845b190a2fe6536870292171c4482f845b0db22e746328c5f0f221f9c9448ff1096212e40e38c2529fa18342b5917a804b417c36c845b004a4e84aa2890b2aa22fe49d792d1221a11f49d3945307420d0c00e81b50e164d2496c4bf9a8ee2e2c6558bf90976410c8d054778e223f7c5b88c9f27722f8a485c0252742417c22d86d92aa2242c41f95149c8f12e4635490b97563f7c5e54025a7425514012883f095a242c4418e4703b248fca3b93b4a9eb1c449dc523f9a122e34675953117f61c4491f53b9909a54a2723c88308b64c6c5c695310546247c486954c9217417c9d09545004a20fc2568b69186e290c6318c4305461c4448581d9276a2f747238c64a76b417c22d86d9275e443423e93a728a60e84536870a9c8f290c22d884d078a2514a0189a3097239946128c5f0c1a3214aa4490b98862da422d931b2a9a2f74a87890a895b2e744418bcc804b4e84aa286e120be4ed422d94f5004a391c41c847d08fe1c3425683e12772220c5c68bfb19d648fca9853b98e1a2da46328bdd1486310c151884d078a2514aa589a31cca317a256d55108b6417c9da86e129ea0094723847f107207649d095452a16220c53b8bcd095a29b4a9793b905160fdc101942caa1720e4386845b20be391c23f81d9038e1b646328a4318c62e742568a6d2a5e552c9dc8c5f05161e443f383f7251253f4104950aaaa330dcaa7c88319a14e8637092f9a742312a5f5cbeb247e4be2642c47f190a1132aa6c6e120be116c227910108a64444a7a847f0902008c18c937d10c229b41ac808f10e217bc86f554ba0be0764536954990e250b43ff930caa8b18943148cb8895b473c2569544aa5f0554a974e479c8e21caaa3c2030e1500960ec845b105e190c01291cf095655149bcc47f26f21132aa2c6d914da45ee2e38205285929b6308860901cd1b8682f845b0db207842279101244a29bc8bd847f004629b488886e101cd540e41b950295072a0c85d55438d2232c2a8cd51907c5550642a883911731c9445c552b908e54aaa9fc72705c61e22a9ec4c70cc154ee09884b10cc554e615782bf005954de286855eaa6b18ec39292beaa6712a43425531979a46845fd4ff1879e440c22983f7063204c47f8552f857e0fda4d0c9a12a090b461c082d0aa5b03f44058387226554ae1e2888d28061cc44f283e30e66217aa94c2a3291b0f14a46552786321f943de55258d4a1a2c56e5509933e25d49f595090c994f5e9eb8650aa4721341e289d698d312ec25c8c68aa43188c3889402aa3f0f145254a11a01a28428dbd1b707c9547625a8faeaa3725ec2215519a7f22952a8bd00d14a94bfe97f85a0aa2b1f8c436551381a2265437353b588b6009c9da523f909a0f1491f5511878a04f41f2550f878a21344e2550d838e088292bc05324ad542e258856b0b8d5426098829b07ed3fc67f89504aa0f12c439c55058e221ef2a81d081098e4e7aa80c3c5282f0a8ca0b48cb9236232a649c1b503720882370c57d0d8d1af60b7884d0c521b8435e8c930ce553fe284867c8c1f181c30754fda5ee2a0c3dd54fb80d60ddaa7cc651201a50c29c3c5710b4148b60f093869fbf15c425d84431fbe25e40e389bf245a114a4c0c629130153d68808453004e53d24c0c6e113021af2a7bc4a90a3953d60158643052953ce806873aa9e312ec94453db878a18949ed54ef8bf21682a76c221044653ae0268162a9a321243119402a99b53346368693157931e6a688c790d1a2b02a74c6a918ed539e2799094a9cb04a40c854e3909e21caa6fc0e30c3528de2328319146d537631d9090a9b71ec4a6cc2c10e91535631d8838a9a7179c2c854d18d121a8c56e54cd8d1e1aa456854c782aa0b2c1fb54c5a90a530e0288224a97f135c3a44a4b827a292aa56c4b1295952f631c8838a97712d488454b98f363172a58c7e510e1526642a9498a95f14342b354ad85361d22a55c71b0e91428628690a0a94b215ca4cc50d0f11523e44689c5123225844de83e3290f16941a887c0a90b08841128101016d520631290baa8e7007401584e2a8e3012c18b536b90761c6c9b5546185861d32a2ec4c90e953cae7958feca89f1a7435086a515812f5e423884317ad511e39082b10e9550d626794018f621d12795c69f0d46))) (q (ReplayFast.packedGroup 6 0x558a58ac6d516290dae075836aa7db02349f654a180c252829f8c08d27e1456e02f915aa5bf08bc96f524d87360f028e3c249238d43e61c4924c8b930c8c87c45c78b92219c2e352d58a7200dc0394f1791f62274038800705ad004e0cf8f170a5a43ac4ed8013000a4b52a4ec0892939566e36a870aab331b34383559780aa44140af559584a65612ac9c04701095646427880110e5563e3a292c12839563609f9198ab171174436558980aa138aac3c10f2329445e89691172331561631281390c9a237489652e58bd621c25ecc87f17b13fae7f58f511e064b947c755838f9e39143c6551594a23a74a8a8eb6ab030bc4214557f9e565402abec82f106204baabdc71b2af3215c174934caaef03fc05b55758e3e132c3a2503da07a30daab9c1a50332394aab8c72105620b8414c556f91a22262ab6c6a50d422afaab5c77d107155a63128650aacf215c3c455658c6618dc0f855638e420ad43a34fd581ae3f52ab0c23f03e1557e1138223023e4e22aaec05502c55356121821ca07f2164a6a503d984a1a24621435586420d5280ac45b1561403e26586350cc1278642a89e09e2740f41a04f0d9e1a40fc789835120293c36807834d06a63c32807cf03069e403a5b6c1df16d954c61ca8344a88754c4a21555b864210eaaacc245031d3a1601e8e84aaaf0914092818c9fe3091c0f84cd799ae3fc46745555893e00b2a53c5930e3e127c3a54f839f063d24a538e48aaa705d4005899aaa9b045c0ba4f839ce239740d28f829ce306640cd8e70aa9717c43425549873e0d22aa3c7b7065112ae255858c83af075c1108241025d4156338949ca09f3a3c827852720a954562928ea6a4fb551493e8cbaaa17076c36253c190ae3cac41c53b3a7824ecaa81c1291071540642c89e0a9d31d1c41a871f0e420fdca66c149005952361e883d300593cae1eb8f2aa4430144910532396de2e1434d8b7a9fdb038c28b4f2b87b200b2560cac1157a1aac6374ac18d4a1a745604e3d80c238f2661cf2b1fda53a46614a99a8460fdc1e8802c8dc32a64370531790b218f41ec8838a5931b74858802d02961972840c26b0e113dce7b994cc9163018c45841218242048c41c502b8fb621b278cc0d901c609e265ac6df262d09a6134902a990b1b7c9644c7b8da61b0a639c1270d012fe61418f1895c717dc5714b6d8c821b12532c461066e2db40f086d314c92db6991871d0fb60cdc3e787d30bde163424f82bd0e952b8e25a869b20f92b163ed846115631b6443646e18dc230da54cca990d162a643528ab2954b4c7c53783778c7e163a06ec37701b92a8e34c8ad8953330ac34c8ab0951f3344581868d19d51b86621868d15750dde22d83d520be443423e945303b20e8437040dd804a0ddc06e4a8b951e1a843528a8a951f2dac3568a8c94671a843568ad086ef417c36c845b14660ddc41e8b152a1621b45518a99154a2db43568a8e954b1a5434c8a8a95332a645528c7b0d5a2b8a552cac50f421ab454d950115492b1643f8c1c95331a5434c8a9895471b640a8826b2102198a54ccac7158a2a8c6428a9886ef28cc82f837725364e642408bf886ef1b64639826b280e0dda639cc7316e72dcc34586a5151d2dce5b98699151931ce65a8c73270321fc6154cb58d161a945718ae515362a94642c79d2a0131ce34c8a4f90f62b62519c3cf2702293c5199514949f116c82f86d9079e0764527938106ed293e3818c85273229b2494c9290d421a2c63d492998e61a5465a437790f621fc6118c410d1230d206ec02520be116c49486110c12183452780dd06ee076464280e681bb417c06e89290c1a1b64a3b8fde925353f482f40dda0be1b6406e88371252196c527950281bb523406e553190aa1e127efd5511fbe2b243448ae6aa5f2aec4418b02aa532dec5bf868d15294e06a85905e9fbf55443468fad99d63ea64418c429cab4e041f144519f5a39542968fa8804b0094228905f0db220dc32e81511fbe0f54218551b97b22adc0b78c3ea8571c44a15445188a2009441e905f0db2116c43687e32a2a542c51955178f261e745e35515a0be076406e8bf988fe2fe2a85c60d29fb1b64381503990f640e2840c5b90e152e66135870a88a3417c36c8025107a116c43687e31732037441b865d0cb6420426385b92a8e114206ed05f0db2116c0ec844d0dc20ce41d08873105e196c84084c701b91b863708bf89733417c36c8025107a116c43687e3291a20dc5cc865aa91b120423f905f0db2116c5fc802322021c141018663099a293a5fcc6d917f14ed624e8518a5a31c443dd47958f2a341a519c01910fe28ca7f8c571193d3f7e012845b02b2417c41e86d910da1f8c3318b998b721c0a5b2c9e710bd1cc6312862319a91b860118342804b00943708837079e0f545b2887f18664c7c3984b658dc20f541e78837004a2d9443f887b17b62e6c98f8b670c4a31225b2d11100491cc65cc8c4716ca2f6415183c50c4a211c1f189210e62546a5b3c7112a551b863708ff1004a53f443f905f1036076422d8b9b186a31246308b67147a0a8c3128fdf0e224e8ca468c2709722f6c61192d1276953f643d80249fe3009482f86d908b620fc7f89514a9eb21fc43d8b669fe321ec43f8a3d03b23fc261cc6250c4630e2888c87b1c8f21fc61a4beb8976391a012c0251056) (q (ReplayFast.packedGroup 6 0x219441e83c5080a04d468b87551a5a0e841d38491089a347448c888d0c8e30dc2338c0c826b065c28f803300ee22744c286b10c8e04d40b44405904a0e941d1887282d3020c0988b530f221c3c0b483c51096147c0418a6b085a2d4c3c8870f032e2194430888d13b224644938941080a43ac44e80771a2e0e5c1ce82f11a3634641ba8d15069a2e324a0c083032e1e3c16787570eaa0ffc4a081b91b3e08bc2488d2d1c123c6c0798e1b1176152c6fe4491907e12426cfc83f0922367a4a0c83f1afa12461cd9643053646420b4c3c51096488c4ec8927080e05a40e2824b078a212c3c782cf111a319448c8941232243142484b5390762d4cb32c88318b12d4e41d8d0494d7098c5a9885d14d5598e41d883d2cc61e5c3ce8cc4acc720ec41e8ccb998e1e4c6655659904a20a40c1867e96a7209441485090cf529ae04182632cc21e3c09888631076219441e883f16a633245e2813f16a209a411381c5030629ac0738505020a02a405184e90ad12d4e13196590a1214142868b532cc32094414806700d61a025a9d65f104a20a433f81830f1e04c4431886516a61e440739661021e0414b315661810615a407396612cca09a45ac566590c62194b31c22716b1598641d883d00a213a40548b5896a72094414867f030604c4431883b10ca20f46668b530c92039ca1c8269044e028c0548cf71ea604142748df4acbf20f441f965f0f22334409f8bccacbf20f441f8ccd027e2f22b2cc825105219ea673cb530f222d6266dcb2d027e2e72535c26910c6219411380ff01cd098e3c781311076209c412883d107e21745dd8cb919c629ac09e813f15ce2d1c66d80832cb2098c675879119ce5974134850b0ace561c3c1565d904e2094173965b90021e1266dc83b19c631fc3cf8cea9773336c5dc826b027e2d12b2cd625038a595e216936095bf1a9456f5655827a2c0a5c9c83f15fa04f45e440ff820a03fc2b34ad190c62a6e3098a8184de1c2a514c83d107e2a6c540813f15a1286e41e883f14ae286c09f8a28964b20f441f8c2b172604fc59256538cd619a470256518e461fd43e752b9907a118495c564f824200b2a07c7e5281d593602680baac971f7c16394b6ac9321ec5785647857a1f7c3a353158db64c52abfd57f005959162c28a6eac870c5c0418430ac83213c3fa8784ac7f18e4255563d8a92255c2214fcf8f323f3ab1dc23304563942b1cc05d01ea0e04068563790ce21a411154458056008c00e845b288946d68da91b0abbb1b74aee5577808a55dab1ac04f269158ce9f986d500aa196a9f2c62927c958c64428602a4370d4c077918d1226486ab17c7dd0e9958b608f81230d8958ae36e8660ac530e84ac356278c1a417ab12c86510c60882777c1fb03ea3bbaa00c7d72801588e6738afd0d1a3332b10c38f05b5587e3ab95f6a2df1d5c1c7916eac3b1f241a146fb8bc61beaa4ac037092e1674a4a961b81d601d27a3c3a106913d0e2f4851a9e7f1b6c3314821904219d26bfc703021e1c12698cf3f1afe07ec6984f3f83f207d46994f3b9e763b32479c8f31d853cf67698f3f03ee3d2279dcf4703ee3cf2479cf3b03ee3d0a10bc03b06a6085c4fe48a991e622a27d0c03500e5394e72981ab033e3e82729ce5303423a42b0cc0310135585e08d8174ac2b0a541a05613848e112c96156118daa1c128dad1b50769583e2a58886ac1b12642ed84faac1700c4039560581aa038c30c55738bce4dc2798c01b2c0910f61e4843c9c833cc4ab98e40ac1302645f156078e7e578a481c281069a240a107c389041d24067638ec112023b12b02c02909c9580e3a7960184fe0b5aaffc5590e15498e07d9262aab30494aac55fd808e058aafdc5ed094a1472afcc75528c623fc4db87a4abef4bcc27d95f5801e57ce00a913aab731f5cadc55db8e36576a1fec5e50fe5083e10783fcabe31b3436255ef836a57b608e8190abd709240c9547f827a51fa898d1310d8557a609f93f4a91703d4a458074abcf015c8fa82ccabcb174c30055e380ae0b32af0c45707ed577e04194ae96eb1c942888788880b1014204823902e92a4641b88310cfd2a365ba8a910d3a2a32a94cb7b170a1a7c54a4b758d561a945ba4b7396e654a2aeed0b10cb5576e3d68746abb3162c36155d78c7a1a02aeac77f0ac9574e02b9554a78f019c9e381250059574611f810f22c5573e11f81e8a3db03f48f651c180ba4702ae6c7732541572e07e83b70c0225c448b45738b3215caaa6c23b0cd25532ae4c5e128c9571e1ce80e6ab8b176c24c84f8a52f14f42ce9296ab870d141a082970f99570637a82311e0d56fe2f385af144202d400f804f0426163a45dc033117556f61198174a4b708ec92d4f31834a067c79853038fae1ec498155bb8fb61ec438e82bd0e8d56e638e87ce91831b3c460495792ea255aadbc46510e956d607a8074ab67227403955b1905e4c7a916c6d3245956be0f0845b089d56b63da8802ab57066c0cc8e72ab530f1c44655a7878622329bad37500e946de1e291b7081156963388012a603116498055a38fbe56867b3874aa60b1f6c982559f87420a54a344f11870e3c42642c0b11909501e36b9406a6131b7498454c788be531a7dec7e11f7940163e49004a6571f74995421388b2084a4fec0ef13f95676366935296db1b4c5b655638fbe) (ReplayFast.packedGroup 6 0xe609a883b107a11ec01c807b02822504273849f032e0c5418781c305fa06ec7038e111bc636746e38d7b011a176c1c1835c828300e409a886302820c540e18dfb0a4614d47038e190e0a432a357cc37080321ec61a4141807204d40a083151bf5050623d883d116500e623d8135107a222c0a0840109362cc40cb888b08f600e40a08401093601dc44b9151129620ec41e87b305fe0c2c188874f16ee22cc3a78df11b7a36a43b58b332c01126e29e85431be9100623d888b0282065c09a883b08021abc29e8dfb0f661dcc3b5830b06221d3c6de8dfd1b52375ca31914309351abe23d888b028204d441e8b31032e222c23d803900ee22744c2889722a210042f481411076219441e88610f661dcc3b5830b06221d3c5d48dbd1b72192463a8c1b0d5e0ebc3788b6a975320f459982d704fe22cc6d44b3387220e0c6f2440188f6222c0a08039032e20ec2008077112e252c8a88b330f660bfc18583110e9e2ddc6df8dab1bb22e8e13f8ba187060b5a5bbca2309fe13f46de80cf002a0b5a599c135107a2cc66fd88b38c9259ea200cc7114a1050601c8197104a20a42588401028206e433f888716ee2cc444b8531117e35d4aa68e04828320f441d84e10b76165c2588197116614c45998b771b2634fc44c88a502812cce432883d107613842dd813110c6089c0e285a90b2e065c41485e9110e596438286c30c3a3fdc0748d3100e2226444e88a511d6027469995c11a8d22ce432883d107613842dd813110c6089c0e285a90b2e065c41f882900ee2ea444b88991296229445988872cb21c143618ba31fee2ccc698869d165d22ce45981412ccd22ce69f95c51a81100620088b30a86383c598c825107a20fc41481b90d023ddc6368ba104d604fc5984e0f90c6209441e88290e1619ec7bb48b3832e00e4258840116ee225c09a8e011c3214c44594401907a20ec2708597032e04c4431886510c220fc4a080510b964394707870b044e2e8c7a98b330a86365c6a18e1704621002599cc6f027e2cca707c825105206e433f4b77907620f403b80710a8614c40758e011be259cc69f48b3a2a2252c41d87b30e9e102cae284ff09fa033c2f085e3002a0b5c4598e1b0eda3702459c83d107613842d48e0e911711ecb3b88b31a3e192468a883b026a34ac3d9874f0072219441e886105fe0c4468b8d1b00c20e0c13f82d711ee23fc45289552cf259f429a8d251116342c1be835313fa12dc5bb488b8bd2218c082861d0c3216bc691808d092e222c08b8d0f03721c12b3ec83d2cf731d443d8c7696d72dac30e861501560df2b3ccd1f1a4231c451148b3acee345423d883b026a34ac3d9874f107a13842cb82ff0622345c68d838304fe0b5c47b88ff114a25544fe8d0b00a222cc9188d20acef04d4b3ac30b1a5522ce41d883d1166148c2948d1f1a4a59ce2dd84e0916720ec41e8a2309fa347c24984e6807304d441d883d005e001c0198039008200fc6958d1f1a1634543d984e124624d1c17a83070e9e16ec6908d231a2e346c69285db070614a445984feacdb47ac03b4f539ea659b46cb567190c659be385905eacdb1bd437e8e16acd716cc27440ff8aca159c07f96698b763f5ab33cd932b8a3652591c87f164511ee23d965790c62ee6382905e9727152c2a88dfa964b1c3c8fd4a1b907620fc5e2813f16a111ee23d905e916320fc5c9447b94360dfc1358ad10106147c0cb813510c6209441487030c1a2c942ab854b1fae34ac7038d491c4619ec2f080eb116208dc11d823d1b0e35ec6f792cb08f64d82592c8630e06183450d80e50106147c0cb8135104a20a459286491bf6347c6fc8551006619ec6f880770bc2225c4a588bf2b8a13e4aa68df3092635cc2c696570d892c96431870304d61bc4041851f032e04d441288290d5e261444e96670aa219ec59288831771599e6fd8d2b008201da50dc26b04ce286c43190b70e052ee641e883f177232da50dd66114352ea641e883f18ee2ea409f8b34a647218c7c0c2670e0931c66388df10a620c5468f4c718a4614f418a8d2097272eec41e8cb9027e2d1a131c83f107a2e8c41d9323054633247c08cf4826b04d41314ac38096487a4a0c83b107a487a131c83f04c621742488941192e2ea409f8b35158622046414ac390c651da4a0c85d0d3712441318863107620fc34d8941178a33d409f947716a125062488863107e1e7c5e68cfb027e51dc5ac4491907620f44a042639076098c24886a10d4a2b1c3ce8ac2892320ec41e84910d5a1e8456a4491907620f4638879d18e9098e41d883d0922098c4a0ccc919a21e7c63b4263827a098a248c83b15f22c0c3cf8ac884c720fc55086a3175104d6131883b107e04d424886472cbe25045c9565f907620f45a95223904a20a4120867ea34f218c38246479076598c352864715ea43163cb8af6997f32fc3558ad6928325045e2879117993c6e41e883f176a2b6c09b8b4095df1a743528aee9b3f2d0409e8b188c8f598c3ce87930c8d33de34e86a515e12d4e6648a6b99a21e44666494190762e4c09e8b030d631e4457c46478d4a2bea248c8251052469a09ac2630f1e209c4128a6b026a14341738788826b04d442e840598be220c6834169910a33da09ac42d10ba2d4c3c8965f17f62d4c3c8883f179a020c4258a6b085a2d4c387878f1056))))) (q (q (q (ReplayFast.packedGroup 6 0x1754b5684f92d5f199c76a56ada2e225bc4a9913d12a22654b4285d51daa199c37996ab1d8e0c1476082f91d861d5c13f82d701963bfab55c0fd1022180ab54c34d076d47763a987b723ba5a9e3338ed2ad4b53dc76656a3847e3afab50c0d9073e0d6c1e054e181165382b4fcec52d3b4d7c75e569b85b645748a8800314015a6600a805aad2f26cc76b9695061b0c34713569581fa0e4429686faad273b2cab9c5a92ae559e605e875522da23fc49f968f0f6e59e47675691900e1d5413e800d05063b141cf834908963af476a85e5046e5a32b47c8070eaa0e0c3f547ed900e1d541c1968d011602240068ec51d7a43ec16b844b073e0d2c47f8345127e1ed43f6568d8706018489d88b5293e44cc13e8283132e3b041a58ec50fda0d8c9ae910b0f6a111c88055178eaa4acca8b567984520334b3c85f52d164e54b35d66b1d7d5a2e2f6806b100e1d541c1937d1d8a0a0c8b690fb11fe45441a6893f112e3b043f687b5213a16a476592e30612389ab3cc8070eaa033411483831da226cc766806b0bda1294b448ec92cf24df4762916d11fe25c449f91ed0fda165c3da858ead1308f476a56799da226cc76685ed00d6201c1c196790eaa033476a823b04623aec75f81252d124ec4762916d11fe24fc3f8568981ae09a427752b3800600349595687811a174c45651d19d764e748e84f118c061bcc76949b3ad0e3c4440583870ea617544d989c70fe126ce40587530a5626cc43f87a8ad0f1d4c1c3880b0baa243cb18c9590fe1475676383871016175407e852d2c623b5cb438953113e47549b256878ea6265c3f85631870e03f429686fb1d86202c2ea82f51d8200d403a889f114224544b8963107715a162948ed28c3f0924b41818d00363b4c29485310a5e3b44713861f1dad5a0e0dd96819c4e59fe2988ed2acfb59ac75f91492cf70494b3ccebd2cef08dc76a566b84623b52b33c05b1d9927261c985d90a2a145c332874f1daa3b4c11e87f11dfe26544e45661900a201c7688ec707322772a94c6651daa18742f2823d23954ca699490f6a5271104230910a8ed3176407b880b252601e23b1c7690ec5542e2a68718a89f11840538226a7d3197498481669987330c74e852d20f9330e29085271d5d2b066618ac1289e1ab43538ad2a30f1a943558cbc945b28b45794f2f834606a40d58f2e9f1303cc8c34ee388b24fa276fcedf06a20d347714edf9dbe0d3c7c44cdb99b630da546ca8d2a5150be33c88388317062ca174f6f8da6542a2ccc5991ede167476845998b3e16647675649886e0caa922c0f7248a552a6b5cdb11ad636acb248d50acb308b43358178acab175437e85290c05579610895e4aca73894703875d1b8d59263358038ac03015c27453cf81d64f3aaf2c04d02c955b6028883b107a55b2ac9c05502c955b624f966aaa971664af251f5907620f400e91f4aa2f0e444564d798cd6199c6bc4d759aea380c6ae965300713826a8b87550eae3822a8bcdc90ea636faa87c0391a1922ae4558600a7df16bc84e494180a225023f7c38d0fdd4fa687a824708994e0641a83ef07da0f441e984af00b200b29bac12b03d14d460859592a5a71c549f45183a3060712965c099027e0802911c6230d1619328f8c6250272193279ec05d26e905b60b68f3ca18f134c9a893549f8f1b549984f4f900621c27a0c351069e3d3a79dc7e1218d3ce641888350f053bf604c85a69df718a48fd4ef3a7de3ce273bcefb1f8e07e47a04e3183f23bf2717cef31e7538b67178e771c5a0d347184e77869e0d4473b51e785fa1e228d3c9b711fd44fe1a68ec69d073b043998eca9ceb27a48f38eac9c5f38bc73a83531d05432e31c86ca9fef1f748f84fb9a6964aac2e54f67805600a41ef4f538fba1d12792c6290ae2543c4de87ba9e371b6c26c8f672655385e42792d29c1f1c74014833707ba4c1490690f50bde079c2c64d478fbe137c7dc4d33866e11641098c7186f6040c05a4c1b88ba0ae41ba4bc38f5e43925e0c83b104e20943d982fb0f19293e6958a4f1c31273e8cf89ce9753220c5ce435dacc20d725cfc83d107e2f34b2a8cd080f714b429c807a96ef21ec5cd4b6b90f62ae2598c57f0f992cbe965867e95bb1e343d94a578f262bea03dc07b1c0d293e2968e06942b545c5e087971785283643d8c409163552c438488b8626345216cc0f701ea3772130c27f05b1050643f8c3c826b01cc8c58260807322c409a803902821924445813d142a1a743508863104a293c56e956d141a1c14381887510e209941d390b6949f218c41288290cf6293c5c987032c91293eb30883d06ba2b0250aca15145b22045814a1595ce28541ae8af2940716bc08285e70c31222e41f8f25111628b45dd835d177d222e352888a9163280c458883d20cd280e41e966114ad22c641e835d270232e223dd1a7244622c21aec863253646f43818705074e488cac341418072218c41e883f140605041ae8a4f08f63c6c35686ab16d604dc5978b3116752dae41e883f1406218c5cf8b31175d293e01c8a4f11152cc694d8703090a120c85b4a4f80722cc441e813f149e3c6a598ca8710fe29fa514c70f116744fc39a48b190c650e2445c83f154221ec54f447b907e1a9409e813916310d7601c9240828320f441f8a2911621a9459c8137175901ee6fd80571281) (q (ReplayFast.packedGroup 6 0x389c0798ec905ee3b1c40389f512260bc48c491b11d8111de0798489127a11da1dcc8070771036e07180d501b6389c05f838d07260e1c7628ec91d8e50a412482471d7e3aec9bb8ed5033e0bbc760803500e2225c45f949da4ee276aa36d49d24ef19a4769523580d6039c9be837f07460e647628ec31d8e022c141923505ae03d4a3688ff2cf224fc2a292771da21edcb458eceae330e442e887f0acdb1d4c299966d09fd5c5eb8c877f2e2d5c66332802b2e265c5e6448eccae2717c428e4013871a3b641c08ec70816004ab7fc533019e02fc1bf84992e261d3c17683b3004e3b0401a8075112e252c27c86652dfe5c561248194ae2702fc97680352dc95afe05f837f022247644ee85eb0bce3b3476c8ecf0ea60be471382ef2d7e3b02518c5330eae28c2b88c2ef1d815c3e08691f68def175401a85452d5a22844b880f71daa203437b570d85f63b1ab85c3a50be2200aa6bc5551dad45be17c83011d8e26cc76b513f9d8e0c4c76b4ea385fa0836769970b1d860c5476b810700ca5c34765853b041a3b442f58ea31d9a125489f8ec528520e8476491f71daa3aec2f083ff22dd44fe76183151dae3a8c76687572e1a3b2c29d916d11fe2554b578a229d4708347688553227d0836b86970b1d860c5476b810700ca083476685f11d463b14a6b80e723ee090c11f8ebb1d923af41ff88f8a9af5c2c76183151dae0e6c76380fd10220c2414183891d963b047418043069a5aa4a6b82a8a27f3b0cb858ea31d8a0a0c18a8ed72e1a041c0e18049010a3b04741801f005e51643a7916d11ee23bc154830f227d5c2eb85970d83863b4c02583151dae041c04285590a9e3b441068eccae170c5476b8ec31db23b2cb868ed30a760c24b85570d862a3b5c40396b2ae173b0474195f8a4eb49d40bc57098a3e14fc28b849d1d953a8e2f8810700ca50a41d08ec901ce47dc1c7823f1d763b541ff93771d46231c89e85b72dbd3a8e7518ed2a46b1d5c3aa8ecd246a3b624e4ced91016039428689c885bb08e402f83ff290645cc8c2918d00220b72a41c00b001a520a4e4c51113915c1e045828328d9512e1bf839707323b0c764828307fe0b74462944a9fbb202c7ee57059db25c0e2f28ed4ae035bec12f56c9845a08bc8a1cebb13f3108c764440b8efe3b343b68ed701d2036406a80d70816389c08581072db23b4475f8ec710220e041a683b7122e25c4b64440b85020a6c3bf8ecd0eda3b5c3a780e901b200d4299807525da225c44c889f1d9e463c20588ef122a3b1c1c0834d26ce0aa41db87b51d06204424f8ed10b52163a205c1111da2102c2ea85d91d9a1dfc76c440b821a3afc0888ed101d2035401a874f011634bc4fc8ecd081619948a1838b071a3b2476c87770efa540cb7fcc891d75540e211819522af049ca81514380ba455c4cd8ebb045608bc75e8ec908464d824fcc10d1d7e044476880350ee63b5c2a296ad0e9e225c450915112e23e84761877f0ee63b6476b880513f23b4a7d0c28107120b5a212c111083f5bf47684109a28601d2009c1111da25bf407481091c4e0444768810d1d7e5bfc761819f045a00d404580d901ae34bc0098ecd1f420bb41fc807122ae225c1c588bf1d9205e420f84250cca53da009c10d1d7e042471381111da203a464480129f4303a40848e2702223b440868ebf0056067c11680d90a2e147428f86651da63e8476a86fd112e264437656ff81160e248ab96fd8bae3b52b7dc197033e5be60c68ebaadef199475f96f59da61bf476a85d704621bb2b79c381069a489c19356f1a3aa389ab5ec6650ce25af20dbc23b046e08c475d8ebd1d7e06dcb63d6c71c4d5bbe4a58413217242b4766874f0eda13fcb76c5331dad5bae2a380f5112e25ac03c81ab1d7e4e542eb86f32d5546ee2eb91baadd3147c0748ed1272a042c75f8e271da65b9e0d58078adcb0bc476056e38f6a0d22b70c3151dad5b7e1848ec0adbb25444a990eb227a05d4b6dc01105ad554e4b7896b1186554ab6cc0650212039a8c1c18502fa01b406a9182adaf47f473356d588665b4e0f981e8ada308bc1c2899a830306ec0dc8180ad9f450c16d51df87060e2476391df1d89060620c8ec31c4e06140cb83f9018217447698d2f083a104420a8ec903023b442ea85431d9a01e4a7b88970e9e5b420c0c18502fa0604b67810b23055b3e0c2818100ce065c1fc80c10ba23b4c69781bb1c4e106420e84111d865b3c76694f709521d3c932854b0aa23b2c76b91ad112e5b468a89620ad9f030406785d10a62178c76c80e707423b1414182d5228601e29b6d1cf26d95b360348d2f236201c4760802f050e00dc01691cf1d955b2e20c8ebaad93595476956c588463b0ab5ac27f0706175403180fd0bde3b54767808d2d6a3afc118917322e25a14b6256b5811a175403196852d6a254c8b8913d22e60b5411d823707f23aec0db8ebcad8f5a1476380fd006a01d444b894b23aa3b642f78ed51d9e5b16b5395c4ad87041c9ca8e272d0a5b0601a96acad7f00d497656bd832a3aeab5dc5d91db15ae62f08ed4ad6f004416a56b5ab8a5ac6b538ed4ad5b03dc03a420d820e5a1403285d500c65ac400784991d9e5ad4b5685ef2d6e1d5c76183a501ce08a41218ed51d921bcc10696b2ad6f5a142ea96af09fd5ad676c89b32d670c3c76356b1ad0a) (ReplayFast.packedGroup 6 0x3a8c75f87191d9a079476880db1d86038c06a85170a364d2c00f849d094e199476785c7010a02349d2819703063aeca508ec9048e3af43658ed50d72319a169c5ab01b63b0c1c782d31d9243bc8a2893c8b571d3c38c8ecd01c63b4cb9089ef1d964a8476b8e83000616aa4f7c0370b55239e04680891d9e3af4afd824725351c660f28ed10baa1c6475d82451d7a022411480db1d8601841208ebf01f60924764838f01a2265476a8ed30cce3bfa38cced303ca3b442ea80db1d8619ac38c8ebf041a08fc1218e271d7a3b2407b89ee8e330794768822901f61bf40d088e71192230c4b888e923fa59520f2c7191d8e07944efc30f1c4d239e0d080db1d865964b9897248e331c6476b81e51c4e3a8c75f80db1d8608a41c180f911ce147c2a98ecd0eae5ae4afb48e783ca389c07180d50c3a581436b8ea30e091c660f283151c4d079606d8ec300c208a40f28ed711ce3b241218249048e43bc75f8ebb1d7a4ddc76a80f30112277c8a98ecd0e323ad487589db0cca0c444438ec71d960e0c01b91549d6b079476b88e71d923b5487782491d76091c9bb82431d7e03cc4ef91531d9a1c6475e808901b63b0c0308229113a46c47608eb501a11c662f285dd1db21c647674eb581b63b0c1c18eb4a2a7239c76482471d7a02241218ebf01e63b541248ebb26ee43bc0f28ed701b63b0c11485e10ce2074c71e90eb1d8e22748d895bc93bf147c2ab85511d963b3401b8a2b03a5239e0f28ed711ce0c447634719894a1c62473d72113be3aec1208ebf01e63b5411484892c3a5c844ef8ebb04823afc07982451d7a022476a80db1d860e3c030822911ce2394475917913363c5cb8185e10e9e3b64b248ecc93bf5c8406d8ec307fe0e3c0f28ed713be454c75f80f314924a8ca4e55bd860e3b024efc8c7227a036c76183ff03ca3b5c11494b313be03d4a4ecec11d6b0c1c76341e581b63b0c0f280f31d7e090411f82431d763af476483ff2e42454c75a88c721d6001c89e889d2e521d3cb1041e5a93a036c761822903ca3b343ab85332bee0e3c76490ef2e6245168a2807883cb5c840f250ef8486092475f819f1d7507960f28ecf011a52747698e8381b63b0c76a854700f2225c8c488bf1e163b2412482471d763af433493772b79079606d8ec3293a08a4877851f0a965c847658079006e225c44c889f119e251c4da84c11db216ac1c483831d8a3b1c3e481e5259d16aeb9080db1d860184114915501123af412282472e5513061c8951683cb14343a7854b1d963b4c28f909d21fe165c30685ab1ffe07941448e830f4e336426041e58d6e08a40708349068610cc0f28ebd0d8a075441b811b28ce092475d50ef894a036c761878f01c60384697934b21ca43bc3a797331d9600dc29f8075112e45448b68ec52e6a43fc9de863903ca5cde14a8348ae6b1c8c3e48784ae67038c06a972ea93b038c06a8ed50bba3b3ca4e851f0a7e3b2cb97c5a90c315276b818ed901823b542f08ecd293a225cb908078ae574744764572587fe3b22a4ed151119e22fc06780db1d865c943a7916d05ae0b6c762827d00225cac75d83ff1d92090c75f949d1da95cae11480e301c2091475e8ed50bba3b3c25287c925030d242ca843325015c9645f918f2e4a3b24b248ed4ae4b090c12482471d7e3aec9bb8ed513b6177433295fb1d9d592606080cf01b63b0c11480e30bba3b3c25295fb23a2091475e93bd0c561ed476282832c915c5e9ce8e26ad471514b9240dbad165c8406d971cac3b5ccc12f40db81b611de07c80f508d73afc7518e2681b75cbc11480e105fa0bfc1788e271dae3b0402e972b113e3b5448a97171d920e149dd8ecf01b63aec1208ebf0912287c8b283b91d8a0d2c76c828f2c39036e17e97171d920e14713972b113e245417f8ed71daa462402e96a305e23b04b9788cf117e036c23b8ed91d7e08fc2359377076a074c1a68ecd21723b12b8bd72f117e5a8c1148249048e5cc475d93771d9a036c0ba8ed92e2e397a235c229048208fc12191531d763af49bb8ec908d6119c0ba808903aa1b8c8b957338dea3b4ab98c2290492091c75d9377028b051476a572f912e5cacb4543b9870e0ee2b95d72b1dae0bec17a8ec71d825cb607a91b0ae575c7407a971b00f15a8e17896a2ae5301c403b80f70a7e14cc7688ecb219e3b32b51cec12d465c728a9c241047e3aec8a98ebcad470bf4713803507f203d40388897117e24f417f84191dae3aec8e684772d463af249ec2430492091c75f893d1d755c9e17a8ec0ae4b175c8e056d194463b2a487ced32e42389c7518ebf03423aec12282fd062a0c3c75e8ec31dae3b1c044806101f25b44487880f13e95c8e4ca8950ae433b4c9ce81ab04823afab8fc2ff1d85512633884fe81b751241218ebf01b6067cb45c2fd1c4d512617e8e272892022475e823f1d7e067cb4554499c4e3b241c9822905ee0bfc1788ec71dae3b0476a80f5100e00d42f294492382265c299853f0a8a1fc47668ecb1da21d3c867571d85ee3b1ab8dc5471da55a2e23b967985fe3b5a06dc2fd1daa17941238ebd1c4e03cc06d946c88ef0bdc23b493da3523af223bc93d1db2389c764822901c23b1c1c291b507f211da8dace271d9212241c280f305e23b0401a91b506960d34762828f217242b41a18ecd0e9e1f249768ece927b))) (q (ReplayFast.packedGroup 6 0x43b4ae24455804e005c1bf844105da34bc0928129084e108c764959f127911063ff80c5802e0dfc01080270092039c06283491d8a0e04763880308165c42062c37f0042005c014801b1a5e4e7c062880305a71ddcab540c5805210cc00b837f022a009c0948641025a3aec2ca8ebd1d9e03143a7877f1d9a39d476a40c9a8ce185c22a40c585da11f4a349298802f02fc1bf81150052006c01080491d860e441c7838307123b647648ec71d8a43f476880171cfe5b6475f8e27018a10cc9cf844b08823af40648a071d82200c01a8ed510de1be416981290c823aec2ca819f1d9e46c4ab78eac85a71d3c06780bf1a5e20e495d87631d9a3b5c29692ed1e3e3b3c2cb8b3c81933b5476183891d8a0e4476c87c91d9e1ed41c78ec9018a112c75e843307063b1c024837f002e5b6471380211cfe3afc87e8ed1019e032c08a80290df21ae475688d311b246244af89990af61b9c00484990cca3b3499c8ed30a3e129a062cec307063b1c024837f002e5b64713838f1d92008473f8ebf21fa3b441c48ec507223b6406780bf0052009c69783490f8e121c1ec950121de1fd476a81292e263aecad28ecc802f3b0c1c88ed90bde3b3c2f88ecd09323b5401090fd1da20e2476283831d8e0e3c76480cf01960324062837f022a009c3fd834306920d6c219844b1d823af413f86b91d5a234c46c8017133200d43758e270df20b4a87ec3911db201242f591dea1df21bc3e388389f2317bc3e293bc9327065c02e85d701ee0124769939d03563e4475f8ebd082a464c04481930052045433292a501ae04342438ec708663bfc4c9899511a20344b1c8ead070e3b14767862b1db13e8611e967d082a3b2275ac51f0de6175c07b8971133217fcb5585971dae1a0c2a686b71d963a0c37346e59c4e150c37980f700f2175c07b8897114226444b886e50bfd3a0e035851f0de603dc11d8237046208f475d8ebd1d7e3b240928f9125aa22844b88719094a17b473f8ec71d06199475a4f91832e13ba75ac6f30bae03dc96a8897114226444b890fd0dcb165c34186b70dc93a0e024851d031e1dac0cb87691db1319e02e806b0de6175c07b80491a5e45cc4cd918912d64b5487e8719032e4e742cb84a50bda1a0c35b95130cca147463381930eca006c32093c098cf017437980f7009245cca8991890cd24b5475d8197031d28ae11891ba927f1d541c882d711fe24fcb8c42958aa24992011c7270e9e1f940158027009234bc07b80231d7606540c6943d0a2621542868197052a0a2c89794431d8a3b0476183131c4e319c7d040238e9e008c1718ec2804727dc07b827d004601241c88a2b011602347628ecf072a0a242f68ec12db2039c713810d1d7e0b5c0cf8c67a2a2225c8d84a2b8722176407b827d227527de11d8ed493df017c03096c51d75261e2ec85e31da2277476649499d820bd476b425b833e08b408a800526ee5b4c12d493d87163b12487c23900be03dc44b800b13360e3c1c2971d1d85239e01a97108f0f26644aa8ecb0f0e3b342ea96af28c91e1e28f86fd01ee3b542eb82311cce5aac2ff880b1dae165c76c86830ed61adcafd86650dcd1c6607b85f51d9e16642e985fe8d6717c4024839b2db116ae761827f1d9a016c47f918d12aa5ac42f183910eba018428084ff001e3b547518ebf046245cc07c8ec71da60c4c2978ed68ae70e6c8ca44a781e606ac039446b8fca13b41888786848b23fc8a88955112e13ec0048076841b0e34aa341e581160d34899418387fe27dcb10404980923b5206dcea30ae63afa024c20d1c4e060c28f81e51da203dc38c8ecd01b63b0c11480e301aa175c122819700920214760801f0096145c765874f0a6e129ca4f913e848b0794768820d1c4e3a8c75f86f90bae03dc06d8ec300c208a42358ebb049209147648ebd071e022406888eb11ce097a235c1e51da2175c1068e271d463afc0c1851f01ee1c6476680db1d86038c23582471d920e3c1ff85ab0e9e146c9a586651d9e02347c8446b841a389c06d8ec308d60e0cb59446b9d7a079476885d701ee51b2106c18303ca3b442a18ed28307079476896fd03ca3b44114820d1d7e060c7648249048e3aec9bb8ed50df215cc769866902ea23244b889871cce21ec359418383ca3b4407b818308d6389c253820d1d7e036c761806104520e3c06888eb1daa1be4473890f04bd239e24496b28b57036c76181e51da203dc2538229071e47ca2b9c1a11da5129e0f28ed101ee036c7618089018a3af412282471d763b2476a927705b911ae1068ebf03ca3b4407b80db1d8611ac044800300163af412282471d763b240cf8a2b0c4d11ae1068ebf03ca3b4407b818301b63b0c11488ad1daa0e3c37c8ec921de01e444e88a111d625c4b6b420d83ca3b4407b818301b63b0c114820d047e090c7138ebd1d9202241c788ac81ef03dc07d846a85a73a8c75f41838e9e1c6476681e51da2036c76182d31c4e3a8c75f81830aaa153c76b8ecb1da61d5437e8ed911ce1c6476681e51da2036c76180610452129cafd86650ae603444cd899512d617fc2cb86830d6e1b9c76a45738e323b3425280db1d860e3c1c48ec91d8a091c31544a783ca3b4406d8ec300c208a40708ecf0b32125c2ff896f12da25ac4a4895b133615cc2bb838907063b043da8ec51d8e0a241ad83428307) (q (ReplayFast.packedGroup 6 0x3147618061024a3af404480170cca3b5411b86b901a22654377446b81124574afb83f90c3d0d6e010804901f2039c07483fd1d9203147618061024a3af40448129024e005c08a8029004e34bc43788391daa08dc1ad8ecf0bba1ae406888b711aa26544af8ead0dde10cc332846b06923b14a70874f100511ae3da87230af65c4c24c8ecc86b71f1478f40f9818a3b0c07c835b1d8a17441fe8ec9024a3af4024846b1d9a17b42f88ed51d9e3b6411b8a5e88d7139476880c51d8603e41ad8ec50ba201840928ebd0112005c2358ed90bde3b5476782370d7203444ca915e88d717440928ebd002e11aa272c0f906b63b142e880d907fa3b240628ec3024a3af400b85e924323b3476c846b9daa1d7411b94e081f3031476181251d7a04a407b85751da23b642f485e71d9a3b543658ecf0eba1ae407c8e2701ea03cc7638ebf1da6199c298846b19a632040bf860b1d6103e676c8ea31d7e03e476380f71da217a418285ab1d810d6e0928ebd2cee17440628ec300c2049475e8089002e034445a9173116e235489e917112be0d6c76c84e50bda179c7668ed10eba5a643b145b18b6221b23b1c5d12d0a13ea272c1251d7a022400b85d1018a3b0c03080d111aa22dc4af835b07fa3b2408a80271d9e13941a484331d5a3b52272cecf0ba2022400b8061116e257c8b991890f6a392c27286b91da913962e88029003615ec2bc8499092e165c7668ecb0bd2139476a8ed10a3e153c713899300f10d6e2e88115004e17c42f78ecd1daa3b3c35c8ead09320d6a1fec0c51d8601840928ebd0112049c00b8115004e119411a83fd0aea223c46a87630ba217c42f788b71d9a3b54767895f0d723ab424c84370f0215ea3b1c88f11aa0ff42ba81251d7a11940628ec30252049c0138d2f129a1d3c95d8ecd17f21d8c7624bf9846a005c08a8029050610dca70916d03aa176c47b86b71d9e45e42ca87b506551d8e3fa8762929b0ff42ba81251d7a022400b8235018a3b0c0308029024e04a44a688b712be223c46a8465022a009c6978ed517f23b3c35c8ead086e3b143b187c70f6a20e42bd84991d9a19e4b894bf99d7a2fe478fc5950b1e1b443624bf980c21ed43e48bf91d8925366978ed50bc217747668ecf127b5c4c7c8942e911f0ff42ba81251d7a08d40628ec300c202240948127002e00a40108049113a03442e880e71daa34bc2eb85e11d9a4aecb7494588aeb008402480e901ee039c2f58ed087fb049475e80c51d8600840248ed907fa03a407b80e71da217a42f38ecd1daa3b3c35c96a70ae91e063da87631d8915d69e1972313e10ff676c81251d7a08d40628ec300c2022400b888f2e0603448b9899522e20ff433285751d9a1d74af985008aeb19940928ebd046a00a401080491daa3b4c4f88eff0d6e1ae47688ecf2556183c34143fd824a3af40448017046a031476180612e0622dc4af88b5132e00a476a83fd0eba1d547668ed72bf6146414a8ecf0a9a3b4435c85751d950ff600b83fd0f6a1e02447c84f111d1e060928ebd046a11940628ec3024e005c0138780911f1d3c76c81251d7a08d423280c51d8604a40938017004e34bc41c87230f031d8c762970329c11d8e1a494670685031620c80c48dcf178c8b78e2723aa14b417d888f0ea63b5a062c129024e009c69782ed018a3b34169c7790f0220e2062cd2f0252049c01382ed05a63b643a781251d7a005c37382fd1c4e1d8cb3b80c48ec7178c08a802701ee03d47688ec70bce0bec7678ed51dae126435c853309f647744a68ec511a2256c756835b8af610ccb7140c59a5e0b4c17e8e271db2178c031874f011203141ad46e79a5e04a4093802705da0b4c76c80210092039c3738e2722de042c76846e78042012407380e91a5e04a4093802705da0b4c76c85e300c61d3c0928ebd0112005c062967706b7223c8aa8533006a2522062cd2f05a63b642f1874f011201240cb819310aa20e43b38ed70a6659f44474017804e34bc1bf80170dce3b643b182ed018a3aec093812905a503161bf8021009203143738ed9004e005c3b182ed0fee039c3b68ed70e9e0d6c76680cf0196045449e8f1f05fa389c299814502de067c27f8ebf12aa0bc445096c31d813c7e644817a927b0dfc0108049018a1b9c76c8027002e1d8c17687f701ce1db476b874f06b63b3406780bf119243ac4aa889d0eee236629588cf991213fa3bbced1272a042c75f8e27033e14cc03c4763802e0bdc76383850ec51156760807905ea5bb21adc0c5002e34bc1ad8ecf07b21b9c76c43d98052009c72f877f0f8a0f6422a46e7802e0e1cb8e435b802e0d6c373876388263b22375c035240205ca373c3d9018a005c0148d2f07260e2c76c8ec50efe1f1c22ad5012e250e36010810b23dd0d6e2b580c5002e0dfc014801b0042009c0248d2f05da397c39192e10ee61e0476c8e4b0faa1f643ed8ed707260e1c1a08ec91d8e4e7cb3089dd05de0be441c8ed11d82389c8588545006a49142748eca818b005c1bf8115004201240628ed907260e341c38ec91d8a3b1c7bc8617089610cc1ad8ebd1d820bec1df82f91dae039c71396bf006a3b442a286f72d5a3b3444b85ed119e3b547568ece88831b9c0bd40c5802e0dfc08a8027018a17ac2f885ef1da23b3476a8ecf08820bb41fc968508aa3aec338925b0dcf) (ReplayFast.packedGroup 6 0xd6e085841e82f703149ce817b018203342e880db0e9e031475d8017022a00a403c851f0a2a19940ba90eb1e2e3b0c3b9835a82f7045406680c51d76225c45f817b02e90f66764937d1d89036e01483d90a2e036c76885531c4e152c7658037018a4e7428f851d0cca3aec08a8ed5047605d4875889d00ed036e76a80f70bea00a41ec85170a3e147433280c51d76017c00b81150476175c38c8e271d46155406d8ebf1dae3b4c384894f2aa6399c37a8a390f2e29c238cc02907b2145c28f851d0cca031475d8017022a1c640ba894f21d6000cad94719818a4e72359c017215a3b1404591c087b3031475d8017022a17442f685e91daa3b3c768823b011a03dc1ec894f09cb1d8c75d43d9818a3aec0bdd2771da905de0628ebb002e04540bb85d10bda17a476a8ecf1da208ec04680f724ee46120bbc0c51d76005c014801b00920f6428a85170cca1d3c2728ed102ee389c751838d02163afc042822d05ce065c93a8ec282ef05ec763847700520f6428b874f0a2a031400b8ed3273a05dc875889d1e2e3b0c3b9925f1dad05ee2728ed1004201240bd81110ae65c12272ced501ee00a41ec85170e9e145431e8665018a3aec00b81151a5e08ec2eb91850112520c75e8ec302560b4a1ecc0c50a3e1394875889d0d66389c38c8ec307b23b1c9ce847700f1223eae68ed68f0f15442a5939d1dae46b476543d9809234bc0bd839713ba261c1ec8ed08e331acc71384e521d62274463913d0a3e005c3f9888f1d8e03040bd46b389ca23244b8851f1d46154c2a78ebf1da23b2c76986fd0e321e1c763817b0d665aea447c51f002e1e063c080748fe756d43c0c00705a91396272878082ef031475d81150cca4e740bb4781818a3aec08a81730ec7036cb8b457ba56645720bdc0c51d76017c00b8115005215ec1cd839707320e5476c8ec31d923b1411c808b02f645cc07b8ed10ec6154476b8755143244f42a988c71c4e4e7431347638a2a145c332874f2876187e4628a188af7031475d8017022a00a401080491a5e039c4ee96d901d204347688e271d7e067c116817322b643ac0448003113a3af4039812b025a147c2a290e91dad1396062846b93ee3aea1fec2f71d850f662e98ed91d9e1dfc1ec880282f7230c8c6817b249228621dcd39d00f10bce469918d050604961ff82d4818b005c08a80291a5e049409381291d7a0224062967b05e63b641cd83a707420e947638ec91d8a3b0c23b843700c20ff41dc8ecd1daa24f47678ead0bba453a1dcc0c505e63b641cd8ec7074a3b0c0928ebd074e3b241d08ec5086e0a0c23b967b002e0ee416b87571dae0c54713846b032e5a0c0dc80791d7e225c244893688d703141798ed9074a3b0c1dc83a11d8a0e9c8f083f900924a6c0c943b9818a0bcc76c83a51d8601840928ebd074e3b241d08ec5086e0a0c1cd8ec708ee59ec0728089002e045401488f7231a45e44689173065607542ed87b507710ff606282f31db20e9476183a11d8a0a0c1cd8ec708ee0e9c76480e5024a3af40948127002e34bc3a792bb1d9a2fe446b82d685e703141798ec7072a0e5c7628ec307fa23dc235874f22d911ae1fe88f7018a0bcc76383971d860e5476282832cce03141798ec707321f94072802925ea14721fec1251d7a03141798ec707323b241ca8ec5086e0e5c76182832cf6039400b8115005245e4468832b03aa1ed43db83b98d6e165476742f387723b341fe8ec305e6389c02e81251d7a03141d18ec9073a3b1423b967b01ca035c0448017022a00a402482e72e06147428b91731e3a05fc28f918903e63b4c03c81ab04e23afa1dcc3fd1d860bcc713805d024a3af406283a31d920e74762843708ee59ec06b8089002e045402485e3116a3c7448a81f3077212249488ebe877311dc48183b912910bce0928ebd018a0ff476183a31d920e7476284371d923a8c75f848908ee240c1798ec087fb11dcb3d80c501ca049475e808900523b542f283fd1c4e1304766846b0e9e1d54a6b851688d711dc23544c188ee1d74235d49f2dbd0ff6b3d8061024a3af4044801722e645c445a913d00920ff4766875d00b6457400a800707f214048aa8665032e064a1fed67b024a3af40448017018a03940948127005234bc115851f21d20d6eb8d8ed6845722b48e084c10e9e00dc76b92a11d9503e628f88ac81a359fc37d40c5824a3af4b3b8021009203e407380d11d7e4e541ad8ed92e1e3b1c40585d901d20ff476480c51d86049475e808908d65a32068c35b1db25c0c0928ebd045611ac2728ecf06b63b64010804901f2039c07480c51d8601840448017022a00a401380d1116a23544cb94e10fe63b143da928088d711ac766835b1db203e40628ec3024a3af4044801700521d3c3aa85171dae147c95085510aaa3b4c76a8ecb1da2319c713446b86b63b64010804901f2039c07483fd1d92031476181251d7a005c3ae85e308d513961ad8ed90042012407c80e701d20ff476480c51d86049475e80170bbe1394766875d08d715ec75f822b08d515ee0748ea3272a5a1437d8e2689cb0d6c76c85df0042012407c80e701d20ff476480c51d8601840928ebd0252049c00b80291a5e139428e874f109e20e439187651dae59849f887f10456271c75f918d2e1e0b5cb488ec689cb0d6c76c85df0042012407c80e701d2)))) (q (q (ReplayFast.packedGroup 6 0x16c76384f908ee003c8c240f980423b0c0628ebb0476036c7668671002e0fe417b8ec708ee0bf4178805b1c4e3b0401a807511421acc8e089550e9e3f2a02dc2ff05fa3b5c2998e268043008475f80f91d8e036c766812b1db21d740628ebb002e016c07989de80b708ec338805e804303e476380db1d9a04ac76c875d00b6031475d8049004207540a283f907fe121c764405b81b63b340628ebb022a0e541cc8ec51d920ffc30f925a804304ac76c80f91d8e016c75e80db1d9a031475d81150866077401083991d920ffca26920724b5008607c8ec7021a036c766812b1db21d740628ebb047619c402d8ebd002e008402481d501ee3b44ae88ecf13d209c40cb96dc83ab036c766812b1db21d740628ebb047619c400b805e825703e476380c51d7608ec06d8ecd0ce2016c75e8017022a01241cd85750256253c8c281d5032e0fe41ff8ebf1d92043424381dd04e104ae02d8ebd0052009c045808d1d8a04ac76741d581f23b1c1cd8575018a3aec11d80db1d9a19c400b8115129e067c4ef40f9818a3aec11d80db1d9a19c407c8e271d463afc73796e082f71f247a341778eba017a07cc477018a3aec11d80db1d9a19c402d8ebd002e00a4013805f0eba3b6407c808b011a3b1476783a1025717bc3e4834903ce165207cc0c51d76005c11d80db1d9a19c408a939d129d017e97995f50a01016e07c805b1db2031475d808901b63b3400b802100920e6c2ba805f01ce5b6408681111c4e3afc768819f0baa415476a405f80b63b640628ebb0466022406d8ecd00be005c2e885ef0bd622dc7678ed51da225540bb40f980b63b640628ebb0466022406d8ecd00be005c7638477025622dc4aa80f90bde17ac7678ed51da205de24c86712d0a13e207ccec708ee031475d8233002e022402f812b116e2664457917901f23b0c0bd83ff1d920fe40bb8ed503aa3b1407c8ec30506036c76680c51d7619c411980170052012437786b70d723b3c2ca87b524a9075606d8ecd018a3aec02d8ed91d8e3b5433884770466005c044805f025622dc4cc80290dde1adc35c8ecf0f9216520bdc0db1d9a5ae4763847702f505de23b805b1db203e476180c51d7608cc06d8ecd002e045401480e5074e0e847648ec507fe10dc179817b03aa176c35b8ecf0ffa165202dc0f91d86031475d823301b63b3400b875d0bc6016c0bb8ec708ee0a541ff838d1d9105de02d80db1d9a03e4761875d018a3aec1ca8ec51912512a02dc0db1d9a03e4761875d018a3aec08a8021009205dc02d80e901ee05140738ed107fe179c7648ed51d9e489c73a405b81b63b342f180f91d861d740628ebb0466022402f8017116a22dc89e8955052a0d6c76384c100b6389c00a80070a0205bc8aa435b818a3aec07c8ec301b63b342f18233002e022402f88b5227a1d7418194631d810a5606d8ecd0bc6031475d8233002e022407c8ec30eba45720bbc0db1d9a178c07c8ec30eba031475d82330112005c1fc915d028b036c76680c51d760454010804901d203dc0738ed10bce3b5477b8ece81f3036c76680c51d7604540108027009203e40a280e901ee11dc7688ec7072e47642b982ed0bce3b6476a83f905f63b3c76b87531ded051609580c51d7608cc04480db1d9a005c0a28ed905fe0bf476b8e270ea646e20a2c089018a3aec119801701f204ac06d8ecd022a009c1d282ed07f205da095c0db2d723b3207cc1c7018a036c09582ff01f104ae1ad8ed1038e04ac1d18295018a3aec11980db1d9a045401080490eda17acac38ed701ce3afc3bb810b112e389c45f819f02890d6e0e3812b07460a543a780c51d7608cc04480db1d9a017c00b85d50dce22dc76c89550eda236476b429581b6031423b85751d8e0bec07c412b825659e20bdc0db1d9a031475d80890466045400b817799124612095c1c701b63b340628ebb004201243c780f9074a15d409585d10baa039c76893950eee04440858ebf112e3b1c71388bf2352067c1fc91b48257031406d81c70f1e03e41d285750e9e031475d82330112036c766801705fa46e471340f9aafa3ce43c18833025d036e0628ebb00be005c69780db0e9e05ec07c8ec30efe1dcc76c8ed702563af4044823302ee22d44cb82f71d8e201c3f8417781b603e476182e70042012407480f701ce17a4768412b825604b416940f9818a3aec4fb80290042006c0628ebb02ee0ffc764801701b61d3c0bd835b1c4e0e341fc804901f23b1c243939f13ba3b4407b94e11d8a4d7c75e812f011218f489d88ad04fe147c76096a10a2903e606d82950eea1dec2f8801708ee05ec3a7835b1c4e538476280c51d7605dc1ff8ec9071a0fe4014801b0042009c0248d2f090e4d7c7f08ebd0a2a022407c4295802e11dc0bd80db0e9e538476280c51d7605dc1ff8ec9071a0fe476c87ed1dae0a54b4680892d390a5606d876f0eca3b640bb83f90052006c0108027009234bc4058ed1052a3f84243438d87320e7c7638ec508ee53821adc177018a3aec2aa841f0092036c0bd80c51d763a8c75f822d06b60e3476880f70e9e34bc1878309062a3b1c7608ed7293e1fb40448ed91d7a1dec3ba898e86b71d3c1cc82e7073e3b1c7618ec508ee5c1a0bdc17b1c4e05dc0628ebb06b6155676483ff083f0bf4761435b82f6389c2e8802100920d6c07383a72e09) (q (ReplayFast.packedGroup 6 0x241c8b8936709f213ec3dc96bd0cde19b433891e31d7610d44fc41b78d6606da35ccec7102211dc2f885ed1db23b3c35c8287051e3b049c78ec48d7317b47678ed50be23b6423b800f05da1accb45861f8a8a187a359c23b047a450a30fc05d011a0e1c2e88fdd23824e94017849d21cd11ce03a88a112e23c42213c43308e5096e30f96c907f23b1c23b800f0092104c7648489084e106420d840f1d765b3412d93ca884f187cb6483f908ee003c21983d508e624e447e918922d25b342138eba8c3f067cb65457588320632149c2f11d82227c48a8897231e003c2ba8ec90c3e3aec20c89cb052608bc75f461f912e463c2ba8ec905e23b0444f8915117e0364697823905260fe420d840f02f2199433596a4852703a406b8293215a5bf47629395143e3afa2bac0d705e23b04024841305da42b413e96f31d8915ce00780490cca19ac75d842303291556007819723264e72280c38308ee003c0249189231a01e43f98197273a13061fc818c87bf127423b96ab0c063b5c405950b1db10ece450934b2bf6199475a8ed4871b3aec11c91d086b714c429e8ecd1d9617a495043598e3a1d2a00cced72e3e3b5c0608ec700323afc23b804900c20e0c18a830b1c4e3b0413f8ed303564a8c8d883f9112e22748c7915111d60b5c1ad83590e9e3b24b798ed51d8a05141c5ca1d1d9d0d660d5835886b711dc1d38ec906b308bc24486ff04bd0066769810f08ee17ac00c838b1d8a225c8c7835b1d860e941ac438b9d46389c08785eb001e0124697838b00f201d40cb939d005e00dc01a9149031e3b2c760841d0822155c3a1927b27e618721c5c53d0a623b2c766876b25410d6e007804922a245b48f0874f07f2452475d83ff1d920e9c40187b521f100667518e27021e17ac02483a12c5247dc03580191d763b34769939d0cd601e48f595c51d9e28743e4874f2ae65b421acc04900d21db4ae382f510063b1476087b526cd091624e950a81830c4476b40bf80ce01b423b8ec701ee3b4406080bf01d2012405e857313ba0bcc76c8ecd1daa254c3a9913d2d4e59b4003803505ae3b041778ec283a73b549ce8ebb08ee3b1c07b8ed1009201b405e89dd1d9a14cc06081d305e6512403487571d85074e299895112aa43ac45081d3000a01da05ece2708ee3b1c060800f00920e6c1cb83951db23b0c762875522da23fc4aa80bd1d9a14cc74382450cca065c0c7939c817b389c23b8ec7072e3b0c1cd8ed90eaa0e54762916d11f6265449d83991d9203cc75f80bd0372060e0078049031e063433283f91daa51344f888f908661adc14840bd9d764e7423b8ec7072e3b0c1cc8ec907fe0e6c76c8755072a3b148b69151112e23ec87580f71da202f40c181730cca001403b851f0a7e221c76542f3809203a407b8ed108ee3b1c2b98ed913ba039c76685e703aa1264767429380ba42b41d98ec51d82022c1c5803522a90a2e8c7829305163b12149c5df2e1a0a3c1d1808d001e0eac23b829305ea42b421189ef1d76266c1198ebd2762112c9ae929306920a563ed837c8527252c0248d2f0e9e1dcc3b387711d9a126428086652a063aec4f48ed485171edc145970c852307c475e428ba6ce5c9a0eac53326c903e602480692b8e3b1444b895901ce47641d28ec71db2201c2ef87ee80b7154476b854b1d96389c02e806b001e012476190fd00b63b3c07c8ed900423b1c971889722a20a2c76481d51d7e58a476291e107f20ffc8a48eba83ab11dc02e81d48517012403580211d8e11dc1d395871d7e075676a814584624eea07cc05b1d9e02340358ec321fa389c2a58ecb0aa2147c2f485f50092177c07c80e701d24e54b35822a81f33b5c76187550bbe125c0468e27006e012406b92351d9203e476283951d8e11dc971822b112e08e48a88ebb05b604ae1fc967c81f30124141916d0f6e23dc8a8917912b6225c19589f300ee10cc21b86b7273a44d475e405b80d63b0c87e8e270a963b2c01b8ed30aa23b5c28f800f009215ac02d8ed90eaa03e406b812b1d8e0e54762916d11f645444ca8897094e01d403b8ebf017a03040cb939d031e09e476a8665239504ae76b8ec30eaa389c1d5847725c6201c18b8897113e0a6c8a88959122a45b416b83b7050a0d6448489b90f821faa07cc54b1d9600dc2a88ed70a3e17a4035804901ce277430780e91d8e427403a87b5112e2564b47405b894a01ac87e85511dae152c7658e270bd2003c0248d2f0042016c763953925c6225c8c7915101f2183c2c6909d167a1ed43e48ec5050645b48f0832b0e9e0fe421997130c722144848828b07bd03e671385511dae152c765804900d6008476392e3231211dc1d383a11d923b140458ed51e16389c060854b1d9600dc28f8075113a23ac44b9151019a033c769806b001e012469785e50bba3b6476780211d8e016c1788ec3018a0e9c1d08ec91d8a47448f083f92292063475f819701b71bd4244825e818b012403585e51db2008476385dd1d9e03042a58ecb006e147c03a889d11d6225c0668ed32b0e183c75f909d03561bd43da87c904be3b1424490f91d91016e252806b0042152c2a885e9062e01641d2877f005a183cb898293052258fc8484021822215ca00bd4b31d85003e06d8ecd2d723b5407c80db1d9a04540628ebb24b623244aa80211d8608ec338801705ee) (ReplayFast.packedGroup 6 0xe0c0638e2708ee0124b4a80630a5a175476c88890e9e02fc76283a101ce019c75d89f701f202341c540f980ba266c8b991c123a6225c8c6800700f205bc16a40bf80d23b0c0638e2700425a5476c84ed00c602fc76483a701f227dc94f8eba81f301a47618283011617540638e270a5a00841c1847700ba003c024899b22e6474c44b918d0cca01e416a819702de03e205fc0691d860a0c04585d5018e389c2968021070611dc02e800f009202fc4cd917323a6225c8c6866500f20b540cb83ff01f3063c75d40bf8baa031c713852d004201a4761838308ee003c02482391d7602fc16a88ff22a2225cada80790012065c0c78665256902fe11c812b1d7501a601083ab018e389c0db83a51db208ec768806923aa3b32034c2ff00d206dc1d28ed9004208ec76883a31d920e74762837f08ee031c7138ed70a8a0a2c1738ec1269603e2034c1b7074a3b64010823b1da2202c2ec839d1d8a022c1d18ec906fe01a423b80c71c4e147c1458ec1050e0bcc76680bf1dae3b540638e2700ba003c11e96a3133600bc4b5810a85e70eac06396f0817f02fc76a428b8116017401a834d050201d444b889f231e24549b3832706c60ed423487e9133508ee0db839d1d8a0e9476c802108ee031c71382ff1dae201c1788ec123020d8c3da87b712263b3c8c4957325c63b2a07cc2870042031c71381b7073a3b141d28ed901ca01a40078ecf0f6e03e49718ecb00ae00b424e84a31d9a1f54299875305ce32320dbc069009206dc76891631d9e0a2c11d8ecc851706dc7688069009247ba11dced5018e389cb3f85db011a06dc7688069004211dc0638e2705e63b5c00c8ed9070e08ec8e080352e4d08ee0638e27001e0124359823d04763b2475d828b031a225c0cb807885e700840638e270092039c2f58ed90ea60e1c186916a836f01a401083ab018e389c02482ff1dae151407382f30d723b344d98ed9036e17bc1768ed51d9e0fe435996cb0ce21104ae2800512aa228406042f3818e389c76b802108ee003c02483911d9a1dfc2f685131db23b5476782e905c60654179861e87231d3c2e880c71c4e1514010881108ee01244d98ed90bde3b5476791c322e225544b788a12d56399c03c86f11d7e065c13c436387025aa2186cfa105e708ec75d402180423b1a11bc5572e5d074e0639680830759fc44440c18a5a5ab2010c021018104262fa85390b32491424b96ad0fce225c4a1857681ef5bec75f40bf8a9a3b2c769851f018e389c7418c6680430ff401080490eaa1d5c76c8ecd073653ea010c0c71c4e0084033806900d63aec0e98ec31d9a14cc1818ec104fe00d403a88971296454416b80cf119d02f61308023806a0422010c0211db2031c713804900463b0c05f91db01ce3b1405e839922da3b2447d91511276265444b8183018e5c6c7134023846e008476c80c71c4e003c02491d900463b3429980f71da2179c767849903aa255445082e905de3b0401a82f300ee074c175c197031903de07b82f32e21008e2e88397001e01244ee850f1da23b54186802f21ce0bac011430d818e389c1cb804913ba3b442a2880501ee11ca11bc23707f90bce0638e27006a4bb476785e70dee3b4211bc0211db2031c7138049072202fc8ed80e71d8a02f41cc916d1d9223ec8a8893b132a225c11b8ecd0bc6079211bc0c71c4e5c240638e27030701e40cb8183273902fe1c880c71c4e012407285d1017e079476689dd0bda3b4476a8ecf100a1514b43893f046e08f41418ebd1d923b1422593ab04fe3b020f2c533111102fe0638e27001e01240e982f3017e254c0cb913d24f20632010c0c71c4e0124010839b1da2039c07b85d10be217bc7668ecf1daa470c046895322e244f497680351d820bbc7618f0b22da3b2476287fb27560d8c2258447140d042e016849d094a3b2c76785372a95031eb598309061a3b6403280c71da2042c02481e50bd2039c760841f062a3b5c403837f08ee3a8c75f875504fe0b5c87d918d069a244c76289f5073e3b22186c065018e3b44085804903ca17a4073847707563a8c75f800f074a0e841d38ec31d8a3b2424483091d82240448185c907f20ffc75d81bb03190b4621381e883cb031c768810b1d463afc03280491d9a07941688ed90bd6039c1d283a1074e3b0c7628ec922da46344898a1f2dbd0b461848ec105fa16aa0f2c10b062a3b5c03280490eae1d4c7618ed9074a4652063c41f062a3b5c4088ea31d7e031c75d81e5122e25c476985411cce3b520f2cea31d7e003c4fa8ec90376464a063c38308ee0c5476b8ea31d7e08b40638ecd0baa14acb0f40c783ca3b4c0638ea31d7e08b41c18061062a3b5c40884770a8246ec76a40c79d463afc116838300c211dc18a8ed7011a031c0068ecf094a17b4769854103425aac4b79553231a199492382d683cb3a8c75f86fd1da5018e7668ec300c63b040f28ed92d2a26ccb708e2680c70e0c03180f70ba2003c02496971db217bc7678ed5011a1264b4282d12bee22d44cd91730eae44f444b91711dae13e4b5e83f90f020c32168c00f009208c411d8ebf1d763a8cb538e272b8a254c4aa913d114201e43c08197098107961d596b52d8d06de1d58ed90bde3b3c76a96850932023413e806301ee17440078049059e0a1c1478ec11d8a0e041a681b703ca22d48b982d11022))) (q (q (ReplayFast.packedGroup 6 0x3c024819500c61064761406380d2019c766800f0092063c01080c700d60344031406b80d23b1c1c180c71c4e019c766800f009206540c78181004203a4b41888880cf003c0248195031e06040cb83f9004203a406c80c71c4e34bc0338ed1272a044475f8ec70832105420e84111d863b24a7b8383045e1d3cb4d40679da6003c0248195031e06041fc802101d203640638e271a5e150c0338ec7021a3afc17b8415083a10447618ec929ee0e3c117874f0af501a60638e27001e01240c78195004204348c14067818e17d40078049031e00841d580638372044a010c0c71c4e00840318ecd01b63b4403385f11daa3b640348ed30a861bcc3b4406982163b5411e8ec9018e15547134067821611ac09580db1da2019c0318ecd00d600840348ec30706031c713800f009206540c783f9032e05dc44b915123c20b5416d8ec5000e1d3cafd924f01ce3b3c76583a102123b620bbc12b01b63b440318ecd018e389c010847701f201e4765851f02d7127428a412b82563b2433280db1da2019c0318ecd00d23b0c0108477018e389c7698ed50aaa150c37986e50a023b3c4b785ff07be4e92095d6890217036c768806700c63b34035802100d23b0c1c180c71c4e11dc007804902563b140858ecb006e14e407c91c12566225c046800d0e9e45444c88ecf2bf60b542f683f926fa3b241ff8ebb22925bda085c12b1d8a036c768806700c63b34035802100d23b0c1c180c71c4e11dc02e8049093a042c8b9808d1d9e17b49be80e71d920e8476c816b0e9e2724959851f21c905ae0318ecd011a3b3c2f680691d864a8451c87551dad042e0958ec501b63b440318ecd00d60084024810b02d6145c9be80e70a2a3b241d089c882d7042c06d8ed100ce018c766802100d23b0c23b85f10bda3b64767880b011a05ac28c874f02ee5a34764416b8cca00840348ec3070611dc0638e2700ba019c0318ecd0bda3b3c04688b713323b5406d8ed11dfe3b4a095c0db1da2019c0318ecd004201a47618383018e389c23b805d011653849e491730e9e265c8c480f91d961274085934b28b23b3c76c87b724e5042e0638e27004201a4761851f0a0103e601b85392d59036e03380631d9a01ac01080691d860e0c0638e2708ee017402485e901b6006407383a11d8a022c07c917329c246243a792e3219e3b2a07cc0db00c63b3403585e90092039c1d3812a81b7018c76685e900d6031c713802100d23b0c23b804902d604ac9be8ec503061d3c8678ecb006e036c4ae9189231a01c407c91e081b7042c0318ecd0bd2060c3a785170926036c7678ed9009201ac0b5812b26fa3b143db80670aee165c30c418381b63b3c76c80631d9a17a4024806b021605ac095937d1d8a1edc0348ec30506019c0108383001e45b447b917912b60cac21986190b2e15e435b81cf052105ae06d8ecf011a018c76685e900ce01ac01080691d860e0c23b804902d653840bb83d882d700840348ec3070611dc06d8ecf011a031c71380671db2018c76685e9045605ac76b874f06b63b4a0bbc067004201a47618383018e389c23b805d001e012489d915d000e0fe41ff915505d63aea0b5c0db1d9e3b640318ecd0bd2019c01080691d860e0c0638e2708ee017402488070eaa48d49f8812bad123b22085ced900c63b34033802100d23b0c1c180c71c4e147c2a885011dae271c40387550fe1036e76c806700c63b3401080691d860e0c0638e2708ee036c764810b2696147c2a88ed72d12545a085c06900c63b340108ed901b63b242f480671d860e0c0638e2708ee1d3c085851f25665a24115410b80d2008476c80db1d92019c7618383018e389c23b8ed31daa08f40858ed70a8e545a085c0db1d92018c76690e500ce008423b80691d860e0c33282dd1d7619dc25285e9018e389c69790e902163c5c4ca95288217003c02481970822063206dc0631d9a17a4033806b018e389c01080691d8601249be92351d8a3b5c2a8934b0e9e08dc8b68ecb22a200dc44b95b50a7a3b4a05fc75522d9019e76a802100d23b0c1c18477018e389c033838d1d92018c766806b0092175c2f285dd1da23b6476783a722c5019e0318ecd00d6031c713802100d23b0c00780491a5e019c0c6818f07f219dc7698ed50bae17942ee8ed11db23b3c00c84a522c6151c1d08ec523c2454444b95b525c600bc7658f2b255a433a033c0cd018e389c01080691d8611dc0cb8ed31daa175c2f28ed11db200642a392190a023b2447481b901b63afa031c00f0092018c06680bf00ce19940c781810329018e0348ec300c63b4406880210706031c7138477030503e61fc800f0092065c0b596f881a31d7407c4067817e019c08585db01a23b3a085c0631da200840348ec3070611dc02f817701f31d5c00c8ed881a3018c76880c71c4e01248b1967f00c63b4401080691d860e0c0638e2708ee1bec76c801907421d5c762916d11fe45444aa889709fa0024ada40bf80c63b4401080691d860e0c0638e2708ee02fc3a780d11db20064b5c81e481a3031c713802100d23b0c1c1847701a102fe75d802100d23b0c1c180c71c4e11dc02e80bf1db21d742f18177147244ec8ae899b000e05bc50040bf80c63b4401080691d860e0c0638e2708ee00643ab853322d63b3c50e8ec522da454444b83b880c713b401080691d86) (ReplayFast.packedGroup 6 0xe0476283871db20e0c76184132171000e0108003000a5bf49ca40058006031c00a8021022600347678ebf2d723b340048ebb1c4e001c7618005112e22fc8a8805b21ca4d2c332874f2db6276a006c5dd1da9001675f80071d86002475d80c71c4e067c00a80210226003400196b91d9a03a403880670f0e001476590cf110e1d3c3328f1721d6276a003d6e500123aec0638e27033e0054763800d004203a406b80492362225c44f918f122a005c7628a1f000e3b2200bc89f122a225c4ac80151d8e003400196b91d9a008407490ad21721d3c3b98ed91dae201c1db834b0c2e1ed43f5401580061094010400d80060fe40068ec3019a002475d802101d2031c713939d228d003601080c71c4e5bf476893950222096c75f400b879e5782001c05f00060024235400785025bca001c00d000e3b0c00180151d8e002475d802101d2031c713805d22aa00bc0028037006a456c7658ec107f20312001c0091d76008407480d7018e389c024808b0112030c001800b1d8a3af4038844b112e22fc9348172800f00240638e27273a00340048ebb00c627dc00b8ec700123aec01080e901b2031c713805d133645cc8aa8e3d112e4634003866500f20b5c28f84f30e9e146c766406380123aec01080e9018e389c045808901863b1475e827b228d005e00680091d76008407480c71c4e043475f822d228e0fe400a808b01125a7a00ac0091d7600840868ebf045a044476880e9018e389c02e899b112e0052006c0091d76008407480c71c4e3b2411c800d1d8e043475f819f002e5c74006c02101d2031c713805d00123aec7648239001a45cc8c688c31336239444b806301b2019c76580691d860ffca59915d0fe60494035874f00de0044060943b1d9a1994927406980c6002475d8ec90472031c713805d004203a4006899b112e019c7658069005e00d476080c5850e008406b80d3018e389c00782ed0e9e00b4aaa849d1d9e0bd4766916b1dad01a603180091d763b2411c80c71c4e017401080e9001a266c44b80671d96003c02491552df63afc9ca82f100d23b02033c0c71c4e00dc062400d80c63b240048ebb0042034c007808b011a000c0068ec51d9e019c76082892ba63b2c062889722a204941788ec2818b008407480c71c4e003c02480f900e24e5407b406780123b2401080e9018e389c033838d1d85019e0108ec900ce3afc9ca80c71c4e000c07482ff1dae20442a2889b00e9019e0638e2701123af400180091d7608e401080e9001e01240cf8489243a46c40f9889703d243cc219847480c73b240318ec300ce0314765800f01163b14147808d1d9e008406995d31d82002c1fc80091d7608e407480c71c4e4e743754069818e389c01080e901b201d4b618068818b019c005800307f2002475d8239004203a40638e27018a3b1c088810d1da23afc29c819f279601ca062c06701123af40468ecf01163b1400583f900123aec11c8021018e389c0078049018a4e5475f819f091205cc8cd88c703e623f416840c587560fe40048ebb004203a406c80c71c4e34bc2fa85390226031445f8173032e103c20d80d1113e228448a897105fe3b5c40896ab0c020edc3788597069609d45308e45245a1f2c255883881a3031c07c8e26818b031c713889701f1019e1fc80091d7608e401080e9018e389c02e899b22e6225c47288c300d6019c07c8eca80d7002475d8239004203a40638e2700ba003c0248ed1272a044475f8ec72352122496f8ebd2daa3e22033c0091d7608e40638e2700ba0084074899b112e0364069800f1a5e17d417b8113081e106c0338ec1006a5b0c8e080699d9a15144474067850e4db2031c0091d763b2411c802101d2031c71394b300bf1394004c05f13220084004810d1d7e044476880630cca5bd202fc897004200240868ebf02223b4407480c71c4e005676985432dcd00260318021018e389c76380091d9a19dc33c8ed31daa005444b896b2dd63b5c02f8ed10bae150c37980f907be3b2a02fc02101d2034c0638e27001e34bc0878ebf035601e48d8807106b63b0401785112251005676980c71c4e017c2a180151da1017e0048ecd1daa3b4c0638e271d8e019c761802101d214044b780151da2175c37985ff0c060f7cb5593a510163b2c76b8ecf1db203e43b583b2802b264403180091d9a3b547698ec700ce3b0c1c180c71c4e199401080e901ae01740878ebf04621bd40a28ecf0dda1ba42f280c50d6e3b649a587f521fd002676380671d860e0c03186650012225c4a5915103a6017c06882d7002a13f202fc0630cca002444b894b03a63b1c0338ec30706031c0109151001e3b4408985d509f2005416a83f9229100260638e27004203a40078049001206340cb967f00f1002676380671d86018c33283f91daa0e0c0638e270042178402f82311d7e4e54b4280c10fe6002495a88fe80bf008407480c71c4e017402f80d11da214b40344067801e0124033857480d3474c00180c080cf3b1c031802101ae031c7138d2f030a019c76686770cf23b4c8978ed505da397c3a787731db23b5c2f283872dd6201cb184067832e008407480c71c4e019c44b91b108a9019e03181971d8e199401080e9018e389c007894b13965a0c17881132b8a3b4c7608ecf23620a4c3a784ff1446178c7658ed92ae6102c3e48ec480c7)) (q (ReplayFast.packedGroup 6 0x235607a807891a70414adf48d18d9a44c2467c5d923d9232e3ee8cb481bb1cbc06e40258e5e0092464c5452d811bbe3f086ee8257184c095441780ca105a463c77f2e15008622e80208223044492648c58db654f2461c7232c8122de38e9400851b0a34b0348b5acc6597a456c0eb2c15226e018961a911f21545ba4889833a5532443c6672b911fc6367931286570844195435b84060d6a3f7c7d725151fb631896328fd70414b3447e98daa198a3eac45f29d11f2e2ec952c89df13bc8e347b981ea4bb23cac19d1ce117b62f68fde87af0f5c96d4787a1ca221c2e547818f9a1f4c2f88a5c8efb04047eb477b80a644a23bbc15d02c2015498c47758466585a3b8c1c126a11dbe36b870a8c4f230c8c696b70c4d1da61a796188ecf112c06a80d71fe23c4c08f944e8ecb091c9be476387421f2497d40cb8196330c29885290a463a6a065c0cb0ec614f429a8ea48ec741cc2a18e988197032c83a47198daa1c0a37fc6d70fba183426785c48cef1c3c3c9868b0ced143e387850f0f2240340f246fd88ce1be237dc16f1f7d19de33b91068df30f24891423d8f6208f237bc1312a191bce38d932a8ddf133c376c7b11fdd1ba698c957326251b9e35091ae8dcb1f8498746b98bd6004a359d29b002646f233cc83d26ad19de9e989788cdf12ec31181392835032e065908c8cdb35fc30c87028c3f16ac856844c8c0304fc0fe45ed8bda1a5451945ed8bda1a643528c6c8bdb2af43458abe8bc73dcc63c8c6f15a61a5c65745dd8db6196a23ac4751dbe3b822e8c42d0856058213cc10d04f1173e0b784088b930cfc14c45ab87460bb2107c283041d16660e6825308ce44b446d843c8af715c454187ba8af31c3c0f245758fb251421acc7d706b115ce1e489d88aab18e499045138546267c48d851194a61cda287c687214d14066348c75096e326227fc19f034238d227ec70f1092208a27dc3c71ca9139642787ff10e11306267962e894b1e4c9a144a39ec63d7c79a8e491e9229247aa44778d8607ba004c5df001111d60478edf1f0e0d4c7ca447389521452235c01d004e057a22ac0d723ad1106013802b28e63fdc273443582aa052445c442780aa49ea212c3f52711107e08080b8883704fc7bd4417820e50a2208c84f10e9103e91e8874881757bc8d2929a87fb14f4ae0918b094d0f7e08c88ba87b3014c027822487734ba4ae243b3824640d21d5c459066e383c5329092872f1ef49ea843a872346ac1638062871b11741638a988717047c0f5437f809a44821adc11f047e07aa195c101061b013405a42f3826e06b446593f485d70b1c037c86710d601bc9a083f685bb1f4c1bd85ef28ad001e0038a0505a21e843cd8cfc85a328141688d0485ab1f64a5142d18e5e28143ca429380560d041a383a109650a468d5874885171f6c19b845906f509ee40d885e828b05540a2426182aa002a12dc6310c6a55e211ed58f258246aca0e946084771174a4683f684571d243a6883510d20fda0f2c4bb0e69074e26d8444836f1c6c3d594be832b0efc18b418390d63e020c0c50d28e905e622e933482ef1f841b9837d10d6116480285ca82e7173c2e5849f0b290516162800a825709bc384412581b24a6c24294390e1253fc36c818504e1042e0858139027a2c5a085cb3f026e2eca084cb8d170a17ec5b840d38142034c35286ab195d03de5778cbe801f003c78a8f05069a3c3a06dcb59026e2f32069c0a119ba028434f8cb881a303445798adb0d0e2b9a068c0d12a4a2b4a068c69d1ed9033641d94908197330c29c8ea6818f1c8c38e87b2818b15c497f93e481870e24a7040c1827e51e4329406f8996137c32c8a9880d7483c1f14069907e562a033c4cd1e7d018e3ef874a80bf117c985405b8fb60cdc3e940498b0a4a3a010c2c502b60fda00cc1050165005e3ef82bd2bb500562eb823d1335004e1d39372801f003c8208351202d003e1a9834f2021003612394d48013125c9c2400793f6323c4ff8c96800b1f6497040038006003476180051d920e14b8e4005801a3b0c17b800f07f2003476180091d76031c71380071d7e067c00180cf004203a47638113070e0e040028ed91d8a3b3400c90ad2dfe1e3c3a7877d1d9e4b5ca379692801f003476180091d76031c71380071d7e067c001802101d2003c02480131d8e044c1c38381070a001476c8ec51d923b3400c828f0a6601e400a889724523af2009c00d1d86000c0048ebb0042005c76280132e21005e00b8ec9001a3b0c0048ebb018e389c0038ebf033e0084074800f00920a3c00a8ebd11ce473200bc02102223b440068ec300123aec0638e27000e3afc0cf8003019e032c07488e700e2225c48794a8802b112c9d8935d03e21b4ca27400d8006008406990fd1da20e0c76380091d76031c71380071d7e067c06580e9001e01240068ec12362227445088eb12e20c4476b8545002a3b5437c8e6711065c0200ac00307063b1c1888ed700123aec0638e27000e3afc0cf802101d2003476091b1112e454445f838f1d92033c06580d91a5e0fe420b840d02f2098451886650e9e5a92006c00307060c0c7634007800600840868ec7070a3b241c08ec5070e3b641c18ec3019e031c71380051d9a001c44b96ef0ae63b4a003c021021a3b1c0028ecd00060e0c76196c32dc9001600183851d92) (ReplayFast.packedGroup 6 0x1ba651e86e88f0328f43c045e7947a179a3b2ca3d0ec90e3651e838c85d728f41754291947a0a4211dca3d04750e4651e8390888328f422043b3947a0eca54eca3d153922e651e88b8a02328f4aa04435947a10d2037ca3d00dd403651e936ca00328f4ae94013947a004a7fbca3d27813fbe51e91aa9fc328f49c04fdf947a3f827eeca3d2bb93f3e51e96289f9728f4ac34fa7947a574211eca3d047909a651e82688fab28f43ea4fa5947a55527d1ca3d25913e8651e948c94db28f45364a99947a2a62795ca3d1e55183e51e860e9f3728f4a9c48bd947a22f27caca3d1fed3e4651e941c9f1328f4a144f87947a4df273fca3d1cfd3dce51e92f09edb28f498642b7947a0ada073ca3d01cd3d8e51e90b6805b28f40164f4b947a42c27a4c47d25353d0639494dc9e6b1f840344f238dca15d406e4377abe20ddc3634f1f92e60f244464f1da1ca1e324ebc71112f60f2442689d69e2f0f24a014f138e1e2124821439787920e5a788c3c90df2213444a43978e220c841cb4f0f882a57aa782d2c30d8d3bfe92e8b649def1b34487866d1deb20bc4684ef38d9a243a776c3491e8e0e7c4394ee18e46560a767c4651d9d10f60e691f1264a10f276fc05114693b663f080b106f53b5e17488c295070f2442389c488731c442b8862509762a0c853940312f210e48234ed58ae213aa769c1cf03a2452a768c7e5286d3b3e42794ca9d9b212438792589d9721ec63a4c8b81765064027835887b31b4c51e845703c20f6498f815519191b461518f228b0b1b442c280492c261b1a5f5cc7717d6322a764ca3d1472576401643d980160f3c22b81e12c8a0f6499394848f8b1b34419882d0d861f144384ec78f8621da762c8391d8728f49094ebd8d9e18cc6bf88d126aa1fc4b978702921f28f44874145828a3af2760c47f13931ff4439499b9392266a75fc03701e6525a75eca3d14ce4c7c1998a388877213c208887108ca1f9421d881f0f793aee3fa94369d6b55841134eb18fba436a756c4c70bb93a96195821102ba48cc0b046eb81ea1baa751c44b03d93a6651e815529993a3e8ab818e9d0f1c547e74e83858e0df2521ca4307ed39de0ac805f106e1972724ce4907ed39c63528139136539be72e83ff1d2d399e29390009cc70c847cd4e558d1a441a727c83b0fae21b2724c837141538f636793369c6f454444b95b489f3175427c4a778d6e1632521c8370cc128f651e8a4314ed389e0ac8c669b3f088472d821c94bb29747d34d2f878a546267ec46101621f841be4cd3899e22da661c1312445290e43f8a3d948628f265fc4d3116d290e43d8a42996b04c43314caf8d16441a647ca5d1f491cd638787910e69323641b8a3919130cfc2294c8780aa530a640c633216931e62f7887098df1f343e983a12c2923661cf88d898db05bc167840898d3133c7a9412d825a5212633c6dd0cc530b609c9222981320ec9b78fe097332e647794bf998321e7c6044bb3990e340c8458d08973339dc0fd81f51dd92dd64318702965f026400144e389ce138c577c7dd296d2afe55f8c2310f6309255fc87f011b220c64b4087810e023477a4abd92b60022551cc5911063412550c45908992a0e2b8926e94e321ec62b4a61a162198252fd03f2afd034606980d094bb2974338866920d12976835866b20e1294e3148c2c949320e451cc6410c7e00b2519cbfb18ca119c60c4a3190fe21ec61349039066240a511c22d24c517662ec880b0c05287e32b90e09433285cac9874a8c4f016c2f793048227038c2c6407f80fe09bc0894389a16633ec675868719a10ca61ff9165070a189c489428385060e241944805900a3a4c4058eb2900b20144038e8e940f58ec731822d1c9d28163458aa283cf079c500c641025d27fe33487748893091c224937493f70354071861c93f3468c42f406580ca011cb2749f7809613a24fac6390cfd27ce43387d293e3042c542813f153d27be319864102bd27a67a0800293bf2e245c68791170d01c601980f3034a01c24edc08b070245ca4e4c6652766320c3498ac8938f219c5cc49b9906e18d431b953900bd26ce25d911b03c9266e9d98ae718fe1aa466e49578cce19a47d1457b8c5207342bd45498d1244244ab8548933317bca2a499788c22cb44418b58932b120cac84993a62a20cc995448d839a466448c89211256238487b848d2259264612a869f2b0905ce435886902e5263e4418cc086df3ef4230836706de4da49a3928e8a2f214424e93970a2d060e0c1905e930f27f48b3915892df1eaca5b496b96562e6c09b8ab892bf43343e6495d90d6256642888750e0a254e121840e92a3068471b494d90d617a4381494991e20dca359c029003e05920c1d39910d61c146bf8461030624e407186b28307060c22c842d12911d0e02b8743246125268df929a927f0ab415d802c927b4414ac9493b8c624d5249ccd7f04e21c1249bc2432535243e43888750e06179c3824909a8f24492483c9071b3e04e409b8bb4920f2b6c543813f1541240e09788b881b7036c58149018c722cbcace48fd9e9656ac7c248fb99f61a7c66848f990d618e49a98851165d23a643a88e7848e103a472cb3d0d85236e62b887f1a092366418882b106e5cda46bc4770d911ba60a3815300591ae636786e88bcf043c35c43fd806e0ff211bc5e7046d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33dc3d1883b024a52aca5b886710d21f74882887f29ea213c8c1918b230a0f3c13092aea317321ca6283ef255d46167f881db83b6103a8c1cc2728322cac04c842f22cf2cac55c8139000601540af4aef85822bba4e3c86904d6271c91092d899ef2afc5e381250f1e1e8c8c18cf70f4644b267bc6a10f462f1c38d81250f1e21fc82f8bdb078a461414d91670db233dca3b8ab8a30b52aca5b84b110d21f749158131027a2ae413592d900a24d248405183a25a1a8438d887f17b62cac1e2813f2456459e25884b51ea6309a8a1c9f1226305840014be196ba2c6c5f08099027e000a7fbc0e52885329e36688d6978f2afc589c7a10f4643ea3ffc4b5194d1d167cd800a824b44c40928745174e417a3a2c7451211049621587ff024a10b458990c8974b09c438448e5906623944384b1388fa2c4a58bc46101992c4e43d887f186a31045e38b9b28f63012484c87f10f652e455f488f90fe30123ffc42b22624d8c3ff880110a6417c242842d21a61d147b18a9d1de6217443d887f1736301461a8c4912d624223a2d1310e36214c82f812505d24d8c3ff878f03121d147a988670cd91dee43d912889c756e490684238ff616321ebc12102bd0f064f887310c9909a6134822683131c6ca3a849d269904968988189024a2c541e084d31d1e3f0a1e0d13110a60494211863110761e3c38d83d7262e1dea092c3c12262459c09283c1084706242158ba4878344c48b3818910761e3c38d82e926c6005c98b90ed111e20043ff90ff22c6219c43487dd2956138c215858f28e656240289143259a0d0c1e08111021a443421680d50e0e089c0f88ac102da2c5c3d18b12831344c40c4842322ce0496092905e978f2ad43cb8ab895db104c18b4125a53646f424284831ec604944014423884606260c48517962a417a0c4d13122ce2f1c1f0885310763fdc82f929b237a145c241847d031240c4aae88030bd617bc9638ff115da0ac48b1900d0c7610849994aeda06206243c78aed082a4ccc419932f2c8e219c4348707298a09c2576c7dd15d93fde4298ff710ce243c82f4ff7978e44c43c787450e9a1c7c8b191bd28b206225e3c853226220ec3c7871b262e2f1c31883d70ef73fdca55877b05d2223a7fbc4cb1fed460626c8f52978f44c441d871b262e1e3c1749363002e223c40090ff22c6219ca5584e32286044486c966e974f134c36a9168974b2e9c3cb8ba4974f2e9c3cd8bc69d1f0b0474751698f1e43a48b4865aa2df3d2c32d516ba6aa43a48b4c6351ef718dc8b146ed8fbe1bb267bc13d0d4a3dea11ec8690479330651c86c28d5733dc66086ab15b1459e42c883b0f1e1c743eb8a2f0fde32ccb2392c122c6400480684a107aa31ba8b1c2c3056200b287fc78f2bb64b04161802ca1e73d2c7ca4e838fbe3a0a874c7490e9a20cc8744e8f8f1e1d24115841d8e3e1c848904187883a061c747477b90761e3c3a288670ef53fde38d84df1fed0e36890838c9f2b1ba45054cb18036137c7ca8cb08193047408f80c89f2b1e3caba883b0e8a20cc416877a996720ec38e9316968755648794b3b96862cea658c78f0e9a1d1c26f8fee95db1e3c3a684c91f292b862f381c4890b214c242887495bf43fc56f8cb095af2b84659869915ad2b86352868b15c12b56576869d15a9457e2618fa2a2bb1b34436515b8c723dba3e8d5c30fa1455e31986cf0d93235c08f86c8a2ab3d2c41c49f78c7627da8a9c83d0c6620e27fbc83d1e963fda8a7c6c310c620e265ed5431979190609083f68c7f18fc320858f2b9e1b1a8a4d559144944860ad9120898f1b6c8a3865d0cb6131c37451478db618d47a586e909b6198a8a2c72710661c94374865c8ef71dec330514380ae51c2898d0fd0f261e7489f913121fa1e8455f84238f1e108a898d0fd0f261e74898913f90fe3172898d13121fa1e7443f842b173544d608f81eea26343f43ce913121fa417c42b9135227b1b5448751358f3a10b443f8ab9186a51ec8698c04a26321fc620512f9eda4d62627c87f189d44b643f8b9aa25321fc595500384de004a211c50d2536400c33e84232acd44860a6802c95033e047b18a80a20f1b3438250ff8d321a2c56a50fd90f643ee43f8c5694030f5422d931b08fa556421441df83be280287cc8010ffe039a0cac081032943ce08e816ca1db0ba4a5250eb87664afa874c8670cb5404631d9010a1cf047c0af50cf9372197285cc62527ae466285bc46101621b7c11147f98dae3cd23fbc7f70ff2039a78ecf1d25c142ce1e490b1864224ca064c0c908513cc67988a60a14f0c847e65093878a1292499c5710c52073449986c0a11705644dc8a0a8d7b073435e4a819502039a83bd225127141ce7a5865ca0e31b54319933d20ee57c2159c45d0cc2290c31b8635058a0acc016506b877a0efc0735055ac0a1c1a823c7072c0a103a278c877048613c2821c241032509c606c80e304e13fce40188769fe33fc443a4eb59d6a0892788c70f1e21394e7298ff29db3118476c4fed9fda48da43cc80310f1410615c805ea07f1e249a68f6708e5096e419825aa06b091c9e6501781c6200a646c46b07ed040e08180b8947b28f46464a61947a29827cbca3d1f2d292651e8a48947328f451c4903947a240a52fca3d14bd302651e8c088ef728f43bd49b9947a26e249fca3d127d) (q (ReplayFast.packedGroup 6 0x29bc60244038c461c540928bdb0582117c3c78831105a0fdca6c8131029212c47c892231426500c4bc89730ea61d5c1e489bf124a1ef42018c0506321194a2241b7850e0f045428b4f150a216c43f83c1050e04943c782c120be2f6c5958ab918c230d409c81b718ba1c545aa8c4127c6188c0b7897912e6223450989bf124a0f243a98757180a1ef451b8402836f21fc55c8b2b186a04e42608c27107e1c6cb2581b72956213ca7a80bb0132459c090800296ab3c9c5108ba4969f134c7474a8590fe2a1482f8eef168b315c3c98c5c967f0644af6863714152c6e670879319c90b3e98c934f0c66234416784c30b1d295e52b8af6961f00a42c74a85850e04943c7905f10fe217455c8c57165630d46308bdb0f26317442780c318821434510890f2a6e426480e86d7094213a2061c84f02724f8c0b78e7912f225cc4be8a130bc226fc49288cd286e21d40d687e508ca08c412895050186100a472c05527f90b2e2838564836f0b2c0db464d824a10c21e0c87b225a417c1e0864d0e311e8e19982988a132f3c7a543c190f60f0447281250f461934143878f167e2c6c54289f1078a1a94a8f922b168a3c9c25885090abd0f0672383c120be1b5c3268702878323944f8905f0f461934143878f13620f1442e922b096239dc37683c10abe142479343c193e257a4490897b2446238464e83c116fa566412592ca91cb0a1c326878f263a26c47239129078a12c447249b1824a21fc5ed47a390f62174143851f0e9e2c3c39787a5136222947ff812520be005c5a580bb0c9a1e3c43f8b4f02c21e8c59f8b1b13e2450c1e2922b1d0a3dc23d1c161002e3ffc5a580bb0f462b6464c8b7902162cba5a5c2c3036d1e8e0b08fff002e21fc3d184b1295654dc16180bb16962f825a7d31d09622e0c59547a38f460f145ed4b0f90f6049432682870f1e2d9c59f8b1b16aa2d3c1e28711174e2d14aef953713e22c3a5d3c68b0c4654aa5b3c85d16ce049443f84b117072f6c1e287a3186928165028cb70d4a2b925b3c78f050e193498e9537024a21fc5c14affaa3e188c5b38afe97072f6c6208e472a3e2ae2526c84f1de51fae18490e88d7323c4526464d850e193482f8ba70c9a1ae482f464d850e589c43d887f186a2e6c14387eb0c9a288442e887f14e62cac5a5d5e9027e2484470897b244644945be8c9d19aa4b2c366933e94e704945ed4a218c163b2c793464d8fd62884092887d10ba419c5c18bed177a328c5a580992bd204fc490800311c225ec3598a73224a193486b81c719da18843654bf5824a2fc43c98bf4976f1a743458bb68fd70a1c3c787eb20be1ae43ef90c68d730a1c35c860d10f62c547184eef8daa213c4874ed1905e243a718c12510fe309c62b8b9b18c22f6c6248c410f261c447928ed118b91fae1439627050e04943c78eef002e1bb4b2382bd0fd620b471892cf10e13c9e94d930723793bbe43d8eee9d97184c286929b1d9646f2777c85d1ced3b2e90c867c9d7b331c3458ce09cef049446d887f184e30d45cd8b2b17b612ec1e287a297d321144238be89ceb48ec31a93549c630dcc85696429903320487a4bcf86662f3a67bc87f0dc133661c1948a997b1cccafc4cb1906620d4416812f058b092443a411b823639d2052c2c5014a0df2646c8f1062d31b6428929f0cfd319e717875711e723cc7778e311f91303e3118ae98e2a15c45744c0984e2566256accd919792a4e4218a9281ef03dc3c98ad497ef4274ab98564931757ec4c541e787ba079a56ad18715a92f9e26a84c31f412f3e171946a978f0f24a024b8f88be2d741fb8155076619ea5aec8370cf52c8613780e696270f446464b0f89622174915418190aa0602574c3c9214d2a4e422884717cd24ee04c918a91cb21743d1479b8d9a1e6a3d1c13f24550a1e1438abe8f3720b447242878f361e8c89f8287157d1fb626f84cb00590ade36e8159201e39dc32e8637056d0b3e8ab933c850f0a1c00b8b12850f2174167905f178e049458987ed12760a1c4e3d08b08610a1e38d86d50f1e24cc9849575296e32c44178fa3050e4d3249dc78f178e2c4c67b905f0daa1e8c43f94f518c2309c59584e51d7a45a404c8591189250642b88f26859f2f1c82f87a30f42049487d893b059e10c43c78933261255d431b90fe92771c6c3c782c11d1e52dc26f84cb10d22a647d0912105c60a648618ff706890b3e49d878f178e04943d087a321f633dc38d905f103621fc1678b9a92771e3c5e387a10f4643ec38d905f0daa45a426f84cb12761ba4171884f162a4d3249dca0b27e61e3c4178f4b05c64d323f6c71b10aa18c43f6893b09963022499c151138e319a167cb5d107a0f144998b55161e2a145908321109e139458a903f168a0b3c0b78409124e24b44dd843a926720f44998a93026e213c2728b15207e2df4167816f236d24ce5c783c5107a026449981372232071c460884f09ca2c5481f82cf236e05bc60781cd19a924ce36a8aff155a0c8442784e5162a2b944998ae906ee454c224c44910e92e3e1e2883d159a4fdc42784e5162a246481f8c9d124a31b25aecbf716ba2e3c5538bcf16360f1c190813707ca247c48c89bf125610ea67bc71b23012f1e5e3801719ee3b2c67b87a31c8d33de67b8abea31704e4001518390761f7485e4cf799ee2f1c160878f178e) (ReplayFast.packedGroup 6 0x40e443d887f17b630ac0db88b91526217c4f2897f124a27ac4d7887b10fe1d3455f8c5d15722084620474d8f621d3482f4c2b836e22e4615482189e61c543af910f104130ae549885f13ce267c43d887f20be30ac258943118ad30ae36a87eb9da24d5238cc60d0e311d3626987eb1ce9049e0c88193024e075a20ed32b083a3c6a1c8c45d28460e44031883500410e363ef95752ac61d3426f838c96f303ac5bc4a378f6228da052c45d01492fb63d790ec97d3214448745d981fa17623b4c0eb0ed101ee28f807a889320c42244a1f848e3a8a250c4a1143d23664289396810f02240434447888e2362462c63511892f861c1921a85bb0b743e74bcf906e3f821b5c03106d52de601e92968883007422043df83520f7a3f9c3830fe52ceeab293e880f7151403d4b398fb634ca56bcad72c4522ee0d488ba95df212474348bd986651fc55b48b9818610c2289c87f10f6315c28994f48fdb21ec896469d96761a743488b388d5b1eb4a5544038e22100a284c87d1899100e31195a72a110d1e356840285971eb457740c3885e030c22e82cb0fc22de2169c7e101563daa165c0c3002e0b2c3d78abf036e1fb4061801705961ebc15c834700160f3c22e883f2846056c28488b921aa20e2165c0c305720d1c00583cf05a610d445e87a31d32141c21a83cf107e213c3c491cf05952e96257882f0f112e3e171829885a722f4061845d05722e3c1a3800b079e20fc82f884f002e139454293791ec6039c1df8081062e0b4c0af80550ad10b4e09191ff05a522f65c780c3002e22f25c7c0c305720d1c00583cf08ba20fca11815b117214244278838954b3b6467e83bd0691239641b83ef15490d1e0618017068e1ebc4724b83a0fa4144405908482cf455c2c780e302ce23021a3c0c3068e1f8422e8b79907e26c685e905e868f26c406182b9068e2154286953f0cf620cc3c48f7905ee0bf4a0a8b8f01fd0d1e1a380c3002e06dc67b8b6485a70b4c2b14b6590f621fc40d8e47184e3bfc62b4449906e1124af842cb85c60bf41658e989697473c559c05509d129ce7b682209363030c00b88e5868e22f655f81b70fdb21ec5b24641909e2de21a3c0c3002e213c215905f162a21ec5c141db8cae22f2061c42f109e030c3d682c1296e1f7438d94d9107e076c1a383cf0016131641c91cf0cae56221a3c1db109e030c3d682c1296e21a421587dd10ce1c6ca6c81b7068e13140c482e305ee19042f69049204e41841a694f48c83508c3f644c5909e417c2078937208d076e42780c30f5a0b04a5b842b0fba219c38d94d9107e2d2c26984c50c820f3c00588e5107204840af864303b6417a320c0c3109e1eb438d94d9098a2d2c16094b710d220fc51b86411361271e4e3935488071a5455940c3885e10ac43d840314e628145d280c3004a43ea061c87b080629cc502874f10fe391c62b8bdb18c22ae462080c316552e965028be9036e43ec723887f17b631846208c050e22188c1e4949a94e7417c36a84e510f6100c5f4884f107e06dc5c18457079e4de4542886d01ce1f8c308887f18ae2f6c6308ab918821a64208885f08ca279c4f2899f137624944bf943114e6208425887af062a13b40658abe97072fa40db88e910fe315c5ed8c61157230146208c490e220f2434c862929352de645c915496cf0abc15f83f520e5100e43d81b708062afc28b8b6590362d3c723887f18ae509c5b24b4f8d421ab456c440396ce143442787af2a7e0bc45bc8b4f08052de6286884f16b9100e41f840307ed2d9e28687af109e1e24419867a969f21ac22b895920bd2bfe41b8aa5918a2a92474c63311d257c2553c159219d109e1e7883f24f6109c15f800a954b0f4489081d31f412a7e38580d0868f185c1a383450e4e0f02410c16f1042448a542c4810821294e5298c2a950756644a9c95310e929ce1e78457107e4fac388829b0016508c0ad88b910723d2c17182992a4e1e124d8c02d1f3626c24e3c4d5098644847a58a0a93630b8c14c90c30f0904b64338839024204b2201c50d10aa100a3d1c2e30f45239628688552a7e43aa31dd161107110ee61e9223186106de43d81b6880719ec419863b0766019447241db89ca213c55281db06ed060651b82c12bb621a41fb8b4b0e3620ec0c082e321d50f06427965a850f13941bb41b7a0be06dc1438e9f07810a1e21781b7a0be0a1c0db8125138d0a1e82f8e47036e1b64143885b08060494502843b13622a9c57b8ae515fe2a7a4d8c9b1087621fc509ca1317352886272943710022a72497c0f5238110ee0db883f140a1b64201887f14e6288462b8b4518c231043888f230c46301479a8a8329ea24bc4de83210875288643f8a7308be206c1438a2118ae309c6308c410e2212ec42784e50c46500c1e183c9180a07649bc8f631539288643f8b448807417c20181b7050e288436c885a944321fc61a887f024a2e6c5ed8ab91427547c6204403836e0b0422f878f050e28dc1fb8149298e0a447c881310db2049440d887f10ba391c5ed8ab918c2216c620840302de3174509884f09da54fa42dca210e05100e0928bdb0f1e28dca6382c1188205bc201885a946f20d41e883d31f22536242dcc410c461c540928bdb08be20ec3c783f7026205249118a1305223fbc4bc89730ea6131441c89bf111a1eec87083c90ad6))) (q (ReplayFast.packedGroup 6 0x3a6a528d51514a2390c6114e57a37a17ac7934c838c2a138464149e193c240440164e319c62066c0018f5d069e3d62718cee91f320d3c7cf4d339cfa3a4c1a68e8899db408c1a9905c99cb3154672853d0a6a3aca672cea10a8641fa545ca8b16f61a8c54a4ce1906620d4416871f21ba0fdc7f6867a993300a42734a0d80de283263fcffd1d42067c7d84bdf9f7e4e2c72e45fb8c2a17ea3a4ce9120b614b482b44ff9dd613fc78045fb8bf62b2237dc74904561c8438f8e988bf731fc5ef85fb0df5320e55f8c559932315429b85391d6d3156757853f214517ee64b8c6b0bf6320a615d5ab1cc12bc60b78474959b518c16b838320c52b2e841951518aa3ada534c8370c6a44841fb499b8a8614b479045f78bee2bc42fc8aca88a311446158a691cad1a3e347899a8bfb18544e645f78bee17f4566468fa7661a3a66ac3591f4a4832571d0a9195a33445718cfa858f0b1c3be8e8299873c3c8a44cb787420d02651cec30f9d2b1e563887b159132768048eb7033e3f1264cd08320fa151474e4c959cf64084296901e98ef1dfc9d64c619eaa066c7c94c5b9d0240cc2969036925324a46748ccf0d12325262bc029003e057a62ac53924ca428a31dc83f02620fbc31d4c4f907e0f3c5244c4d8fce479261fd42127d530f60198031000530c674585211d19097e079825e985714e42938fb4984729447554805900a3ae2354c52d21491a3e61186a90d1e2b9a611caf30d2e3372610c27f17c22e82257c835095d300eaf5887495d72b9c57e8acf15d61e645ecc4f30bf212d4b1e4bb78972446ca1945e38bc631fc59a8c7719062b245ef8255282604e48e44baf910233725d6cb41199230345f28cbb0e222134aa2911c8a931e642fc84b50a912e5e09c8b6b8f2226ce38789b29677214c7794a978f62134c8b54a619fde3cac754431d8106183418e49d3890a214c36690d310e23c142f7858f06ee253e01481e8804b009441046bb93a602cc308870a8b470e94439431da63a15843f087af2bf617120a3c1472b45072e31c9408804b009481c414785922982012c0250396051a163c2c70fc20fdc18e883528b90c7616383f7047620d47de41cba0be072636b8be8804b0094217887f16762a5c0a3802520be2dac3328847032e46f4428929b0fca3bcc232887b29ea30d46138a3f1736312459583c50c4a15c404c95e9123e24644908967137e262449288e10b4642fca4086bb080e4b2c2eb831d0392072c07d894e967721fc012842f036e051c82f8b6b172e1f7c41d887b03062e6c61a885115623bcc59595e91232005c59d4ba790762ac25cbc87b18ae30d461391bd10a212ec3f28ef31daa3122373cc351846309c3738c48967730d45cd8c49167631725b5c517028d2cee38a862523f5051e43f8146956f4d7c43b444790623d1c2238872956b21ac43495a0941b403c52184df15311a4608c820e88772edc5d68691175d051e55a8a97108e06dc0a3887b173630d45958a0d225657a20a3d05f0daa009421d8a97108e06dc0a38ab7167621ec50794f5157e3bdc5cd8b2b184e312434a80990ae2217c4f3891b12c64fd4a9d85a496771f7426c9315288e451a55bc025152e417c21d81470daa20ec3ef82bd132621ec5078abf261e3bdc5958c2718923e0434a8c05294e07342b88b3b1fc9051e36a84d326621ec49aa814721d218d48b14a539872294a21dc43b156b10bc012443b956a2a5c5b58b97164e30c455b813f124225ec21d4b6b956a21ec5cd8711186a2e9c6204ab7972e2c9caf48c30956b417c43d86d5108e06dc55a8a0b0cc618842588ab718ae2c7e38888b2956f0f145cd4ab582622adc62b8711286212c455a4ab7934e248c9fa8b9a956b04c436a865b0c42485c5cd42eb85d60b1c1c88179201e137c7d04aa787b60ccc2298ee30715283642f868b14192a5e0128e9f20bd284e5a78ac6880312ec76a402593d60094509887f0d4a1002509c87f142528de36e8aa69427009434c8a0f90f6145c62049f1a5761a124f5c87f16d526be61a8eff184d25ae2658fa08297055c0a58fee804b0094410c87f10f62f6a2b9d1132121009643f896b036e211c42f89e712ea20840618573004a21ec82f8b2b1572391c8de8f2723e217ac1389599189125ae28b8024904321fc41048bda37a3c9c2f582710e0d042e4f8810b15b120860db884710be279c48d857310f62e6c4b593f48e9b2ac482f4573804a21f40a2887b189d100e5aa905e828b1b645f4402588062f642018145104200940db80c31526100c42f89e512fe279c4ba874d255221fc16080c32a36316c55b8a0f185a13cc5948c2108be28dc66183f6828b21fc61f40259042030c54984030e9a0514954887f036e217c4f3897518b62adc61f8c550e1e30b43118b290ae60094601414590420ae40618a9308061d340db885f10fe279c4ba8a931866316c55b8c3f18aa1c3c6168623165215cc601800b028a04c48928c469043100c3a68bd9179606dc42383c510be279c43f88bc880721fc20147478fbe1d1c41a8820917311547b944c18f620b04260440390f62f6c45c887b188206dc5e9885f13ca279c4ba887b0e9a26bc61a8623244604c462e8ab90e2a30b42b98c0513d6002c20182c118ad27ae22f8457163d26be43d8c350c46284c55a9215152d2086a6387d48e9b) (q (ReplayFast.packedGroup 6 0x51cc882817b02aa2f6a0bdcea105824c0c15b94730fae117c38e83f7106205ec3e7910b10e505ee41f845f07ee20c441b8c6f093e05ec3fd947d13e501be3e282c1004a10bc98187d71d4220fc03783f32b2e1964436406f8f8a009464582c1145e0c5417f8311085e1e3c38e93030fae3a8479a85f712d6137c0378f5506324cf455c8c5294f73e0c0b68a7b14fa42bc53f4c5384f630b64f38b2b925a2c2643d887f1042223c6248b2b0792447a583c24710ed01be3e2802505823a843eb93030e3a3cd4517831105fe0c5464585f700de18dc32e49af93d23d324cdcb09135e2c1a2fbc42f107e44140c885f713360fdc5f8c86b17dd037e8e780de933720dc4188c6f093e11242c680e3081d17de2f6861504ea3e0c56385f7192a266c62d87491ee2401c75781fb06d52fbe33680e312712f6e66a8fa517af0d043fe8e4a978715945d8ca51157d0a4e761829300592c36747912084b309645864b458d9a441c7798d7f085e1154138882f1f2e57c2585c87b10fe30d43458c4090bb2174447887f17ae21fc43d8821184e312461a8c5d07921894514c4bb1451223e43d888e858b2fc43cb8bee839721440e582c5081d29a65a2879d0f2e314a3e2c7c5085e29a482f8b15157321ec43f8ab90d323102582c6d520ee41c2538c631107e0fbc0a6815b160929a682f842b0f8a00945388a69161643f2534c3cf08ae20fc427872311863c6c534883896171f1443f86d510f631745a2827b13ce267ca4984b10fd529c63e2842b162a41c487e80251d7629c2582cec3212129c643f8a7110f63012538ca9310f62f6c6248c5d168a31041e486290e1e526a002c7d9109e1fd40028f4717863b824d7cb050dfa2c2a3e2c42b004a29c4217905f21fa1f147d5802510f6206c43f89af1d762d123e2c0250fb21b5ca5a8bb112b233da2c2c7c52642161471c4bb190f6009436b87b51c8e21fc5958ab9185a1e3c3c98b451762213c7a34c2d84f6279c4ba8c2d17d23102538c42f20be29c436c8f9317d233da7c9d05f107e115c39490fd1f26002c4618f9e9f2743f4538883f08ae417c3948f9f1e6f05540a48ec307ea0f3c41f884f0fea3cdc254900b05fe1e0a538c83f08ae417c394842f1f32002c4618fab14e13a763668e9d1d9129c643f8f9314e13e6682f842f1f323e8e36690769d8f3b1c2264f99a1fa20fc82f842f18ae0f3c7cc8fa31f5721fc43d8ab90d4a30d27d1c83f08ae1ca47cfc87f1f253e6642787f50e4646f47f44f9390f6206c5a289ae8e531f6485e42f58e52213c3fa84a920160bd43c14a3dab62078451e883883fb094c0fe4b0d84a62c32461c30b05e2230a713c25904a62d32266c4cd1c4d3de689286530976328214bce6b052e3daa7b9d34b0fe13dae8808f5d07153ce676191529d8b508c0ad8a691d8939ae2298f390715095655d82551659399e7358ff90a72399a7aec0e106863ce27accabb09fe2da27aac71d0532335271ac4bb202607924a4c8fb13651e8e18789488e4f1c9c3d149f387a638d42c689f29cbf15942b48e5f02220c5a7a3c72326f639143c24f39889a091c2294f379d323c6e3918f1a940b281454744799fce3adc7e290091e5a07dc23c4f35a696490c3e64f298daa0aca791c7db18353c8607282ec852b117414a45b98b721f8a78dc2e30b913c061e787230572084c9828337077e3b8c3fb4eeba4ca294272ccc1916b22fec5818cd1087a33ca729caf9199233bc60a8b512b2a31625d9cbb3160539367d58fb30a4e396227fc4ff29120d4c7294c2b94d23ab489048fd91fa30ac7264e3588be1ffc0288eb48e8b44843a24ae395c612dc83e499b933638d2774c68916812a6e4358a9a9db7056c7484ed982b645ba76ac08d184925364a6851a92d7137c4b54c0b9816534a75cc2c11d671eb45174eab982a0c845c341f183e23ad2754c6e115e3220c5474ae597ba2aec5b48af118851ffe1e98eb515ca52140f8c0b701aa07c22f9d3510e15140628087fe8b0f161c2f94aa585722a92257c837095d3a8616083588b0720fc90842938526160a5d2c725174931c66388374896f12dc7508cc89997332c6684ea38fb24a3c65b87cc9d4312d425c8ca8896f12dc25c8c9a9d3b1b348784e9b8c1a1f6486d4e978a0a1a1212ac25504a63142749c79116053a467a589c697672fec0b78cea950f1edc5d948df952a2b3c46f8a869d1741bc74b852d20d1302e962915695ef302c5f18ca10b3230a2579c88315752b961e78fa105263a2a504d5572472113a35ec099039a3b6a33bc87b14122b9457d8ad90cee2bda287cae715e62b6c57c8afd159e143c58146938d7a33ec675869316053a3e2c591568ac314742b0466f971a19bc5814e8d90a24a32745c8350b063e82744c5070f5e3ce2653c58b194d19be6568cd116b234143378cea9d0f334467993a31a0939f696892e70f75160e2c1928e91f723ec5814e798b124b324d9ccad1a0a341c4d98cd09cef12ec668499196b233446798c191606264467d4e7599a22fec6828c1919e6341c684884b08711af65ac8ceb16062fec60c8cfb0d7a33ca72ec8310aa22d72663c37306fa1f6cb9b47ff8ffe331a721cb870f3e2e32354d09b0d523ae2672cc23157d06c60d886809337266c79448fd91fa06940cf8f3698ab27349308c2399ca31542a3853b0a82) (ReplayFast.packedGroup 6 0x16426a890f09ed24be62f8c29172e30da479c82d02261a4e00f801d0ffa1fec1a0858d0fa5021e53483f310d6021c99d842b085e115c22f88f918060fcc1f58315061600bc2558b4509ef09d453f408794d221c42158a6910d610bc043806f1805021e043886b00dd12ae41f8ea126064aba043c42b0ff61ff422b845f14d2128c05d83f307d621a417f842f005e20fc04386bd090e13dc41c84ab0fa513de6588ec2810f115c8028086894707b41238874810f10ac3fd883f07d653dc3fe8457005e0fcc22f831505fe0c44185842f0682009c0f780870d261ecc28f86bd090e090c11489fb0946220c5ac8cad17662c0c04c82531db9128e5968c591576317c62188f31c522e6471782a5094613dc1c1892e8d27115c21587fd0682009c22f81ef10d60c5417f8311061610bc01793030d7a121c12190470d1e1a4c4418f5894d3117c05d845710d621a417f8311061610ac217802f105e20b45348a7d0f9e2a264358ab70d8929fe28780d11f0529f6428882f0d8a1b0c9b08a7c94d320b453481138f9e1f3443b910b073e121c015811294d3214441687fb14d21f4c2c68029032229f64288a1d14fa2b92233caaf08ce2aa253eca7b11062e3253dc47511062eca534c8510ffa21bc1a08027032207bc35e40b3816630a235ec6bd13f72e3449bc88316d11af69d780b311062d646798bb30d7a3062059cb2d17ba301c6258099016500be21580251d7600ba42ec02d076600fe08e867e805f20fc01f842b004a1f6c22e89b1005d1f1641b87c48ac34c9c104828a88f30bdc791400d90a21f6c006835f0fa60a4e341867a801b3a34835800d253500be01f842b107e00943ed845d0e9a00fc215802505720a4c01782d596720134145402f805e417a061c7b306220c541be830d06fe03642b0402f818627ec149842f007e10ac01287db08ba0ae441f86f122ba102c89a82d510a246f494d87fd090e035449b830d052a0dec18783110f8e0f5c017847910ba43f223cc6b908f10b564fd8b0b007e10ac41f80250fb611748ae829301860ae453482d5077e0c341bd83190d72314a534c03f085620fc01287db08ba45743c7831104f63c8c4f38319165527ee01f842b004a1f6c22e883f06db4d5c82f4293807e0ae422e83f707a610bc1b68292933719fc2d8d19325350db694d919315210a4e149836d007e0ae422e83f707a610bc061842b13360b5418783bf0b62034464185690aca17a430d45b1906a009422485b113cb1f6c63887d30f9e007c211499ba0be00fc215802506223c8c18c845d05721e3c1fb836d001611245858c528bfb09c408085fc85270db401f82b908ba0fdc1e98837085e030c21580250fb60a4c1878311077a0efc7eb837b0b621f1694d8e8d18d916c60c888310cee16c435cc87f14d119de13885fd9f1221d22d8c8fd0ced0a4e061836d09c200fc15c845d07ee0f4c4188837001610bc21580250fb60df479182d500a20c643c7854d04762d7467b802504f6279c496829316110db601f836d1e52417a251ce411e8a39a40cd8f7e86db00fc15c80c3085611741fb80250fb62f9c55f88351e6a1ecc16a830f1c9217f216ac03f085600943ed845d05720df435c8f22818700fc215802508ba0ae47508a2f01860c44741821b8b820332061c21b01850aae43d8b09264a0aaa10dc03f0856009415c8a2f1d4256ec22e842f06223a0c791833502f6565c0bcc21b0199030e01f82b90856009451795bb0fb63a8422e883f085e05e41888e831e46014418c8fa10e9a030a155c87f0dcd030e01282eb220a05e441888370e3a1f6c79a867b02f220dc175800b004a28bc3c780c30527329c82f40c38bda2a4c616885e807f1f1401f8eb9018501be5f4905e807f10ac3e282c1107e009475087d7145e1c7403784c909ba3e8401f845700160bfc2e4802d023e0484227886f0b621f3201fc7c500de5304217803e81670734778403f8f8a0094750806f099213747d082c1083a28bc3c784b10e3a4c0c41f8315007e21442aa909107ae188431e83f703de21ac4ac8ac104ea09ec4f389750c962c8c0b680b301aa06347c18ad911022b4a01fc7c505820094517806f083a1e3c38e93030bda09ec4f3892d007e4dec16a820b86322c2201fc7c5058201bc20e80250e3a1f5c750883f007e0fcc23585b11d4500fe01287fd0f8a0b04517878f00de107498185ed04f62794492831506223a8426484dd1f421c741fb886b007e009c75183410b5216cc786870304ea082c7c18b431335082e43f8a88807f1f1416080251d4201bc26484dd1f420fdc43587fd145e1e3c20e93030bda09ec4f3892d062a0bfc188871d0fae3cd439783e1052606447aa827d06321f2453e86430b0a09d47c18ac713f600640598749192a316c06a80e90706121c251803f0556082c477836d1cdd27ee13a85cb14f627ec0f44a7d804a1f141608ea100de13742648fa1145e0bfc7aa87c906320fdc435878f083a4c0c2f6827b13ce24b446b8b0880df1f1416080250e3a4c0c51787d71d4220fc0378457079e10bc00582ff0b9205ec3a6959682f7132c890406f8f8a009438e82c126061f5c7508f3500de05eca39896b92d621443e787cd068219ec072963e92d751cc42887fd0ff60d04906963f0cf505ee41f896b277d01be3e282c1004a4c0c750806f056e)))) (q (q (ReplayFast.packedGroup 6 0x1d0452140878616002c01f842b085e00bc1f5905f10d60bfc188830b010e030c77980c7083e115453e84f0818f21ac38240c381462fc43d8892e81473c9c94d80e3237d021e435808711d20b3c71e90d50fe2132c71990d71811021e58a80a30f66282c3f488330c6a18dc26a808681472c5443587b1156a1cf480784df010e028c0618637025d030e435819304824152051c86b03da08fc82a4087810e0a64016408783de0644a0c91390d7900fe01f845d010e1f6c41f874c810f10ac043842f06220c2c01f8295061a035491b845d1e460cd4063804d0fb6084c05189ef161a502462b8ab30616030a051c02f085e0c2c01f83111e460cd404380c708560a5418680d504260cc424380a306220c2c109813111ae4a6c53d4087861600fc22e83f70856021c22483d3106a20c441b83111e460cc414a8213062a10bc017817b031a266c089418d885e09d43ed842b005e56ec750861515823cd47eb81cb01aa06442f184871f063a2c2338aba82f70bac71e8be70f65021e043905e8227064427b408788560c4401f830b052a11741fb80a3010e1ecc4188f23042610bc01785fd125e397438440a3907e00fc22e87db06d9021e185803f08ba0fdc1e98835106220dc18882950fb6084c18a842b085e00bcadd8ea1058e0bac79a8fd701aa063433d805f8bda197c7c18ac915d62b6a01fc30b107e021c05184ab07de00fc02f826102923b0c51e405f885612ac217808707de00fc50480a3062a0c44185802f107e017c2878b13018e5934098878f02f609d44a489f5022505ee3c7915d10e21b345f487c3150626ca02fc42f061612ac01f82ff07de20b42e480c708562144b2681310146021c18a83110f1e00bc02f82750f6605ec08989b282f7508c3a284c32631031e750930302f6565a02fc30b05fe00fc25583ef105a172442881310146021c3c7842f005e20fc74e915d02b61f5c53f403f89560fbc09880a305fe0c2c3c7842f005e20fc01f805f02aa052411b80c714fe3b0ca5e40c790a229fa01fc30b010e028c25583ef018e143cb268131062a0c443c7842b085e00bc2628b4504ea25240898639007e266a089c1312bde044a287d42302b63ce2063c0c7085612ac42895ef2c9a04c4051831506220c2c3c7842f005e28344d98b4504ea044e068850f09fe044a506d07120bd031e2558087061610bc41f87d7018e21b2255c0a3010e0c2c215800b07ee20dc41883d30956417c2fbd1852be112ae185800b0856021c1fb83d3106220dc0518315085e00bc22484c50f66266c0c884f717ce38f2089cb71171217dc5bd40a3805e1e3c18580a3001604c41e7811300be021c17f826102923b0c2e48e99095620fc7a0842f14fd17de5b58b86895720fc3eb874c82270c2c051800b079e021c3c7842f005e20fc735833f022617dc62b84ab13e704c43ff89f3195a34146838cf319a21c3c3128e3493e704c473591bd2536220c8778c5918be30a461b86210e1e38d22fbc00b079e20fc76241138616028c00581310f1e10bc01788510226315c25589b3026229ea255cea126065622089c0a3079e021c185800b1cd60cfc89081130f663b6c82f411389963a82051c30b0f1e10bc01781130bee028c1f7815902aa12ac3ff814520bd1ffe0988a7e8147044c043830b085e0fdc41b83d31336044c2fb830b010e0fdc18a80a30ffd27268328c64814721c400f83d1139220d43fe87fb2e261a4c2c689f310ce2f3c05180e7206a21d24e4c341221627223ffc7ff12d71b6482f45f7907e10ac0898087061610bc2fb83ef12d63d045388b1320be2fa48de840b10ce217486e869292d700bc215842f022617dc09888d7098a25ac53d48d796b2306458188d718c925ae2fb830b085657bc017842f2c9a0c4454185f702b6021c185942307de20fc0898ec31072195443687c310e117de2158113098a1ecc0178087061610bc1fb883707a617dc4cd892f8cbe220c5968c5915761b84497465f94662a3c72c45f786160fdc41b8be70cbd1316043830b107e3a843eb93030e3a3cd42fb83ef098917de645871d06164c0c3eb8ea1062a0bfc188842b07ee28342fb83d112d5044e017808706161e3c217883110a20fdc098811302b601541ac8a7e9507220c57241138616021c41883f7005e0bfc217811302b2052411b885102621e3c53fca7b13672a3c4d94a7b910623e662c86e118be30a45b58c36846f3a849818f552b1251cc24f8bd6822700bc215842f0616021c41883f7026229a4b2688512bde0c440898a7b15c9044e0898867046e23e41cf84f1177129a65b48b61152a2d7c5888599170123e6215830b010e20c41fb91352c9a04c442895ef05fe10bc01789fb016623ce4418b5918322c0c46bcbfb0b3233ca089c237085620b408942378616021c41883f72c9a00bc215842f05fe214489a886f2bde1af2063cea126061964acb408791e621c44798087003610ac217845708be20fc017830b06220bfc18a886910d60fcc06388f90322007c00e83eb0ffa5c4c1a088d7106618cc3e9840f01aa02e402c82370bee2a0c3d884f691af20e459e88d691e7021c18583f3062a117c22b8869105a00bc215842f062221ac00d80c711e61f3c4178a8891e720bc53e86c5017203540f440c791e621c447987fd0d261c74063806f180621d424380d50172) (q (ReplayFast.packedGroup 6 0x23cc1634361885606341f7805f08ba0ae401f842f107e4d5c36a841f154e39ac30f8edb06c20d14228441f885e107c223961088a317cc18b444788aa09c440184f0871b10ac02f841f031a0fbc22e82b9007e10bc41f87df2ac6591c1c690d1105a01549578403082e439c1a29379089e12047b18708883f10ac0c6805f08ba0ae401f842f005e20fc82f82d50262235c51787db26ae29ea0c6c05f08ba0ae401f842b085e00bc00583f7106a0f441e99647032206342248447083e4cf427b444780be117415c83f708560634224842f07a6064401f88352c8e00bc99e84f7061e23c414a418d80be0ae4005842b08ba0fdc01f83d11062063420b441f888e1e8a20bceed0f46100c18b83bd10ea121c0718f4e88070bb42d585a2831b017c15c800b005e10ac217845d07ee0f4c0c8803f106a20c441b883f0fb6279485683310722417c41893570cbe06345794391991a331a0c6c30f077e19dc0c68f8286b7001c55f84e10bda12dc84143459cd609c41ad844f1cfe105c18b422b88ae0f3c0059103055e3d7418482bf085e330c017933d03d608ac1bf8a2c8457071c217842b005e07ac0148593068a0dfc13a8e270722100c1158099163a2d1c5a689811691100e6528be3193e2604650439196be2dfc5c0898117090dfe7a586d5138e3cc2175c6cd04e218fc1bb86c3161e573a148c139000629a404c8af68457000c715819b1db9040e5b48b2d17ba30a46218c07189642cc631405f805e10bc02f810302620a44a97822b058f23e4632429180be10bc081842b07ea00bc01f8069145e54bc0afc02f085657bc1f783f3085e0a440af905e8523315c2358593068a3dac129c8830cbd057e2178ef70d9a1e6cb1694db09ae057a081c02f085600fc034805f085e040ca9780b30457220c5ac82530cdd040e017842f2a5e0b0401f822b0962002c517802f00be10ac034842f0166220c6848bfb1a0e33ac6688a8f18321c5442586231e2d02ce5b48b2d185224ec61b405f907e040c1f9805f058e040c0ad814d07ea00fc21782910cb2134c5f7905e80bf417c2178b050856040c1f986d507ea00fc517815b07de01a4217802f00be39ac19f8e9117dd017e098913511ae017c05981e704b31e444418c5e83cf2d4462c8bf319de166460a41699a1232b45fd8ceb171a2d6467990b31831040e046905e8177002c0f38f9a817349c43c8816918bd02ce3588afc811b1b547688a0a80d3467408188f5017202ec18b80d7003a0bb202fc88316d22cb46148c4b180e073404c8ef8807f10ac01f8069046e00bc217878f0166023402f83ef00d241043ff417983b20cbc7b187028167017c034808d07e60c440bc8e8280d310bc01f80690166100c3d940e199921a7c67a40b3807e017c046806901660fcc185842b085e1ec4acb8ce100c502ce215863110a210bc070867e80d300bc217878f00d2017c0988a7f00d2023402f83f3062a0c4421787b11d060dfc0598abe80d3417c02f808d06221b5412c806928290966195837f0e1501a6215842f00d22c1436a87b1005e00fc02f815b011a04c418c8e910666235c3f5878f0962220c62c8c6318be1f9c4d0406980be023418587b30fbe0e4432c806881973e2c493408d807e10ac04680cb046f04bc82f40e1a46e469407080e310f104be94d8e57251250b2065c0cb011a00fc02f83ef07e60c2c215842f1626417c0518f271cae30247b540cb8a2e0236046905e8167315cacb851901950236046842b00be57bc017803f07e61e3c217883f01662ac43f187410f6217b477b81091106317c6148c43184a312c5ec8c36821317b46568c9719a22ecca8e40b38856023402f95ef005e00fc1f783f302620c5417f831106161e3c2178b1301661ec453f40b398ae593409895971dee14647b5952f226a02ca046c42b00be57bc1f9803f062a0c44185842f005e20fc0ac808d02121ec41634109ac9a04c47b9812f0c2a1a3c13a93191eb217ec25888c102121d240e390a9075e401c12c88de825f3b543f8856b0c6657c40e386cf2c9a04240978b69165a318c62f8c292562507a097d64d110604266568d07176633ac5c68b59013213cc772408d80be00fc1f9883f058e00fc02f83f302b20fbc41f802f085610bc1858311062a04c4af7964d025e3dac01585930f6254bc1a2808d0c2a1a3c13a82371c4e0424803408d805e10bc02f87b12a5e0fcc41f93570e8210ac01f805f07e605641f7883f005e10bc1858311062a04c4af7964d025e3dac01585190b260d14046888305d50d165b48b2d17ba318c6148c43189602640b785711dcd0bae6848cad19e62ecc2b88e4c825f04bc163c7e306d904be46b8af314d21ec409782378d1e09d427f412f8daa2fba059cabf14d2235c54183452272035c0728455016618641d784511cce413c0cf8c308227430c89c887280bf10ac185800b00be11741fb883107a6044c0974213a30a07be4a98220831b220c370417b995a39d4675412fa0be0c2c02f845d07ee0f4441b800b007e0c44215842f005e1124051844718361f7c505892e80bf0c2c005842b00be117c1fb883107a6044e043905e8187121c43a40878db246141108265081d017e82f830b010e0fdc418800b007e0c54215842f005e11240518c03018624bc3d8805f08aa21d41218486818720fc9ab86d50fc6) (ReplayFast.packedGroup 6 0x2afc12987b3000e04c4724894d11060b1a129cabb18861a5c12942c79766341c67584f31f750a9618789cd0c22044412ad29d10e500661d7801920b2414c3b8852120b9094e62c8abb17ba317c6218c071896212c387816f09e60f244c14019862e42b41d78d33001e4164296801920b902ce129800d083a1304217842b005e072c14b8ac101662cb455d8c0704aa30dcac28c4a852f1b5c4ac4295965a2aec5ee8c07186e10f46254253a0be0034260842f083a17b43ee842b005e20fc36b90bd07e60a444a682951ed2094c62f8c4309e6309214ac25304ad0a467799107105e24e411f86c484af2cb455d8139186d062e0c58f62847712dc5f542379cee32b20f3c3c91e2506666818d0519fe4f647558d0282f72fcc6818c150b5a2e1a0b4c4e1157e3ddc30a8ae2825f1f4c3e687fd2751040e081888302d101a6271849f24190196505905e80bf108c3e9403f99c62be4729868d1991003641f842b085e017c42880690572117409783cf001628240068261007e3a641d99532807f0764428833308a608241b982f720d651ac458400d885604bc217806908ba0f3c15c800b1412017c42889f520be10bc01f8069057204bc005845d079e10ac5538a09001a017c428883f162a3c9c72b8b5518ae2364acb868510660194672412f801a017c21580a2801b01a415c800d079e002c2b082d4801b10ac02f8851107e003431c812f07de424420791bd10ea2cf412386ca825f0034034845d0572017c01f842b085e0fdc1e9812f0da616c48ad8e7920d60662097c00d0892417a006c06900be20fc00683ef1e8204bc1f782b902aa052474c8ec3066a11e414c412f805e01a415c803f0856017c0068a7107de04c422e842f107e235c2358a2f1e8221445a5817b0816254c032888318b22aec62f8c29186e12ec3c88c7e801b01a422e82b900be00fc215842f107e0fdc41b883507a604bc2d8800d03330ae422e83f7106e21447918295215a02b418b823b1d2e516a097c835106e21444f290ad06620e441df87c480d301a41e7805f025e20fc31c90910f36417a097c069079e115c02f842b085e20fc0978199046e06be14b93bf035b11ac7b54199907e00bc215842f007e017c0348457079e04bc1fa8a7120be05ec0a291bd10a228bc5a589f307ae11ac00380471cbd04be03483cf08ae10ac02f883f00160abc16081991eba440c0bc905f025e07aa0ccc06900160afc15783cf08ae017c428842f107e3d047ef817b906621448de929b0f8e13bc33f41798c7a15ca059c883132101a6034905e810f2dec64d8099168101a6215805f10a220fc94d8953237e0354123806908be50945584069885600fc034802f00be4a6c0438b15237e091cace80d5237a0e9c217924d2a5e02cc09883f508d629a446b81e70682220c007879118bd02ce059888316b20a446684087858228bc051405fa0be05ec02f808702b20fbc1fa845f007e10bc01781990e8e0d6c36c817908a6080c3824199907e017c22f8ab102f606640d683d90fc506b6017805f010e05640cc842b026200fc217835b058e147c5788883195a2c0c53c8bfb1a0e2ecc6758b8d1a0a3344425870f0c463de425d940312f225cc4be83cb079a268c4bf88cd0e7219d40d681af054a13d412b8f3c833305ec02f81992b62299c5378a1d10e1066602f808707ea00fc37d84b102b228bc21595ef026210bc0178d011d520bac4418abb18be30a46258c6303320332175ccad1a0e2ecc5c68cf319a2342432985710e2a25e47c68967137e521a0ccc9790ae23d920bdd05f010e017c21582cf005e0664215883f00be117c55887db085e021c098815907ea00fc3a382c715e2220c0bd4199a0be017c043842b03320b3e36c81f1a20e080c4a9882f0d8906365f28cbb197233346648c0d031a55141e48ecc833300bc02f808702b210ac098842f033229ec6568bfb1a0e33ac60c8d0519a22a3c425870f0c462f1a0ccc02f00be021c0ac842b07ea00fc5178199110632b45fd8d0719d62e3460c8cf319a234244258c0e83332da45ee8c5f1852301c5298c4b18c6212c5744191864215c4826418d97ca333c5bd85ad1819033662193e3186d021e017842b085e021c02f845f019a0ae41fb83d3146e03441e1800b007e1d1c938818d032220c44e480b91f8a3dd40cc89532011021e02f845f019a0ae41fb83d31062002c2158086819b417c066805f08be10ac0f8800b03de0fda0f8c05f019a2db441f845f15621b4c15782c1057e3b243f141ef96da20dc41885f6831b2aa45678afd15ce2b6c425870f0c465012066d05f019a002c160818d00be117c36c82bf290a07747cd842f107e2ac401f802f0fc60d6c0f792d92c6a50b20f7c3cf03b209b40f7847f01ce3d8c3fd85030b0d07be1e7883f08be3b1c558418d946e017a066c05f08be1b6401f80cd055e0b0415f8309290a07c4014837f09d248ec55f8eeb18a9033602f845f0db210ac1fb883107a63fc40f7405fa0be0d840c6805f085e3e8c41f842b08ba45743ed86cd019a0ae401f842f05d656641678b1318ae105c86b882f0d910b3e8ab82cf18150d8682f842b031a0fbc098805f08ba0ae401f842f005e0e341b08b1318ae0d6c559841f1cd6187c1978345032a0c34233830f2475119e18b837d008e219c873844f090211467b18706883f))) (q (ReplayFast.packedGroup 6 0x4a6c8df8249048e003441f80c5055e0afc1f6890313c1031601f929b237e09240628a9107ed03164ae803f807e417a05cc8950df900fe01f842b01721b7c00682cb08be213c217802f107e13945588c03146e554452680c5019a2a8c41a83d31fe23ad453980af0b8616fcac882e710020e647d083c11d120c5455f85ed09722f7c5c18bb2818b00bc05c803f08be20fc2158729085e28dcaa8800d059654bc94180cd07ee0a6c184830b1546040c062899d12e6295472a8ce8820712c425c8abf0c1a15a2066c02f085e003405c82cb007e10ac22f883f0e5228dcaa8813115464a0ca97884f086a03144b9863b15e20332062c35b124a03144418bdd1886318c42683c90e222232062ca3317f61be467540b9a0be00fc22f800d0856213c36c80b907a60fbc10940b9805e031415c80b9007e10ac36c8b1708be0034272884f085e0fdc8208149230a0ddc5518103110630645fd8ceb151e3424668823707922134a90410397ba30a46218c071896318c3708c37109a10e2062c00d085600fc22f883f15621b644278ebb0fc60b0435680c507a60fbc8c294c4818b00fc006842b08be20fc5588ebb0fc60adc16086ad0e36213c1fb94c7025a0b3c06f403f807e417a05ccebb001900fe006842b007e1124217802f0172197c208846511061b8414a40b9807e0fac1f683ef1c91028e6548d0519c6340c67785f9018900fe82f800d149a00bc215800d0146230c21782c10572040ca978297007d028e0068a4d005e028c006842b0ff20014217952f0172044c01fd5510cbe00fc941888317ba310c603825718c6275c06641138856003442784a301461fe400281130dae10bc60181390cc6177476c8833171d04e6006883f09b604e40a681da827319744818b8f1e9503765b48c5917ba301c1cb8c62814710ac00684e5109e3aec06e802f001a10ac21780b9020620fc75d884f08ba0fdc09c846b1dda1e8c62b8b4b0262300c272865f21c2028c3d78565257650da051c03f0b1e08ec55f85ed0a2a3ebc83a907b0f3e028c66b8bb70ce22eb209cceef0019040e272884f1d76040c06ec6cd06ee239c20840b9801a213c217802f107e005c75c95db05961c6c35688692a5e20e4a0c91cf07ee057c0b384a0803329b486f400d8856003400c86df00de02e200cc42f0172006422b800d107e053c006905f0dae22f205cc00d107e04e479d8019027202e40178179001a03745514139803204e441f8457052104e682f842f001a1b5c0bd817900320f3c22b813920ee06b209cc0b902f600bc0bc801900160a6c09c8c5918be31941998e648273115c1e7800b2206071c4418b59160633ac668813903fa2374a09417ba0be05e400c83cf08ae00340bd82af031a44847b585810fe1063605c817902f60afc00c82af1d221ecc0038abf08ae0f3c88193611e9620fc00690bd085e00bc462844506120c0c39685190b8616e441c82c7031a113443786a9100a220c4048b691c622aea0c6d2fb08aa0e8447e86a915fa1f9c580417b8032003436d842f01721c643d990770016003421783cf08ae39ac7b590ad06720d140bd848114da1dba0bdca250716038c7f94179907e003400c8457029f1ca482f40b98032115c00680b3a306417a00cc0b3001a006436f806e816702cc00c845f001a165c017883f07c205e40a7834b05722a9421787e1016233f400e90bd061e0c4417b89c901a21f5405c903b204e3adc7968e95007603ac454809e829f10ac0178179001a0064059818d029e064c098817b0332417a0bdd5512a5e05ec941835b03a6220c5ee82eb18bd066636f81f083270064a60800c82f731640bd93d50331063682f802f02f210bc00680192a5e117c059918303260fdc14d82af057e063451c8c7b16da16047cd418d831a4a0c1b0835b03a6220c5ee8c5f03ce310a0e9cd0714662fec7888cea832702cc006801908be460c41f90bd085e1b7c0178179078620c41e883d303de300c0898eb5031a4a0c1b080af0b6a170c01684af09da0d6c0e98a8f0325074e4418bdd18be318c425870f0f2231320c9cb8d1766398c6844179801a006436f845f0b0502ce00680190dbe117c41f815913720adc4628aff03a62a647cd80b3242205e2059c02f001a006421582b702b226e40e9845f118a2a6436f8aff1f36075c26687b3157e0b442178519032602cc0ef8252831b063461b436198b2305467f8cc917e605ec681928310960f247e8435b980e220c60c4333934a25ec4418abb04ae033212ad24d04a9094e4418252803320fc00c845d052300343f089b08147318c5ab8c1719e2333caca8b00803310ac006883f00320fc4148905f0e52028a148c019058210bc215800d005e0a440068019052f1b6c5b340b39a0e33ac51982c709e63c3c8364019a0be00642158297001900660598019085e10ac006802f0523417c36b82910cbe00fc4418abb17ba317c6038c371872095c175c0cd10961c3c78f40198a2e003400c82a58e32417a00cca0d01662afc017842f0856094c00c888313910066017842b085e02cc55f82530f66001c00686db107e0bac46b8a6911ca0ebc19983f302b630ac85e87290d7600ac28c801905ee0a94a98882d053100661d7801920c2416478a85b90a5233b2199c00d0db6392432e8f61129a20bc15242eb885610bc59f802f0166) (q (ReplayFast.packedGroup 6 0x56a0f8c1f10417002c0ca8b0b03fb21ec3bd887f186a07745cd41f183a600bc0f7cf2711b240c20e9d05f2606002c0f781f10fae20ec231915d03a507c623e802e83df4324017414b9066052cb1541eb89be132c53041e78dba006c0ab8eb48243048450c402fa0be00bc0f1c00b1d3e10c20f0c4d30395077609f88191fea217a052c9270149076609f93d72bd1072e3d594aa835f12c42fa8efc82731b5465a93f4805f00bc09c8025035e15540c180250fae1c741ac84cf2bb63cd42648fbd107606040e5802c835f00941ac802f09b22c2c01287d70e3a0d6401784cf2bb63cd426481391f7a20ec0ee81df03b221440c18181005a18f40d741df88b20cdc16e41dd80920cd451c932083b3009438e8139005e0d643eb837103b2086c1be41db939e4a120ecc0250fae576c549819510be279c496871d06e204e4017835909b2133c1b7820b06e5072e31e81d8805f009409c95bb005d053659c8051051500be0178ef720bd00be09c802506b201a419b8025027256ec012835900d200bc18c82aa805f04e401283590e3a351c2698b39005e05340e5907110fe307a0a6c4cb09a6009438e8d4709c60cd47a5814d20bd076642881af98e642420a6c6d51f2a2fba017c025145e1eb40128139029a417c319871d1a8e1f5c51783591076457422495f10fe200bc2c48a1d035e0dcc17d906b03c63d520d7ce5b0efa56620a6c139004a1c746a38b3906b2132c2718319032a314a09cc1af027205349818024829b21fc43d8abf0d4230d209cd05f004a28bc005814d2306118c36b87d70e3a10c41b882ff1f0204e40ebca6d0e0505360129303001600940d781d706b2065449e941909623bdc012843103b221448de929b1d1a1204801814d02da1dea0ecc27b13ce25d443d887f188232bc61a41d78fae20ec231915d2606074e3eb83590e3a51cc882818d0ffa1a4c1a08cd4835f417c0d7802506b2137c26584d30e3a4cac36a8ef709c60cfc8798bee835f002c41d8463004a1f5c1b641ad90f6284c5a786a518e9066673886a5102e3bfa0cac78f145e06da0c9cc9b01322dea0c6d5b91c960d04072945481ab0354a6f40a7814e40a20c0c33505b905ee13d89e712ea21fc43d86e682b7395c0ad41798eda57520afc15f107105a63078566829f15940a7416790f631720afc2991e95056e223870882ab53d44fd414f957e29449558ce4829b42d47fd867e82931c8c78e413988fe0cf41d4412d9dc607aa08dcc2918c615c462541138ffa1fec07341098632037e2b5920c81bb3aec01240cd81762fea062d0c1199102ee4418bdc814b19a420440a38daa403a040c6cd0e0500fe5a68b410d0e2d1a017ca892b7100363c787ef036d002e215842f007e0f3c006883f005e54d40518081014a0ae43938e990015029641f800d007e0f3c217802f2a6a028c04081d908ae02940058261086a3a6482f8b8f06724a6c2728ab12512112c54e963714da4d22052c03f079e115c0068f9b11864f82051c83f001a00fc1e7842f005e54d422b80a308a6432c31591bc814710bc017883f007e0f3c31c80a32121020601f83cf085e00bc22b80bb1412417c00680c5107e00fc1e782b90e4e3c0422b8e6b065e10bc94d84e501021204073906b0ff20ecc052886710b62fba062c03f079e115c41f800d085e3aec0d740bb907e003401f83cf085e00bc22b800b055e0ae415f88c322062784051d55721b9020642789f1237900be006884f007e0f3c22b883f0176020421a815503b200bcad781e10da628f4524847f055e1c9c82f890b050d00be41f803f001a213c1e780bb010210d441c814902b2115c01780df0c8612a48bf80a3002e321406281690f5e479c2b240c5909e13949bc912e8147417c41f803f079e0034427917f0056076422b8ab126f2031416082f50145031601f83cf08ae00344279379107e2ac40ec86ad1e6e028e88087e3041229b42e340818102417c526800c8103417c01f83cf08ae02ec73580c508d6003441f884f18ae438441c87231ed60cbc15c871b2bda10cc3a7802f09ca1fe45428b4b20d60e2c07380e901461ebc7b1819501021de42b140a38b2a17b455f84730476042483a901b1f5e3f6c83d90510bb608cc044811b293e028c816879f05fe0bf456540c5907e003401f8457079e02ec0ad814d0c8200ac15787271cd60cfc19c8e170cae1954356905f09ca4d5c2ca8a850fc629b435d85c681770034427803f079e115c41f800b19860abc15c88c306160bc488180bb018a07747cd900d095245fc5d240bb807e002c15f82af001a313c39280ba818b00fc005802f0612330c06280cd04ea03447c18a2c819b00bc062803f00160b0441f800d109e0f3c22b82b91186440c1578f5d216a20e4386830b06120a6c2729379154603347b180dd020712c42b440dd8e720ccc5478e871a11033601f800b06160c24160800d109e0f3c41f842708e62ec2062c03f08ae002c15c83cf001a230c88182af1eba42d4933803f00160b0415c919d045500fe215842f018a072c01f40c5a0be003401f8855107e46f494d8b150fca1fd423291bf0486091c06a80c507e60fbc1fa81451626552406680170ff20c345a587a3282a0dec188886727fa411a066c02f0262235c01f80cd11060372066c00d2bb61eb416586ad03025094acb40c5807e) (ReplayFast.packedGroup 6 0xe0407e85d305020c5417f8ea718b6017401a890505521edc4769097231e45440458013064e47842388e8a82fb0af4031807f0b7605de3b7905e818f031c65c407f82da0c4482f817700fd031e60880c1177501fe005883b0fbe0af403183eb086201fc1b9845910d613247de821f018e099c0df81b91f12039c196802d02fa07b4abe887482fb099c78285a90101031e15e883b0fbe018c06383ea82ef0af4188883b0fbe018c1f5818326561bbc0bb842d0bd905de15e806309924cac7de800b043e165c1a5883b0e5e0c5417f842d0ba205dc1bb8003042e3d420bbc27d005a05f40bb8f0304fe3c220bbc17704fe39ec7c78f510336076a0bbce8118c2076a0b6c83b0fbe0af4031831107d611640c1886b26561bbc10f800b06961cbc07280d901c60fcc1b983f70692009c13e81e91432063c012899702ee09dc7bb816c82ef0fac22c80e301ca121c4358a6d058e05dc43b418f87f2038c06c800b0b2e075c13b8f77085a063c1bb8feb0006085e10b8f5e83af038c07281d687ef15fc9028e4a87e70af403185bb10761f7c18883eb01c60364435821f2cde1c0c13b43f199b6220c1f7cfb717990fb64418cda87d721b42e0837c843f118410f4109ab1a24644c4892b25ee042497e42b38c4a04fc90b41598dba056415943dd8632037c360413581e604d21eccb1d027e2f921c8c391191d0aee15d8bc485a30b444d743d785ba2d6a0efc1170dd5053680c919880931f7c38e8a65066e0d640ef804902990f4e60e888318f901f61d1807c87a31394242899501cd00fe34e803e879f0e0c2db43cd8e9e30821e5c2270446047cafe43c98342068c73942898512002c16643c3a6223bca1e0c7dd1f810efe8728f43276a17121d4c2a307510ece15192868753002c5c843998ed64eb2045c08b28190e5e7c18f2f072e1e540d38e50872f3cbc4a88e3a8723255c52e438d96c6220c5be438b803632621bfc701121d056e0ad837b89b258ba1bbc10b120d0dc6013801b05990dbe64f868918d5087e41d821e86db196c26586e886c31f7c39082b50e950d164198d471e950d0687e966486731b548798f4b0996196a199c9671126169c1a98814815f1ec430687dd0666460c46580af146a50b2199cfff0c1a1bfc3ee84cf1316436a197c04f24950c363d6957a8607086c4c98f7b26290bd639e814a843f1b7c10f42eb9f4a172a16ecb7b027e2c4216ac7f51dc10b4600189e906a63d5a167c1cd21ed0b2e8a68e6482af055c26a962a858f15f478242c591062e52160ca1102cd0afe1518f1285772f343c88bc885731a24a6842b7a1ca1e1c2e642af977e3d6c5da41e787aa11f4980407f8c2202ac1df807e815b02b40f3407d81ca0e9c28a878c80b302b415d807d09aa055c02c42aba2be3f72057c6df015e134214ac00b052a10c214cc2cd0512494214bc26b220d0a5682f8e9f03c90a468cf889a8517349c4f18d44850f0474a76427589621fa2130d1990dee43da12bc00b0fd908ae3ec811316610796005802504561e743c9887f03c908ae41087ed078a211c01282570ef621ec43f905f0dae16146248261045618a406e8c5d0e1e13f4459892309624fd40988f3e84c3417c43f887b186a07745f48b0a84af002c43f8b77025a0a6c43d802510420f1425281e59d763172096c0bd025a43f20ccc48510a6044c4384167897619420a4c8530fea3b5c17487af029104b6518800b02ce434c096416783321fb40b3905f025a40e438881250daa223c0f29431133a269c49191990262206cad486210cb9079625887e926aa04c431091991232206cad4419990fe1fb40b3812d024a223c0cc877b03ca50c44d389232b1a44420f2c4bb2221066667c8c331652274c25d813f2172311a0b3c12d02ce214c89e905e82cf02f4096812520be1dec8888b65161612140cc86a1237a27ac55f812b022504e635b8682825b417c06e8a31017a1ae4096887f02cd04b6005802510861c3c43f88210ef621ec5cd83c5094a0a8ca7a81e5222208ac0969071189218a441188b3124612c409c41e5abd24fe40f24253824a0b12119c7f5237908ae43f8a0e843718d4756408981123b4a0c3c05d1d7d05f60be818684271c741b740fb81f628aa064c3dd0191082e4298a0083fb013475241eb8ece287a0f0c94f21ad074e19b8a5a83970a8c849412d866e2ce40a682d50036007c71e81ad106a04b499341ad80b6189c2c641899ece45fa085c87b021502f60ad8017005e056c05e81e110ae1c6c41d87ad05d21ab40c4931703d505ee43f8a0f0d2a2afa05ec1d3005e056c42b871b0e9e0fe40ca817b0a3e072c3d5896f10ce0ba45f6936307821e24b07854f062e43649268a9f01d2409c81d80bd1d6d05ee0e9802f02b6215c38d81951d6606b4aed87ad05d21ab443381890f124274966817a83e311843ef8ba6830b3e94660415ba0be056c36c8185005d07be2c487f083a710b4017418590a6243a0add05f005e056c0c0c8532279056e105905f03a600bc0c081ef02b506060c187df06b21c740a68cb3030a07f40c08f911e6a084c242929b20d619f41be842103e1084e13887090bd6257a0fec859120107c641d806300a2297a0c2ccb30e3a0d640c2818310b21f7c4fa81811f223cd481841d3801606540f881d319ee07f20e9c1f1005e074c82f815b9e92))))) (q (q (q (ReplayFast.packedGroup 6 0x166c851402b80561f6c395833500be1f3a20ec7db257102561f1809487ff153caeb43fb993a0f261e48e6103563e121f8c5190a3600ac79043a9897653cc0b343979cfe21d2137c26f0c22566a0bdc00b1616417c55c817b0fda1c6401283971d3e04b414d801b078e0f8c48c892b14c60ea4098887b10fe40e46138a3b189202443bd43a98fd212c401281b70e323f1c1cb8e9f025a0a6c27d90fc872f434c1aa437f86161fba033c131000e0e4c00582bb026e04f40c283a907361b74996837f20be019c3f484d507a65564aff839687a7367c385437f872604c400582bb026e04f41d4839b20be0614505882f06fe53f21e1c3f900fd094e129879d07862fd2129c3d304a605bc66f43d38f261e5c12983c382de2c6a1d4c00b0c990e6e6738b5080cf001c0338185830a332c5a982950f2e33121c9c21315f62bd41c8c79d08090dce5e581b727d50a0601584b3270509c61c08281272508f620a92a51e1d081611e820504e10d865558883155908f611f823c86b721241e942178062085a078c0f1271902b623080ac814f11840534355911e0d6a192c01b1fe10c8e3f68bcc858b09fc56640e1a30e038211ac51f1515051e1b08146845f04fc0e695b72651087e31293ff2ad107fe01a8e37079d07e615e821f017903be15e8063017902561628bbc812315c40e6911726524664117891f123224844df89891256238485d86bf25fa07fc40e862d0c5e0c8c192809501221eec2f2914a80830a8c38883c70642465c7e99519123e2464020890d137e24ac52c83550f7a1f0493680ef03f216741c985df046a45da02dd3e7281e556a024c05b00910cbe60988831801006e526801a865b27e444742d196be2d6c5bd81d91621006e00d910684d734ac70385271bf5006e366801b04d6080caf886c7105e31e4196426b8036002c366962d037e1dda00dcb3b0035078609282bb030a07842024207952a2d6c09e8b7a83c304f41094185824a2d4a040c2730c9d006e0c286cd040e006c43a8877105e1b0caf8823f05a2044c0409573263255cc012823f25364d840e38877143a57ec2b587e510ea2104418800b049610c40e1826b17861e3c3d9830b0c1a078455088d327420cbc5f983a9187d0cbe20287151cfa26f44e189bf135a238c3b0832f19722d1c3008bba865f0e441ff83fb08ea25143118b7a85a3002c1378430858f241c0f28a2680371b346bf801a829f079487e401b8d9a0b1c1218871105e57c49af832f08fe01fc8de8871105e57c436686c32bf60614103933d04d6573c0e18029003609ac00587030736053c3d9830b0c1a04b405a837307e20b444fd439b8b5247fa197c871105e0cba103c2071cfe0e6c77a887087371b34163c5e70e05081e08686cd10ea21dc417839b0d8617bc10341858d9a0f0c0c2887110ee20bc12195f126be56e403f826f058e0cbe46880e6858f09ac00580e508fe573c014858f2306018c231423d840a22e20c2c6cd0bde06146bf82079f2e004c71c95f0830b28742f786cd058e1ff41d3882f106257c40c28b171542573c01480630b1d06162f782c7105e57c43fe882d10620e941d38a1d0d9a06142c78703005220bcaf8800b226e081c52d95cf04d610c2103c0290479061600586cd0b02460c3ee820708c643c419781852ae6458c3a5432f865e3b7c3a541858d9a3ac426e818505624e6a1d4c3a916bd105e99580bc831b32dc0c641e183c24b0a208c3f5142d103e1e282b8867b0cf42314109839a04221d4c3a917e5049eaf694e5024d102e4358be887ef241c89842c997f61e445f942b5a8b60f2a0aec2bd0091016e38e805b056a0b24707858b00590036258800c809b013408f820902b90fce5a384f316690fae419873f0cc10f4e27a87170ebd0a4eb1f8292859b00ac00f82cc8577285415d437b81ea4d9c01a91f886ef0f1c3684367931e30ba1a4c6fd27a216b2196cf6d058f21c4157c3a710e909de4cc818c84bf1adc8664217915a03ac94a421588760aba0d9c08301a1058e08e80470366058a109c213218a2be2109c7931d2507a635588fa831f03c4455809c82c7002c0b1417d80ba08c42eb89db231246ca0b6c6b728a9031e247825e81833594436408ba6b64fe48cb40638016005c15e86ef00c602cc060821f06f60584b178183145e17b404583771ee9030682f80630166060c15e837b2c5e28bc37780170182031c0db8405157e40f43cc81d70d123342063c183057a28bc1bd86ef002e58bcb23870d018220b40058b0b018d04a634586a107a5031e0c1892908b2101455f903d03ae2124279868919a22ed460687e7078e4794779927c8183060c9da84590962002c0459095085a00942028abf132e13cc063408b89620d2c0db8405132e2afc3cc90e319a203045e6407f801610c2031c063105a21c404580630e3a1c844168eed10ea1cf438e8017074e200c2f785eb25de0af403f408b88b202ca03fc3112411018e37782bd0fbe20ec7de932b00c6132418883eb02da01fc10983670156022c0128f2b2ae200b4242885301ce20e4172848302520852045c2bd00c601fc2dd80ab0b6620ec3ef831107d60d9c99586ef02da005c0c193b509621cbc0be808b030640f455f818f03af220c675418f8d12553a045c997080a11640c1800b06962afc06384f320ae422480f908d208a) (q (ReplayFast.packedGroup 6 0x294345887f188a2f5417a8b26814b07940a0400d801a012402f905f10a620940528ac5029d029600680638092214c42790fd10f621fca7a882103963172006c04900be11cc82f801b10a6214442088250fae02f414d8081202a029443d888f00c61cc4325800d13f10296024885116150206024905f08e6006c429885100d71dec43d887f16162084034c13f27b63122031c97d12464644410404980c6017c035835909624c0c82f801b0102214493e884f080a11cc418806903e20124052813f0ca225cc97c836d06a901a6429884f0102017c031905f003601ac1ac8069260651cc42884b10fae49f42028473001620940c69015127a322c052813f00060b440ec960880d7417c00d808100be018c3eb885124fa11cc0058853104a0a6c15e80af116e09dc2588069202a0c6405d83ef07b20b7466d83c500d502ee1398650815f0c2c82f806301020af414d801b00be1f5c428927d109e1014239800b10a620b441287ef268a12c40979015127a322c052813f00060b4420d809906dd02965a38b59166e0fcc2a48b348103018c416847120be018c02f8851003649f42398853014a54bc2f6813d01020d64258864f12fa248ca8880cc81030a6c04084b106fd029682f86d700be02bc3fd87fd0176029438340bba0be1b5c02f80af0ffa3e0453640afa0be018c02f87d7003620b472580af219a119a057c05f105a4dec057839f10ed02be02f80631c9615fc82f8177014b099c59040638176213c202847310a621440578abf21aa001c27980a504761384884907912f24eb41f889a3210e40bca49875900c5029605d884f080a02bc55f800721aa017c239905f10a21b5c3ec83bf014902be42980cd08e6417c00d83f50176214493e884f080a017c4298841105a209400580af0dae1ca4306951f2a5e3e0454d908101c60cf2057c3c5275e2a8c3878a2909761e4410f80af158a0fba08dc97f124a0f1477d816f08121d6c33a40bb90a23eb2052c68929cd018e5f9840f19c5017e429802500c6417c00d885124fa213c239800b1082017c5d48341004a1014235801b0f2202941e291fb116645f448c84b1097612e41518abf126e02ec08d8caa81771b5c0129511063a54ba052c0250175017e4298025109e1014031846b20be006c428927d08e62104412805f084e02943f090bd132e04fc90b8bfa814b2144427885320be006c012927d00c6109c202846b015d017e005832320be214c012801b109e1014031846b10a249f423988411a1234145fd8ceb19e632b411b83c50ae23c9402f8b1f13b24a9c3aa80a4815f34145fd8ceb27722e32031d05f08e6006c0058853109e2144420882d080a49f423a8d0906462fec6758cf30e2a0f148fd891912e6018c656857129762afc3d89647171a4644a56948e80c7417c4288ceb00160c8c239884f080a214c5fd83c5105a1f7403180af157e0ae4258845f1ea511d6005847508f211fc5d4905f10a2006c93e884f080a214c241806316bd120e38a8841078a27644a289ab137e507c2b586ff00c62dfc5778b6e88ff018c5c54479a2f6417c00d885124fa213c20288531082006c23c80bb02371c541e2811a88eb002c23a8ba888f3002c5d4447590a602ec82f801b10a249f4427840510820f1423a917b0e2a046e4a28883137e046ca0f447590a23ea4427840508ea1f9c8bd4475a0be213c428834b015e0f1400d927d080a210455f879909e6220c8f2871518c511ce8889550867b044c073937b06620cf2238c7dd286911ae38787151a050cee19d8ca2812b21f404a44678fde117e185874a81c7038c11542238446502c113445d8f5e526222bcf1923ed105e48d958c85eb04fc9ed415b82b60bd420b445593ce114e28987ec889b246c225c29b06cf465c44743618d4e0d9a197c361065e21fc43d812520be002c429827b00361fb462481810a2e0514888822f0ef506060c0905e86c3049482f827b1e9206060c08b0a865f04942168361089609ec1b0887d065e21fc3528bff162a2ff2225c8450d32217a090c83b02410eae413883b15b902461d58090830f0eac0c340158756005207dc3ab01f511261d591c0888f0eac3e5444587564f1221ec3ab1e1510ee1d588ae88730eac8b94435875644ea218c3ab22650f7623087db0db23f64438436d925626240e683dd25f90d161a2836d0cb910be15193fb23210fd61fa8cf3085721fc624406b80d642aa1fac87b1106312a13bc2b10f621f5c38e88b7025e31a413b41d388b2074a010c0211e950ce6158833884bb09741a883531b9509766d1834f1b490966a768160848309047e740ed884a0fd492b404f809e06b2038c1a501da07ec118825d00e103de1c981e901ee096407042c7920e049416343e595be338a02fc00b0c8a417c97c84430c4a25e44be897b12ce26fc49185a10bea017c1918d0907ca1eec3f291bd10e233ac429952317f50f960058323103e1c541f2840514420fba02fd2f9088625e44b385a10bea169404789bf0c4a165ca778809101a220c55f8c6329e24b4c1a0840509ca1eac2c8805e80830eac020442397562c6404c8b5a884310a403f43ab884221fc211404980920eaa213c00b0645108e210887b147d1086522888314f106b62d79348815b20cc31b86330c6a00ac0d680ad0059107e6b08d571016359a02fd09f1e5a) (ReplayFast.packedGroup 6 0x218c037886104ce0efc413882523d1099e188883b107a04342708273157d079e188810d157e079c70382198a62387a0f3c10d157e151c2998e028223043455f806f1076209c412883d107e0d2c08882cd060a49ac18382ef269a146410c411186960434037811103ce0c3c133926521ca583c7a1801f0e9e0a1c6858d151a3e348c9a4859705720bec1cc8d171a5a0a04a318d19157a23da15cc10d157e34ac149c53b1a4d0a1e086806f04ce583c55f831104e709cc13dc5470a7a37ea139cdf70a7e387a135c037006a36a2133c30f021a2afc188821f24420866135826704323482133c5250a66347a10fcd491a7e14cc68541e782220d2c086806f10c621840f3821f04e60c4c17c957704ce386412ac10d1076209c412825484e7087c08881e7021a2afc1398d2504f338042988e14843f0d2c08881e7043e09cc0868abf06222732139c10d157e25041888c22843f0434037886310c255dc10f8267a1ca25042e2421f85f20c4c086883b104e20943c4821f000e381a10fc313021a2afc29585291c3d079e0868abf00de218c41d883d10c2350c0f38d3d09c20adc2e58d3f093e14b4273804b1a15079e0868abf0a6e14e46a483131a15077629f85371a49044641d883d021a218c0378861011e0d2c0ee81e704ce044410f82b709c22afc139853b0a6e3852139cdf50a8237da10fc78f157e218c41d883d10c2380429b85451be2087c69041118f1e043455f8273022237c429d8e0284cf079c047826704e60c447034273872a0434037886310c20adcb0289dc84cf079c047810d157e01bc431883b107a21841338e191c0e0adc2708dfb0a6a387a133c1e7021a2afc189826704e6349468f82778a6a349a139c10d157e01bc41293b7073221c2133c08f021a2afc0378863107620f443084e1056e348470085431c05079e0868abf03ce14cc293852d0a62385418881111bf5079e047810d157e079c1338311022237ec2918e1e84cf13b41ca810d157e218c41d883d10c209641898d250a42347c27085cb093e139c00e83430f922f0212ccabf10c620ec41e88611c3234ac290821f1bf5079e047810d157e218c41d883d10c21e3c292852b03ce37d4692821f89c20e2c220804b05d5079e0868abf0a5e14943c78df702230e54086883b104e20f443084e1088216a41a181110f990776047810d157e01bc431883b104e209441e886103ba138415b821f04b21e3c29981e705f209563c4800683cf34641a88d1483bb023c0868abf00de218c43081dd03ce0adc10f852504a9079e086883b107a079a12cc25906a20c446e94259862236d212ac1dd021a2afc293825506a2374c1898d1884ab222c6da421f9b560d446e741e7809208ea0eecda906a23732062cad5018905de502812990f654ba086c311107620f441f8177021a0c3c0f3812903ba05841638d4f1a1a06ac6b141dd82ee043418781e700de087c68981dd2ab209520eec30f043e0434689817703ce01bcb1281dd04ab343c0d08d26843f05dc08681e700de087c12a81dd1ad2068c6cc425590c621946a78221033655646b4421f82ee04340f3806f10c621940cf81a5043e0884aac8d4c843f05dc08681e70356067c0378d7703bb218c432883d107e5564143412980de218c432883d10c220fc6ce8d2b025206946bd80c12ab207720f3c83d0395077608e825883970124a97410d82ee0bdc03f81cb021a209441582791faa115c12184288397218c41283970c161c0a0cac1f51b0d060669593cf1a9105de0bb818120bd06360bd81b71c3d06063058b7482ef417c568886302ee0ef45404177904a09520a0c2a3143504ae33484068253067c071c30f1a55033601c8d5080df218c03740bb907a0122057ce191a562afc52792430a7237ea055cd171a421d7469640a58daa0d12040c3db19110126024905e80d71a841b04069a6b20994136811307b9012602486d9001a243a031c32f13ce246c22580bc80bf002c19789e7024a114a024c063024a002c024877b22221fb40c081dc8093018c19789e7024a017c00580491e92118c8c1845280c7053c012800b0036018c55f887b10fe1fb4410877b2222312409f86a127b5018e669805f84ae04b414d805f065e279c48d83e90ef604fc888405f80be444400d806a80bf009402f800d1d82006c94d8e8d0902018c88886a50d42039c4f5812b157d018e888887b10fe2084034877a80bf017c02480631d1a4a6c096829b003600341b3892313da0cbc8df824912b20a4c86e8867025d018e012832f13ce44443bd8417111d017e00d805f024a01ac888405f814a279c585827a8093002c024832f13ce017c0f3808100c50296226812c8103006c024805f0102066430880ab065e279c4ba87db21b612c4585887f0d5e294c32540818392002c024805f03ce0cbc4f38063923604b414d83670fd9006627289950fc2121400d83d114da02ac7be801880bf012419789e71236049400591110fda1dec0ee958d02f63d241aa404983ca03bc87e400d801a012400584ac8093002c3f6800d80be11cc82f801b109e2144420882d104a0124006872900c602042ba80a5015e02ec14d819506b212c442f89e712ea110c43d842a8177242419640af905a11c2052c129280e133c1e0922f1d35018e412905f001a0124239801b10a621440318f3b03ca))) (q (ReplayFast.packedGroup 6 0x13c08c886105321f4c19b8331007e34ac1b28d490062371c0478de3070603d47038e110bb6179c7118d9d04620864224403f86ca17ac20280570232044425888631076209c412882b107a20fc41482bb116a3ccc2f3890f229e19ec93e8071048e0354242803e80e320ec003840500ae04444318865107a20fc7c3860f044607acb0086b318ce0e6a01fd0b7007e07641cd404f80220bc4412830b104e015c08887890176101400985eb055e200a009ce092ca500460098010807f20ec164401388ca3cca008c2f1017e01cc0cb80110f1e059428f80130372159408f803f116a10b405381270cca14140bf8039127e38746cc8dc30462023c6ef80f50066018403b8897070601c49dd8d45009e3832093d23b00525c52053c18d1bcd00fe0dc8197011e218c413882510ca52643c2842d26c2324c01f8dd51bce37ac6c78d8101ea07d41ef403fa6c2147c431883b107a20fc1249715074e48641b88451020a0d2c0538d31007d047e0dc878f10c620ec413882510ca20f468f8d131a3a349c20a82490c9200e40c286650f0a4d841d38c931a2211440fa803e802702fc0398011002604c43c78dbd1b76047c45a86491b85047e4138825024d004e05f813100e600443c78165104e209408f8d71024e004c6b8411f817e01cc0cb81650a3e023c08f8dd51a3a235444b88bf02ed06363248dea82ef37ac4448dec823f02fc098807300221e3c4138825023e049e5708784823f02fc039801102ca004e45a81310f1e209c4308565038a17a408780131f121f3c0db84050eaa38843248dfc817f01cc0cb80110f1e059428f808f05e2595c08781bf037215946868d571aa635342f480f511aa093c44b8d5922a2004c7c48d67017e3552053cd99051635140fb8d8480e7004403981650f1e1592050c7570809026e6ae87571aa501ce039801102ca023c41d883d107e349c6ef8df701ea00dc9718899114a02846b182f1084a03b40b08dc3023a0d2c0f98d770136351403f81fd07f227546cc40a1806e147c41d883d107e019c163874f0a1a02846bb819b039502860478ddf10c6219417881271b860fe4086407380221e3c0b2883b107a15942f4817500e6029c686803900ce06740d386650142343c68990430c260f42053c08f10c620ec412882b10ca20f4430883f05e210940768161023a047c68780a70342344c10883791f121082039c1750a3e023c41d883d034605dc178842501da04741a58d6f1ada0e0c039417782ea06ac0d481a3104a35346a7810f047a21d20bac83f0c9a54ba039c0731226462446a92e3034635ca039c0f5104a20ac1db880700fe0494214952f034606ac6be85e71ad100460b2851f011e218c41d8865107a21841078551172634ac6f18e1f006e03d400880c105e2371c1c195b5112e226444f88a5122a01cc076834b24163362039c8bf011e378c0da8d7b05e2371c0df8d9d13aa0fe407a8197049e37bc116883d041a05d43ba81151b0e1044104935f03e635243b48dd28023059410785511a56023c6f180f5172600dc70f851f10c620ec4138825107a218441f8649035200e40398665112e45440bb82cd05e248ec6e387850d5e1d3c1c1916d05ae374c13e80110ec638fc45d8d490b9a21fc0c9417782ee059428f820f0aa234ac5c98037011e378c07a8e1f035201cc44e89851132251c45280390cca19242f4882710c20d2c0ca923b2bf6124c70884bd25ba165c6a4810506ca186c3e986f1031a1ad20cac08f0aa2387c01c8665172619246958de301ea00dc28f874f0a0e08ec45d81951af608363348e22832b023c6f1820d03724d840ca8d9c8477045449f417782ca083c2a88e1f0072199469581a9107a05da107c16506161592106c1b9107a0fe420c8415021a1abc6dd84891b1505961858abf02ca09cc695416582ca2afc0f3c53f052505961858abf1a3e09ec6fb4119907620f424f85a909d1044641d883d0a96487a086c3832d9e56d2071c8250805023e086806f011e0c3c55f80e3023204442f8816b0526347a08cc11901c61e3c12a411981c60444047810d157e01bc63b82f9299d038e188808f01c5044617b830f01760444047810d00de218c430840502ca0efc0554111811e0444086806f10c62094430874f02320c1c17d8313075634b468a8d1721ca09fca318d2311ee45e41068d190176059415b894106be171414092648233209c4128785023232420b2c08f021a20ec41e816482332184413806f021a43943e6808f10c620ec41e82f905de34b46958d15036e046415b816589c208ec68f4119836e023c037810d21ca348c41d8941287e347c68c87330f6e340a047c10d00de218c413882510c2079c13383bf011e0bdc8f4408f821a2afc08c853f03ce01bc43090e510c6099c15b89410b8a49940148829011e32142f4906b10560d7c771847706d209ac41e801f107e059424983bf0e9e21941cc877f1b8e03046c386911ba504660f3810d00de2184872886304ce0adc4a085c524ca00a4414808f190a17a4835882b06be3b8c23b836904d620f400f883f02ca124c1df874f057237346ad8d830efe04641078dbc811f079c086806f10c243944318267056e25042e2808f050d0ae60f3810d10c601bc4308267056e25048728df31076209c3e68dfd05720beca1f8dfb150e373215cc1e7021a) (q (ReplayFast.packedGroup 6 0x2acc07140d380220024066854b00520154431883b10ca20f40698d23093e55b42d4811915660354071cc871f4e089a02ac78f104e20941d2878300a9034e0698009019a152c075878f10c6038c08280ff0c363db438240e381a647d4066854b1a42004468a808f1a3600a428f8865107a21841be8d0b06a603540f99203114e45c4b0695c50e9e1994176842d16e5035668a808f1a36342c1a9886110ca0df441d883d23fe20fcac9812d07ae3432069c0cd0a96348424c85db01d6004468a808f1a3600a428f80090b2e16ec68589fd114e228c8b8894326ca58342bb8d2d0e9e1ed41d28802819b00243c78011011e20ec4138861157e001c18b80d5032e038c2cb81e7021e16a42dd80d30f9a1dfc10f80cd299d043e68f85471bed038e004878f0022023c41d8317000e2afc413883d10c2138452885e90efe186408280d30f9a46f487240d390c2023c432837d107606dc30b80d281ab002441d80070022023c3c7831705d24902069c0b51c850336047853303b637641a98daa818f34543998d1e816b023c12e8d3b1a6a0d3469c4077874a17ac0048011011e20ec413882510ca20f443088030f6a012443a8413215a0bb41ba87d3003a277c0d6825d1a7601cc69a405585be0b94071402980121e3c008808f062d0026004882525c9002606680090a3e3ccc00880291c3e36c42ab85511bee061401a808f1bbe56d444b894b1c0612548c480f500ba2094414838303fe11141fc81151c3a19ec2f09715087249fc0b88d7680530334004851f1e660044014805500ee155c021810f016a034c063808f129645440888da122da368a05ac51f01aa225c4a59151016a147c0478111822237646dc8dd7092a064a088cba3033636f44438dc4821f00440048f33019a00a402a82ff00ed035604784a72b6a3632069c10f1f11031e44b851f2b6a065205acdab1b52221c6d940778a3e023c6f18db50aca381c07a803500ea225c44c894b117e4544452960d174638446e3957300ee035202ac029019a002428f8f330022023c2a8854b1bc636d402180f500ea225c44c88bf22a222945d18dc700ee374c1bd87b5118e015471287b71c2101de1d18db5011e378c4328861051e01dc08781051b3a0df46a4935d240607dc6c34077a53e3e243b28e231af60fec4ff8d8680ab023c2a88de317ee4fbc2cb89fd1a9100a606680090a3e3ccc008808f10c62194430874f00aa15442a58b931bc6010c07a80751132251c03b95fb0a3a384400f84930052030432484bd0b2e16746a48105016a4d2481a8f8706e900a60148e11107a20fc82586b3032e07cc5bc8d492bca36741fe8e2280ef002428f801100aa152c02180cd0aa2023c6f180f500ea22644778897117e463c3a78f330cca218c4328861007203046da808f1bc611945768317215a16ac8d28dd304fa35ec1a68381064e068c3ba9329054d015606680090a3e0044047886310ca218403b8de31b6a159470380f5006a031c33280390772030470880550231031e004807700221d3c79985651b6a023c6f1851f10ca21845768317215a16ac1d183751ba6009c8fa816924420d34b8a859704860f240c0407780223ccc00480cd0aae010c812851f10c6209441e8829009219ec487808f107a034c1c480770bce227447581111bb2364c70282310dea031a088c83f107a085441d80c501a603445d7866709ea35e46fc8db31b3610b4b8a829f022a061a066c0091e66218c412883d105234ac69385511a4203340248d290cf6199c2f3890f1a261bd466e40cd9a5600242a880cd05fe02aa075c60b20bd03360048d2b107a1ebc024840480133ccc008808f10c620ec55f80eb0f661d3c0668d1b1a4e34540888d1f0a4634842f4876b0ee634b468b8ba3023e308447b8d0b12b6041450186191a46165c0048d191f121c12088cd151a4e023c68d8abf1076219441e886109c216ec2cb837d1a1601ac1a989fd0c12184411a88a7264646340738ba30746345a066c83b002203ac3d9874f157e05dc2f481271b6214f46d4816b0222199402a80cc824f20ec00880eb011e1ecc3a781770ee61dac2f48f3302fe05940b581111282199402a8039024e355a0b2cabf1e6620ec00880eb0f661d3c0bb876b0ee605fc29e85e9023e20f40b28dbd1746454444b972d00920d743518697197105fe2f4805d011e377c7108dc301ea0e1c1628c2111ee46346a2895b020a280c4a086191c1a37dc2cb80090bbe374421c82291f0d05de0758abf011e20ec41e817702fe0632075cd2b1b6a387c075817e8337023c6ec8ba31b7d065628f808f107e01d4253807700e236340cb81a903fa355a0c9c27f28bd06366ef8e030a4e37dc27085bb1a8a30840c2c2ff1b8505fe55f808f1076219441e88610a7a14c46f88dd909c216ec2cb837d1a7e0d4c0ed8197046905de68a8dab0a6236c20b2c08f1a3614f46eb41279aa63084001411f811e219430e861505a604140358ddf1b8630846a2406b957e20f4035826281d717a4431886510c22afc13d816b0222199402a8039018103566e987b506f502fe04780f500e2376419586670072355a053c29113f901ce685837b1a7101c604780f501d634ea027c1bf03f9010e1358d1f0086345201fc2a317390046412887500220c2c1788825104e015c088878901761014009883f1076) (ReplayFast.packedGroup 6 0x23c004800f00aa00443a7886510c238640438e250efe381c527807305e201ba043c827104a1f9405b8782801f01540088009010e003c3b9877f1c32389405bc0b705e236d205bc80b070e20ec41e80290a3e14e46fd84e11282165c4c38d48805300d441f880b06460e1c41d948b2b6a0a8c4508d0512e221f42ec400f811e002404382d905c60154008874f107620fc17f8e191c0e324452780730baa1f9425895e325d636d401a95b5112e22644a588ef2c1a3844ab680291ba6003c1bd80a789d60aa2043c01100ef0bfc6954073949e158c55f406f86fa36d4ab680352b6a38448f591c280ab0044004808f1bc6377468d87731bb214b43d78abe80230bc4037808f0022346c0048ddd0a8a1d3c6d288c9113e0ba44da805480df023c0088009101a3772014c7c90c2d00463a78009002200a440388111c361dfc004878f1c0214cc55f8563011e0b6441d886510c20bc40218035257a4bb444c8e0b114a17bc24f956d1a860df44fe92030b2e07cca20807326e100a63a78011001200a417480518a3e014402ac7a90f4a20fc0f2905f21021932028c9b7114223540cb807e80870bc46d74029907620f455f81dd0a6615147008df5243e1dfc270894100ae386c2cb8d43005236ba008c009107620f4692881100222afc0ee852b1a3e34842708941243e1dfc2cb8d0b00ae34b468a8029870e261a008c0091a4a20440088d26803f55b4b068d2280231e3c0048863107a52bc38183888013023c41d883d002200243c780cd00a2159400f8d1b1a4e031c18b802902f2143469688071d7a3412014c011011e00243c780cd00a2007c68d80c7062e147c41d80bb1a0a201c03b8d2c803f00243c780cd00a215940088043011e00a46ef8da51bae1ccc0ca889f136a0c5c043806f011e369439985e90a3e20ec432883d10c257ec28e80c51bb6007c3068613292a34ec02a8375016d021e3c785650a3e218c41d883d0e9e143417387a7018a3d8c7c08ade805300243c78011011e0c5c01480cd0a3e0044028804301ea002403a889f136a1e3c2b2883b104e20f443080870e9e05e428680a7100e36dc6fe87330f4e03140db8adf0c1a1f3409682970d05029e3a7851f0f521e941748294810f033428f801100a2010c004883b107a20fc15d80bb010e201c1c38d0529160a8c6d49627046d021e00480bb107600a43c780cd00a21594008883d1052021c053839d215a10b407b818b1409029e41d8d05011e209c432883d10c220fc1ba8b8d274e02d46d48db7046e231c2d787d2810f203c00440718f220e4202ac8b5107620f41ce90ad024a10b407b817508f61a346714029819a147c0088051008603d40048075113e26d448a878f0aca36c46fb873300aa38340148071010e201c71088c7143a1ed41bd8dd0810f20ec6828363024a42b46e840718a3e1d3c0bc87a5100e388202ac0111b6200240288df70e66033428f804301ea01d444c89470f1e15942f49495092e351425f81050b2e186c4318825121d0146066851f001200442a5802900aa0144693808700e23832043c08f1bbe36c441d8865107a218424f956d0b5255cc0718ab306fa3514039c12d022101c6066851f00a2349c0478ddf002236c401a95b5112e252c2a58e030052002424c87b903aa1d3c03b8e2080a303342a5808f01a6014403991f500e2021c0798d8d017e3782038c08f10ca2184008807124420dd4004878f019a152c07f81f3020a20ec41e807323fe47d402880d30052015428f8827104a03d407580352b6a029c44e88eb021e38146ba95c11b2647dc12081b90c161e0c07b410f83e608446c995c11c0903ae07a81f30a96015428f883d107e36ac05380331aa2557410881971b12235444e88eb2b8236ca038c07323ea01440698011001203342a5802900aa01c404380eb1b5634d401880a681d701c4430808f10ca0df441d883d23fe47d402a851f107e00d4ada8899114a029c69f8353240607ccac9812d07ae3572053c51f10761ee41dc874f116a0bb4346842d0425021e008800900520154066851f011e37646d2803507724bb4335874f1ade1064176407380a2034c0088009019a152c01480550a3e023c41d883d0b2e183430385bb00e201cc6ec8da5006a0ee4976866507121e44062407380e201cc6d58d3500620ee43338db280e700d4ada88971132250c45289fd1a7e1ee42ed84990e9e1d4c2bb95ad1a95014606980cd0a3e004404780510b2e16a42dd8dad1bb6029c6a0405181a6004400480cd0a9600a402a851f0f1e023c41d883d00e6041407f956d00a207cc6ff8dad1bb613a401a95b50926225c44e894b11d6075470985eb0c36039c3788f6d04523c1c6ca4073907620f48ff80d300220024066854b0052015428f808f10ca218441f837d01d6564c096810f2ae601cc6d28d3b1aae021c211814107ad01ce3da8c3d002204b4430808f10ca0df401480cd0a3e00243c78825107a20fc08a8d3507ee01cc216946f215904560048011025a00a4066851f107a20fc0438423022235ac6a889cb007206a41eb83ef027e362434383af026904463da878f1076209441e883f06f60d4c1eb89df28de3552087c861011e21941be883d107e36b46ed8d411abe0d4c1eb40eb80e2023c0f980e31b5a376c6a092bd233e480a071c8631076219441e849f0232)))) (q (q (ReplayFast.packedGroup 6 0x10c0078d170706002469280fd005220ec41e83b7122e25c402682ad0002165c2cd91ff2002348a000c865011e218401180290012349400a80fd003e342c02b8043001e345c1c183b71222229448b8971009a0de4ae5809f119e174c0008d2d1a461d3c50e404d907e20ec41e95e7171a165c43e8604808720ec1a5834f05123462011c01f2cea008c0048d252ada348c2e9801f002a003c68b838301fa00a441d883d1022572c1db8597122658048b8849d1a421d5cb06403b801200544098d24804755b400f80571076218441f834b05320dc4011830b003e0a6c25880091a4a005441d883f1a5620440db842d064634246828d2f17f5008e0048d25002a20f441f93891a1a0c2c6958811036e2e7a00fc009002a003c68b838300c2349407e8029157e023c18b854d1a4e34842ea801f0046010cab68d231a4e2afc41e883f0072571468691712aba01340278439023a281a011cd27011e003c68a8d17002a0024431882510ca20f4430882906fa342c1a98be1151a2dcc1e7870b0cca0fe40d8950e803f003c0148abf011e0c5c2a6801f0156345c690875d001234942ea87af0f1e345425880150706018407e88631076219441e80230ad655b450e85ef093e38b46858d1917c200ec1e7805d122225b421d9159076a220423685ff1a3a165c1d38ab304d2035202ec27f22f223bc05382828047002469285d51a4e00540078d170706018407e80291a46126402e803909f234348b881bf036a008c21c405d9a4e010e3338d28803f00a455f808f001e0c5c2a68d211a2e345413f80151742308447f8d0b12aa007a014c015001e0024047883b0a3e00a46928d170086347c03b83171a2a1ecc3a78c211a16250402e40778a3e20ec41e80290086347c0048d2524d6127402ecd210a52349a021c009005209dc6924029801200a4021849b1c29010e00480290a3e09e441d883d09c200240078dc1002a218c430849d128249ac7dc8d43079a36ba014c51f002a003c41d883d0a7214b42a280291b8e36f46df84e112821d0c12285971a6e36846e483871016261a014c029061601ea014c0150a86147c007808f10760c5c3d98db10e9e14b42a185390a3e2e8c47b88a51bee20ec41e84e10b2e27f470189411a8900560078009011e20ec41e8ddd1a3636e416c8029112e454400a851f0a7214b42a28dd71bb2378c3a182450f6636945999602802b00240478ddd1a360b64014889d11d620f4021801500ba07cc0e5808f036a06fc6ef8d6f1446363202ec015001220f441f816110c606fcb3740158012023c6ee8d1b001e36e416c8043002a01746ab883d009201da02ec08f1a7600a444c88a52312218c41d8865107a07cc11285bd1cda085c078834b1bae165c6ed849f23ea58046f0825d0bae10f49ae8dd4802b023c6ab80091bba346c0078db905b2005405d805d00ef20f441f83ef107a20fc1f64073907620f450d8cc880bb002402e406f8d0e00e202ed08120bd00560478d57008620f441f952f021654bc0478d57006600a444c9141112e01740f980151ade045c0a18055011e377a02ac68b007100560478d57002a556433280391bbd00560479625020208f46ea838f002a3782021c0291132229404780431aae06a46ef4043832e023c41d883d107e412c0b081f3008634ec0188e85013a375c2cb8ab28087065c41e883f02c2023ca758211023a36340cf8d6e8053023c41d883d107e03e46eb8029257a226c03a80791b4a34ec01981971aae03b4825816101622aca014c08f0a86377a011cd0f045a344a008c00f0012023c6928dc11bba36bc16c80231745003e0078009011e20ec41f80291bba0bfc70c82bb0176010c00882a31a0a0ebc62c4011811e002400882d9001e20ec01482ff1c32001c28f8043257a227c48a82f11bba219441e8861107e01541be8375215a2bb421681e11bd235848b281610422365a014c08f0022003c431882b10ca218441f82f105fe00a41a5806f215a39141fc8aed085a106422780731bc636d46f78d7b06a608e46a4804d040a030447e81de80e7023c41d883d107e02ec0f0839300e635bc6ab819f02c2080c6c64073907620f441f88111a0a31949d38da71aa212240b082031b1101be17f808f10c6209403780bb00e636944088c65121e4192039c0bb107620fc15d82a31a0a220c01f406f811e378c6da834d1ba500a617f82f1011e002400882d9001e20ec432883d10c220fc01490ad15da10b420c806f017601540f0839306fa01dc408807318ca35446d384890ba208446c44077811e20f46ab8d6f0ba208440cf8d8c80e723244508971113e245401a85451022522c1dd80cf110a5aaa037c08f00120b6402e8de31b6a37bc6bd8035070a08e42238e25143a02bc708851f0ba61122014c2ff05e2023c004801105b2003c432886106ea01546f18db51ba600a428f8a4f015e4d2c71293911c2100a617f808f001e219443082f106ea01540088db500120b6441292bd112e463c0148aed10e9015641d80bb13bd00a604788251bc636d46e99367005209c43da8e2508660e9480b80c2807f20ec41f803f18b10046178800f05fe34ac05d883b011e346c0048d251022341453a883f057603f443288611a2a031c9d382a306fa0dd4ab690ad1a462bb420c85d31a3a343c1c282390861003e008807705fe) (q (ReplayFast.packedGroup 6 0x2011c003001202ec00085530a9e0054014808f107a19240118cd11b4a20446d740298072199404780090176000441e883f1bae37d440881b307de42045cf4023907620f4324873319910056047883b1bbe008c6d84003801202ec000808f1076000c00782fd1bbe36c470f80150aa6153c011ce151bee20443998d04802b370c70f8827104a380c3c480a0801f0c54000400380020c54000808f10c6219441e8861107e003c00a837d000605841e5802301a22dcc13280b51f9e2dd2011c001107e20f4afe80272096011c412885c800721840478865002a0df4007800901760004431883b104e20f4060800316e60bf422e89de802b02ec007952f10c620ec41e8015004600a401b8d510e663324070868d17d20f9201bc001008a00244318825107a20fc825804f2bfa009c42e870501a100a6000800910c6219441e8861107e030402781631b3a06846bd401580020024431882510ca20f4430883f0ab20054060804f2bfa058c1ff8a9e80470004004883d107e356c02781631b2206846b9401580020bf400480bb10c620ec4138825107a20fc2ac854f0f1203dc202870b009e026a007c01500130004431886510c22afc01481c1062a00246b180c10a5e14ec6ae80111ab500260008315007602ec431800900461c1400740238922387a004c029000200dc430808f10ca008c21682fd06ea0d2c0e081bb032e00ec55f80bb107a20fc0048d991bbe35dc6e183291bd64d7cb12848f19b500de18480008047000401481c100762afc05d883b107a00f418a8037170e2dec25c80230012390c70f402390c635446b18d5b00d6008c38540378076000401481c110c6219401e88f5044210b405d808f006e35446ab8d4f007e0d342448d5526be356201bc03b000200a40e0886310ca00f447a8221085a0c5455f80bb107a010c01f80370012554201bc08f1bbe00dc1a6935f1ba1010e55f8db10d3636d201ec001005207040dd803b157e02ec4318865107a089c01e80b50006010c6c48d351b6207ec7748038808721940008029038200ec4318227017601cc0dd803d157e20f441f82a3085a2ed458c8b9d1a624d7c00480368007023c6a88d5706a6000a01ecabf000220ec412883d107e20a45c38b7b07ae12e46b18d5b0d12012c90f868116fd00a601d8abf0176000404788631076219441e8861107e0c24a2d82b506fa241c01483f71aa2355c1a983151c86030201dcabf01760004036808f10c620ec4138865107a218441f810703860c240de808528b60074025831506fa00ec1038907016a22441d083430f9208fc3c085cd0fee3f2c25b800704b237c201dc861011e21941be8863107603046a88d571ab6000c3998353170d00de0478deb1bbe12246cc403580020c5470f40339c46387c7038667007100a6000883d107e07040b04023907620f4b39401581060002008c001107620f4561400f907a3ddc332803880131a2401c40018046220c000803b037e002441e883f0d5e00d46b08e1500de015466d908118a10006011800900020054008800f1026365c0d28128801f0044011808f0012000416c8029002a003c1858033101e3862019c8631076219441e8861107e20446ce80c102c24e24076955f023a0d946bd8dd3033e05f4711400f804600240008029002a003c40980331b8100460008029002a003c004883d107e00d46e080111ac2058401b81f3042236bc1b58d428023004400a8009001e00d46e08001005220ec0338e19061600ce6d783c303fd0046004800f006a37040008029002a1d3c00880370066358201bc08f05b220ec41e883f02c203b40f98211069600f46a1403380660f0c0864035802a204c011c009004659c2018c82117f5008e047800900020b640148abf002a003c01b83170f1e008c018807519b2522c44f88a11b82033c48a89710c0622141dd4031907e00cc01880351aa2013c69a4023907620fc1a58043017634149d38022808720fc191883b1b420a8c46d4037801e20ec41e830b006e371c021834b009a49040768125173e354a026c009001e3704185808f00020b640148abf107620f441f8197037e01e46a98dc30ad2228401c95e712e219942cb83890de21812021c30b001e00dc6e380091b82023c00082d900522afc00a883b107a010c0cb81bf00f2354c2b48567114200cc02b849d12e2522c27480cf24a5010e41e883f248204945cf8d5302c207cc1088d37007b00c49bf889a806f023c004800105b200a400a8383006e0edc4899189231a01e43f98197008500de00a838306160a6c41f8323000200a441d80370176341401e8bfb085a2e7c1f4891f134601343d491a705b501360148abf0012040c1d9403d9076002400a8029157e000401b80bb1a0a20fc191830b05360fe48c88051123e1d444d195070ad100de14d883d0092008e41f83231076341401180372b6a043444b842f22a21c4c5d04037806600dca6440239076341441f83230e1e4d6c21789a717f6248c2168b9f07d100060118d0d000206fc01dc0092ce100060118d0d0076000468f8015001e345c1c1806100123494014883d107e058401e8d2880870fe4920403d83e6175c07d8d130422342c2cf803d031d008e01d80011a3e20f46938649003f012466840018012349400a801f00022044b3a4001802a007c02b80231a16) (ReplayFast.packedGroup 6 0x2fa423983f50dae189404f84bb02ce0284054c88300dd021682f8517003646f45f483f50fca1b5c04f808508e610042bc80210466021a042d05f2536051428b872f0f1e1ccc053807101420212053cbe90dae3b2ca9b91c513ee52ba050d05f00360fd4312800b0646023c02890b903b20d5423e8030813f014c44180548027004c551409d8026075a04dc0132a5d025600983d8811f004c1f7408780261012042c01314d5020e00993a680f7004c7db4079802608da03bc01317f101d6009899680e7004c06d406f8026336a036c01314e901ae0098a4080c7004c67540618026304202fc013180d01760098c5080b3004c632405780262f8a02ac0131851014e0098cac80a3004c5ac404f80262e72024c01317b900f60098b8c8073004c5b44035802633ea015c01316c100a60098bd0804b004c5af402380262cb2010c013274100561ab821c802700a400a80130052008c1ea8021009204b415882c308fa214c7a59581006a1c7438f8fef278e032443583ea804701240118cbf0049004e01080490026008c0128cbf029d004e0148013004200ac00584630165004e00990fd00160142015c0ef005100860148049060601240158023001600a401082b105863d2c01c803d009e014603187ec809f0f5401a403d809200ac42980228073012401081f900160a340a5402b802643f40248a9720bd00a600990fc804302f4379815a802700e40148049002620dc14a8125065e279c4cf891b007a04b414d873b0e6e12c440f804f005600847a5805307c61fa47e1404f852a049419789e7133e00a401e812d05361cdc40f891b00160f8c1b9403d852a0cbc4f3899f024a01240098029007202b401e93eb0e7612c40ac805106e500f614d8055052a0cbc4f389bb133e0124009863307ea20dc419882f009e00e4388942b27ba2afc18c80591e960b8401e40558026012401c8029015a40e2028c78b10fe04c43f4850880574c64015401380ae00e40148051025a1184024872f002600940ab87db00aa00ac19a81ef1ede41ac1ba4057809200a4028812d0dba00e42308125065e279c4cf803f009240e482f8a472861015639782ab0025014614d80510072012420e829b00920794092832f13ce267c39d84b126aa0794092832f13ce267c39b881f1236002c04a4051801606dc012832f13ce267c48d8054809f21ec43f8c27005300e43f080490db600a414a842d06aa0a5419789e71236095c8cc804f0ef604dc4f5404f802200e643f825729ea00e4151887b180a0f1c8cb84a5124631744f6832f01b9012e2728995090a006c36c83d11eda29b40254039a0be012402b845b00a200e458a804f00fd015e397805f03c90146005805103ca0cbc4f381250e5e114a02ac51106e50146028845b20be21fc36c86af126600ba028c6450091013e886847d0416185c3e19452809b12d455f404b815205cc111404785460fa2022cc4110f6310a021c01b07e900060008188807f0004815403d8002057a01dc001242100e60008ab0806f00043724035800220e2019c84d0b9d00be000886c80530004987402380fe417c00980230672008c1618012804700bc009401586060122009c87f009243f40f2801302a201fa009c00b157e43f4000905f27e62f4c0f287a1004a2b1474f834708aa217a008c0011e75003e2fc8abe80130c2c1ac4003898e1cac013801d0dae1f647c0826f0456044c19d80e6800320a4430883d10ca20944318001000600540048083001e15742a98c9100460024000800f0aba000c2a98c9101060042007c0090002020c00980150006218c413883d107e00a40b0800f0abe00cc850850b2cba2a7c7b680d080670024000800f0006023c0418013002a20ec0198de51bfa386c71288110c8e0c2468287331b6d00ce41e80090002003c0478083002a20ec5ba81e901ee00ca014c0010012020c41e8015005219945ba80d08067378c4058e188053000400480130a3e0054001808f10c6219443080391ace356c20f830905fa0c546a88d53197a0302009c0010012156c001854f19220054431882510ca20f443088290106004c011c6650d0200e40b18d671aba030432380228027000400480830ab6000c2a78c910023005441e8ad705fa004a004c0150006000441d8825107a20a4004800f0022012c2ac84e109ce487c0dd84b319221a0417e817b00261012008c003000220ec4138825001e00cc00080090ee22afc00a800310c6209c412886510c237ec06085230072381c33280291e8500260018001104e2094004800f00520042004c003157e005441d80091922001c70385291c31005600780150006000441d8827104a20f401a8e1f0106058c6b182fd0f0a019a01ac003000220ec41388250069005600180011076209c4128015001e00d670f8033800e00a617e8784802b003c6bb808f1bbe000c7108001107620944148e1f100e0054701868119221d4c202808304a6295a00ac0011c3e20f42a785530612012400a40238ea61012004c00300022094004401180222afc001808f10c2218c41d883d000e4d2c7128de31c3237ec2e2880b0a01002618083aa8007000418480030012000441e802900721994011855316ea06ca011c0030046000418a8032805300d4011c00300461e3c00480011076209c41280290f12020c033402985fa))) (q (q (ReplayFast.packedGroup 6 0x15c00d886b00ea003c009807111061c3c0218055008a212431488b3145212c43f586ae801f0424add847311060154022800f0c520db448c8961014a466200dc7db069600fc33c801a80af0d2c28b8183003600fa004c00b0162417c03980010866015c00e878f001100763eb871d008628bc3f7812f02da097c07287fb09e250b2004c00100e600748cb891f1126220c01c806b00ae027c0578043078e1ec4007881507620eb403c84b1001101e648c892b123e259c3eb871d0866169c2d0834f012e15ac2b6856f087e392c3e9808904fa32da00ec00108663aec0438883007201ac4b58057013e02bc3eb8043078e0a6c150829d06b228bc98184b10f1e003c199891f12624664098801d009201e440a89d112c6169c2d0809306a215b42b7843f24da11bc044407986662634498829d0542010c00083c707620eb41a68353087e49b42d381cf03a211944b293ed253626b404e835b18761b8c044405780020f1c02b407380020f1c219800b08c6417c026805780263aec04386d1019d013603d8e4e800303241aa8001009a0334028404d86aa000444180cd004500061aa90d3000100ce378905e8003002c05980d50002417a016d3ed0d81000604f800106aa02a4019809b00ae055404c809d109a18a41e2804d27ea247c48c892112ce262444688e112f64f9488a870d0042071c100824b005a11ccab4816700f100b6acd81af0fd24d5409181530c6a3d2c0168869010101360268057826204fc0468472809b0f149fa891912422494470897b009a092c100809902a901364269611018211cc232812b224900ce1e2813727ee246482f809d149624944bf80c30c522134891816f006611cc009888d071e0a1454b80bf05e619cc063824d04a21b8c21a400181ba0d540108001009a434c28b800b0166116482f809f013a010c33c86290ae21f7c009871100ae220c02483c51e4a02843f280c480af00c44269216809b000428b800b0166116406680210262434c82f809f008619e42b887df00261c4404e862900ae220c0188073078a21340264057808618a422c86790fbe004c3888131001602cc0668023009204dc1e2884d013601367e683190daa282c7c0883719010006064905f019a008400087df0026027c2b887110016029c3f287bb08e626f44e08625097610044bb8969270e059c406808e8003434c22c8021005e015c00089c1009a1f94053404d8ae24b449698013002f005c0434001801602cc06690d308b200bc000805708e618944bd95690962013437680da8003002c04780010129015e029800100ad03761a5800b0fb60d54059845901ba417c378801b005d03763ed84590cf2417a052c6d5026204dc0a3809b096202942d0833501bd036e0b3801281ab00c444180488153035482f80590a2e102c054801317d2460c02e40d59e92145c441905f00922fa4000c6d70001034602d80208177004c041832322ea00c205bc8492099009e021834b078e0f842cb843310d221ac23195db010e212400e819100410076429804303321c741ac80d701b209b40b687d10fa632dc00e8027064a0f4a057c7e5015e008405ac7e7018902be2cb80430fca10cc0058e4b0fae04e405a80870b2e1f9421987e700421f5c068802f08c64adc0f140a7801a21c2042c0431d764f7c0104079802612c445b804c8003002c05980b7001600341e280010026034403c802100aa1abc2b886250142021404340a18e2a3e74a0f408592d601bc02a802310ce576c38d8017233a048406a4001813e02dc23986250e5e002c4b584bb1106000403780212ad253e4388897b0f1e02ec0389523014e011203cc88300bb002c4b5805300a2007c191808f20be02dc246862506aa434c01881d90962013402e84bb0025017643380d1004250440438715015d006e006800101a2004c4b5888300a2007c01a803d00f202dc11783550142074a000c00b01a2004c4b5886700aa016406d805d0daa02dc006806f0d5e189425d816712f2268c39a801b010a021c1519651029200e419b800081b7220402c40d1a0be01ee36a80d100f6219c005871d12d60034090802300de015402f815d19160356597803880f7034403d815d06a901ee069886700161c744b586d5001a0484645888300a6014403d8b2f0079034e00580b281a3002c05980b70daa25ac06880d31106008a069c0b70daa042423940d180a2042400f402d805a0cfc65187d30bde29da04ec09d0089033e4418038819b434c0f1905e8193010c82f40c78c52046a062d437010d030e0218629078a4fd44268919124a2c944469123010e1c447678020818321d4b08800c80031394847800114ed02fe34b8abe817b13cc55f40bb8f3e2afa05cc6b703d902de36683f4816b213c16a40b3864602c6441804e815f212c159405b8546465c48f8919137e24ac1e3805a80530f1c1e28028815b213405c40a9a0be006c0564085a24e55a439c897d103e0f9a00dd05f010a2afc39785170016006c119847307ea021c00384b9292626944bd9569028a02a404740ad8156072404f40ab810a2afc28b84730972417c8de87e500360fd494d802108021e7c0a280a0810b021482f85170016006c0a2929b17d211cc1fa86d70c4a027c25d80a1110601bc16083a9004208cc0384085810a26944bd905f0a2e002c00d81452536) (ReplayFast.packedGroup 5 0x1fa004c00d0a2e0272001c001001a1b6c01b8001001a000c0098009109e021c387800d00020a940038853108220bc00586db0a2e008432e865b026212c4a18809d133a269c05e89a912461d7c3f380ba8007000c82f40098012000200bc0b300b600f200ac001005e00ec3ee80148013002482f401581a2004a006d05f001a0004004c6d7121d00060198009006a000428b805900ba2fa2000c0170012018c00d803d006a010c005832300a6000400e81311d3e016404d81330276007c01080150632009c01886fd124e246c8d0919100260a6c1ac95b9241a1fec0b640278002002400d803d063e0c6c02c8035008618a4029800b064601b40cc80d701b203a4136802712322624495802d21ee071c10e8105153900b62348437005900560048059003600f401a800b0646000401f8031033209b4013891f1232243449592fd24da071c2458014804f0024005801b007a00d402186290646014c00091970536020c0098027009900fe06586fc803f04f400f80590262018c31483c700da15c41908041069202dc0098031010e2a5c051830c803b0024031801b007a00d4021800100160c8c1e380532332247c48c89bf1256007401085710642556c88787be803b00fc00480630016002419180012332246401a84330036007449280590f623a7c04d80450dfa00c2022c009006a066406c86d90cd900fe0048063003600f401a80430c5200040058323078e014c0098047123e248c4df84fd010a021a00dc009006a010c314800100160c8c1e38053002e01a40f88021002615c4388801b2332247c48c89bf111a4b4442094b08037002401a801700d200840f880130e2225ac02c80430c5200040058323078e04c474f803f013604f4056801f00620f440438067109209d445940178012002c02c8035008600041918051091a04c4046808e8013006c004905f002e004c04f8883009202ac02240498002008400b80130016027c441804f078e010c2b887110c52015479287bb009226f44e1885310ea24744e2893510e2212404380570af6008a02bc465000211844b582610bce288202ac0210fca02d201fc26d289d005e04f81f10042005c00080430ae2507c4e189350e2a1f9c00588830166008c167857b08ca4a6c04e401b8012417c067800100360f1c0108321007e026c02a8473149604f404e923f0299015601080010036010c04f8571007e0c841e38517013a18a405b8087109e016c0098a970f5a01fc12d936b081a432201fc0010016010c441806b013e0f1c74f80232162024404e851700dd006e00580b0801f0f1c15f4009a0be3aec00580b3010e00240218001078e)) (q (ReplayFast.packedGroup 3 0x1f9458380b8801f000c1aa400980060d54069800d00020a940028007010e002c00980090106022a004c00301a6001404380130012033c1e3800d0546003c165862102620192004c00d0a2e01840318377071900160048015000a00440004005a0be004c001800d0a2e000400280210e22034c00a884f054a010c74f86290136012c014801700b601dca0b4017807200ac0568024802b005482f8001001a0a9436d826f043613947c0884f0a2e43e48a280e700fa538a00ac00b0006004c75d801908c60084427801506aa220c00b4015801a000436d800b009e00e400a805e80333aec000807f0032417a001c00321a6) (ReplayFast.packedGroup 2 0x20034181800d0a2e00041528005010e000c05e809c800700040048011001a145c04e800f0026002c00080090166000c002800d054a1ecc00385170db61f841df80870e1e212400a888300a20f1c006905f008618a424688b3026209d200ac849078e1c3c011905f008618a40e691e51fc6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43949 : (runProg 6 (evenMask 217) (s43949,get4 s43949 0) p43949).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3076 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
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
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h64 h69 h84 h92 h96 h108 h111 h120 h124 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u28 := (R u92 Z1394 92)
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
  have good : Claims4 f s43949 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z2869 127),Z7469,(R u1 Z3 1)⟩,⟨(R (R Z678 u30 30) u46 46),Z3982,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1361,(R Z5514 u96 96),Z1361,Z1361⟩,⟨Z2053,Z6634,Z2053,Z2053⟩⟩,⟨⟨(R u84 Z186 84),(R u64 (R u62 Z3278 62) 64),(R (R Z7812 u108 108) u111 111),(R u84 Z186 84)⟩,⟨(R u1 Z817 1),Z4742,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u127 Z1595 127),Z5682,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R Z2239 u108 108),(R Z6814 u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩⟩,⟨⟨(R u71 Z362 71),Z3517,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1006 84),(R Z4899 u124 124),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1791,(R Z5857 u120 120),Z1791,Z1791⟩,⟨Z2495,(R Z6942 u108 108),Z2495,Z2495⟩⟩,⟨⟨Z525,Z3719,Z525,Z525⟩,⟨(R u7 Z1132 7),(R Z5290 u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1902,Z6258,Z1902,Z1902⟩,⟨Z2659,Z7195,Z2659,Z2659⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u57 Z2947 57),(R Z7557 u108 108),(R u65 Z25 65)⟩,⟨Z701,Z4218,Z701,Z701⟩,⟨Z1379,(R Z5594 u96 96),Z1379,Z1379⟩,⟨Z2083,(R Z6698 u108 108),Z2083,Z2083⟩⟩,⟨⟨Z272,Z3359,(R (R Z7843 u108 108) u111 111),Z272⟩,⟨Z881,(R Z4797 u124 124),Z881,Z881⟩,⟨(R u65 Z1694 65),(R Z5730 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2256,Z6861,Z2256,Z2256⟩⟩,⟨⟨(R u65 Z421 65),Z3569,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1032,(R Z4976 u120 120),Z1032,Z1032⟩,⟨Z1819,Z6002,Z1819,Z1819⟩,⟨(R u121 Z2542 121),(R Z7018 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z553,Z3778,Z553,Z553⟩,⟨(R u71 Z1171 71),Z5354,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6350,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2680,(R Z7244 u108 108),Z2680,Z2680⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3018,Z7641,(R u1 Z44 1)⟩,⟨(R u71 Z736 71),(R (R Z4461 u96 96) u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1475,(R (R Z5622 u96 96) u120 120),Z1475,Z1475⟩,⟨(R u121 Z2128 121),Z6737,(R u121 Z2128 121),(R u121 Z2128 121)⟩⟩,⟨⟨(R u7 Z306 7),Z3424,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z905 84),Z4842,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1738,(R Z5771 u120 120),Z1738,Z1738⟩,⟨(R (R Z2320 u46 46) u61 61),Z6887,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩⟩,⟨⟨Z461,Z3614,Z461,Z461⟩,⟨(R Z1070 u69 69),(R Z5019 u124 124),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1835,Z6078,Z1835,Z1835⟩,⟨Z2598,Z7068,Z2598,Z2598⟩⟩,⟨⟨(R u92 Z586 92),Z3808,(R u92 Z586 92),(R u92 Z586 92)⟩,⟨(R (R Z1232 u96 96) u120 120),Z5403,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z1968,Z6430,Z1968,Z1968⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7284 u111 111),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u126 Z3204 126),(R Z7728 u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨Z784,(R Z4582 u124 124),Z784,Z784⟩,⟨(R u126 Z1546 126),(R (R Z5647 u96 96) u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2187,Z6762,Z2187,Z2187⟩⟩,⟨⟨(R u71 Z330 71),Z3456,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z945 84),Z4871,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1759,(R Z5804 u120 120),Z1759,Z1759⟩,⟨Z2402,Z6905,Z2402,Z2402⟩⟩,⟨⟨Z489,Z3671,Z489,Z489⟩,⟨Z1106,(R Z5233 u124 124),Z1106,Z1106⟩,⟨(R Z1866 u108 108),Z6150,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2635,Z7126,Z2635,Z2635⟩⟩,⟨⟨Z635,Z3841,Z635,Z635⟩,⟨Z1288,(R Z5461 u120 120),Z1288,Z1288⟩,⟨(R u7 Z1995 7),(R Z6522 u111 111),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2818 126),(R Z7379 u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u64 Z2886 64),(R Z7484 u108 108),(R u1 Z7 1)⟩,⟨Z683,Z4006,Z683,Z683⟩,⟨(R Z1365 u28 28),(R Z5530 u124 124),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2058,Z6650,Z2058,Z2058⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3318,(R Z7819 u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u65 Z843 65),(R Z4771 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1614,(R Z5695 u120 120),Z1614,Z1614⟩,⟨Z2244,Z6827,Z2244,Z2244⟩⟩,⟨⟨(R u71 Z366 71),Z3527,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u92 (R u84 Z1010 84) 92),(R Z4924 u96 96),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨Z1796,(R (R Z5869 u120 120) u124 124),Z1796,Z1796⟩,⟨(R (R (R Z2505 u108 108) u111 111) u128 128),(R Z6967 u108 108),(R (R (R Z2505 u108 108) u111 111) u128 128),(R (R (R Z2505 u108 108) u111 111) u128 128)⟩⟩,⟨⟨Z535,Z3733,Z535,Z535⟩,⟨(R u7 Z1141 7),(R Z5305 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1911,Z6294,Z1911,Z1911⟩,⟨Z2663,Z7204,Z2663,Z2663⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 Z2952 121),Z7581,(R u65 Z32 65)⟩,⟨Z705,Z4278,Z705,Z705⟩,⟨Z1393,(R (R Z5606 u96 96) u124 124),Z1393,Z1393⟩,⟨(R u57 Z2095 57),Z6715,(R u57 Z2095 57),(R u57 Z2095 57)⟩⟩,⟨⟨Z288,Z3378,Z288,Z288⟩,⟨(R Z887 u20 20),(R Z4811 u124 124),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1701 65),(R Z5741 u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2260,(R Z6866 u111 111),Z2260,Z2260⟩⟩,⟨⟨(R u65 Z428 65),Z3579,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1046,(R Z4987 u96 96),Z1046,Z1046⟩,⟨Z1823,(R Z6018 u111 111),Z1823,Z1823⟩,⟨(R u121 Z2550 121),(R Z7027 u108 108),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z561,Z3784,Z561,Z561⟩,⟨Z1177,(R Z5361 u124 124),Z1177,Z1177⟩,⟨Z1951,Z6370,Z1951,Z1951⟩,⟨(R Z2691 u20 20),Z7265,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u57 Z3032 57),(R Z7683 u108 108),(R u65 Z64 65)⟩,⟨(R u71 Z748 71),Z4478,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1485,(R (R Z5629 u96 96) u120 120),Z1485,Z1485⟩,⟨Z2151,(R Z6744 u108 108),Z2151,Z2151⟩⟩,⟨⟨(R u7 Z312 7),Z3430,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z909,(R Z4847 u124 124),Z909,Z909⟩,⟨Z1744,(R Z5777 u124 124),Z1744,Z1744⟩,⟨(R Z2346 u125 125),Z6892,(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨Z472,Z3635,Z472,Z472⟩,⟨(R Z1075 u69 69),(R Z5034 u124 124),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1839,Z6094,Z1839,Z1839⟩,⟨Z2610,(R Z7078 u108 108),Z2610,Z2610⟩⟩,⟨⟨Z603,Z3822,Z603,Z603⟩,⟨(R u57 Z1248 57),(R Z5410 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1973,Z6446,Z1973,Z1973⟩,⟨Z2761,Z7294,Z2761,Z2761⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u126 Z3208 126),(R Z7778 u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨Z795,(R Z4610 u120 120),Z795,Z795⟩,⟨Z1556,(R Z5660 u120 120),Z1556,Z1556⟩,⟨Z2196,Z6782,Z2196,Z2196⟩⟩,⟨⟨Z334,Z3471,Z334,Z334⟩,⟨(R u84 Z952 84),(R Z4880 u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1763,(R Z5812 u124 124),Z1763,Z1763⟩,⟨(R Z2424 u63 63),Z6912,(R Z2424 u63 63),(R Z2424 u63 63)⟩⟩,⟨⟨Z493,Z3677,Z493,Z493⟩,⟨Z1114,(R (R Z5245 u96 96) u124 124),Z1114,Z1114⟩,⟨(R Z1870 u108 108),Z6174,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2644,(R Z7154 u108 108),Z2644,Z2644⟩⟩,⟨⟨(R Z646 u69 69),Z3861,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5478 u120 120),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u71 Z2010 71),Z6582,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2828,Z7404,Z2828,Z2828⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2897,Z7510,(R u1 Z15 1)⟩,⟨Z689,Z4030,Z689,Z689⟩,⟨(R u92 Z1370 92),(R Z5557 u124 124),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2071,Z6666,Z2071,Z2071⟩⟩,⟨⟨Z262,Z3326,Z7825,Z262⟩,⟨(R u65 Z851 65),Z4777,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1627 u28 28) u30 30),(R Z5700 u124 124),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨Z2248,(R Z6835 u108 108),Z2248,Z2248⟩⟩,⟨⟨(R u71 Z370 71),Z3546,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u92 (R u84 Z1014 84) 92),(R Z4935 u124 124),(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,⟨Z1805,Z5966,Z1805,Z1805⟩,⟨(R u57 Z2512 57),Z6985,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z543,Z3750,Z543,Z543⟩,⟨(R u7 Z1148 7),(R Z5325 u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1921 u69 69),Z6318,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2667,Z7220,Z2667,Z2667⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u121 Z2957 121),Z7613,(R u1 Z36 1)⟩,⟨(R u7 Z714 7),Z4386,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R u92 Z1443 92) u96 96) u124 124),(R Z5611 u96 96),(R (R (R u92 Z1443 92) u96 96) u124 124),(R (R (R u92 Z1443 92) u96 96) u124 124)⟩,⟨(R u121 Z2112 121),Z6720,(R u121 Z2112 121),(R u121 Z2112 121)⟩⟩,⟨⟨Z293,Z3385,Z293,Z293⟩,⟨(R u84 Z894 84),(R Z4828 u96 96),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1712,Z5755,Z1712,Z1712⟩,⟨Z2266,(R Z6875 u111 111),Z2266,Z2266⟩⟩,⟨⟨Z440,Z3594,Z440,Z440⟩,⟨Z1053,Z4993,Z1053,Z1053⟩,⟨Z1827,Z6038,Z1827,Z1827⟩,⟨Z2563,Z7042,Z2563,Z2563⟩⟩,⟨⟨Z573,Z3794,Z573,Z573⟩,⟨Z1198,Z5376,Z1198,Z1198⟩,⟨Z1955,(R Z6386 u108 108),Z1955,Z1955⟩,⟨(R u84 Z2708 84),Z7270,(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u127 (R u121 Z3056 121) 127),(R Z7708 u108 108),(R u65 Z68 65)⟩,⟨Z769,Z4514,Z769,Z769⟩,⟨(R Z1497 u125 125),(R (R Z5636 u96 96) u124 124),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6749,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩⟩,⟨⟨(R u7 Z317 7),Z3443,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z928,Z4859,Z928,Z928⟩,⟨Z1751,(R (R Z5786 u120 120) u124 124),Z1751,Z1751⟩,⟨(R u126 Z2382 126),Z6896,(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨Z479,Z3647,Z479,Z479⟩,⟨Z1082,(R Z5045 u124 124),Z1082,Z1082⟩,⟨Z1850,Z6114,Z1850,Z1850⟩,⟨Z2617,(R Z7091 u108 108),Z2617,Z2617⟩⟩,⟨⟨Z618,Z3827,Z618,Z618⟩,⟨(R u121 Z1270 121),(R Z5429 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1977,(R Z6478 u108 108),Z1977,Z1977⟩,⟨(R Z2769 u125 125),Z7325,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R (R Z7791 u108 108) u111 111),(R Z162 u20 20)⟩,⟨(R Z805 u96 96),(R Z4667 u124 124),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1565,Z5666,Z1565,Z1565⟩,⟨Z2207,(R Z6789 u108 108),Z2207,Z2207⟩⟩,⟨⟨(R u7 Z338 7),Z3491,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u92 (R u84 Z998 84) 92),(R Z4886 u120 120),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨Z1771,(R Z5833 u124 124),Z1771,Z1771⟩,⟨Z2454,Z6923,Z2454,Z2454⟩⟩,⟨⟨Z512,Z3696,Z512,Z512⟩,⟨Z1121,(R Z5266 u124 124),Z1121,Z1121⟩,⟨Z1879,Z6198,Z1879,Z1879⟩,⟨Z2648,(R Z7163 u108 108),Z2648,Z2648⟩⟩,⟨⟨(R Z651 u69 69),Z3868,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u92 Z1325 92),(R Z5496 u120 120),(R u92 Z1325 92),(R u92 Z1325 92)⟩,⟨(R u71 Z2022 71),Z6602,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2850 u63 63),Z7437,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u57 Z2940 57),Z7532,(R u65 Z19 65)⟩,⟨Z693,Z4082,Z693,Z693⟩,⟨(R u92 Z1375 92),(R (R Z5584 u120 120) u124 124),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R Z2079 u120 120),Z6682,(R Z2079 u120 120),(R Z2079 u120 120)⟩⟩,⟨⟨Z267,Z3352,(R Z7830 u111 111),Z267⟩,⟨Z859,Z4787,Z859,Z859⟩,⟨(R u1 Z1672 1),(R Z5714 u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2252,Z6856,Z2252,Z2252⟩⟩,⟨⟨(R u1 Z392 1),Z3563,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1023,(R Z4950 u124 124),Z1023,Z1023⟩,⟨Z1815,Z5982,Z1815,Z1815⟩,⟨(R u57 Z2524 57),Z7009,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨Z547,Z3757,Z547,Z547⟩,⟨(R u71 Z1163 71),(R Z5348 u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1925,(R Z6334 u108 108),Z1925,Z1925⟩,⟨Z2672,Z7233,Z2672,Z2672⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R u121 Z2964 121) u125 125),(R (R Z7627 u108 108) u111 111),(R u1 Z40 1)⟩,⟨(R u7 Z722 7),(R Z4451 u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1464,(R Z5617 u96 96),Z1464,Z1464⟩,⟨(R u121 Z2121 121),Z6732,(R u121 Z2121 121),(R u121 Z2121 121)⟩⟩,⟨⟨(R Z297 u69 69),Z3412,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u84 Z901 84),(R (R Z4835 u96 96) u120 120),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1726,(R Z5759 u124 124),Z1726,Z1726⟩,⟨Z2310,Z6883,Z2310,Z2310⟩⟩,⟨⟨Z453,Z3609,Z453,Z453⟩,⟨Z1060,Z5012,Z1060,Z1060⟩,⟨Z1831,Z6054,Z1831,Z1831⟩,⟨(R (R Z2585 u54 54) u58 58),Z7054,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u92 Z578 92),Z3801,(R u92 Z578 92),(R u92 Z578 92)⟩,⟨(R Z1207 u20 20),(R Z5387 u120 120),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z1962,Z6406,Z1962,Z1962⟩,⟨Z2738,(R Z7275 u111 111),Z2738,Z2738⟩⟩⟩,⟨⟨⟨Z87,(R u121 Z3060 121),Z7716,Z87⟩,⟨Z777,Z4558,Z777,Z777⟩,⟨(R u126 Z1535 126),(R (R Z5641 u96 96) u124 124),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2180,Z6758,Z2180,Z2180⟩⟩,⟨⟨(R u71 Z322 71),Z3449,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z941 u20 20),(R Z4865 u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1755,Z5796,Z1755,Z1755⟩,⟨(R u126 Z2390 126),Z6900,(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨Z485,Z3661,Z485,Z485⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5054 u120 120) u124 124),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1857,Z6134,Z1857,Z1857⟩,⟨Z2626,Z7113,Z2626,Z2626⟩⟩,⟨⟨Z628,Z3835,Z628,Z628⟩,⟨(R u121 Z1277 121),(R Z5439 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u7 Z1987 7),Z6506,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2806 126),Z7370,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R u127 (R (R Z3263 u111 111) u125 125) 127),Z7801,(R Z166 u20 20)⟩,⟨(R Z809 u96 96),(R (R Z4723 u120 120) u124 124),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R Z1579 u63 63),Z5673,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2235,Z6799,Z2235,Z2235⟩⟩,⟨⟨(R u7 Z342 7),Z3501,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1002 84),(R Z4892 u124 124),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1787,(R Z5847 u120 120),Z1787,Z1787⟩,⟨Z2463,Z6930,Z2463,Z2463⟩⟩,⟨⟨Z518,Z3712,Z518,Z518⟩,⟨Z1126,(R Z5274 u120 120),Z1126,Z1126⟩,⟨Z1895,(R Z6222 u111 111),Z1895,Z1895⟩,⟨Z2655,Z7181,Z2655,Z2655⟩⟩,⟨⟨Z657,Z3931,Z657,Z657⟩,⟨Z1341,(R Z5504 u124 124),Z1341,Z1341⟩,⟨Z2042,(R Z6618 u111 111),Z2042,Z2042⟩,⟨Z2864,Z7463,Z2864,Z2864⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z2874 u120 120),(R Z7470 u108 108),(R u1 Z4 1)⟩,⟨Z679,Z3986,Z679,Z679⟩,⟨(R Z1362 u28 28),(R Z5517 u96 96),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2055,(R Z6638 u108 108),Z2055,Z2055⟩⟩,⟨⟨(R u84 Z187 84),(R u64 (R u62 Z3279 62) 64),(R Z7813 u108 108),(R u84 Z187 84)⟩,⟨(R u1 Z823 1),Z4745,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u127 Z1597 127),(R Z5691 u124 124),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R (R Z2240 u108 108) u111 111),Z6818,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩⟩,⟨⟨(R u71 Z363 71),Z3519,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u92 (R u84 Z1007 84) 92),(R (R Z4901 u120 120) u124 124),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨Z1792,(R Z5858 u124 124),Z1792,Z1792⟩,⟨(R (R (R Z2501 u108 108) u111 111) u128 128),(R Z6955 u108 108),(R (R (R Z2501 u108 108) u111 111) u128 128),(R (R (R Z2501 u108 108) u111 111) u128 128)⟩⟩,⟨⟨Z526,Z3722,Z526,Z526⟩,⟨(R u7 Z1135 7),(R Z5295 u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1903,Z6262,Z1903,Z1903⟩,⟨Z2660,(R Z7198 u108 108),Z2660,Z2660⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R u57 Z2948 57) u58 58) u61 61),Z7559,(R u65 Z26 65)⟩,⟨Z702,Z4226,Z702,Z702⟩,⟨Z1384,(R (R Z5595 u96 96) u120 120),Z1384,Z1384⟩,⟨(R u57 Z2086 57),(R Z6702 u111 111),(R u57 Z2086 57),(R u57 Z2086 57)⟩⟩,⟨⟨Z284,Z3372,(R Z7844 u108 108),Z284⟩,⟨Z882,Z4801,Z882,Z882⟩,⟨(R u65 Z1695 65),(R Z5735 u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2257,Z6863,Z2257,Z2257⟩⟩,⟨⟨(R u65 Z422 65),Z3570,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1038,(R Z4981 u96 96),Z1038,Z1038⟩,⟨Z1820,Z6006,Z1820,Z1820⟩,⟨(R u121 Z2544 121),(R Z7019 u111 111),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z555,Z3780,Z555,Z555⟩,⟨(R u71 Z1172 71),Z5356,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6354,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2683,Z7258,Z2683,Z2683⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u57 Z3020 57),Z7668,(R u1 Z45 1)⟩,⟨(R u71 Z739 71),(R (R Z4462 u96 96) u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1476,(R (R Z5623 u96 96) u124 124),Z1476,Z1476⟩,⟨Z2131,Z6740,Z2131,Z2131⟩⟩,⟨⟨(R u7 Z308 7),Z3425,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z906 84),Z4843,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1740,(R Z5772 u124 124),Z1740,Z1740⟩,⟨(R (R Z2342 u111 111) u125 125),Z6888,(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩⟩,⟨⟨Z462,Z3620,Z462,Z462⟩,⟨(R Z1072 u69 69),Z5022,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1836,Z6082,Z1836,Z1836⟩,⟨Z2602,Z7069,Z2602,Z2602⟩⟩,⟨⟨(R u92 Z589 92),Z3809,(R u92 Z589 92),(R u92 Z589 92)⟩,⟨Z1235,(R Z5405 u120 120),Z1235,Z1235⟩,⟨Z1969,(R Z6434 u108 108),Z1969,Z1969⟩,⟨Z2749,(R (R Z7287 u108 108) u111 111),Z2749,Z2749⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u126 Z3205 126),(R Z7729 u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨Z785,Z4590,Z785,Z785⟩,⟨(R Z1547 u96 96),(R (R Z5648 u96 96) u124 124),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R Z2188 u108 108),Z6764,(R Z2188 u108 108),(R Z2188 u108 108)⟩⟩,⟨⟨(R u71 Z331 71),Z3458,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z947 84),Z4872,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1760,(R Z5805 u124 124),Z1760,Z1760⟩,⟨Z2412,Z6906,Z2412,Z2412⟩⟩,⟨⟨Z490,Z3672,Z490,Z490⟩,⟨Z1107,(R Z5238 u96 96),Z1107,Z1107⟩,⟨Z1867,(R Z6154 u108 108),Z1867,Z1867⟩,⟨Z2640,(R Z7141 u108 108),Z2640,Z2640⟩⟩,⟨⟨Z638,Z3854,Z638,Z638⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5462 u124 124),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u7 Z1996 7),Z6526,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2821 u120 120),Z7381,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z2888,Z7494,(R u1 Z12 1)⟩,⟨Z684,Z4010,Z684,Z684⟩,⟨(R Z1366 u28 28),(R Z5540 u124 124),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2061,Z6654,Z2061,Z2061⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3319,Z7821,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u65 Z845 65),Z4772,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u64 Z1615 64),(R Z5696 u124 124),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2245,Z6831,Z2245,Z2245⟩⟩,⟨⟨(R u71 Z367 71),Z3530,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u92 (R u84 Z1011 84) 92),Z4928,(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨Z1797,Z5954,Z1797,Z1797⟩,⟨(R (R Z2506 u108 108) u128 128),Z6975,(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩⟩,⟨⟨Z538,Z3737,Z538,Z538⟩,⟨(R u7 Z1143 7),(R Z5308 u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1914,Z6298,Z1914,Z1914⟩,⟨Z2664,Z7208,Z2664,Z2664⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 Z2953 121),Z7605,(R u65 Z33 65)⟩,⟨(R u7 Z707 7),Z4294,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u92 (R u84 Z1422 84) 92),(R Z5608 u96 96),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R u57 Z2097 57),Z6716,(R u57 Z2097 57),(R u57 Z2097 57)⟩⟩,⟨⟨Z289,Z3380,Z289,Z289⟩,⟨(R Z888 u20 20),(R Z4813 u96 96),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u65 Z1703 65),(R Z5748 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2261,Z6867,Z2261,Z2261⟩⟩,⟨⟨(R u65 Z430 65),Z3589,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1049,(R (R Z4988 u96 96) u120 120),Z1049,Z1049⟩,⟨Z1824,Z6022,Z1824,Z1824⟩,⟨(R u121 Z2551 121),(R (R Z7031 u108 108) u111 111),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z564,Z3786,Z564,Z564⟩,⟨Z1182,(R Z5371 u124 124),Z1182,Z1182⟩,⟨Z1952,Z6374,Z1952,Z1952⟩,⟨Z2695,Z7266,Z2695,Z2695⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u57 Z3033 57),Z7698,(R u65 Z65 65)⟩,⟨Z758,Z4486,Z758,Z758⟩,⟨Z1487,(R (R Z5630 u96 96) u124 124),Z1487,Z1487⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6745 u111 111),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩⟩,⟨⟨(R u7 Z314 7),Z3433,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z910,Z4852,Z910,Z910⟩,⟨Z1746,(R Z5780 u120 120),Z1746,Z1746⟩,⟨(R (R Z2347 u111 111) u125 125),Z6893,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩⟩,⟨⟨Z473,Z3642,Z473,Z473⟩,⟨Z1076,(R Z5039 u120 120),Z1076,Z1076⟩,⟨Z1845,Z6098,Z1845,Z1845⟩,⟨Z2611,Z7080,Z2611,Z2611⟩⟩,⟨⟨Z606,Z3823,Z606,Z606⟩,⟨(R u57 Z1250 57),(R Z5412 u120 120),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z1974,Z6450,Z1974,Z1974⟩,⟨Z2764,Z7300,Z2764,Z2764⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u126 Z3209 126),(R Z7779 u111 111),(R u71 (R u65 Z127 65) 71)⟩,⟨Z797,(R Z4614 u124 124),Z797,Z797⟩,⟨Z1558,(R Z5661 u124 124),Z1558,Z1558⟩,⟨Z2198,Z6785,Z2198,Z2198⟩⟩,⟨⟨(R u7 Z335 7),Z3472,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z958,(R Z4881 u124 124),Z958,Z958⟩,⟨Z1764,(R (R Z5814 u120 120) u124 124),Z1764,Z1764⟩,⟨(R Z2425 u63 63),(R Z6913 u108 108),(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨Z499,Z3689,Z499,Z499⟩,⟨Z1116,Z5248,Z1116,Z1116⟩,⟨Z1871,Z6178,Z1871,Z1871⟩,⟨Z2645,(R Z7155 u111 111),Z2645,Z2645⟩⟩,⟨⟨(R Z647 u69 69),Z3862,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u92 Z1315 92),(R Z5486 u124 124),(R u92 Z1315 92),(R u92 Z1315 92)⟩,⟨(R u71 Z2013 71),(R Z6586 u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2847 u63 63),(R Z7407 u108 108),(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u64 Z2898 64),Z7515,(R u1 Z16 1)⟩,⟨Z690,(R Z4038 u120 120),Z690,Z690⟩,⟨(R u92 Z1372 92),(R Z5569 u120 120),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨Z2074,Z6670,Z2074,Z2074⟩⟩,⟨⟨Z263,Z3335,(R (R Z7827 u108 108) u111 111),Z263⟩,⟨(R u65 Z853 65),(R Z4781 u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1659,(R Z5702 u120 120),Z1659,Z1659⟩,⟨Z2249,Z6837,Z2249,Z2249⟩⟩,⟨⟨Z386,Z3547,Z386,Z386⟩,⟨(R u84 Z1015 84),Z4940,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1808,Z5970,Z1808,Z1808⟩,⟨(R u57 Z2516 57),(R Z6988 u108 108),(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨Z544,Z3752,Z544,Z544⟩,⟨(R u7 Z1149 7),(R Z5343 u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z1922 u69 69),Z6322,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2668,(R Z7223 u108 108),Z2668,Z2668⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u121 Z2961 121),(R Z7614 u108 108),(R u1 Z37 1)⟩,⟨(R u7 Z716 7),(R Z4422 u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1447,(R Z5613 u96 96),Z1447,Z1447⟩,⟨(R u121 Z2115 121),Z6724,(R u121 Z2115 121),(R u121 Z2115 121)⟩⟩,⟨⟨(R Z294 u69 69),Z3386,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z895,(R Z4829 u96 96),Z895,Z895⟩,⟨Z1714,Z5756,Z1714,Z1714⟩,⟨Z2267,Z6876,Z2267,Z2267⟩⟩,⟨⟨Z443,Z3595,Z443,Z443⟩,⟨Z1054,Z4995,Z1054,Z1054⟩,⟨Z1828,Z6042,Z1828,Z1828⟩,⟨Z2576,Z7046,Z2576,Z2576⟩⟩,⟨⟨Z574,Z3795,Z574,Z574⟩,⟨Z1202,(R Z5379 u120 120),Z1202,Z1202⟩,⟨Z1957,(R Z6390 u111 111),Z1957,Z1957⟩,⟨(R (R Z2713 u120 120) u124 124),Z7272,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u127 (R u121 Z3057 121) 127),Z7710,(R u65 Z69 65)⟩,⟨Z770,Z4518,Z770,Z770⟩,⟨(R Z1498 u125 125),(R Z5638 u96 96),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6753,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩⟩,⟨⟨(R u71 Z319 71),Z3445,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z935,Z4861,Z935,Z935⟩,⟨Z1752,Z5791,Z1752,Z1752⟩,⟨(R u126 Z2384 126),(R Z6897 u108 108),(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨Z481,Z3649,Z481,Z481⟩,⟨Z1088,(R Z5049 u124 124),Z1088,Z1088⟩,⟨Z1851,Z6118,Z1851,Z1851⟩,⟨Z2619,Z7100,Z2619,Z2619⟩⟩,⟨⟨Z620,Z3829,Z620,Z620⟩,⟨(R u121 Z1271 121),(R Z5434 u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u7 Z1981 7),Z6486,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2770 u125 125),Z7336,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩⟩,⟨⟨⟨Z163,(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7798,Z163⟩,⟨Z806,(R Z4699 u120 120),Z806,Z806⟩,⟨Z1574,Z5668,Z1574,Z1574⟩,⟨Z2212,Z6791,Z2212,Z2212⟩⟩,⟨⟨(R u7 Z339 7),Z3495,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z999 84),(R Z4887 u124 124),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1773,(R (R Z5835 u120 120) u124 124),Z1773,Z1773⟩,⟨Z2459,Z6925,Z2459,Z2459⟩⟩,⟨⟨Z514,Z3707,Z514,Z514⟩,⟨Z1123,Z5268,Z1123,Z1123⟩,⟨Z1883,Z6202,Z1883,Z1883⟩,⟨Z2649,(R (R Z7167 u108 108) u111 111),Z2649,Z2649⟩⟩,⟨⟨Z652,Z3875,Z652,Z652⟩,⟨(R u92 Z1326 92),(R Z5497 u124 124),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R Z2024 u111 111),Z6606,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R Z2851 u63 63),(R Z7440 u108 108),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z2941 57),(R Z7542 u108 108),(R u65 Z21 65)⟩,⟨Z696,Z4086,Z696,Z696⟩,⟨(R u92 Z1376 92),(R Z5588 u96 96),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R Z2080 u120 120),Z6686,(R Z2080 u120 120),(R Z2080 u120 120)⟩⟩,⟨⟨Z268,Z3353,Z7832,Z268⟩,⟨Z864,Z4790,Z864,Z864⟩,⟨Z1680,(R Z5715 u124 124),Z1680,Z1680⟩,⟨Z2253,Z6858,Z2253,Z2253⟩⟩,⟨⟨(R u1 Z398 1),Z3564,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1025,(R Z4963 u120 120),Z1025,Z1025⟩,⟨Z1816,Z5986,Z1816,Z1816⟩,⟨(R u121 Z2535 121),(R Z7012 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z548,Z3763,Z548,Z548⟩,⟨(R u71 Z1165 71),(R (R Z5349 u96 96) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1928,(R Z6338 u111 111),Z1928,Z1928⟩,⟨Z2674,(R Z7234 u108 108),Z2674,Z2674⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u126 (R u121 Z2996 121) 126),(R Z7628 u108 108),(R u1 Z41 1)⟩,⟨(R u7 Z723 7),(R (R Z4457 u96 96) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5618 u96 96),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2123 121),Z6733,(R u121 Z2123 121),(R u121 Z2123 121)⟩⟩,⟨⟨(R Z298 u69 69),Z3413,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u84 Z902 84),(R (R Z4836 u96 96) u124 124),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1729,(R Z5766 u124 124),Z1729,Z1729⟩,⟨(R (R Z2316 u46 46) u61 61),Z6884,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩⟩,⟨⟨Z454,Z3610,Z454,Z454⟩,⟨Z1062,Z5014,Z1062,Z1062⟩,⟨Z1832,Z6058,Z1832,Z1832⟩,⟨(R (R Z2586 u54 54) u58 58),Z7055,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u92 Z580 92),Z3803,(R u92 Z580 92),(R u92 Z580 92)⟩,⟨(R Z1208 u20 20),(R Z5388 u124 124),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z1963,Z6414,Z1963,Z1963⟩,⟨(R (R Z2740 u54 54) u61 61),Z7276,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩⟩,⟨⟨⟨Z88,(R u64 Z3076 64),(R Z7723 u108 108),Z88⟩,⟨Z779,Z4566,Z779,Z779⟩,⟨(R u126 Z1536 126),(R Z5643 u96 96),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2183 u108 108),Z6759,(R Z2183 u108 108),(R Z2183 u108 108)⟩⟩,⟨⟨(R u71 Z327 71),Z3451,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z942 u20 20),(R Z4866 u124 124),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1756,(R Z5799 u120 120),Z1756,Z1756⟩,⟨(R u126 Z2391 126),Z6901,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨Z486,Z3663,Z486,Z486⟩,⟨Z1103,(R Z5206 u124 124),Z1103,Z1103⟩,⟨Z1860,Z6138,Z1860,Z1860⟩,⟨Z2629,Z7121,Z2629,Z2629⟩⟩,⟨⟨Z629,Z3837,Z629,Z629⟩,⟨(R u121 Z1279 121),(R (R Z5440 u96 96) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u7 Z1990 7),Z6510,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2807 126),(R Z7373 u108 108),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R u64 (R u62 Z3275 62) 64),(R Z7804 u108 108),(R u84 Z181 84)⟩,⟨(R Z810 u96 96),Z4736,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1590,Z5676,Z1590,Z1590⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z6802 u108 108),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩⟩,⟨⟨(R u7 Z343 7),Z3503,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1003 84),(R Z4895 u120 120),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1788,(R (R Z5850 u120 120) u124 124),Z1788,Z1788⟩,⟨(R u64 Z2464 64),Z6932,(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨Z519,Z3713,Z519,Z519⟩,⟨Z1127,(R Z5275 u124 124),Z1127,Z1127⟩,⟨Z1897,Z6226,Z1897,Z1897⟩,⟨Z2656,(R Z7184 u108 108),Z2656,Z2656⟩⟩,⟨⟨Z663,Z3939,Z663,Z663⟩,⟨Z1352,(R (R Z5506 u120 120) u124 124),Z1352,Z1352⟩,⟨Z2044,Z6622,Z2044,Z2044⟩,⟨(R u127 Z2865 127),(R Z7464 u108 108),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z2884,Z7472,(R u1 Z5 1)⟩,⟨Z680,(R Z3998 u96 96),Z680,Z680⟩,⟨(R Z1363 u28 28),(R (R Z5518 u96 96) u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2056,(R Z6642 u111 111),Z2056,Z2056⟩⟩,⟨⟨Z189,(R u64 (R u62 Z3280 62) 64),(R Z7814 u108 108),Z189⟩,⟨(R u1 Z827 1),(R Z4748 u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u127 Z1598 127),Z5693,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R Z2241 u111 111),Z6822,(R Z2241 u111 111),(R Z2241 u111 111)⟩⟩,⟨⟨(R u71 Z364 71),Z3521,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1008 84),Z4922,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1793,(R (R Z5860 u120 120) u124 124),Z1793,Z1793⟩,⟨(R (R (R Z2503 u108 108) u111 111) u128 128),Z6957,(R (R (R Z2503 u108 108) u111 111) u128 128),(R (R (R Z2503 u108 108) u111 111) u128 128)⟩⟩,⟨⟨Z529,Z3729,Z529,Z529⟩,⟨(R u7 Z1137 7),(R Z5296 u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1905,(R Z6278 u108 108),Z1905,Z1905⟩,⟨Z2661,Z7200,Z2661,Z2661⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u121 Z2949 121),(R (R Z7561 u108 108) u111 111),(R u65 Z27 65)⟩,⟨Z703,Z4230,Z703,Z703⟩,⟨Z1385,(R (R Z5596 u96 96) u124 124),Z1385,Z1385⟩,⟨(R u57 Z2089 57),Z6710,(R u57 Z2089 57),(R u57 Z2089 57)⟩⟩,⟨⟨Z285,Z3373,Z7848,Z285⟩,⟨Z883,Z4804,Z883,Z883⟩,⟨(R u65 Z1698 65),(R Z5736 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2258,Z6864,Z2258,Z2258⟩⟩,⟨⟨(R u65 Z424 65),Z3572,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1041,(R Z4982 u96 96),Z1041,Z1041⟩,⟨Z1821,Z6010,Z1821,Z1821⟩,⟨(R u121 Z2547 121),Z7020,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z557,Z3782,Z557,Z557⟩,⟨(R u71 Z1174 71),Z5358,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6358,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2689 u20 20),(R Z7261 u108 108),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u57 Z3021 57),(R Z7669 u108 108),(R u65 Z62 65)⟩,⟨(R u71 Z742 71),(R (R Z4463 u96 96) u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1481,(R Z5626 u96 96),Z1481,Z1481⟩,⟨Z2136,Z6741,Z2136,Z2136⟩⟩,⟨⟨(R u7 Z309 7),Z3427,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z907,Z4845,Z907,Z907⟩,⟨Z1741,Z5774,Z1741,Z1741⟩,⟨(R (R Z2344 u111 111) u125 125),Z6889,(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩⟩,⟨⟨Z464,Z3627,Z464,Z464⟩,⟨(R Z1073 u69 69),(R Z5026 u120 120),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1837,(R Z6086 u108 108),Z1837,Z1837⟩,⟨Z2607,Z7071,Z2607,Z2607⟩⟩,⟨⟨(R Z594 u108 108),Z3818,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u57 Z1239 57),(R Z5406 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1971,(R Z6438 u111 111),Z1971,Z1971⟩,⟨Z2757,(R Z7288 u108 108),Z2757,Z2757⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u126 Z3206 126),Z7769,(R u71 (R u65 Z115 65) 71)⟩,⟨Z788,Z4594,Z788,Z788⟩,⟨Z1553,(R (R (R Z5650 u96 96) u120 120) u124 124),Z1553,Z1553⟩,⟨Z2189,Z6772,Z2189,Z2189⟩⟩,⟨⟨(R u71 Z332 71),Z3469,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z948 84),(R Z4873 u120 120),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1761,(R Z5808 u120 120),Z1761,Z1761⟩,⟨(R Z2422 u63 63),Z6910,(R Z2422 u63 63),(R Z2422 u63 63)⟩⟩,⟨⟨Z491,Z3674,Z491,Z491⟩,⟨Z1108,(R Z5243 u96 96),Z1108,Z1108⟩,⟨(R Z1868 u108 108),Z6162,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2642,(R Z7148 u108 108),Z2642,Z2642⟩⟩,⟨⟨Z641,Z3858,Z641,Z641⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5471 u124 124),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u7 Z1997 7),Z6530,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2825,(R Z7384 u108 108),Z2825,Z2825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u64 Z2895 64),Z7505,(R u1 Z13 1)⟩,⟨Z686,Z4014,Z686,Z686⟩,⟨(R u92 Z1368 92),(R Z5549 u124 124),(R u92 Z1368 92),(R u92 Z1368 92)⟩,⟨Z2067,(R Z6658 u108 108),Z2067,Z2067⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3321,(R Z7823 u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u65 Z847 65),Z4774,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u64 Z1616 64),Z5698,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2246,Z6832,Z2246,Z2246⟩⟩,⟨⟨(R u71 Z368 71),Z3531,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1012 84),Z4930,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1799,Z5958,Z1799,Z1799⟩,⟨Z2507,(R Z6978 u108 108),Z2507,Z2507⟩⟩,⟨⟨Z540,Z3738,Z540,Z540⟩,⟨(R u7 Z1145 7),(R (R Z5310 u120 120) u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z1919 u69 69),Z6306,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2665,Z7209,Z2665,Z2665⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z2955 121),(R Z7608 u108 108),(R (R u65 Z34 65) u69 69)⟩,⟨(R u7 Z710 7),(R Z4306 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u92 (R u84 Z1428 84) 92),(R Z5609 u96 96),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R u57 Z2100 57),Z6717,(R u57 Z2100 57),(R u57 Z2100 57)⟩⟩,⟨⟨Z290,Z3382,Z290,Z290⟩,⟨(R u84 Z891 84),(R Z4823 u120 120),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1704 65),(R (R Z5750 u120 120) u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2262,(R Z6870 u108 108),Z2262,Z2262⟩⟩,⟨⟨(R u65 Z431 65),Z3591,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1050,(R (R Z4989 u96 96) u124 124),Z1050,Z1050⟩,⟨Z1825,Z6026,Z1825,Z1825⟩,⟨Z2556,(R Z7032 u108 108),Z2556,Z2556⟩⟩,⟨⟨(R Z569 u28 28),Z3787,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1186,Z5373,Z1186,Z1186⟩,⟨Z1953,Z6378,Z1953,Z1953⟩,⟨(R u84 Z2696 84),Z7267,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u57 Z3034 57),Z7705,(R u65 Z66 65)⟩,⟨Z759,Z4490,Z759,Z759⟩,⟨(R Z1495 u125 125),(R Z5634 u96 96),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6746,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩⟩,⟨⟨(R u7 Z315 7),Z3439,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z915,(R Z4856 u120 120),Z915,Z915⟩,⟨Z1749,(R Z5781 u124 124),Z1749,Z1749⟩,⟨(R u126 Z2377 126),Z6894,(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨Z476,Z3644,Z476,Z476⟩,⟨Z1077,(R Z5040 u124 124),Z1077,Z1077⟩,⟨Z1847,Z6102,Z1847,Z1847⟩,⟨Z2612,Z7083,Z2612,Z2612⟩⟩,⟨⟨Z609,Z3824,Z609,Z609⟩,⟨(R u57 Z1251 57),(R (R Z5415 u120 120) u124 124),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z1975,Z6462,Z1975,Z1975⟩,⟨(R Z2766 u125 125),(R Z7303 u108 108),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩⟩,⟨⟨⟨Z141,(R (R u126 (R Z3210 u125 125) 126) u128 128),Z7780,Z141⟩,⟨Z799,(R Z4662 u120 120),Z799,Z799⟩,⟨Z1559,Z5663,Z1559,Z1559⟩,⟨Z2200,Z6786,Z2200,Z2200⟩⟩,⟨⟨(R u7 Z336 7),Z3488,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z969,Z4883,Z969,Z969⟩,⟨Z1765,(R Z5820 u120 120),Z1765,Z1765⟩,⟨(R Z2426 u63 63),Z6918,(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨Z500,Z3690,Z500,Z500⟩,⟨Z1118,Z5249,Z1118,Z1118⟩,⟨Z1873,Z6182,Z1873,Z1873⟩,⟨Z2646,Z7156,Z2646,Z2646⟩⟩,⟨⟨(R Z649 u69 69),Z3864,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u92 Z1316 92),(R Z5491 u120 120),(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨(R u71 Z2016 71),(R Z6590 u111 111),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2848,Z7416,Z2848,Z2848⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z2901 u54 54),(R Z7518 u108 108),(R u1 Z17 1)⟩,⟨Z691,(R Z4042 u124 124),Z691,Z691⟩,⟨(R u92 Z1373 92),(R Z5575 u124 124),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R Z2077 u120 120),(R Z6674 u108 108),(R Z2077 u120 120),(R Z2077 u120 120)⟩⟩,⟨⟨Z265,Z3339,(R Z7828 u108 108),Z265⟩,⟨(R u65 Z854 65),(R Z4782 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1663 1),(R Z5703 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2250,Z6849,Z2250,Z2250⟩⟩,⟨⟨Z387,Z3550,Z387,Z387⟩,⟨(R u92 (R u84 Z1016 84) 92),Z4946,(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨Z1813,Z5974,Z1813,Z1813⟩,⟨(R u57 Z2518 57),Z6990,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z545,Z3754,Z545,Z545⟩,⟨(R u71 Z1158 71),(R Z5345 u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z1923 u69 69),Z6326,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2669,Z7227,Z2669,Z2669⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u121 Z2962 121),Z7616,(R u1 Z38 1)⟩,⟨(R u7 Z719 7),(R Z4430 u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1458,(R (R Z5614 u96 96) u120 120),Z1458,Z1458⟩,⟨(R u121 Z2117 121),(R Z6727 u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩⟩,⟨⟨(R Z295 u69 69),Z3388,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z897,(R Z4833 u96 96),Z897,Z897⟩,⟨Z1723,Z5757,Z1723,Z1723⟩,⟨Z2268,(R (R Z6878 u108 108) u111 111),Z2268,Z2268⟩⟩,⟨⟨Z450,Z3596,Z450,Z450⟩,⟨Z1056,(R Z5000 u124 124),Z1056,Z1056⟩,⟨Z1829,Z6046,Z1829,Z1829⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7049 u108 108),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u92 Z575 92),Z3799,(R u92 Z575 92),(R u92 Z575 92)⟩,⟨(R Z1203 u20 20),(R Z5380 u124 124),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1960,Z6394,Z1960,Z1960⟩,⟨Z2719,Z7273,Z2719,Z2719⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u121 Z3058 121),Z7713,(R u65 Z70 65)⟩,⟨Z771,Z4530,Z771,Z771⟩,⟨(R Z1499 u125 125),(R Z5639 u96 96),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2169,Z6756,Z2169,Z2169⟩⟩,⟨⟨(R u71 Z320 71),Z3446,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z938 u20 20),Z4862,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1753,(R Z5793 u120 120),Z1753,Z1753⟩,⟨(R u126 Z2386 126),(R Z6898 u111 111),(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨Z483,Z3651,Z483,Z483⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5051 u120 120),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1854,Z6122,Z1854,Z1854⟩,⟨Z2620,(R Z7103 u108 108),Z2620,Z2620⟩⟩,⟨⟨Z625,Z3830,Z625,Z625⟩,⟨(R u121 Z1274 121),(R Z5437 u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u7 Z1984 7),Z6498,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2771 u125 125),Z7346,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R Z7799 u108 108),(R Z164 u20 20)⟩,⟨(R Z807 u96 96),(R (R Z4721 u120 120) u124 124),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R Z1577 u63 63),(R Z5669 u120 120),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2213,Z6794,Z2213,Z2213⟩⟩,⟨⟨(R u7 Z340 7),Z3498,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1000 84),Z4889,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1779,(R Z5841 u124 124),Z1779,Z1779⟩,⟨Z2461,Z6926,Z2461,Z2461⟩⟩,⟨⟨Z515,Z3708,Z515,Z515⟩,⟨Z1124,Z5270,Z1124,Z1124⟩,⟨Z1893,Z6206,Z1893,Z1893⟩,⟨Z2651,(R Z7168 u108 108),Z2651,Z2651⟩⟩,⟨⟨Z653,Z3881,Z653,Z653⟩,⟨(R u92 Z1328 92),(R Z5500 u120 120),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨Z2030,Z6610,Z2030,Z2030⟩,⟨(R u127 Z2862 127),Z7454,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z2945 57),Z7547,(R u65 Z22 65)⟩,⟨Z699,Z4094,Z699,Z699⟩,⟨(R u92 Z1377 92),(R Z5589 u96 96),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R Z2081 u120 120),(R (R Z6690 u108 108) u111 111),(R Z2081 u120 120),(R Z2081 u120 120)⟩⟩,⟨⟨Z269,Z3355,(R (R Z7837 u108 108) u111 111),Z269⟩,⟨Z869,Z4793,Z869,Z869⟩,⟨(R u65 Z1689 65),(R Z5722 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2254,(R Z6859 u108 108),Z2254,Z2254⟩⟩,⟨⟨(R u65 Z415 65),Z3566,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1027,(R Z4964 u124 124),Z1027,Z1027⟩,⟨Z1817,Z5994,Z1817,Z1817⟩,⟨(R u121 Z2538 121),Z7016,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z550,Z3775,Z550,Z550⟩,⟨(R u71 Z1167 71),(R (R Z5350 u96 96) u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1931,Z6342,Z1931,Z1931⟩,⟨Z2677,Z7241,Z2677,Z2677⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u126 (R u121 Z2997 121) 126),Z7636,(R u1 Z42 1)⟩,⟨(R u7 Z725 7),(R (R Z4458 u96 96) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5619 u96 96),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2125 121),Z6734,(R u121 Z2125 121),(R u121 Z2125 121)⟩⟩,⟨⟨(R u7 Z304 7),Z3415,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z903 84),Z4839,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1734,Z5768,Z1734,Z1734⟩,⟨(R (R Z2318 u46 46) u61 61),Z6885,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩⟩,⟨⟨Z456,Z3611,Z456,Z456⟩,⟨Z1064,Z5015,Z1064,Z1064⟩,⟨Z1833,Z6070,Z1833,Z1833⟩,⟨Z2589,Z7061,Z2589,Z2589⟩⟩,⟨⟨Z583,Z3805,Z583,Z583⟩,⟨(R u84 Z1209 84),(R Z5400 u120 120),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1965,Z6418,Z1965,Z1965⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7279 u108 108),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u64 Z3088 64),Z7725,(R u7 (R u1 Z89 1) 7)⟩,⟨Z780,Z4570,Z780,Z780⟩,⟨(R u126 Z1544 126),(R (R Z5644 u96 96) u120 120),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2185 u108 108),(R Z6760 u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩⟩,⟨⟨(R u71 Z328 71),Z3454,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z943,Z4869,Z943,Z943⟩,⟨Z1757,(R Z5800 u124 124),Z1757,Z1757⟩,⟨(R u126 Z2393 126),Z6902,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨Z487,Z3665,Z487,Z487⟩,⟨Z1104,(R Z5219 u120 120),Z1104,Z1104⟩,⟨Z1863,Z6142,Z1863,Z1863⟩,⟨Z2632,Z7123,Z2632,Z2632⟩⟩,⟨⟨Z631,Z3839,Z631,Z631⟩,⟨(R u121 Z1280 121),(R (R Z5441 u96 96) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u7 Z1992 7),Z6514,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2815 126),Z7377,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R u64 (R u62 Z3276 62) 64),(R Z7808 u108 108),(R u84 Z183 84)⟩,⟨Z811,Z4737,Z811,Z811⟩,⟨(R u127 Z1592 127),(R Z5677 u120 120),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R (R Z2237 u108 108) u111 111),Z6804,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩⟩,⟨⟨(R u7 Z344 7),Z3505,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R Z4896 u124 124),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨Z1789,(R Z5854 u120 120),Z1789,Z1789⟩,⟨Z2472,Z6933,Z2472,Z2472⟩⟩,⟨⟨Z522,Z3715,Z522,Z522⟩,⟨Z1128,(R Z5282 u120 120),Z1128,Z1128⟩,⟨Z1899,Z6230,Z1899,Z1899⟩,⟨Z2657,(R Z7185 u111 111),Z2657,Z2657⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z3947,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1355,(R Z5511 u96 96),Z1355,Z1355⟩,⟨Z2047,Z6626,Z2047,Z2047⟩,⟨(R u127 Z2866 127),Z7466,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2885,(R Z7479 u108 108),(R u1 Z6 1)⟩,⟨Z681,Z4002,Z681,Z681⟩,⟨(R Z1364 u28 28),(R (R Z5519 u96 96) u124 124),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2057,Z6646,Z2057,Z2057⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3317,Z7817,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z840 65),(R Z4749 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1600 u96 96),Z5694,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2243,(R Z6825 u108 108),Z2243,Z2243⟩⟩,⟨⟨(R u71 Z365 71),Z3524,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1009 84),Z4923,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1794,(R (R Z5866 u120 120) u124 124),Z1794,Z1794⟩,⟨(R (R Z2504 u111 111) u128 128),Z6964,(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩⟩,⟨⟨Z531,Z3732,Z531,Z531⟩,⟨(R u7 Z1139 7),(R Z5301 u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1909,Z6286,Z1909,Z1909⟩,⟨Z2662,Z7203,Z2662,Z2662⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u121 Z2951 121),(R Z7562 u108 108),(R u65 Z31 65)⟩,⟨Z704,Z4274,Z704,Z704⟩,⟨Z1387,(R (R Z5605 u96 96) u120 120),Z1387,Z1387⟩,⟨(R u57 Z2091 57),Z6713,(R u57 Z2091 57),(R u57 Z2091 57)⟩⟩,⟨⟨Z287,Z3375,(R (R Z7849 u108 108) u111 111),Z287⟩,⟨(R Z885 u20 20),(R Z4810 u120 120),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1700 65),(R Z5740 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2259,(R Z6865 u108 108),Z2259,Z2259⟩⟩,⟨⟨(R u65 Z427 65),Z3574,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1044,(R Z4985 u96 96),Z1044,Z1044⟩,⟨Z1822,(R Z6014 u108 108),Z1822,Z1822⟩,⟨(R u121 Z2548 121),(R Z7023 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z559,Z3783,Z559,Z559⟩,⟨(R u71 Z1175 71),(R Z5360 u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6366,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z2690 u20 20),(R Z7262 u111 111),(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u57 Z3022 57),Z7671,(R u65 Z63 65)⟩,⟨(R u71 Z745 71),Z4470,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1484,(R Z5628 u96 96),Z1484,Z1484⟩,⟨Z2140,Z6743,Z2140,Z2140⟩⟩,⟨⟨(R u7 Z310 7),Z3428,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z908,(R Z4846 u120 120),Z908,Z908⟩,⟨Z1743,(R Z5776 u120 120),Z1743,Z1743⟩,⟨(R (R Z2345 u111 111) u125 125),Z6890,(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩⟩,⟨⟨Z470,Z3633,Z470,Z470⟩,⟨(R Z1074 u69 69),(R Z5027 u124 124),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1838,(R Z6090 u111 111),Z1838,Z1838⟩,⟨Z2608,Z7075,Z2608,Z2608⟩⟩,⟨⟨Z599,Z3821,Z599,Z599⟩,⟨(R u57 Z1242 57),(R Z5409 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1972,Z6442,Z1972,Z1972⟩,⟨Z2758,Z7293,Z2758,Z2758⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u126 Z3207 126),Z7777,(R u71 (R u65 Z125 65) 71)⟩,⟨Z791,Z4598,Z791,Z791⟩,⟨Z1554,Z5655,Z1554,Z1554⟩,⟨Z2194,(R Z6775 u108 108),Z2194,Z2194⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3470,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u84 Z950 84),(R Z4874 u124 124),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1762,(R Z5809 u124 124),Z1762,Z1762⟩,⟨Z2423,Z6911,Z2423,Z2423⟩⟩,⟨⟨Z492,Z3675,Z492,Z492⟩,⟨Z1110,(R (R Z5244 u96 96) u120 120),Z1110,Z1110⟩,⟨(R Z1869 u108 108),Z6166,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2643,Z7153,Z2643,Z2643⟩⟩,⟨⟨Z644,Z3859,Z644,Z644⟩,⟨(R (R Z1313 u30 30) u58 58),Z5476,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u71 Z2007 71),Z6570,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2826,(R Z7393 u108 108),Z2826,Z2826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u64 Z2896 64),(R Z7508 u108 108),(R u1 Z14 1)⟩,⟨Z687,Z4022,Z687,Z687⟩,⟨(R u92 Z1369 92),(R Z5556 u120 120),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2069,(R Z6662 u111 111),Z2069,Z2069⟩⟩,⟨⟨Z247,Z3322,(R Z7824 u111 111),Z247⟩,⟨(R u65 Z849 65),Z4775,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u64 Z1626 64),(R Z5699 u120 120),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2247,Z6834,Z2247,Z2247⟩⟩,⟨⟨(R u71 Z369 71),Z3545,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u92 (R u84 Z1013 84) 92),(R Z4934 u120 120),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨Z1803,Z5962,Z1803,Z1803⟩,⟨(R u57 Z2509 57),Z6980,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z541,Z3739,Z541,Z541⟩,⟨(R u7 Z1146 7),(R Z5324 u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1920 u69 69),Z6314,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2666,(R Z7211 u108 108),Z2666,Z2666⟩⟩⟩,⟨⟨⟨Z35,(R u121 Z2956 121),Z7610,Z35⟩,⟨(R u7 Z713 7),Z4382,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u92 (R u84 Z1434 84) 92),(R Z5610 u96 96),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R u57 Z2102 57),Z6719,(R u57 Z2102 57),(R u57 Z2102 57)⟩⟩,⟨⟨Z291,Z3384,Z291,Z291⟩,⟨(R u84 Z892 84),(R Z4824 u124 124),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1706,Z5754,Z1706,Z1706⟩,⟨Z2264,(R Z6874 u108 108),Z2264,Z2264⟩⟩,⟨⟨Z436,Z3593,Z436,Z436⟩,⟨Z1051,Z4992,Z1051,Z1051⟩,⟨Z1826,Z6030,Z1826,Z1826⟩,⟨Z2560,Z7038,Z2560,Z2560⟩⟩,⟨⟨(R Z570 u28 28),Z3789,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1197,Z5375,Z1197,Z1197⟩,⟨Z1954,Z6382,Z1954,Z1954⟩,⟨(R u84 Z2702 84),(R Z7268 u108 108),(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u127 (R u121 Z3055 121) 127),Z7707,(R u65 Z67 65)⟩,⟨Z761,(R Z4506 u124 124),Z761,Z761⟩,⟨(R Z1496 u125 125),(R (R Z5635 u96 96) u120 120),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2160 u58 58),Z6748,(R Z2160 u58 58),(R Z2160 u58 58)⟩⟩,⟨⟨(R u7 Z316 7),Z3441,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z917,(R Z4857 u124 124),Z917,Z917⟩,⟨Z1750,(R Z5784 u124 124),Z1750,Z1750⟩,⟨(R u126 Z2380 126),Z6895,(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨Z478,Z3645,Z478,Z478⟩,⟨Z1079,(R Z5044 u120 120),Z1079,Z1079⟩,⟨Z1848,Z6110,Z1848,Z1848⟩,⟨Z2613,Z7084,Z2613,Z2613⟩⟩,⟨⟨Z615,Z3825,Z615,Z615⟩,⟨(R u121 Z1268 121),(R Z5428 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1976,Z6466,Z1976,Z1976⟩,⟨(R Z2767 u125 125),Z7313,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩⟩,⟨⟨⟨Z156,(R u127 Z3255 127),(R Z7787 u108 108),Z156⟩,⟨Z802,(R Z4666 u124 124),Z802,Z802⟩,⟨Z1564,Z5665,Z1564,Z1564⟩,⟨Z2206,Z6788,Z2206,Z2206⟩⟩,⟨⟨(R u7 Z337 7),Z3489,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z997 84),Z4884,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1770,(R Z5826 u124 124),Z1770,Z1770⟩,⟨(R Z2427 u63 63),Z6919,(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨Z503,Z3691,Z503,Z503⟩,⟨Z1119,(R Z5256 u124 124),Z1119,Z1119⟩,⟨Z1876,Z6190,Z1876,Z1876⟩,⟨Z2647,Z7158,Z2647,Z2647⟩⟩,⟨⟨(R Z650 u69 69),Z3866,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u92 Z1317 92),Z5494,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R u71 Z2019 71),Z6594,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2849 u63 63),Z7427,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u57 Z2939 57),Z7520,(R u1 Z18 1)⟩,⟨Z692,Z4058,Z692,Z692⟩,⟨(R u92 Z1374 92),(R Z5582 u124 124),(R u92 Z1374 92),(R u92 Z1374 92)⟩,⟨Z2078,(R Z6678 u111 111),Z2078,Z2078⟩⟩,⟨⟨Z266,Z3351,(R Z7829 u108 108),Z266⟩,⟨(R u65 Z856 65),(R Z4786 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1666 1),(R (R Z5705 u120 120) u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2251,(R Z6852 u108 108),Z2251,Z2251⟩⟩,⟨⟨(R u1 Z389 1),Z3551,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1019 84),(R Z4949 u120 120),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1814,Z5978,Z1814,Z1814⟩,⟨(R u57 Z2521 57),Z7002,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z546,Z3756,Z546,Z546⟩,⟨(R u71 Z1161 71),(R Z5346 u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1924,Z6330,Z1924,Z1924⟩,⟨Z2671,Z7231,Z2671,Z2671⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u121 Z2963 121),(R Z7623 u108 108),(R u1 Z39 1)⟩,⟨(R u7 Z720 7),(R Z4434 u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1461,(R (R Z5615 u96 96) u124 124),Z1461,Z1461⟩,⟨(R u121 Z2119 121),Z6731,(R u121 Z2119 121),(R u121 Z2119 121)⟩⟩,⟨⟨(R Z296 u69 69),Z3390,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z899,(R Z4834 u96 96),Z899,Z899⟩,⟨Z1724,(R Z5758 u120 120),Z1724,Z1724⟩,⟨Z2295,(R Z6879 u108 108),Z2295,Z2295⟩⟩,⟨⟨Z452,Z3606,Z452,Z452⟩,⟨Z1058,(R Z5010 u124 124),Z1058,Z1058⟩,⟨Z1830,Z6050,Z1830,Z1830⟩,⟨(R (R Z2582 u54 54) u58 58),Z7051,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨Z577,Z3800,Z577,Z577⟩,⟨(R Z1205 u20 20),Z5383,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z1961,Z6398,Z1961,Z1961⟩,⟨Z2735,(R Z7274 u108 108),Z2735,Z2735⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u121 Z3059 121),(R Z7714 u108 108),(R u65 Z71 65)⟩,⟨Z775,Z4554,Z775,Z775⟩,⟨(R u126 Z1533 126),(R (R Z5640 u96 96) u120 120),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2171,Z6757,Z2171,Z2171⟩⟩,⟨⟨(R u71 Z321 71),Z3447,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z940 u20 20),Z4863,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1754,(R Z5794 u124 124),Z1754,Z1754⟩,⟨(R u126 Z2388 126),Z6899,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨Z484,Z3653,Z484,Z484⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5052 u124 124),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1856,Z6126,Z1856,Z1856⟩,⟨Z2623,Z7107,Z2623,Z2623⟩⟩,⟨⟨Z626,Z3833,Z626,Z626⟩,⟨(R u121 Z1276 121),(R Z5438 u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u7 Z1986 7),Z6502,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2803 126),(R Z7367 u111 111),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R Z7800 u111 111),(R Z165 u20 20)⟩,⟨(R Z808 u96 96),(R (R Z4722 u120 120) u124 124),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R Z1578 u63 63),(R Z5670 u124 124),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2230,Z6795,Z2230,Z2230⟩⟩,⟨⟨(R u7 Z341 7),Z3500,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u92 (R u84 Z1001 84) 92),(R Z4891 u120 120),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨Z1782,(R Z5845 u124 124),Z1782,Z1782⟩,⟨(R u64 Z2462 64),(R Z6928 u108 108),(R u64 Z2462 64),(R u64 Z2462 64)⟩⟩,⟨⟨Z517,Z3710,Z517,Z517⟩,⟨Z1125,Z5271,Z1125,Z1125⟩,⟨Z1894,(R Z6218 u108 108),Z1894,Z1894⟩,⟨Z2652,Z7179,Z2652,Z2652⟩⟩,⟨⟨Z654,Z3895,Z654,Z654⟩,⟨Z1339,(R Z5503 u120 120),Z1339,Z1339⟩,⟨Z2041,(R Z6614 u108 108),Z2041,Z2041⟩,⟨Z2863,Z7461,Z2863,Z2863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z2946 57),(R Z7548 u108 108),(R u65 Z23 65)⟩,⟨Z700,Z4214,Z700,Z700⟩,⟨Z1378,(R Z5591 u96 96),Z1378,Z1378⟩,⟨(R Z2082 u120 120),(R Z6694 u108 108),(R Z2082 u120 120),(R Z2082 u120 120)⟩⟩,⟨⟨Z270,Z3357,(R Z7838 u108 108),Z270⟩,⟨Z873,(R Z4796 u120 120),Z873,Z873⟩,⟨(R u65 Z1692 65),(R Z5723 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2255,(R Z6860 u111 111),Z2255,Z2255⟩⟩,⟨⟨(R u65 Z418 65),Z3568,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1028,(R Z4966 u96 96),Z1028,Z1028⟩,⟨Z1818,Z5998,Z1818,Z1818⟩,⟨(R u121 Z2541 121),Z7017,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z551,Z3776,Z551,Z551⟩,⟨(R u71 Z1169 71),Z5353,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1937,Z6346,Z1937,Z1937⟩,⟨Z2678,Z7243,Z2678,Z2678⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u126 (R u121 Z2998 121) 126),(R Z7639 u108 108),(R u1 Z43 1)⟩,⟨(R u71 Z733 71),(R (R Z4459 u96 96) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5621 u96 96),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2126 121),Z6735,(R u121 Z2126 121),(R u121 Z2126 121)⟩⟩,⟨⟨(R u7 Z305 7),Z3422,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z904 84),Z4840,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1735,Z5769,Z1735,Z1735⟩,⟨(R (R Z2319 u46 46) u61 61),Z6886,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩⟩,⟨⟨Z459,Z3613,Z459,Z459⟩,⟨Z1067,(R Z5018 u120 120),Z1067,Z1067⟩,⟨Z1834,Z6074,Z1834,Z1834⟩,⟨Z2596,(R Z7064 u108 108),Z2596,Z2596⟩⟩,⟨⟨(R u92 Z584 92),Z3806,(R u92 Z584 92),(R u92 Z584 92)⟩,⟨(R u84 Z1220 84),(R Z5401 u124 124),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1966,Z6422,Z1966,Z1966⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7283 u108 108),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3095 u28 28) u58 58),(R (R Z7727 u108 108) u111 111),(R u7 (R u1 Z99 1) 7)⟩,⟨Z783,(R Z4578 u120 120),Z783,Z783⟩,⟨(R u126 Z1545 126),(R (R Z5645 u96 96) u124 124),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2186 u108 108),(R Z6761 u111 111),(R Z2186 u108 108),(R Z2186 u108 108)⟩⟩,⟨⟨(R u71 Z329 71),Z3455,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z944 84),Z4870,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1758,Z5802,Z1758,Z1758⟩,⟨(R u126 Z2394 126),Z6903,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨Z488,Z3670,Z488,Z488⟩,⟨Z1105,(R Z5220 u124 124),Z1105,Z1105⟩,⟨(R Z1865 u108 108),Z6146,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2634,(R Z7124 u108 108),Z2634,Z2634⟩⟩,⟨⟨Z632,Z3840,Z632,Z632⟩,⟨Z1282,(R Z5452 u124 124),Z1282,Z1282⟩,⟨(R u7 Z1993 7),(R Z6518 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2816 126),Z7378,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R u64 (R u62 Z3277 62) 64),Z7810,(R u84 Z184 84)⟩,⟨(R u1 Z814 1),(R Z4738 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u127 Z1594 127),(R Z5678 u124 124),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R (R Z2238 u108 108) u111 111),Z6811,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩⟩,⟨⟨(R u71 Z361 71),Z3506,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u92 (R u84 Z1005 84) 92),(R Z4898 u120 120),(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨Z1790,(R Z5855 u124 124),Z1790,Z1790⟩,⟨(R u64 Z2473 64),Z6939,(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨Z523,Z3716,Z523,Z523⟩,⟨Z1129,(R Z5283 u124 124),Z1129,Z1129⟩,⟨Z1900,Z6234,Z1900,Z1900⟩,⟨Z2658,Z7191,Z2658,Z2658⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z3974,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1358,(R Z5512 u96 96),Z1358,Z1358⟩,⟨Z2052,Z6630,Z2052,Z2052⟩,⟨(R u127 Z2868 127),Z7468,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43949 ok43949)
