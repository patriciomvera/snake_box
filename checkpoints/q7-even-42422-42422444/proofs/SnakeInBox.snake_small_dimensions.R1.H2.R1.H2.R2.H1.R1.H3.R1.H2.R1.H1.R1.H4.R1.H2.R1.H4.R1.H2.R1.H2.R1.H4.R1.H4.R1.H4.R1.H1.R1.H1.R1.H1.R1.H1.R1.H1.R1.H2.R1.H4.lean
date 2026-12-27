import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s36059 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408169) (lf 7453232280287582666764) (lf 57349)) (node (lf 11476983971) (lf 3489988632) (lf 891813893100847152) (lf 11476983971)) (node (lf 97926681115941660810297348) (lf 1117018059967332392) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15504007331) (lf 9371846814931498893376) (lf 15504007331) (lf 15504007331))) (node (node (lf 81000834017453136398098442) (lf 3293521) (lf 7305649324896429572116) (lf 81000834017453136398098442)) (node (lf 8633913991695749628042) (lf 981901273039798296) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8043708269824413548682) (lf 8486511174787770613804) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13282128667113555558440) (lf 1026932871938097228) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 12013723795) (lf 3416479) (lf 7231916392896497319958) (lf 12013723795)) (node (lf 837769598262853778) (lf 7084369465202851627036) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6107603027) (lf 1008926169741606964) (lf 6107603027) (lf 6107603027)) (node (lf 974931) (lf 1144039658134208598) (lf 974931) (lf 974931))) (node (node (lf 86322065875085) (lf 954868679756480523) (lf 8560081971703559094304) (lf 86322065875085)) (node (lf 69823350956063) (lf 123151745187880) (lf 69823350956063) (lf 69823350956063)) (node (lf 122610245066955) (lf 8486484158687564480566) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204243140798) (lf 101166076616740) (lf 140204243140798) (lf 140204243140798)))) (node (node (node (lf 1204363) (lf 3326257) (lf 8560145011103226118156) (lf 1204363)) (node (lf 88253503491431971867082756) (lf 105557411659800) (lf 936856486981271620) (lf 88253503491431971867082756)) (node (lf 1630279) (lf 11543150636) (lf 1630279) (lf 1630279)) (node (lf 127558718603460) (lf 8486484164185122619456) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 253969) (lf 3539291) (lf 8781505944386189901844) (lf 253969)) (node (lf 95119165653132) (lf 1026940568519524376) (lf 95119165653132) (lf 95119165653132)) (node (lf 13758980293) (lf 918834384642424884) (lf 13758980293) (lf 13758980293)) (node (lf 58830516477995) (lf 126457528238156) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 954848892909928580) (lf 196619) (lf 8560145016600784257046) (lf 954848892909928580)) (node (lf 101717107957927) (lf 918820091662532636) (lf 101717107957927) (lf 101717107957927)) (node (lf 14295916693) (lf 1117021358502264884) (lf 14295916693) (lf 14295916693)) (node (lf 991349) (lf 9371954915616207143002) (lf 991349) (lf 991349))) (node (node (lf 10805829787) (lf 1026937269984591883) (lf 7674611236765148987428) (lf 10805829787)) (node (lf 105015911309471) (lf 954865381221548072) (lf 105015911309471) (lf 105015911309471)) (node (lf 1826911) (lf 9371981917422762115126) (lf 1826911) (lf 1826911)) (node (lf 3195149) (lf 7305577262904345001996) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1351813) (lf 3244351) (lf 7010438369321756573716) (lf 1351813)) (node (lf 100617059360931) (lf 981884780365135896) (lf 8781650085962545086532) (lf 100617059360931)) (node (lf 44535120453701) (lf 8633941012189639344172) (lf 44535120453701) (lf 44535120453701)) (node (lf 108203214755541699262988326) (lf 8265060189303468556360) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1695883) (lf 3408231) (lf 8781695095570539806740) (lf 1695883)) (node (lf 16040468655) (lf 17046683672) (lf 16040468655) (lf 16040468655)) (node (lf 7449862223) (lf 1026926274868150324) (lf 7449862223) (lf 7449862223)) (node (lf 7315742765) (lf 8412697198885266473044) (lf 7315742765) (lf 7315742765))) (node (node (lf 100066162565266) (lf 116553870016523) (lf 7231844337501482516506) (lf 100066162565266)) (node (lf 9076626847213796245654) (lf 1035913683047989276) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5839167513) (lf 105565330604086) (lf 5839167513) (lf 5839167513)) (node (lf 16712130791) (lf 9150621011627589025888) (lf 16712130791) (lf 16712130791))) (node (node (lf 35736342732817) (lf 1053965465221333003) (lf 8191291207615796346916) (lf 35736342732817)) (node (lf 175926222913568) (lf 1008918473160097832) (lf 175926222913568) (lf 175926222913568)) (node (lf 140202833862815) (lf 918836584336949306) (lf 140202833862815) (lf 140202833862815)) (node (lf 3162391) (lf 8559964867118130970636) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1638544) (lf 3211591) (lf 6051252713483388846100) (lf 1638544)) (node (lf 58827831877675) (lf 12885426200) (lf 58827831877675) (lf 58827831877675)) (node (lf 128107132035269) (lf 8486457131592242069548) (lf 128107132035269) (lf 128107132035269)) (node (lf 9076870068535266394310) (lf 123158724870216) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1319057) (lf 3342703) (lf 7674566193072293806102) (lf 1319057)) (node (lf 864788446912544912) (lf 7822194192156302082076) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12396644407632502292496) (lf 981901273039798324) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 131407411994831) (lf 9372062998708729348180) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 6862900449933387776138) (lf 119852807651339) (lf 7453340374375221149722) (lf 6862900449933387776138)) (node (lf 11585104749883086422042) (lf 864785690750451752) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 8120770585) (lf 8043735279319965663286) (lf 8120770585) (lf 8120770585)) (node (lf 1007707) (lf 136355146301546) (lf 1007707) (lf 1007707))) (node (node (lf 1008894837821505680) (lf 17046683659) (lf 8191246172719034187814) (lf 1008894837821505680)) (node (lf 15235326147) (lf 128649974693928) (lf 15235326147) (lf 15235326147)) (node (lf 15101321377) (lf 8412697184591615311930) (lf 15101321377) (lf 15101321377)) (node (lf 3490077) (lf 6272613637970259607564) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 548871) (lf 3195179) (lf 7305676342096147333132) (lf 548871)) (node (lf 15235113123) (lf 125351036780568) (lf 7305793455477668479024) (lf 15235113123)) (node (lf 125907571876035) (lf 1117021358502264872) (lf 125907571876035) (lf 125907571876035)) (node (lf 1876069) (lf 8633995066380284166208) (lf 1876069) (lf 1876069))) (node (node (lf 112711552868493) (lf 3473749) (lf 828753600833699860) (lf 112711552868493)) (node (lf 24741897609229) (lf 14227767320) (lf 24741897609229) (lf 24741897609229)) (node (lf 8634058124478159274122) (lf 9371954890327439704108) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 128108608659657) (lf 1117004865827684428) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 7748434236364146507923) (lf 3539325) (lf 8191147084731138834454) (lf 7748434236364146507923)) (node (lf 11363716796102272647188) (lf 100066027552796) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6107586579) (lf 1117012562409111604) (lf 6107586579) (lf 6107586579)) (node (lf 1007667) (lf 1144040757645852758) (lf 1007667) (lf 1007667))) (node (node (lf 720662262378037388) (lf 12885426187) (lf 7674701306558673305632) (lf 720662262378037388)) (node (lf 96114251527134608588390430) (lf 139646432870440) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 999919527894007962) (lf 8412724203990356328502) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3187075) (lf 127555697860712) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597587) (lf 3473717) (lf 8560181039900245147660) (lf 1597587)) (node (lf 94569074278532) (lf 119852807651352) (lf 1071965575314260038) (lf 94569074278532)) (node (lf 98531217821732469624815622) (lf 7527091331768779194412) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 127558718357668) (lf 123158187999296) (lf 127558718357668) (lf 127558718357668))) (node (node (lf 647179) (lf 3293535) (lf 7674737328758622568468) (lf 647179)) (node (lf 3288719399) (lf 1053965465221333016) (lf 3288719399) (lf 3288719399)) (node (lf 14027432077) (lf 1026920777309929524) (lf 14027432077) (lf 14027432077)) (node (lf 109412288167125515646877738) (lf 136353133035596) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 116558702747780) (lf 837755296490422283) (lf 8560181045397803286550) (lf 116558702747780)) (node (lf 101717107859607) (lf 9150503880653881835548) (lf 101717107859607) (lf 101717107859607)) (node (lf 7986733143) (lf 7379535399074901999670) (lf 7986733143) (lf 7986733143)) (node (lf 2023543) (lf 9150621008329054142554) (lf 2023543) (lf 2023543))) (node (node (lf 10671579287) (lf 119852807929867) (lf 7674638258362913259556) (lf 10671579287)) (node (lf 140200551833775) (lf 12482723880) (lf 140200551833775) (lf 140200551833775)) (node (lf 53332690001951) (lf 136351656640566) (lf 53332690001951) (lf 53332690001951)) (node (lf 3326221) (lf 8559955859918876213260) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221601413) (lf 3375425) (lf 8559964871516177481748) (lf 13221601413)) (node (lf 126456052375714) (lf 1116992771199516696) (lf 8781650087062056714310) (lf 126456052375714)) (node (lf 57729796874311) (lf 918828887755554860) (lf 57729796874311) (lf 57729796874311)) (node (lf 135805726957799) (lf 8265096218100487585864) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 927837191354318986) (lf 3309929) (lf 7010456384819777716246) (lf 927837191354318986)) (node (lf 12819226791) (lf 864776894657396764) (lf 12819226791) (lf 12819226791)) (node (lf 16040730831) (lf 954873077803057204) (lf 16040730831) (lf 16040730831)) (node (lf 1957999) (lf 9371927890719907987540) (lf 1957999) (lf 1957999))) (node (node (lf 2214797333) (lf 327691) (lf 7453223280784909303834) (lf 2214797333)) (node (lf 12886417590) (lf 8265123215508996046876) (lf 12886417590) (lf 12886417590)) (node (lf 8120885321) (lf 8486403093894271664182) (lf 8120885321) (lf 8120885321)) (node (lf 16577781943) (lf 136354475212896) (lf 16577781943) (lf 16577781943))) (node (node (lf 53330676293657) (lf 1144037459110920199) (lf 828759099599880230) (lf 53330676293657)) (node (lf 106115288670369) (lf 116554004594728) (lf 106115288670369) (lf 106115288670369)) (node (lf 1008928926708908190) (lf 9150503897146556252218) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3293463) (lf 6272586616372495335436) (lf 3293463) (lf 3293463)))) (node (node (node (lf 221195) (lf 3342663) (lf 828750302298767380) (lf 221195)) (node (lf 102816082665643) (lf 109956934729752) (lf 102816082665643) (lf 102816082665643)) (node (lf 1044949476249747652) (lf 981879282807259180) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9076870068535266164902) (lf 128656283091016) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14027071633) (lf 3424627) (lf 7231862349700968775702) (lf 14027071633)) (node (lf 105564995944592) (lf 819740897712701468) (lf 105564995944592) (lf 105564995944592)) (node (lf 123709085573321) (lf 1053958868151468084) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203773452495) (lf 1053962166686400598) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1286173) (lf 954863182198259723) (lf 828752502127362080) (lf 1286173)) (node (lf 102816351084699) (lf 1008900880973791272) (lf 102816351084699) (lf 102816351084699)) (node (lf 1794139) (lf 116560447045686) (lf 1794139) (lf 1794139)) (node (lf 2089087) (lf 666609718516678668) (lf 2089087) (lf 2089087))) (node (node (lf 1008911880453062800) (lf 900805692213133336) (lf 8560289140584953397286) (lf 1008911880453062800)) (node (lf 14161633475) (lf 1008926169741606952) (lf 14161633475) (lf 14161633475)) (node (lf 1859683) (lf 125356808634426) (lf 1859683) (lf 1859683)) (node (lf 3244321) (lf 7231844329804901122060) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 286739) (lf 3326251) (lf 8781415867995595816972) (lf 286739)) (node (lf 29140078338083) (lf 864785690750451736) (lf 8191291214212866113584) (lf 29140078338083)) (node (lf 125908377215173) (lf 1144050653250650152) (lf 125908377215173) (lf 125908377215173)) (node (lf 107598678076773038304280644) (lf 8043735284817523802176) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 112711552966797) (lf 3227993) (lf 7674611227969055965204) (lf 112711552966797)) (node (lf 11068532859376786243596) (lf 123151745466392) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 42336231399437) (lf 9371972904725949218860) (lf 42336231399437) (lf 42336231399437)) (node (lf 128108541542600) (lf 8634085144969901506636) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 46731190542357) (lf 3473791) (lf 936849887629803542) (lf 46731190542357)) (node (lf 34638307680279) (lf 7527109337371195686940) (lf 34638307680279) (lf 34638307680279)) (node (lf 14698569875) (lf 1117015860944044084) (lf 14698569875) (lf 14698569875)) (node (lf 111830139851395718072385586) (lf 16643981398) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 4228128799) (lf 954875276826345483) (lf 8560181050895361425440) (lf 4228128799)) (node (lf 106115691405471) (lf 100061329932328) (lf 106115691405471) (lf 106115691405471)) (node (lf 1794205) (lf 9150593966940080570422) (lf 1794205) (lf 1794205)) (node (lf 3293443) (lf 5903624713299868942348) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1409392645) (lf 3408183) (lf 8781559983183671934988) (lf 1409392645)) (node (lf 125355869642884) (lf 128649974415384) (lf 1044957171689521246) (lf 125355869642884)) (node (lf 127007083520195) (lf 8412535047308448284716) (lf 127007083520195) (lf 127007083520195)) (node (lf 57731273252903) (lf 126456722931776) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 647215) (lf 3514795) (lf 7674755343157132083220) (lf 647215)) (node (lf 4228243499) (lf 1035953265466703896) (lf 4228243499) (lf 4228243499)) (node (lf 5436465223) (lf 918836583665713204) (lf 5436465223) (lf 5436465223)) (node (lf 131407411765419) (lf 1008922871206690900) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 84023517438318590189256710) (lf 85767678558219) (lf 8560289131788860375062) (lf 84023517438318590189256710)) (node (lf 100617327796375) (lf 8412670146501176623132) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232641470487) (lf 8486340043499488362550) (lf 52232641470487) (lf 52232641470487)) (node (lf 8121147447) (lf 9371999951612480929882) (lf 8121147447) (lf 8121147447))) (node (node (lf 14966579351) (lf 139646433148935) (lf 999900283352629284) (lf 14966579351)) (node (lf 9371810785588751548574) (lf 954868679756480552) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 105784551419033653416149022) (lf 7527136375461634375738) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260687) (lf 6124994649384040972300) (lf 3260687) (lf 3260687)))) (node (node (node (lf 188423) (lf 3522881) (lf 6125012668180596998164) (lf 188423)) (node (lf 57727112241189) (lf 102260353220632) (lf 8781695125257353756746) (lf 57727112241189)) (node (lf 7047028805) (lf 8633995055385167888428) (lf 7047028805) (lf 7047028805)) (node (lf 128108608413863) (lf 9371900862525073948744) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5435957261) (lf 3441003) (lf 6051252714582900473878) (lf 5435957261)) (node (lf 1450033) (lf 981870486713860124) (lf 1450033) (lf 1450033)) (node (lf 14966972615) (lf 954875276826345524) (lf 14966972615) (lf 14966972615)) (node (lf 69826438324271) (lf 125358553464916) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 85232590831888008332066826) (lf 954857684640038923) (lf 7010528444612839030810) (lf 85232590831888008332066826)) (node (lf 136352328261814) (lf 123155772080156) (lf 136352328261814) (lf 136352328261814)) (node (lf 8120967253) (lf 918834385313693750) (lf 8120967253) (lf 8120967253)) (node (lf 136905775456441) (lf 9371981942711529554020) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 87046201075363972919820304) (lf 15301640203) (lf 891813892429758502) (lf 87046201075363972919820304)) (node (lf 106115221553312) (lf 1053958868151468072) (lf 106115221553312) (lf 106115221553312)) (node (lf 1144036915530023070) (lf 8412670162993851039802) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3244315) (lf 7305604284502109274124) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1269899) (lf 3260747) (lf 7453205263087864905748) (lf 1269899)) (node (lf 129205167038635) (lf 954875276826345496) (lf 129205167038635) (lf 129205167038635)) (node (lf 99740291179273090748661770) (lf 1053936877918928940) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 57731273498665) (lf 8043735291414593568844) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1812111379) (lf 3424633) (lf 828753600967917590) (lf 1812111379)) (node (lf 3557187619) (lf 981870486713958428) (lf 3557187619) (lf 3557187619)) (node (lf 1008921229322191048) (lf 119852807929908) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1076488969238724782) (lf 1035951066443415638) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 18143888187405) (lf 12214255627) (lf 8560027928508030550048) (lf 18143888187405)) (node (lf 102816283967642) (lf 1116987273641295912) (lf 102816283967642) (lf 102816283967642)) (node (lf 12765696389844703002650) (lf 1008906378532274230) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 14093884496544902398014) (lf 720657312494387220) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 3422855203) (lf 1008892084880637976) (lf 855785095679164458) (lf 3422855203)) (node (lf 55530505150531) (lf 1117012562409111592) (lf 55530505150531) (lf 55530505150531)) (node (lf 7181459523) (lf 128655343566906) (lf 7181459523) (lf 7181459523)) (node (lf 3227941) (lf 6272631652368769122316) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138821) (lf 3178801) (lf 999900281742016524) (lf 1138821)) (node (lf 55528894308389) (lf 1008900880973791256) (lf 999903583229689918) (lf 55528894308389)) (node (lf 125908377182341) (lf 954857684640104492) (lf 125908377182341) (lf 125908377182341)) (node (lf 107598678076773038304034852) (lf 1053947873035206720) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 7527046286980976582794) (lf 3391835) (lf 936849887495585812) (lf 7527046286980976582794)) (node (lf 97318390243469) (lf 704536) (lf 97318390243469) (lf 97318390243469)) (node (lf 12249124496039062568972) (lf 9371999926323713490988) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 61030211084363) (lf 8634103159368411021388) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 83418980732527781374738436) (lf 105557411430411) (lf 7305766419586253045782) (lf 83418980732527781374738436)) (node (lf 11437512784544503578662) (lf 8633941003393546321948) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 5704933397) (lf 1144039658134208564) (lf 5704933397) (lf 5704933397)) (node (lf 1859795) (lf 8486511200076538052698) (lf 1859795) (lf 1859795))) (node (node (lf 6375596059) (lf 13691347020) (lf 7231871364596804927524) (lf 6375596059)) (node (lf 140200686117047) (lf 12214255656) (lf 140200686117047) (lf 140200686117047)) (node (lf 1745101) (lf 125356540198966) (lf 1745101) (lf 1745101)) (node (lf 3449251) (lf 6493920523659648335884) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630683653) (lf 3440955) (lf 5903633724897170210836) (lf 4630683653)) (node (lf 88858040197222780681601030) (lf 837769590141796376) (lf 8191291221909447508030) (lf 88858040197222780681601030)) (node (lf 126457260597442) (lf 102266124582956) (lf 126457260597442) (lf 126457260597442)) (node (lf 61029808136231) (lf 136352327729216) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1433745) (lf 3457381) (lf 8560226080294565445652) (lf 1433745)) (node (lf 7449600047) (lf 15435874328) (lf 7449600047) (lf 7449600047)) (node (lf 6375989323) (lf 1053944574500094004) (lf 6375989323) (lf 6375989323)) (node (lf 130857655943338) (lf 14227783764) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 100066162565266) (lf 10469212171) (lf 6272613645666841002010) (lf 100066162565266)) (node (lf 135801968320663) (lf 9371900838335818137628) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426780905495) (lf 7527136373262611120182) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986798679) (lf 125359358771296) (lf 7986798679) (lf 7986798679))) (node (node (lf 35736342749209) (lf 1053962166686400523) (lf 7674728330355460833316) (lf 35736342749209)) (node (lf 1581121) (lf 1144019866924613672) (lf 1581121) (lf 1581121)) (node (lf 123710025195727) (lf 105565599039546) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195157) (lf 7010438364923710062604) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1179780) (lf 3227973) (lf 7305604288900155785236) (lf 1179780)) (node (lf 1333122667058085924) (lf 918839882200645656) (lf 8781695136252470034526) (lf 1333122667058085924)) (node (lf 13490512069) (lf 954857684774584364) (lf 13490512069) (lf 13490512069)) (node (lf 135805726941383) (lf 13422477384) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1187981) (lf 3244399) (lf 828750302432985110) (lf 1187981)) (node (lf 11215908654132681342992) (lf 1116978477548240924) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1712209) (lf 1053954470104891444) (lf 1712209) (lf 1712209)) (node (lf 13503584176538449985582) (lf 9150639019429028773972) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 120409073885339) (lf 105557411659787) (lf 7674611231267590848538) (lf 120409073885339)) (node (lf 32439015923739) (lf 128653330300956) (lf 32439015923739) (lf 32439015923739)) (node (lf 8120868889) (lf 8633995060882726027318) (lf 8120868889) (lf 8120868889)) (node (lf 136905708339384) (lf 139653278580836) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 106113677893777) (lf 15704342539) (lf 1044936279760633894) (lf 106113677893777)) (node (lf 5033746499) (lf 119852807929896) (lf 5033746499) (lf 5033746499)) (node (lf 53332689952801) (lf 1035930175722405946) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375389) (lf 8559982881516640485388) (lf 3375389) (lf 3375389)))) (node (node (node (lf 42334217805837) (lf 3178833) (lf 6272631656766815633428) (lf 42334217805837)) (node (lf 6862972516324592599178) (lf 1053954470104891416) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 129206375243971) (lf 8265123224305089069100) (lf 129206375243971) (lf 129206375243971)) (node (lf 66527500738633) (lf 8634031101774372962380) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10403094675) (lf 3187075) (lf 6494019608349008805910) (lf 10403094675)) (node (lf 12282388643) (lf 10469408796) (lf 12282388643) (lf 12282388643)) (node (lf 1008921229322158224) (lf 128649974693940) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 958563) (lf 1144037459110920278) (lf 958563) (lf 958563))) (node (node (lf 1279039888305586188) (lf 102260353220619) (lf 828755800662294560) (lf 1279039888305586188)) (node (lf 69823350956091) (lf 112155286732840) (lf 69823350956091) (lf 69823350956091)) (node (lf 14967070923) (lf 12214517814) (lf 14967070923) (lf 14967070923)) (node (lf 140204310257855) (lf 909811795379175450) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 11208532131) (lf 10469212184) (lf 1044936280029069354) (lf 11208532131)) (node (lf 55531042086981) (lf 15033172008) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369789635) (lf 9372062984415078187066) (lf 15369789635) (lf 15369789635)) (node (lf 3260711) (lf 7453223273088327909388) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 90117) (lf 3424553) (lf 8191102043237306908684) (lf 90117)) (node (lf 12013854883) (lf 112155286634520) (lf 936849889374634032) (lf 12013854883)) (node (lf 97926681115943859833552900) (lf 1144039658134208552) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15772442819) (lf 7822338327135587500096) (lf 15772442819) (lf 15772442819))) (node (node (lf 81000834017453136196747268) (lf 3342673) (lf 7674584206371291693076) (lf 81000834017453136196747268)) (node (lf 1417261) (lf 1026937269984591896) (lf 1417261) (lf 1417261)) (node (lf 8634004080183119200394) (lf 8634085127377715462188) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 108807751456828358694338600) (lf 1035940071327055948) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 14161207443) (lf 3441021) (lf 7305703369191469744150) (lf 14161207443)) (node (lf 29140480991253) (lf 7822239228152575868956) (lf 29140480991253) (lf 29140480991253)) (node (lf 5704933395) (lf 1026940568519524404) (lf 5704933395) (lf 5704933395)) (node (lf 974899) (lf 1053968763756265558) (lf 974899) (lf 974899))) (node (node (lf 10537361557) (lf 105558888153099) (lf 936849888300892192) (lf 10537361557)) (node (lf 69823216705591) (lf 125351036878888) (lf 69823216705591) (lf 69823216705591)) (node (lf 122610245066907) (lf 119858981978166) (lf 122610245066907) (lf 122610245066907)) (node (lf 140203706269886) (lf 101166210785318) (lf 140203706269886) (lf 140203706269886)))) (node (node (node (lf 1335435) (lf 3375413) (lf 7453376395475658784780) (lf 1335435)) (node (lf 88255274378863047984037892) (lf 112155286732824) (lf 936857586492899398) (lf 88255274378863047984037892)) (node (lf 56630687899719) (lf 1116987273641361452) (lf 56630687899719) (lf 56630687899719)) (node (lf 127558718603428) (lf 119859653066816) (lf 127558718603428) (lf 127558718603428))) (node (node (lf 385041) (lf 3162463) (lf 7453367392674450538516) (lf 385041)) (node (lf 96768634421388) (lf 14630469656) (lf 96768634421388) (lf 96768634421388)) (node (lf 112713566560397) (lf 954863182198259764) (lf 112713566560397) (lf 112713566560397)) (node (lf 109412288176133265261609034) (lf 128656551526476) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 116558702747794) (lf 139646432641035) (lf 7453367393773962166294) (lf 116558702747794)) (node (lf 105015777091751) (lf 8265060165114212745244) (lf 105015777091751) (lf 105015777091751)) (node (lf 117112082825364) (lf 1144042956669141044) (lf 117112082825364) (lf 117112082825364)) (node (lf 958565) (lf 125358956118106) (lf 958565) (lf 958565))) (node (node (lf 10805829783) (lf 1053958868151468043) (lf 828759099465662500) (lf 10805829783)) (node (lf 140200551866551) (lf 102260353220648) (lf 140200551866551) (lf 140200551866551)) (node (lf 53332690034775) (lf 128655075131446) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244301) (lf 7453151215494289850380) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1613957) (lf 3277119) (lf 7453160227091591118868) (lf 1613957)) (node (lf 127005875298467) (lf 1026920777309929496) (lf 8560226107782356140102) (lf 127005875298467)) (node (lf 4899528773) (lf 105564659515436) (lf 4899528773) (lf 4899528773)) (node (lf 131407277777123) (lf 8412634141893413404744) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1433759) (lf 3457383) (lf 5903651740395191353366) (lf 1433759)) (node (lf 11745452199) (lf 774704900767809564) (lf 11745452199) (lf 11745452199)) (node (lf 14027448523) (lf 1053947873035026484) (lf 14027448523) (lf 14027448523)) (node (lf 7315693645) (lf 8486484175180238897236) (lf 7315693645) (lf 7315693645))) (node (node (lf 18143619768341) (lf 5771689995) (lf 7305631313796454940698) (lf 18143619768341)) (node (lf 9076653869361651826838) (lf 1053928081825906716) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510272585) (lf 9150449851752004452406) (lf 6510272585) (lf 6510272585)) (node (lf 16712130743) (lf 9371981940512506298464) (lf 16712130743) (lf 16712130743))) (node (node (lf 53328528777233) (lf 15033171979) (lf 8560226089090658467876) (lf 53328528777233)) (node (lf 106115691389105) (lf 1026932871938015272) (lf 106115691389105) (lf 106115691389105)) (node (lf 140202699612367) (lf 8043699252721969889338) (lf 140202699612367) (lf 140202699612367)) (node (lf 3211543) (lf 8781325796003048243212) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13422952580) (lf 3227975) (lf 6125039689778361270292) (lf 13422952580)) (node (lf 90067113590792198824411146) (lf 1116998268757737496) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027399365) (lf 8634031084182186917932) (lf 14027399365) (lf 14027399365)) (node (lf 9076870068535266394278) (lf 9150593976835685220424) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1450129) (lf 3482023) (lf 8191075027137100775446) (lf 1450129)) (node (lf 105564995961004) (lf 8264916049926136627228) (lf 105564995961004) (lf 105564995961004)) (node (lf 12396644407632502259728) (lf 1008922871206674484) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 131407411994799) (lf 1008926169741606998) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 8043492070650799079562) (lf 125351036878859) (lf 8191264180520473935898) (lf 8043492070650799079562)) (node (lf 105015911276715) (lf 918828887084204072) (lf 105015911276715) (lf 105015911276715)) (node (lf 12691792315561036808216) (lf 8265096208204882935862) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 1007675) (lf 139653681234026) (lf 1007675) (lf 1007675))) (node (node (lf 1008911880453079196) (lf 774704900767711256) (lf 8191291208715307974694) (lf 1008911880453079196)) (node (lf 13624729795) (lf 704552) (lf 13624729795) (lf 13624729795)) (node (lf 123710025113761) (lf 8634058113476532584506) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522845) (lf 6493974566855176880140) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 155659) (lf 3244331) (lf 7453250294686092181516) (lf 155659)) (node (lf 8338730055520019054755) (lf 327704) (lf 7674737344151785357360) (lf 8338730055520019054755)) (node (lf 125907840311491) (lf 1144042956669141032) (lf 125907840311491) (lf 125907840311491)) (node (lf 55531981545509) (lf 112163071557696) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 95118293049477) (lf 3490133) (lf 7231871355800711905300) (lf 95118293049477)) (node (lf 26941055082509) (lf 1117009263874179096) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679437) (lf 8634103141776224976940) (lf 1679437) (lf 1679437)) (node (lf 136904835915977) (lf 1144026463994560588) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1220629) (lf 3359103) (lf 8560081966206000955414) (lf 1220629)) (node (lf 1387172460461588500) (lf 9150404801462079504412) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14698586323) (lf 1144034160575987764) (lf 14698586323) (lf 14698586323)) (node (lf 811091) (lf 15704342614) (lf 811091) (lf 811091))) (node (node (lf 1302559) (lf 1144019866924613643) (lf 8191210140623480274976) (lf 1302559)) (node (lf 96114251522628260181950494) (lf 837769590141796392) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1843419) (lf 8486511180285328752694) (lf 1843419) (lf 1843419)) (node (lf 3195139) (lf 1071978764957499486) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597603) (lf 3506485) (lf 8781541968785162420236) (lf 1597603)) (node (lf 125355869642914) (lf 123151745187864) (lf 1044946176573243466) (lf 125355869642914)) (node (lf 98531217821735768226848774) (lf 7822239236948668891180) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1892455) (lf 8486529200181396406336) (lf 1892455) (lf 1892455))) (node (node (lf 385031) (lf 3318163) (lf 8191246162823429537812) (lf 385031)) (node (lf 4228259887) (lf 15033171992) (lf 4228259887) (lf 4228259887)) (node (lf 936861435992506508) (lf 12214255668) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 109412288176132714901618730) (lf 139651667968076) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 1237015) (lf 864776894657298443) (lf 7674755344256643710998) (lf 1237015)) (node (lf 135802102669479) (lf 954848888681562140) (lf 135802102669479) (lf 135802102669479)) (node (lf 6376054807) (lf 837769592020877366) (lf 6376054807) (lf 6376054807)) (node (lf 8523817079) (lf 9371981937213971415130) (lf 8523817079) (lf 8523817079))) (node (node (lf 12819095707) (lf 123151745466379) (lf 855785095276511268) (lf 12819095707)) (node (lf 140200551833759) (lf 1116994970222805032) (lf 140200551833759) (lf 140200551833759)) (node (lf 69825498701855) (lf 139650191573046) (lf 69825498701855) (lf 69825498701855)) (node (lf 3162383) (lf 8781316788803793485836) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11074183301) (lf 3408193) (lf 8781325800401094754324) (lf 11074183301)) (node (lf 126456052433063) (lf 1144014369366392856) (lf 8781695123058330501190) (lf 126456052433063)) (node (lf 7047028807) (lf 8043699245025388494892) (lf 7047028807) (lf 7047028807)) (node (lf 131407277777095) (lf 8486457146985404858440) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1187857) (lf 3342697) (lf 7453178242589612261398) (lf 1187857)) (node (lf 16040452263) (lf 918820090991149084) (lf 16040452263) (lf 16040452263)) (node (lf 13893198023) (lf 109956934729780) (lf 13893198023) (lf 13893198023)) (node (lf 69826438324327) (lf 123159530176596) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1269787) (lf 94561490010123) (lf 828753601236353050) (lf 1269787)) (node (lf 136352328261814) (lf 9371927859933582409756) (lf 136352328261814) (lf 136352328261814)) (node (lf 5839069209) (lf 109963377180726) (lf 5839069209) (lf 5839069209)) (node (lf 1144050661371723958) (lf 139653010145376) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 53330676293649) (lf 1144037459110920203) (lf 7674638259462424887334) (lf 53330676293649)) (node (lf 106115624272048) (lf 981901273039798312) (lf 106115624272048) (lf 106115624272048)) (node (lf 1144037465621479582) (lf 954865381355978810) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3326231) (lf 828747003226963980) (lf 3326231) (lf 3326231)))) (node (node (node (lf 352267) (lf 3162443) (lf 7010483405318030360596) (lf 352267)) (node (lf 129204361732267) (lf 1008916274136809496) (lf 129204361732267) (lf 129204361732267)) (node (lf 1663051) (lf 1008900880974135340) (lf 1663051) (lf 1663051)) (node (lf 9076870067985174806694) (lf 136352864600136) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14027202705) (lf 3252619) (lf 7305649325995941199894) (lf 14027202705)) (node (lf 1466419) (lf 918820090991247388) (lf 1466419) (lf 1466419)) (node (lf 123709085556937) (lf 14227767348) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203773452463) (lf 14630469718) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 18143888236565) (lf 100061329932299) (lf 7305649331493499338784) (lf 18143888236565)) (node (lf 104466155454634) (lf 1026915279751708712) (lf 104466155454634) (lf 104466155454634)) (node (lf 52232909840411) (lf 9150539923744552026166) (lf 52232909840411) (lf 52232909840411)) (node (lf 69826438225983) (lf 666609718919331852) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1335331) (lf 918820090991050776) (lf 8781650069469870669862) (lf 1335331)) (node (lf 15235375299) (lf 1035947767908483112) (lf 15235375299) (lf 15235375299)) (node (lf 6913040483) (lf 9371972912422530613306) (lf 6913040483) (lf 6913040483)) (node (lf 3277089) (lf 7305631306099873546252) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 548883) (lf 3440941) (lf 7305703363693911605260) (lf 548883)) (node (lf 55528894275619) (lf 918828887084204056) (lf 8560226095687728234544) (lf 55528894275619)) (node (lf 125907571875973) (lf 819749693805723692) (lf 125907571875973) (lf 125907571875973)) (node (lf 107598678076773038304280612) (lf 116561118134336) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 6346382602072256233604) (lf 3277145) (lf 7305703368091958116372) (lf 6346382602072256233604)) (node (lf 97318390292645) (lf 125351037157400) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388872717) (lf 126455380754476) (lf 44535388872717) (lf 44535388872717)) (node (lf 136355080093896) (lf 123158993305676) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 46732801155093) (lf 3506559) (lf 999900282413105174) (lf 46732801155093)) (node (lf 34638307581975) (lf 102265050841116) (lf 34638307581975) (lf 34638307581975)) (node (lf 981901281160872082) (lf 1144037459110920244) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2023651) (lf 17046683734) (lf 2023651) (lf 2023651))) (node (node (lf 6375612447) (lf 981896874993221643) (lf 8781541979780278698016) (lf 6375612447)) (node (lf 140200686117051) (lf 1026920777309929512) (lf 140200686117051) (lf 140200686117051)) (node (lf 1843413) (lf 9371954895824997842998) (lf 1843413) (lf 1843413)) (node (lf 3318163) (lf 6051198665889813790732) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483134469) (lf 3522871) (lf 8560226075896518934540) (lf 2483134469)) (node (lf 1368103) (lf 426008) (lf 1071984267011932264) (lf 1368103)) (node (lf 127007486189767) (lf 100067101294636) (lf 127007486189767) (lf 127007486189767)) (node (lf 61029808365607) (lf 9371981922920320254016) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 81605370723245044590002182) (lf 3375461) (lf 8560199058696801173524) (lf 81605370723245044590002182)) (node (lf 7449468971) (lf 1053967664244621336) (lf 7449468971) (lf 7449468971)) (node (lf 6376005711) (lf 954865381221548084) (lf 6376005711) (lf 6376005711)) (node (lf 129207851638955) (lf 1026937269984608340) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 84023517546404981246148614) (lf 981870486713761803) (lf 8781695096670051434518) (lf 84023517546404981246148614)) (node (lf 105015642742935) (lf 8486457122796149047324) (lf 105015642742935) (lf 105015642742935)) (node (lf 47834326425623) (lf 102266795671606) (lf 47834326425623) (lf 47834326425623)) (node (lf 8523800679) (lf 136354072559706) (lf 8523800679) (lf 8523800679))) (node (node (lf 14966841503) (lf 139646433148939) (lf 1044936279626416164) (lf 14966841503)) (node (lf 9371810785588751483038) (lf 1026926274868150312) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 105785658228184424664121374) (lf 864793388808405050) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3293455) (lf 6272568601973985820684) (lf 3293455) (lf 3293455)))) (node (node (node (lf 319495) (lf 3547567) (lf 828747003763834900) (lf 319495)) (node (lf 57727649128487) (lf 12482723864) (lf 8560289163674697580624) (lf 57727649128487)) (node (lf 7047094345) (lf 112161729380396) (lf 7047094345) (lf 7047094345)) (node (lf 131407143526599) (lf 1008916274136924232) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 3288604689) (lf 3457387) (lf 6125039690877872898070) (lf 3288604689)) (node (lf 35737416605737) (lf 1026906483658653724) (lf 35737416605737) (lf 35737416605737)) (node (lf 16040714439) (lf 112155958018100) (lf 16040714439) (lf 16040714439)) (node (lf 69826438291535) (lf 126458065109076) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 85232590957989897410068490) (lf 1008900880973791243) (lf 7231889373497756303386) (lf 85232590957989897410068490)) (node (lf 16644571321) (lf 9371954881531346681884) (lf 16644571321) (lf 16644571321)) (node (lf 6510256153) (lf 8265060179407863906358) (lf 6510256153) (lf 6510256153)) (node (lf 16712122600) (lf 128658162139236) (lf 16712122600) (lf 16712122600))) (node (node (lf 87046201075363972919787536) (lf 15301959780) (lf 909828290939273254) (lf 87046201075363972919787536)) (node (lf 1597507) (lf 14227767336) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 8634031091878768312378) (lf 1843297) (lf 1843297)) (node (lf 3277083) (lf 7453178237092054122508) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1400971) (lf 3342667) (lf 7674566191972782178324) (lf 1400971)) (node (lf 102816082649251) (lf 112155958018072) (lf 102816082649251) (lf 102816082649251)) (node (lf 99740291233317385855918090) (lf 11543429164) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 66527500755017) (lf 8265096220299510841420) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 5570207763) (lf 3449251) (lf 7231871356900223533078) (lf 5570207763)) (node (lf 3557187603) (lf 1008892084880834588) (lf 3557187603) (lf 3557187603)) (node (lf 8265082710607389065360) (lf 123151745466420) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1144045712696787118) (lf 1053965465221333078) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1279039888305635348) (lf 12214951990) (lf 6494001599448057430048) (lf 1279039888305635348)) (node (lf 855786745484361882) (lf 1144008871808172072) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12765696389844702937114) (lf 1026920777310191670) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 14093884496544365527102) (lf 792714906532446228) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 2886000675) (lf 1026906483658555416) (lf 909828291207708714) (lf 2886000675)) (node (lf 55531042021443) (lf 1144034160575987752) (lf 55531042021443) (lf 55531042021443)) (node (lf 7181459491) (lf 9371999934020294885434) (lf 7181459491) (lf 7181459491)) (node (lf 3162407) (lf 6493992581253686394892) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204357) (lf 3211569) (lf 7305766414088694906892) (lf 1204357)) (node (lf 29140078338053) (lf 1035922479140667416) (lf 1044939579503476798) (lf 29140078338053)) (node (lf 7822338331541218279556) (lf 94563771777068) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 128108474425509) (lf 12885606464) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 7527046286980775231620) (lf 3440987) (lf 999900282278887444) (lf 7527046286980775231620)) (node (lf 96768634470564) (lf 136347495612440) (lf 96768634470564) (lf 96768634470564)) (node (lf 114912724082885) (lf 136350985551916) (lf 114912724082885) (lf 114912724082885)) (node (lf 59930564976683) (lf 125358016593996) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 83418980840614172431630340) (lf 119852807421963) (lf 7453340372176197894166) (lf 83418980840614172431630340)) (node (lf 11437512784544503578646) (lf 105563585773596) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5704818709) (lf 15435874356) (lf 5704818709) (lf 5704818709)) (node (lf 1859763) (lf 8634085152666482901082) (lf 1859763) (lf 1859763))) (node (node (lf 4228112407) (lf 1144026463994478603) (lf 7674593222366639472676) (lf 4228112407)) (node (lf 140200686117039) (lf 1116992771199516712) (lf 140200686117039) (lf 140200686117039)) (node (lf 1745053) (lf 9371972910223507357750) (lf 1745053) (lf 1745053)) (node (lf 3547567) (lf 828743704692031500) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 3506491) (lf 6051207677487115059220) (lf 4630814725)) (node (lf 88859811084653856798556166) (lf 864791188308672536) (lf 7674737355146901635140) (lf 88859811084653856798556166)) (node (lf 126457663258823) (lf 9371783753541599313964) (lf 126457663258823) (lf 126457663258823)) (node (lf 65427854647335) (lf 139650862661696) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1695889) (lf 3506533) (lf 8781587009179482718228) (lf 1695889)) (node (lf 11879702699) (lf 1144040757645852696) (lf 11879702699) (lf 11879702699)) (node (lf 7449731147) (lf 12482723892) (lf 7449731147) (lf 7449731147)) (node (lf 129207784521898) (lf 1117009263874195540) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 10604437650) (lf 1144000075715018763) (lf 6493974574551758274586) (lf 10604437650)) (node (lf 7010591510958326464662) (lf 981870486714236956) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510272597) (lf 864791189785149494) (lf 6510272597) (lf 6510272597)) (node (lf 7986798647) (lf 9371972933313251541088) (lf 7986798647) (lf 7986798647))) (node (node (lf 18143888220177) (lf 14630469643) (lf 8191237164420267802660) (lf 18143888220177)) (node (lf 35738356162593) (lf 13422362664) (lf 35738356162593) (lf 35738356162593)) (node (lf 140202833862875) (lf 8486403096093294919738) (lf 140202833862875) (lf 140202833862875)) (node (lf 3227925) (lf 7231799293808627335180) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13422952580) (lf 3260741) (lf 7674539170375017906196) (lf 13422952580)) (node (lf 1333122667527872548) (lf 954868679756480536) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 128107132035271) (lf 8043735273822407524396) (lf 128107132035271) (lf 128107132035271)) (node (lf 135805726941351) (lf 1117002666804428872) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 10805715085) (lf 3260783) (lf 7010483406417541988374) (lf 10805715085)) (node (lf 11215908654132681310224) (lf 774704901304713244) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 53331750395977) (lf 13690830900) (lf 53331750395977) (lf 53331750395977)) (node (lf 13503584176538181550126) (lf 9371999948313946046548) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 102815008776339) (lf 112155286732811) (lf 8191120065332397817882) (lf 102815008776339)) (node (lf 11585104751532957909034) (lf 136349911810076) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 8120967241) (lf 112162400469046) (lf 8120967241) (lf 8120967241)) (node (lf 16712007864) (lf 128658296356966) (lf 16712007864) (lf 16712007864))) (node (node (lf 123708011454621) (lf 1144042956669141003) (lf 1071957877524906022) (lf 123708011454621)) (node (lf 13356277955) (lf 123151745466408) (lf 13356277955) (lf 13356277955)) (node (lf 6510223393) (lf 12482953274) (lf 6510223393) (lf 6510223393)) (node (lf 3391773) (lf 8781343810401557757964) (lf 3391773) (lf 3391773)))) (node (node (node (lf 80999653353768227677749252) (lf 3211601) (lf 6493992585651732906004) (lf 80999653353768227677749252)) (node (lf 8633859947400709554314) (lf 13690830872) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129207314784459) (lf 119858310889516) (lf 129207314784459) (lf 129207314784459)) (node (lf 66527500738601) (lf 116561923440716) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 12013707411) (lf 3219847) (lf 7453250300183650320406) (lf 12013707411)) (node (lf 12282388627) (lf 1116978477548339228) (lf 12282388627) (lf 12282388627)) (node (lf 1008921229187940496) (lf 704564) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 958547) (lf 1035953265466703958) (lf 958547) (lf 958547))) (node (node (lf 88521223397525) (lf 981886979388424203) (lf 7231916398394055458848) (lf 88521223397525)) (node (lf 35738356211759) (lf 116553870114856) (lf 35738356211759) (lf 35738356211759)) (node (lf 14967070875) (lf 1116992771199778870) (lf 14967070875) (lf 14967070875)) (node (lf 140203773386943) (lf 792721503602212896) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 11476967587) (lf 1116978477548142616) (lf 8560181056392919564330) (lf 11476967587)) (node (lf 55531042021381) (lf 1117015860944044072) (lf 55531042021381) (lf 55531042021381)) (node (lf 15369789603) (lf 7822320312737077985344) (lf 15369789603) (lf 15369789603)) (node (lf 3309863) (lf 7674584201973245181964) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 548869) (lf 3457321) (lf 828755799320117260) (lf 548869)) (node (lf 15235080355) (lf 116553870016536) (lf 1044936280431722544) (lf 15235080355)) (node (lf 97926681115943860034904068) (lf 15435874344) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15772442787) (lf 918839882871832640) (lf 15772442787) (lf 15772442787))) (node (node (lf 95117487743109) (lf 3391829) (lf 8191093040436098662420) (lf 95117487743109)) (node (lf 26941055131685) (lf 1035944469373550616) (lf 26941055131685) (lf 26941055131685)) (node (lf 8634058124478226456714) (lf 123156845821996) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 13282196222757367775272) (lf 1053954470104973388) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 12013756563) (lf 3473789) (lf 7453277321781414592534) (lf 12013756563)) (node (lf 1387172460461703204) (lf 819740899860201500) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6107619411) (lf 1053962166686400564) (lf 6107619411) (lf 6107619411)) (node (lf 1007715) (lf 15435874390) (lf 1007715) (lf 1007715))) (node (node (lf 10537361549) (lf 981890277923356683) (lf 999900283084193824) (lf 10537361549)) (node (lf 96111964126363120197550110) (lf 426024) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122610245001371) (lf 9150566945342316298294) (lf 122610245001371) (lf 122610245001371)) (node (lf 1148553160883421374) (lf 101166210834470) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1597579) (lf 3391797) (lf 7674737324360576057356) (lf 1597579)) (node (lf 125905692565667) (lf 116553870114840) (lf 999907981276201030) (lf 125905692565667)) (node (lf 98530627489893313900199942) (lf 1144008871808237612) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1044961022799544484) (lf 9371927879724791709760) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 647185) (lf 3211615) (lf 7674728321559367811092) (lf 647185)) (node (lf 1433647) (lf 1144034160575987736) (lf 1433647) (lf 1433647)) (node (lf 13758980237) (lf 100061329932340) (lf 13758980237) (lf 13758980237)) (node (lf 109412288176133265261609002) (lf 9150639015030982262860) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 116558232961156) (lf 85765396856843) (lf 7674728322658879438870) (lf 116558232961156)) (node (lf 105015777091735) (lf 8412634117704157593628) (lf 105015777091735) (lf 105015777091735)) (node (lf 5839151175) (lf 16643981364) (lf 5839151175) (lf 5839151175)) (node (lf 958549) (lf 9371972930014716657754) (lf 958549) (lf 958549))) (node (node (lf 12819112095) (lf 14227767307) (lf 7231916400593078714404) (lf 12819112095)) (node (lf 140200551866543) (lf 981886979388424232) (lf 140200551866543) (lf 140200551866543)) (node (lf 69825498701915) (lf 9150639002936354357302) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260685) (lf 7674512144379207122956) (lf 3260685) (lf 3260685)))) (node (node (node (lf 10000375941) (lf 3309887) (lf 7674521155976508391444) (lf 10000375941)) (node (lf 100067236438178) (lf 1053942375476805656) (lf 8781587036667273412678) (lf 100067236438178)) (node (lf 57729259987013) (lf 109962706092076) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108608643271) (lf 112163608428616) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1695903) (lf 3539303) (lf 6493947550754970746902) (lf 1695903)) (node (lf 12819226795) (lf 85765396955164) (lf 12819226795) (lf 12819226795)) (node (lf 14027448519) (lf 12885426228) (lf 14027448519) (lf 14027448519)) (node (lf 7315693613) (lf 8634058127770183745620) (lf 7315693613) (lf 7315693613))) (node (node (lf 1677910037) (lf 123151745089547) (lf 7453205266386399789082) (lf 1677910037)) (node (lf 9076653868811560468630) (lf 10469687324) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120967255) (lf 900819986804178998) (lf 8120967255) (lf 8120967255)) (node (lf 17114783975) (lf 128657893703776) (lf 17114783975) (lf 17114783975))) (node (node (lf 53330676293661) (lf 1117015860944044039) (lf 8781695104366632828964) (lf 53330676293661)) (node (lf 106115691389089) (lf 13690830888) (lf 106115691389089) (lf 106115691389089)) (node (lf 140202699612319) (lf 8265060181606887161914) (lf 140202699612319) (lf 140202699612319)) (node (lf 3227927) (lf 6051225687487578062860) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1138699) (lf 3260743) (lf 6272613642368306118676) (lf 1138699)) (node (lf 90068884478223274941366282) (lf 1144019866924613656) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15638012101) (lf 116559775957036) (lf 15638012101) (lf 15638012101)) (node (lf 8781695141208057757862) (lf 125357748158536) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1712273) (lf 3359091) (lf 6272631657866327261206) (lf 1712273)) (node (lf 97318457409680) (lf 8412490002516081475612) (lf 97318457409680) (lf 97318457409680)) (node (lf 12396644407632368042000) (lf 1026937269984591924) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 140203773485263) (lf 1026940568519524438) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 8043618172539944263818) (lf 425995) (lf 6125057710773940551712) (lf 8043618172539944263818)) (node (lf 105015911276699) (lf 954857684640038952) (lf 105015911276699) (lf 105015911276699)) (node (lf 12691900401952093700120) (lf 8412670160794827784246) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 1007725) (lf 9372063010803357253738) (lf 1007725) (lf 1007725))) (node (node (lf 8265006124671624773776) (lf 85765396856856) (lf 8560226090190170095654) (lf 8265006124671624773776)) (node (lf 14161600707) (lf 136347495612456) (lf 14161600707) (lf 14161600707)) (node (lf 15101206689) (lf 9371927876426256826426) (lf 15101206689) (lf 15101206689)) (node (lf 3178785) (lf 828750301761896460) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 286731) (lf 3260715) (lf 7674611223571009454092) (lf 286731)) (node (lf 1351717) (lf 136347495235608) (lf 8560181059691454447664) (lf 1351717)) (node (lf 125908377182403) (lf 16643981352) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731139018789) (lf 9371864829330008408128) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 112710479093893) (lf 3178841) (lf 7674593213570546450452) (lf 112710479093893)) (node (lf 11068262641749675245580) (lf 1144030862041055256) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 44535388921925) (lf 125355869110316) (lf 44535388921925) (lf 44535388921925)) (node (lf 136904835899593) (lf 8634058123372137234508) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 29139004465171) (lf 3383707) (lf 855785094336987158) (lf 29139004465171)) (node (lf 1499191) (lf 9371765730346996776988) (lf 1499191) (lf 1499191)) (node (lf 14295916739) (lf 1026943867054456884) (lf 14295916739) (lf 14295916739)) (node (lf 811059) (lf 1117021358502264918) (lf 811059) (lf 811059))) (node (node (lf 2214846491) (lf 918844280247222279) (lf 7453376406470775062560) (lf 2214846491)) (node (lf 106115691405495) (lf 864791188308672552) (lf 106115691405495) (lf 106115691405495)) (node (lf 1794261) (lf 8634085132875273601078) (lf 1794261) (lf 1794261)) (node (lf 3227907) (lf 5534689831825006821388) (lf 3227907) (lf 3227907)))) (node (node (node (lf 873787397950750852) (lf 3522869) (lf 7674755338759085572108) (lf 873787397950750852)) (node (lf 1026915284114751620) (lf 125351036878872) (lf 999913478834339920) (lf 1026915284114751620)) (node (lf 98531217821735768159698950) (lf 819749695953223724) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61029942616135) (lf 125357211287616) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 385055) (lf 3342687) (lf 8560181044298291658772) (lf 385055)) (node (lf 7449485359) (lf 1117015860944044056) (lf 7449485359) (lf 7449485359)) (node (lf 1695823) (lf 1116992771199516724) (lf 1695823) (lf 1695823)) (node (lf 131407411962059) (lf 9372062994310682837068) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 47832447000599) (lf 918820090991050763) (lf 8560199059796312801302) (lf 47832447000599)) (node (lf 135802102669463) (lf 8043735265026314502172) (lf 135802102669463) (lf 135802102669463)) (node (lf 5839052823) (lf 8264979114614571089974) (lf 5839052823) (lf 5839052823)) (node (lf 8121147495) (lf 128657491050586) (lf 8121147495) (lf 8121147495))) (node (node (lf 14966579355) (lf 128649974693899) (lf 891813892295540772) (lf 14966579355)) (node (lf 7084410014100092207262) (lf 1144016568389681192) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 69825364451415) (lf 9372062982216054931510) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211535) (lf 5903633720499123699724) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13221666949) (lf 3440961) (lf 5903651739295679725588) (lf 13221666949)) (node (lf 1035927981531652258) (lf 864793387331960856) (lf 8560226109981379395658) (lf 1035927981531652258)) (node (lf 5436416069) (lf 8265060173910305767468) (lf 5436416069) (lf 5436416069)) (node (lf 131407277777063) (lf 116561655005256) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 2214731789) (lf 3359083) (lf 7674539171474529533974) (lf 2214731789)) (node (lf 16040583343) (lf 954848888546983964) (lf 16040583343) (lf 16040583343)) (node (lf 14966972619) (lf 1008916274136809524) (lf 14966972619) (lf 14966972619)) (node (lf 61030076833839) (lf 9150593983432754987092) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 50031738724379) (lf 819749693805658123) (lf 7453232287984164061210) (lf 50031738724379)) (node (lf 136352328261814) (lf 8412724189696705167388) (lf 136352328261814) (lf 136352328261814)) (node (lf 8120885273) (lf 9371846809433940754486) (lf 8120885273) (lf 8120885273)) (node (lf 2039929) (lf 9372063005305799114848) (lf 2039929) (lf 2039929))) (node (node (lf 87045020344130017658339344) (lf 1053967664244621323) (lf 855785095410728998) (lf 87045020344130017658339344)) (node (lf 106115624272032) (lf 1008922871206674472) (lf 106115624272032) (lf 106115624272032)) (node (lf 9371954918371161129118) (lf 8043735281518988918842) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3162395) (lf 7010456379322219577356) (lf 3162395) (lf 3162395)))) (node (node (node (lf 614411) (lf 3195211) (lf 7231844334202947633172) (lf 614411)) (node (lf 102815948431523) (lf 13422362648) (lf 102815948431523) (lf 102815948431523)) (node (lf 58829979623499) (lf 1026915279752052780) (lf 58829979623499) (lf 58829979623499)) (node (lf 1908841) (lf 139651399532616) (lf 1908841) (lf 1908841))) (node (node (lf 1204243) (lf 3375481) (lf 7674584207470803320854) (lf 1204243)) (node (lf 3691421747) (lf 954848888547082268) (lf 3691421747) (lf 3691421747)) (node (lf 114912724066449) (lf 1117009263874179124) (lf 114912724066449) (lf 114912724066449)) (node (lf 1144045712696983758) (lf 1144034160575987798) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 18143888236557) (lf 981884780365135883) (lf 7453223284083444187168) (lf 18143888236557)) (node (lf 104466155454618) (lf 1035922479140667432) (lf 104466155454618) (lf 104466155454618)) (node (lf 50033349713947) (lf 9371900852629469298742) (lf 50033349713947) (lf 50033349713947)) (node (lf 14093884496544902529118) (lf 747674512212148236) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 2617548835) (lf 954848888546885656) (lf 7231916403891613597738) (lf 2617548835)) (node (lf 8338874188302428700867) (lf 1053962166686400552) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7181475939) (lf 126456320278586) (lf 7181475939) (lf 7181475939)) (node (lf 3326241) (lf 7453205258689818394636) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 548899) (lf 3457325) (lf 7453277316283856453644) (lf 548899)) (node (lf 29140078370853) (lf 954857684640038936) (lf 891817192172601406) (lf 29140078370853)) (node (lf 125908377247941) (lf 864785690750517292) (lf 125908377247941) (lf 125908377247941)) (node (lf 107598678058756990325784612) (lf 9150539929242110165056) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 7526974222789667537028) (lf 3342681) (lf 7674638249566820237332) (lf 7526974222789667537028)) (node (lf 97318390292621) (lf 126450683002904) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928551661581) (lf 128654404042796) (lf 59928551661581) (lf 59928551661581)) (node (lf 136355080077512) (lf 9150593979034708475980) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 46732801187861) (lf 3539327) (lf 1044936278686892054) (lf 46732801187861)) (node (lf 65425170161703) (lf 9371783744745506291740) (lf 65425170161703) (lf 65425170161703)) (node (lf 1744981) (lf 15301640244) (lf 1744981) (lf 1744981)) (node (lf 2023635) (lf 1144050653250650198) (lf 2023635) (lf 2023635))) (node (node (lf 2080595991) (lf 1008918473160097803) (lf 7674755349754201849888) (lf 2080595991)) (node (lf 106115691372719) (lf 1035927976698888232) (lf 106115691372719) (lf 106115691372719)) (node (lf 1843405) (lf 8486529194683838267446) (lf 1843405) (lf 1843405)) (node (lf 3326211) (lf 6124985642184786214924) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630618117) (lf 3359035) (lf 8781650055176219508748) (lf 4630618117)) (node (lf 56627600613411) (lf 136347495333912) (lf 7674737351848366751806) (lf 56627600613411)) (node (lf 113263121064130) (lf 9150404810258172526636) (lf 113263121064130) (lf 113263121064130)) (node (lf 56631493189671) (lf 128655746220096) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1187979) (lf 3391845) (lf 8781559987581718446100) (lf 1187979)) (node (lf 4228243495) (lf 15301640216) (lf 4228243495) (lf 4228243495)) (node (lf 7449747535) (lf 102260353220660) (lf 7449747535) (lf 7449747535)) (node (lf 130857656139978) (lf 1035944469373567060) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 84023517546408279848181766) (lf 1008892084880637963) (lf 6051252716781923729434) (lf 84023517546408279848181766)) (node (lf 135802505322663) (lf 116558702215196) (lf 135802505322663) (lf 135802505322663)) (node (lf 65427317907527) (lf 9150422830154240180278) (lf 65427317907527) (lf 65427317907527)) (node (lf 8523800663) (lf 139652607492186) (lf 8523800663) (lf 8523800663))) (node (node (lf 1318945) (lf 1008926169741606923) (lf 1071957877390688292) (lf 1318945)) (node (lf 9371810785588483047582) (lf 12885426216) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 105785658228184424395685918) (lf 8412580091001303466042) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3326223) (lf 6493929530858903093260) (lf 3326223) (lf 3326223)))) (node (node (node (lf 581639) (lf 3178821) (lf 7010456383720266088468) (lf 581639)) (node (lf 57727649128485) (lf 1144016568389681176) (lf 8781650092559614853200) (lf 57727649128485)) (node (lf 114912455614661) (lf 9150503889449974857772) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407143526567) (lf 1035937872303800392) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 5436088337) (lf 3506539) (lf 6272613643467817746454) (lf 5436088337)) (node (lf 35737416572945) (lf 1035913683047612444) (lf 35737416572945) (lf 35737416572945)) (node (lf 16040845519) (lf 1008918473160097844) (lf 16040845519) (lf 16040845519)) (node (lf 69826438291503) (lf 9150621005030519259220) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 102815008792731) (lf 11543085063) (lf 7305676349792728727578) (lf 102815008792731)) (node (lf 1531963) (lf 125354795368476) (lf 1531963) (lf 1531963)) (node (lf 8120868937) (lf 8412634131997808754742) (lf 8120868937) (lf 8120868937)) (node (lf 136905708339384) (lf 9371999957110039068772) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 106113677910173) (lf 1144039658134208523) (lf 936849888703545382) (lf 106113677910173)) (node (lf 4765294659) (lf 1117009263874179112) (lf 4765294659) (lf 4765294659)) (node (lf 6510338129) (lf 116560715481146) (lf 6510338129) (lf 6510338129)) (node (lf 3293467) (lf 7674539165976971395084) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1663115) (lf 3457357) (lf 8560009907512451268628) (lf 1663115)) (node (lf 129205167055019) (lf 1008918473160097816) (lf 129205167055019) (lf 129205167055019)) (node (lf 99740291233317385788735498) (lf 1116987273641639980) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66527500754985) (lf 8412670172889455689804) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1812127763) (lf 3473785) (lf 7305658333195195957270) (lf 1812127763)) (node (lf 3959873587) (lf 1026906483658752028) (lf 3959873587) (lf 3959873587)) (node (lf 941365585509941392) (lf 125351037157428) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1144045712428351662) (lf 15033172054) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1279039888305635340) (lf 918836583665713163) (lf 828753601639006240) (lf 1279039888305635340)) (node (lf 1564735) (lf 100059182432296) (lf 1564735) (lf 1564735)) (node (lf 12765696388194831515674) (lf 1035927976699150390) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 140204310388959) (lf 101165002874900) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 3422871587) (lf 1035913683047514136) (lf 936849888971980842) (lf 3422871587)) (node (lf 55530505183301) (lf 1026943867054456872) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504023779) (lf 136351925076026) (lf 15504023779) (lf 15504023779)) (node (lf 3211559) (lf 7231862344203410636812) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1335429) (lf 3244337) (lf 7453340366678639755276) (lf 1335429)) (node (lf 55528894341157) (lf 11543085080) (lf 1071961177267748926) (lf 55528894341157)) (node (lf 8412634141899923931268) (lf 1008900880973856812) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 125909316706469) (lf 1116998268757917760) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 139275) (lf 3473755) (lf 1071957876316946452) (lf 139275)) (node (lf 792728653582860428) (lf 139646433148952) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027432139) (lf 139649520484396) (lf 14027432139) (lf 14027432139)) (node (lf 61030076801099) (lf 9150611993433217990732) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 117108525670533) (lf 123151744958475) (lf 7674701301061115166742) (lf 117108525670533)) (node (lf 11437512780695877238806) (lf 9371810766343270563868) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12544308434414017740820) (lf 1117019159478976564) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1728691) (lf 123159932829786) (lf 1728691) (lf 1728691))) (node (node (lf 6375596055) (lf 116554004594699) (lf 828755800930730020) (lf 6375596055)) (node (lf 140200686117023) (lf 1144014369366392872) (lf 140200686117023) (lf 140200686117023)) (node (lf 1679517) (lf 126456051843126) (lf 1679517) (lf 1679517)) (node (lf 3383707) (lf 7010429357724455305228) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1155205) (lf 3522875) (lf 6124994653782087483412) (lf 1155205)) (node (lf 88859811120685952419553286) (lf 954863182198259736) (lf 8560181070686570725444) (lf 88859811120685952419553286)) (node (lf 126457663250626) (lf 8265006130714777223212) (lf 126457663250626) (lf 126457663250626)) (node (lf 108203214782563847118798918) (lf 7822338331533634011208) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1302667) (lf 3539301) (lf 8560289130689348747284) (lf 1302667)) (node (lf 11879702695) (lf 15704342552) (lf 11879702695) (lf 11879702695)) (node (lf 6375989319) (lf 1144016568389681204) (lf 6375989319) (lf 6375989319)) (node (lf 7315742821) (lf 1144030862041071700) (lf 7315742821) (lf 7315742821))) (node (node (lf 12215050386) (lf 105557411561483) (lf 828750302701420570) (lf 12215050386)) (node (lf 9076653869361651925158) (lf 1008892084881113116) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5839167561) (lf 8412580088802280210486) (lf 5839167561) (lf 5839167561)) (node (lf 7986667575) (lf 8634112177562782056544) (lf 7986667575) (lf 7986667575))) (node (node (lf 35736342732825) (lf 1144034160575987723) (lf 7674737337554715590692) (lf 35736342732825)) (node (lf 175926223028272) (lf 954875276826345512) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025195679) (lf 9371846811632964010042) (lf 123710025195679) (lf 123710025195679)) (node (lf 3277077) (lf 7453160222693544607756) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13422952580) (lf 3342661) (lf 8559982885914686996500) (lf 13422952580)) (node (lf 1400875) (lf 105558888153112) (lf 1400875) (lf 1400875)) (node (lf 14027399367) (lf 8265096202707324796972) (lf 14027399367) (lf 14027399367)) (node (lf 131407143297191) (lf 119860189937736) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11879456909) (lf 3285391) (lf 7305631311597431685142) (lf 11879456909)) (node (lf 106114751783085) (lf 7084324429206577840156) (lf 106114751783085) (lf 106114751783085)) (node (lf 101553310987325458780586000) (lf 1117004865827602484) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 110621361574202983892762670) (lf 136353669906516) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 120409073901723) (lf 116553870114827) (lf 7453277323980437848090) (lf 120409073901723)) (node (lf 11585104751532957909018) (lf 139648446742556) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6510157849) (lf 9150503894947532996662) (lf 6510157849) (lf 6510157849)) (node (lf 1040507) (lf 136354877866086) (lf 1040507) (lf 1040507))) (node (node (lf 123708011454609) (lf 16643981323) (lf 7305793449980110340134) (lf 123708011454609)) (node (lf 13624713411) (lf 125351037157416) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401457250336) (lf 1144016568389910586) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3440925) (lf 6051252709085342334988) (lf 3440925) (lf 3440925)))) (node (node (node (lf 81000833945388945089052676) (lf 3244369) (lf 7010501419716539875348) (lf 81000833945388945089052676)) (node (lf 8633913991695816810634) (lf 1144026463994478616) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 129206509461699) (lf 9371927868729675431980) (lf 129206509461699) (lf 129206509461699)) (node (lf 57731139051561) (lf 9150539935839179931724) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 14161191059) (lf 3375485) (lf 8560054944608236683286) (lf 14161191059)) (node (lf 12550824099) (lf 1144000075715215388) (lf 12550824099) (lf 12550824099)) (node (lf 1728595) (lf 136347495612468) (lf 1728595) (lf 1728595)) (node (lf 1007735) (lf 1053967664244621398) (lf 1007735) (lf 1007735))) (node (node (lf 88521223397517) (lf 1026922976333217803) (lf 7305703374689027883040) (lf 88521223397517)) (node (lf 35738356211743) (lf 5771788328) (lf 35738356211743) (lf 35738356211743)) (node (lf 14698569883) (lf 1144014369366655030) (lf 14698569883) (lf 14698569883)) (node (lf 140204243271902) (lf 101165808181280) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 12013838499) (lf 1144000075715018776) (lf 8560226092389193351210) (lf 12013838499)) (node (lf 97926090784102505085681668) (lf 1035953265466703912) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15772475619) (lf 900825484362317888) (lf 15772475619) (lf 15772475619)) (node (lf 3326247) (lf 8191093036038052151308) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 155655) (lf 3162411) (lf 7010528436916257636364) (lf 155655)) (node (lf 12013887651) (lf 5771690008) (lf 8560145030894435418160) (lf 12013887651)) (node (lf 117111478853827) (lf 15704342568) (lf 117111478853827) (lf 117111478853827)) (node (lf 8634112179769926238370) (lf 8486421113790339317824) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 95118293082253) (lf 3424597) (lf 8560027921910960783380) (lf 95118293082253)) (node (lf 26941055131661) (lf 1053958868151468056) (lf 26941055131661) (lf 26941055131661)) (node (lf 8634058123378647646346) (lf 9150593961442522431532) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 136904835916005) (lf 13690912844) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14161240211) (lf 3506557) (lf 7674638250666331865110) (lf 14161240211)) (node (lf 1387172460461703188) (lf 8043600157037493141532) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6107586627) (lf 14630469684) (lf 6107586627) (lf 6107586627)) (node (lf 1007699) (lf 1117019159478976598) (lf 1007699) (lf 1007699))) (node (node (lf 10805813389) (lf 1008911876090232843) (lf 1044936279357980704) (lf 10805813389)) (node (lf 96114251527134608856825886) (lf 136347495333928) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 120410684874907) (lf 9371927874227233570870) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162371) (lf 882796794684669990) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335443) (lf 3424565) (lf 8191246158425383026700) (lf 1335443)) (node (lf 125905692565637) (lf 5771788312) (lf 1044943977549987910) (lf 125905692565637)) (node (lf 98531217785703672605851654) (lf 7379517379178834346028) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 125909249589412) (lf 8634085138372831739968) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 385035) (lf 3277151) (lf 7453376399873705295892) (lf 385035)) (node (lf 3288719403) (lf 1026943867054456856) (lf 3288719403) (lf 3288719403)) (node (lf 114912724033677) (lf 1008906378532012084) (lf 114912724033677) (lf 114912724033677)) (node (lf 109412288176133265261412394) (lf 9371999943915899535436) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 954848892909928580) (lf 819740897712504843) (lf 8191246163922941165590) (lf 954848892909928580)) (node (lf 135802505339063) (lf 112160655638556) (lf 135802505339063) (lf 135802505339063)) (node (lf 6376054855) (lf 17046683700) (lf 6376054855) (lf 6376054855)) (node (lf 958517) (lf 126458467762266) (lf 958517) (lf 958517))) (node (node (lf 14966595743) (lf 1144030862041055243) (lf 7305703376888051138596) (lf 14966595743)) (node (lf 140200551866527) (lf 1026922976333217832) (lf 140200551866527) (lf 140200551866527)) (node (lf 69825498701911) (lf 9371999931821271629878) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293453) (lf 8191020978444014092300) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11074117765) (lf 3350935) (lf 8191029990041315360788) (lf 11074117765)) (node (lf 126455515504802) (lf 12214255640) (lf 8560289158177139441734) (lf 126455515504802)) (node (lf 5436416071) (lf 7822338316140471222316) (lf 5436416071) (lf 5436416071)) (node (lf 128108608643239) (lf 954873077937373256) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1695919) (lf 3228009) (lf 828747003898052630) (lf 1695919)) (node (lf 16040452267) (lf 819740897712603164) (lf 16040452267) (lf 16040452267)) (node (lf 14966989007) (lf 918844280247222324) (lf 14966989007) (lf 14966989007)) (node (lf 7315497005) (lf 119860995244116) (lf 7315497005) (lf 7315497005))) (node (node (lf 2214797335) (lf 327687) (lf 7674566195271317061658) (lf 2214797335)) (node (lf 136902151184567) (lf 1144000075715493916) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510272537) (lf 8265042165009354391606) (lf 6510272537) (lf 6510272537)) (node (lf 17114783927) (lf 9150639026026098540640) (lf 17114783927) (lf 17114783927))) (node (node (lf 35736342700049) (lf 1117015860944044043) (lf 828755801064947750) (lf 35736342700049)) (node (lf 106115691323553) (lf 1117004865827602472) (lf 106115691323553) (lf 106115691323553)) (node (lf 1144037465621479630) (lf 112162668904506) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3277079) (lf 6125012663782550487052) (lf 3277079) (lf 3277079)))) (node (node (node (lf 106507) (lf 3293511) (lf 6493974571253223391252) (lf 106507)) (node (lf 90068884532267569981440010) (lf 954873077803057176) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15638077641) (lf 9371900847131911159852) (lf 15638077641) (lf 15638077641)) (node (lf 9076843046387410583718) (lf 126457259802696) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 11879587985) (lf 3391859) (lf 6493992586751244533782) (lf 11879587985)) (node (lf 105564995960976) (lf 94568469331996) (lf 105564995960976) (lf 105564995960976)) (node (lf 114912858317001) (lf 1035944469373550644) (lf 114912858317001) (lf 114912858317001)) (node (lf 140203773485231) (lf 1035947767908483158) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 8043618172539877081226) (lf 918834384642424843) (lf 6493992592248802672672) (lf 8043618172539877081226)) (node (lf 105015911211163) (lf 94563771711528) (lf 105015911211163) (lf 105015911211163)) (node (lf 12691900407449651839000) (lf 8634031089679745056822) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 208915397509228) (lf 139654620758136) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 1008911880453079184) (lf 819740897712504856) (lf 8781587019075087368230) (lf 1008911880453079184)) (node (lf 15235342531) (lf 139646433148968) (lf 15235342531) (lf 15235342531)) (node (lf 123709957996704) (lf 123157785346106) (lf 123709957996704) (lf 123709957996704)) (node (lf 3211553) (lf 7010483400919983849484) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 548875) (lf 3309867) (lf 8191120057635816423436) (lf 548875)) (node (lf 29139809902627) (lf 94561490010136) (lf 8560199074089963962416) (lf 29139809902627)) (node (lf 125907840344261) (lf 17046683688) (lf 125907840344261) (lf 125907840344261)) (node (lf 59930162274341) (lf 954868679890862144) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 112711552835717) (lf 3211609) (lf 6494019607249497178132) (lf 112711552835717)) (node (lf 11068532859376786292772) (lf 119852807929880) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 44535388921869) (lf 9150611975841031946284) (lf 44535388921869) (lf 44535388921869)) (node (lf 136355080093924) (lf 119860458373196) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 29139004497941) (lf 3408255) (lf 909828289865531414) (lf 29139004497941)) (node (lf 34638307680295) (lf 7084387479601361141788) (lf 34638307680295) (lf 34638307680295)) (node (lf 14295916691) (lf 15033172020) (lf 14295916691) (lf 14295916691)) (node (lf 679987) (lf 1144042956669141078) (lf 679987) (lf 679987))) (node (node (lf 2214846487) (lf 954873077803057159) (lf 7674737335355692335136) (lf 2214846487)) (node (lf 106115691405487) (lf 954863182198259752) (lf 106115691405487) (lf 106115691405487)) (node (lf 1794253) (lf 123157516910646) (lf 1794253) (lf 1794253)) (node (lf 3260675) (lf 5682263784414951669772) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1089541) (lf 3359031) (lf 8191264172823892541452) (lf 1089541)) (node (lf 125355399856260) (lf 126450682724376) (lf 1044949475108126800) (lf 125355399856260)) (node (lf 113812943986883) (lf 8264961094718503436332) (lf 113812943986883) (lf 113812943986883)) (node (lf 61029942616103) (lf 9371972915721065496640) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 647199) (lf 3408225) (lf 8781541973183208931348) (lf 647199)) (node (lf 3154468903) (lf 1144037459110920216) (lf 3154468903) (lf 3154468903)) (node (lf 5436465227) (lf 1144014369366392884) (lf 5436465227) (lf 5436465227)) (node (lf 131407411962027) (lf 981901273039814740) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 84022336846697872777953286) (lf 954848888546885643) (lf 8560226081394077073430) (lf 84022336846697872777953286)) (node (lf 105015642841255) (lf 8265096193911231774748) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232641470535) (lf 8412553067204515938358) (lf 52232641470535) (lf 52232641470535)) (node (lf 8121147479) (lf 9150639022727563657306) (lf 8121147479) (lf 8121147479))) (node (node (lf 12819095703) (lf 704523) (lf 936849888569327652) (lf 12819095703)) (node (lf 9371810785588751548590) (lf 918839882200645672) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 69825364418591) (lf 7379562422871689527354) (lf 69825364418591) (lf 69825364418591)) (node (lf 3244303) (lf 6051207673089068548108) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221798021) (lf 3506497) (lf 6051225691885624573972) (lf 13221798021)) (node (lf 26940786663461) (lf 954865381221548056) (lf 8781650089261079969866) (lf 26940786663461)) (node (lf 57729796874309) (lf 8412634126500250615852) (lf 57729796874309) (lf 57729796874309)) (node (lf 135805324288199) (lf 9150539933640156676168) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 3288473613) (lf 3391851) (lf 8559982887014198624278) (lf 3288473613)) (node (lf 8781505959783715651750) (lf 85767678656540) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040714443) (lf 13422362676) (lf 16040714443) (lf 16040714443)) (node (lf 69826438324303) (lf 8486529211176512684116) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 85231410240267290920763402) (lf 954857684640038919) (lf 6494019610548032061466) (lf 85231410240267290920763402)) (node (lf 16644513974) (lf 8634085118581622439964) (lf 16644513974) (lf 16644513974)) (node (lf 6510256201) (lf 7822338321638029361206) (lf 6510256201) (lf 6510256201)) (node (lf 1693419988264583272) (lf 126459138850916) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 87046200935750735069642768) (lf 15301640199) (lf 882806693175001126) (lf 87046200935750735069642768)) (node (lf 106115624206496) (lf 1026937269984591912) (lf 106115624206496) (lf 106115624206496)) (node (lf 1144037465621381278) (lf 8265096210403906191418) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3195163) (lf 7231817308207136849932) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1155211) (lf 3244363) (lf 7305631310497920057364) (lf 1155211)) (node (lf 129204227498147) (lf 1117002666804314136) (lf 129204227498147) (lf 129204227498147)) (node (lf 99739700883462732043010058) (lf 1035922479141011500) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66527500755045) (lf 954875276960628812) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1543675923) (lf 3408249) (lf 8191093041535610290198) (lf 1543675923)) (node (lf 3959857203) (lf 85767678754844) (lf 3959857203) (lf 3959857203)) (node (lf 123709085524113) (lf 1144030862041055284) (lf 123709085524113) (lf 123709085524113)) (node (lf 1144045712696983726) (lf 1026943867054456918) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 15944730714125) (lf 1008906378532012043) (lf 8191093047033168429088) (lf 15944730714125)) (node (lf 104466155389082) (lf 11543085096) (lf 104466155389082) (lf 104466155389082)) (node (lf 12765696389844703002698) (lf 981884780365398070) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 14093884496544902529086) (lf 792710508485935116) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 2885984291) (lf 85767678558232) (lf 7674638261661448142890) (lf 2885984291)) (node (lf 1613893) (lf 14630469672) (lf 1613893) (lf 1613893)) (node (lf 7181492323) (lf 9371981919621785370682) (lf 7181492323) (lf 7181492323)) (node (lf 3195173) (lf 7674566187574735667212) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522861) (lf 909828289194442764) (lf 77978150488493595035746308)) (node (lf 55528357437477) (lf 94563771711512) (lf 936853188446388286) (lf 55528357437477)) (node (lf 125907840311429) (lf 918828887084269612) (lf 125907840311429) (lf 125907840311429)) (node (lf 107598678076771388835266596) (lf 981890277923536960) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 7527046280383705464964) (lf 3359067) (lf 909828289731313684) (lf 7527046280383705464964)) (node (lf 95119232770189) (lf 128649974693912) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249124497688531386436) (lf 9150638997438796218412) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1925227) (lf 8486529206778466173004) (lf 1925227) (lf 1925227))) (node (node (lf 83417800140907063963435012) (lf 85771235328007) (lf 1071957876451164182) (lf 83417800140907063963435012)) (node (lf 65425170161687) (lf 7527136358968959959068) (lf 65425170161687) (lf 65425170161687)) (node (lf 5704933445) (lf 1117018059967332404) (lf 5704933445) (lf 5704933445)) (node (lf 2023603) (lf 8412724223781565628506) (lf 2023603) (lf 2023603))) (node (node (lf 4228112411) (lf 13690830859) (lf 828753601907441700) (lf 4228112411)) (node (lf 106115691372703) (lf 1053942375476805672) (lf 106115691372703) (lf 106115691372703)) (node (lf 1843357) (lf 8634103147273783115830) (lf 1843357) (lf 1843357)) (node (lf 3350935) (lf 6272559594774731063308) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483200005) (lf 3391803) (lf 5682272796012252938260) (lf 2483200005)) (node (lf 56628540153895) (lf 139646432870424) (lf 8560181067388035842110) (lf 56628540153895)) (node (lf 1035941177416278210) (lf 8043618180232095678508) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 65428391780423) (lf 9371999937318829768768) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1302673) (lf 3424613) (lf 8191291198819703324692) (lf 1302673)) (node (lf 7449468967) (lf 1144039658134208536) (lf 7449468967) (lf 7449468967)) (node (lf 5302214727) (lf 981886979388424244) (lf 5302214727) (lf 5302214727)) (node (lf 130857656139946) (lf 1053958868151484500) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 84023517546408279781031942) (lf 1053928081825431563) (lf 6125039693076896153626) (lf 84023517546408279781031942)) (node (lf 135802505322647) (lf 9150539909450900865052) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232641372183) (lf 7379562420672666271798) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523800631) (lf 8486529217773582450784) (lf 8523800631) (lf 8523800631))) (node (node (lf 35736342749213) (lf 1026940568519524363) (lf 7305793448880598712356) (lf 35736342749213)) (node (lf 9371806279240076607646) (lf 1116998268757737512) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 105785658223678075989245982) (lf 8486367067296275890234) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3178773) (lf 828744804203675660) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13490069637) (lf 3195205) (lf 7231817312605183361044) (lf 13490069637)) (node (lf 10920940892388331929636) (lf 900825483422728216) (lf 8781695128555888640080) (lf 10920940892388331929636)) (node (lf 128106595147973) (lf 9371864818334892130348) (lf 128106595147973) (lf 128106595147973)) (node (lf 127008828350631) (lf 1053952271081717832) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 5436219409) (lf 3162479) (lf 6493974572352735019030) (lf 5436219409)) (node (lf 11215841098488869093392) (lf 10469310492) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8781650092566125297862) (lf 1026932871938015284) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13503516619794991923246) (lf 128657088397396) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 102814874558611) (lf 11543085067) (lf 7453250302382673575962) (lf 102814874558611)) (node (lf 34638576050203) (lf 126454307012636) (lf 34638576050203) (lf 34638576050203)) (node (lf 5704851481) (lf 8486421108292781178934) (lf 5704851481) (lf 5704851481)) (node (lf 16712122552) (lf 136354743648356) (lf 16712122552) (lf 16712122552))) (node (node (lf 123708011454623) (lf 15435874315) (lf 999900283486847014) (lf 123708011454623)) (node (lf 5033730115) (lf 1144030862041055272) (lf 5033730115) (lf 5033730115)) (node (lf 6510338081) (lf 1026922976333447226) (lf 6510338081) (lf 6510338081)) (node (lf 3326235) (lf 8191048000041778364428) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1155085) (lf 3490125) (lf 6125057704176870785044) (lf 1155085)) (node (lf 129205167022243) (lf 1026932871938015256) (lf 129205167022243) (lf 129205167022243)) (node (lf 129206509478091) (lf 1144008871808516140) (lf 129206509478091) (lf 129206509478091)) (node (lf 57731273269289) (lf 8486457149184428113996) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 10134659219) (lf 3539321) (lf 7674593214670058078230) (lf 10134659219)) (node (lf 12550856883) (lf 1035913683047710748) (lf 12550856883) (lf 12550856883)) (node (lf 1008921229322190992) (lf 126450683002932) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 9372022478413690945710) (lf 1117015860944044118) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1279038238836817932) (lf 954865381221548043) (lf 8560036935707285307424) (lf 1279038238836817932)) (node (lf 35738356244535) (lf 105557411659816) (lf 35738356244535) (lf 35738356244535)) (node (lf 104576584825607806998102042) (lf 1053942375477067830) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 140204310388927) (lf 1044916485665652756) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 6644097059) (lf 1053928081825431576) (lf 999900283755282474) (lf 6644097059)) (node (lf 55531042054213) (lf 1053965465221333032) (lf 55531042054213) (lf 55531042054213)) (node (lf 15772459235) (lf 139650460008506) (lf 15772459235) (lf 15772459235)) (node (lf 3227943) (lf 7305649320498383061004) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1597573) (lf 3309873) (lf 8191210129628363997196) (lf 1597573)) (node (lf 55528894275589) (lf 100059182432280) (lf 891820490707484740) (lf 55528894275589)) (node (lf 8412670172895966150788) (lf 1053936877918650412) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 128108474179749) (lf 1144019866924793920) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 139271) (lf 3490139) (lf 7674701299961603538964) (lf 139271)) (node (lf 96768634470540) (lf 1008926169741606936) (lf 96768634470540) (lf 96768634470540)) (node (lf 114912724082829) (lf 837769590141796404) (lf 114912724082829) (lf 114912724082829)) (node (lf 61030076604459) (lf 9371972922318135263308) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 85771907383428) (lf 125351036649483) (lf 8191210135125922136086) (lf 85771907383428)) (node (lf 105015777091763) (lf 7822338307344378200092) (lf 105015777091763) (lf 105015777091763)) (node (lf 14295916741) (lf 15704342580) (lf 14295916741) (lf 14295916741)) (node (lf 135255098540210) (lf 9150593986731289870426) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 6375858207) (lf 981901273039798283) (lf 7231889378995314442276) (lf 6375858207)) (node (lf 105015911309487) (lf 864793387331960872) (lf 105015911309487) (lf 105015911309487)) (node (lf 1008926177527169180) (lf 9150620988537844842550) (lf 1008926177527169180) (lf 1008926177527169180)) (node (lf 3178765) (lf 7231790286609372577804) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1220741) (lf 3162431) (lf 6493929535256949604372) (lf 1220741)) (node (lf 88859811120685952352403462) (lf 100061329932312) (lf 8560226106682844512324) (lf 88859811120685952352403462)) (node (lf 1646665) (lf 8412580083304722071596) (lf 1646665) (lf 1646665)) (node (lf 108203214782563847118798886) (lf 918844280918343752) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1433739) (lf 3359079) (lf 8781650059574266019860) (lf 1433739)) (node (lf 12819243183) (lf 16643981336) (lf 12819243183) (lf 12819243183)) (node (lf 7449731143) (lf 918839882200645684) (lf 7449731143) (lf 7449731143)) (node (lf 7315742797) (lf 8265123246295321624660) (lf 7315742797) (lf 7315742797))) (node (node (lf 12215107735) (lf 112155286634507) (lf 7010483408616565243930) (lf 12215107735)) (node (lf 9076653869361651925142) (lf 1026906483659030556) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120885333) (lf 8486367065097252634678) (lf 8120885333) (lf 8120885333)) (node (lf 17114800375) (lf 126458870415456) (lf 17114800375) (lf 17114800375))) (node (node (lf 53328528777241) (lf 1026943867054456843) (lf 8191246171619522560036) (lf 53328528777241)) (node (lf 175926223028256) (lf 112155958018088) (lf 175926223028256) (lf 175926223028256)) (node (lf 140202833862863) (lf 7822338323837052616762) (lf 140202833862863) (lf 140202833862863)) (node (lf 3326229) (lf 7674521151578461880332) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1638532) (lf 3162439) (lf 8781343814799604269076) (lf 1638532)) (node (lf 58826892337187) (lf 1053947873035026456) (lf 58826892337187) (lf 58826892337187)) (node (lf 15638012103) (lf 8412670155297269645356) (lf 15638012103) (lf 15638012103)) (node (lf 135805189808295) (lf 8486511190180933402696) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14026940557) (lf 3309935) (lf 7453205264187376533526) (lf 14026940557)) (node (lf 106114751766673) (lf 7527046286976412385308) (lf 106114751766673) (lf 106114751766673)) (node (lf 12396576851988690042896) (lf 116554004594740) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 140203773485287) (lf 139652204838996) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 120409073868947) (lf 5771788299) (lf 855785094605422618) (lf 120409073868947)) (node (lf 11585104751532957843482) (lf 819749693805658152) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 8120967193) (lf 954863182332723254) (lf 8120967193) (lf 8120967193)) (node (lf 1007723) (lf 139653412798566) (lf 1007723) (lf 1007723))) (node (node (lf 864779649745649808) (lf 16644137080) (lf 7674737338654227218470) (lf 864779649745649808)) (node (lf 14161584323) (lf 126450683002920) (lf 14161584323) (lf 14161584323)) (node (lf 15101321425) (lf 8265123232001670463546) (lf 15101321425) (lf 15101321425)) (node (lf 3473693) (lf 6125039685380314759180) (lf 3473693) (lf 3473693)))) (node (node (node (lf 81000834017446539126980612) (lf 3260753) (lf 7231862348601457147924) (lf 81000834017446539126980612)) (node (lf 8633913990596238000266) (lf 116554004594712) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 129207314768067) (lf 8412724198492798189612) (lf 129207314768067) (lf 129207314768067)) (node (lf 66527500509225) (lf 1008918473160179788) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10403111059) (lf 3391869) (lf 828759098526138390) (lf 10403111059)) (node (lf 12550824083) (lf 6863008536317934354460) (lf 12550824083) (lf 12550824083)) (node (lf 5839167571) (lf 139646433148980) (lf 5839167571) (lf 5839167571)) (node (lf 974947) (lf 15301640278) (lf 974947) (lf 974947))) (node (node (lf 10805813403) (lf 12482723851) (lf 7674638256163890004000) (lf 10805813403)) (node (lf 69823350956087) (lf 119852807651368) (lf 69823350956087) (lf 69823350956087)) (node (lf 14698504347) (lf 8412697182392592056374) (lf 14698504347) (lf 14698504347)) (node (lf 140204243271870) (lf 792723702625468452) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 15235063971) (lf 94560953106456) (lf 855785096081817648) (lf 15235063971)) (node (lf 97926681079912863791333380) (lf 15301640232) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504007363) (lf 109964048269376) (lf 15504007363) (lf 15504007363)) (node (lf 3375401) (lf 828753600296828940) (lf 3375401) (lf 3375401)))))))
set_option maxRecDepth 524288 in
private def p36059 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xaf406453dd8176031c17253db86264d9a9ecc73d24e51ece05987b31156237c36d53d781760b9a9eac2c70de51ed63da80b2a7a71dac1c553d1816e030c17243178d3e11d2188c317062249ca9e7c7ab01654c6e98d823a91cf2404473871097170de45c553cd86ae0e129e5c3bb05b54f262ec84e2a6734ce411e484391ba210a9e3c0c305cd4f163e287d0a65b005c059932d0f15203e455880ea7871764259928ca78321e427153bf836204ea42cc8eb10b14ef60fd829e90d3211c43453bb87860b9a9dcc84511561f529a9d35301654ede0238297276b07ec11447ad8f5a02ca997c35701664cbc0a7528d8166138c94687aaa7670374170533583f24cd2131c35704c54ec628285a30ae14ebe2d18f3aa75b06ac15f83b2a743030c9d053ab80d6098a9c1c72127054ea616983c0a74f0de41de53a5921e20de4808836a7471f143f453a1816e0b9a9cfc03f11454e7601f92caa737039c17353999106211c3d4539787b610d23d3c80f11561e9a9cac2bd05cd4d6e03780dd05324d6a9c9c8f110991e5e3cb8882a72322ac3c8538f8e9e4e363b388ef120223fa9c5c829100b238c4025389816e4d029c3c0f702794e1615e930ea7071cac3a75381921e2266480889891e323cc478537f8f6602ca442c90111094df639382ef060d1dc639a85a70ee14dee1778304a6f306ac1db5377899203229bac4d50b994d3e06c934ea6e707e4114531d835e4c729b8c265101302cc9968808900f23e4403536f83e618e411f536d91d61fda9b5c1af26d30c9409f536780a202cc99d8136906b243441a5365818a0eda9b1c727060a4bf43a7481b9012206c16b47a191f61e829b0d31705ad49ce388876724e623929afc79d0ee14d76390879d25fd4d6e0238092a6b31fd49abc8fb10114ce699c87f6a693014c9a45355831a05b4059807d26a71eac47c879ea6a3033c14582d6a69f01bc01e8092a69b21a43cbc0b30f2e1ed23d7c7af0165218e4758862a6971fec4558866a69307cc11d534787b214dc216534595722b043658abca687010494d481b91f6206a9a0c03f00b14cfe03a84c301914cf699d80b2903f207c05947c591d61f1299dc7c5267323ac3d7481f8f624adc09747938f26207a3e0c8f90f814cde10c8c20a66b0b2419182448fa723743e9533384323bba998c195025d1f3e47d87ce90bf23e442f532f8f9e4cb647d87aca6570f1c1d953298fca073a98ac0b3262a1f920b2c07102c94c9e1db82bf07a14c9606c80588f8f1f1c46e87f8a6471f9c3dcc8fb0f7108c60398230a54f01d495353218f261fea98fc90f119f2404467531d864a04e298dc7fb01661e4c3d94231858a09f2115c22b003a08c20b3c07102cd4c660f9823882cf03fc0b353178166206498ac8f90f554c4e05b80b9076d4c46164930f83f20912986c2c9261707e412353098e5e31da983c3db08714c1600f802b04514a16021928492171ccc47ec76f0f3b242c3ce883391fa1d9a1d8c07102cd0ebe1d880c3075d1e6e3cd8832a5d74bac41a53038406081438f53018d161d4a97fc72b25d94b869708834a5fb23bc412c90110491e664788799109a0ef297dc2d107791e263c4887909bd22be06385ce8bbb1d9c2ee88af11fd4be63a183470ead4bde955802ca5eb1cdc3b852f383920efa978c849105f243441748af920222ba977c1c5077d4bb63ae8770904f209c1df879910994bae4868822a5d30c1c956c767255a209a474c8e90e21221e4798886912f225c48687d8a5cf1cfc3bf52e5913e22c441d52e3921a225a970c90d11d94b7e1b6836f05fa09ea96ec7dd25b723cc4134607804e00a430352d984120b1c13d52d7858a09e23c3c2c304f513ee280850907fa005c42a88f90f0d13c627880bb09f54b5639b837f06314b4e00d8029083507f60fe81fb06e14b461b6837100e607ec162827aa59f134494f52cd87260db2965c0e300b14b262c981e303c206941e552c781f6047a944c3e325114b1603a84cb07c61222961cea90cde3a82960c11f004e08ba95fc2d70fe71fcc47c8818a57b02dc05d85c8907f23e441f52bb817603140f0405b81c2016a95cc865256f23743e352b5886e193e322864f0e3d4ace060802ca5631c8c30c92af8ece22dc956c8f312054aae0fe81ff0e3d4aa62658434a54f133424452a58e7e171a951c4d501914a86823852d21554a7e0d385c88eb31d043ac529d81c2068c0f048a381c201620f4c8f91145048607b812083c707a405b81e2a537119c02e52998e7e1d5a94bc5e3098e13e294ac2e701860792949c0e300b94a46232805ca51f039c1e482e6a51b23e443c528b85821bd2944c07509961202941c1a70bc207822e5c07507ba4a0a2e3c5cb018a171a93ec4c524f94a1e262845d086d4a16072846300b54a0e24d84c309014a06262927f88ba10d293ec45d09f149ee3b383bd11fe240442552798ec211b435f92778ade49d63b3889724e7243447e5271858e09f2937c20104f11a9e3b086bf08da1a9a936c7210e9e184c47788b5920222d2935c28f102b1d9c40a88e3120949a63b0846d0ae9499e27484ef01914996486890aa4c7041c0b15261a4be3b2c29f8ef4a4bf15142a88eb8a4bb1434287802ca4b70804161824c9a8f1d842d185050add35166a38d450ab635c26a3c5450a92351a12bc23704ad) (ReplayFast.packedGroup 6 0x18ac21c549b91ba226c2b753cb807a4d6c14c93caa933228c0d1801b0275525e07582e6a92b12cc4585493835e0322a48c027023d523e186813ea91b06c40a0548ba5e20ef2a44d31d00360162a43c5f70c4152160d782bf07860c941d642e185820b82a41c0eb09e9520615f939aa8ff15a40a9547d8bc60792a3dc1b3075951e61ab8197029d51de17b8370a8eb0afc173439187220322a39c2bf03664ffaa38c1b328b951be37a86f328db17f435d546b8bb61372a34c3d50849509e0d79426a8cf18ac21b5465827600a421a47e78f421f9aa31c23b002a109aa30c4d10879517e154862f0dad517616692a2a8b7134421d54598bee1aeaa2bc7bb0f4551561ed945389a210d2a28c2ef06b5513e249807ca537039494d544d898a10d2a25c5db039d512609892b70f1d511e1ed841aa88b175c29581cf274604c2a21c2a90c5e4afc11d468384761fd43fe885710d2232c20084290a7e1a0aa20c537026d4ca64589328a87f0b3437a543d8a360462a1dc77b28731744a1bc58b0b9d50d60d985c8a8671ef43c7543187b610f2a17c355075950b6315843ca8571dec2e8541f8b2e077aa0ec71110454fbe0208058a79f1dec1d953cb8b3a025a9e4c22903fe1aea9b7c87909b94d7e9578616a58f06bc09f48e991d24b1c08f861b01fa1c7c1938751069d1e9e03d87a704c9206e153881aa6bb1d9c42883be87c30f841ef871ea6ab0664458534b863220bc4115347854e0a1440dc1ef1036099299cc79d0ed94c6e07b938902754bd607b813a8687025c2ce809286770cec38b8342a5934d2c2134b0f80ce2c3a960c05326354a560299338921b1d749af4909819a4d5227dc50709f5241e029941e84c701ac131490589664f22480c2ab27950c5e036831691ff01b49f748fb80aa4dba47cc4b9268d23ce3ae935c91d7166c96448e980964b02471c0e7252923860c7941c91bf1d7497a46ab8ebe1aaa354c75f0d511a963af86a48d471d7c35145778ec215da2b9c7610ae515be3b0856e8c2b1c8c30a46178e46185a0a7c069029d08e6029823880ff019c03f408380ce020a132c06b04c90546034815082a701a40a9442980aa10a2213c055084d01ee033807a88e301b4238442580aa1092216c055085910ae02a842a847f014c11f423b80a608ea11ec053047904de028813682630144098413380a204ca09ac051026904be028812e88df01b4237447380da11ca03ec06700f90206033808086131c9c18443078e4e0c1a185c72706151476392851c860b1c9c182426780d6099a23ac06d08e91d3e390874e8edb1d743b6435b8ec60d6a2bac7610ae915c63b0857086c31d8c1b0435f8ec60d7a1aec76306b91dbe3ae876e8ee71d743b946198e461862308c7230c21184e391861291bb23cc474480391e6200a45bc8f3116d235e48088fe8fb724043ed478d91d61e32463c8eb118d224647588908fe323ac3f847bb91d61eea458c8f9279d21ae47c88d690a723e4435485190a6214241ec853107920b6429882c902f214c40b47e390a61f8a44fc8b1113d222e458888a90ef22c443b47e191621f82469c8e311a5230e47188c290eb238c43a48b991c622e2388c90d0e21233648688cc917f243445f4847908e2382465c847119522b642388ac912b211c44a4883908e220a42ec84710b922ae45588de919322ac46448a791ba229a449c8dd11251fae46e87ea8f1723ec3c5485791f6215a3f7c8fb0fdd1d9e48487669207241c3b348ff91fe1d9a472c9050ecd1e5648187668e23239438840178f2a005a3c8c791002d1e3e3c780168f1b1e3400b478b8f16005aa14c357032e0ac41c253ed80a64fb2998c0f500a24cc2a10c18d28414dee393937aa7631d849d847718eba1dc2980c74126014b6603992d88f0f01cc3c352d780e64b5a963c04b258d49f6072927ca52f03a494b448180ea120204dc06f0135025e0378096890701d4241448780ea121a140c073050109e6039827884f701cc13d427d80e609f2937c07324dd09fe039827e812b01bc04a409380de024a04cc06f0131498e038926282c701c40b1416180e20582954c3e325514a4e0209292a68703949a15427859a4ddaa12c5f907d9508e1418228a84301a4078816b029d4fee301802c8273068c09c53cd83464fea98cc24f05ad21063e28840908b22ac42247f7856a014c0cb93cd0fee4c62a0fc2b5032e0d5c98c838b0fef1fdc4758840a723169c6344873908e21ca3e6c8f90f991fee00b93910ff550760778143025d506e150941981ba0b9aa0bc029083d50560d183290271504e0d180c8a82307e4117540f83f208b2a06c0b701761742404c80904cd502e02092caa4e301cc93854098e6e49ca3d8c04100b915b62b6927281671ec40595407807a228a992c03d2649501602088a2a807117c02e540181d6131406453ff81d64ff626380c8a6a7007402c4b0fa6a601fa57fcaff06fe2c3a9fdc1390036228a031c04300c54fe616082e68f7b23743de53f7877607323d5c06b26cd1e2605987890f5514d629a852f24e54fd63e78860a7e7122c27a53f1a746074a9f7c3d9062d4ce699c80b2a7db0abc98c53eb81d64f9a9f4c86110db23ec43653e780e60aec064448580ea12129f2c0e703c14cee059933b02614f8e19983b6891301d424453e1980a301c3658c0ea7bf)) (q (ReplayFast.packedGroup 6 0x72e0e592c0ac571a5434996298bea189a484c0691211589e2f586108cd3209418546658cd21c4c3325457831e3e328a1c17128ad3f467e8914302de3faa7e8c17102d63f42b12c3d908dd588e4128304ac4308649bd545780fa515c08c561f904e4df292cc73f0ea94926a66807ca48f1d0c1a38754a3d7569c18251e9847e1f1c09b51e1a48e47a48f0862d23d5491e92c92470c5e492292cc6310c724962b0ec37f11be0ef4b0dc851122958661c983ceac2f16442e456158bea199ab09c0592c230074122560f8d621acc33054c183225302b06c2a92581582e140960985ee0db2b03c1a9027558161ea84430849580e0f69601856e08eaaffc03d2bb9009600f8025005657f692e8522abf712bc246846f07fa216443755f989a610daafbc0c50176079a9f1c2c927c557d605d80b90ef61bdaaf9c4a32be30f7424055ef8e8e1dfaaf6c2ad019e1ebaaf5c583076157a69818244abcf15ac0a953d3833e0ae49e955e5832a03d409b55e387d61c7aaf0c5852511577e157823eabbb036402e55a1ab421b5aaecc4cf0d5a0fac24155d78e5e575c2c58eeaabaf1cb43978f050e6235e438087212bba0dd41d18ddb2bae16843bd95d90bfa1c0c38094bf0d6e11ac12e856f25ca0d6aaebc7290efa1b2436f8f0b2bae1bf437f846d0d7e239446986a2abbb1cbc38087290e5a3c1439087810efe168436f95d8abb7234c44e55d99e1649e4aebc5951d0d575609d8344945b28b4aea89f302262cc2aeac10f022a2a0a516ca2d15ea044467255d3a10214b481d55d18ae205d644b8174ab9f1d143be55cd807e017aae5c7430d221d4aae4c70d0611571e2f68610ab8b1d1c1cc8780ab870694aa355b18bea56c2ae0c5f704d61adaadfc5a50add56f6048829eab771024209802ca82f006ca0b55b986fe0efaadbc049013551b603a807328d9566e393959aab6b471c8e9869f23b556ce0889036ab631a2431051258e7617bc9394fbba24a3efc2468fbaa24b123c2489124ab5f0abc45855ad88da351aad5c6c90edd41a6834905302da3e6aad4c6132b4f22e441455a585da043c18355a385da0c1a3d9c4bb0f655686455937eab3f41840b68f92ab3b162c0f0559ba55a4deaaccc8ef104a4deaacbc5ed0c25565623686a2ab2711b42b75591803202d402c5037a06e3e340b69038ab1f006401182288c87190c38f558d91ca22e4308558b853e02fc05a82e6ab070064011822ea0ab1d8c46b4fe7a0aa560c835816f1fcd415682a913eab0b20b4ac2558985de4ba2ac3c5a50ae13f560b8816b1fa9561647b874ea0ab41540b88fccab0705ac0b68f9cab030b0c1008246aaff0af4985490b8eba1b04365890aaafb081c104871eaaf71c7c1048370aaf301ac153937eaaef173c05b84f6a7d312dc1ec842d27d211d2abac0eb09ed55ce25d83d90c7210b2ab8c639085555be2ea85b4aadb037414a8096aad71ccc3b75569834a0322ab3c0e72acb069c0645563898a13d2ab0c2bb052607ec13c555f8ec60d64473555d8bda185aaadd547019201c41b85559891e12347cf5381a70215c2aabc3490ead555607480db1f494d1e34f9346aaa7123c03e55518ad611baaa7c04b0249553634f8470aa97140493c543d807250f2aa4c69f0db1551e03982c5019155161648244aa8703bc07a8f8e83cb17840c381e4aa8304141d8533b80a24cea9e2c195029e4f14098553f809e00b2a9ec5ff2a771d2438f553985be022414f5537854e07bc1428264aa6b12fc3168426aa67031c05d8247003a0172a98c1a901fe050299ec18f267a04d2a97c1ab06ce0b141d6552d86ce4b5aa95c6a52a530dd412e836a85d3037404b42e385d202e41715527a5b62132a92c38d05ee0daaa91cd252a432e1433d8d14aa3f17ac3094129917e22ca091c1290036048aa8ec72511c9546e26a86f4aa33037c27b55178e4e2392a8ac0df012d544e3a987130c455446176882d0609543e4458902a9cf1af4a7345778b5a15daa86c37906bd542e176837f0635542647288d30d510f7e38c86230c42013c1ef841a907320e496d937caa0f09c41b855058bee1ad2a81c7e1120554062088620a9ff17ec01654fd8b4a15caa7dc85710f553e62fd85f9005953de08a8176a9eb0dd41df54f3906a1f62a78c2710d6d53be41982ef106a0d82a76c27106d553ae1778360a9d307ec13d54e780da01aca7054e580d2019ca71c1c502e953862f686a8a9bf14042ba5379858a0d9c9bc54dd80a6219c43193210f5e003411d54db80da12ec45854d980de036c06454d7803608a23f3c1cd0fce01eaa6ac0490129534e1ab838aa9a3165424254cf809608baa3ec0e928f953363d08860a997069c07493fca993014429b88f9257204daa63c03100a20334a6188e1298b1f043cf54c382e201eaa60c2ab07760e12a5fc5fd0d6952f615583bb26fe21141c254bb819e124401a807ea97340c431c9022a96f00f404a54b585821324378413981fe04e2a59c1a901fe0582a58c58324c552be31686d6a95b038c948c0432521107e30f858d083d1e9e15781f30f4d52ae0688035092601faa54c52b026d529e0d7813aa7f718149fd54a58ad21722329c6530cb21c7aa51c7690ba14f1e9e381dea9430f9c1f2871ea65f01ac158932e901301ac15883571011525e15f83c3292d527e1f0841aa93b) (q (ReplayFast.packedGroup 6 0xc22bbdc53b1d115c8e1bf9722aef31c3c28e4e9d8d7e1af474e5777841a0c12bbac2192a3d5dce38b92ccaee319bc3a74707905620b444587670e0e1472bb7c3a30e8e1e02b68d6d10a395c3635f970caedb0bdca9e576b808611a2b58d6b10f0135866b0837f1d915da617b83a106d55d9e1b8976586d606ac0b15763a55e184abb0c08f053d5d7e1f4810725661222baec5451dd15d6e2d6856eaeb31cd42d6890caeaf03141da57558e024bb24fbc1c513ed5d4e0148488aea3169c772574f8e421c8c68b562bac5618a2ba6c2bb05015d2e01380290502031c244573181860314b98574983560ecaba3c029003e0492ba2c4ff11b95d0e176830889db13b406454e18d7a5382ba0c73706fe1dbab90c75f0bde1cb44739720a5fb045497e573f8e8a17d433552eba5d65142ac4c7630e4e5622970c37927064b84a28573d8a3a5cee44588baa5fb4df497e9382ad7b133c16397308df75af437c86fb0d525ce6aed8574ad7b20cca8492e32d795cde93a94deae6b1d14335573387d60f743105731850200ac2444ef38a7e3bcab97c5551cc15cb6176941d2b455cae20795b0ae5314fc67d5727867e5c960d480ff02c55c8e41395a2adbb0e4cb6e56e78eba5b9ab90c8ef0e9d58d646b879511de4b6cb1a874eae3f1c2ca84571d9a8e3c4ab8bc6870bea5c5ab23c6872c8d543ea87851cae370bac1b657199db614ec78757178e821982b8ac82306095c4e3658ed2ae2316942d38eae93fb045408989fcadab154cb6a570f8d96346ab86c5ef2a115c2e33488eeae131404adf57078b5a3bc29c9c3c127261d3ab82d2db11355c0e00f822eae0306841e756ff85be0a8ab7ec0c303cd5beea7592eb26f51aae2f786cb0d55376e1bc8ddaadf307ec31356f78e5e33fab7ac40f0c4d395e2a7853b1cad5bce20b96f1844e189ab77cb5b022a3b72b76c7210e4a33b2b75c1a101915ba696d95a2adcf235c4779382a67b014499e56e58a763c32a84c75f2a115b8e39196ceadc307140b949e583922792b6fc20105860a02b6ec7830f021d14b4856db8e7e1e02b6cc1c51c715b5e2a785510a76396ab6ac54f0a7629a2b69c1fb045d5b3e3af86bd2d9d5b463878306a9df1d8ca7756cf8bda5422657c72b0e6232ba65cc7630ebe32e2b66c4ff22495b2e68a86bd1a3d107e027841ea88b064ca22532f832e4cba404c19710114f2e06e93caa69b12f49a656c981c20182afdc3d72bf557b603395ecad8f035c16d5577898e55daab7c4b32add53260ce94c8a9a70ac4a6954af897e52baa21c25328855a2e35e968aa8bb01bca2e559d83425672b26c0f12c9959260199648ac270af4b0955e78332579aa54c19d295155c625f9570a89f0344a2741e5834e07929e2c0f52789530e01894c28aef14142bb42638562098a482c0d5120924060698900862f12ec18b48ff896e23fa47dc2b311f523e602a88f8ad33080cb4c567d895e59f2b3ac1ad2ce95b160d6965aac9f00c4b27528f85824a3aaaec6bd2ab94f8e0d793e2ac0f03fcb0356c386fe237aa3ec1a728f95226071948891c30144470540381c6500aaf5c1ad2bd559be323966ead8306b4a5852d98d5e4b62937c2c324dd5afe0638482ad7b1c2c2ba56bb80d201aca7556b989aa5ade16380c8ad6b0d9c1e756b38eba1d844de56b18e2e0daab57d2e30ae95ab63438752ad570bdc19e56a98e6a1db2b53c3930efd5a961cc95eead4719c410b86c52a3d5a8615e824aad3f19c410b86c52d3b0964a8f88b510015a6e013801b045d5a661908248ad2f07e412456958bee188a9b9c04126e55a4e1ea8428ad23133c16386b10de15a3e26a81b30ef61732aefc1f32bbd5a360258126ad170fe4aae5689ad123d4c3618ea2ad131afc35e8e9a93d327b44f4855513f55a1e55a8a7b07f22a22b42c7490bea1982b41c0e305cd5a061b8829325a157ae08395eaa8bb0364a2e55dd807a119caee567f83da0ad411c54b781b252da090c03f02412b9656f8ae507f22b82b3ec3d7091a11bab3dc371076d57e632595f88f0f08043c35679820e161c1d856778076113c30683feaceb13342c285ccace703fc98e4ac3958659cc56d821915c959ce10a821715e92b0e5618ad3043a2b12acec17f2b3a058a377c6650cc20ce40a046ed8dda031c377567184e20a6ab37c7130e324c0cb36c2bd048d59ae15580d7251953ee2268493006a034425883d529f65814430886310ae21f41fe855309b953ee2268493006a03442a0854707fa53ec26e532d80d203d40ca932cacd315042a3854d1d994d3603480550a4e06649a69604accf018402f80bb2ccb007c21a56638d861842b30c2ed24e5580631c9600acbf1e8c3f88222acbb05f404a563d83da58f2b2dc58502c559660c780d326751f9e06687e6acaf1c5438e8344acab0674b29c5370261126e24d85cb2ca3163420d407b8f4201eab27c171019a01f2b26c03102de0462b25c7bb0fa1450e01880cd22855926145807eac8f17d431047978b6222b43e544e18f2e1382b22c1ed0471590e416830aac831d3c97e8306ac7f07cc9604619ab4e18629a4c2af269158f6127960cac771cfc3a95639828e063c0e95637ab0a568ab1ac703060d07de2cb816283eb07dc0fa8710ac67219443192b70f5e002c09856318ed2173ab17c5ed0d7a184ab16c5f50c45) (ReplayFast.packedGroup 6 0x19b496845f18a7e39fa284c90b0d9617bca9545078ec2166c0b48f1f2e5e17c46b38d6d18c611b42af87270ec21e5496d83551db625444a78c2b05da1cc4b6792e9006e544438585070a12542408c81ef2865544639387610f2a4b6cb67803705da240c44f96610be6053a76dc7270ec21e5447892db1206227c43b8edb05da1cc4182874f041a544433683ef0c513b6e23687270ec2240c44f8d471abd318e78f8c629adb5cbc2cd8f1f0ec21c9cc07980b02960974481889f2762561c75b4d678be25cbc2cd8f1f0ec21c9c76d8d6708da612c6338d6d05da1e5496d8305042a2f5a6b3c76118c71c9c6318d6705da1e5496d979f06093b6e2f8972f0b363c7c3b087271db611b4be1984b8e4e5f6a76dc2f70ec21c9c76d872b0b4a240c486889f06ea0db40a593b11d6d17c62cd8e7a829f1d8493c88dd24d206642f880f1029d5cbe2cd8ecaae3f0aec1e756f98ade612c2ba551188da125c24c85d505125c7c2b7414f829e1f4c3c74f1f9e3e1b1c35f8c629e3f39e43608c4699b349d478f4c1faa22336460f4f1f8a0215c220dce952e5e3c7c9348f4684e75f8c00e802b04e6106cb7c586b8a0249a2c34c01d0056106ac33c20d0c513c6e3b0875f1e35561e23686faa5a3609c9688622aa7717d4a9d4f318ebe3cc2748c5012b0d320e64186bf0d823132641ce910d8e320a762c7610ebe3b12c13c71b0bf65f8ab97cf1f0a023b32b6bc027024959a60138513304d3aeec24836a9c933924b6b8e53151659a475d4e499c925cbcc334e499d623b342a48e48b0cf398c29e8ef6b0cb169c2d28eeab0c704ec19d58618a8a332ac0ac73f072660b497384d50b9202f4c0a585f890a617626684cf2f1d28c667c85471461612e0a5984a9a0b1d843af8d04b0b71cc43978ca4b0b3168c67e5857899a173ac2ad8551a16168c67f58558b4e1694678585399f6336c68395ad1a3d6146687855f0a8a289ac27cb850cfe333a66cc6c719b161361b6836f00e66122c25c5a12ee5369679787271b4a4ba291cc07100e60dba729c55f0a8a156c5344da58e1e0bb46d24a6b94d615342b08e5294d729ac2a48a90a3171d847965189a31248e42ed918aa313175c2ea9188b0930bf417f802cb08f17ec105583986de0db4039871730714ba639392e8aee75dccc16584587260f32c21c76110664b8c9d885751c0a11b470c58418a8a157c54c583fa4d24ec47444f2f8ec21d7c7974da59b0a35ec6ae8da5307b168c93c583b857609eac0ac1ad302960e61c992df06de60de163877eb06b1cbc3988d70b067031c2e4583186d64b6438f582f82324c8c0e7582d87261e02c15c83325c649a2c14c46d2fb5609e17e85fb0e3d60961069742b003600435f86c118a5608e2f786cb2a5655aac10cf610d82326a64bcc970d7e1b0462a4c97992e1b1c752581f85d60c12c0ec7150ea5606e1768bc13033085418256a98b5a5aa2c0bc6670cc6134c21a5815818606cc96f581386ea5752bedc75f10664b8c47288d30b4a53f4adf814b0e161c04354890d04ba5f6ab8ed71d1e695d6e282975aabab1d0c17b95d4b02316b477a4f318eba1d84798580f85ee0e8c1b6580d84ba602e17b83a306d5602610a96ceb00f235c42583c0abab0db41b5815502ae5752c02d7f502ed5aaea92838d2d55600e87685372379600675186c719295ea6096822b21dd5b76b6e97a8afff3d4c3628c94ac4749b4477870d2c455ff638191eaaff7227cbfcc6c312055fde0df8172afeb1c9c3ee87e325b61d9cbf9c709060d5fc6ad3951eafd71b14bf557518b4a5d425b4c21d04322da2b91c10f037a5c8abf7d2db2b915fb62d297b0abab1e1caea57eb843a5f42bf2c7372fc95fa610e821916e15f9e2d685a51ded5f961bf890cafc70dc41b682c504f55f86395872f1dd95f7e396872f1e115f7612e9508afb70dd41b75393838a4e4a91dc45308a2112c91d57d98e360daabebc10b2b452fd610a8bf4afab085c5c057d385ee0e7c1b557d18e4e3a62be7c37f24f55f3617b87430e3d5be6b7c827aaf971c9c46b57c98a0a31623ccc7990e9d5f1e6a38ebaaf8b0bdc1b957c39206227c6a38ebcaf83141475d57839a8e337a98fd783263e5ec2bdfc8b92d455ef636288d6af77165c0b18370af73087410c8b60ab8f4abcae357b79156219ab7cc5fb2df15ebe41697aeaf6b1c9493a57b3916e2132bd8c6cb0e661db2777c5ad1ddd5ebe3818304af5b044451b57ab80f240625e7c215179d584e0719612af530e4cb5857a79192219abd2c2f72a4a0e343a183470f0e0cf2bd1c21916e55e862d3876caf3f08545e848bf917e23b2a7fc2ed0e761c4220bc6290c46105ca7f579d86ea4beabcdd5a706155e6642893a8af2f161c38f56ab8f0e5aaabcac07702f15e4e0a58172af2307140de8a2aaf1f1cfc3be578d8efa1b2435157718e5a5dc2bc4c75f188e5e24630578b808e026abc4c6bf2f0950261769408af0f0874b67c2ed06095a2e1fc86bf0e4a240c3ca96cf10ee22dc24c82892d15578e1f495e2ac87590c3b3578591ca234cbc14c4f8d7a313abc1c5ef0d961a8aa88c6c10d7e305a74cd5110ecd322e17b838d06d9314664586c50d863142645cc8b0d8e3a62627c6c10d7e313abc0c90310ee1262bbfc04701295df60e2935caef30dfc9ae48bb917622f4416888b2ef2)))) (q (q (ReplayFast.packedGroup 6 0x368a543cf31150e166c0a781cb0a9e491c60f87270d7e20cc3b392e3105a316c634846d1a8e5c2463b8be7301235f2634c53b18ab35bc634980917b12a1e2cd814f0396153c60f9815150d2fce3b0875f1d192a1e2ce92471e622a1c7538e791ab23a3439b82ed30021b46280872724e620cc2f492e30da23a42543c59d30023cc4393883324ca2a1c3a087528a9f053c0e58c1f0b22166c2ce868d0d0e6054c0087271e62235c4878bf318aa1c9c62d854f1cba60a47364c5b9dbe60a47634c559cae3b5a5f9cea3150f3aac74797ed1d41072e2c881ca939314ec72c42739d72150c72641cb829e072c2ce8c63183e166c139925918c60d22367ceb70a8e2a1a139c68d0d0e600439382730ebe1d9c41686cf1b0631ec1768c968d9f1b3c709854f1bfd1b3e393875f0ece20b43678bf3139231942a78c4497e73b4c2a78e66939311b4393875f10662334481889f0ece20b42f7970d0d461b24bc792e70b420dd42b7927b0e1e0a1418246cf98a6356cc048bc484e7462cc0087270ece20b464a8c073012368a0e5c5911e6209cc60f87270b363154367862b0bea27242ce98010ece20b40e58c5b1b0e31f4b67821517e5316e31585f503961c9c79898011206227c755890b88da5c720e5cf313002242c39388d7121e212c4188d8318f626ec71182ed03965f42485c7273002240c44f88d7121e3444368c14b19d11b3e62a8f31183e1c9c0a7859b0b3a1b443678edf1e6a60042808f5f0e4e242c1768daa921744946d546cf8e4e1b4479898010b3620cc46688d7121e242c79387330d9617bc3b786a506ea09741b7814b0d9d3136add862092175f6c2d2846d2f62381cb618d568da33cc4c00859b10662334481889f11ae243c17b8c4d02961b4479a98231e4d1b4636897db0b4a3a4423697b11ced1b469d88e8b30d63af2367c7271206227c46b890f1a22242c36782ed0da23884b668e168da30dfcba087710d963b9a367cd811ade169cbd841cbae825b0c96a95b9042a084436886cf0b56072a485cc5b1d8638446b0890a9a235f6c74885a508da380cb618d4e99d31c9c3b3882d25a2188c633c2eb2eed27260a785f50b365f342ce8c4d02ae27242fa97cd0b360f7a4aac7870a130c8c1b542738b22053c2ce980119d21d7c343868d183e1c9c2cd816906aa1d9c4168c6704e60bac68880690a123274c0c8c0e8a131d7c393980111ae243c28487270ebe1d9c41692e91ace314c6198c7b12aa1cdc28095109acf0c143938c97042a14042d29279178934463af87273002240c44f8d671a223b7a6b3c7270ebe240c44f8767105a235c48786870a12359c7488c97b0322fba284d7131c265d046b442738a12052c1394c678b361674674814f0d0e307c39382f70a12052c64b45098ebe6004481889f0a12319c688ceab30d63cd2633cd1118cd14263af8903113e35b42848d669adb3444bc48c4708da316a6b3ce9118f514263af8833119a240c44f85091d223c9a688cedf0ebe20cc46685091da533a62c88c558b3a600460f87270b363cc446b8ed718aa052c64b8f63121e33a46884c97b04e053c2cd8c969a23368cb618e3499d316947964c9785ee5f8cbe68c87804e00ac2894c559e62240c44f8f631d223cb260fc14f183e3154641c87702b2605262acc1f0b3a320c3938f450ebe1d9c40b882d18a9318e1d195d498ab38a46428bf9042a0b4cb67828f301a363a60fcf4b0b3a3d142c8859b183e3b2a626c2f70e865f8c0159668983f1c9c78e8e930a02604493c49c9ac8e102428949c78176173a43bc39330711dce3ae875f1ec917c646b890f0ee5106e266848284e709cc1b8414f8b22053a10dc75f11ad053e0a7821b1a12166c670853f19e1086e2cd814f043633b42ce8cdd1a225bb42808d2130b249e210dc59d029e166cb76821b1a0a166c20d8551183e33442368903113e5e0a283c5a12f19106e2cd855119d1086e2cd8ce30a7e33ca0a7c59d0a0e3ccc7978c970e4e240c43b889f0be214044e48c4d029e086c20d846d24f2175424b851b1b4914a617692e888371c9c64b879525b631546ae82ed30322f1a10dd80f029660fa0a7cc4d0b363cbc2f889c90a021c9c64b879525b6240c44f816906aa3a544e389c5190e106c93c814b301e3644b6782ed043608449748ef70a52053a626c5f1139214043938c4d0a763cbc64b8903113e3a2423697091e29313674a8f4d2fce49e24e4d6e51e8d17c62cd8f2f0e4e325c481889f1d9a3b6473e846d2f8d141e28385f0901707bc3c6880b275517c62f88551139130ae0fd983a9393166c76345f18b363afc29f8ee28a0f167428385510be117ce2fa86248be317c47a28c830a021d843938903113e3a4c934814b301e14fcc1a8c6b0e4e1d8429f8903113e140493480690f2a4b6c419882f02d20d542ac93c51ae20bb4939830525d20c742f9821b00a6053a4a7c5a10f0117c67798c830ec217c44a787270ec2240c44f850124d201a43ca92db106620bc0b483550ab214fc9e28c4d1392364c1768731063a0c1461592e8989b1c9c3b08903113e49a4034879525b620cc417816906aa1cac6b882ed063a0c149748053185707d401b814e929f1c9c641879525b63134c0d8d528be30bdc3b087271906240c44f8ef30a0217c4236926902960dc412e95090dfe1c9c3ca88f10e9e) (ReplayFast.packedGroup 6 0x5541b74a5d8b3a120252dc08705be0a7a52bca5b14ae155c29e8a5c94b7383c6fd854b14b5298e5318e149c33387429f8e1d0ab229726fece231c31295e52b85411bf9388e29f8eea9c3b383c2a68a5a9c332a042a68eae9c1b3b7455f85411e21298e70e854114c5382633d8b6e98b315542b08a7e942f316429f8559142d316662c854d1429369e7028da71d71381629f85591531369e2a68a88944f333c29e8557144d365ebb580589b2702e405b83b49b0f0fb4c244d7f8bda1a8a33cc6790cf62eea6acc2bf07692ed633d8bb49aaf326c10e8d249aab1b444194d238e6a1cdc6bd476fac361dba690c7350b5a14149c0876c9a13165c0a74d03874e05541b64cff8a025f2267cc5012f81335e1d2983706d5330eaed9268994f0dfc5474c998a8a3bfa644c6a32bb615ca641c75f305531debfe861298e315345554c6382b20db262ec70f0ae1315644187ec829f166c0a74a318cf6303a147c2ed0e6e23720a7ca31051e053c79c428f851e053c51885511da10a3e518814f051e3d5a627c0d709bd310606b82ad26c128c65189261051e3d22518c14f1d1e31042a88c410e460a3c2c88f2f14621e5496d88b70a763c3463a821d2aba146c1854a31984634246908a310b3a3372620c28f24c23b7254bc6d110451b3e6ac963a851f0a3c0a78f39051e1b3c7a24a318ebe3b0a485c0b3114e16c2473c21d2fa91b3e1478c85051e3bd4147859111ce5e943af85ed302a28c478e85c7029e16b4367821d1216363cbd48aaa94631c8c7908a3119112a3e39a85050b5a4e049764a4188da5d6a473c28f11ce164452095d506ea38a478e8f4b1a1e321410e8ef50e6a16b4976890f122a20944288aab1c1a0efa520ca8f190928c66c98ef91482344a473ca310b22055451b837518c60a3c54785ed0ebe1c8c60e8c79187a30bc63582ed0a0a1cf4628871111ce21344118831077e0c1c18d814314312a3e2f6875f0e46363c78e8d0f1dea290610e82ed0a0a1cf4a0e96ce946f5b6c6b685c89463166c631873f0b2217b435e875f0e460a3c67f82eb14621e5496d8a37060a087463c8c2f18d614046284a3798ba5e1c6b14a319a02329c6798ce30a024f6240bc34924b11b3e1478d0e8d3b087440b428f829e1b3c1478efd0a8e2aca147c14f051e5e943678591190628c468a8e8d1e62166c52087272ea21a7451b4a418b3a313a34ed7db11ae243c3b6869d151e3bfa51bcee51d8215045504a319e02151c55b46cf851e28c452085910b3628dc3678eb70aa62a5a367c53b0d9d28de391875d0d7a1e542f697a5146e5f6c5478eb91af21404a044a37a5b617b439197a518aa1d747638a371b052906518828f1906053c2c8859b2f4a3cc474797190e461e542f68a41188214042a98a9d14963146176873d11b9310675e85471519302e2d18f1294833bb46c38ec9146f0bb439e97449463053c51b85910eba1c8c747883325c628c43ae87230bda341c67d8505151e56fa51bcc83146d242ea98813d004e0bfcbf14817af463092147c591029e16741478c5119063cc4716881712165d445208c0b0e4e3452605c8d73052243c77e96c31b2e1dc2520cc511d02335c39a8727121a0dd41bf95d51aa9242e74f8f551e02346428285a30e4e49e240bcf251dca5d4439a8d030e4e24341ba837f2baa35fa147c14f0b3a320c2c88a410e4631447988c411986242c2d2982911ae1d9c419890f102e4b8cb618c0b19f235dc17b8ea704ba2f84638821d051d302e39188d7121e1dc41ba95d51b45242e3918f3110664b8c4858c992b5a31da485c7231e6220cc9718767105a205c4858d231e1e08749d896cf0296369c17b837118160974147c2d3051d330e6288c411d1616943918f3118a2235c48796c319852a3e41992e311ae243c39a877127622a3c2b64cc39d0e38946ad4c418e463cc46ab8e05198660a46204cc38e4660a446b87671066330c70c890f105a4b8c10e877127620dd40a5981f06d938162d287231c1238142f687350a0a2434c219273151f0dd40a5971a9483053c2ce8c830b223cc47118f350e46314446b890f109639dcbf28a412baa0dd43b892f3151d3b0e236968a9d173a2c2a38a7c948329042a38d6e9cef169c7368e7718b62f62753c5a506d60dc41ba814b121a38de38085709c4b604c3b84e0d82920c2a6abce0d1c3e38946ab8e369d23044cb214e8faffe1b0435e8c8c9b2f0dd4aea8d969d1b1cd439b8d729cef16949c84e6d8b4a169c5474e57aaf65f8a710c75f2b8d280610b8a009c2f47acacb4e118ec21d7c7964e07846e5a7a6ffc2c725cd3696a9383069b0308dc31f4d6da5ce1354b6d4d67885e0fb2276c4cd0b91139e27384ec9ac3576c3514d59860a19b4ad44d4f8b4253d4b6d449788da125a641cc8318c6353a6abc505307931466278c509a9f1cfcaab4cffafc60dc40138cfe9a23528421e4cff8056144cabe4ce9ae0a0c1a51bccff0a8e28da64bc2cb2bd108a6310804f0451053e2c8814e992b1a34b1d414f8b3a166c0a78d0f19d61c94682980110664b8cc294c7b820604f2634c7450efd316e0e497990ecd307e2668484950f1ee443046d1a5c615c22a7c53d0aae2a420a7c591029d072e00e96d6829f053c0e598150b36053c0e5859d0a9e307c54398010d9e3cc49238f2d0ea61ca4b8c86d105da)) (q (ReplayFast.packedGroup 6 0x207416b4e3382e23f926dbc17102d63f1a69fce331b6e0e0c69f554583f20cccaa2568b8a5a5a2ac4ac3c927f1624e0c880d50f69624637686f109aa1e02c47c2c705015c2639d82372e114816c4791b3240a093c8ec588fb11e095412891c8b11f468c12991969c6f169493292e31c6e1db2adcd5870f014506b0d95b89fd31c9446b4ddb9c36376c7894fcf9f9e05bc0b58fe89f9f3f3c0b89140b11362247d0588da0a23e52c45c01f00b9415e82b816d20d96226837816d20b14146828816d20c5621e7cf8f951f4212fc0f683d508865b327f2cfe502d63f2a89ec16f2279597e618965f1819345e6008b87043a2dc2654c215042e345a618d88731122ffa609cc13195208546184c138432085c60958898cde3012c43c6750cf63d3ab2fcf570ce23d72019c0330516597cb2458858496091c1959302b10703d40985881aafa09e2c3fc4cd2be161f60a3987b8a5a27bac3cc2010c9a091ac3bd0bd0a6e42b2c3ac56902c561ceabe92d6a1930644864587187b212dc213586f816e031427a4161835a0582c36c1b1027d61ae3c98900b0b301ac0348fc8a04b12d425f9024a62f0ab498b96c6a7e3063c9f85853831e612c9f8d3f1025d612e0a18f9ab08721743d4583f80821884117544b81aa512ac1ec5f50d0e188ac1cc20105860912c1bd30f008260d605c8058b057092c061813ea72b038c9ca4125807e0492c14c0e103cd609e00d805cb03f132c1f1843c919718bcb0187fd11961a02c0dd4dd084e605600780152581604e16093d725156046b37957f0c4d51ae223946ab01b1b0436b57b7af6e1b5abffc4c10db90c760288053063919063378640ac470b2c1254c77ac461bfc63b5623ac461d3abfec4af09bd5fb62668480afcb16c40a887cf11495f7e39096e6aa33127ca8c57db8c7218bc91357d7980e1afc5e24ea58d863a92beac27504d2053a995c1a5265506060c08162acef1234b3b57d1833a14ac79757c9897a5812be3c4b10a5a5812be1c7c30f72046abe0c0e527fb06cc9fe57bd80e60b0c06457b1896e0f64212445588aa5152bd4c0f1031a0542bd2c27d04f2082435a57a381fe5b12a20c19d28815e7e1ea84432f33146c1fe54c5ac9e5314470578d8d624f52bc4c0df0986127c04a801f09015e0e2fb86b6aeef0e641a7494f86ea253a1ffc85907fd5dae2fe94f0ae9f586c76057458d6e0974a75572fa43a18e490a57218d62120a9d8c14d27615c7608a95a2ae375f5c291571985de0d72b88c2f506314abe9579662ae1b1d8c1778710ae130bd41bb8318ae0b53c413897d8adff1044ad856fd858e55f4b05567f8cba38623fdc1ed0ff659fab63c2ad2d8d534e0cb94d2ad17050cb454d7f8d7a35fab5ec6b12d7951760d9945cac93033cb2441e581b60792a61c0cd298537963ae8de49be71d746f956ed8e4e5d3ab30c7272cc15b963b0856c8f6701b43d9481f80a2207aa5ec191297958ce0289632ad5b1d04b5656d7806e112c1ea860d0a361002b66c63925925802b45c18f1e5d4bde02092f6acd31c8cbde55d585be0b7406455c78e7e1df416696daab5b1d14375877ea96b52d43c15599822a4df2acbc77f058e335c1b7810502c5559e1609566ab0f0e741cd80c89b4b3694760557b9ec21afc754555d85460a8416e8280aaaf169446f552baa4a0e3414983ceaa23021cb7f550b8086017aa84d12505c953d6193871ea9df0bbc1bc8826a9af1c5438b8108a94f036404b544f8bf2103431054338e361c4c19f541d8cb61c7a51cc379147150262fd82250c454f6605c96fca77306841d853a585f60ec29c8c1a503114e060168157309939ce2af8e72a5a30cb438f518b85de462a6f9c7630ebe37ca6f2c7610ec6379292cc76b2355491e038807306e13d0603a8f40a3d71734b3a81b306d9462e1bc835ca24b0aec16086b6809f013c3104f65806a513a7aac1ab07613d1e01394d69e830f740164f338262002c4584f2f81de04c2796c2c505013c9e34f82649e430fa42404f1f8682529c19e4827904e0c126c3c71d0e36361a786c7272dd93bf616482469df30b3437b4ef381e251e49dc94d28e6f1cdca854ec186f20efa694c7491d921c7a5dcc3791a512eb65ce8bad06ee2ee25c5cec117162e32535ce5314d53b961a08ee382061c7a76dc0b9016e0eca764c2f91d913b6605c80bb0ded3b3639097209d930bec0164ec3898e13ca760c37f07062e7a70cc2cb048d2a7eb888a9e86bf0de497693a506bd298e70c8a629d7f1c9ca774eb186f20dfc6954e6d86f20d6a52ac37714a92a7e75885ad1d7d2a467368a9f0b5a2a42757d6d504e52a9655285a315393a9e07d80fd0e3d1d561a487549a471cac6914e8f85f60cf2746d37b06f24baa696c2ef05da34b2745d5992705153e730854f1d9539de0f988089c932fec11b8f409c3b1cbc5f34dfb8e9e4e0cbef4a5b8b2217dc13886b70d76133c52d80751c3a1b9c6fd80872d060a7a70ec5970bee09c435b86bb099e167424083dd0c42296c03a8e1d2c8e392270ec6f5287e02e470e836e9c93392414f82c12d0539262cd818506de50fc3448e489c4b1ddc38f4dfb8dce03241d38dfa9c471d347244e1d82aa061406482c1053d296e13885f70d761adc2678a5b00ea0e441b7815501920b740c2829e87230e3c1c84e158b36383e2cb92609bf7) (q (ReplayFast.packedGroup 6 0xd8e154805325824dfc9b081eb03e622ac1418f970dae54b496b869706c65f8a0cfc0af1f4a0b647d093f5033e4b247ce419f833e065c7d385851f1d4fd61f184cb25121224245869709be517c97fc8ab11014b269648f8f033215e47d352c98b0a3e9c0ce8f8d2ce63e6a8bcc1031a51439e7d284af11934aa47d147898b02144a342c18f031a3e347c7859d2f4516a631c96310db5107e1ec8fa307aa3e7c00783d305b23ea415680d7096201543da937f0f12220c423880f091616a436b862b0c723e543428fa730fe107c7c995372b023e5a342c0d70baa138a2d4c3d907aa3da47b586bf2f010b6615680d70962015422490e70b525b1c12982551f363e547c99405266a3e447ce819105b254d41e9800f07b21ed4b3587891f46211c2ec848b295e3e9c34b841a85b3439c2d496c704aa3e4c7cd94051f22094c7ca93351f3a064406b82ad05b20a0c258805510ce218c45587af295e01ac34b87871f2d16a62d4825304aa3e6c7ca8f93280a4cd47c883bb1f3916a6873862d08920ab406b84b100aa3da47b582d70b52109c4338863119222ac43e86810d0a52bc36d980d09c659a4419890f119a539c3d783810b564bfa2d4c2ad01ae439c16b862d089212c402a800f0b5210ac4338863119222ac43e87af0d0a1b6cc0684e3070216ac47945a9801e0ab406b90e705ae18b422484b100aa3da48bc887d11b21ebc27186db301a16a439a8381121945e61ea8f9f002a0ab406b90e705ae0a0c316844909624db4463823b0d021a147ca86090086503c7c982851f2e1e1c34b94af10d621e42a284e2a1cf18b422482ad01ae12c440e88191042218c43588832a6a10aca5786db189e138c1e983d90b4e1a5c2458fa308363e9a834c18b027d23ee47d8fa9204b0944a058f9291f763bc21f94ad1f3e117c2338fa1204a18e41ea92c9295a3e7c071806b056e014c31c88fb097e0f5418693cd1f223e6ca448f9d00c210fc233842727ea3e92719c6db2ade229c46d4e2f8c720f5425f842c844307bc14282212756192641c97188c8719243214de38ebe378a6f7c5db0baa45ba6dac5d922f1315e4f689f10aa227ea45fc6c50d86315a320d771117e190269fce3320d134f669f8def06ee3682698cd9b1c5e0ddc6f54d2f9a5e34f41c18db49a5f0dfc1bc8d2e94cb34fc1bf83791a61295651c8a5514c9292e87085d521c528e651c8a4a8c8317ac3204faf9f5e0a241428fb49f5f3ebc14390e6951b2bf45464ae18b3a048a56dd90732122b840898adab213043c0888c18b20f28544f18115141d378e3b087631bc56416aac90a4b207640c85884911f49640e249848d1f454cc606a8051028e176c22984e310fa21e443f87c511621fac998837b2c7164061ea9534826b063c2968134b1ff12c42ed844709c563f600f8436b1f71234bfe869f31f321ec4368470809b013409357fd891a5ff2c7bc4d3087963d69cc84deaa930accaa458f3a67658ccbd6c0130849387e1b881ab06d52cce4fa8b3302262bda51dc1ad0af6059251cca3914752bf64fe97ad15f912a606f84a91d852ee61bf8bb89afb37746be83771c3d2ece5bb97b91765531624594c4b1e3038c03158ef81c60182250c4a10af261fa641c6bf190563b608a92e8b1d706f448187e102e563a621e8468b1cf1cac47e5141a2825b0a6b0c46d0d7e35842b758e585120a1c83d58e3a5ca15d2acfc7170e361982a37d46f0d7136961778da4a277419c7f1816f2275413eacf904e9fbb3f7489a816f20c163863a187529fbf05bc7ef5889a7164dea7e8cfd13111637e7c9860d1f3d6376039807107465f12a3bc07300e251dac6dc16d039d63664318426a7eb21a4c4948f991f24fd4af3589f8e8a17f4c4f570b8cf60864b859382b1af00ac014830091a31afc3af87270a0a11b462888d10d4563563af86bf11ad634e15093e70545634614a82bf06e206ac064589d8cf66272c66d8cd319f09b475d58cd805a057cc2656b5ad6a0a7ac65c5f7005209c417f94f128b20dc4267815f09016326039807528b15bc620c96f0b18f09c4b3898c58542037404a58c386d21c7a3b7c3790ede3b02c60c2f3021a0c1ab37d5812cde1ada686c4cf287d287e50f8a3d022a279a63fc585253d3076077813297eb1cc4ac296ce97032e04686821718392da65b48bf518fd4cce9998bdab17f1c3418248c58f362312c5ec85f111962ee0ac8c8aa71b4e34bb858a18d8a6282c5cc2712a4962de154823ab16b1e84b2758b390be2152c58c4a729a9492606897b1091e4922c57c19b1e5d38862f5958c966f1af47104afb966e044c57d579f8ab22ae2557c67b1dfd2a4e2ac8a92954b00e4bcf4a9195222a94557531781ae4c5ab9ccc8908da1a9c385973899131afc2368c88b15b17f435b521b84e209dc1164e8b84323a2a6c0c73b1b0144568ec91150626486abb9c1a703425dcac55c3692d8260c2c54c5fd0dbe1adac53c3e90b021222c52cea70059628e1c983cab143087463b589f8dbe1982c4ec21918ed626e07081e0aacf1354ab358998dbe5e3ac4bc7450dbe198ab88c2372e2144c60ca8199226160be0fc94ceaf2f03bc0c7982e83ef162c0fb54a7807a529a1adc38305ea0d6aac9c5052b2544f6bcb83709fcb09c41b7836b0e360414b6286ba9c6738cc89e8fe4a57f0a2c06792be9f8f) (ReplayFast.packedGroup 6 0x1a0e7cb94051f260a741428b6e805f08847d482532f023e949428f9f07aa112c31882a901c20164a02802f1f26637c0f6868288370b049cd4221b2623e8420d8fab251e088425e84b11f4e3e942339296844303849488f9f189e3e5420d8fab2f4e5264b02822110ce3e3499093cd061a64bab08cf9b05920c8cb0888a2b263117cb6454a989a6038403995c3058e3e740649413056a069c0d08f8d1f4e0c4caa194a90f924c84c97d92f03da08e4127928f9f364a3c7cc592fa80a3e4aabcc62b325a3e941618f9700d60af47cc82cb1f5601441529579116222ac3f286db018e030c3b4876b1f4e173c2e985e31f220eec0a381d2b25b0b0c7cb806b057a3e641658fab00a20a9406380c301ae12d43da87ad108e1f3c36b86db0d3e1da43b58fa31f4e17442b485851f1e550cc95c35702a54c660cd8051062647a43d7936726da004411f51e9801600348f447f381ae0a9416482c51f2a3e5c20f86851f264d243f99318abcb0a9415e82bf1f2a3e740f98313047e1f1caf25929831e06447c683331f39642e035865d1f4201543268fa9019602ec05b80b9016a039407099151f4a3e447cc84b1054e0a1412a990b26c10b5e14282d6b24f0ccc0a08ee382023b8ac92cfa3303e3e829b4d91f1f1a4da47cd592381ca3e9297fd26725fe648625a8fa4a5ff0ab421f85d324ce3e9427192ff0dad50ee0d9943ab23f038c7cc845f32363ea412982551f2a64767cd93351f25646e0708f91028e282ac8cc6970501645e9408fa49e6721f443c87c51e6510de22f86512a6610dac8ac0e30191644e2cb97a2b223064415588b0b21f01ac15887aea7d70aa41578f9927d63e5aa9fc3e12a7d643606b844110fa5ff2c83d60d321a641c7cc590db21a3e9ca5695591f3e038c06a84af00b2006ca35887d10c65f1c9df8f8cb21b52b4aac80d5095e176426e887d10c6149cbd85907b20e642e0c7818d32133e34b038f8eb20f5e9c02a806d095e0354458887930f30354c7f57a7854a0a9c15482ad1f2e3e54c3c8faaac1b11047cf8043087e017a09cc24f03da0aa4258805501ae02ec26a84cf1f4e3e8c03681391f22064c2ec960d116218c443c8fa92f4e11049488f9eaf4f12c426e92912ab104e603684b100aa111cbd3886710c64c843d78239033a06641868f8d02723e3ac53c4270c623ea2c2bc3c31f35603625a8faaafc707e47c9948126a558c67cb8f931f320a741429630a90308141008f97041a02ec0718f99053a0a14a40845f08b23ea431298df2c6309545b55481805610d2996c435017601723f7c4bd2c623e9a110cc4f1f2a0aa4070805525223e7c1ea8f9b280a228c0308f93005e119c0f6824f1f4a12c406b97c7265a21844338f8f26ae1fbc9908239061a0c4c7ce8221078a54bc7cb4c4f88363eac165864d048e0074451441b8d92313c7c6948108363e62a40d4ad1f3e12fca4c960510ce4c84a058f9329020af49cd54819f2a0adc31c81ed047e3e6c18983c929023e7220dc0e100b203849488f9f293212fc00f80411f265f8c7ca8061087e119cb028fa510c2218c06b935710fa137c271848b320617547d381a7099a106cbde86972a6e3e5abf1c24f1c5e18e443393212c05313e0708c4f2f833e942338060989f3eac0709291034610846278f992816228c7c980192f82031c9cdd39b07923e6abe0d3df27ce3e54c4388fb1f2d313e7d584bf293203849488f9f07aa111c212886310fa13640d180d7189e4f3427199030ba617540f38fa72d4a615abd3d7b1293314b4a4c8f8c80b7006c02d57818cda038421084d92f0211a403057818086228ab8cc0d709c54c661429318ad9b0ca47cd56c78c5a3e7cc6f84452a6a5e9c340566b899a629ab1fc3231f3516ae1ec83d71f423e7c2d4c45900c50e0602987b5258221cc00a847485b701acb1f42cf81ca0b3c21f87b0859f0b3c06994051f210b3e9a18fa9056e12fc31c86850b52236436b86970db6207407282d130360b6c0c583811f3a16aca448fa72d9a131c1ec9547059e3e8a342c253049e3ea47c9841f26863e9220fc2b70c7212fc06b94051f2263fc223887d1102218c455842708561b5c1e983d9083e149c34b8fa31f4e133434284828b5318e425f886326da109c00a9600859f130c7cc8f97055e07cc31c823b26da20743fe8847097e1b24119807501ca4d0c7d486db0b523e7416789010ed603247c881a71f4d16a64348639097e16a47d38527089610aaa57c0d3032609f22d4c4c3055e06cca5785a91f2206343428f8f0b0a12122d4c847097e16a2b18c4b709623e8c7d280752f8152be15381f30c62094c11d87fd108e06cc03582d9097e0d8c7d280d3098e3e442d4c5e30b5116be2d78f9726921ff442386d70d2e1a7c7d1945f8b0a4b122d7c4d10366551c1b380e11f22063c7c6857b02cd16ae15482530c5e517c34b948904761ff44418869098209f436d81930b5616bc7c884e308563e947d0845d2d91522631782532b220aa402981eb001a00540f98f97058a09ec140828306ce0b5c7c7881d10c654d47d094891f4e13040cc8362a9130b1426881b32f82551c7d280e1096a31040c68f90a8bf517c25f84b509763e847d294439f464fd61f1928084fb18bc12982a906c601ac034800d1f2e3e3ca21823b06ce0b1414187fd04fa211c964c6970dad))))) (q (q (q (ReplayFast.packedGroup 6 0x409606a8a06923f18ac2148fa1082e3e941108f91204a117c22c8fa91f3e176c48f84291f42607c20b8fa5086e3e54029818b01863e8cc8183d709ba21f443d887910b221b4458967708e20abc1548f930d2e3e5c7cc81fb052609ea812c4291f42031421d491f80da4cf2214c4292c2520fe22094688853105c7d284b108523e340d48f8f00d2062c21b8f9500a6068c7c880d5035e3e7415a80b3114e1ebc43181b11f4e0314061843f0a4e55bc21595710ed218ac37a8faa885310dc214802f1f2110a620b8fa501aa247c41f4417886e3e54b298fa908523e6481282211f2251fc3e592871f1a20fc7d0845d082d20fe0a384371f2a04d441f9412a50f10a47cc96652ca63ea421b8f95016e06bca058f9d1f26016415a81ed003e4a1c11d56658ffa51fe43484172ca63ea421b8f95087e11742318fa11f3e18c4b4985270a5a59947d34429aca63ea41108f91086e3e540c582530552034cb3f843f08ba118c7d08f9f0c620f54c0d947f097a1ff47d38869036210a4b63c52d1f194a1e3158631250e3e82b3fc4371f2a594c7d48253082f02dc02e801f00361ec4b298fa9250a637c05e986f082e2ffab32c1b11f19594e2339613816e0182b08c52b1f4d5266abe82808cc717f43588662a8ff02c421b8f950c6212f411e8fa7036206cc7c6941386263e729a9c28109120d54a3f533db03e3e8a569c0d3140f08847c8483f831606bc0d581b31f1a550cb298fa6886f52647c682211f2220fc0a38436907f20fc7d09549267920fea098a071f1a014406197e3048e22a43a486571f323e6c7d582ad04423e44069830d15a6062c19183211f3a1c7c1dd8901103220fca6d83891f461da43b58fa70b02171c2ca9288a67b10dca09830d04423e445038fab1f1a4d4c4548f9901a64cf49a6d63f1f3910dea09830d140e3eac7c680b7018658447d0934d0c56091c00e802b086e0172b08c0c32fc619441234a0795a64d4c50395499f1a532e11081471f2152a6b32805c95a72b4c7c69499816e030c02c801d2d9a0912569cad3282550563e588690855504e061824526a7007456ac0b700b12b4e569862b04423e4405b8ad50c9a19447d58fa1028e4d3605b92911f3e0c341108f912f8212fc1ea80d508824cf42138f9d10ca06ac0d992b72a8651047d34ad5848604ac7d488a91f3209549f78f9295a702dc0619353048d10de1108f91252210dc2338f9f1f423e9409a92b92f8d281eb3f8fa10186091c3268fa908960914186862b016e281c7d381b1034e3e347c8852d026a01643e5804310d25a4c7cf4a07acfe3e842938a06837702dc06182211f2201640a3801d1f1a3e6c0dd8f95065209120ddc2211f22051c7c681a91f1e01a40c480b700b201047c9804303160ad40f6934d1f52637c1289413258206ec56985f315a9504e05b805904423e440a38f8d03523e3c15a934d1f52007c062862b0c6210f47d0534da5223e7c030845f08ce3e847d280d526994fb629b842aa67b062c15c84bf267a14dc7d381ad1f1e550c034881ea67b58cc99e806b27a7003c7cb842d0c5656029cdc29305c94cc61868244a51f1974c7b4e33840260e4b6688a8989f0a9c1598f991f5603ac26493de988313347d348a981c60af412388a900b12f9e06a8135123f63fc44187ca91533e341108f9132523ea4020804331be17cc7cd83231f3a22a411080e3057a01847d28f911f52564423485db028e19742198aa7123e3eac06485e7096a06b49988f8e9153010c7cf862b04423e440718fa9061a11440a3806108ba3e84296813525725a4a341c0e72825197e198871f07c2040c92e8512883712bc1eb8470865708847c880d5084210fc2328f9f310e63fc01dc03b07aa0354258805510fa220c43197c72c0a109c7c685270c563e9cac081b11f2e01ac0f782b30f1a1ed40769929028109861ec842684430cac1308fa1005e08847d497811f4a4a147cf83d51f36501445198df003a006ca0a8f8d0a5a106c70c96c71f55106e2f98bdc86573e6c32f8f8d04c23e8401796111f3a08847d4959101c25014451841b1f26637c00e82552f023e647d282bd2c266254a65824706563eac7d387852d0a14b43b58f0084c300bc1108fa904c23e6ca028f9304aa3e64b0983c906561d4c1a9426184c2197e01796cd2799098601780e104c23e9c0d3959109a24f7c7cc97bd0d0509867c68c4f17ce18ac01796111f3a3eac3b585a103360384295865f04c222a4ab78fa50db31174c45928684c300bcac08f97189e3eac26096111f3a1dac4558261099655247d142619156211401795811f2e01ac6278fab098258447ce876b0572066c028959101c25f8c9ef82491f320c349e986d92a9209847d18c4107c64a1c7d24c4f805e5f8cb3f4be79f56130401796111f3a1dac15c85a11f1a066c295865f17ce13147198fa497cf130401796111f3a1dac15c82211f52564407093df2f7a1b6c46d88a72ade3e9422e92850f62637c31496308cbf00bcb0880c32fc6091c32f878517cd232e18993ed0ffa21a429696928837010c1108fa901c2017494284591f4a5e047d0402f9f2a08847d480e108363eac0178f992816018402c8f93087e010c12888ca805f00bc7d082211f52094c0708061280a10fc22c8f931197637c465441b9f2a08847d4841b1f32094c0178fa12952) (ReplayFast.packedGroup 6 0x1a405180b11f2a014c11680b3004200bc25685b3b2460322196c6f10dea1ab43ba871e845b008401780cb204a03242648fa4814b03fc7c7819706ea02c47ca8101014603b40108027005e3eac11680cb204a03247d284c5098e130c7d08fa71f4618e43b5856b014a236c43897ff11fe070e34b8c4f1f2d02968128fa5098e3e9c2618fa30ad602943e988a702a216cc0b485d303864aec7c8422d9f5608b407f8f8f00d2028c0cb80b11f2a014c40687b510e64dfc455932100520cb47d38deb0c7218bc7d08fa9303e10e4ab78fa308ae3e942b5967d1f3d37ae3b5837501623e5408080ff0146009c01797ff0d2e313c7cb948f2bbd0cb6406802928c23e847cd986d01623e5431c805301fe3e3c03480a3032e4dfc99083750206040400d8027061a0cb4aef823f252a1c7c7cb81ed0d0a582c7c98f990bee486cab0480d897e12ecc92422d805e08b43a4813e845b18ac7d580ff1f1e065c1ba80b11f2a014c03481030202028c07680290036009c38f85fd0bea313c7cb837303e60d5c406826304ce0a0c34f8fa3265602cc16d87d302a608b42b48f93254e085c7d387850ed637aa995c029004200bc25684b5097e120c7d28fa109ce5132406c069014603b440693570fa61eb40a984bf097615a47d092c51f45313e1b6828081635b3499540ad88ea0d54c8c40a3854a009c051824527d63eac9a68fa1015a028c05880ed004200bc18682fb283a18ac32686df0dc23b947d481030a223e342e88fa7288253243e58fa310d21ac49f68f970892313c7d2541d81460a940138246a7d7028c1528027048a0ae4a0e8f9ca69b028c9f5934d014600a415c928f1f555076b1f80a2a7d7028c152932b804e0912056c0a3054a009c05682448673579c7d140ad814602b47d582b926990cce19c8136815b028c15280ed004e02b426484d309aa133c7d28fa11f4e3e8c995824d061a58341998f8d0a6e510419cd2b92f610cce01380a3054a4cac12680ff02060ce41998f9d2dfa550a9f1c2fb01fe0ccc1b6532b815a134c7d084cf1f460f6426a8fa709923e9405180b101da00a400d80210c5619347d48449084e21843e7932b06aa6124af38ee5020e3e3a995c0ad0dd218ac2678fa309aa3e9c2698fa101460a940768027005e0a047cb82b11f3a0edc9f1830d29923e32056c0a3054a0084013802f019202b41408f9705623e74123990b323902b601082a5014600a400d8027309202b41238ee58caa5072056c0290042006cc24835501460a940768027005e040c28881071f1a12247c78fa3015a18ac32e8fa106da23e4a158fa6815b093437b83a32c165f12051c2a5004200bc7ca82a91f3264547ca93eb1f4a0abc7cb82a91f320ad47ce82b71f56028c15280ed004e00bc26a8fa7015a59fc1db932b07660a0418682fb1f220ee41e186af0bb23b9419b98531f1959fe15b8fab099e3e8c2698fa107b213547d393eb1f4a0abc7cb82a91f320ad47ce80b101da0d541b38f8f0ad6579c3e887d710c621ccb3e8f9f295a5834c5340ad856e3eac2678fa309aa3e9c9f58fa5055e3e5c15a8f9d016202b415280ed004e1da4372828106aa0d9c7c7856b2bce1f5c45685b30bb2281a9f5c2b71f5600bc26493ea989f313c1578f94acef1ddc357871eaccb06740cc9908ac6704ec7c65613896a13647d19903118e1a7c1eb98f8aae3064c9e1556f88b65132a00c4b5097e12ec7d28fa11f4601d4a00554385623e5aa54c4b505721ebaa3fc02f027500ee7d0843f28fe18ac31c8f952afe3e4c01d8904a8ff3e841ea84b1087e109c431887d120951a67cf8fa107aa12c402a8075087e409401784cd28d23eac1108f9101c664549ef93e7057e3e547cb8f9d0c720644c6c990ea8d31334017941385826452340d0250d0263fc7d052d185f6040c9684681887e19644828fa68cb3117c1f1843f0bb64094b8c84e5096a122c7d595d925121a042c08f9331ee1964955983e918f409426c8fa3320612bc26e468188be3ea412a9591041a10fc01784591f3e637c3408f9d26d251c2340c5db204a1364480881d1042231c441868109ca18acc0f9902a7e3134c01782c12b2264529ddc06d11914dde166933d81c64eea94dc46701d60182943c2c126ed3c9e1598f26931b58cc212491f81ca018240fd453003e207c7d4929b003e500c7cc97a704423e4406983e31f4601b41ed8f9f07ca00a40178fa50956640c25785db089a13744c6887b10f221b445899112cfa063c0c68f9d0ad23e347c7945b02825db47aa481fa8a60f8c1ed8f9f103e12acc818fa5089e391240fd45301ca622a21bc02f054a0ab4214d9151f31105e12882531f264a4c7cc41bba642577a017c02f087e10a47d080c5016e52a2017c4371f2a105c7d2802f09663e9c0d98f9d03623e3418981a71f2206b4aa190250bb6051ca0993f0805f105c7d2818b005e3e440dd8f9d035e06ac0d98f8d2a863e9c0a3852b02624a1c3e541bb882e3e94812891f267a00bc7c884371f2a014c0c582b501661fac40f8f8d03623e9c2ec94130376074aa09c0b701860ee41dd82e71f3106ee0d881bb1f4d207e21b8f9500a6105c7d29025267a062c15a87af26da0c4c11f8011028e207a99ec4171f4a409421b8f9500d2029c7c781a9035606b47c68f9d1f4e14ac98c528791062412017c437005d)) (q (ReplayFast.packedGroup 6 0x1a5c9a94359865a3e8418a83591f450cde07f8f8f031a0cb47d083151f461da419b83598c56607a19bc0b11f2a014c07f8f8f00d2028c010802f015a0324065937f115602cc3e983151f460c3c7d581c3014a3e740768029252a0c341db835502a615a49648488865b0c3c7d581c3004200bc05680c9019602947ce80b11f2a03fc7c780a30c7212fc19b4315861e3eac0e18021005e02b406480cb014a3e740588f9501fe3e3c05184bb062a3e8431c8336862b0c543b4830f1f5612ec0e18021005e02b406480cb014a3e740588f9500a603fc7c781030202028c014843d086a18ac3a2843f0e3e17f43228fa90f661b6c0c688d91f224db4341823b29123e6218ac3151f420c3c7d584bb0386008401780ad0192032c0528f9d01623e5407f8f8f014603b4014843d0c560cb4a1c8fa6862b0c3c7d580b11f2a18e41ac430f862a02b437a802f01fe040408180a51f3a0e041878fa30c56194c1ac8fa0861f1ab4358830f0e3d0e0618a80ad0de50d660e18021005e02b406480cb014a3e740588f9501fe3e3c05184b7066f0cdc0c68a06866f01a494a830d258d0cb6029806903324a54059830d0fa60edc1aa95e6862b070c010802f015a032406580a51f3a02c47ca805301fe3e3c03481030202028c0768029004e1ddc3bd871f1f4e066419b8fa3097215ac05987b50fa621ccaf38355062a0a047cb82db0c561bc218ac6970bfa236a0e1c021015a02c47ca8103020200a44048fa903863e8422f92b48387008401780ad01623e540e18fab0d0a10a20e1c02101623e5405688091f5202947ce81030202190c0e18f970dea040408186432cee1bc20e1c02901fe040408180ad004200bc06480b11f2a20247d48643065a032c0528f9d00a63e3c03480a301da0974187871f062a1dec7d3819901661ed43e988a710e6070c7d183378d5a486a18ac02f2cf60c947cd430f8eee0cdcb3d41c383323da47b583d90ad6579c23a83590d2e1a8434d8ef90ed214d42db40ad814a3e740588f9500a603fc7c780690202028c076801b00423da47b580bb095a0c540568f9703860e047d0841d1f56509c26a84cf1f4a3e9c7d181990ad658341ec80b30f5e1ed43e9886310e6579c18797b108ea0d6431a863b08e510763428f991f360dc4a42438181623e5418a80ad1f2e12b405d805301fe3e3c03480a309a2132c2698fa71f463eac0cc856b0f6a21cc18bc5ab062d070e0588f95062a02b47cb80ff1f1e040c1c08fa109a2132c2698fa70b123e8c7d581990ad61a7c0e18bec87030e047d280b11f2a0c540568f9703e612b402980ff1f1e01a405180ed1ed23dac20e8fab09aa133c7d38fa3033215acb0683d901661ebc3da92c10fa6218c43986350c76579cbd8847506b211ce297869b24e510760f984ad01fe3e3c051801b2c0218e43fe82db10d206641878fa707b213347d14381862a02b47cb84ad017602947ce80b11f2a03fc7c780a300421314a1384c71f423eac7d3863903320b6a18ac0a51f3a02c47ca80ff020640941168fa51f56131426384c31f42162418a8f8f204a3e942618fa3098e3e9c2b584c51f5608847c880d31f320e0494d866487033e548128fa5098a3e8431c8bea862b1a147cc94971f3502b60528f9d015a3e6c1929068815b12b405d80a51f3a02c47ca805301fe3e3c03480a3003602cc9bf87af0f6a1f4c990886310e602b47d5831509963e8431c830f002a58043428f9930ae0b9a187c4ad01760c3a18ac0ff1f1e01a405184ad01623e5402980b30fa61ed443980ad1f561ebc43180bb01da006c0138fa303860a041aa95e71f4e13447d0863907b20c3e213843f00b9070e7d18fab095a01a405180530f6a21cc9bf88ab0d2e54140e1856b1f4e13447d086390dad070e2568029003611d423983d907ae122c7d08f9f08b21072056c4ad01da009c26984d5099e3e847d38fa30ad6579c1ec80ac814b02c47ca805301fe3e3c0348101014603b40138375032e029411688710fa60c3c25684d309aa133c3da8fa11f4e3e8c439856b2bce0f641ab81c308e90c3e43887d3014a08b407f8f8f032e0dd40588f9500d2040c08080a30042009c017830f0c56194c3218fa11f5220246f58f97189e0c5434b86b11f4e3e8c25e856b070137ae0cb80a301da00a40f9835705b64d240a984b70fea15a47d1935709121a5c1334809805e094c2144315989e1abc36f871f286e4faa187c8710fa6029411680ff1f1e065c1ba80b11f2a040c08080ed0052009c196934d061e3e8c73b8c4f254e3e5c2b4992a861f00a4052934d31ee3e8411680ff1f1e01a4051819701623e54029810102060cb43da887326fe203c43888430fa60dd407680271ed20f646f58c4f0dee3e5c3b4877503e60d5ca6982630e3e20240a98315061e17a436096e49bd7014c017869708ea15a49f5871f0d5e37aa9f5c7750ba14d36052822d01fe3e3c03480a3032e02c47ca805300520404081832d0f6a21cc43887d306ea03b40138fa7269a3e8c2b595e706ae3e5c627869711b711d41ec88daa69b3e3c73b921b8912163c2414e7780a61a5c3588deb9cee3e5a196c32d1f4e12f446dd8f71f410cb6c7b8fa1065a12dc7d14871814a08b407f8f8f032e02c47ca805300d2040c08080a3016621c425884af1f423e8c329981e90e3029407f8f8f032e) (q (ReplayFast.packedGroup 6 0xa040af848881635374c0a842c815b067c7d080a51f1a01440518069032a0e047cc81f515a618ac0568fa70a6e12f43da886927da10b421f83d52a163e7a056c0b31f3a0e047cc80b1033e3e843f780ad1f5602cc7ce877b00420e047cc80b1005e2b4c19c80c9014a3e340ca806900a2028c07687ad0f9e070c18683b706aa054c2b4940c838701a40528f8d032a0e047cc8ad3033e0d647d040b387023e640598f95014a3e3418981c2870302b47d58021005e0b041169915067302b47d580a51f1a0654034819f1f42014405184ad099e135426487b51f463e9c7d28869067107d60568fab014a3e340ca8069033e3e8402880a31f322b4c20e87b510d207d426784d509923e8c7d38fa506730f6429b960d084907d67cc8ad3014a3e340ca80a300d2014420e87b5115a1eb49ab80b31f2a07d47cd83131f3a0c3405880ad1f56052c014801b004200bca1d8fa706723e5c1c080b31f2a07cc0cf8fa1014a3e3429b8195014600a401787690b6e16d42b4856b1f461224240869704ce0d541d683c51f22176424e8fa48673067c7d080a51f1a00bc0568fab1f3202c40fa830d01663e541898f9d28763e9c29b802101922b4c0ca80a300d2014420e87b5115a1eb43e780ed00520ce43b485b70ad215ac7d186b109110ce60178ed9076e1ac41aa8338883b02947c680b31f2a07d41898f9d061a3e6405880ad1f56052c0cf8fa10052006c010802f095a12f425b80c91f4e3e8c3bd95f50d620e061db98492cf507d67cc81c381622b4c20e819f1f42008401781c281632b4c0568fab01663e540528f8d032a067c7d080a301da00a401780c7059a0b1c7ce8f9706260d5c058841d02a612f425b85691f4e3e8c24486e70ba102b60598f95014a3e340ca8069033e3e8425f80ad03ea067c7d080b31f2a18e40528f8d05763e5c29695e483eb067c7d080b31f2a18e40528f8d01da008401781f50702032c8128ad301d203247d28f990626131c2618f9d1f363e9c7d183c3285e23e21c0c19f1f4212fc0598f95014a3e340ca8069070202b60568f98870302947c680b31f2a0e047cd8313267a3e721c0c19f07023e820fac19f1f4212fc0598f950c7202940a58f8d032a01a402880a301da00840178f691ed60c3417d810909fa03a49bf87b526ce4a5499088690a6e14e4342823f1f4e3e6400a81ed03ea4ffc21387ff1f4a112412d40e9833e3e840528f8d01da008401780cb204a03247d284c709863e9ca648fa28167009c05980e915a659b47cc40e9816611d401380e9083911d60cf8fa1004200bc25684bf09623eac7d282cb08e7039406440b3804e02cc214c2c92c7e0912187c77b281902ce0598fa9061e40945698fa525363e62187c62b1f3a02cc7d486470c9a0c3c0cf8fa11f560e0625f8380883b067c7d08381814a3e34034819506b303b4051852d26cd0c3e0cf8fa11f5612fc0528f8d032a01a402880a301da00a4013802f061a098c7cc8ad3048a60e43d6937f018e3e5c3e788ab06ae054c2b486b709123e8c34f95e70dba528c7d340b39f3a052c0cf8fa1014a0084017866d061e0b2c05981c3895a12c42d940b3814a067c0a5866d061e0b2c11686550c563e340ca80691f42014405180ed0052006c0108027005e4dfc3da80b3108a21a495b81c328823e9c26a80c93246112421383d91f460d643b485d10a2234a41224359a9a60e2c7cb83550d625b7a187d4d72b3e198438c8108833f0c3c315819f061a02947c6802704423e440c783591f3a0c4c7ca8381048a1174c968fa486b30e040528f8d04423e440c78359061e0084017843308ba117cc8f8fa51f52032481282cd057e0b247d58f9904fa3e521c0c02900364cb21b1c0bb08690d661b183591f390d8e057830f0c56067c18680a51f1a00a401383131f2a0914c96991686b312b40528f8d00520084017835901920b347d5928132410d66c8f80e521cd0cde0528f8d004200bc19b430f80520c3c21e4337a8e603ac7ce93df06263e52187c0a51f1a028c07684ad09a2132c2628fa71f463e940ce806d204a0c3caa4933a861f02947c684d12c21067e0528f8d014603b40cf84ad09a2132c2628fa71f463e940ce806d204a14ac9b3419f805210d418787cb110610fc110845d08b23e447d28f9f0bb6231c3408f99033e4fc4c06430f814a3e34187832d831e281a187c0a51f1a03b4a65812e833f02947c68051014600a418782bd057e0aec7ca8f9d1f2e066c035819f0f5e409493f8fa4862b1f1caef430f804200bcc8a4263857a070e0139330833f4db4a1695de82034d9c074c30d049102c63ea8845101e1f449b681f30626098c11c82d328510296052801b306902b656986392c7a3e4c20f82cf1f49029608181010052008401780b11f2a02b406480cb061e3eac18a8fa3065a3e8419b8f9101d21a0c7cc80a5087a10d421f819f0c9e3ea2052c021005e02b406483371f2255541878fab0d063e6425a81c3019602947ce80b11f2a03fc7c7806906b20d8a19bc32d1f420c547d1830f1f56008401780ad0192032c058802906b20cdc26084b5280220349958fa71f4a3e642fe86972ade513497f989709ce55da19bc0ff1f1e06341ac83151f460c3c7d581c3004200bc05680c9019602c47ca805300d2028c0768029004e02cc9bf87d311560cdc16d86dd1f2e) (ReplayFast.packedGroup 6 0x6452059d591086e08847c880b3015e06440c68f9d0b5e3e3a059c03b1f52564421b82211f2202cc7cc8ad303ea24047ce827d096a3e9418ac45d103d07d602995910142207440c936d29b608ecb018fa303d63e4c1f18041005902ceac88437005e038c9f399151f2e0afc7ce81f5062602ca0fad3490ff2210c3fa886d01c60284017831703ea241c18a838a83eb0ee49a487f526ae07cc1bc81f4862f028401787f7070a0c567c78355076215a42c283171f450b0e22484b103a63154b8c424d84423e4405089011f3a4c747cd4137855212c422486312e3221f4431936d28c502a605482211f22063c154805300763ea4569959108a64f0c7d3881f3236116409b84b5095e3eac7d194710cb23e74c358880826f0aa4029928c81530aa401d8fa900da02a40068fa307c6132c229971910fa4db4a16823a807709347d5803b1f42117c052d5f9003e017a01dc03b1f325e9c0e18fa5204a08847c880a51f1a003e258818f028e111c2968137001e63ca126c03b1f325e9c0e18fa5204a08847c880a51f1a063c02884b5049a3e840a398ff0a5a3cca09bc147088e04da126c45f2776117c12681c31f4a409425a80a51f1a014401d8f992f4e08847c8818f08be176427088c903863e94a85955884c7117c3289533087500eeac8826300763eaa131c1c31f4a08847c8802f27e206ec7d099071f4500eec7794ad1f3e070c7d282211f22117c7d0803b320e3e9ca348fa2849b207c7d341c388ce247a0ddc4cf2825067e7c8802f032606347d38f8f099a644c2c285c8827308847c880a10bb24efc7d34137831e14b44c6410184423e4425884d51f4e58342ec971881d33e8405d8f9501d23e4c09c8fab05b23ea4195806081d30aa402a9025095a107c7d584cf09aa3e8c7d3806d07b25834b3287af10c6149c21240b3814a3e32058cf9915a6134c2658fab1f46091c0fc82011f263e5c12a9346815b17dc31340a5814251fa051c0eb250d0286014819f1f4202b47c78105020e028425684bf097a12dc2588fab1f4e3e8c7d2858509121204356871f0eea59d4275891e8143281c05080b11f5602cc0748fa703860c540528f8d014603b40c783588163006c05892cb1f3102c60cf8fa102023e5431c80e91f4e02840e18315014a3e340518685065a02c2050c31502023e540cf8fa1014a3e34051824d0142098c7d5863926323e7415f82c51f323e5c34287f326923e943fe88692ae638bc7d185cb1f3d0286063831502023e540748fa7033e3e840528f8d01da02848128ad31f4a3e6419b82c1057604dc7d58f970f9218e40dd4263862a04047ca80a51f1a028c07682cd058e3e747cb819b06261eaa126c31502023e540748fa7015a3e3c0528f8d014603b42c28fa300da09341318fab059a3e740cd93da84c709340568f8f01d23e9c2c28fa30ad20c540808f95033e3e840528f8d014618e498c93e91f3a1a7c1628f96849b031c18a80e91f4e02947c680ed014240945698fa51f320cdc16082bb026e3eac7cb87c310da09320fad3ab05060b8a080c1f502020af47cc8ad3014a3e341648f9d033655e2126c0ad1f1e067c7d085690b0a23fc7d14101814a3e340cf8fa10a5a07d415e8f9915a602947c682c91f3a066c1618f9700d6028c0768027020107d60748fa7015a3e3c0838105014a3e3405180ed0042009c01781c3062a07d47d58ee50166135412680c9061a4d9c0c7819b1f223e743bd940d0b9e057c0ee83b283eb098c0fa4315833e3e8405296c684c702b47c78107033e3e840528029003600840138245048e34a43238fa911520b647cc422d899a31fa0fac0e91f4e00840178fa5098e11ca0e1c021005e032c81280c9098e3e92074c02703863e540fa82c92662070c7ca81f5059202947c6819d033e3e8429b80ad1f1e041c08280a301da009ca2087cb10d203a49b3806b00da003c7cb8fa3085a0d9c31596df049a1acc19a871e81d3009c07441f583863e540138f9d03ea08b45698f99057a03a6074862b048d08b67ce822d033e3e8407680a51f1a07d4a2087cb10d21f140e18f95033a14dc0568f8f020a0144051802726ce643c0078f97085a0b0c31580b3049a3eac19f87470ed626ca116c19f1f4203b40528f8d03ea51043e588690f8a070c7ca819d0a6e0144051822d26ce643c9e9422d815a3e3c0838ad31f320af4c42862b01d107d60e18f9504c63e64569830d014a3e340ce8027049255e412241c3814a3e340e18313062a3e720e1c1c31f32067c7d081f51f5618e411680a51f1a067429b80a301da03a48f49366862b070c7cc819f1f4207d47d58639045a1684017830d1f360f0c1da978f06a108b60cf8fa1014a3e3407682bb057e3e5c7ce8313062a51020fac1c31f3202947c6819d033e3e8429b80ad1f1e028c076802f058208b4059936703ea0c341898f911f3a0f1c07383ad02ae077a059c0ad1f1e00a4013806b00da3e5c0598fa283eb070c7cc82c1045a02947c6819d033e3e8429b80a301da4cec9b3984b06264ddc7ce41c3814a3e340ce819f1f4214dc05180ed15a608847c881f51f56070c1acc1472675070e013806b00da3e5c7d181c306731ac4c4741f595a602947c6819d033e3e8429b80a30c721a1405841c3815a3e3c0cf8fa1014a3e34076835506ce3e74189944110825302059c4cf0d62)))) (q (q (ReplayFast.packedGroup 6 0x18ac0548fa101623eac01d8fa92b22028401780e91f4a132494280c91f3e0b2c16382cd088a3e547cb8f9d04a6232cb1940e9826e028c31580a91f4202c47d5803b1f52564401784b1089203a416580c9099e04047d1887d07b2636209bc0a30c5602a47d080b11f5600ec7d49591014202e407180e51f323e942588449026e3e5432d813904aa3e4c7cd8041261e07e4190802d1dca54fc1e983e91f3e109c7d18863321904e605180b11f5604dc7ca865b0caa00ec7d480e31f3203947d280a91f42112425882211f2200bcc8d8f8d02725c6444087931202649c7ce413781523e8401d8fa901ca3e9422484b101c63e6406580bb0172028c315959104423e4440482a9047a04da051c0a91f4200ec7d4959104423e440cf8f950c62028c05c80bb0196038c07288091f323e9409b82a90962112411ec13928ae606a051c0a91f4200ec7d4819f1f2a18c40588fab2b2208847c8802f01d2028c7cc40e99f2a02a40588fab00763ea4ac8802f04a608f406484c901d23e9211ec03b1f52094c0548fa10c6202c47d582211f220b1c1668f971f3a08f49a441bb81523e840588fab00763ea4ac882211f2200bc051c0a3058206ec7d280c91f464094258844909aa0f647d384270bb2218c43e84dd2ab208ee0218058833f02c47d582211f220b2cb1195811c324c2cc948f97003a3e4c02c806b01523e8402a803b1f52032c07180e51f323e94153828504aa12c49b040a980763ea40588fab27e23e640cf824d1f2609541108f91047622043c989011f3a02a4269802f26d210ea126c0a900763ea40588fab27e23e640cf80b909a608847c8930b1f2a094c11d88810f2624041268f9d1f1a647c21d423b815200ec7d480b11f564fc47cc819f01ca3e94569827d31ed02a601d8fa901623eac9f88f99033e03947d28ad32b220284315865d1f2a0aa412980a9103a20849b68883047607ac0f68f93008200b413ec3db07c63e7c7d1844f2ff902a60588fab27e23e6401d8fa90cba3e54129819f01ca3e941108f91049a3e342ed80a8847f01049da419f81623eac9f88f9909a600ec7d4959104423e4401780c9054a0b2c16382cd1f2a3e5c7ce825303e6067c315823b047b4db440e8900833f08847c880b11f560b347ce8191058e3e5c03593f11f3200ec7d482cb1f2a094c02982a515a602cc7d28901103222c42578fa307c663da058c03b1f52564405080b10c5618bc3168f951f4256047cb80b31f4a409425a823d1f2601040fc930b005a02e41e983db07c6067c7cf8fa3087e63ea11ec03b1f5202c43168fa10c5e3e54315823d01725204123423d80763ea4058862b0c5a3e840598fa5096a40943178f952b023e5c159959104423e44017819f087e11647cf85db09c6584c44084cb0f264f7c7cc825505ad067e02e953331f902ce07286d8816300ec7d480b101663e94942819f1f2a08f47c98251310d08f60598fa501623e8425f803b1f524a147cf844507aa109c4339321033e3e5415b823d01ca0b3c7cc81f51f2e4d2447d8f9b1f1a0c4c7ce82bf267908f6072803b1f5208f4aef825304a23e5c7cc8f9303eb0aec9cd419f83ea275c0588fa1097e00ec7d480b31f4a4a147cf844507aa109c43480e500aa08847c895811f2e0acc11f99290f6a2b4c7cc82bd2afe091c0cf940905c908feac08f9700763ea4b5096971f320a747c98255050a2db20fac0b11f4212fc01d8fa901663e949428f9f088a0f54213886300aa1b24ac882211f220284017866503ea01040fc802d0bfe198437787491f1a4e14c1c9311031e3e647cb8f9d15a6643a0fac6c9007602c43328fa1097e3ea40598fa5250a3e7c22283d5084e218c02a82211f223e4c2f9819f1c6660e47cc8ad304aa2524c9482ad0f5d067e01d8fa901663e9494298df1f2602c47d084bf1f3e11141ea842710c24d5c0729591005e3e5cb1881ef27be0af42618fa305ca0a0c79340b38166275c0588fa100763ea42249025097e0154ac882211f2263fc43e888310c6109c21583d90a4e14b47d18fa71f1a067c26684370f6902ce0588fa100763ea416c8f9901c6112481284bf0d9256441108f91005e19949ef98ff10fa218c213842b07b2149c6208fa2816300ec7d480b3017613142658fa51f4602c47cc81f508664a4c0318f9f095655642f998df089e390a0fac0b3098a3e941108f9109a23e9c2ec85e71e7d02c605984cb1f4601b41108f9109a23e9c0c984c51f4a176481284ad01760ab40588c05128e10cc27080632ab102c616880bb018e00ec7d4825304aa3e547c980b108661ec2059c03b1f52564405080b303ea3e6412982551f2a3e4c02081f9005a0f6c1f3983e83eb02cc01d8fa92b2210dc1108f91005e038c9f3991527be3e5c15f8f9500d607cc47d8f9d00a6105c7c6819108ba0c4c7d2823f204a4db4a5440b3ab2200bc0598f9503ea3e6407193de83eb02cc7ca97e304423e440fa8fa708523e740c883bb062a3e9425a8fa51292251c98b41f5ab2210dc1108f9103ea10a47ce41f589821dac48086db10d62062059d591086e08847c880b31f4e064c13e8f9d05b63e6456981f512010b6e0598fa704fa3e743b582211f22064c2609591086e00bc07193e71f2e4d2416d87fd204a211c7d297ff0d3e510a13ec4c100763ea4ac882211f2200bca578f99057e) (ReplayFast.packedGroup 6 0x5ae258ac06926a9137e21f84de95034c940174a29950228a458a4f3ba3423fec14391a89c8f17ac10c8e469a27344c2d68cf29ddf3bbc79d4f95a77e0d127c9c03f31491a7634e8b891f23085c10c8c24851316dc01782891d413e3e91997db23b13e361c589f9022a28ca524cf8d1f1e292429f8a3e9f1f15042ac8d7a9f1b28f46af854d1ad53daec72802e9ed347f4819828724253d8e76494f49e6b0ebc90b4f33aa76091a78cc2e32405398e03582a70f5d29be5358e630a8e29ba779c707060d20364068f669db301ac03390089d7b4e2c12d4eaf84e25e0a748d5032dc1396e5358a9b1cb6157477b4e8b8a4e14ac88c4c538d8a1b0c6294e778432588433897f09ce7133caf845bb8e8e16ec3c043a9875256b2723c6710c29390e39985a525d91bbe1bb86ef077d32de3b08763196d38ce1bb948b2e112cde3918b369c5f06b40b24e27a5ca53f270bc7212c6936f65dc8dbc9c031a24b164deb9dae1afc73d4ced8bde3602626cb1b198a043c5304b39899e120258ec2cd07652bf635f8cda951b2bf45468b39021e33ba587c029003e049a586cdc70d8637a2580c6e3297d2bfea048c4c952f053454b937c950328a457f490b80d215ac25c890a94532c3458e838316010e161c28a81022a28a257dc48f095e2c3a40ec1152fea207251aca3515f604440878cec946b2a2c4fd811514691906396864086a30d4455f4b0d86f20ddc5864d558e3600ea517c219145d34ee0de8da49a631c6c17d8c4c9a5f15647394ce19baa2c4c08a8cba88af189c22b862299b35ba43ee4b4f9ec61af47ac4aa985020a7215ac2b50562471a453c8a71c4e2d3c0de8aa8998f2aac53081c513f1330e7a496d916b531fe18f83ae98bb05ac7604c599a5e34c262ac3830ee13146691873d1b59310691c92de91970634465400f81aa003a09ac14702692fae39a97a096db19ec745428f8eba0a3a27cc4b72c49106e246841a81d703ac27c483f896220fa5aec5d3076d12a62ef84a885c303ac1704b338bfa625a58cc4c32a312bc6267978c95a70514be84a698a4e5f2223ac16b2f5105ee0bd847494cf019cc2c41678352059a52fc0df316129563ae9778949b0e94acb46fb8ec21bea474c04b11d128e626691ea945f1af470b47078e4a1c1a503c0d3297927de0cb8ef2851f1c9c147498d8e4e3142480c58b2f7523fe2c3975e8f2f1e5c79748fb8d6a1aec26996b691f308ac9de822e91b7036ca6a48d981b6597218dc5850635232e06698da91930654c4141838356551a050c1ad01f2060c05048c78b0a4a9a462c14728891116222990088a71c4c38d845291530b2412548a7914e06fc0e48b18914f27dc52f48478b4e211a438c3692ec26122435c7412e2e5854b1682cb261d219e3458758908f07148a04843ad465ecc9d4420b8486082a420c747301e0bdc1d19726904305346aa481f8bd6360240ec11502e52066bb88815a0aa23ba407cf35029a2d72406cf5d0d963d8227cc4c909f1202612792be852301e440a82908fff085410b8d148ffb1b7ca5f47f98bfa180414047f78d8e235a3facebd0ab22a723f9c6bb0d6a1fbe16386f48fab1f1c2a48c588f8f1f1c2a685591c8d1f1e533853f14d1153e757854e8f6701ac9b846358c6a3ebc7d947abaf36547a01dc33f06820b2401d47a5a38e0d5c8e646f388da330c35146efa5e20c6236ec7310db71c849c74257841a095a36cc2190c251a8601a83fd308601f2309c72711ca1d9c45c882d0c251a6e362821d116a2094309d8bf0c251a162f486ff0d0756ac35b46818e4e3a4232ec3790ee119660c781ce8ca30524a25464f829250f2323c64d2c4519163a285bf0dd21df2321c66f0e5a4d8a1aec90f106e226462e835c820312ec080463b9f76448a31ac0771f5e439414590f88c23331c1fc8cc88bff0a2c143919e8b9f12c499745b7966616dc0888115145d16de542810f19cd16d6149823e8b6712f42eb8527084a62f42b145af8e8a1e022d5c377070638022c4c4c3090114e625c85d70b6114d60a4944b264650f2297c4b92aa113ae3ca87050c21139e13898cb14b65d9a270d711118a3602256c0f902c511d607c81a102c511ce022809488a7528421c444f9d6234ea224c6bb0542133caf943e784320f9c185443786ce57aa219c04100bd10a613882a087d70fac2434427916a2094ae48612883f0bbc9b1441d87f2598a20bc70524d90f9ead38614876f5f84aeb8f1c823f00a400f811e87170e2c088811315f10e2e59a810f19d50e161c28b2d021e33821c2c11102262bc21c0c4c3093e12121acc075099a5592144c359050e0a248d2849323510d661ac828b23da124c8f74359a33e124c8d0435196b6043c69243379dce169c78c43359e3a619479a432d9e7e16947af432b8342626a18dc1ad09d90c5e17b93a4862b1d0c16dd607067d0b66389950085af4ab4c0442cf863614ac46f42b784e21aea142c47b0d7509f63b0872519b1093638d8713067908f61669568830303e40c04221a18e05b47db41bb947229541bf83831499067e25980d1091e15ac0a887d70fa621cc3d2846f000a01f209cc1ab272104de06a949482030f5caa640e98b1e4b12058c6ed0dea133c35d40a983f254fa051c43f255102862bd816280774c0c123402f814618ac09b802f03763e62017c1370146)) (q (ReplayFast.packedGroup 6 0x4c2c22c81f92b2260dc4fd8749025602a4a0286610e3e143c288812f067e010402c830f250a179c2328759201104be23298370082016405c81f92b2227ec985874908b202a409786510cc21c7c0838511250a502cc1b804100b202e49859335280a4c947f3818903f22384b058b2091c31b7ca0685e723122d42328d8370082016405c930b0e9256440fc80a909133a9c199c5f5045d04be02081f92b2260dc4fd805901724c2c3a480a9025e3a9c2fa982e825f01040fc846508b2564402c80b901764c2cc1b874913f60dd41f09033091202a4076819b0c56032c18693252816501421f81090ca2238438c81070a2219840c4960b0dbe50340978fd1066623fe0a289f8866700bc82c90a7033e42aa097c19b11fe066c097852d028e0cca470c62b061a5644694953b0ff2503c1aa828311c2281c0a38be6940f066c29688ff06670ccc83848ff828a04ba470c05111c23fac809902300da281a470c19b00a223848be906f231a0aac0188afa91c3019c0288a07298e424a244d60f0f0e313c47f9499319a1222328c4650082016405c930b021240ccc1b874903f256444fd83e10152066c1869325280a116425a84b10ca23d047cd9193205653148574651895e12c48539023231a05c432893a311c12c8614f937293f70bec8f449f78efe17423f3cfa900aa12c409787e710c661c48659043223627dc87d47e78fd2512c86b90d501ae398a32fcb1f165214fc590412fa3d604ba32dc53f0aa22f6a271cb590d7e2c9a197c16b033d09860fc9685045d065e0288055220504ce900852d21fd04260cb959108b24a140209405281660dc02c9325061a032c0c484e3066204cc0848fa9065e23840a18fd50f8a1fa40e689ef04c214b41dd920a865f451c8c78fef02de0514c3d4109887e11640cb84e300824a14a02940b264a5644198813301de062402c80cb306e1d241869335065e1d6405481090e32143c3308f410cb6451c8c79195032a468232dc18f11c2050c3e287e91faa27ec92f81ce826707e486691071f7e43840c6814902660eec88e933522210cc602098370e9207e419880a9020647b2271d405264a0624942905b20e600bc0b684e3208a439c84c44e3b0fa42a2130d11d0a5a48d20cbc459008207e4c1b805901724c2c0cb8655026a08ba0cbd685227d01ee7168bb51c71003e942800f00f644bc94290e7245d04ce0b5803128461f9a03dc04103f208bc09982cb261e07e470c86550c56196ca058483087e11648f7800f09c612c40208409081e01ec0398d311f4604d432f9049225a442c867826101ae21843d081971f820a5ca534197806205bcaa9407b882210240fc81331c3218aca058483087e11648f7800f09c612c47b4807100de065c824912d221643f48678fc104c2035c018828702de01ec430419780820084165930f03f2386431588a32a8a439c1988ee50a2615a48fc8fa12302483c90380d50562065a7d0c0d7054e48ac0cbc06f00ca01c4258805504c22184431886d0f5e13e42479021032e3f627b4c40902660b2c98781f91c321954a05848308b2003c27180411a6256ec8bc84091c32195431582cb0962015421f912d221643f47d1813500da098406b82a7219e218c3d7818b2262065c26a85d10ef64482099c04103f260dc8918132890707e40208f411ed260e412280c7045e0f742414f6987ba07e402091232b02091c063822f0907103cbc184829e830f7402081f91e8201d4165930f1d923e84207913e89c744a48739226885712d4271400fb06e47bc22c9285087e01040fc830d001e42e492181450a5a307411787cb0812103c43497b1249a01d47a08d311f363e84b4297832d7e091a007c1f90082003c099d835048d003e21f862b1ed2003c3e588690855003e186800f23de501483a80ef028a14b40994f69801e1164a029190826b102403895bb020e34a2007d1ef08b24a1421f818f1ed2003c18690332b0218ac09a88e10f961f1443487e923f619440b4817120520a5c9a751fb8c5610aa09ad0ad096204d48f5c52d282940cea059373008240cc02c442b896210aa819c0d9053d003e0fc9839270a091498882a5059647ac06a818f00a2176c00791fb246e492c03583bb096a4c54b1c4f69831e47bc22c928503f242e4921814301de14b47b49839270a09148fe9213054a0b2c03580d3267612fc92b4f69a50a10fc22c92430a5a47bc85c968b0f9621a4bd8924d00820c34a058059264a02e4819930b298e1d241418f692c1e1e1a8f7d83723de03f417d81f90082016405c91ed261547be02091ef00b110ae296842aa3d747ac90651ef808207e405a91e8a3db54ec11751eb801e484a8f4d5bb045d448e891913ea34314b4199513f80825042891d68508b256c2873c329306d2c0658087f2809b5a340268626a1cb0adc26794f0a193011c11745618ac2152454c5069957e0d446fa8e391a4a34ec7b35025ab323b426fcc75d0ec637e2804d2611e923c4429d8edc9ff71b0c75f4faf83e60abc1324fab8c0a09bc35b4fa99f5206540c7819b227d3ea67d4818d032e436a7d4d0c921853e9e138829e9f4b1c9c08a96429f4700b412382450a2254ea7d0c4cf1c3257c42888ee49f3f1a24b424f9d899e5c827cdc075307256043a48ec92c1e5b7c24393e302be14440844f99907e5334a554f9780e6) (q (ReplayFast.packedGroup 6 0x37cbbf467f8f8e19fc73350ff8452352a01dc3530076148a87ec0c3306543ee397872d19ed43e6c7b94610ef9439ebc1945921c71b9424042bdab020af2702ce051bd5437e3a38f952b894376aea81dd079d436e57e8d1ea1b31cbc66f5075a09219d483a50d783620d12867d0cf0cea5f5a86ace690d7e3912867cf5b0d7e3a82827c40d209d431e20a86209cc3431c730479d8f3a2faa866c5912965432e17b98228d832af43608a1ca193336c68f846d1a0d08a611490af8b26369a824cbd30a7e2f8a733c55517a508a61148e670cea3cfc2a28f049ccf282c2af854d17b503de063843c80771c4c38d8719007603dc09d80c3035e42ba15ec247057a0a6a46dc3cd01ce0b9227bc0b9018e13da339c673177619d473346738cfe19cc6024229a09208a432dd6ff24c10e7e0c388da8487196c1cf4229a09217d4ac8866d045250243108e23289e413a114d0490bea1d2433690c9260a605c1218228a19341242fa866d0c45413e2fa8419209d431e33f8bf8a18b607c6cb50c3ab2219b4add94f90c4142be2fd8247049942ae22c800f2c292c760d58b1ca14f5dfc14f5093857a62123c3c74730161e1c1b950298e8e0eac2e08780952740a45498eb2a0eb5e7c75a854d15093c5e35f846d2f093bbe7778f16a0e35e9435c49c7816e271a82cc14d1905413e92e8d28873f2f242a28bcc86830e7c1d080c8867b0cf41a0839f29250b6e17b82db06d9289614d90c9053d1fd6b948a250a9a337a130c2610fe94126819867b17c6153450550478b262f4a821d5c509aa5a92820d0330cf62f8c819867b0a8a2fe2638d84118e23bd281cc505152d0a463638290a0673bfc2a68ab486e70bdc1d1976f068a1704b03813b06e6009cb0550298a9a14fc5415021a6f6549c9d350138b3a5a227f7c2f7301e0e8c7f5d60706891bae37586e901913f663ae88fc9b7b326479c4daf9da2154479c4d4d82865e5a1aec3832aae16940a6835c921b16944864d378b4a45025dcc1152c811b8637086e3019116ae5dc8d37177216ac6d74bb99b7a0ddc5dc8d4c9f533ea4a5f4fbb85ee06b41b64fadae4a0d12732c7232b19210e0e4884290331c8440c417582ea15d2536ca6d1fb239842a38e589c9b62443bf4ccf9c9a27247f5963b0cda39947d68fbb199d3fae7358fe79fb239842a28e589fbb0bbcb204fad8b323eb27ecc5931c9907660aa95d483ab07640ea929f1f2e05641b74fd38b821bc43c14d038b825752631c2f70746340c6318a369f8b1c9c93a4e5fa8360a6a72ace5f0a8a39527e0d6c102c60bfcc184fbf8ce2547a7ddc6d917753ede9fd94f09f5b1b0c7224fa9a55219aa7d1c1bd021e587a7d0d877209139367268e590a8229b27cfc2190bd60bb4a7f97149f37569cb514f998502623c162877e9ed31b94bc74f4184e25f6415b4e8b813656dc02380ac9c7744949d949c99c76162c7458e6113923932771d3fb0e3d3a2e2c68e3a9cbb1b7cbb54e5b874a1b9c3bf4a6f94de396a71dc7611cb9344e36f95ce9a031d8493b4c9786ce05925f3c74908792ed6771813a97030f541fe4b538d7e56525a4c10f2c812cf63b086da964304440df823720c52beec70834894c712c42124a4b8ad21202503c7610f2927ee2f583e692171b0c2f592ae8cf319e48d648e18e821d5a3f3d1ad232e19e631c91b48ccf17f436f97348cc309dc1b8450b8a16498a32bc71b0e2e1c743338c972b3d194635a86bb058e6202207c40f0c4118ee38383070e121c3ca8745cf8d1a1d4a288c68d0ea61c4c312450f96d22e021c4c389209d1226244816f02da41ca244c02f02d63fba241cb49167a16b45a94401829a3afa1f0c0712dd50e267ee817102d63f121b1d8551a263402199c6791cca19fc5ff433187b611641b1400f801e10ca197c06700da3f4a187c71f058716042668f2084c314fc76f4221993a0b4c71d41d185a6326a0cfc4af091e13749cc807e832f01ac033806d201501ee3a6807a826b14b47cc412f8a3600e4200412b81aa55c2084cda91c720ddc6fa40a99f7618ec0958fbc801f010402c80b92616003c0fc80a90c9a1954c1f40a98212098c0544109b06e010402c80b9261607e4084412b892644aa084cf9f045d02a6020805901724c2c00781f90cae60fa007c04103f25644c1b805901724c2c3a489fb0152122409598370082016405c930b0e921194ac881f913f6116405480ed07c24c94a0281090662003ca08833f0c3a5a1409a8fa31e820c3c86c90c7221e3edc8898221031a067a007c465001e5644020805901724c2c1988109025660dc3a481f913f61164a0580a901da18ac06580bb016e0c349929405250a10fc99a812f058607441308ee5020e14442e88769313e58ecb0583cf065e065c7d6903921ba430c86a8055096205bc9974197832e0eec53141979f6a065c88190c5207e43e40b885ce865f410486d91191fce05243f342c388ca120a0e8d33503a2447c82090db2232446c7dc8e8b006205c492441d18bce4cd4076830d04c23b9408385111f520ccc0e88fb522124414862832f207d07462ed83bb03a2411c8938149058507461dd82ab120a220443f88450fd60e240e881d32b662a7a199d0d721ba437c87190c3055601545258527121504be02081f9082208ba095c04100b202e498581f90666119402080590172) (ReplayFast.packedGroup 6 0x1af47ab5217ab8e1bc28c7c72326bd3b568c78ea88e17240c472888b1172185c38585eb0a3a3b52873c46d0df5415e87383dd28b13f3e7e79057005d27de2e083ac846349c4118877e84f309e496b80c3018e1b9c4fb8784a41f05940d581ad0f01438e3638ea8a0f347bc35d86b7003e438a749cf390d863a4a74fcf6b20f12a6e54d836c917f22fc74f4ae383922b8a906c6ff23d130e66f486c518712b8e0de8ae29887310c3628e2c9d4b1b0c3b34e9d9d3a3a9274fce9f0d8e3242710c7231c41482e1fc973d08390ed61b58e1f076938366d38e0ca40f023c01652018d8a32126bec60527f635f40398e3ea3fb031cbab51959dbe5c4c76b43ed8e3a0fb2758d1f91ead23f637f88fc9b6702e405d86f49afb1bb49fd86af017e4652227cd7d089e0e0c7588db2a31b1d7499c4337866e46328fdd23b23f648fc223923ca3db47b436186c5188d47ee2268443248510be1f1842f0fe547e63618ea8a3df631414d51ed98be1b1c73a45d18ba2179a8f5ca7b0d862ad28f4c7232ec537863b087631bc1468674985511cf53c969d78f24a32b180c71f92b30de9464e23c86baa32316249448468a31f0fe476e4f2b98a632343638e9a866f0cdc79585a31e11463619b8f42a31728743628ab4a313484c8f2824f238545e623c9458a2d30e447965141846e27d289fd5f10fe5449e07797c31e5d428ec8199052145443e269877ca213561c8874a9bac0e0cea537d8390c8e5e0a535ca6f14d62a6a7c6cf8d0c5e18c49144f8da3a218b48ed4ecd803e10e2058c0b10d6d3ade954864b2a0939fe07395089c8b0b1c13c4e3f8d6e1ae403a93fa985708dc6db4c0b8172030c0f04aad852630aa54dcaad0aba150c54d4aad955a152c77b433598160cd21f6c71b07d93856963986d0f01360626d8ea8866b3bd47a585ad0669302ec328c0b066935fe06393649aef0b043784d3d9002096a671c3a30b7531768c58c5d26f9332e36197de99931d3c275c8ef11e222d42754c5780e601bcac54bb98e32148a5a4c70b0a392d0e3b186da965f01cc03782a0964717bc3658d8095fb0bb45dc480b88da539c6bf94e10566202a53aca750aaa152466f4a75999614fc6644a599fbe15247224a45948a156c2a48e7e948b38fc2a28e409457156c2a48ef094472bf436d4a21abfe52b41514a038a0a4102360d5bb0c4d146628c86c1148a15346bb46c18a322af42ac854d0a321cc41998eb70e9e23bc412859b1a7a2d0a28cd1091b4e146459183330ebe1b0436e49e993da14fc4f745199c2a0ccc5978a030b261fd4398874f11de20941768bf52b4608347c68a2d0a325c7454445198e9a27a44f68e010a323b344fa4a03965e1d3470a873106661d3c47788251406315c544971d1455280e398874f11de078c3a6834d0ebe28842cc86dd0d7e27ac5118a7517ea07149c98a03041a449a510ca21223e166452c4b2f9c2a0ccc591854d0ab21cc466f8b4916552c8e2c9855f0ab23854398833316462cbc5a48ce29647157c70a87310ebe0ccc3a788ef104a166436e86bf19aa56945914b4985da2d22515c551145544de10c96ce987b06fc61e5131837a4482897c2d318e544b6150974d054544ae3af86dca253007402f5127a2d20b44127829b307245d260ad7b91766085c60a4f8d8e621d7c35e86da87173e341c58a889ca3333c728512381aa35324f2d79113c9448658d81c916a134f6ad28d1e8043008469e511f8e4e63527ddc3a11f754476393970c8857035c2154c518e5e314220bc6fd082d3aee06a8eba992f06ac64b42d98d1a0b62197c069065d0b3e39a82cea2331c9c9c6482186ce62aa404c2a9101111263b18820868f112435b4315868e0c52275c72309d5138639d84e0a19f12bcc7d47fb80a61fea853c06f31a129360618a4ca0eb0664bf2486b8d0e21aa379c6bf0de5105e3b284168a73064c29c4137832604da820c72729fd3aee258946a9b971d8cacd4af3a4726332528d2391d7527964f28af2949f293c29f855914a1293e527854d1b950e961d383a52ab53dd61c98e4c8667385419942e993b2539c4e8429985320ba2557caaf17c538462cc96888cb71cc45c843338cb6164c3fa865b0b2641d419989f90a9a2d12199c22906663844b9590491eea3b5c5448deb0ebe0e2c2944f7584520ccc708874d069e412417681231f1a3dd429f9040a09335a42ac8a46a08363b4b958fde9c232a4c33d90488b5f0e4c2d7465bb0a249842cc904106664984208865b219e19b48538e112231429e853865b8666196c8204e118b1a384288dc75f1ea54466390876705da20b4c338304a227363c2a88d68a21f52d41e750a78452429c5cc510b8452366433d8b98a21335e42a68a46a20b15145f150ff8a8a35e286ac72f0e6235ca853c6751b393f7e74386bf1e153bbeba88eee835f06c40d787809a7b00a400d8ebb309a09a40ad80c894cb299469e4db7b11a36dc7ef91368ce71cb43394337866e1694b834fc19e86157c55d4ef385da04541fc8ef29cc3052c64146738e5e1cc46ba4333866619ca3e3d0a7053519fe17698ec866719fc3e383330cda17d4311820d1cc22724390984f1f8243fa863c0db053d3f06b67882d21aa1d9a3e3c67f0b261f1a407c80f1bed399e3a2839310ee162cc16877f035a3f02730c5f5218d1f1e2ad8e6081bf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x49b46484a9b87f20fd47284a7589c62912537c3f919b529661fc8cea948b3cacbef480f96e6300cc508b888ac31584bef47d5869e0f2a2b0c6c5181a1b0c89b8c168a3f635caf144e38076147c27185608a3f00ec70087d4860308548d142bda57a3e5a126c2f71fd60db2120c2410579067e068819e8077369c2c6880f215e0c0401d8bc304990c063b0875f2eba3c6a126c6db0e5e147a01dc80f0076369a022c0451f5900ee12683010e9a291420886270e3200ea522ca590d7e3f7c2a48e689447371c66d8c5d164d17ce3b08c7c8ab71d8c3af8dd28a3f1cb478243958db61cbc3968cf71682156c75a42c385861ad2126c3950b3609321cace0f049909862fc8626849b1584700856104c21044180824d071a0e5428f85f30786288c313862930221c6438d8713293229ba511c51f060209341c68399178629d22f9c51f0ac209842088301049a0e341cc8bc30be629d2130c301049a0e6428f8bc304c117ce522829a88e71c646aa424d8ac2147c1808da7082217cc3148a9b049a288c54d85611b4e10442f9851f06022f0c5dd8a750c4e0b7c38c85fb0a4611ccaae4a7594ea23bc6fd4bbb85ee322c2848bec95370c042b08da7082216342f990af0a3e2a6c5acd5c5208648d42e44a9b9b4e158420885f3215e2f0c54d88ef0e9e4e0c3968fc0953715846d384110be60c045ac8bbb15352d662b08da7082242bc28f8a750536189c38c871316b2526253acdf30e4229d25ddc4110be60bdc64585092c0e2eea5f6c58d2e4a2eee1a287130c4d0936126862696b3302c1e74a9b85ee5494ac08a9a95fb189c232862294eb600446b42619c0a5f7c1304a6f9e3e006c8f74907849e241a522c6270bf63cb2026cea700990936c08824c94471d1cb5282c13121281e3a38e4c84170be4105433b9d1e4efc19d49c98e42639a28fc0ad1b4e1034c648301083217dc407851f1a51203e6e18da68cc70e64b52904320524374372455594de198a1adc35b140e341a180c3010b36383c18044e3882217ca1adcc210d8e336a180c35b20920d6c1808bc309c63b5c6f5912a89c71cc41808bc30aaa1d3c477882509c65c7486d4555ae520c042aa8bc3101d15562aa8b58901f1cc457e4707b0b61b6a2adc1151c2d15565e1912a860315545e180ad06b632ac6b4969506021a246ce872d161204541f7855b24fe33cc59d455b9c2e1c1cbf9455586b649845e187310e9e23bc41280ad06b6155417689c93032288c679838b24fd15565e187310e9e23bc41b969506021a24056841314de346c5c28af9046e155467991ef0b1632ec12e8d07029a49322aaccdb15f23a2c61086c700f23db436d4347a0aa32ca180c30106b6352c2aa8d6886030d6c7118bc30e621d3c47788370e9a5a5434980ad06b64b4cc3485f70ab62914679858b06020d1c187825d24fe203c6704a458ab62f0c398874f11de20941ad89c93012288e632971d15cd27265e9971d15ad156e53a835b9786164c1ad8411015a27242f990ff0ab52726398835b08222f0c3a788ef104a272439884110b1a02b45e18d1f1a0a288a4e4c6270e325c6a2f9c6890be51fde3b0875f17d91a5607182a28ab71c846a992951b1a1fdc3a7435b8b2635142c98a4517861cc43a788ef0ab61d34b15841923de27242c98e53106e447c12e8f452d2a09c43498de706b61a547a549c98b2633323fbc6bf1fcd156e2c98bc31776156c6a5855b13921c84398874f11de31143fb8a449777164c5dd8bc3199a363c398874f11de2094c04928d184d4a6e3a788ef104a606438486daa52b1cb43988d8a984f4a542ad89c90dba309a94acc2f0dba1d842c68c78a51b2cecc048c8497db16345f64bbb8b262fe42ad8bbaa50f33c40a68aeea4ff5904b1b82ef1a6549de1c983cf25765dcca6c4fe7843623ba407c35b101e4932666cccd0ab661822b0c5611fcd198e3318692a4e709c41a352718b8203222d5c44f0b56108c5324cf3b18e01242144ccd99e61524666526d842a2fd26e1d695015a1d346e1524da9d60d8417a8caa848356041208e5e9f5b47bc23980b90501314e7d6836c8a1356042844c0d8d861b146144b6b98a62daa5b1c72b0eba4e0c36d88ef16d659a43618b62978719b4b4a833296d72dac3638bc28f2f06743cb41d183a2303213fd325038612aa13cc27904fd48d63a380c3075639327fcd32528160a7a7d7d3591f5d3ea6249848d1ff130c656c8bc700f22dc20e8c1d11c712cce3368b331861198e2fb87450dbe198c7d446e58dce1b940644299808e0a62689c7450dbe344c3bf9235286919ae2fe87450dbe48ec3fe92890cd53c1e7838bfea47f55f47cc439b873656b274ace952ef639f291ecea10d863d3a91dc6df307262b291bc25d1d6f11aca2c4b3b98661b1c6ad46958dbe1a54537973e965b2cec59585051659196e397865a8cc75e0ca8286893072198a34aceb70d2948d626687fca4671b0c73d4b3b8a0213fc59d490b87f2242a915c6c31ab53c1e3618bc49b3f3c1c6bd87391b3d3c1e39d873d1e0d3736b4a80ad1b8710443494a09941215345ee4c378ec21d8c61b441d8e9e1b6c47787610e0a1d8c6f088b51b9a10746e152278cda521c1994fd3818603141ce8fd2a1c7438c64d49f78dbe62b46898c6904d627da187c7450bfa344c18787fca403480479c521b9ec2) (ReplayFast.packedGroup 6 0x86c28c872d2ee2446447788f511ee1d843ed88c310a2070437f810d29ca4bbc3fd86410c7e015425f801710d2151421246ff9606163458341c18ec61d846178d63184a2d720dbc7210eba29541bf927b036e07044e488f3055a1304ad046fd8e42332437f86fd2b192e9e3618ef286b723c4390835b19d52e5ec508b3d189520563908cbd195e20543a74b838eba1e525aecddf0b1a373a5a1d8a115bd1a8e3518d149667628461b91190db61cbc6374b0d8d8a1b0c60b4aef9c2e1bf438496409537182454d481f8ce2207a300c6091d39082e300820a94f3180c8c942d985b2173a144c123051128263af8f1683ab13540ea49d38e4e5cb24ccc761293502d605a90dc91a30f5c867487188ca42aa3fbc39921bd19fe3a38fee8cc71c9c7cf438582d20e1232dc2f91a6116ee03888708ac30374853455995b61b1451644278b2e402220ed0930689086e21384e3082e086c2cd9261084e138c20b85970435105e3a682290666597c1a3d23b1665086e21384e30cfe086c20e8f07068e13ac20b86db0e5e2f8a224cee504990d1e271841d1e0e109c10d95c50b425a9482183990cfe40a42dd865b068e378c36d87210e021cbc5ae8acf08922e8a20ec42704365a9433f84e3083a15642758561313a1564c284561ad121a8c58686df04320bbc321923c8ab31074213821b2b8a1684b529043073219fc27190290b760d1c2ac85608cb7198c039801923dd1586c4e8721196e1b6c380872f16ba32d42248aee8ab31b0cb4489990cc51076213821b0cfe138c20e8dbc89d7410cae294772a4a3eecaea826924ee0a8a20ed5c50b42410cb528399205216ec1a3841d1bc21c8436d87010e5e2d746eb8449167d1076b4489d30cc50d1ea3b952521ba3e5a10dc67f084e138c20e83471e0e086c2b084178ec62ea210dcf0707262f4c10d8b970ebe158210dcf070e621d3c477821b0fee1b7210dc721043628221a3c4270cfe10742ac83470432105c275922b0c2513ae213867f083a15641a3821917e90d1e32d84270cfe10742ac985b0d461c843a788ef09d60d1c2c68cb70db513ae2a88cd507f213aa32dc4e3084e19fc1c98bd32d1210742ac989d09c6109c33f839317a6347c3af96890e0d156627185591b5e16346f0865b21aa1b6a32dc4e319323a4a2acc39317a65a246cc912b1ea5107633f842709c6156420e45618cb61b6a20ecf070ac223442c9865b083923465c2874d072648e42c58bd3188a1b245f78b99178a2f8c60385ed11a115867838b831726309c3988b43174d156621384e30ab2158453c95d70e9e23bc10c882526f62c34c4e4bbba0aa32c253cc5590d461584271859330b61072351c6c319b510762c5841c8ac3156433f84270e9a138c1c985610b162f4c5dd96890d921a8c10c8bf70d1e29e25fbc3932472302a351cd1f0bda33ec68390c90a0a1a8caed96f88ab3138c213867f1a2a309c86a874f11de164c412872117ee41542ac4c458f0616fc2e095d50fa9309e3a683930ac248e42c58bbb0d922f4c74d8d991dfe3c8c7a988d10bde3d3c605c6451a0616ba5e9c2711fca5ac25ddc39324725c1463487831fa616fcaea467f89c619fc7958bbb313a2f06c508b6e97772e147958b7e917f2eec5be872f117d2eee10b8c2096ff3084549c217171129e61a791b2917f2cf45bf467f884e138c33f882117fe138c7958d151bd2372c10a8c8c90435714b5287472a4a2084645467f89c643545ff8d151e564a6c6464561869e628a2accdd10a7e375a213c4e30ac222fc21383330cfe28c45dd867b152629e42ac4a93884e2eec33d84e30ac228c433f8333117e1d345498559a20a15625ddc4e3084e19fc79c8545155d2a4eac8967104e2631c16f801f2cbe17f4bb590e5181a1b841c8815d06dd19fe21388bf09c6164c2cb8a310eba2a4c33d910b17a62b5c783867e9527164c2718a928abf387436d44278abe109c45f88b5313a303a45ac6c31d55157e21384e31eb115666f38b6d17f1109e2ac859b084e2f0445f88b519962eec2a8855e916b2f0461344278ab2166c27185610ab229e4b448bc1270623bc45a88bf184e109c9c188ef0eba302a613c4e31b5d29e6b3884292a2201bc04581d90722439438d93fb02ae541a213cbc5043258bc2138a79022639e25e0c5970ab1157e6e28b6d1781156627185592fbe3a4c2af91ea984b09c4c63801b003e1634606871b2eca541a606c2b721ca12025f6c6c3234115662c988bf09c615645f6838b2e15302e36197ca8ab3138c395875d0db647ac2ac8ed097ef2c348128b5497db3c1cbef4bbb9b7e2db45de4b7387f233ba45fc8bf1a4d2d8eb7b86da94132fdc2a88bd0917f138c3a69523117d07661388f4106de5c1426781d8917f282445f4a4584e253c470f86e1016128266658cda917f138c68a456189c615845228a0916c622fc11498a1313a2dca5c4c417241a1b6a5b1ca091a4d0d6e2c6835a94eb1b0c8f6970b022a2b7a522c4e31eb228262b0822914e915862718561141228c65188f5894131d744078a090e9a548cbf5910a94133cac3a695230eba282439082d72215203e7048c8c8ac3138c390856116d65b9c407456189c629142b088bf1f222d8cc508d2696c7105c3098c248ac3138c522938311de20942b04a4596c629145c44b6396c6203a5c4cd191b36)) (q (ReplayFast.packedGroup 6 0x29e4037984914a2387c1d286e508ee1ae218ec2712ce210a453c806f011e612452891fd0ac10c3e13883b4860709dc52841b7836e31c2167c6c51841090e429936e843f09c4a7690e52a720e420dbc5950c1206da10dc2712ed61b8c1da41b7843619ec0db8bc48437086c00b820d17ea005c106922b18ed086e66d81b7836e105c10d81b70d86005c1068721221628c43ae8e98843754840dbc6c3002e08345c4415388d656fa00bc4e3002e40ca086d265105e0b3a022c045225902ae1fc851c802f043405580170436087c0a9989d0b1a2fcc1814153802e08a4055821f3142086c0db810d184a16340a9421f8156336a0dbc0ab036e005c10d821f313a090c3b1830384521b6c3978bbe848737142a28dc0843f33542a28cd2843706dc05584e31d26151474341b78b2604320a9cc490e5e2e5a086c10d0156005c11481530dfa06dc10f8cd10aa233520a9cbed021b0434055801704521d3410d865f02a6087ec4e8aef022a2ef20a9c6bd1cf214fc742410d8156005c11484e3021a054c17b821f1e56090c18198a115de04546234303863a2de2121cb4315d5087ec63950729da006c0d581f682a708a40a986fd036e086c57781151b7e1d8c36d872f1cdd086e668853f19a506de5758b1f0a362bba0a9c229164e1a8c73d8dc71d56575c08a8fdc821b1a5c05580170452086c271872b2fbe4e0c36288f710a2043417b8153036e087c5b58a75182d087ea76979d2ce1070608a830b0c1e5b420dbce03197e0454b858bae82a7086c58b8adf29da59c41ba82d10f31043600b8229270623dc42888ef106e2094bef86c50156086c0868a231c0632fc97e8db0821b4e0c47b885111de209458b8b1115d64e9c76092e116da4dec069881a8157054c0558017021a0e8c17b81b70b1a164c0e0821f06da052c2a2858d04861d843af8ee884871b0c114858d313a1c8436d88330e024b8c5f0926917b1087e3618229313a0e8c17b87211e361b6c1b687010e5e0edc7308be08383054c3618017045206dc2c9858d314262740558c25038215145b341c198d631e43978b3c836f1b0c00b8229036e347c3af86db0e5e33ea0dbc6c3002e08a45c48153015630942c688be82a7054c00b82290d866284c4e80ab021a1da437e83ef07f22a6c5b2824305ee0e8c1b5826929da0db4c6e8747045240a4671926702c657bc7628c5300524a3c1ca864d08d1054e00b86c30452296437e410d802e02ac1148153036e005c11486c32fbe0d5439098a118ee2bbc37e821f07e216340e08c251e621b6c419872f119a2d1c4d88f0f1dda043440541c18b1a6284bef85f3060506de36197df16c61d842c68d0a82a7005c11481b704521b0cbef989d0dfa0fe45eb40ab8382054c05586c3002e08a4390989d0b1a378c36d87010e5e2f845d18acf20b22f620e0c153002e08a43618c77313a070405587210dfa0fe4305855b0db620cc4668bd104861c043a387210ba6162c1db846d0a0e49e20e0c017068e054e05580170452347c65c81530d8608a439086db0e021cbc2c68cb519e24a1c64141538d862cdc36d83f921b102ae1ad86c302a662740e0801704521bf457783ef07f20fd41f8810b015616342c9830f0ec6206436d872f0a461c64689907916823b9c12e8400861f08a42c6989d061e1d845d2430f95de042c37e83ef0db6446439785230e3a0c3c6ec40ab802e08a45778c770426087c14186970e422e843b186db0ece20f4b5d8acd021e0434121872f0ba6162c2b183b7111e05349ab878b1d7e02ac132435b82a60d1c00b434d8bfa34a21a3c6c3313a08a4bef83470b1a37942af43478d8608a437e83f92fbe2f5a0a9c0170452054c36187210dfa0fe41a683470ec61b6c3b387030e5e20f42c690fb315209749438360868f0d1c11486db0e5e32d21a6ccb30ec6436436d41538d86054c3b197df16c50d1e2c68cb68383005c11481c10d8662745bf41c1802e08a45c281c1068e1b0c2c685931a262cca1a3c0170452628436186fd07f22d920e0c2290d8662840e0876306076284bef93090db50706bef8c3a836f1b0cbef8b730df9054ebef8cbc802f06dc0a980170cf6086c28c81c10e621d3c47788f7104a214489b8303063a10a4b3880dd05a24fe41bd83bc863b19ec60b8b0d15250c0e27187210d462eea0e0cca1245662720dbc153002e086c69c87310cf632fcac2913682a71b0c00b867b0dfa0fe45c497df313a086c28c84e30e9a0d2c0a987310dba1d3c7c481b70d1e0d341ad8e5d13ed06de361867b0436146440a8f91184a33ba0a9c21b0a32138c6098ca3184a327c3b1870680f709747364017978a086c28c869709c61b0c00b866f00f62b5c5cc8c05068e303c4a48947036d005e0e086c306fa31dc109821f2fbe1bf457783f907ea0fc43058303097e005c39886dd0e9e1d843b188ed105e0c740a986410b1a164c5f44641979a162c5e54017843e086c28c8b9d171e16342c9866b002e2e5225fcacd158e163436e876115a10df610d81c10a322e3410d8ac90d86628436e8ba716c21d8c5d88c25173d070610d86c316ee1bf41fc874d16ea2dec36e859303810dee1ba970482a71cc43a788f710a223bc41287db31824e4ca7292ef0f221e3c1be837b0f261f4c0a9935129c50d3610d874d198a07060f1834d13ca3df200bc2133142) (q (ReplayFast.packedGroup 6 0x67e0b6914a81bb03948ea84b301ba21ec43687a1033e0a1e07191c8833f03948ea82ab054e47348e380d91ffe067c19891ce833f59f47b285690ad605a464b914a81bb2ea407291d5019613742478fff01ba5c648e44001800203647ff413797520394b8c91d4800303948ea91d709662ea40658067000243c4028819d11621ed443c88ad09ba122c24791d3251215a429585b080030004004c0e122e9000603380e523aa475c2598ba9017206d45d68853026e000400480e3239227148e9848f033e11c4141828b050e1a5c8cb94e9238d271607292a9303e117c2f3813d23b21d6411489c4975b2ea407291d5019621e426e8493091e473c8e9845925512ea607291d5017610fc2268447239e4e5c8e84ba5a112474c5d0c16902da452c07c965a973f4bd48784b9da296581c8784b998e7e5e3ca3d877e972f1d1c7ca96da96f71e44a04868d30d12b361068bc28dbb0d3c36e4a05959a2dec0878a0495932b24663421f94b6087a5cad59910464b8c41a94df246e53aa4e9c501022a274a5c7d1250f8d18ee392863a91fb23f473245bba9da09c4b828f411fca29e438b836f2a72133cadc928b0b752e3613897051e823f94b6e84cf1b664a2c3e34b8b84e21c2a5a4c505131905e608795a5037e05e245dc309117620ac30b888b91162d222bac25d1d6e15d25c4c38d0a112dfe3ae97ce96f31614bf6465f8cbe3a7a5b9c01d292115f62b485c6876b005c0a742e585ca345a08ec11d24b90b965b98ca92fd2308a00bcc8b05ee0b942be80170e9217f438f401796f262e417298bb0b1a163c18a868f2cbe08ac0918017146a421c7bb83b516e52de6c5c82e531762084645857f02be15f41c682f70bee54eca8287f31b664f74ace83ce85cb0e346458b7902fe0f3ca92827531720b925bcd8b92a4a09d45bc82e581c60b925bcc38d191662e45bc81630036228c1e74b79a7a25c025bbc57b0b8d2dce6008ca9191d2dbea7994f68db71d9cbd786da96db4bac9be421f8bee5bcc2c7827129e20adc8bc8a5130923434a83821f1c3e086c931834c933314142d6899896d717dc52d8271015a49cc1428cf296cb0efcb0d956a96c717d43438741302e4c3c06382cb086a5c5a5b0c393168e1dfcc168b611aee02e416383cf053e061c9414b61968e393232ed74f0cb92d76442882503823fa25a3ca5b17a529d625f8a748a130bdc284824c96870d846064b3d8e92413c17b949e966754a49354b27903238b2218c43115692c460709290961b2144416883d18b92c1e113822500592bbe1a4874306a51076389871b083a50ca32bc52b21e90c8616598851dca193419086568c370aa412796448473186cb4d41ed83da093c40482a904712b7e0f68809049e62da56bc04111f12b4628781c9082f105c5d98cc1042a30fa15dc2a105460aecb414acf88ca542a564d121037e2b22438c8712b612b268988e28958f317c5e78ce495373ca46c2823717e1283e5078eef1e0107661c981d917a51a16a83871b056d01ee386807b0d092a4e20880ac94eb163c2fb8eaf04e25bcc53c8a5130920b34a838e1f061e498c7124a598e4e590a52ac0b9016e0eb2518c3652a8128ae03595ae94471f0442f8537097a5eb4b2a4a1d990e4aaa507ceef1e4904f609e813f00362b524ffc9ff141e28420d2c1a5034e5b6a507c2d31439280663282d31c2527264e49103220e3ed4a7d91009393051c4e449ff85a629824fbd4a121f127962a38be2939345fc7f1917b29f645f24d8cb8b175925265f18947a25e386a48ac0c727ad242e8a089e691ef60e4b50829c91eb578c24048f3b03a148a34ad3250d2a0182476c2bf25cd23ae454962325cd237611b812d207922fe21d84390176622a447c7430ead1e9e01887a68deb132437a433b8e8e0e6419d95c4807700ec20ac4150c5120dea7d802e905f23ac1e8481ba3a212f48eb41f380a607ca40ccbff05a632321bec2d30521082e136820a855f1a24c0f837d31ee54120f9c1f3055e1eca40ad2172f1d202e7e78fd108821fee244914709123f5482d47d39dfa386497347999f9e110c7e84793ab023bf41b546dd8dba0f3220cc227083258aa3c8c5fb044a189a3c7c7192de249723a6c11f00491cc686387c68e5f57fc255472b8b021722385c5f701611c1e986930b05964b9a381c453260e188237fc7250e4e33aa37ec9150ee11b8e17787350eba05342828d2127621b2444d88a111ba20f42f4974482f34b740bc46dda7ca0f2a217c6c5085d19be1698c208cd719ac99b8b6e8cd7085c10e8b84867f3c7c986930b067e030c09d465f805e3dac145908e886310c44ff8219141d0ed66ab91f90e460ed43858edd07f24b0a303cbb50c0e04ea18ac2f7071a0c546454641abc6121a307d0430b925712203c47d080e359a305c3f719a117ce391890a8abf1cd42d6918c8a7f1b1429f455b85ee53b229fc21d23d1146617b84bf19ae0e8c72645079e92360473544bf85ee0e8ca7643b58e46239445c951f076a347223ccdef238110be3ae842e88630874500442f843a0ed639183b4882f182460a4401ae1e347a1f8ca2b1ca90ede23c802c86b70d6c63843b58f2a5fbc8f443a5aea60ec21cad32707990df6218842e86f71344269878283b307647d3436180565c0a1adc597036d0c0e1819380868f09c4214808f0112) (ReplayFast.packedGroup 6 0x146c59a409f81023ffc04b91d5007a1754259807500124224019800102d252dc24584a3239e00e428d844d013e137443e88630f8a21644488a6915a60ff4202856723a243c41e981b7099652cc5f38ec90679027e04b91d501023ffc0b4846b296e128c8e7844d0012422401c848b269e1754259814b0066027c04e80d501ae45d48e4832b052a4d6c87891c7232e14ac0f7879709f605d204bc57f000202047ff809723ae127c2618009211200ccbc495f3251212040be91cf23a20f4c8ba851b088616ca04bc49f00ea16140d68b79070200a400f86030762025ca7885df0dca4dd2040c00921120004018808122ea03340b880e9007e475c0b7914b0b0a06b42e5933f239e146c12190f11a9a174c18d42438b0a5e8c256859709ed05be040917501d2475c004908902e200fc19881b101a21eec24d40d18fd20ffa040c08107c64a0404080af239e132c004908923aa00fc249816902de452c19590f101a2475caf085850b2a4a7a068c0d1096614ac19d40af800216a2040c0af010108b694b91d6815f47440049089006610fc11684d90672119c8e791d90a3602bc878824323ae149c534886110ca1ee4449964d0aca452c11495308487178c94e875b0b362a2c114833306b6521c54140afa3a20f5400490890a3601540da803100ce00cc0008f831f0a03bc296824323ae069c24a96052d2602bc7c68f2f224e51247cb87c30f960bc48e38857112a07bc09786430ac9125628d803110c2219442b889307fa158c24a85dc84872b4c95c8a68845b474400490890066475401f80d102d205bc8a5832b21e2090c11691d70baa12c2121c0330ba6090c258c4b114464f02195c1a1253a03fc0fb40e98012422401980cd032605c42eb803f039e0ce43f491cf10c629a4195403f8012422407484b5000216a401f406387ba5944944403fa3aa474425a804300c60f7401f88a322e9028e22380a323a1018e25a91d501a200248448031006600048e9848f00fa1e8c3dd811909ca10fc03144e5896a0024844803123aa474c24780d100fa1ea444184af0002137429d92490b52474226dc4db14d912d68ea8009211200c401991cf1eca1e8c3dd84e50882474425a81190a2a0a1a272d1d5239e00cc0048013211112d6004908901d303bc0788b9c80273d943d187bb01a2146ca1e801301d100fe2588009211200c4223803f091e474c24580d10066176cc3c887f0fd6073c465819322962de48eb433b80ce00248448033000203bc0ce933b1e5e0a943e183e10f42593c8ba40f58676164407a44ad8b3a5c9224dc009211205ac0788033287a0ce48e743ff80024cfc261800921121f44a1083ff23924f9c15f87a487ff002484480f1031a1f440a885690066034c0e785d30986175c2e491d686730f74021846309350cc600490f1211203c40199285239e50f43db87c12d160cae9fa91d0855b034c9fb42a794d22a1ca1e4287800216a48e780092112146c0198a88848717848eb40058916128c00284dc833f063c32c852d02621f920b6c45928a904de94291ce8263217c3e08425002604c2095c5db0baa45d496791d68243149c8e840f58066171c54891d681bb14ac54c40338066475406e917501ea178c8eb9285239e0204233845d23b24744534886110ae4e7ca0290892dae465a07ac0dd22ea03d49cf908881eb00cc8ea9285239e03748ba8001028a146c87881a3253a166c2ce859102fe452c07a91d309ee4cfa07ad3251ffe12447388d2f0ad63a548eb92a50ead03b60c3917480674c9401991cf000208ea01fc0d131ea01f2019c001006610fc03040339ffe124c01a80ed0032010401f9197211204848ec860d01ea4724902964900661e8c00a83fe81eb124c01a80dd22ea03d409588590a361012095c49301a203748ba87a310fa3d9426e816902de174c195914a82430004030845f29f6474207ac4b50966476cab391d681db000402c40e989261a8206ec00902924222040c00100c100260009340800b12bc8e9400180022ea407291d5019602dc06c80e11ffe45d42ed8005239e124c004816902e205b4844914b174212b48e98569095e090cb3e400981b23ffc07291d5000a473c24980e122ea176c5d480cb1eca1ea444184e4800b001419891d0800b03647ff80e122ea000407291d50102473c002848b091e474c1ee987f16f215a48a5816d031a00240a880ed01ea4efc87840098fae220cc3c400581ca475425880e122ea03647ff8001175202dc75d887d10f6218c43687a12c9e42240048005084a14b45cf400981b23ffc07091752c9e422406580b700fa00240b4816d0ad212b48a5408181c245d406c8fff175203948ea80cb092600d475d887d10f6218c42c87a12f8e2e04552807d21e2145484481690241002606580b72c9e01f427c8ba4800303948ea91d70baa475c00091d101b23ffc004806700aa03948ea8ba90256037407291d509662ea407191c905560a9c8e691c7026e21f443d886310da1e8404091d307b2123cbd8852f08de14dc8a5856921e20d9c0b3408181ca475406580b90d6203a4b24919703f653a419c828306ce067c04040e98916124c7ce83dd239d03768ed828700ce015407291d509662ea406582ad085621e44588b15033a2e72000d1d7000203748e983e301c6472415682a723b6471c7ce86b101d1)))) (q (q (ReplayFast.packedGroup 6 0x29472c844323a249f494291cf002a474c0049089000e025c8a580a3010200442b485972e49028e00a91d3250a473c00380092112146c1eb8033087e11742d991d080234a148e780070012422428d85d70066028c44680cd087e00442b140cd814622340049089002a474c0039285239e025c8a584b90a36175c1eb80330002020405285390ac62294221886d23a211bc26293f2814b06a4293953123a21314a26843b07ca54f4bb690cd062d028e00a91d3250a473c00384b907ae000442f885303d229a4237853923a2122c0089562812f03c40b5856b0c9e592c23a40938a4e001a008c45d0241001e8eb801523a6001c25b91d1095e475425d91db00220024844845d28aa473c28d80810362516ca2680a50eb200a401291d91c9e08a40a040818012422428d801523a600cc87880ef2bfe03447ff4011887e51548e784510101001e8eb80070022024c8ea4011826e00448ed8007087e110c22891d1010302948ec40078022476c04091cd23ae00548e98009211200040518007012e0aac15a91c91f2e16d40d69197229603c40b580cd2ca64a148ec91cf0c1a0f5c327812f10ba1efa066c0092112475c00891db000202048e680a3000e025c15a8f97035a452c0b580f1036243c40c8803323aa176c29a819f239e05b48e84007a3ae00548e9800921120144003805521e2474406691d502da473c28d848d01ad033602a91d10012422422a845d289a473c012851b131d028e8eb84d50012422401980d5019a034c8ea8fff239257748ec93cb250a177c8cb8629239e55d430685990a362a0a04bd1d70022476c26a8081239a064400a91d300da0024844803300021ebc3d688b110b21e843f280a31ffe01bc01e809702d205ac04a914b091606b406482c123920eec0e985d30bb601748ea927d08c6474455291ce812f064400a91d300da1eb43d088b10fca028c7ff87af10b200cc99482ad2896174c8e491d501d6577423191d9012e473a051c191001242240198171007e530c15681cd050647241dc82e0802300448e780a31ffe4a1401f40a38022473c8eb8001014610fc04991d5098e129c07440a38022473c04091cd0572475c000816d23a2015405191d5098e129c23180e98bbe13ca051c191002a474c0368033000203542ed98932652220c002c169000a5352008c01523a6002484480330a360044028800700aa43c48e880d11ffe028c06b848b091a52dc8ea859b08ba263a06bc01523a60f5c0049089007200cc1fe885510b6214c3de846f023215a40b4816b2e4a452a068c4912285004600a91d300da02048e6819105720024844801101463ffc0668491316a1eb2051c43f2bfd004604091cd23ae004406a80cd01a647547ff91c92bba476404b885510be11148e8845d0951025e00a91d307ae0024844851b007204bc1fe860d09160a648cb4011802a474c036819105720f5c00490890a3600e401987af0f5a536c3dd885926ae1f941fe848b09223ffc01e94b7294e05a414182ad287a4724008956d1e4e471a040c0092112025c8e7851b23ae00548e98033000202048ed945d28e23ffc0388491228603c48a540818012422404b91cf0072475c0d980010102131caa391c7036a00548e982b3014651cc038806f2296062469f8fff122e124448440a3802a474c8e3869f239e00048e480a308ce4d0c8cb9537102221cc9f981008147471c159801523a61a7c8e791d908a2028c8e8845d14d9028e222862d2f6d025e9428081807e3ffc8ea85db01aa475c00a91d300124224049808123a2025c8e7848d01ae028a04bd1d50002475c01f8fff00de51c48ed809301aa176c04091d1002a474c1ec809723b2119404f40a3891a2a9204bc0972a69027e01f8062812f218c43e987881030004037947123b606cc00a91d309a202040649547054a0afc8e391c90856220446888ab239e1b5c1ed845928cd024e21f844d088e473ca2a91d081030054000945d0366551cada403f801242240b8803e80c757fc7ff401581023ffc01e809f002a473c251845900c500560518169013e0f8c26580152296024c8eb81990012422407880811ffe00cca1e87b70f9a05442b48481093e475429a80968147027c0408fff007a000404a8599050d027e0408fff007a024c8eb8009211200048e88527013e0254245849f094647548e7883f31662a9204fc09323ae4744293881b0012422400a914b01e202047ff803302d20a9c8e784a30672475405185d51cb241d4232856923b239cc7c686651529024e0408fff094a024a04bd40722e9024e0408fff007a12848e780811ffe000404a816901da00248448015229603c4019943d0f76063429a91d501a206c4198401581023ffc03a8001013e475c2668585035a032400a81692d8a0594013801b0052041404988c729da09a4a3882bf2b82289200ac09723aa02047ff809f23ae13342c295f3239e113400490890a3600e40d6800100ea032401980e921e203bca1e87b70f7e201c42f885d2f8e4744944945f09160ff400a816f1c5e05f48ba85db224505be34b82a506aa09d413391c681d3027c8eb81ad0b0a133403a800101fe059ca46834130c5035e42c887d1d75027e04b91d501023ffc01985d5013e035c0be9175032603540e787ed1106028c48240d7813e02047ff8009211252dc25191cf0b32) (ReplayFast.packedGroup 6 0x208a108c21113ca2fe2109c10f2fed08465f18541208d01ee1bc807a83e31c8436d41ef9c9236420f4c5ef16a5079e2dd8b8c83c30534c71950c83bf1b7cc548e5d04d62e620e9c59d14e9073e39f8518839b0e8c17b98312962603a0dbc9550499068eb6098c28147028c5b541a18442303a0cfc9ff1415067648a948283373af49bd419984320b4c34d8d3c832b0fd4361867d0432186489b418b9f3644da0b8c6e51f6d05be208922682a310440a8416d89a2443a0b5d299078a5b6a0a8c689290d04de89294188253207c094962682632cfc2a08b30825f045431d404f809e188a095c61f07da2c1a090c2f718a5046e1b5836f05fe07da08cc7330e723c5208bd2592361040605f80c10ded03d6363879481e305345ca40ef9f1a3e3a076cc1316ea2d7c10e8b9281d71a746018c91042a3462074cac30a1e071420b40d787220daa06ac6e12ed50346088810f194503362c39262815f32ac11b8b84814b0e4c5a340a38bee0adc1128227319611fc0164097812e1fd204fc3791975025e2c998508127052c1ba9608810719bc5c24081846e0002031c08b053d016e219869480a31c9c16b403faa3e22f441683050e12184a01cd2f50276040c291403796fa085c60d4033845600cc6468d1506a600e2019c03f006e19ac0198c2118ee3cac2cc8a16806700dc01f80510cd608ac171805b198a19bc019405b806e00fcc50405197822e1201fc0370456203ca918229069600e433d8a0b0a9a2aba01cc2e3164e0c045ff403785c6074411582e500670d4c8d140318e121b3a00ac24b0e8a57a2008d8f731ae3442004c4d3099211a2003d1e524ae18e49214005a3ce18c49224001800e02bc00091d5000e00548e98009211200cc8e7803907ae1134246851b07fa57ec42a885b0ad2214c449841b0d2e001422f91d90666159c2e9812a800b002484491cf002a474c00091d5091a146c22680050e5e38f2002d1cf002a474c00091d5089a002484480390a3657ec2b4848d000e16642c9812b1c810006942800708ba13140029175000243c40d194648003473c003845d00021ec48cb8063001242240778051002a474c1eb8039000a45d403680310f161f0c0084031802a474c1eb84910012422428d8039006e100c077800522ea00cc109811b00621eda01bc009211200148ba885500631f04008cad30459001e0029175000e068c000801103c2004400380090b2600148ba81a3211200cc00081df027e581c64592f92296162c51a89e91bfa05345274011800a45d400381a30b2e004407a813e8023165c0029175000e068c00081e6800f4744878852d000e002484490f101de00548e991d107b212dc02a800522ea01b401f97b100221f0c43687a109f211c42b48697006e475c2b5914b00b605a40be8fff006201f406780830f16472414181eb04be60ec8e3405b800a45d40d0843f00b6058a01bd1d1002a474c1ec84b721e2001c01f842d00221f0c43684710d2e13e42b487c9108a1e843e7862b2f6200148ba8001034e00dc7cb91c70102024c04b91cd013e452c0b18e2f003600a4528409f85620ee4315819506ae0e1c3b486ec812f13543bd8ef8810300148ba81a700023e5c8e38009211203bc0b48097229651e404091cd03b65a3a04bc169000a45d4004908900e205f4ab38fff239200c4067807c810300148ba81a700023e5c8e38009211203bc01993c528f20d548e682cd279d00de8e8801523a60f6425b90f1000e00fc21680110f8621b423885ef09f21f2442297b1087e002484480ef00aa01b40008f831f0a476cada86cd0c6e1a6436587b1232e00dc3c581f1010215b48a54093800a027c8ba408180aa00548e9806d0012422407783d9006e1e2c0f5800522ea12dc43684710d2e13e42b4843f000202048e6819b0126025c04fd47d088e475204bc009211200dc3dc87a1000a45d4019816902fa045c7ff82110105024e1dc838706aa609c9dc408186ce3cb2008c01523a647448788007007e5ec421f83d9096e002484480ef00aa00148ba806d006600047978c1d2caa2324c57818b061a475c8a591cd0f62465c01b801108e221bc3c681eb03de471ca9795c326f20d9ca9683c70b8605940c382a2802300040389471002a1a5c008403f80124224077801523a60f6425b803300022184432886d256e11c460e9655119262bc34b830d23ae452c8e6807128e20046ada843726f20d9c3bc923e800f43c400a91d323a2122c00391cf09223ffc004908901de00548e984b7000a45d4019803d296e23640b4914b032a110c296943d02621eda003d0f1000e475424591d1000a45d400080111ffe118c04091d7033a00fa040c5e31d8500fe29684630012422400a91d3096e015401980011e5e1f2c3e288692f62112c8ec94ad239213d4af684c923b5004600391d5000a45d40c38a5e800f122c00a91d3000a45d4247848d1ffe0e7c8e74005800a004404f4005800e00448ea85d901aa00548e984b90012422421f8005239e00e41eb848d09ba21f442c9798800b001422c91d0800b10fc008803f1ffe001c8ea85d901aa064c00a91d3006600041ec8081239e149c531886510c61fac43e80052895020600a91d307b2001c00891d50bb2035425c848d09ba21f4049886314c5004600a91d3250a473c00380092112025c8a580a30102)) (q (ReplayFast.packedGroup 6 0xc4c085873b046e4e7c9ce83cf06ea0cf2189d2f9066e4c9424a840307920c4c15184a686274be419b8473264a062c24a813d1532100c1e28313079211d459f8e81021e00bc03c82a318d911d65a286710432043c334880108e90c4e5a08cf71aea3a0c77d810f043200bc81d907d00f20c4c63782b120ed100e97c8473092a2a6409e8403168233dc77d810f0432125a201c40319f512b6338969c88074be42399325092a2a6409e8403021e2d12201c497080608641588d73046e418c0a3903c892b125434687530e26188c239849505b2048c0c59325095a2a6467d8b451d0e043c017807918e512b6a0284950d1a1d4c16c92f908e6048c64a84a98e2604f47fc940b00e60f3c57f937929ad062e24a818b05c31a3417087528317062c228c22b00825b4c7fc418ba5f21144253818b1e09129e6528cf71836381c67a4451a5f20cdc09e932508a211cc54c82a307924e742ca8599168a129c6528cf719be2c8468744a7821e125c10c93330aa63aca252ca3316da294a251ca33043229da24dc02f0936128c25240af815e346a252c22b158627d4840907f29f6420a251c22b1fa20e247e787fb29f610c224dc02f0456126c83b9083071241fc84094fb1215126e5618c13046e4142068ca1f01a22c0c0898ae8892f41840a3903a892b4be419b8495147e3c1439d8a33046e126c19e84a31cb2542cae6891f092d128e1ba8a3f11d6496cb4c8a9d06d6128a24dc49508e627bc5198e590216045424d8a7e89470e0c529449baa1657fc03088bf123e148c05b80e10a16202a24acf0508e64be424a849b046e018409e80b901c2092c0a4814521a5126e652810f1609125678292f9092a3964a8580612b9a247c05c824b092e08dc2ae8d70892f4234226908a892b396423984950aae164c59544959cb2542caff80612b9a017c45f891f016e077400d81f71015124610c86c307f222ea01bc403006e33d2201c2190805123e2ae8ef4891b165c278447584b208dc6bc418b98e635e40c58efe801300243f744738b2e166c54c8eb90aa63bd2238d32527de0a8a237cad70545118e0408bdc88ab13fc905442b8a7a29b219bc211066e238497c842b0b2611440408d79148e15046b444518492092c00e983488570844215844b9af2291c2a38d8e888b5a6caa7442f84325e6a207c3cb05260daa19bc8e108aa3cfc47083370a863c1219bd2f925321d6c470840f0896111419b868d1ebe1d5c38987171a9239642288375070610bc6dd44518ee2243c41298250c4d10be1b583cb079a039c0fa8626866f1d5c22a844b081e23843ad929925f20cdc141822b085e36847a880eb05da1b147c092e8885f1d742178d8b1e6e0bb436292e8885f1d74141822b0cda10bc77d8d9517fa169c10a805123621144952858f1d2d0cde10888e125f2367422a844b081e1d6c33687570e521c4c38b88e1253211bc10c86692e86243c4148823117220d4b1783371e86320479e84631bce0e0ca28825d0d05118e87294f1287e53b219bc44b08de1d6c3368219081e5d0c41488b92c5e19a448788e125320cdc2a38abb089611bc10c875b0cda103c334890f2e8620a445c962f066e14ec22a88e10eae1dc45f58c5506ea11c41158c6108c6045a238c75b0cda112c10c962f0eae23847ad871729da37b219bc45508961d5c38b88e125323c246378f0308e2237c19b858d0b1e164475a8e83174e2d02238c375070653b46ec446f91c23d3a231c58d25491116222875a88ab164c4708ed311c23c142a08ab888a31b1c649444b91c2346a207c8e1081e346c225840f11c22ae40898ed28897103c4708d1b081e23842cd8b57021e2ae2222d4ad16220f4221dc001046e0842216c1111465103e20788e125f20844215c2370002106e45496a10795103e20d92f91ad2103c215441b8eae1c5408592f90b1a16642c985230b3610ac20d87130e2e23846c792990b8e1c9c6bc8b0912e6356c19a8d830a0a49e46d1913f0dc6031c05d8d3329aa2914bd58c3288574be4655441ba5324be46d5440f82264be4523440784322ad2202c3791a65100e10a8c6c87ff42bc63842bd8e8e603c1d1980b2ede06b415e877e87fb168c5a543ed863e0d3a1f2c6af0de10f8e6248a130a82311a1edc64b28a65e3a1ecd1a9239609448c443d7858223b21eacc8505a638a21e9c1a530510f1e6998ded18562c4a1dccf37169a30ac6c44387956227cc6158a4287030e041c3439f873e0ee48b9825522ed0ee6128824f23010e7e8b3916504a645c21c3c9e31422071450c438195c630f456e4373905a62fa1abc5f70d6e1c2c6d98b8e867b0bb49a595a2867717ac29f43398ea62bbc3ad4333a5b623c4b678acd0e9d0cc62f59137043219c4ad4432b822a087e10c830b07ce222c41541d3843e02940e943178b4a17c2180c6c30db10bc6502811102262b12172c6c51b950b86389840e85af072432e42b98ec2274a051d8c90145035e92380d6856b21c470042b380a628aa158d69711ed0ab6286840685571c4c239427f959e09fa153c0172d550a9607d968c82331cb408c42998ce6367a04bc0971a490a1e0d58a3084eb41a45ad426788ca288212fc75d0f39090e3a3837283ab076c0ea422d8d7e125a114c5fd1af902d605b80b484430454280814d152e253c32442118422282a10ec46b2d5e) (q (ReplayFast.packedGroup 6 0x49e46128ab28167010c00880d10b1a4be405988f30a461c6463d8627027e02a4108818b264a070c08f812d0432283c950810f0a8e2d32096d5d3021e04b48e091bf1ffa53ec8dd411f88be599a059c0d10152062c97c9387023e04fc9929341273a57349cf80bb01ca4c0416c843d05461274059916b0a4e45ba0b5c54b14d904fe05484b5031504b624185a707f9010e10892f9264a04f4a858459250a2b3c021823b26020b6445180b901c6092c1cf82a301670344054818b25f202cc0988d8f155604b4877852721d504c62eb84788167143c21881bf15850046b1d8acf066e58ec06896db0786062c97c873f1c2a0844bc78647305a00440e193250b1a483cac8816b01520024151813f01660b647958131023e2dcc18985e902da143c2a3843082db58ecb6d818b25f21cfc70a978f305a00440e186c906ea05ac0b684791bde600a0b6d63b0cda02a4108818b25f2343c6968de71b1e1b3c270848e82634c9424d8131146610c424a4131939204c41278db7158502ce99295cd0a461c6431380b2827f4c94b5693012b9a02ce66787990a9628cc4f580b313cd00460b6864b0021034605492f90b1a171c87e813f01a223ac1229301225104fe054858d257a4fba068c18b0152163495e928321fa171c95292f930da08440689619079e564490793fd2b0e1344992934100c208ec238930105b2126c09f8a330862294c1c3838905ca278a09fc4b5093a04c60a2814921a10346054858d257a4d040c580a90b1a4a943a985c7066e0f0c51b81ad25f256446b682d10cda4af4941821101a2148c38c871d0c4e0f149928061260204c409f84b50432066c1e3413f8a8e0ee2098ca3314a60e1c10c819a81a302a49528acf0ea502ce0ca89f28153164c2cb80a900124be4059813f279a61b405b80c509ea179a059d2f90316084400480a901665ab40688a6d0a96062a068ca3314da14f451e8a71032a2a0a059c0a92cce02a40c580b301a2152c2a08e4a81a329b429e8a84816702a448f93250152542c05484330b16048c05980a9001208440c592f92d92018402f98ef00b6179c05c801d003e0f3ca06824b2fda0e4c96b80d111ba197c8518c28816702a453696c900c2017c05b801b03ee202c4fc40a9801208440c5833725f24c042cb85930b16048c992813d016612c4054963b11d619b422f81c3159e04c41448a2d05160b8421884a308de0a8485183c330ba534435892e685c323742a08d6485172ac42a08ece8513048c10c8a3301a20a242a08ce6851317ac46e8ca108aa328a068c0d10b6e08dc09690f521e63ec4a7d90f68263048c22540a9816612c497c818b027a4c942c985970246162c9808009042204c42ef940d0476016400f94612fda112c09180a91466128c10c8a2d214502a6091828904320a2c851849701510a2e2a08cd08513048c51690a30a8239d2098c0b309624be40c58337027a4c942c985970246162c9808009042204c422f81c30bce0f241518f2b095212e414482e1051504c605984b125f2062c09e85930b2e048c2c59301001208443a987130262030c05b81d7049601642f3801f08ba1bd42c483850d6a5a2425c838b1f4209442938656851328cc10c8ab70b5a2a82098c7530e2602cc25892f9031604f499285930b2e048c2c593010012084414484e909de179422e8059003a006400d801f0492499c0fb858916025a2425c98d3026210c21e2c39106d90a263a98713016612c497c8337027a4c942c985970246162c98080090422179c1e283c903ba228cac882a30476365c00e801b003e464421e88fb03ee031c620827b05120f8c32f81450c690f8e0918adb21460f8a144cf2b146610c4529937b105222e425d8289143512ee7df8ab48167164c2cb81230b16501405993ef045602dc05d84ef192a1742098c4bb0262086457c44bb8dda36dc7e8854104a214b48ca9132880f101c51944b98972574a145c22b0516574c2ac84b981a216dc516823709590a2e609812d097200bc81f854105163062004c595001112e656d8217145900260c58009146612d62a38d0e8013165400444a982460e12225c38b2ba50b8610c84310a822b1a004c0090952112c170822a889712a425893010012166497c818b04221274257844b15565b3c29d882915062854bdf8a8489631a34a8944a98b32153a24ec4310a8e2da224bc12d01a1002624b80b300110e161c592a081674be499294050866502c2378c950d1a12a43a940098b1e167424b85990422062c19b92f9264a04f402d82a1054660e41e180e30476144425a80090166117c345849d145a034454683850b6e12ae3ae8662893b062c2e3821109624a8410c8a0e816708ec3a987410166127486240b38b8e04f499284ab01660cd48f085b725410026578827f0ea61d0400444b5ac764b9c13f868b2d2112cec1c96a105350e162828385165912c60c59085152212be2a085471d95129e39f89f6892f166457044959b96294a247cab10a8e3cda228c7611405100e2ab8a6c831708442288cfb03161d043a9868b1cb24be42018a990aae3ae2201ce590b32100c5398195147d11460c587410ea61a1c77f44039cb2164c247418b892a11440c58f0486274d047c980bb01ca1d44c74418b8626042c24a818b25f233ec2018d511ae61b0c23ac21908e719c43d5440399f6) (ReplayFast.packedGroup 6 0xcbc118800d2db64b9caf592d90ca1003639f806700da01ac8058231065e4b5cc398207086e40bcc4c901713ee59cc81182e31f7a14dc80a89471285000e036806700d6000c2c8804b014e0244805832f001a5b6cbc795c71eaa0a1c01381072cee0a02006c19500060244197806700da01ac805804b001a407476d8182801b01b404880670006003481885910096029c09c902e801b000c033806d0122012c1978b1d203a16440b38fbd014e40bc295800c832b1644025800301220cbc053806d00ce01ac80580c7018a0ec401382811ed2019c03680c7065e059c7de902f2e9240740ca84d306d2408a0cac06d00ce40bc09c90308123029c02585910006019c04880c7018a617426784cb076606541b18167070e5504b3c86b30e3e1d0c3a081ff13ae496c111839e8123029c025859100060244533819506ca1cfc2ce96db050e23d21b2ca6700ce01ac58e9007070a56f49d08364870b01ac0338a6702ce3ecc80792891db20da629b800c86cb0ec40148a5c832b000c53380a700965e3c0ca93ad053d0656033800300d64044053978f201e012c2c88139200d0246053804b0b22000c03396bd2f1e02443a18741075e275cc0f925b06c60e7c0b3819486c7029cbc7804b0b22000c03480671fae3f6c09c8fcc8123012c2c896bd0b3a02420cac22303fd0246053978f009616440019289090223d4014819502ce3d540ff83c70122261a111c00d00ce04e481585371f8507fe033901f20363ee429b89ab136616944d44195814e5e3c0258591000601a40338fd71fb604e47e68c7f1f9504e63b5800d1396168c4de40a780961644001806900ce01ac05381ad03660cbc7e496bd25ce171a053c5910096000c27692a5065e0ec4aa095eb004e1c7c2e4806700da01ac80580c709aa13443fc80a713ad012e2ce859100060654025873f30ba617c47a827104460d94533404b832a012c2c8800300ce01ac0ff836302720da4533900f050e0e1424288f51f4e1d0c6ac43858006019c017806b098657dc8068fe10bb2166c765891d0226343a1b4c36704e20624afb848486c7000c2c8819503fe4a24033804b005e088c1f58487090a166c1f484cf2bee10b4be68189070a0da4320874113ae496c1cf8a91153e044c1b1438580ce01ac808900f0ed6401a111c42914b65c14aec8b4283ff01a4033806b183e59d41388fc8832b000c033859100da01ac805832f06ce09c40aa901d146e0654afb8fed0b3610b40ff8b77205d07fe034806d00ce01ac3b59031099240b42ec8995136a0f0c4e041958006019c036832f00d6402c1b3901d02aa09c42c881fe80971644001806d00ce01ac025900b065e0d9c1388155203a065451b81ff80ce01b4035900b27aa17348188385205d065605d9340814f52e412390008097164400180a730ba012c1f5848707d25f342c883b913c1012e2148a5b08fa012c0ff40a7890a10a40ca8a5b299d02464e583791bcd00364c189b306f225e2001c59100060244006859b00d201ac11180a7132625ec7fd8960814f01a40368761014e537a111c06900d626444bb8ffb12b9029e391889f014e5fe44ad40a7914220f444f87232d765fe44ba400d800601a4036800d12fa26dc4b196bb1076166c44f94df1341003600183e3030a02442cd8b7b001a029c14b80ad04ce5a52053cb7b001a17dc034806b28b2415c58c92890c42454c8ac91550d1a1104536400d8e7e01a4036806b30be3e648ab400387c60614043808b01220a0c04e800d0006029c032806900da01acc0783a70b22617c8ab8297052a112c8a4983d22ba182492d914d049e088c3f88fc6889701940c283e30b22022c04383a7012201a4036806b2d12112c4db86fb1399112e032808b010e0e9c048859b08950e9ea83827105fe0dbc1d3817088971c8c034806d00d65a24c2f8f7910665b8c97189a329be26e2216d6b300d201b44de899b134e1c94a6f92e310661afc36189db14b627521f1c1850b220f8a1fec5ad13550f8e034806d138626244f089bb078e53f42d2889d113e234c48996c312e20bdcb0483712a0e0dd414b82e91c8660f44eb43c780d201b4035898913c225fc4dd8e272a1908a611482b687871afc37d43b9931201a44dd8971194e26ba1dbc83d0df90e7e80190350c72409a1c3d7312e960ec21c2c76b13c10d76034806729ee10b40bb4337af6a537a189d4df112e53da178c8392d750b96034806d29be351c4ce42e18a7624c2145c00913b90a263268e18848b08544a24217930a03062c58986817f01cc03a80bf018251ba011c0190045073611b8d8e832b00ac0e64023804663240ca41cd8c0a07320ffc22f03fe0736137816c837f48fc1d1877e834f0c1404b4195845e2cba0c5c075076d05b635b8b390d75058e00d858d0b36058a09fc66b191904b65db8ad9038a2fea072c1cd0efd03462ce957a816710c45168adb042e0bc2054c1a72545010e6918c511e29004655c86711569002600480110152062c555853b151100460c580a9095e00262cd8009264a10cc020940b05b223e2004c0d10b1a02a4004821103164be4008804301662a44096932526824e74ae6939f01ca0b64237843108f22aaa096c58d152223cc29184fd0e3231ec313812d21de14b408f91be825b28cc3938431094608645218aa713e62a8455b835d14a6))))) (q (q (q (ReplayFast.packedGroup 6 0x20d4b5d897b057a25b40bc891a80d30a2c4c4800b009227744e1806900da53940e287d90fc24b8c4278d4f0ae50236034806d00ce25844ac8d0f12be07142828174809701240068003051601a40368067009625844ac89251a1e257428081c502e9012e025804900160034145809d057a029c08a808d05e225ea04ec04b00920034145809d014f267c765898105ca225ca72409d80d2019ca7b808d0fba25b496d971c811b01a403680670625012e0248003014d01262c9806900da01243ee87d925b64b8c41a811d13ba002c39f800d000624cc4b0899f2d7604544bd95a312da2934420980f30160e8c25f976f05ee090cb6081bf011a194c1904049800624e41ae89a48017002c001893b0516262c00689bd00d201b403389b30a0a05d40de8922801702744e1800b0092019402580c10272164c4ce4139809601a4036806729be22843f194f712c90306034806d0a0a019c03581e1151e34840ba83750d9206f4b828a52809300344dd804911aa227c034806d29be164c4d2404993ba0034036806b0092030435582e92d5a275a08ed4df13490306034806d137215dc4d6404985d2228441e89d913ba0a2c036806b0d5601244eb874126021a1c2fa85950b260f7cbe68754813b0194145800d00d201b4033809d137a262c0e281750a0a26ca04ec06900da002ca7287d925c653f4025c9bb001b00342c58d0f0b1a03044ae400d851601a4033811d009600342c6898129ee045466c400d823a02744ee800d00960a2c034806d29ca07143ee87e125b6213cb6783c1077e083416883752db60a8c2bd857903ca451204ec04b023a01a4033813910561f8404e817682730274ad1400d8096047400681390b16272a09cc06702f2248a025c00d13c2012c4ee80030b161cfc09c8de712de603cc0583a305ee12fcbb7815f0b06068c13481bf172e195472641398b1a012c09c89770a7625e209cc13912d214ec4b5411d8b1a047209cd80f0af65dba08ec0030b16029e49a82e1125d012e032858d009502762c58d0f021e2472025c09d00d2019c2c58d0f00963b2a04ec09d29ca1f6441a96bb014d030629d895e814f257c2a38a32813b15a4001828b00d2085c49589592d7620ec3f0821312310036145800d1311012e5b796ba801b012c006875d00d201ac03294e50fb21f8c41a950d0b1e265c048897f01462742048c7231d490196001893880970a2c060800d0eba012c2c780a30b1626544df86c30e4601b403388e510ea12641fc858d1d95012e4bf837912ca000c49c8fa312410126034806b12fe54344c4400d8016163c4ec800d0b16270a006c0030eba003449c806d00d653943ef87e311a6029a006c6bf132d002e14589888007277414585970b2226ec2ce800b000601a403687610b36012c3938049129a259c006896880971d84034806d1296256c4ae86c7066d0126001859d0b361d84024895113221b1c028894080931c9c2ce876100d201b4a6f889b113e4b6c481895730121b1c49f400d8d8e5cda005c591000600340a7874305ee002c2cd80490096578c032404b8016003404883671312000c0368067013a4074025817f1fd9012e0368067009502760c2809181224c9419740918092003417b87432bc6166c2c88003029e002c032c6b30a265f32024c049001a002cbea82f70e861644001814f00ca006c01483030742055c032859d012223d406480d9065d02460ab801b017657dc1a18188811b1d0c2844049800600340058591009226240368067264a0cbc1b3817b203a3fb4025c3bb05c64052024c003001a053c005827705ee1d0c2c880652bc61accbe68ea7023a144a005c00d05ee16440018169013a002c033806b06e2602cbb4836b00920c94025818102f6065c7d98fe114722314807404b801a000c2c8814f00964c1411585f70b3a05b2025c00d05ee0dac001859100920c94bb483710e86053c033806b030a3ecc7f89829032e019c017806b0b3a3f8447a8143099e5e0c218404985ee0dc4c058743029e01b4033806b23e64014af18a3902fa47dc09c919d012202340248589015a012c4df88e712a50246035919d00da47cc03390050122012c4a982451a1d04e6035806d23e6019c80280470122012c4e583fd1369036e0898eca814f1aa437c8766809736d48fa400d801a01a4035804b13c226244bf835f0e6a26ba048c49f2a29012e00689c313c2169c4d7400d80060194034806b0e7e0034c2e804b01225b6cbc795c701b6456c0538a55047a44e4533806900d62c648ac85d91385029e1d580a681b71ac411840a780ca032406c8a668123012c006800300d201ac0488a67014e04e489c80db27b20d6209cc06b00d24544034806b05c6453c1dd8988814f00340d9985d2c2d0246c2e873f04621ac497381b30e5661ca025c00d0e7e000c02582310d625e3c973843730e5012e00681850636617439f806700d65b6cbc795c703560eb4b3c9005063e1c7c356859107490036001800d030a012c001873f00d201b4035915704620b14838806d00d201ac8ab800300964b5c0fd9149041249bc8a6873f046200343bd9163030e38ec8a2915d049e175c4a2404b8006003439f806900da01ac973804b22ae458493782311c8a4b648a681fb030e38ec8a4914522ba093c1dd893c8097000c0c2800d8e7e01b4033806b2016) (ReplayFast.packedGroup 6 0xfdc536426b8d1a6382079c1bd26ba024cc75400381e6000a12bc54314d909165518f1d0a8e3baa104c605004e09dc17e8209050a5d92121c255042108f699282a28463113453640e781ce4f1a111cf530d963d6210bc26b224a0a7a086c37f05da0c1c086882282fb10345b1400391ae1d9c4878002828702fc52d800a81e71c8c3b3882d11ae243c41887330bd65984ba095a306fe1cdcb61935d16fe03cc36a86d3028614c40be41179006095a045c1172369021e043808b0ab60bdc1a0950721ca055c9fd40e587465dbc814874701c9082e1058ed684270ffc7b0420b9e8a14ec785420985fa19820b8c06f010e022c1d3815702aa05c2103c1d3009102a61ff80a90e7e025c2cb801483ff0264b0c41db8e261c5c0ed41f1813261120edd4ed0eee53c20eac6630eca0cc2054c73f201102661c9923903aa162c0ed81dd013260b43bf8a4d015102660ea80090726023404c41ef85ee11220eac00907260754ae2809930590756bb981d5191615ec30741d580120e4c0f781d50efe026604c87d483df0e4cbb986dc800f3d7428384f10d260016002800681330f2404c41e78f0213543bf41e58aa63ce20ecc64507360e4c2d79239016a49c2002c0050c5e18b48ef41cd8e8e0eac86b8780825b04b47ae81ef046e350c0e28b0a8203632408041bf9f5e577a001d7412d8613041bf82ed10a220b43cd83bd077e5b3c96a80d30326000a0dbd88904b1068ec0495272751065e2f786f2832b103413041878a1a50920c2c1850f1d06060c082a6830b089410541839916041c0fb81d72d69060617b8017071a06da0bfc4332a16189a001c0032c7905f6001965882f7000c3c5417980061eb20bbc1130cd102ae1fc82190d861244386870f0c2e5cec0554175906a4b8c0a6857529d505beb4b84b282db18441fa860a82cf0edca28414fa0520d2209cc0090691047608e8aa30a823baa018c765006104762c98ec680db0e4c0368e5d03cd042604683b5104103d617a86ee81df3dec62d40c1888e29b2053c44314d9028e376943f059a2e2c6bf40818c461b0434940158e4e1d1439f8f5d0e8e1ca438987170e2a08446d48f11046e0bb4051834b010222a4c1c80152c4609241b586b70186031c3c18027005604246fa8f6102c2050421e831922be47c42f7910d242a20c4299955e81471cfc3a38da90e8a3d7410882370e52028c1ba83510679028e3a3873f069e026604c87450e8e106c000858b0e7e1d1c2c680a3222636a2051c73f0e8a084411b809d87fe3d7204cc0990e8a1d1c20d873f07fe3d74053809d157e02042a0859317a902762c98a4881331d143a3841b0132363c21d8f3e8133028c3a38745083602641e683cb0e8e1d1439f8001013a0d6c9e680ef0e7e1d1438980f50d260304149861f0b421e0c92f87450e2616642cd874d02da4aec6bb40f5a80a188a077d65f0d1e44542a28d72814702641e585a10f060b0446d409d9eba2a6c0f785a3014d02663a287470836000439f80f503de047404c8bd50aa6283204cc73f01ea04745c3874717360f341e58745083602745b88729036a028c0778001153604e4bc38c010a0a039c2cc859b1862026456c90192ba2053494f8775099a052c5d5950510ed04e639f8b870e8e2e6c28287610e26208c82085ef1cfe302208ec7450e8e1cfc20d800101ea07bc1e6809d0e52028c0778237195a30d410a8139023a08ac8d8929f0eea0dec33c41398a7635aa08ec73f01ea1d1c1e683cb0e8a106c04e8c350e5206d405180011536141407385991aba166c585809900f24064ae8929f0eea13340a5814d2a0a21dc69a40f5879a1d143a3841b013a1ca439f80a30a8a0f343a2874708360274394873f014603bc10881cd000103be3a2873f1eba151479f40a3883604740518f5d17be31bc67b8d751de20d6c10a85511df62fd475a816f07e1028e3b08001014e1c841ad80a301de2f6c5b38b7d172215445e483330b3203d45df40ef8ec208dc33a8c2d1ae2329410a85511abe07c42cc8b3a814f35ec0408be48147118c6b9409d8e8e1d14053835b01de028c04e8efa81471d1478280010e7e1d1c3a287290e261c5c051866d0d261d3c06088ef041a103c4128139194a08dc5be4139a6f634ac0408ba2823b3b9c6b7808117b103be3a380a706b61d142a280ef013a3cda077c0a70a8a343c39f87450e521c4c38b80ef01463cfa077c66d0d260304106840f083e379a060d6f509c5029e39f87450e263d7404e80a30d26501457e40a380021d143898621014e0dec07787750145029e94f9431014748c43189224813b1cfc3a2965f0d1e0274918837b253d027639f87452cbe1a3c918877501dd023681496a50732571482187472a4a005c17b8cd71f2e02d43c3406d8726076413896b12e0a021c1b781ad0dc901ae338977480d32c8c46088c3119e2444c1140678eba0df2032c3470639012e5b5820d060a0bac2cc80498146139a005c27103a60d5a001c3ff05162624005800312ad002e0058965042a0842005c96500160036169821080170194033806b051a204c96d830b021e2482001c00300da00340058049009601a44998935124a24c439385a31a8e141444d88a125b620f4b5d8929057a1664493892d2d9e49e41068c25126d01a60058049001a0a2c033808d00d226d44c294e50fb2)) (q (ReplayFast.packedGroup 6 0x130c525433587360cd42d183368877147c5254425887e109221bc67714d910b633e8a6c8847108c536441f8ad2167a20ec5690a25106e2b48484883315a424341658ad2059208ec47b023905760ae811c882b160408e440f88fe0472206c57f0239102e2dc811c87ff16f408e43fd8b8a04720afc15f023905660ac811c87ef1cd44cc43e980e645a2090c4bf02410f6e00b8d08836b1a2c1ed4131836a04c2157c5f7055d086e72e821a811b0234275417d80e605f2103d8c9040d021e037808687cb0b1c1f243d381660f4a06ad46d01a907660ec83e887eb02cc6314187881a061a156c603055902d605d80b485b7142416d43f18e4a157a009c44d00250fae3b493e087d30fa473341d3b192074a170c5f50e920b821f4c6df0e8a5a9a1f1ce9101265df21efd1b723ba093c90443cb87ea29b2161c71905850f2623491fb14d90f1e6878de70a1e372a15cc73b057104a6338812886370bbc176831a87875dfc61241538d92054a1dec0d908dd04b61ff812c802b0ffc00a43bb87fe2afa021c3ff00850ee61ff96ee876f0ffc28343b587fe3b521d9c3ff0c010ec61ff90e2875f0ffc75843ad87fe37e20e8c3ff03a109d61ff827487570ffc66143a787fe28d21a8c3ff06a10e961ff880c87470ffc67c43a187fe1dca1cfc3ff30410e6e1ff97e687330ffc90d438787fe277a1c2c3ff1e210e0e1ff8ef686fb0ffc67e437b87fe38e21b9c3ff1cf90da61ff8d5c86cf0ffc66e436587fe3a221b1c3ff1d510d7e1ff8b2886bb0ffc5ad435b87fe2fea1acc3ff18210d4e1ff8f48868f0ffc6c8434387fe3d9a19ec3ff1d590cde1ff8f14866b0ffc7a6433387fe36b2197c3ff1dc10c861ff8dc8863b0ffc6fa431b87fe34d218cc3ff178d0c4e1ff8c74860f0ffc5ea43058b2a0c0e1ff957a85eb044cac441f1869e07c2090c3a32bde40a42c582f70e8e0db4526812124c63b9472640d187fe0342178c3ff1b510ba61ff8c9a85cb102c130422384463d3a170c2f70e3d0b362cb8eca857b08dc6d542a199260b4c718429f9bd20e0c6cc42798e3e439415b8f21056e09c489e42738e96147a135cfa72f3a156a09bc29b026e0a82120d53d069907de9ce823c839f57fc9498ad6834b0bcc388419984e20824512407ba4ca01ea0c2c7190839054e2828beb1a42243c0a5889902a61a120abc2f70b22541c043811d02963e9c97d884b1092226493297550ae1053e3ae85a5121a20cc38086d080c7055c1388229056e1ae403185fd302504ee393883281f3045432440e182e210a2027c0e1000e3b440278a6d0b263ce42ae8ab4809f013c9808f570b2636f2027c5991d363d3c01d81cf1a2a3d643938a09048900ee1ff8f56800f038401d826b000e039201dc0e1000e29b437f80f9009e3b4c01d80b30b2a162c76f8e7b14120472027d47707fe3b742ca804e81f3038400382731d9503961ff8edc80773b742a48eb8800f001c21982f7019603943c982d90b2600ec2c680f90b8e0cd42cd835315920af207cc7470746166c090403b8b260b642cc82f70196039400387932a4a322c12e814b007600a43fb858d023a0cd41ff8ea9101a5ce201dcc8b082251dc06580e5044e2c1c07c95fc800f032c09d9525071a560400384110c4e1c4c126400781965494ac08593062a0e340ca843908321a4c579841500760a7c003413b847a040c134968282075f4c72f40e585ee0392070cf5301c23b5a072c22504da611ca92824081c3084c16c85931e1629b42a18f44819751dc17b81852a7502ceb1d8acf0166047cb1d40b3801202cc0d280e1283d02ceb1d81c30b2a165c2c985e70276162c01497ed01960b34a53929900120d2409180e5147602ca065c01b059a032c5618c9500bd032e00d8027059a529c94c80092c76053c170866d0e7e0b94536868d26020b8c17487d3027a4c6c02c81030c0e039405c80cb0d2e62040cc91a51fea41fc8cc919f0bfe1e9a0cccae503323cea09dc009059a179c2df85a10b26165c2ca94a7253258ec0a782e10cda162c08e873f03ee04ec092827901662cb41308ac305ca29b498082f105d22b9423588f50ade0bac44d92db116e0c145628af72d462bd2059c5930b2e0b84b1d82cd0f321fec7e783891fa229b434680b284f34a642c981250bce0024b1d814f027607dc2cb82cd0b2a529c170866d0b165fb413c868d05d21fec7e783891fa202ce059883708610ba61718ac305e206648d491bd05d243b2178c2e3234a46dc87482e98a5a25220cccac315ca3ea45928acb162e066457542798b16164c2898595253200240a7813b03ee165c16694a705c229b4ae6879904f22b0c172c2e52372110c8de42e5888e11348db42798b16573416694a705c2002439f80ad0c4e0b8c38d85fb1cae09e4573863511fe197a166c2cd05c3162c39f80410b2628741178c9508650b3616680e3059a0f5c00482e6859b0a8c2ca8597296d05f606495471bfd05ee0bd8860809f17d4343983d2c8e50240278b3d02fa511c43542c58b16047215ec1e323090a9e8b791350ad645b214fcb590dd9012617b8048851b1d84143428b8b1e0472143c591023909162c6811c836717dc0bf40a3b192028c0d993132b820322001c75d0e4e000a08ec11d04890a162ae8a6c850308541698727166649ea048c6c30eba463c1b9809084ef) (q (ReplayFast.packedGroup 6 0x31c16094a50f090326031821301c205c4a058fa680c7165c03140038006025a031c28706861d74050803b0e46018c2ce80c904e2541c1b7871b06ea53c41a983af0d920c5a064c0a10076084c2f6859d0766018c1a1872306a60d8c23680c905e20bdcbee837081930d8c23680a1007617b439180d10e1e0bacadf836d113e0dd4489955680c70d4c1a180a100761c8c03180970192084c2f6859d04260bc417680d186c611b41fb83848193025c1a1814b0eba02842ce83af01925c1436480d0819302842ce83af0686052c01d872306ea053a031c0a10076028c03183430eba1c8cbfd40638146052c1a194fd019211ac109801700c5034671b813a819311b4a7e975b070502f698f83428143028414340b5aa960392050ca5b0426028c04b80d10b2e0282051c59d06c50286236875f1f8a110a040d2e324ca17f41a98385088611ac35a87fd0d922fac1a1406986a63974bb58153068501363b0872308da49d4221404588e2165c2ca827304760b14040804501be0134c6485f70bbe085c93380bd00da050a026c471008a025c39385970102165406f8227044a09cc27784d9058a08ec2268213060a01a402685932b22039486185010142177c05182990e2618841f7851d1112221c43a822d08b9028e11d808104e613bc034804d2b2211c40228225044e430c05185970b2a037c05082c5013a164c0728501042617bc20d8305012e1c9c3b0844d0bbe0a6418d83a5024602d41ce90b5018652cc0d5846d26160d1482590a106220da2051c471058a16542cb844d0e2e041407d85df2b720c6c1ce40a181920bfc0504069847611c416285950836165c040804501be089c13984ef089a187c22d85930bca177c03480a10e2e0a946c38071305a04041ce40a1a48e035c1e282932d6901a604085df0b260b1411d859702460592022c273010213bc23882c5047616542cb8b2f0b2617942ef80a104260c1488483a5014618a43c886270cda1c6c38983a300d201140b24069813a0e441e283cd02962e240cb8369063201a419e40a381422cbc2098461081253548f79409054644b4add83e92baa056cc2640a1ad2a1184056408188e20b1411d82730b2a165c05185930102049c14d825d01420c6c08d80ad2a0a1024525411b88e20b142ca8597089a0c1404e82130bde1d8418d83a502361a941b988d32a39049e04080a3165e164c162823b0b2e165422695d5024e35dc7e9811b06c5049e23880a301020b1411d85f7015a02f42e084a10fe5046e109841b074a11b485a8045003a009c0934081814616542cb808105be52dc1514081847611c40518b2f019216542cb839108aa008408d91ef1c3e007438d8080823711c40518b2f0476032422a80c3072200841e783cd16d609b4040871b189e06a40c2834e819307740eb8391019209a408d40a3847611c42ca8597089a028418d85930246028c0a183a5213a0d3ca9595251916077413483e0814702842388097047616542cb844d0612179c16181e901460d3c1ff83948613165c2c98123047607740eb9283016a0b12161c0a10bce0bc40f4c44d08e2025c106830b0476165416181e905890b0e2cb85950636089c05f835705865414162956114960f441e78029064e0c7c77140a3841a0c34176830903d20d5c0519561079d07a61d28213013a20a446981e8814311c42c980a9058a025c11d85970b2a11345b080a1053108ee1cb838f04750e5e04e8397042617bc18285930b2a16842df840b07460e946b0833d06e60fc41b2423b8b2a165c11d95c503e20a6211dc09d072e084c2f7827309d202ec2388595074a1bb41e485f9058a106426b8421023208ec314866d0c7a230446781e983d20d8a1e4c4e90c4e115c20484d708320b121cbc27308e217dc57e838f81764fba139c09d0d260e6c02641f5960e02020b2c59708e2165414c844d063602d405e8213074a106c23a90b4817b075c05b80bd08e2165c2ca8299063617dc1ab95051f56292c014808103ea0f3c1cb8272816b11c42cb859505320c6c2268165073a02fcae0838f2baa03240ee80b507a20c9c989439d874a106c82f90bf0ad642d21c7c595017e5414ae095d514960324af181dd016a0fb41e8431b8dda1fbc1ab4299889a0b142c995c501521df43c0839d02ca5ddc0919053213615ac84b84cf0875013623885950b2e11341ee82c50b2602a402682990f0260b43be839d02ca11ec267973314950a661ee84710b2602a404b82c50b2e11342f085c1014202941c78f748143168422c404d88e2164c05494090b2a165c0268b0f0e3617dc14c85df014243e41e492cd0c3a011214cc4710b2e164c054804d0bee17a41628761012e3c34a048595089a5714c16831b008a0834184882307460a6438843dd88e216542cb844d08f2164c0a18357058a0f743f786b1018a13540b2812308f742cc85e856b20b90f7616294870b2a54141ee8a4b017608ea23cc5950b2e11341d286ed0b260b148608213161e1064928847588da0d8a238c59500760ebc108809d089a11d404b446981560392231c175104511765c1833c88b30d7418e903907091156064838f871e5c7c08d444d8b2e00241a8444badb635b472680c3294911262cd835c888f4b8c221c3531a8e0e12220c03b0432025a21fceff0a8e3ce221bc00906710e6e21b8210866f) (ReplayFast.packedGroup 6 0x35c35387fb007603acb7f83b680cb0124032821280ef018c0ec804480db018c1ae406580160192024c063012e084c023804900ca0484c07814b2fea0d741d5817280cb025c3af804702c9012603183508047008c18e80971cba027439381db097e1d8402380a10ece00ec416815480470b14024831d050e12fc72e827102de597c347802306960004096918711c61cc2011c02300d9012618e98c90bee0192023c387075e0c0c1d885f70092011c18e8065840e0adc72e98cb05fa103c0fa40478092025c143824506ba011c072404b881e00b2024c04b0092109a025c04b10460124072850107620c0c1d7809706ba05d418e80a5029d012e02480e501520ec418183af012e012c2cb835d02aa03c418e404b86a6049c024c303075e0ec404b804900960c740a68448809717dc15b804b08d6164c223882280930e142828303075e17dc1d880970b36012415b821d0095012618e83850a0a0c0c1d7809706ba118c04b831d05de0e1418183af034e0834549859304ae0d4a023c515015208841628142808752940f3857c802f101c108400b85060c5405a8c8b071a005c024874900ca002c023982d2d4e5b040f7400b80ca0c5414180b5012e0e9c0218595001601242fa862304ce189a021c283062a02d4024808d007a01dc00b8065012e107c02182e105ca1072021c3bb008611041ad8553060d01de1418315016a005c02480971916052c00d810705c20e64965807680cb005c0248315007a032c1cc803b00ca084a03bc2a3077601dc1ae810f300901962c98599009a0d8a024c315009201148044049aa4a012418a838d04d2005c50383a504260974645814b0b260cd4b9c804f8b320d8a024c3150079011e0019525155a0a5c1368047045e0b840c19008808f08340318097044e010e1cc83a70742296201ec2c5009d002e01d836308d20842001c003007a3e9c138800b2fa65a0a01ec03d00c6000c005804305ee541c13897d3017e011c08380ff04820aac058404785ee541c13897d32ed202fc9fd82290162033412040438006002c17b950704e25f4c05f80630086006c014815f008e025405d80c8808f000c05f800b008600a417b9507020e006c2ad827100c602241a084770d721b2405f834d06ea027402483ba808709c40318043041229e4903404385ee09c42ad832704f24fec02381028017010c06a80851b26018c0058003021a09c405f803b00ca59c43e38047041229e4c24802d2a0e086c0af809d0bd6025c1ae82f105720392032c0d5010a47f41ba80630016000c086827100761c8c2b0935b012e1c6c03286b7075e1b241ae8fd9065e0ccc5d3833c81ab02146c9800328ea3e9a042c06300063d04b8286ad010a3e9c10b9682810b09c41b582fd05fe5c147a084cf06de02fc04280d502ba054c047818a82a7025400f8a4a81ab09c41b582ff2e0a3d04267836f01aa61d4945811d0f8d0216138836b05fe0dbc0428f40821b09c405f810d0e360bfc35d817106de058c0a98085816e0214c3a840f3091058e38d82fd08523e9c10b82e7016e058c117417184e2043438d86b721ca364ca1f80d502a64e847d341538b320f0a086c271061e53b470f80b91ab216643e3400380160e641d0803b0e46018c1ae837b0f2a4b6c4438003012e04341dc80e507c65b441a98595076904362c9804f870a0d4c2a383ba8007002c1cc803b06f60d0c00182f08017002c04b404986ba0dec1a181bd16c9002e00587270092084c1d0804f01ca043446b8833121e2334031835d06863e9409790cb041a0fbcb14809c821b03940248385060a14ec1a9404983a60124027c10d01c9002e031804f00c602fc138945903a6002cc65815302a201241a58b07081e164c2be833509e20edc916410d8686145404b806307720dec178810d0709059629482f081d70dcc08a835e81d3105c28780eb01da03a469b415b8ec20b1203cc07905c607447b78290824f049c07241598efa1ba4adc40078c120124003404f84260dec30483430d2e14541ae8275009e0bc4b9183ba82ab17dc13c8c6716d5053e08d83af07620c0c04b814f04e20c740aa9009058a0d7407880e482ab0ec4181814f04e20c74137825d075e17dc04b8387048a1e3cb788155032a5a545498dcd069a15520aac11b041a5bec0a6835c829f0c0c1d883af029e054e2fb8136829f3fe41d8414386a6049e2a983ba8237165c2cd9008820b58841ac40e186320d9c19084411b95028e2ce821100c60ec405182870ec202d41788051012d028e03183db06f602d4051809681bf1aec068c4cf14950326525946e81470bdc143876101460a0410840a38d8e028a05ac06305d102862f587270ec220cc17884510709018e050803b00c6032405a980f3016052c0ac825d0b3a166cbb785a10d7a037a05ac59d0b2e018c068839306ea032405080e1050e00ec1b1837b06a61d7c39186bd016a175c9ae40e1814200ec06485ed0d7a025c3918245070a1d7c28280e108da1e54680898d0b460d1a070c3690e7a5982068c06303e2034206fc27d21ce0dca068c59d01a2032404b80a1050e00ec12e80d78bda1af43af87230f2a5b8c236836916920d92068c0a1007603242f686bd00c60dbc1b5814b02b21c5c06895bd0f021dfc2d086c9191209f42cd837281a3018c2cb836b0e2e0dbc0ac81552d06)))) (q (q (ReplayFast.packedGroup 6 0x209c1ba83772db637547f28c6480f3000c004873f04e2396c72f406d9d7201a412b8eca80d3000c0598edf000e0024709806d19d5001e108800300ee3b2c0598ceb07163b7c3ae80071da201a42ca9232800f000c0048e13151202cc76f8ceb1a76375437f8595000d01de2e98eb9095e2a22033c0091401001e0048e13000e39ec632821500cd01b654497231ad101a610c838b14b1019613b821e80c72b045238ab909562ad2027ca3319f61504675404d966e347a01cc0db1a1d00260048002804b10146a040158a5a3c12009c00300120ce400180130eae1c5400a8acf0065005600180130eae1d0c12285930b36013c16c8599002a042c0018f2b00120b8c94c876101d208ac8d1806500c50056001804f05b21664795800905c6004c3ab87430e2a164c94c866d048a1d842cd852307de03a411591a325622c9a009c0030012166c2c981e3009e0b6412285990ea22b3ca5b846700ee0b8c79580132c0e4c6c9b58039027a0ca4012824d016e03140d88a4b27de013403283c7002a2b4489d8ac28027000c004804f00ee0b8c22f84670b32166ca5b8acf0b26078c16c9301048a004c06180b7018a4e2402c80250a460074525871d048e0d240e696570afa06ac034804c8027000c0278077159e0b6412287610b3201b48f580130a46042c03140138006166c0048077009e067c2cc82d905c6119ca5b8acf0b26078c290850b045610c483d8389235246940098ff280ef000c02785990b3652dc16c800900ed01b6001804f0b32166ca5b82d9001201b403bc2bb08de16d47fc406d8006166c027845f08ce1664a5b8acf0012164c0f182e300d32724032c0030012252410880030012151c1ea4063946610c452c404f809e542cae68bb902fd0146389817e809f573408f80030b36542c3a6805b0012164c0f182450b32148c27882e3296e018405b80bb0a1600e4a528a4b009a27240b58948809b000c115800903c610c41c4801513e1012609c80028067148c2cc859b000652dc9ce95cd05b211ba00ac131054d002e10882191bd1000e08d800b00063834122801500ca0ec200ac09700ca0e1400a80330b5a0d0a019c5050ec21c9c09d92e324ca005468080332d520d0a019c46b00661b24a8282132b260d8a023c7230ece20cc732883d00f500f6bac82448007018c00182748067046c019403b87960242019c00b00c600cc0018065075e00f404b835d063a00ec3918063075a1d9c3ca92db161a0412022c8631cc500f6005837a806700cc005ce0d009238342c98a6b1c1a1664022800b02a20ebc01e80472dda0eb4027400b9c1a166401e8047001601141098303012e5bfc01d85ed0e4e0eb402640479c1a1664023404d8f2a0d0c1c282f10a0a0a3a023c04d008e011405f80970e4e5dac36485fd056e38340518c2506860e141a9806904be103c1d798cb160d013618183a10426025c393883325c60d0c1c2803d14820d8a023c00b008a38341a18211012e0ba4178875d00a260241cf882301020912005c0450e92011c0058180808f011c03283af007a038401d806d009a084a036c04700ca0ebc01e96ed075a0114027c0811065011e70680452dfe29aa022c0771c1a011c031804f008a01b4208809d010a0e9403c944f1c1a104404282130bde166418183a108420464336863d0112230203cc04f00c63834023804500da104404283a50dda166404e811900f20912044d7cb012d0216157948680ef01dc7068047009e018c37685f72de201140368a9308221e44080878f1b6616642cd835706360a4c156882f25760d3c7b183ce80ef011c027804500da38342088791010a17dcc6496f12bfa013c0238063008a01b4706808515265e0c14980770b364e7c1e888e9079d02160238063009e01147068599013a0e9412283030426383408c833500f2061c23580bc80f30c0c03c40779c1a104404e8629290e4fbc376800f138e478419a824480db0274349839b0e06019403b404f9c1a011c0368063009e1b241d28a93047e5e0a027c06d008e3834031804f0dda2a4c9828599010a4ed49e480d104890216706806d00c6011c37680411525013e0368e0d013a018c08c8047009e164c0428a93276e5e0a042ce0d0b320ec40428e0d0b32007c2cd809a809f383403685990762011c2088063009e37342c982611c1a022404e404f9c1a01b40318047009e164c04e8063260a38342cc83b101130464042c24500f3084c20c83350afa493c7c5918d08da0cf2027d3051c1a10442cc95050b26091419a857d066e495492090350926013c706406d80c6011c04e8693073601b4b4a86ed074a471403c8453260e189203cc09d07361a4c108924b08460df410a831280db02741cd8693260a10e4032807900da1134ae690ac80f302741cd869300ef13c41db924300db108c1c240658b323832031c0491c19011e70680470093166400a404786861d74b2f8097007638341088301009d008e06188ae802b046c00a8097008e0d44ac44015802a0c741b18023021207c2011c0a300460b8c174809704220d743938215052201e4bc58f7e80470b440ff81d0802b008c18e8213012e018c02481ff05ba019403680151ee901b60858077012e01b4031800b03fe0b7c1c9959101321d7c023874502b25a9c0f395170d921bacaba88d3035a0ff41b7825d052a) (q (ReplayFast.packedGroup 6 0x3eac1b5843d3056068c02981a7245206a690e91170a5a04c20d3c2231a4e37dc5a78e768347007405c805c832f065c0d0c211000208dc04f809d1b55067e02980e0833b3a8c75586cb1d41065e04e824a81cb026407241958a4e05e20c9c053044503de124824b005603da0c8c5ad0589063e011951a804b1c943938062801f48041e34005801e57341088013001e00149ce8123264a11141518597273a111401284af02f200dc8d4402582be10c48d4400980120092001c44b000506360048e5e82fb05f400140b38166000a0c5c3d70005040e0048102826f002409b418780120a820c2c5cf0005060e21b8002830300242d540318062000a0bcc009129105d60da800282e700241e9800282e3129c001416f801206820b2c0030012077a0b1c0090339057e004819e82bb00241c04159801235620aac0090575054e5cb800282a30024577414f80122c9a0a6c009122905260048946828f00244d84145801227fa0a1c009274104f64758002827700246214139801247f2098c009089d04b600488a6824f0fd40014125801228a2090c0091899046e0048c5882330024532410d80125a0a084c009082d041e0049812820b00246ed41018012295a07fcd6d000503f664a800281f75b6c00140f1ac76000a075d5cb000503a6980800281cf4b9c00140e58eb2000a070c75b000503763a8800281b71d0c00140d78012384a06ac0091c15034e0048b1a819b002471640cb8012078a062c00914c102ee0048e34814f002471840a18d0e000a04cc68b000502560048d4080e3002417140538d1a000a027c757000501160048db8800b000c16c8005002200249a080b9024a0d240e580fd01f63cca002c0030d1a001404a919b2386094c04c400580060b640028f47024900160048003008a315c00882d90d1a165c9ce8349268204949c48ff915de5d1c143865b017603f438f82b5294a0f942fb843d102a0014196921124a6094c8f1404580060b64091400f8006029c062868d009e0284001800f216201c484a804f014e031400887510026009c01592ab03f207ec846909100a6117c23294050f1242a48529073216e29a40698193097a0112007c003009e029c062868d008208bc00180a7018a117c85484b701aa4d5c0389095009e003c84682a9019a032c141868b03d607ec84882651e4e1a5c37690ba81ab01c484a804f001e42341548011280a41cc06980a7018a117c854805502f2063c0c8904526d6427a066c003009e029c062868d00221d44009958306c25a6c22f846525ee42a485280cd10c229a485b87892162035c3cf880701a90336001804f014e0314346868b019a4234020822f03f642440f583612d3600443a8958325ee01c484a82a901960a0c9ab87a104ca1a5c06b90b130ba59ac40a40d780e2425405380c508ca4294065828329762a0206ac00300e2425405380c50d16013c066908d05521a34020822f03d6032c14181fb21224eac1aa82650d2e0044a02907301a61194852845f21520d84b4d87512b064bdc42f8a69216e57acb35905b2162063425b82b2819b1c1c0014071a816013e00480032106033484a8211009e0f5cb41404fa12a013c03880090006029c062868b302642ec027868d1ea2088cb37908d0c72117c854404f8006002405380c5122a4e8406582830d161a340098769009e604c10c90bb04461a5cb37908d08be038cb4190a927ce0afc31c9091213e38ac1bf81be819b033410840d1861a186c9928809005d033600182d12106032c05380c50d16093c8469581264a0a72065c0090006029c062868d05c64254593822b0cd6420a064c00915910316001800915f60042053c0c521722b3c02f80c9212a031485c90a52bfe00bc05390a904c6423400f80412106527456f40c98012429406290b9014e42a4a01801f122a10d2062c0c531de4252062c2430866420a061c00901cd01de05e8077059902f60348b34816b01a459540b180d22cc2054c06913d9029651985530a8e337a051c0091c35024604890e0812b02548f2825501334e741ec409584a2093c9ce9212812305140a390728113150467d408584ee2cda031c06915d900460018089012a00448d780630d1a005a038c2191a4d018e9178211001200448d7825504a2480c9ca80008023028c00192990022581c0018095010a48bc34683610112444403880dd00060254917868d01120844519922d28c2488c54c853300c501c6001874306c25a6c0088071067e1c7497b4085800619b43ad4011800602540448a330422026404880110d1a021410c91af03fa0286020822e810b022455a40118142028c008922f01320844a8383712b020004129825124065a048d74011a45e56440448211012a1c6c0428aff0021028e001886701290286004809d01320bfc00d809f06da364c02c40998132027e94c80028133026404ec88f00050266004808903763cd204ac099012a488a04cc8bf012f23840014095814e542c910409181120212046c403050a3b2a044c003111e022484c93872222051c9cf9182811305240a29183279a4442042c009033e3c62040c02b319d01ee0048cc480db002404f8cc480d33ae4003806900da00247098ecb108e35a2036c0071ad233ac004800305da01a476f806d1c263b2c0e28007102e19b43468ed10422068c51782190416) (ReplayFast.packedGroup 6 0x8c422f8014803f03c400d859d003d0066008800301e2167400c801b003f3cacc00801d80a606ca00dc04f264a016c07e846e8033000c2cd800f016600646f381c900890066ac482f501ca00e2008c0110166343c0e4807a802302cc6878003001e0034078866d1976346c3b18011264a166c0c4859d19d6581c66d809109b617cc07e8d148023070c07840038166000c0088d0f15f2004c2a980688023006405980cb001a000c07881c3264a2b3c008810f005e001406480148033047c0784015a0da53ec83740118166000c5a885471689000e00180130051000e00080f103864c945678003063e05c4519800f14a60c941ba80b30196003428a801d13f203e42448115029600bc81b8fcf026a3f42001c00f004e036c07f80e701f6000c03982c707ca5a4400d93bf02a6595cc40801107fa05f40789325023e013c1de812b02a9004607d80ff01ce000c1f2801b277e004c00781610166032c006802701e2036c02180b7028600445679325023e070c9f789c9002a01a41c4811101a236da00ac0b301ce000c009800d00222d44078969104fe070c9928acf0716154c8518b1e8023004c00780db146600a4529822113f1000e00880f10006014c0bf40038166036c00c80150006091200ac0db0032393405c80e7002a003c07d80110036058400f932527de0a7200fc01d0166032c00680270ed20c34038822b15b60574833904d20c64194835890720c1006607d80f10d22039c0258019003e0ff402b86e48057003c529876323d64ab200fc04b003e006401380110036054c17580fb277e595c2d080b301b6010c0a180590b321aec015846b00ba023c97b829c80bb007467f8adb19d215ba02cc04b003e004406f80e68097009c008801b02a60be407d80b301b6012c56a804280971aec03a804a8037000401380db05f64b441a2401181ce02cc065800d004e03c406d830d0e3607341a2801102a6091400d8239003a016430386e7051606340388adb02ba026c833906320c207b4017405981e2014c02f402b816628cc687855300c5003e013867e801b004c09181272b9a03f407480b300560844007800d1466308468d8d15108601ea006c02b0166573407e800f042200240858669109601648c5813b1872072400683c080b3372c52c8de90e0a00c2015c0132b9a03f422281f6804f004c000832301b603c40738289260603ec32682cb1c9a0814100802b004e107420a86ba8023000406d8325035e0042027c18b0219012651981c91a1d00460598010801b00340248c9d016632140af8547029101260af800d009232141bc8fa30b2e2b9a024c15f05ae0522012c0490001001e0598007009e00943ae87630a823772012c025000e00dc028c1bd0166001c0448b5d1096150408283be809f009416882f7005a056c079403782b6053c0de82d1016634547ac8d3b1bd20bdc016935d01262072016c5952d1259c4a8394ed04e25a6c0d589008047000402480070246009401180c3005a06f47b883c1300e212c4128885006e150477f40378a82070467d4023800201240038023005b28cc2ca91eb2d0e04ba011c0010046048c7b98049000e00b40de83c1109620947f4830b0b2a1a8a016c1bd041a0f0442587db2f2a0a8a011c00102460124003801d045641ec2188541006e2d9a00ec00102460544141838b004601c40068211003a08ac004907a803b0a0c0c2950b2bfe017c0308433015a197c00e80b904f500a600389ec80470314010c0d70a82028a00ac14d1aed004602180fa800301440708467000100263ff813e8003025c00480010022563c9828f47008244a4016401180120384348804f0e26189ca85800980020174038809d001203843368053045608440088191004219ac8d18187002a16547954015aa3e22cc9328015012a0cc403d401585a65b0c6194011800208ac038803702f2468a004c011013a067c00a800904220004115807100ba027c010866b2362468c011818f030e092c3f34021829e3664b0e80cc802b000403880f7002a10f4982821108be481200ac4d309a2027c09c819f00020174115808b01da0424287837f0baa4862004c001045601c42ea850f235a06548d14001813a025c037809f00b2050c0a6810701c605649f38021001200041b58717009d0026028845f01c10006000805d013e0024886972f002a4852010d32500b2038c0a68143013e056404b810700de000498d9531279a05040c48d3f00520084092843d2e5e2d5a02cc23d01c201040408058801304640a3823700110206028804100a6036447c4051812e038402780510d2101be04b8133013a01bc12488a92d2e03dcb11982b003a3eac04080e10262031c02e809f245246b490a84010432046c02995fe8263031c02e809f02c6100409891ab0432064caff4131823204c40c086cb0a4a014c14f81d51b45058e04f81a8818f017404f83eb018d04ce04e8097056103960e480d6818f051c90e40c1a3d21b642f58d1a80bb0174063809f01ca084404e96a100020af47af405d818e04cc02e80110b2a058a02ec097018e08c406080e331e20174766921e8267027c7a58257013e3c4a063c097013e3d7c07081a1032e0b24063809d02de027c8ff8249040600acac0836b087a60ac099813082df065c16480c7013a092401582030596560404f821102de))) (q (ReplayFast.packedGroup 6 0x8643389233007d000600480010022044c00d89fd002a167453e40158012084410c86710029006e004800102260844338875d003616742f98a7a803700240008115022627e200ac6c3007d00060048211002a006c00080b30006363c29d8d78800308642398671043219a42f5876513f6006418583f307f6208c560890f11821ccc000876d0c7a007c293801c803f1c9c17985030e21006e00482110ce2086433485eb0e4e0094001801b0a82007c0358e470eca0fcc1fd85170616208c7898733034a007200fc009085e084200ec90f118200043b6863d0c7e12f402a823502f6109200dc6710bd609dc1f3400980120842007c691030500260c180090026014c00e8a328013345400d802f001e0b3c0388609045601ec04181830cda00246938f7f0166343c06080e92da9006e017801b01d2289a00dc183001e1824004875d059e19b4060400f805a182400d86c90002346c00f800f1976004c675818301d209dc03d866d166e347cc5694bf0b3a0974235811d00522be2007c0130306000468d80e919d619b4019800e803f004c67581830002346c074827700f61d7433686090d462cdc68f8033008e32ea00dc01319d600b43b4875d030619b439186090036007c01a80e904ee00e435188fc807300e42ca8d0e8073004c0524035802600b400d8cbb19d601ec3ae81830cda346c39985f30ede336c2ca80488037004c675875d030619b401a8d1b0be6336c2ca801a806b004c67581830cda03a413b804d01d2182413885fd039e04da019c6c900025dac68d402d8026349c0c1802d0132000c09e80330cda182459b8d1f015e32ac68d80350d46388409487610ec63e1c36482871976505c6798271008238fa01ac00319561cec0598d0f0c1201ec2ce803515f100ce6938013030600b404c86090066018c1fc8cdb0072347cb65875f0166343c00181830cda1c8c03d8cab15f2346c472977d11860dd467686c901cd00e60598d0f0006182403d80af19562be468d873b006b071401a82d1033203d465d4035800632ac0c1866d00f638cc1e08cbb109a045c03c40338b3a29bc017c01319d500b6009802d04ee05b42ce8062805b18240c186910cda349c0018165009900ae0298182805314040f0402180263b7a00fc06d1a4d006e00d8d0e803b100c675401b8a7633ea00cc42d00c9005e00980a8800f004c05e4001804a0004003862b036603aa003c007030619b43ae80530422005c5198ab523161b6200bc00703061b4c1088053001208ac038866d0032053c00d82330c7208440298009045601c4336932503862b3c22f8ff7237a0f7c067814f006a124c26f887b0f4201fc03e82d30d8a05a4090801680370964b4f84ad100230847958669022616646324019a64a070c567845f1fe646a48d294fb234d005e004814f2a3e22f4416830b0cde01ea003c0010d92001c51980c51532005c529837900325e0c12e84a502ce2aac2cb8593071500665298a3304222ad410c8e7723d61654015401785ee156ca83827106ea052c35c8a8f0819002e2cb8f38800f060c000801b0eba001c65d807b0016345467d82d71a1e165c009805115f1002e029816b19f5001e0c1800104221ccc003800b0432005a005c01b008a0844336937b036e208c319911d0016005e06680530031002e27e937b105222e430a83ef00660082003c21100020a0c0c1866d0d961b4c0038113021e002c01c8017003709c47fc801a802f37542cd8b128017001c10881830432004c089838b1da2165c029808c800f0844000828303061b2c36986d50d92001c1068219041e004c00b801b1baa002c0298402803709c4081401786f236945b681b9038e09743d99783139d001e009830b104a212c36986cb030619b41088283007200040038dd5017a021c13540078da61b2c0c1866d04220a0c01c80010eba1b2400381690b2e16743408553002e3abc7494007830619b4108830b1052201412d86d30d960a0c01c8001003a0c2c41587e10002001c6f48b5505ee541c0de9792800f0b441858825109620a445c80010ed202fc14181830cda1b24a8f80290036001c00b82f70059006e064802f077d00060c180010cda1b2c369862b0ed21d7468f801f0036014c10880bb157a088c10c833b00720b6c6f8401b8c561da49a286cb0035007e365818304220dd468f87270cda18ac3b4875d01762af400f80530446086401e8ed7022617cc334819d109616742ca812d077d00f60c180530d96384401e8f0a8073408474694ef036e0b540dc81f2805f0dd41bc97051bcd00ae529859d019253ba014c1c929de00a42a98c65017a37542ad837502ad00a63b585a725e63ae40bb884a804f1d7455a8a33060229ea00fcabd003705ac785401982d6028a00bcb130b2e379a00ac30d00490046001802480030374000400f9a3e021468a400d880605ac05a4003801a000c07480b300260232006c0270006004433380e90752003c0069325009e10cc8948aa88023000400180f101b605d432594a1063e039a006c00f14a60844519800301e2028433681450862066a001c00d1466003c52987270006167400880fd0056005c9bd4011802602cc2a7400d82e6000c00680f10166004439380190026007c56793250386013c00d81892c0e024410880151d96035c632806701dd0056089802f20da) (q (ReplayFast.packedGroup 4 0x2840008ab90006060c05080010806004a001c015051a001c0048003000a044c55a4005800600542ce8e9b001a001426d800a801b122c24640038012005400381830422000c33680190db2044c00681830cda1674013400d8b3a22d2001c00f03060844336801500120034008800320261b62001c1830422002433686d9000605942ce8f2a802302cc00396d51e71003600180b3001e084400380090022003488d81652daa143a006c009042200443af8003001a05947a9400d801a206411580711efd004638282190061001e0088021003600241088015043200ec2ce80068027004c7694015802600540588403156900561088013017a004c004838b0031003600480cd001a084400a81830026035c336809904ee0cac2ce80d2802b0004053400d8026033406b800901aa084400a80aa8003005c000800d0199005e006802b00260402006c001001a005c21f800d003a00042cb8b548037004c768401780360036009801d0056003400b80772daa2aaa00bc02b0b2e005c21589ee801b004c015808d0b2e004c015800c803b004c0b480690002007455a81e5002600040048169004a007455a8069022a1c9c01b8022803b004c0b48069005610ac2018a988037000455a401582260312003c0131cf5000600080070b3a002400082110026) (ReplayFast.packedGroup 0 0xc00080e91572000c07480130a823c12001c0030306)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36059 : (runProg 6 (evenMask 217) (s36059,get4 s36059 0) p36059).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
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
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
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
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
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
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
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
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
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
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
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
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h56 h64 h68 h76 h84 h90 h107 h110 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u108 := (R u44 Z2242 44)
  have u46 := (R u110 Z2348 110)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have good : Claims4 f s36059 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3509,Z6965,(R u1 Z3 1)⟩,⟨(R u65 Z849 65),(R (R (R Z4752 u76 76) u84 84) u90 90),(R Z7690 u28 28),(R u65 Z849 65)⟩,⟨Z1736,(R Z5181 u84 84),Z1736,Z1736⟩,⟨(R u121 Z2548 121),Z5597,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z271,Z3694,Z7088,Z271⟩,⟨Z1075,(R Z4860 u76 76),Z1075,Z1075⟩,⟨Z1919,Z5293,Z1919,Z1919⟩,⟨(R Z2689 u56 56),(R Z5719 u107 107),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u65 Z427 65),Z3875,Z7240,(R u65 Z427 65)⟩,⟨(R Z1282 u90 90),Z4953,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u57 Z2089 57),(R Z5390 u90 90),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2940 57),(R Z5806 u107 107),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z683,Z4431,Z7442,Z683⟩,⟨Z1563,(R (R Z5081 u84 84) u90 90),Z1563,Z1563⟩,⟨Z2332,Z5483,Z2332,Z2332⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z6363 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3551,Z7007,(R u65 Z28 65)⟩,⟨Z885,(R (R Z4786 u76 76) u90 90),(R Z7743 u28 28),Z885⟩,⟨Z1765,(R (R (R Z5205 u56 56) u90 90) u120 120),Z1765,Z1765⟩,⟨(R (R Z2607 u118 118) u122 122),Z5627,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z304 7),Z3741,Z7144,(R u7 Z304 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z4877 u76 76),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u110 Z1955 110),(R Z5316 u90 90),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨Z2738,(R (R Z5744 u56 56) u120 120),Z2738,Z2738⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4039 u56 56) u76 76) u120 120),Z7263,(R Z488 u76 76)⟩,⟨Z1369,(R Z5003 u107 107),Z1369,Z1369⟩,⟨(R u110 Z2169 110),(R Z5413 u90 90),(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z5822,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z733 71),Z4567,Z7507,(R u71 Z733 71)⟩,⟨Z1591,(R Z5105 u84 84),Z1591,Z1591⟩,⟨Z2401,Z5502,Z2401,Z2401⟩,⟨Z3373,Z6894,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3609,Z7044,(R u68 (R u65 Z64 65) 68)⟩,⟨Z954,(R Z4805 u76 76),Z7816,Z954⟩,⟨Z1819,Z5243,Z1819,Z1819⟩,⟨Z2637,Z5656,Z2637,Z2637⟩⟩,⟨⟨(R u71 Z326 71),Z3786,Z7172,(R u71 Z326 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z4902 u56 56) u76 76) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1997 7),(R Z5346 u90 90),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z2781 62),Z5762,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R Z4151 u84 84),Z7299,(R (R Z545 u67 67) u107 107)⟩,⟨Z1391,(R Z5024 u107 107),Z1391,Z1391⟩,⟨(R u44 Z2246 44),(R (R Z5440 u56 56) u120 120),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u121 Z3046 121),Z5845,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z772,Z4659,Z7558,Z772⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5141 u84 84),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2437,(R Z5533 u107 107),Z2437,Z2437⟩,⟨Z3422,Z6915,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),Z3644,Z7068,(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84)⟩,⟨Z1032,(R (R (R Z4835 u56 56) u76 76) u120 120),Z1032,Z1032⟩,⟨Z1856,Z5272,Z1856,Z1856⟩,⟨Z2660,(R (R Z5690 u56 56) u120 120),Z2660,Z2660⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),Z3825,Z7197,(R u71 (R u68 Z365 68) 71)⟩,⟨(R Z1229 u84 84),Z4927,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2054 u56 56),(R Z5374 u90 90),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z2863,Z5788,Z2863,Z2863⟩⟩,⟨⟨Z646,(R Z4283 u90 90),Z7364,Z646⟩,⟨(R Z1472 u30 30),(R Z5060 u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u44 Z2262 44),Z5465,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z5869 u56 56) u120 120),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4727 u56 56) u120 120),Z7615,(R Z806 u76 76)⟩,⟨(R u65 Z1695 65),(R (R Z5161 u84 84) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u110 Z2484 110),Z5560,(R u110 Z2484 110),(R u110 Z2484 110)⟩,⟨Z3456,Z6934,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3519,Z6975,(R u1 Z11 1)⟩,⟨(R u65 Z856 65),(R (R Z4762 u76 76) u84 84),Z7705,(R u65 Z856 65)⟩,⟨Z1741,(R Z5188 u84 84),Z1741,Z1741⟩,⟨Z2560,Z5604,Z2560,Z2560⟩⟩,⟨⟨Z289,Z3712,(R Z7097 u28 28),Z289⟩,⟨Z1082,(R (R (R Z4865 u56 56) u76 76) u120 120),Z1082,Z1082⟩,⟨Z1923,Z5297,Z1923,Z1923⟩,⟨Z2695,(R Z5723 u107 107),Z2695,Z2695⟩⟩,⟨⟨Z436,Z3879,Z7245,Z436⟩,⟨(R Z1312 u28 28),(R (R Z4963 u56 56) u120 120),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u57 Z2102 57),(R Z5395 u90 90),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2944 57),(R Z5810 u107 107),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4459 u56 56) u120 120),Z7456,(R Z699 u94 94)⟩,⟨Z1578,(R (R Z5087 u84 84) u90 90),Z1578,Z1578⟩,⟨(R Z2347 u125 125),Z5488,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3318,(R Z6563 u28 28),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3568,Z7020,(R u65 Z32 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4791 u76 76) u90 90),(R Z7753 u28 28),(R (R Z911 u84 84) u90 90)⟩,⟨Z1789,Z5211,Z1789,Z1789⟩,⟨(R (R Z2612 u118 118) u122 122),(R (R Z5635 u56 56) u120 120),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z310 7),Z3755,Z7153,(R u7 Z310 7)⟩,⟨(R u7 Z1135 7),(R Z4885 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u110 Z1965 110),(R Z5321 u90 90),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨Z2744,(R (R Z5750 u56 56) u120 120),Z2744,Z2744⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4067,Z7276,(R (R Z492 u76 76) u90 90)⟩,⟨Z1375,Z5010,Z1375,Z1375⟩,⟨(R u44 Z2195 44),Z5419,(R u44 Z2195 44),(R u44 Z2195 44)⟩,⟨Z3018,Z5830,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z742 71),(R Z4591 u107 107),Z7517,(R u71 Z742 71)⟩,⟨Z1597,(R (R (R Z5112 u56 56) u84 84) u120 120),Z1597,Z1597⟩,⟨Z2408,(R (R Z5506 u56 56) u120 120),Z2408,Z2408⟩,⟨Z3380,Z6899,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3614,Z7051,(R u65 Z68 65)⟩,⟨(R (R Z967 u67 67) u84 84),(R Z4811 u76 76),Z7831,(R (R Z967 u67 67) u84 84)⟩,⟨Z1824,(R Z5259 u107 107),Z1824,Z1824⟩,⟨Z2644,Z5665,Z2644,Z2644⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z3799,Z7179,(R u71 (R Z333 u67 67) 71)⟩,⟨(R u71 Z1172 71),(R Z4908 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2013 71),(R Z5353 u90 90),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2825,Z5767,Z2825,Z2825⟩⟩,⟨⟨(R u44 Z559 44),(R (R (R Z4179 u56 56) u84 84) u120 120),Z7314,(R u44 Z559 44)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5029,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u44 Z2250 44),Z5449,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u121 Z3059 121),(R (R Z5850 u56 56) u120 120),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z777,Z4669,(R Z7578 u28 28),Z777⟩,⟨Z1649,(R (R Z5148 u84 84) u107 107),Z1649,Z1649⟩,⟨(R Z2449 u107 107),Z5540,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3428,Z6920,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3651,(R Z7072 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1051,(R (R Z4840 u76 76) u107 107),Z1051,Z1051⟩,⟨(R Z1865 u108 108),(R Z5277 u107 107),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2664,(R (R Z5702 u56 56) u120 120),Z2664,Z2664⟩⟩,⟨⟨(R u71 Z369 71),Z3837,Z7207,(R u71 Z369 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z4937 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2061,(R Z5378 u90 90),Z2061,Z2061⟩,⟨Z2868,(R Z5792 u107 107),Z2868,Z2868⟩⟩,⟨⟨Z652,Z4331,(R Z7401 u28 28),Z652⟩,⟨Z1490,(R Z5066 u84 84),Z1490,Z1490⟩,⟨Z2295,(R (R Z5470 u56 56) u120 120),Z2295,Z2295⟩,⟨Z3211,Z6029,Z3211,Z3211⟩⟩,⟨⟨(R Z810 u76 76),(R Z4739 u76 76),Z7630,(R Z810 u76 76)⟩,⟨(R u65 Z1703 65),(R Z5165 u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2507,(R (R Z5574 u56 56) u120 120),Z2507,Z2507⟩,⟨Z3471,Z6938,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3525,Z6981,(R u1 Z15 1)⟩,⟨Z869,(R Z4771 u76 76),Z7724,Z869⟩,⟨Z1752,(R Z5192 u84 84),Z1752,Z1752⟩,⟨Z2581,Z5609,Z2581,Z2581⟩⟩,⟨⟨Z293,Z3727,Z7113,Z293⟩,⟨(R Z1102 u30 30),(R (R Z4869 u76 76) u107 107),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1931,Z5302,Z1931,Z1931⟩,⟨(R (R Z2715 u84 84) u120 120),Z5734,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨Z453,Z3884,(R Z7252 u28 28),Z453⟩,⟨Z1353,Z4968,Z1353,Z1353⟩,⟨(R u121 Z2128 121),(R Z5401 u90 90),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2948 57),(R (R (R Z5814 u56 56) u107 107) u120 120),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z713 7),Z4515,Z7472,(R u7 Z713 7)⟩,⟨Z1582,(R (R Z5093 u84 84) u107 107),Z1582,Z1582⟩,⟨(R u126 (R u110 Z2384 110) 126),Z5492,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,⟨Z3325,Z6886,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3574,Z7026,(R u1 Z40 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4795 u76 76) u90 90),(R Z7766 u28 28),(R (R Z916 u84 84) u90 90)⟩,⟨Z1794,Z5216,Z1794,Z1794⟩,⟨Z2623,(R (R Z5644 u56 56) u120 120),Z2623,Z2623⟩⟩,⟨⟨(R u7 Z316 7),Z3763,Z7158,(R u7 Z316 7)⟩,⟨(R u7 Z1143 7),(R Z4889 u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1984 7),(R Z5329 u90 90),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2761,(R Z5754 u107 107),Z2761,Z2761⟩⟩,⟨⟨Z515,(R Z4087 u107 107),Z7290,Z515⟩,⟨Z1381,Z5015,Z1381,Z1381⟩,⟨Z2202,Z5426,Z2202,Z2202⟩,⟨(R u57 Z3022 57),Z5834,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4617 u107 107),(R Z7528 u28 28),(R u71 Z749 71)⟩,⟨Z1602,(R Z5117 u84 84),Z1602,Z1602⟩,⟨Z2423,Z5510,Z2423,Z2423⟩,⟨Z3386,Z6904,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3619,Z7055,(R u7 (R u1 Z99 1) 7)⟩,⟨Z974,(R (R Z4817 u76 76) u107 107),Z7842,Z974⟩,⟨(R u44 Z1832 44),Z5264,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2649,Z5671,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z338 7),Z3805,Z7188,(R u7 Z338 7)⟩,⟨Z1182,(R Z4913 u84 84),Z1182,Z1182⟩,⟨(R u71 Z2021 71),(R Z5363 u90 90),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2840,(R (R Z5776 u56 56) u120 120),Z2840,Z2840⟩⟩,⟨⟨Z621,Z4215,Z7334,Z621⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5039 u56 56) u120 120),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u44 Z2254 44),(R Z5455 u107 107),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3106,Z5856,Z3106,Z3106⟩⟩,⟨⟨Z782,(R (R Z4683 u56 56) u120 120),(R Z7590 u28 28),Z782⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5153 u84 84),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R Z2453 u107 107),Z5545,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3445,Z6925,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3666,Z7076,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1058,(R Z4849 u76 76),Z1058,Z1058⟩,⟨Z1894,(R Z5281 u107 107),Z1894,Z1894⟩,⟨Z2670,Z5709,Z2670,Z2670⟩⟩,⟨⟨(R u1 Z392 1),Z3860,(R Z7217 u28 28),(R u1 Z392 1)⟩,⟨(R u57 Z1244 57),(R Z4944 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2077 u120 120),(R (R Z5382 u90 90) u107 107),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R Z2874 u120 120),(R Z5797 u107 107),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z663,(R (R Z4359 u56 56) u120 120),Z7409,Z663⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5071 u84 84),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2318 u46 46),(R Z5474 u107 107),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R Z3234 u64 64),Z6111,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u1 Z819 1),(R Z4744 u76 76),(R Z7643 u28 28),(R u1 Z819 1)⟩,⟨Z1718,(R Z5170 u84 84),Z1718,Z1718⟩,⟨(R u57 Z2524 57),(R (R Z5581 u56 56) u120 120),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3491,Z6947,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3545,(R Z6998 u28 28),(R u65 Z20 65)⟩,⟨Z879,(R Z4777 u76 76),(R Z7738 u28 28),Z879⟩,⟨Z1758,(R Z5198 u90 90),Z1758,Z1758⟩,⟨Z2586,(R Z5621 u107 107),Z2586,Z2586⟩⟩,⟨⟨Z297,Z3735,(R Z7132 u28 28),Z297⟩,⟨Z1114,(R (R (R (R Z4873 u56 56) u76 76) u107 107) u120 120),Z1114,Z1114⟩,⟨(R Z1949 u46 46),Z5309,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2722,Z5739,Z2722,Z2722⟩⟩,⟨⟨Z462,(R Z3999 u76 76),Z7258,Z462⟩,⟨(R Z1363 u28 28),Z4987,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u44 Z2140 44),(R Z5407 u90 90),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u121 Z2961 121),Z5818,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4544 u56 56) u120 120),Z7493,(R u7 Z720 7)⟩,⟨Z1586,(R (R (R Z5099 u56 56) u84 84) u120 120),Z1586,Z1586⟩,⟨(R u126 (R u110 Z2391 110) 126),(R (R Z5496 u56 56) u120 120),(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,⟨Z3333,Z6890,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3593,Z7038,(R u1 Z44 1)⟩,⟨Z938,(R Z4799 u76 76),Z7788,Z938⟩,⟨(R (R Z1815 u67 67) u107 107),(R (R Z5232 u56 56) u120 120),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨Z2632,(R (R Z5650 u56 56) u120 120),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z321 71),Z3780,Z7165,(R u71 Z321 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z4895 u56 56) u76 76) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1992 7),(R Z5336 u90 90),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2769 u118 118) u125 125),(R (R (R Z5758 u56 56) u107 107) u120 120),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R (R Z4111 u56 56) u120 120),Z7295,(R (R Z540 u67 67) u76 76)⟩,⟨Z1387,Z5020,Z1387,Z1387⟩,⟨Z2209,Z5432,Z2209,Z2209⟩,⟨(R u57 Z3032 57),(R (R Z5840 u56 56) u120 120),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z764,Z4635,Z7541,Z764⟩,⟨Z1606,(R Z5126 u84 84),Z1606,Z1606⟩,⟨Z2429,(R (R Z5518 u56 56) u120 120),Z2429,Z2429⟩,⟨Z3413,Z6908,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),Z3635,Z7061,(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84)⟩,⟨(R (R Z994 u4 4) u28 28),(R Z4827 u76 76),Z7852,(R (R Z994 u4 4) u28 28)⟩,⟨(R u68 Z1848 68),(R Z5268 u107 107),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2656,(R (R (R Z5677 u56 56) u107 107) u120 120),Z2656,Z2656⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),Z3821,(R Z7192 u28 28),(R u71 (R u68 Z361 68) 71)⟩,⟨(R Z1206 u56 56),(R Z4919 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2030,(R Z5369 u90 90),Z2030,Z2030⟩,⟨(R Z2849 u56 56),Z5784,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨Z635,(R Z4263 u90 90),Z7338,Z635⟩,⟨Z1464,(R (R Z5051 u56 56) u120 120),Z1464,Z1464⟩,⟨(R u44 Z2258 44),Z5460,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R (R Z3121 u108 108) u122 122),(R (R Z5861 u56 56) u120 120),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨Z798,(R (R Z4711 u56 56) u120 120),(R Z7595 u28 28),Z798⟩,⟨(R u1 Z1672 1),(R (R Z5157 u84 84) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2463,(R Z5554 u107 107),Z2463,Z2463⟩,⟨Z3451,Z6930,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z267,Z3689,Z7083,Z267⟩,⟨Z1070,(R Z4855 u76 76),Z1070,Z1070⟩,⟨Z1903,Z5285,Z1903,Z1903⟩,⟨Z2680,Z5713,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z418 65),Z3866,Z7227,(R u65 Z418 65)⟩,⟨(R u121 Z1276 121),(R (R (R Z4949 u56 56) u90 90) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2081 u120 120),(R (R Z5386 u90 90) u107 107),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z2935 57),(R Z5801 u107 107),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4387 u107 107),(R Z7424 u28 28),(R (R Z678 u30 30) u46 46)⟩,⟨Z1557,(R (R Z5077 u84 84) u90 90),Z1557,Z1557⟩,⟨(R u110 Z2323 110),(R (R (R Z5478 u56 56) u107 107) u120 120),(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3256,Z6271,Z3256,Z3256⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4748 u56 56) u76 76) u120 120),(R Z7650 u28 28),(R u65 Z840 65)⟩,⟨Z1729,(R (R (R Z5175 u56 56) u84 84) u120 120),Z1729,Z1729⟩,⟨(R u121 Z2541 121),Z5586,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3503,Z6953,Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3510,Z6968,(R u1 Z4 1)⟩,⟨(R u65 Z851 65),(R (R Z4757 u76 76) u84 84),(R Z7692 u28 28),(R u65 Z851 65)⟩,⟨Z1737,(R Z5182 u84 84),Z1737,Z1737⟩,⟨(R u121 Z2550 121),Z5598,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z272,Z3696,Z7090,Z272⟩,⟨Z1076,(R Z4862 u76 76),Z1076,Z1076⟩,⟨Z1920,Z5294,Z1920,Z1920⟩,⟨Z2690,(R Z5720 u107 107),Z2690,Z2690⟩⟩,⟨⟨(R u65 Z428 65),Z3876,Z7241,(R u65 Z428 65)⟩,⟨Z1296,Z4956,Z1296,Z1296⟩,⟨(R u57 Z2093 57),(R Z5391 u90 90),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2941 57),(R Z5807 u107 107),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u110 Z685 110),(R Z4435 u107 107),(R Z7448 u28 28),(R u110 Z685 110)⟩,⟨Z1566,(R (R Z5082 u84 84) u90 90),Z1566,Z1566⟩,⟨Z2334,(R (R Z5485 u56 56) u120 120),Z2334,Z2334⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z6409 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3563,Z7016,(R u65 Z29 65)⟩,⟨Z887,(R (R Z4788 u76 76) u90 90),(R Z7749 u28 28),Z887⟩,⟨Z1773,(R Z5206 u90 90),Z1773,Z1773⟩,⟨(R (R Z2608 u118 118) u122 122),(R (R Z5629 u56 56) u120 120),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z305 7),Z3750,Z7146,(R u7 Z305 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R (R Z4880 u56 56) u76 76) u120 120),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z1957,(R Z5317 u90 90),Z1957,Z1957⟩,⟨Z2740,(R (R Z5747 u56 56) u120 120),Z2740,Z2740⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4047 u76 76),Z7266,(R (R Z489 u76 76) u90 90)⟩,⟨Z1372,Z5005,Z1372,Z1372⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z5414 u90 90),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z5825 u56 56) u120 120),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z736 71),Z4575,(R Z7512 u28 28),(R u71 Z736 71)⟩,⟨Z1592,(R (R Z5106 u84 84) u107 107),Z1592,Z1592⟩,⟨Z2402,(R (R Z5503 u56 56) u120 120),Z2402,Z2402⟩,⟨Z3375,Z6895,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3610,Z7047,(R u68 (R u65 Z65 65) 68)⟩,⟨Z958,(R Z4807 u76 76),Z7825,Z958⟩,⟨(R u44 Z1820 44),(R (R Z5244 u56 56) u120 120),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2640,Z5657,Z2640,Z2640⟩⟩,⟨⟨(R u71 Z330 71),Z3789,Z7173,(R u71 Z330 71)⟩,⟨(R u71 Z1167 71),(R Z4904 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2007 71),(R Z5348 u90 90),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 Z2789 62),Z5763,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z547,(R (R Z4155 u84 84) u107 107),Z7300,Z547⟩,⟨Z1392,(R Z5025 u107 107),Z1392,Z1392⟩,⟨(R u44 Z2247 44),Z5441,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u121 Z3048 121),Z5846,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z773,(R (R Z4663 u56 56) u120 120),Z7559,Z773⟩,⟨Z1637,(R Z5142 u84 84),Z1637,Z1637⟩,⟨Z2441,Z5534,Z2441,Z2441⟩,⟨Z3424,Z6916,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u84 84),Z3645,Z7069,(R (R (R u68 Z193 68) u76 76) u84 84)⟩,⟨Z1044,(R Z4836 u76 76),Z1044,Z1044⟩,⟨(R u68 Z1857 68),Z5273,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2661,Z5691,Z2661,Z2661⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),Z3830,Z7199,(R u71 (R u68 Z366 68) 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z4930,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2055 u56 56),(R Z5375 u90 90),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z2864,(R Z5789 u107 107),Z2864,Z2864⟩⟩,⟨⟨Z647,(R Z4291 u90 90),Z7385,Z647⟩,⟨Z1484,(R Z5062 u84 84),Z1484,Z1484⟩,⟨(R u44 Z2264 44),Z5466,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z5870 u56 56) u120 120),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z807 u76 76),(R Z4734 u76 76),Z7624,(R Z807 u76 76)⟩,⟨(R u65 Z1698 65),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2489,Z5562,Z2489,Z2489⟩,⟨Z3458,Z6935,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3521,Z6976,(R u1 Z12 1)⟩,⟨Z859,(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120),Z7713,Z859⟩,⟨Z1744,(R Z5189 u84 84),Z1744,Z1744⟩,⟨Z2570,(R (R Z5605 u56 56) u120 120),Z2570,Z2570⟩⟩,⟨⟨Z290,Z3713,Z7099,Z290⟩,⟨Z1088,(R Z4866 u76 76),Z1088,Z1088⟩,⟨Z1924,Z5299,Z1924,Z1924⟩,⟨Z2700,(R Z5724 u107 107),Z2700,Z2700⟩⟩,⟨⟨Z440,Z3880,Z7246,Z440⟩,⟨(R (R Z1314 u28 28) u30 30),Z4964,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u121 Z2115 121),(R Z5396 u90 90),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2945 57),(R (R (R Z5811 u56 56) u107 107) u120 120),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z705,Z4467,Z7458,Z705⟩,⟨Z1579,(R Z5088 u84 84),Z1579,Z1579⟩,⟨(R u126 (R u110 Z2377 110) 126),Z5489,(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,⟨Z3319,Z6705,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3569,Z7021,(R u65 Z33 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4792 u76 76) u90 90),(R Z7757 u28 28),(R (R Z912 u84 84) u90 90)⟩,⟨Z1790,Z5212,Z1790,Z1790⟩,⟨Z2613,Z5638,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z312 7),Z3756,Z7155,(R u7 Z312 7)⟩,⟨(R u7 Z1137 7),(R (R (R Z4886 u56 56) u76 76) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1973 u118 118),(R (R (R Z5324 u56 56) u90 90) u120 120),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2745,(R (R Z5751 u56 56) u120 120),Z2745,Z2745⟩⟩,⟨⟨Z493,Z4071,Z7278,Z493⟩,⟨Z1376,(R Z5012 u107 107),Z1376,Z1376⟩,⟨(R u44 Z2196 44),(R Z5422 u107 107),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u57 Z3019 57),Z5831,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4595 u107 107),(R Z7522 u28 28),(R u71 Z745 71)⟩,⟨Z1598,(R Z5113 u84 84),Z1598,Z1598⟩,⟨Z2411,(R (R Z5507 u56 56) u120 120),Z2411,Z2411⟩,⟨Z3382,Z6900,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3615,Z7052,(R u65 Z69 65)⟩,⟨(R (R Z968 u67 67) u84 84),(R Z4812 u76 76),Z7832,(R (R Z968 u67 67) u84 84)⟩,⟨(R u44 Z1826 44),Z5260,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2645,Z5667,Z2645,Z2645⟩⟩,⟨⟨Z334,Z3800,Z7182,Z334⟩,⟨(R u71 Z1174 71),(R Z4910 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2016 71),(R (R Z5354 u90 90) u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2836,(R (R Z5771 u56 56) u120 120),Z2836,Z2836⟩⟩,⟨⟨Z599,(R Z4191 u90 90),(R Z7322 u28 28),Z599⟩,⟨(R (R Z1442 u84 84) u90 90),Z5035,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u44 Z2251 44),(R (R Z5451 u56 56) u120 120),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R Z3069 u107 107),(R (R Z5851 u56 56) u120 120),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z778,Z4671,Z7583,Z778⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5149 u84 84),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2450 u107 107),(R Z5542 u107 107),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3430,(R Z6922 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3661,Z7073,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1053,(R Z4842 u76 76),Z1053,Z1053⟩,⟨Z1871,(R Z5278 u107 107),Z1871,Z1871⟩,⟨Z2665,(R (R Z5705 u56 56) u120 120),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z370 71),Z3854,Z7208,(R u71 Z370 71)⟩,⟨Z1235,(R Z4941 u90 90),Z1235,Z1235⟩,⟨Z2067,(R (R (R Z5379 u56 56) u90 90) u120 120),Z2067,Z2067⟩,⟨Z2869,(R (R (R Z5793 u56 56) u107 107) u120 120),Z2869,Z2869⟩⟩,⟨⟨Z653,(R Z4335 u107 107),Z7404,Z653⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5067 u84 84),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2310,Z5471,Z2310,Z2310⟩,⟨Z3231,Z6031,Z3231,Z3231⟩⟩,⟨⟨Z811,(R Z4740 u76 76),Z7631,Z811⟩,⟨(R u65 Z1704 65),(R Z5167 u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2509 57),Z5576,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3472,Z6939,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3530,Z6985,(R u1 Z16 1)⟩,⟨Z873,(R Z4773 u76 76),Z7725,Z873⟩,⟨Z1754,(R Z5193 u90 90),Z1754,Z1754⟩,⟨Z2582,(R (R Z5614 u56 56) u120 120),Z2582,Z2582⟩⟩,⟨⟨Z294,Z3729,Z7121,Z294⟩,⟨Z1103,(R (R Z4870 u76 76) u107 107),Z1103,Z1103⟩,⟨Z1937,(R (R Z5304 u56 56) u120 120),Z1937,Z1937⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z5735 u56 56) u120 120),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z456,Z3885,(R Z7254 u28 28),Z456⟩,⟨Z1358,(R (R Z4976 u56 56) u120 120),Z1358,Z1358⟩,⟨(R Z2131 u107 107),(R Z5402 u90 90),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 Z2955 121),(R (R (R Z5815 u56 56) u107 107) u120 120),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z714 7),Z4523,Z7473,(R u7 Z714 7)⟩,⟨Z1583,(R Z5096 u84 84),Z1583,Z1583⟩,⟨(R u126 (R u110 Z2386 110) 126),Z5493,(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,⟨Z3326,Z6887,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3579,Z7029,(R u1 Z41 1)⟩,⟨Z917,(R (R (R (R Z4796 u56 56) u76 76) u90 90) u120 120),(R Z7768 u28 28),Z917⟩,⟨Z1797,(R (R Z5219 u56 56) u120 120),Z1797,Z1797⟩,⟨Z2626,Z5646,Z2626,Z2626⟩⟩,⟨⟨(R u7 Z317 7),Z3775,Z7161,(R u7 Z317 7)⟩,⟨(R u7 Z1145 7),(R Z4890 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1986 7),(R Z5330 u90 90),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2764,(R Z5755 u107 107),Z2764,Z2764⟩⟩,⟨⟨Z517,Z4091,Z7292,Z517⟩,⟨Z1384,Z5016,Z1384,Z1384⟩,⟨Z2204,(R (R Z5428 u56 56) u120 120),Z2204,Z2204⟩,⟨(R u57 Z3029 57),(R (R Z5835 u56 56) u120 120),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4619 u107 107),(R Z7529 u28 28),(R u71 Z751 71)⟩,⟨Z1603,(R Z5121 u84 84),Z1603,Z1603⟩,⟨Z2425,(R Z5512 u107 107),Z2425,Z2425⟩,⟨Z3388,Z6905,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3620,(R Z7058 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z977,(R (R (R Z4823 u56 56) u76 76) u120 120),Z7846,Z977⟩,⟨(R u44 Z1835 44),(R (R Z5265 u56 56) u120 120),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2651,(R Z5673 u107 107),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z342 7),Z3806,Z7189,(R u7 Z342 7)⟩,⟨Z1193,(R Z4915 u84 84),Z1193,Z1193⟩,⟨(R u71 Z2022 71),(R (R Z5364 u90 90) u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2842,(R (R Z5780 u56 56) u120 120),Z2842,Z2842⟩⟩,⟨⟨Z625,Z4227,Z7335,Z625⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5041,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u44 Z2255 44),Z5457,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R (R (R Z3118 u108 108) u122 122) u128 128),(R (R Z5857 u56 56) u120 120),(R (R (R Z3118 u108 108) u122 122) u128 128),(R (R (R Z3118 u108 108) u122 122) u128 128)⟩⟩,⟨⟨Z783,(R (R Z4684 u56 56) u120 120),(R Z7591 u28 28),Z783⟩,⟨Z1659,(R (R (R Z5154 u56 56) u84 84) u120 120),Z1659,Z1659⟩,⟨Z2454,Z5547,Z2454,Z2454⟩,⟨Z3446,Z6926,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3670,Z7077,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1060,(R (R Z4850 u76 76) u107 107),Z1060,Z1060⟩,⟨Z1895,(R (R (R Z5282 u56 56) u107 107) u120 120),Z1895,Z1895⟩,⟨Z2674,Z5710,Z2674,Z2674⟩⟩,⟨⟨(R u1 Z396 1),Z3861,Z7219,(R u1 Z396 1)⟩,⟨(R u57 Z1245 57),(R Z4945 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2078,(R (R Z5383 u90 90) u107 107),Z2078,Z2078⟩,⟨(R Z2875 u120 120),(R Z5798 u107 107),(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4360 u56 56) u120 120),Z7412,(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1499 u125 125),(R Z5072 u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2319 u46 46),(R Z5475 u107 107),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R Z3235 u64 64),Z6127,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u1 Z823 1),(R Z4745 u76 76),(R Z7646 u28 28),(R u1 Z823 1)⟩,⟨Z1720,(R Z5171 u84 84),Z1720,Z1720⟩,⟨(R u57 Z2525 57),Z5583,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3498,Z6948,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3546,Z7002,(R u65 Z21 65)⟩,⟨Z881,(R Z4779 u76 76),(R Z7739 u28 28),Z881⟩,⟨Z1760,(R (R Z5199 u90 90) u107 107),Z1760,Z1760⟩,⟨Z2590,(R (R (R Z5622 u56 56) u107 107) u120 120),Z2590,Z2590⟩⟩,⟨⟨Z298,Z3737,(R Z7134 u28 28),Z298⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z4874 u76 76) u107 107),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z1951,(R (R Z5310 u56 56) u120 120),Z1951,Z1951⟩,⟨Z2729,(R (R Z5740 u56 56) u120 120),Z2729,Z2729⟩⟩,⟨⟨Z464,(R Z4019 u76 76),Z7259,Z464⟩,⟨(R Z1364 u28 28),(R (R Z4988 u56 56) u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u44 Z2151 44),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u121 Z2962 121),Z5819,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z722 7),Z4551,Z7496,(R u7 Z722 7)⟩,⟨Z1588,(R Z5100 u84 84),Z1588,Z1588⟩,⟨(R u126 (R u110 Z2393 110) 126),Z5498,(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,⟨Z3339,(R Z6891 u28 28),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3595,Z7039,(R u1 Z45 1)⟩,⟨Z940,(R Z4800 u76 76),Z7798,Z940⟩,⟨(R (R Z1816 u67 67) u107 107),Z5234,(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨Z2633,(R (R Z5651 u56 56) u120 120),Z2633,Z2633⟩⟩,⟨⟨(R u71 Z322 71),Z3782,Z7166,(R u71 Z322 71)⟩,⟨(R u71 Z1158 71),(R Z4897 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1993 7),(R (R (R Z5337 u56 56) u90 90) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z5759 u107 107),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),Z4119,Z7296,(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨Z1388,(R Z5021 u107 107),Z1388,Z1388⟩,⟨(R u44 Z2243 44),(R Z5434 u107 107),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u57 Z3033 57),Z5842,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z769,(R (R Z4639 u56 56) u120 120),Z7543,Z769⟩,⟨Z1614,(R (R (R Z5135 u56 56) u84 84) u120 120),Z1614,Z1614⟩,⟨Z2430,Z5527,Z2430,Z2430⟩,⟨Z3415,Z6909,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u76 76),Z3637,Z7063,(R (R u68 (R Z189 u67 67) 68) u76 76)⟩,⟨(R (R Z996 u4 4) u28 28),(R Z4828 u76 76),(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨Z1850,Z5269,Z1850,Z1850⟩,⟨Z2657,(R Z5678 u107 107),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z362 71),Z3822,Z7193,(R u71 Z362 71)⟩,⟨(R Z1207 u56 56),(R Z4921 u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2041,(R (R (R Z5370 u56 56) u90 90) u120 120),Z2041,Z2041⟩,⟨(R Z2850 u56 56),Z5785,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z637,(R Z4271 u90 90),Z7340,Z637⟩,⟨(R Z1469 u30 30),(R (R Z5054 u56 56) u120 120),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u44 Z2259 44),(R (R Z5461 u56 56) u120 120),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R (R (R Z3123 u108 108) u122 122) u128 128),(R (R Z5863 u56 56) u120 120),(R (R (R Z3123 u108 108) u122 122) u128 128),(R (R (R Z3123 u108 108) u122 122) u128 128)⟩⟩,⟨⟨Z800,Z4719,(R Z7596 u28 28),Z800⟩,⟨(R u65 Z1689 65),(R (R Z5158 u84 84) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u44 Z2472 44),(R (R (R Z5556 u56 56) u107 107) u120 120),(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3452,Z6931,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z268,Z3690,Z7084,Z268⟩,⟨Z1072,(R (R (R Z4856 u56 56) u76 76) u120 120),Z1072,Z1072⟩,⟨Z1905,(R (R Z5289 u56 56) u120 120),Z1905,Z1905⟩,⟨Z2681,(R (R Z5714 u56 56) u120 120),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z421 65),Z3868,Z7232,(R u65 Z421 65)⟩,⟨(R u121 Z1277 121),(R Z4950 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2082 u120 120),(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z2936 57),(R Z5802 u107 107),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z679,Z4391,Z7436,Z679⟩,⟨Z1558,(R (R Z5078 u84 84) u90 90),Z1558,Z1558⟩,⟨(R u110 Z2325 110),(R Z5479 u107 107),(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3257,Z6307,Z3257,Z3257⟩⟩,⟨⟨(R u65 Z843 65),(R Z4749 u76 76),Z7671,(R u65 Z843 65)⟩,⟨Z1732,(R Z5176 u84 84),Z1732,Z1732⟩,⟨(R u121 Z2542 121),Z5588,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3505,Z6954,Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3512,(R Z6972 u28 28),(R u1 Z7 1)⟩,⟨(R u65 Z853 65),(R (R Z4758 u76 76) u84 84),(R Z7695 u28 28),(R u65 Z853 65)⟩,⟨Z1738,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1738,Z1738⟩,⟨(R u121 Z2551 121),(R Z5599 u107 107),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z285,Z3708,Z7092,Z285⟩,⟨Z1077,(R Z4863 u76 76),Z1077,Z1077⟩,⟨Z1921,(R (R Z5295 u56 56) u120 120),Z1921,Z1921⟩,⟨(R Z2691 u56 56),(R Z5721 u107 107),(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u65 Z430 65),Z3877,Z7242,(R u65 Z430 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z4957 u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u57 Z2095 57),(R Z5393 u90 90),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2942 57),(R (R (R Z5808 u56 56) u107 107) u120 120),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u110 Z687 110),Z4439,(R Z7450 u28 28),(R u110 Z687 110)⟩,⟨Z1574,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),Z1574,Z1574⟩,⟨Z2336,Z5486,Z2336,Z2336⟩,⟨(R Z3263 u125 125),(R Z6411 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3564,Z7017,(R u65 Z30 65)⟩,⟨Z897,(R (R Z4789 u76 76) u90 90),(R Z7751 u28 28),Z897⟩,⟨Z1787,(R Z5207 u90 90),Z1787,Z1787⟩,⟨(R Z2610 u122 122),Z5631,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u7 Z306 7),Z3752,Z7147,(R u7 Z306 7)⟩,⟨Z1129,(R Z4882 u76 76),Z1129,Z1129⟩,⟨(R u110 Z1959 110),(R (R Z5318 u90 90) u107 107),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨Z2741,Z5748,Z2741,Z2741⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4059 u90 90),Z7267,(R (R Z490 u76 76) u90 90)⟩,⟨Z1373,Z5006,Z1373,Z1373⟩,⟨(R u44 Z2191 44),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z5827,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4579 u56 56) u120 120),Z7514,(R u71 Z739 71)⟩,⟨Z1594,(R Z5107 u84 84),Z1594,Z1594⟩,⟨Z2404,Z5504,Z2404,Z2404⟩,⟨Z3376,Z6896,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3611,Z7048,(R u65 Z66 65)⟩,⟨(R (R Z964 u67 67) u84 84),(R Z4809 u76 76),Z7826,(R (R Z964 u67 67) u84 84)⟩,⟨Z1821,(R (R Z5255 u56 56) u120 120),Z1821,Z1821⟩,⟨Z2642,(R (R Z5660 u56 56) u120 120),Z2642,Z2642⟩⟩,⟨⟨(R u71 Z331 71),Z3792,Z7177,(R u71 Z331 71)⟩,⟨(R u71 Z1169 71),(R (R Z4905 u84 84) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2010 71),(R (R (R Z5349 u56 56) u90 90) u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 Z2790 62),Z5764,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u44 Z550 44),(R Z4163 u84 84),Z7301,(R u44 Z550 44)⟩,⟨Z1393,(R (R (R Z5026 u56 56) u107 107) u120 120),Z1393,Z1393⟩,⟨(R u44 Z2248 44),(R Z5445 u107 107),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u121 Z3055 121),(R (R Z5847 u56 56) u120 120),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z774,Z4665,Z7566,Z774⟩,⟨Z1638,(R (R (R Z5145 u56 56) u84 84) u120 120),Z1638,Z1638⟩,⟨Z2443,Z5535,Z2443,Z2443⟩,⟨Z3425,Z6918,Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z194,Z3647,Z7070,Z194⟩,⟨Z1046,(R Z4837 u76 76),Z1046,Z1046⟩,⟨(R u68 Z1860 68),(R (R Z5274 u56 56) u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2662,(R (R Z5695 u56 56) u120 120),Z2662,Z2662⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),Z3833,Z7203,(R u71 (R u68 Z367 68) 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z4931,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2056 u56 56),(R Z5376 u90 90),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z2865,(R Z5790 u107 107),Z2865,Z2865⟩⟩,⟨⟨Z649,(R (R (R Z4303 u56 56) u90 90) u120 120),Z7398,Z649⟩,⟨Z1485,(R Z5063 u84 84),Z1485,Z1485⟩,⟨(R u44 Z2266 44),Z5467,(R u44 Z2266 44),(R u44 Z2266 44)⟩,⟨(R u62 Z3181 62),Z5871,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z808,(R (R Z4735 u76 76) u90 90),Z7625,Z808⟩,⟨(R u65 Z1700 65),(R (R Z5163 u84 84) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u110 Z2495 110),Z5565,(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨Z3469,(R Z6936 u28 28),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3522,Z6977,(R u1 Z13 1)⟩,⟨Z864,(R (R Z4766 u76 76) u84 84),Z7716,Z864⟩,⟨Z1746,(R (R (R Z5190 u56 56) u84 84) u120 120),Z1746,Z1746⟩,⟨Z2576,Z5607,Z2576,Z2576⟩⟩,⟨⟨Z291,Z3725,Z7102,Z291⟩,⟨(R Z1097 u30 30),(R Z4867 u76 76),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1925,(R (R Z5300 u56 56) u120 120),Z1925,Z1925⟩,⟨Z2706,Z5728,Z2706,Z2706⟩⟩,⟨⟨Z446,Z3881,(R Z7248 u28 28),Z446⟩,⟨Z1341,Z4965,Z1341,Z1341⟩,⟨(R u121 Z2117 121),(R Z5397 u90 90),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2946 57),(R Z5812 u107 107),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z707 7),Z4469,Z7468,(R u7 Z707 7)⟩,⟨Z1580,(R Z5089 u84 84),Z1580,Z1580⟩,⟨(R u126 (R u110 Z2380 110) 126),Z5490,(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,⟨Z3321,Z6884,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3570,Z7022,(R (R u65 Z34 65) u67 67)⟩,⟨(R Z913 u84 84),(R (R Z4793 u76 76) u90 90),(R Z7760 u28 28),(R Z913 u84 84)⟩,⟨Z1791,(R Z5213 u107 107),Z1791,Z1791⟩,⟨Z2619,(R (R Z5640 u56 56) u120 120),Z2619,Z2619⟩⟩,⟨⟨(R u7 Z314 7),Z3757,Z7156,(R u7 Z314 7)⟩,⟨(R u7 Z1139 7),(R Z4887 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1977,(R Z5325 u90 90),Z1977,Z1977⟩,⟨Z2757,Z5752,Z2757,Z2757⟩⟩,⟨⟨Z503,Z4079,Z7281,Z503⟩,⟨Z1377,Z5013,Z1377,Z1377⟩,⟨(R u44 Z2198 44),Z5424,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u57 Z3020 57),(R (R Z5832 u56 56) u120 120),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4607 u107 107),(R Z7524 u28 28),(R u71 Z746 71)⟩,⟨Z1600,(R Z5114 u84 84),Z1600,Z1600⟩,⟨Z2413,Z5508,Z2413,Z2413⟩,⟨Z3384,Z6902,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3616,Z7053,(R u65 Z70 65)⟩,⟨(R Z969 u67 67),(R Z4813 u76 76),Z7835,(R Z969 u67 67)⟩,⟨(R u44 Z1829 44),Z5261,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2646,(R (R Z5669 u56 56) u120 120),Z2646,Z2646⟩⟩,⟨⟨(R u7 Z336 7),Z3801,Z7183,(R u7 Z336 7)⟩,⟨(R u71 Z1175 71),(R Z4911 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2018 71),(R Z5356 u90 90),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2838,Z5772,Z2838,Z2838⟩⟩,⟨⟨Z609,Z4195,Z7326,Z609⟩,⟨(R (R Z1443 u76 76) u90 90),Z5036,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u44 Z2252 44),Z5453,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3071,Z5852,Z3071,Z3071⟩⟩,⟨⟨Z779,Z4679,(R Z7588 u28 28),Z779⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5150 u84 84),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2451,Z5543,Z2451,Z2451⟩,⟨Z3441,Z6923,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3663,Z7074,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1054,(R (R (R Z4846 u56 56) u76 76) u120 120),Z1054,Z1054⟩,⟨Z1879,(R Z5279 u107 107),Z1879,Z1879⟩,⟨Z2666,(R (R Z5706 u56 56) u120 120),Z2666,Z2666⟩⟩,⟨⟨Z387,Z3858,Z7210,Z387⟩,⟨(R u57 Z1239 57),(R Z4942 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2069,(R Z5380 u90 90),Z2069,Z2069⟩,⟨(R Z2872 u120 120),(R Z5795 u107 107),(R Z2872 u120 120),(R Z2872 u120 120)⟩⟩,⟨⟨Z654,Z4339,Z7405,Z654⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5068 u84 84),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2313,Z5472,Z2313,Z2313⟩,⟨(R Z3232 u64 64),Z6051,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4741 u76 76),Z7635,(R u1 Z814 1)⟩,⟨Z1706,(R Z5168 u84 84),Z1706,Z1706⟩,⟨(R u57 Z2512 57),(R (R Z5578 u56 56) u120 120),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3475,Z6940,Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3531,Z6986,(R u1 Z17 1)⟩,⟨Z875,(R Z4774 u76 76),(R Z7734 u28 28),Z875⟩,⟨Z1755,(R Z5195 u90 90),Z1755,Z1755⟩,⟨Z2584,Z5615,Z2584,Z2584⟩⟩,⟨⟨Z295,Z3732,Z7123,Z295⟩,⟨Z1105,(R (R Z4871 u76 76) u107 107),Z1105,Z1105⟩,⟨Z1943,(R (R Z5307 u56 56) u120 120),Z1943,Z1943⟩,⟨(R (R Z2718 u84 84) u120 120),Z5736,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨Z459,Z3886,(R Z7255 u28 28),Z459⟩,⟨Z1359,Z4978,Z1359,Z1359⟩,⟨Z2136,(R (R (R Z5405 u56 56) u90 90) u120 120),Z2136,Z2136⟩,⟨(R u121 Z2956 121),(R Z5816 u107 107),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z716 7),Z4527,Z7474,(R u7 Z716 7)⟩,⟨Z1584,(R Z5097 u84 84),Z1584,Z1584⟩,⟨(R u126 (R u110 Z2388 110) 126),Z5494,(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,⟨Z3327,Z6888,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3589,Z7035,(R u1 Z42 1)⟩,⟨Z921,(R (R Z4797 u76 76) u90 90),Z7777,Z921⟩,⟨(R (R Z1813 u67 67) u107 107),Z5220,(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨Z2629,(R (R Z5647 u56 56) u120 120),Z2629,Z2629⟩⟩,⟨⟨(R u71 Z318 71),Z3776,Z7162,(R u71 Z318 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z4891 u56 56) u76 76) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1987 7),(R (R Z5331 u90 90) u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z5756 u107 107),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z518,Z4095,Z7293,Z518⟩,⟨Z1385,(R (R Z5018 u56 56) u120 120),Z1385,Z1385⟩,⟨Z2206,Z5429,Z2206,Z2206⟩,⟨(R u57 Z3030 57),(R (R Z5836 u56 56) u120 120),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z758,Z4623,(R Z7530 u28 28),Z758⟩,⟨Z1604,(R (R (R Z5124 u56 56) u84 84) u120 120),Z1604,Z1604⟩,⟨Z2426,Z5515,Z2426,Z2426⟩,⟨Z3390,Z6906,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3632,Z7059,(R u7 (R u1 Z101 1) 7)⟩,⟨Z983,(R Z4825 u76 76),Z7847,Z983⟩,⟨Z1845,Z5266,Z1845,Z1845⟩,⟨Z2652,(R Z5675 u107 107),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z343 7),Z3808,Z7190,(R u7 Z343 7)⟩,⟨Z1199,(R Z4916 u84 84),Z1199,Z1199⟩,⟨(R u71 Z2023 71),(R Z5366 u90 90),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2843,Z5781,Z2843,Z2843⟩⟩,⟨⟨Z628,(R (R Z4241 u56 56) u120 120),Z7336,Z628⟩,⟨Z1447,(R (R Z5044 u56 56) u120 120),Z1447,Z1447⟩,⟨(R u44 Z2256 44),Z5458,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R (R Z3119 u122 122) u128 128),Z5859,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨Z787,Z4691,(R Z7592 u28 28),Z787⟩,⟨(R u1 Z1663 1),(R Z5155 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u44 Z2459 44),(R (R Z5548 u56 56) u120 120),(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3447,Z6927,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3675,Z7080,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1064,(R Z4852 u76 76),Z1064,Z1064⟩,⟨Z1897,(R Z5283 u107 107),Z1897,Z1897⟩,⟨Z2675,Z5711,Z2675,Z2675⟩⟩,⟨⟨(R u1 Z398 1),Z3862,Z7220,(R u1 Z398 1)⟩,⟨(R u57 Z1248 57),(R Z4946 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2079 u120 120),(R (R Z5384 u90 90) u107 107),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R Z2876 u120 120),(R (R (R Z5799 u56 56) u107 107) u120 120),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4379,(R Z7413 u28 28),(R (R Z676 u30 30) u46 46)⟩,⟨Z1553,(R (R Z5073 u84 84) u90 90),Z1553,Z1553⟩,⟨(R Z2320 u46 46),(R Z5476 u107 107),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3254,(R Z6131 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R u1 Z825 1),(R Z4746 u76 76),(R Z7647 u28 28),(R u1 Z825 1)⟩,⟨Z1724,(R Z5172 u84 84),Z1724,Z1724⟩,⟨(R u121 Z2535 121),(R (R Z5584 u56 56) u120 120),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3500,Z6951,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3547,Z7003,(R u65 Z22 65)⟩,⟨Z882,(R (R (R Z4781 u56 56) u76 76) u120 120),(R Z7740 u28 28),Z882⟩,⟨Z1761,(R Z5201 u90 90),Z1761,Z1761⟩,⟨Z2596,(R Z5623 u107 107),Z2596,Z2596⟩⟩,⟨⟨(R u7 Z302 7),Z3738,(R Z7136 u28 28),(R u7 Z302 7)⟩,⟨(R Z1125 u118 118),(R (R Z4875 u76 76) u107 107),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u110 Z1952 110),(R (R Z5311 u56 56) u120 120),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨Z2731,Z5741,Z2731,Z2731⟩⟩,⟨⟨Z484,(R Z4023 u76 76),Z7260,Z484⟩,⟨(R Z1365 u28 28),Z4990,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2161 u46 46),(R Z5410 u90 90),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2963 121),(R (R Z5820 u56 56) u120 120),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4555 u107 107),(R Z7502 u28 28),(R u7 Z723 7)⟩,⟨Z1589,(R Z5101 u84 84),Z1589,Z1589⟩,⟨(R u126 (R u110 Z2394 110) 126),(R (R Z5500 u56 56) u120 120),(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,⟨Z3341,Z6892,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3596,Z7040,(R u68 (R u65 Z62 65) 68)⟩,⟨Z942,(R Z4803 u76 76),Z7801,Z942⟩,⟨(R (R Z1817 u67 67) u107 107),Z5240,(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨Z2634,Z5653,Z2634,Z2634⟩⟩,⟨⟨(R u71 Z324 71),Z3783,Z7170,(R u71 Z324 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z4898 u56 56) u76 76) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1995 7),(R Z5339 u90 90),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z2777 62),(R Z5760 u107 107),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R Z4139 u84 84),(R Z7297 u28 28),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨Z1389,(R Z5022 u107 107),Z1389,Z1389⟩,⟨(R u44 Z2244 44),Z5437,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u57 Z3034 57),Z5843,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z770,Z4647,Z7547,Z770⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5138 u84 84),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2431,Z5531,Z2431,Z2431⟩,⟨Z3417,Z6911,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),Z3641,Z7066,(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨Z1023,(R (R Z4829 u76 76) u107 107),Z1023,Z1023⟩,⟨(R u68 Z1851 68),Z5270,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2658,(R (R Z5684 u56 56) u120 120),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z363 71),Z3823,Z7195,(R u71 Z363 71)⟩,⟨Z1210,Z4924,Z1210,Z1210⟩,⟨Z2052,(R Z5371 u90 90),Z2052,Z2052⟩,⟨Z2851,(R (R Z5786 u56 56) u120 120),Z2851,Z2851⟩⟩,⟨⟨Z641,(R Z4275 u90 90),Z7347,Z641⟩,⟨(R Z1470 u30 30),(R (R Z5055 u56 56) u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u44 Z2260 44),Z5462,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z5866 u56 56) u120 120),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z804,(R (R Z4723 u56 56) u120 120),Z7605,Z804⟩,⟨(R u65 Z1692 65),(R (R Z5159 u84 84) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z5558 u107 107),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3454,Z6932,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z269,Z3691,Z7086,Z269⟩,⟨Z1073,(R Z4858 u76 76),Z1073,Z1073⟩,⟨Z1909,Z5291,Z1909,Z1909⟩,⟨Z2682,Z5715,Z2682,Z2682⟩⟩,⟨⟨(R u65 Z422 65),Z3873,Z7236,(R u65 Z422 65)⟩,⟨(R u121 Z1279 121),(R Z4951 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2083,(R (R Z5388 u90 90) u107 107),Z2083,Z2083⟩,⟨(R u57 Z2938 57),(R Z5803 u107 107),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z680,Z4399,Z7437,Z680⟩,⟨Z1559,(R (R (R Z5079 u84 84) u90 90) u107 107),Z1559,Z1559⟩,⟨(R u110 Z2328 110),(R Z5480 u107 107),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z6311 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4750 u76 76),Z7680,(R u65 Z845 65)⟩,⟨Z1734,(R Z5178 u84 84),Z1734,Z1734⟩,⟨(R u121 Z2544 121),(R Z5589 u107 107),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3506,Z6956,Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3517,Z6973,(R u1 Z9 1)⟩,⟨(R u65 Z854 65),(R (R (R Z4759 u76 76) u84 84) u107 107),Z7703,(R u65 Z854 65)⟩,⟨Z1740,(R (R (R Z5187 u56 56) u84 84) u120 120),Z1740,Z1740⟩,⟨Z2556,Z5603,Z2556,Z2556⟩⟩,⟨⟨Z287,Z3710,Z7093,Z287⟩,⟨Z1079,(R Z4864 u76 76),Z1079,Z1079⟩,⟨Z1922,Z5296,Z1922,Z1922⟩,⟨Z2694,(R (R (R Z5722 u56 56) u107 107) u120 120),Z2694,Z2694⟩⟩,⟨⟨(R u65 Z431 65),Z3878,Z7243,(R u65 Z431 65)⟩,⟨(R (R Z1311 u28 28) u30 30),Z4958,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u57 Z2100 57),(R (R (R Z5394 u56 56) u90 90) u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2943 57),(R Z5809 u107 107),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u110 Z693 110),Z4443,(R Z7451 u28 28),(R u110 Z693 110)⟩,⟨Z1577,(R (R Z5086 u84 84) u90 90),Z1577,Z1577⟩,⟨Z2339,Z5487,Z2339,Z2339⟩,⟨Z3317,Z6419,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3566,Z7019,(R u65 Z31 65)⟩,⟨Z909,(R (R (R Z4790 u76 76) u90 90) u107 107),(R Z7752 u28 28),Z909⟩,⟨Z1788,Z5210,Z1788,Z1788⟩,⟨(R (R Z2611 u118 118) u122 122),Z5634,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z309 7),Z3754,Z7152,(R u7 Z309 7)⟩,⟨(R u7 Z1132 7),(R Z4883 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1963,(R Z5320 u90 90),Z1963,Z1963⟩,⟨Z2743,Z5749,Z2743,Z2743⟩⟩,⟨⟨(R Z491 u90 90),Z4063,Z7275,(R Z491 u90 90)⟩,⟨Z1374,(R (R Z5009 u56 56) u120 120),Z1374,Z1374⟩,⟨(R u44 Z2194 44),(R (R (R Z5416 u56 56) u90 90) u120 120),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z5829 u56 56) u120 120),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z740 71),Z4587,Z7515,(R u71 Z740 71)⟩,⟨Z1595,(R Z5109 u84 84),Z1595,Z1595⟩,⟨Z2407,Z5505,Z2407,Z2407⟩,⟨Z3378,Z6898,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3613,Z7050,(R u65 Z67 65)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R (R Z4810 u56 56) u76 76) u120 120),Z7830,(R (R Z966 u67 67) u84 84)⟩,⟨(R u44 Z1823 44),Z5258,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2643,(R Z5663 u107 107),Z2643,Z2643⟩⟩,⟨⟨(R u71 Z332 71),Z3795,(R Z7178 u28 28),(R u71 Z332 71)⟩,⟨(R u71 Z1171 71),(R Z4906 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2012 71),(R Z5352 u90 90),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 Z2792 62),(R (R Z5765 u56 56) u120 120),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u44 Z553 44),(R (R (R Z4177 u56 56) u84 84) u120 120),Z7302,(R u44 Z553 44)⟩,⟨Z1427,(R Z5028 u107 107),Z1427,Z1427⟩,⟨(R u44 Z2249 44),Z5447,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u121 Z3057 121),Z5848,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z775,Z4667,(R Z7568 u28 28),Z775⟩,⟨Z1640,(R Z5146 u84 84),Z1640,Z1640⟩,⟨(R Z2448 u107 107),(R (R Z5539 u56 56) u120 120),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3427,Z6919,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3649,Z7071,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1049,(R Z4839 u76 76),Z1049,Z1049⟩,⟨(R u68 Z1863 68),Z5276,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2663,(R (R Z5699 u56 56) u120 120),Z2663,Z2663⟩⟩,⟨⟨(R u71 Z368 71),Z3835,Z7204,(R u71 Z368 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z4934 u56 56) u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2057,(R Z5377 u90 90),Z2057,Z2057⟩,⟨Z2866,(R Z5791 u107 107),Z2866,Z2866⟩⟩,⟨⟨Z651,Z4327,Z7400,Z651⟩,⟨Z1487,(R (R Z5064 u84 84) u107 107),Z1487,Z1487⟩,⟨(R u44 Z2268 44),Z5469,(R u44 Z2268 44),(R u44 Z2268 44)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R Z5872 u56 56) u120 120),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R Z809 u76 76),(R Z4736 u76 76),Z7626,(R Z809 u76 76)⟩,⟨(R u65 Z1701 65),(R (R Z5164 u84 84) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2505 u108 108) u128 128),(R (R Z5569 u56 56) u120 120),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3470,Z6937,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3524,Z6979,(R u1 Z14 1)⟩,⟨Z866,(R (R Z4768 u76 76) u90 90),Z7721,Z866⟩,⟨Z1750,(R (R (R Z5191 u56 56) u84 84) u120 120),Z1750,Z1750⟩,⟨Z2579,(R Z5608 u107 107),Z2579,Z2579⟩⟩,⟨⟨Z292,Z3726,Z7107,Z292⟩,⟨(R Z1098 u30 30),(R (R Z4868 u76 76) u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1928,Z5301,Z1928,Z1928⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z5729 u56 56) u120 120),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z452,Z3882,(R Z7251 u28 28),Z452⟩,⟨Z1352,Z4966,Z1352,Z1352⟩,⟨(R u121 Z2119 121),(R (R (R Z5400 u56 56) u90 90) u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2947 57),(R Z5813 u107 107),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z710 7),Z4473,Z7469,(R u7 Z710 7)⟩,⟨Z1581,(R Z5092 u84 84),Z1581,Z1581⟩,⟨(R u126 (R u110 Z2382 110) 126),(R (R Z5491 u56 56) u120 120),(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,⟨Z3323,Z6885,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z35,Z3572,Z7024,Z35⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4794 u76 76) u90 90),(R Z7761 u28 28),(R (R Z914 u84 84) u90 90)⟩,⟨Z1792,Z5215,Z1792,Z1792⟩,⟨Z2620,Z5642,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z315 7),Z3759,Z7157,(R u7 Z315 7)⟩,⟨(R u7 Z1141 7),(R Z4888 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1981 7),(R Z5326 u90 90),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2758,(R Z5753 u107 107),Z2758,Z2758⟩⟩,⟨⟨Z514,Z4083,Z7285,Z514⟩,⟨Z1378,Z5014,Z1378,Z1378⟩,⟨Z2200,Z5425,Z2200,Z2200⟩,⟨(R u57 Z3021 57),Z5833,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4611 u56 56) u107 107) u120 120),(R Z7526 u28 28),(R u71 Z748 71)⟩,⟨Z1601,(R Z5116 u84 84),Z1601,Z1601⟩,⟨Z2420,Z5509,Z2420,Z2420⟩,⟨Z3385,Z6903,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3618,Z7054,(R u65 Z71 65)⟩,⟨Z971,(R Z4816 u76 76),Z7841,Z971⟩,⟨Z1830,Z5262,Z1830,Z1830⟩,⟨Z2647,Z5670,Z2647,Z2647⟩⟩,⟨⟨(R u7 Z337 7),Z3803,Z7186,(R u7 Z337 7)⟩,⟨Z1177,(R (R Z4912 u84 84) u107 107),Z1177,Z1177⟩,⟨(R u71 Z2019 71),(R (R (R Z5360 u56 56) u90 90) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2839,Z5774,Z2839,Z2839⟩⟩,⟨⟨Z620,Z4213,Z7332,Z620⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5038,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u44 Z2253 44),Z5454,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z5854 u56 56) u120 120),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z780,(R (R Z4681 u56 56) u120 120),(R Z7589 u28 28),Z780⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5151 u84 84),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R Z2452 u107 107),Z5544,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3443,Z6924,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3665,Z7075,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1056,(R Z4847 u76 76),Z1056,Z1056⟩,⟨Z1893,(R Z5280 u107 107),Z1893,Z1893⟩,⟨Z2668,(R Z5708 u107 107),Z2668,Z2668⟩⟩,⟨⟨(R u1 Z389 1),Z3859,Z7212,(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),(R (R Z4943 u90 90) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2074,(R Z5381 u90 90),Z2074,Z2074⟩,⟨(R Z2873 u120 120),(R Z5796 u107 107),(R Z2873 u120 120),(R Z2873 u120 120)⟩⟩,⟨⟨Z657,Z4343,Z7408,Z657⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R (R Z5070 u56 56) u84 84) u120 120),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2316 u46 46),(R Z5473 u107 107),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R Z3233 u64 64),Z6059,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4742 u76 76) u107 107),Z7638,(R u1 Z817 1)⟩,⟨Z1712,(R (R (R Z5169 u56 56) u84 84) u120 120),Z1712,Z1712⟩,⟨(R u57 Z2518 57),Z5580,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3489,Z6941,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3534,(R Z6995 u28 28),(R u1 Z18 1)⟩,⟨Z877,(R (R Z4775 u76 76) u107 107),(R Z7736 u28 28),Z877⟩,⟨Z1757,(R Z5197 u90 90),Z1757,Z1757⟩,⟨Z2585,(R Z5617 u107 107),Z2585,Z2585⟩⟩,⟨⟨Z296,Z3733,(R Z7131 u28 28),Z296⟩,⟨Z1108,(R (R Z4872 u76 76) u107 107),Z1108,Z1108⟩,⟨(R Z1945 u46 46),Z5308,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2719,Z5738,Z2719,Z2719⟩⟩,⟨⟨Z461,Z3898,(R Z7256 u28 28),Z461⟩,⟨Z1360,Z4980,Z1360,Z1360⟩,⟨(R u44 Z2138 44),(R Z5406 u90 90),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u121 Z2957 121),Z5817,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4543 u56 56) u120 120),(R Z7491 u28 28),(R u7 Z719 7)⟩,⟨Z1585,(R Z5098 u84 84),Z1585,Z1585⟩,⟨(R u126 (R u110 Z2390 110) 126),Z5495,(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,⟨Z3328,Z6889,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3591,Z7037,(R u1 Z43 1)⟩,⟨Z926,(R (R Z4798 u76 76) u90 90),Z7780,Z926⟩,⟨(R Z1814 u67 67),Z5227,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2630,Z5649,Z2630,Z2630⟩⟩,⟨⟨(R u71 Z320 71),Z3778,Z7164,(R u71 Z320 71)⟩,⟨(R u7 Z1148 7),(R Z4893 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1990 7),(R Z5332 u90 90),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z5757 u107 107),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z519,Z4107,Z7294,Z519⟩,⟨Z1386,Z5019,Z1386,Z1386⟩,⟨Z2207,Z5431,Z2207,Z2207⟩,⟨(R u57 Z3031 57),Z5838,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z761,Z4627,Z7539,Z761⟩,⟨Z1605,(R Z5125 u84 84),Z1605,Z1605⟩,⟨Z2427,Z5516,Z2427,Z2427⟩,⟨Z3412,(R Z6907 u28 28),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z180 68),Z3633,Z7060,(R u68 Z180 68)⟩,⟨(R Z992 u28 28),(R Z4826 u76 76),Z7848,(R Z992 u28 28)⟩,⟨Z1847,Z5267,Z1847,Z1847⟩,⟨Z2655,(R Z5676 u107 107),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z344 7),Z3818,Z7191,(R u7 Z344 7)⟩,⟨(R Z1205 u56 56),(R (R (R Z4918 u56 56) u84 84) u120 120),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2024,(R Z5367 u90 90),Z2024,Z2024⟩,⟨(R Z2848 u56 56),(R (R Z5783 u56 56) u120 120),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z631,(R (R Z4243 u56 56) u120 120),Z7337,Z631⟩,⟨Z1461,(R (R Z5048 u56 56) u120 120),Z1461,Z1461⟩,⟨(R u44 Z2257 44),Z5459,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R Z5860 u56 56) u120 120),(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨Z794,(R (R Z4699 u56 56) u120 120),(R Z7594 u28 28),Z794⟩,⟨(R u1 Z1666 1),(R Z5156 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u44 Z2461 44),(R Z5553 u107 107),(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3449,Z6929,Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z247,Z3677,Z7082,Z247⟩,⟨Z1067,(R Z4853 u76 76),Z1067,Z1067⟩,⟨Z1900,(R Z5284 u107 107),Z1900,Z1900⟩,⟨Z2676,Z5712,Z2676,Z2676⟩⟩,⟨⟨(R u65 Z415 65),Z3864,Z7222,(R u65 Z415 65)⟩,⟨(R u121 Z1274 121),(R Z4947 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2080 u120 120),(R (R Z5385 u90 90) u107 107),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z2877,(R Z5800 u107 107),Z2877,Z2877⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4383,Z7421,(R (R Z677 u30 30) u46 46)⟩,⟨Z1554,(R (R Z5075 u84 84) u90 90),Z1554,Z1554⟩,⟨Z2321,(R Z5477 u107 107),Z2321,Z2321⟩,⟨Z3255,Z6163,Z3255,Z3255⟩⟩,⟨⟨(R u1 Z827 1),(R Z4747 u76 76),(R Z7649 u28 28),(R u1 Z827 1)⟩,⟨Z1726,(R Z5174 u84 84),Z1726,Z1726⟩,⟨(R u121 Z2538 121),(R (R Z5585 u56 56) u120 120),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3501,Z6952,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3550,Z7006,(R u65 Z23 65)⟩,⟨Z884,(R (R Z4784 u76 76) u90 90),(R Z7741 u28 28),Z884⟩,⟨Z1763,(R Z5204 u90 90),Z1763,Z1763⟩,⟨Z2602,(R Z5624 u107 107),Z2602,Z2602⟩⟩,⟨⟨(R u7 Z303 7),Z3739,Z7140,(R u7 Z303 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z4876 u76 76),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z1954,(R Z5313 u90 90),Z1954,Z1954⟩,⟨Z2735,Z5742,Z2735,Z2735⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4027 u76 76),Z7262,(R (R Z487 u76 76) u90 90)⟩,⟨Z1368,Z5002,Z1368,Z1368⟩,⟨(R u110 Z2167 110),(R (R (R Z5412 u56 56) u90 90) u120 120),(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z5821,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z725 7),Z4559,Z7504,(R u7 Z725 7)⟩,⟨Z1590,(R Z5102 u84 84),Z1590,Z1590⟩,⟨(R u110 Z2396 110),Z5501,(R u110 Z2396 110),(R u110 Z2396 110)⟩,⟨Z3372,Z6893,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3606,Z7042,(R u68 (R u65 Z63 65) 68)⟩,⟨Z943,(R (R Z4804 u76 76) u107 107),Z7810,Z943⟩,⟨Z1818,Z5241,Z1818,Z1818⟩,⟨Z2635,(R Z5654 u107 107),Z2635,Z2635⟩⟩,⟨⟨(R u71 Z325 71),Z3784,Z7171,(R u71 Z325 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z4901 u56 56) u76 76) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1996 7),(R Z5341 u90 90),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z2780 62),Z5761,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u107 107),(R Z4147 u84 84),Z7298,(R (R (R Z544 u67 67) u76 76) u107 107)⟩,⟨Z1390,(R Z5023 u107 107),Z1390,Z1390⟩,⟨(R u44 Z2245 44),Z5438,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u121 Z3045 121),(R (R Z5844 u56 56) u120 120),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z771,Z4651,Z7549,Z771⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5139 u84 84) u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2435,Z5532,Z2435,Z2435⟩,⟨Z3420,Z6912,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),Z3642,Z7067,(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84)⟩,⟨Z1030,(R Z4834 u76 76),Z1030,Z1030⟩,⟨(R u68 Z1854 68),Z5271,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2659,Z5688,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z364 71),Z3824,Z7196,(R u71 Z364 71)⟩,⟨Z1222,Z4926,Z1222,Z1222⟩,⟨(R Z2053 u56 56),(R (R Z5373 u90 90) u107 107),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z2862,(R (R Z5787 u56 56) u120 120),Z2862,Z2862⟩⟩,⟨⟨Z644,(R (R Z4279 u90 90) u107 107),(R Z7353 u28 28),Z644⟩,⟨(R Z1471 u30 30),(R Z5058 u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u44 Z2261 44),(R Z5464 u107 107),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z5867 u56 56) u120 120),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4724 u56 56) u120 120),Z7613,(R Z805 u76 76)⟩,⟨(R u65 Z1694 65),(R (R Z5160 u84 84) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u110 Z2482 110),Z5559,(R u110 Z2482 110),(R u110 Z2482 110)⟩,⟨Z3455,Z6933,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z270,Z3692,Z7087,Z270⟩,⟨Z1074,(R (R Z4859 u76 76) u107 107),Z1074,Z1074⟩,⟨Z1914,Z5292,Z1914,Z1914⟩,⟨Z2686,(R Z5718 u107 107),Z2686,Z2686⟩⟩,⟨⟨(R u65 Z424 65),Z3874,(R Z7238 u28 28),(R u65 Z424 65)⟩,⟨(R u121 Z1280 121),Z4952,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2086 57),(R (R Z5389 u90 90) u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2939 57),(R (R (R Z5804 u56 56) u107 107) u120 120),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u110 Z682 110),(R (R Z4411 u56 56) u120 120),Z7439,(R u110 Z682 110)⟩,⟨Z1560,(R (R Z5080 u84 84) u90 90),Z1560,Z1560⟩,⟨(R u110 Z2330 110),Z5482,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R (R Z3259 u125 125) u128 128),Z6359,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4751 u76 76) u84 84),(R Z7688 u28 28),(R u65 Z847 65)⟩,⟨Z1735,(R (R (R Z5180 u56 56) u84 84) u120 120),Z1735,Z1735⟩,⟨(R u121 Z2547 121),(R (R Z5595 u56 56) u120 120),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3508,(R Z6961 u28 28),Z3508,Z3508⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36059 ok36059)
