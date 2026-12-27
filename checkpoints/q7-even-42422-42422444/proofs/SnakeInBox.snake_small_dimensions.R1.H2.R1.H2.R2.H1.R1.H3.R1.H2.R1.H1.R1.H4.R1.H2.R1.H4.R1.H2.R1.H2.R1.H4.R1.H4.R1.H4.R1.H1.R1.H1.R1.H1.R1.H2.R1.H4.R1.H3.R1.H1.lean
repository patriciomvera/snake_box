import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s24161 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 900819990092513334) (lf 155653) (lf 155653)) (node (lf 56628540203047) (lf 136351925076026) (lf 56628540203047) (lf 56628540203047)) (node (lf 51132458688581) (lf 6051207670890045292552) (lf 51132458688581) (lf 51132458688581)) (node (lf 2023607) (lf 1044946176573243466) (lf 2023607) (lf 2023607))) (node (node (lf 614411) (lf 83569594925080) (lf 614411) (lf 614411)) (node (lf 35737416572945) (lf 8265042165009354391606) (lf 35737416572945) (lf 35737416572945)) (node (lf 14967005335) (lf 7305793433487435923464) (lf 14967005335) (lf 14967005335)) (lf 3293467)) (node (node (lf 10268876933) (lf 622632) (lf 10268876933) (lf 10268876933)) (node (lf 34638576148527) (lf 105560230428736) (lf 34638576148527) (lf 34638576148527)) (node (lf 12986944728738600452128) (lf 7453250300183650320406) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3391845)) (node (node (lf 4228112411) (lf 819244) (lf 4228112411) (lf 4228112411)) (node (lf 954873085387358340) (lf 136347495776332) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 13355992209000575549482) (lf 891813892295540772) (lf 13355992209000575549482) (lf 13355992209000575549482)) (lf 83571944275992))) (node (node (node (lf 1597579) (lf 1008908580441292858) (lf 1597579) (lf 1597579)) (node (lf 26940786647049) (lf 126457259802696) (lf 26940786647049) (lf 26940786647049)) (node (lf 14027448519) (lf 6493974564656153624584) (lf 14027448519) (lf 14027448519)) (node (lf 2089087) (lf 8560181070686570725444) (lf 2089087) (lf 2089087))) (node (node (lf 1302667) (lf 10201366552) (lf 1302667) (lf 1302667)) (node (lf 34638307581975) (lf 9371900852629469298742) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769369) (lf 7305631306099873546252) (lf 66526963769369) (lf 66526963769369)) (lf 3178801)) (node (node (lf 18143619768341) (lf 1144014369366392872) (lf 18143619768341) (lf 18143619768341)) (node (lf 140200551866527) (lf 1035937872303718472) (lf 140200551866527) (lf 140200551866527)) (node (lf 126459072495778) (lf 101165405241370) (lf 126459072495778) (lf 126459072495778)) (lf 3342703)) (node (node (lf 35736342700049) (lf 954873077803057196) (lf 35736342700049) (lf 35736342700049)) (node (lf 8486430125394151096454) (lf 1117009263874359380) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 140203773452463) (lf 7453250308979743342630) (lf 140203773452463) (lf 140203773452463)) (lf 126452897726504))) (node (node (node (lf 11074084997) (lf 116557561364556) (lf 11074084997) (lf 11074084997)) (node (lf 26941055131685) (lf 14227947604) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448521) (lf 8560027915313891016712) (lf 14027448521) (lf 14027448521)) (node (lf 3326211) (lf 1071971067906162768) (lf 3326211) (lf 3326211))) (node (node (lf 3288473609) (lf 900803493458673688) (lf 3288473609) (lf 3288473609)) (node (lf 9076653869361651925158) (lf 9372062982216054931510) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241869901) (lf 6124994653782087483412) (lf 6241869901) (lf 6241869901)) (lf 3547567)) (node (node (lf 101715094462601) (lf 1117002666804314152) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115691323553) (lf 1008916274808094792) (lf 106115691323553) (lf 106115691323553)) (node (lf 128108608413863) (lf 7305793446681575456800) (lf 128108608413863) (lf 128108608413863)) (lf 3219847)) (node (node (lf 15101075617) (lf 119853479051308) (lf 15101075617) (lf 15101075617)) (node (lf 57729259970569) (lf 1117015860944076896) (lf 57729259970569) (lf 57729259970569)) (node (lf 974899) (lf 1044926379995103270) (lf 974899) (lf 974899)) (lf 12214919222))) (node (node (node (lf 1122313) (lf 1035947770391609434) (lf 1122313) (lf 1122313)) (node (lf 11879702699) (lf 16643981412) (lf 11879702699) (lf 11879702699)) (node (lf 1728659) (lf 7010555456314998652936) (lf 1728659) (lf 1728659)) (lf 3244303)) (node (node (lf 1543675923) (lf 1035911484024848408) (lf 1543675923) (lf 1543675923)) (node (lf 34638576050203) (lf 981886980462428218) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967070927) (lf 7674737328758622568468) (lf 14967070927) (lf 14967070927)) (lf 3424597)) (node (node (lf 14698111123) (lf 1117015860944044072) (lf 14698111123) (lf 14698111123)) (node (lf 15235342531) (lf 1144030862041055308) (lf 15235342531) (lf 15235342531)) (node (lf 57731273498665) (lf 7010528450110397169700) (lf 57731273498665) (lf 57731273498665)) (lf 9060319243)) (node (node (lf 12013887651) (lf 119858981978166) (lf 12013887651) (lf 12013887651)) (node (lf 1044945627757707400) (lf 6272523563778688778248) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 2023543) (lf 855785096081817648) (lf 2023543) (lf 2023543)) (lf 15033491552)))) (node (node (node (node (lf 548883) (lf 1008906381149601846) (lf 548883) (lf 548883)) (node (lf 127005875298467) (lf 119859653066816) (lf 127005875298467) (lf 127005875298467)) (node (lf 12248998395249496195084) (lf 7231799291609604079624) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1693419988264583272) (lf 130854232637528) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1663115) (lf 954846689523761176) (lf 1663115) (lf 1663115)) (node (lf 105564995960976) (lf 954863182198439990) (lf 105564995960976) (lf 105564995960976)) (node (lf 135254830104726) (lf 8781532959386884407304) (lf 135254830104726) (lf 135254830104726)) (lf 3277089)) (node (node (lf 954846693886673028) (lf 819240) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 106115691405487) (lf 954868681233039424) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101313232) (lf 101165136805910) (lf 15101313232) (lf 15101313232)) (lf 3539301)) (node (node (lf 10805829783) (lf 17046683692) (lf 10805829783) (lf 10805829783)) (node (lf 116561655931012) (lf 8486484175180238897236) (lf 116561655931012) (lf 116561655931012)) (node (lf 1957999) (lf 1071957877390688292) (lf 1957999) (lf 1957999)) (lf 327687))) (node (node (node (lf 7158066364012550996100) (lf 1116994971498381370) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10920940892388331929636) (lf 14227767372) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 14966972619) (lf 720650713075810312) (lf 14966972619) (lf 14966972619)) (node (lf 14093884496544902398014) (lf 999906875724726340) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1433735) (lf 139648178307096) (lf 1433735) (lf 1433735)) (node (lf 101717107957911) (lf 1008906378800791606) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825608357357961290) (lf 8560027917512914272268) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3424567)) (node (node (lf 48930482233367) (lf 1116994970222805032) (lf 48930482233367) (lf 48930482233367)) (node (lf 9371810785588751548590) (lf 8043735289215570313288) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 13134604253569890156580) (lf 828752502127362080) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3424627)) (node (node (lf 10625756950164884619280) (lf 1144024264971190316) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 57729259987013) (lf 8486511200076538052698) (lf 57729259987013) (lf 57729259987013)) (node (lf 1958065) (lf 792724799788285990) (lf 1958065) (lf 1958065)) (lf 1105964))) (node (node (node (lf 13221601413) (lf 981901276059746388) (lf 13221601413) (lf 13221601413)) (node (lf 1351106279510458404) (lf 14630551642) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14027399313) (lf 7010510420318724866056) (lf 14027399313) (lf 14027399313)) (lf 3383707)) (node (node (lf 5436219409) (lf 900803495471939608) (lf 5436219409) (lf 5436219409)) (node (lf 9076653868811560468630) (lf 900822185156345914) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 720657310145576980) (lf 1826911) (lf 1826911)) (lf 3260743)) (node (node (lf 101715631349897) (lf 126450682921000) (lf 101715631349897) (lf 101715631349897)) (node (lf 106115624206496) (lf 1117002666804543560) (lf 106115624206496) (lf 106115624206496)) (node (lf 135805726941351) (lf 6272640672762163413028) (lf 135805726941351) (lf 135805726941351)) (lf 3441021)) (node (node (lf 123708011454609) (lf 1035951066443415596) (lf 123708011454609) (lf 123708011454609)) (node (lf 57730333745161) (lf 126450951569508) (lf 57730333745161) (lf 57730333745161)) (node (lf 811059) (lf 8560081977201117233194) (lf 811059) (lf 811059)) (lf 12886007872))) (node (node (node (lf 79791760605864921497911300) (lf 1035951068658057312) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11745452199) (lf 139653412798566) (lf 11745452199) (lf 11745452199)) (node (lf 48933972254741) (lf 7674638242969750470664) (lf 48933972254741) (lf 48933972254741)) (lf 3178773)) (node (node (lf 10403094675) (lf 360488) (lf 10403094675) (lf 10403094675)) (node (lf 11585104751532957843482) (lf 1144016568390025274) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 17114587343) (lf 7305631311597431685142) (lf 17114587343) (lf 17114587343)) (lf 3391835)) (node (node (lf 10805797005) (lf 139646433263656) (lf 10805797005) (lf 10805797005)) (node (lf 42336097181763) (lf 119853881704524) (lf 42336097181763) (lf 42336097181763)) (node (lf 66527500738633) (lf 8560054952304818077732) (lf 66527500738633) (lf 66527500738633)) (lf 10201686040)) (node (node (lf 55528357437477) (lf 12214681654) (lf 55528357437477) (lf 55528357437477)) (node (lf 58829174317131) (lf 630578720528236552) (lf 58829174317131) (lf 58829174317131)) (node (lf 8523800679) (lf 882802289893998640) (lf 8523800679) (lf 8523800679)) (lf 819211)))) (node (node (node (node (lf 1204357) (lf 1116992772206690358) (lf 1204357) (lf 1204357)) (node (lf 1035927981061849222) (lf 12885770304) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6376005711) (lf 8559964864919107715080) (lf 6376005711) (lf 6376005711)) (node (lf 136905708339384) (lf 882809986475393086) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 79174300680324) (lf 100065759117336) (lf 79174300680324) (lf 79174300680324)) (node (lf 3959840787) (lf 100062672289846) (lf 3959840787) (lf 3959840787)) (node (lf 53332287332425) (lf 909801897425715208) (lf 53332287332425) (lf 53332287332425)) (lf 3309863)) (node (node (lf 10256632915856606773254) (lf 17046683688) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115691372703) (lf 1144019866924908608) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101198496) (lf 7674728322658879438870) (lf 15101198496) (lf 15101198496)) (lf 3359083)) (node (node (lf 12819095707) (lf 102259682132012) (lf 12819095707) (lf 12819095707)) (node (lf 98531217785703672605851654) (lf 1008922871475208276) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13503516619794991923246) (lf 8560172045895129923620) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 100064618266664))) (node (node (node (lf 4630585349) (lf 109956263641099) (lf 4630585349) (lf 4630585349)) (node (lf 1400875) (lf 15435874380) (lf 1400875) (lf 1400875)) (node (lf 16040845519) (lf 828752500516749320) (lf 16040845519) (lf 16040845519)) (node (lf 140204243271870) (lf 936857580050448454) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1695919) (lf 7822257240352062128152) (lf 1695919) (lf 1695919)) (node (lf 101717107859607) (lf 9371954895824997842998) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245066955) (lf 828759097855049740) (lf 122610245066955) (lf 122610245066955)) (lf 3440955)) (node (node (lf 48929945329673) (lf 1035933474257109032) (lf 48929945329673) (lf 48929945329673)) (node (lf 9371806279240076607646) (lf 9150539933640156676168) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 61029808136231) (lf 6494001599448057430048) (lf 61029808136231) (lf 61029808136231)) (lf 3375481)) (node (node (lf 106113677910169) (lf 136347495530540) (lf 106113677910169) (lf 106113677910169)) (node (lf 44535120453641) (lf 119853881786458) (lf 44535120453641) (lf 44535120453641)) (node (lf 1908945) (lf 101166210547750) (lf 1908945) (lf 1908945)) (lf 109960491499564))) (node (node (node (lf 73735) (lf 116557293060180) (lf 73735) (lf 73735)) (node (lf 1351106279510409228) (lf 139652607492186) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6107603027) (lf 747672310840082440) (lf 6107603027) (lf 6107603027)) (lf 3260681)) (node (node (lf 14026940557) (lf 1035911484024651800) (lf 14026940557) (lf 14026940557)) (node (lf 136902151184537) (lf 900822186766958650) (lf 136902151184537) (lf 136902151184537)) (node (lf 123710025195727) (lf 6494001592850987663380) (lf 123710025195727) (lf 123710025195727)) (lf 3293515)) (node (node (lf 828750302635278472) (lf 116555346772008) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 6644342851) (lf 1144024264971468872) (lf 6644342851) (lf 6644342851)) (node (lf 9076870068535266394278) (lf 7231871364596804927524) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3359103)) (node (node (lf 2886000675) (lf 139646433263660) (lf 2886000675) (lf 2886000675)) (node (lf 128106595147973) (lf 139646433312868) (lf 128106595147973) (lf 128106595147973)) (node (lf 2023603) (lf 7453340383171314171946) (lf 2023603) (lf 2023603)) (lf 622603))) (node (node (node (lf 684626317392527492) (lf 126450683117579) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 16040452263) (lf 837769591349788726) (lf 16040452263) (lf 16040452263)) (node (lf 102762974726248130400518164) (lf 891813890416492552) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3211543)) (node (node (lf 12013723795) (lf 6711246888) (lf 12013723795) (lf 12013723795)) (node (lf 104466155454618) (lf 1144016568390074426) (lf 104466155454618) (lf 104466155454618)) (node (lf 53332690051161) (lf 6493992586751244533782) (lf 53332690051161) (lf 53332690051161)) (lf 3277151)) (node (node (lf 10738679956) (lf 12214255660) (lf 10738679956) (lf 10738679956)) (node (lf 46734412161093) (lf 1117015860944044108) (lf 46734412161093) (lf 46734412161093)) (node (lf 16712016103) (lf 7305703376888051138596) (lf 16712016103) (lf 16712016103)) (lf 83571944030232)) (node (node (lf 1351842) (lf 109963645616186) (lf 1351842) (lf 1351842)) (node (lf 120410416439491) (lf 6124985639985762959368) (lf 120410416439491) (lf 120410416439491)) (node (lf 16712130791) (lf 1071953475720118320) (lf 16712130791) (lf 16712130791)) (lf 1106026)))) (node (node (node (node (lf 1335431) (lf 954865384912748602) (lf 1335431) (lf 1335431)) (node (lf 57727112241189) (lf 116561655005256) (lf 57727112241189) (lf 57727112241189)) (node (lf 6375989319) (lf 828747002958528520) (lf 6375989319) (lf 6375989319)) (node (lf 1007723) (lf 936853182003937342) (lf 1007723) (lf 1007723))) (node (node (lf 1187975) (lf 10201169944) (lf 1187975) (lf 1187975)) (node (lf 12550824099) (lf 954863183272247350) (lf 12550824099) (lf 12550824099)) (node (lf 48933972287513) (lf 1044909887320686600) (lf 48933972287513) (lf 48933972287513)) (lf 3522857)) (node (node (lf 12282159251) (lf 954863182198259752) (lf 12282159251) (lf 12282159251)) (node (lf 105015911309487) (lf 954873077803089992) (lf 105015911309487) (lf 105015911309487)) (node (lf 7181492323) (lf 8560181045397803286550) (lf 7181492323) (lf 7181492323)) (lf 3506539)) (node (node (lf 14966841503) (lf 900825483422728236) (lf 14966841503) (lf 14966841503)) (node (lf 15503794375) (lf 1117009263874310228) (lf 15503794375) (lf 15503794375)) (node (lf 16040911023) (lf 8191264186018032074788) (lf 16040911023) (lf 16040911023)) (lf 116557292929064))) (node (node (node (lf 2483200005) (lf 1035937874518523976) (lf 2483200005) (lf 2483200005)) (node (lf 837765199679471754) (lf 119860995244116) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 53331750395921) (lf 7453223270889304653832) (lf 53331750395921) (lf 53331750395921)) (node (lf 3162371) (lf 1044943972181147718) (lf 3162371) (lf 3162371))) (node (node (lf 2214731789) (lf 8043645190834743672856) (lf 2214731789) (lf 2214731789)) (node (lf 100617327796375) (lf 1144014369366769718) (lf 100617327796375) (lf 100617327796375)) (node (lf 122060489179290) (lf 101164465717260) (lf 122060489179290) (lf 122060489179290)) (lf 3408193)) (node (node (lf 84122774184073) (lf 981894675969933352) (lf 84122774184073) (lf 84122774184073)) (node (lf 1441187619047604256) (lf 8486484168583169130568) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 128108608643271) (lf 7305703374689027883040) (lf 128108608643271) (lf 128108608643271)) (lf 3473785)) (node (node (lf 12953329817) (lf 1035944469373550636) (lf 12953329817) (lf 12953329817)) (node (lf 48933703852101) (lf 1144034160576118874) (lf 48933703852101) (lf 48933703852101)) (node (lf 130857454665904) (lf 7674737338654227218470) (lf 130857454665904) (lf 130857454665904)) (lf 9328951340))) (node (node (node (lf 1122439) (lf 1144030862645379156) (lf 1122439) (lf 1122439)) (node (lf 3154468903) (lf 136354475212896) (lf 3154468903) (lf 3154468903)) (node (lf 14295916739) (lf 7231889363602151653384) (lf 14295916739) (lf 14295916739)) (lf 3244301)) (node (node (lf 11879587985) (lf 9371900836136794882072) (lf 11879587985) (lf 11879587985)) (node (lf 136351858475160) (lf 102261292892218) (lf 136351858475160) (lf 136351858475160)) (node (lf 17114603743) (lf 101165002588180) (lf 17114603743) (lf 17114603743)) (lf 3178833)) (node (node (lf 10404368998033136959498) (lf 1035947767908483112) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 14161584323) (lf 116554944118860) (lf 14161584323) (lf 14161584323)) (node (lf 9076870067985174806694) (lf 747687704002871332) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3473791)) (node (node (lf 11476967587) (lf 105565330604086) (lf 11476967587) (lf 11476967587)) (node (lf 114912455598217) (lf 111058526863434) (lf 114912455598217) (lf 114912455598217)) (node (lf 135255098540210) (lf 7305793452179133595690) (lf 135255098540210) (lf 135255098540210)) (lf 14228217940))) (node (node (node (lf 900803498022609030) (lf 1144040758250029158) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 35737416622125) (lf 864791190724673590) (lf 35737416622125) (lf 35737416622125)) (node (lf 117112082825364) (lf 999900281473581064) (lf 117112082825364) (lf 117112082825364)) (lf 3326231)) (node (node (lf 46730922074117) (lf 12214255656) (lf 46730922074117) (lf 46730922074117)) (node (lf 1564735) (lf 900825485704495168) (lf 1564735) (lf 1564735)) (node (lf 53332555800609) (lf 6494001593950499291158) (lf 53332555800609) (lf 53332555800609)) (lf 3440993)) (node (node (lf 2214846491) (lf 622636) (lf 2214846491) (lf 2214846491)) (node (lf 97926681079912863791333380) (lf 136347495727180) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61030076801099) (lf 8560081973902582349860) (lf 61030076801099) (lf 61030076801099)) (lf 1008889888475185176)) (node (node (lf 1351812) (lf 123157785346106) (lf 1351812) (lf 1351812)) (node (lf 119860392116362) (lf 7305577260705321746440) (lf 119860392116362) (lf 119860392116362)) (node (lf 2089207) (lf 936857586492899398) (lf 2089207) (lf 2089207)) (lf 16643981323))))) (node (node (node (node (node (lf 286725) (lf 954863185621057590) (lf 286725) (lf 286725)) (node (lf 88858040197222780681601030) (lf 109964048269376) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 51132458688525) (lf 6124994647185017716744) (lf 51132458688525) (lf 51132458688525)) (node (lf 2039929) (lf 114361558040656) (lf 2039929) (lf 2039929))) (node (node (lf 1155211) (lf 1035911484024356888) (lf 1155211) (lf 1155211)) (node (lf 11215841098488869093392) (lf 900819987743703094) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14966907031) (lf 7674728314962298044424) (lf 14966907031) (lf 14966907031)) (lf 3326235)) (node (node (lf 14295441557) (lf 14227767336) (lf 14295441557) (lf 14295441557)) (node (lf 69823216705591) (lf 1116998268757835840) (lf 69823216705591) (lf 69823216705591)) (node (lf 12986944728738332016672) (lf 7305703369191469744150) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3424613)) (node (node (lf 4228112407) (lf 15435874348) (lf 4228112407) (lf 4228112407)) (node (lf 109964384813188) (lf 1144050653250650188) (lf 109964384813188) (lf 109964384813188)) (node (lf 13355992209000575352874) (lf 936849888569327652) (lf 13355992209000575352874) (lf 13355992209000575352874)) (lf 83572212711448))) (node (node (node (lf 1335443) (lf 1035930177937129530) (lf 1335443) (lf 1335443)) (node (lf 57727649128485) (lf 13422641224) (lf 57727649128485) (lf 57727649128485)) (node (lf 14966989007) (lf 828750301493461000) (lf 14966989007) (lf 14966989007)) (node (lf 69826438225983) (lf 909834882774548548) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1433739) (lf 126454038577176) (lf 1433739) (lf 1433739)) (node (lf 11437512784544503578662) (lf 981884781036519478) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526426767385) (lf 828752500785184780) (lf 66526426767385) (lf 66526426767385)) (lf 3211569)) (node (node (lf 13745439023113) (lf 864793387331960872) (lf 13745439023113) (lf 13745439023113)) (node (lf 140200551833775) (lf 109958276939848) (lf 140200551833775) (lf 140200551833775)) (node (lf 57731139018789) (lf 1044936278955327514) (lf 57731139018789) (lf 57731139018789)) (lf 3482023)) (node (node (lf 53328528744465) (lf 981894675969933356) (lf 53328528744465) (lf 53328528744465)) (node (lf 1646665) (lf 1144030862041235540) (lf 1646665) (lf 1646665)) (node (lf 1144045712428351662) (lf 828759099599880230) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 126450682626059))) (node (node (node (lf 13221568645) (lf 119856096297036) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131661) (lf 136353669906516) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101206735) (lf 8781388844198808289288) (lf 15101206735) (lf 15101206735)) (node (lf 3350935) (lf 8781650092559614853200) (lf 3350935) (lf 3350935))) (node (node (lf 5435957257) (lf 7822320290746845429784) (lf 5435957257) (lf 5435957257)) (node (lf 9076653869361651925142) (lf 864793389747929146) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321749) (lf 828744804740546580) (lf 6510321749) (lf 6510321749)) (lf 3178821)) (node (node (lf 88520954912905) (lf 116553870311464) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115288670369) (lf 9371954905720602493000) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407143526599) (lf 7674737335355692335136) (lf 131407143526599) (lf 131407143526599)) (lf 3375485)) (node (node (lf 106113677861009) (lf 119853881704492) (lf 106113677861009) (lf 106113677861009)) (node (lf 57730333810761) (lf 1144037459110953056) (lf 57730333810761) (lf 57730333810761)) (node (lf 1007715) (lf 1071947978161979430) (lf 1007715) (lf 1007715)) (lf 12214951990))) (node (node (node (lf 22541666230281) (lf 1117012563684425818) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879702695) (lf 17046683748) (lf 11879702695) (lf 11879702695)) (node (lf 14698569875) (lf 7231916385199915925512) (lf 14698569875) (lf 14698569875)) (lf 3260687)) (node (node (lf 1812111379) (lf 1143997876692353048) (lf 1812111379) (lf 1812111379)) (node (lf 32439015923739) (lf 1008908577824047162) (lf 32439015923739) (lf 32439015923739)) (node (lf 17114587355) (lf 891794095985967124) (lf 17114587355) (lf 17114587355)) (lf 3473749)) (node (node (lf 14698373275) (lf 1144037459110920232) (lf 14698373275) (lf 14698373275)) (node (lf 14161633475) (lf 1008926169741606988) (lf 14161633475) (lf 14161633475)) (node (lf 66527500755017) (lf 7305676355290286866468) (lf 66527500755017) (lf 66527500755017)) (lf 139647037456395)) (node (node (lf 15235113123) (lf 123157516910646) (lf 15235113123) (lf 15235113123)) (node (lf 1044949476249747592) (lf 6493884492663606050824) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 8523817079) (lf 101166881636400) (lf 8523817079) (lf 8523817079)) (lf 15033171979)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035927978913873974) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 123158187999296) (lf 127005875364007) (lf 127005875364007)) (node (lf 12249052438445024641036) (lf 7305586267904576503816) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1693419988264583256) (lf 1044957171689521246) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1155085) (lf 1008889885857513496) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 981884780365316150) (lf 1466419) (lf 1466419)) (node (lf 135254024700054) (lf 7674737322161552801800) (lf 135254024700054) (lf 135254024700054)) (lf 3195173)) (node (node (lf 30238650343447) (lf 15435874344) (lf 30238650343447) (lf 30238650343447)) (node (lf 106115691405471) (lf 9371900858127027437632) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101313184) (lf 1044936278686892054) (lf 15101313184) (lf 15101313184)) (lf 3359079)) (node (node (lf 12819112095) (lf 100062269456428) (lf 12819112095) (lf 12819112095)) (node (lf 1630279) (lf 981901274113589332) (lf 1630279) (lf 1630279)) (node (lf 69826438324327) (lf 855774095059959844) (lf 69826438324327) (lf 69826438324327)) (lf 1105960))) (node (node (node (lf 872488965) (lf 1144016568994218042) (lf 872488965) (lf 872488965)) (node (lf 10920940888539839889416) (lf 14630469708) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 16040714443) (lf 6125057697579801018376) (lf 16040714443) (lf 16040714443)) (node (lf 14093884496544365527102) (lf 1044942872669519940) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1695879) (lf 7084369463003828371480) (lf 1695879) (lf 1695879)) (node (lf 105015777091751) (lf 8486511180285328752694) (lf 105015777091751) (lf 105015777091751)) (node (lf 104576584825608357357961242) (lf 828755799320117260) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3522871)) (node (node (lf 48929945346057) (lf 1144016568389681192) (lf 48929945346057) (lf 48929945346057)) (node (lf 9371810785588751548574) (lf 8265096218100487585864) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 13134604255219358924836) (lf 7231862355198526914592) (lf 13134604255219358924836) (lf 13134604255219358924836)) (lf 3473779)) (node (node (lf 10805829785) (lf 116553870311468) (lf 10805829785) (lf 10805829785)) (node (lf 40136939708425) (lf 9150593986731289870426) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040927441) (lf 8560081975002093977638) (lf 16040927441) (lf 16040927441)) (lf 360459))) (node (node (node (lf 11074183301) (lf 981901276328181844) (lf 11074183301) (lf 11074183301)) (node (lf 11068262641749675245580) (lf 126458467762266) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 15101206673) (lf 7231871349203642138632) (lf 15101206673) (lf 15101206673)) (lf 3178761)) (node (node (lf 9731940489) (lf 9150485864056349065240) (lf 9731940489) (lf 9731940489)) (node (lf 106115288719513) (lf 7822320309438543102010) (lf 106115288719513) (lf 106115288719513)) (node (lf 69825498701915) (lf 6125057704176870785044) (lf 69825498701915) (lf 69825498701915)) (lf 3342663)) (node (node (lf 720660063086346376) (lf 136347495530536) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 869299194036617376) (lf 1035937872572366920) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 131407143297191) (lf 6494001601647080685604) (lf 131407143297191) (lf 131407143297191)) (lf 3473789)) (node (node (lf 8265006124671624741008) (lf 1117015860944044076) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 99135754527527676485877828) (lf 1117019159478976612) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 111830139851395718072385586) (lf 909828291207708714) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 13422878792))) (node (node (node (lf 110510650499205) (lf 123154362876000) (lf 110510650499205) (lf 110510650499205)) (node (lf 12819226795) (lf 16643981418) (lf 12819226795) (lf 12819226795)) (node (lf 102762974726248130400632900) (lf 792708307113869320) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3195157)) (node (node (lf 12013707411) (lf 100059182366760) (lf 12013707411) (lf 12013707411)) (node (lf 105015911276699) (lf 1035930175990972474) (lf 105015911276699) (lf 105015911276699)) (node (lf 17114587295) (lf 720658409657204758) (lf 17114587295) (lf 17114587295)) (lf 3440987)) (node (node (lf 10403094669) (lf 126450951569448) (lf 10403094669) (lf 10403094669)) (node (lf 46734143692867) (lf 1117012562409111628) (lf 46734143692867) (lf 46734143692867)) (node (lf 66527500738601) (lf 828759099465662500) (lf 66527500738601) (lf 66527500738601)) (lf 819738704125280280)) (node (node (lf 55528357404677) (lf 136351656640566) (lf 55528357404677) (lf 55528357404677)) (node (lf 58829979623499) (lf 5534689829625983565832) (lf 58829979623499) (lf 58829979623499)) (node (lf 8523800631) (lf 7674737344151785357360) (lf 8523800631) (lf 8523800631)) (lf 1138788)))) (node (node (node (node (lf 1335429) (lf 1144014369970962486) (lf 1335429) (lf 1335429)) (node (lf 1035927981531652230) (lf 136352327729216) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449747535) (lf 6051225685288554807304) (lf 7449747535) (lf 7449747535)) (node (lf 16712122552) (lf 7674737351848366751806) (lf 16712122552) (lf 16712122552))) (node (node (lf 253969) (lf 102264782405656) (lf 253969) (lf 253969)) (node (lf 12550856883) (lf 1144014369366573110) (lf 12550856883) (lf 12550856883)) (node (lf 66526963769429) (lf 936823495189987336) (lf 66526963769429) (lf 66526963769429)) (lf 3408169)) (node (node (lf 100615985504407) (lf 837769590141796392) (lf 100615985504407) (lf 100615985504407)) (node (lf 140200686117047) (lf 9371981922920320254016) (lf 140200686117047) (lf 140200686117047)) (node (lf 1859683) (lf 8560172038198548529174) (lf 1859683) (lf 1859683)) (lf 3391851)) (node (node (lf 14966579355) (lf 102261695397932) (lf 14966579355) (lf 14966579355)) (node (lf 12027736546106338197510) (lf 8486511196778003169364) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13503584176538181550126) (lf 7674737337554715590692) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 102263909990440))) (node (node (node (lf 1409392645) (lf 954873081225707592) (lf 1409392645) (lf 1409392645)) (node (lf 58827831877675) (lf 868428) (lf 58827831877675) (lf 58827831877675)) (node (lf 8781650092566125297862) (lf 7010501413119470108680) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140204243140798) (lf 8191291226307494019142) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 7600842271574581133446) (lf 8264979098121896673304) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 135802102669479) (lf 1035927976699265078) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610245066907) (lf 792710506137124876) (lf 122610245066907) (lf 122610245066907)) (lf 3473723)) (node (node (lf 48930482233353) (lf 1144019866924613672) (lf 48930482233353) (lf 48930482233353)) (node (lf 1581121) (lf 9371900862525073948744) (lf 1581121) (lf 1581121)) (node (lf 108203214782563847118798918) (lf 7305658338692754096160) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3408249)) (node (node (lf 123705863954585) (lf 139646433067052) (lf 123705863954585) (lf 123705863954585)) (node (lf 57730333745223) (lf 1117012562409193562) (lf 57730333745223) (lf 57730333745223)) (node (lf 1908913) (lf 1044936279760633894) (lf 1908913) (lf 1908913)) (lf 116557561364524))) (node (node (node (lf 188423) (lf 1035944471588290644) (lf 188423) (lf 188423)) (node (lf 3288719403) (lf 15033204832) (lf 3288719403) (lf 3288719403)) (node (lf 6107586627) (lf 8191102041038283653128) (lf 6107586627) (lf 6107586627)) (lf 3293449)) (node (node (lf 10805715081) (lf 8043735262827291246616) (lf 10805715081) (lf 10805715081)) (node (lf 105565532897432) (lf 900822187169611834) (lf 105565532897432) (lf 105565532897432)) (node (lf 140202833862875) (lf 7010510426915794632724) (lf 140202833862875) (lf 140202833862875)) (lf 3342667)) (node (node (lf 828750302635262088) (lf 1117009263874179112) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 5033746499) (lf 9372062992111659581512) (lf 5033746499) (lf 5033746499)) (node (lf 8781695141208057757862) (lf 7305658340891777351716) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3383707)) (node (node (lf 3422871587) (lf 1144040757645852716) (lf 3422871587) (lf 3422871587)) (node (lf 110514274869385) (lf 1144050653250650212) (lf 110514274869385) (lf 110514274869385)) (node (lf 1859795) (lf 7674701312056231444522) (lf 1859795) (lf 1859795)) (lf 14227767303))) (node (node (node (lf 7379382255801213173892) (lf 136348502524004) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16040583343) (lf 837769592960401462) (lf 16040583343) (lf 16040583343)) (node (lf 117112149942421) (lf 909828288926007304) (lf 117112149942421) (lf 117112149942421)) (lf 3227927)) (node (node (lf 14161240211) (lf 126450682658856) (lf 14161240211) (lf 14161240211)) (node (lf 104466155389082) (lf 9372062984415078187066) (lf 104466155389082) (lf 104466155389082)) (node (lf 53332690051105) (lf 828752501456273430) (lf 53332690051105) (lf 53332690051105)) (lf 3318163)) (node (node (lf 10738679948) (lf 12482723884) (lf 10738679948) (lf 10738679948)) (node (lf 55530505183301) (lf 1144037459110920268) (lf 55530505183301) (lf 55530505183301)) (node (lf 15638257865) (lf 7453277329477995986980) (lf 15638257865) (lf 15638257865)) (lf 954846692946640920)) (node (node (lf 11074289796) (lf 12482871354) (lf 11074289796) (lf 11074289796)) (node (lf 981897982089117834) (lf 6493920521460625080328) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2040055) (lf 936853188446388286) (lf 2040055) (lf 2040055)) (lf 868363)))) (node (node (node (node (lf 1597575) (lf 981886982408585274) (lf 1597575) (lf 1597575)) (node (lf 26940786663433) (lf 119860189937736) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449731143) (lf 7305604282303086018568) (lf 7449731143) (lf 7449731143)) (node (lf 1007707) (lf 8781695118660283990078) (lf 1007707) (lf 1007707))) (node (node (lf 1302673) (lf 116558433779736) (lf 1302673) (lf 1302673)) (node (lf 12550824083) (lf 8486457137089800208438) (lf 12550824083) (lf 12550824083)) (node (lf 66526426865689) (lf 1071931485487562760) (lf 66526426865689) (lf 66526426865689)) (lf 3195179)) (node (node (lf 12282224791) (lf 1008906378532012072) (lf 12282224791) (lf 12282224791)) (node (lf 105015911309471) (lf 981894675969966152) (lf 105015911309471) (lf 105015911309471)) (node (lf 6913024035) (lf 936831191771381782) (lf 6913024035) (lf 6913024035)) (lf 3539307)) (node (node (lf 1318945) (lf 105558217064492) (lf 1318945) (lf 1318945)) (node (lf 127007486173379) (lf 1144030862041186388) (lf 127007486173379) (lf 127007486173379)) (node (lf 17114718415) (lf 936838888352776228) (lf 17114718415) (lf 17114718415)) (lf 123154362794024))) (node (node (node (lf 4630814725) (lf 1117002667811340360) (lf 4630814725) (lf 4630814725)) (node (lf 95668988559498) (lf 123159530176596) (lf 95668988559498) (lf 95668988559498)) (node (lf 12396576851988690042896) (lf 7674584199774221926408) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3195139) (lf 8560289158177139441734) (lf 3195139) (lf 3195139))) (node (node (lf 3288473613) (lf 8265006119719660945432) (lf 3288473613) (lf 3288473613)) (node (lf 105015642742935) (lf 9371981917422762115126) (lf 105015642742935) (lf 105015642742935)) (node (lf 120410617757850) (lf 882782498684698636) (lf 120410617757850) (lf 120410617757850)) (lf 3440961)) (node (node (lf 101715094462613) (lf 1008916274136809512) (lf 101715094462613) (lf 101715094462613)) (node (lf 175926222913568) (lf 981894677043822664) (lf 175926222913568) (lf 175926222913568)) (node (lf 128108608643239) (lf 855785095008075808) (lf 128108608643239) (lf 128108608643239)) (lf 3506553)) (node (node (lf 15100813465) (lf 116555346772012) (lf 15100813465) (lf 15100813465)) (node (lf 44535120437257) (lf 9372063002007264231514) (lf 44535120437257) (lf 44535120437257)) (node (lf 1007735) (lf 891803991590617126) (lf 1007735) (lf 1007735)) (lf 126450682658827))) (node (node (node (lf 1237127) (lf 119855827943514) (lf 1237127) (lf 1237127)) (node (lf 4228243495) (lf 139653010145376) (lf 4228243495) (lf 4228243495)) (node (lf 14295916691) (lf 7305676339897124077576) (lf 14295916691) (lf 14295916691)) (lf 3326221)) (node (node (lf 14027071633) (lf 981868288362102808) (lf 14027071633) (lf 14027071633)) (node (lf 1116998273120780440) (lf 8265096210403906191418) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 15101321375) (lf 1044936278552674324) (lf 15101321375) (lf 15101321375)) (lf 3342673)) (node (node (lf 12550660251) (lf 119853881704488) (lf 12550660251) (lf 12550660251)) (node (lf 15235326147) (lf 1035944469373550668) (lf 15235326147) (lf 15235326147)) (node (lf 1908841) (lf 8560036937906308562980) (lf 1908841) (lf 1908841)) (lf 3506559)) (node (node (lf 11476983971) (lf 109963377180726) (lf 11476983971) (lf 11476983971)) (node (lf 128106595131529) (lf 5903588682303826657288) (lf 128106595131529) (lf 128106595131529)) (node (lf 991349) (lf 882798991359115306) (lf 991349) (lf 991349)) (lf 14630838362))) (node (node (node (lf 106507) (lf 136348502524010) (lf 106507) (lf 106507)) (node (lf 35737416622121) (lf 8486367065097252634678) (lf 35737416622121) (lf 35737416622121)) (node (lf 117112082825364) (lf 1044936277747367944) (lf 117112082825364) (lf 117112082825364)) (lf 3424537)) (node (node (lf 10182981044251920580612) (lf 12482723880) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 35738356244535) (lf 954868679756578880) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332555735073) (lf 7010510428015306260502) (lf 53332555735073) (lf 53332555735073)) (lf 3490145)) (node (node (lf 2214846487) (lf 14227767340) (lf 2214846487) (lf 2214846487)) (node (lf 117111478853827) (lf 139646433263692) (lf 117111478853827) (lf 117111478853827)) (node (lf 61030076604459) (lf 8781442902787499622436) (lf 61030076604459) (lf 61030076604459)) (lf 83571944226840)) (node (node (lf 1368103) (lf 12483067962) (lf 1368103) (lf 1368103)) (node (lf 981897982089117834) (lf 7674512142180183867400) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 17114783927) (lf 108863999901766) (lf 17114783927) (lf 17114783927)) (lf 16644137080))))) (node (node (node (node (node (lf 155659) (lf 954863185889493046) (lf 155659) (lf 155659)) (node (lf 88859811084653856798556166) (lf 12885524544) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51132727140365) (lf 6493929528659879837704) (lf 51132727140365) (lf 51132727140365)) (node (lf 66528440295513) (lf 1044949475108126800) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1269899) (lf 10200907800) (lf 1269899) (lf 1269899)) (node (lf 12953460911) (lf 8486403093894271664182) (lf 12953460911) (lf 12953460911)) (node (lf 135254830104774) (lf 882780299661443080) (lf 135254830104774) (lf 135254830104774)) (lf 3211553)) (node (node (lf 117108257235077) (lf 14630469672) (lf 117108257235077) (lf 117108257235077)) (node (lf 69823216672815) (lf 8043735284817523802176) (lf 69823216672815) (lf 69823216672815)) (node (lf 12986944727638820388896) (lf 855785094336987158) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3457381)) (node (node (lf 6375858207) (lf 868396) (lf 6375858207) (lf 6375858207)) (node (lf 954873085387358340) (lf 8265123246295321624660) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 13355992207350703931434) (lf 101166076330020) (lf 13355992207350703931434) (lf 13355992207350703931434)) (lf 1116976279532273688))) (node (node (node (lf 1597587) (lf 1035930178205564986) (lf 1597587) (lf 1597587)) (node (lf 57727112224777) (lf 136352864600136) (lf 57727112224777) (lf 57727112224777)) (node (lf 16040730831) (lf 7231844327605877866504) (lf 16040730831) (lf 16040730831)) (node (lf 14093884496544902529118) (lf 8560199085085080240196) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1695883) (lf 10201415704) (lf 1695883) (lf 1695883)) (node (lf 11437512784544503578646) (lf 8486484158687564480566) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1794139) (lf 7305649320498383061004) (lf 1794139) (lf 1794139)) (lf 3244337)) (node (node (lf 48929945346069) (lf 102261292744744) (lf 48929945346069) (lf 48929945346069)) (node (lf 140200551833759) (lf 1117002666804346952) (lf 140200551833759) (lf 140200551833759)) (node (lf 13134604255219359170628) (lf 6125057710773940551712) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3359091)) (node (node (lf 53330676293657) (lf 1035937872303685676) (lf 53330676293657) (lf 53330676293657)) (node (lf 44535120453701) (lf 9372062998708729348180) (lf 44535120453701) (lf 44535120453701)) (node (lf 1958121) (lf 7305703377987562766374) (lf 1958121) (lf 1958121)) (lf 136348502523944))) (node (node (node (lf 10000375941) (lf 136348502523980) (lf 10000375941) (lf 10000375941)) (node (lf 24741897609229) (lf 139652204838996) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101206729) (lf 6494001586253917896712) (lf 15101206729) (lf 15101206729)) (node (lf 3449251) (lf 1071984262045827160) (lf 3449251) (lf 3449251))) (node (node (lf 3288604689) (lf 900803495069286424) (lf 3288604689) (lf 3288604689)) (node (lf 9076626847213796245654) (lf 8486367067296275890234) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510321741) (lf 675621313871790100) (lf 6510321741) (lf 6510321741)) (lf 3162439)) (node (node (lf 101715631349909) (lf 119852807847976) (lf 101715631349909) (lf 101715631349909)) (node (lf 106115624272048) (lf 1035937872303915080) (lf 106115624272048) (lf 106115624272048)) (node (lf 131407143526567) (lf 891800693055733792) (lf 131407143526567) (lf 131407143526567)) (lf 3391869)) (node (node (lf 123705863905425) (lf 1117012562409111596) (lf 123705863905425) (lf 123705863905425)) (node (lf 48933703852041) (lf 9371981940512506298464) (lf 48933703852041) (lf 48933703852041)) (node (lf 1007699) (lf 828759099868315690) (lf 1007699) (lf 1007699)) (lf 12483354682))) (node (node (node (lf 40134926082057) (lf 1144034161180262490) (lf 40134926082057) (lf 40134926082057)) (node (lf 12819243183) (lf 15435907174) (lf 12819243183) (lf 12819243183)) (node (lf 1744981) (lf 7305703361494888349704) (lf 1744981) (lf 1744981)) (lf 3293455)) (node (node (lf 1812127763) (lf 9371981900930087698456) (lf 1812127763) (lf 1812127763)) (node (lf 11585104751532957909034) (lf 1035930175722520634) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14967070879) (lf 936830092259754004) (lf 14967070879) (lf 14967070879)) (lf 3490133)) (node (node (lf 8043618172539877081226) (lf 126450683117608) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 15235375299) (lf 119853479051340) (lf 15235375299) (lf 15235375299)) (node (lf 66527500754985) (lf 7453250307880231714852) (lf 66527500754985) (lf 66527500754985)) (lf 83571943735320)) (node (node (lf 8338730055520019054755) (lf 12214632502) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1044949476249731208) (lf 7231754255613330292744) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 8121147495) (lf 1044936280431722544) (lf 8121147495) (lf 8121147495)) (lf 15033524320)))) (node (node (node (node (lf 1106053) (lf 100064618692662) (lf 1106053) (lf 1106053)) (node (lf 819750800901554310) (lf 12885721152) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5436465227) (lf 7674521149379438624776) (lf 5436465227) (lf 5436465227)) (node (lf 1693419988130267224) (lf 1071984267011932264) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 9887652990688889487364) (lf 83569594957848) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3959873587) (lf 1008906378532192310) (lf 3959873587) (lf 3959873587)) (node (lf 135254830006422) (lf 891787498916200456) (lf 135254830006422) (lf 135254830006422)) (lf 3162407)) (node (node (lf 84022336846697872777953286) (lf 868392) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 140200686117051) (lf 981890278594658368) (lf 140200686117051) (lf 140200686117051)) (node (lf 123709957996704) (lf 7305766419586253045782) (lf 123709957996704) (lf 123709957996704)) (lf 3424615)) (node (node (lf 14966595743) (lf 1116992771199516716) (lf 14966595743) (lf 14966595743)) (node (lf 56630151028807) (lf 9150566961834990714964) (lf 56630151028807) (lf 56630151028807)) (node (lf 69826438291535) (lf 7305793448880598712356) (lf 69826438291535) (lf 69826438291535)) (lf 327691))) (node (node (node (lf 1409359877) (lf 900825487650652224) (lf 1409359877) (lf 1409359877)) (node (lf 10920940892388331929608) (lf 15033172044) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 14966972615) (lf 6272631650169745866760) (lf 14966972615) (lf 14966972615)) (node (lf 140203773386943) (lf 1071964470836396100) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1433759) (lf 819738700165857304) (lf 1433759) (lf 1433759)) (node (lf 105015777091735) (lf 1008906379203444790) (lf 105015777091735) (lf 105015777091735)) (node (lf 104576584825608357357895706) (lf 765688908372852748) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3359035)) (node (node (lf 18143619751945) (lf 900825483422728232) (lf 18143619751945) (lf 18143619751945)) (node (lf 9371810785588751483038) (lf 954873078876897352) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1892455) (lf 7305649331493499338784) (lf 1892455) (lf 1892455)) (lf 3506547)) (node (node (lf 12953329823) (lf 119852807847980) (lf 12953329823) (lf 12953329823)) (node (lf 48933703852103) (lf 9371954915616207143002) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040927409) (lf 855785095410728998) (lf 16040927409) (lf 16040927409)) (lf 1138732))) (node (node (node (lf 13221666949) (lf 1008922873824018516) (lf 13221666949) (lf 13221666949)) (node (lf 1351106279510458380) (lf 14630600794) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1008921229322158224) (lf 7305658325498614562824) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3211529)) (node (node (lf 10805715085) (lf 954846689524023320) (lf 10805715085) (lf 10805715085)) (node (lf 136902151184567) (lf 8043681238323460374586) (lf 136902151184567) (lf 136902151184567)) (node (lf 12913288357382577569822) (lf 6493992585651732906004) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3408201)) (node (node (lf 828750302635278484) (lf 116554944118824) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 106115221553312) (lf 9150620998433449492552) (lf 106115221553312) (lf 106115221553312)) (node (lf 135805189808295) (lf 828753601907441700) (lf 135805189808295) (lf 135805189808295)) (lf 3506557)) (node (node (lf 2617548835) (lf 1144037459110920236) (lf 2617548835) (lf 2617548835)) (node (lf 99135754527527676485861384) (lf 1144040757645852772) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 2023651) (lf 101166478983210) (lf 2023651) (lf 2023651)) (lf 13422362635))) (node (node (node (lf 110511187370117) (lf 1117015861950873696) (lf 110511187370117) (lf 110511187370117)) (node (lf 16040452267) (lf 17046683754) (lf 16040452267) (lf 16040452267)) (node (lf 102762974726248130400632852) (lf 8560081958509419560968) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3227925)) (node (node (lf 14161191059) (lf 116553870049320) (lf 14161191059) (lf 14161191059)) (node (lf 105015911211163) (lf 9371981919621785370682) (lf 105015911211163) (lf 105015911211163)) (node (lf 9371954918371161129118) (lf 6125057705276382412822) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3473755)) (node (node (lf 10805747853) (lf 1144040757645852712) (lf 10805747853) (lf 10805747853)) (node (lf 55530236715075) (lf 1144034160575987788) (lf 55530236715075) (lf 55530236715075)) (node (lf 57731139051561) (lf 7010555471708161441828) (lf 57731139051561) (lf 57731139051561)) (lf 864774700667502616)) (node (node (lf 10773348921001831055364) (lf 139650191573046) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 58829979639883) (lf 5903624711100845686792) (lf 58829979639883) (lf 58829979639883)) (node (lf 7986798647) (lf 891809489148756016) (lf 7986798647) (lf 7986798647)) (lf 15436144742)))) (node (node (node (node (lf 1597573) (lf 900822189384204346) (lf 1597573) (lf 1597573)) (node (lf 26940786663461) (lf 139650862661696) (lf 26940786663461) (lf 26940786663461)) (node (lf 5302214727) (lf 6125012661583527231496) (lf 5302214727) (lf 5302214727)) (node (lf 136905708339384) (lf 891817185730150462) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 81605370723245044590002182) (lf 105563317338136) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12282388643) (lf 8043735279319965663286) (lf 12282388643) (lf 12282388643)) (node (lf 53332287332377) (lf 8560226073697495678984) (lf 53332287332377) (lf 53332287332377)) (lf 3424553)) (node (node (lf 10671562903) (lf 864791188308672552) (lf 10671562903) (lf 10671562903)) (node (lf 140200686117039) (lf 1144019866924957760) (lf 140200686117039) (lf 140200686117039)) (node (lf 6913040483) (lf 7674737329858134196246) (lf 6913040483) (lf 6913040483)) (lf 3441003)) (node (node (lf 12819095703) (lf 1116994970222805036) (lf 12819095703) (lf 12819095703)) (node (lf 13893181639) (lf 9371954912317672259668) (lf 13893181639) (lf 13893181639)) (node (lf 17114718439) (lf 891802892078989348) (lf 17114718439) (lf 17114718439)) (lf 105562176487464))) (node (node (node (lf 2483134469) (lf 1008916276754251848) (lf 2483134469) (lf 2483134469)) (node (lf 58827831894059) (lf 16643981388) (lf 58827831894059) (lf 58827831894059)) (node (lf 1712209) (lf 7231862342004387381256) (lf 1712209) (lf 1712209)) (node (lf 140203706269886) (lf 8560226107782356140102) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1187857) (lf 837753100285984792) (lf 1187857) (lf 1187857)) (node (lf 105015642841255) (lf 100062672486454) (lf 105015642841255) (lf 105015642841255)) (node (lf 122060489244874) (lf 8560081960708442816524) (lf 122060489244874) (lf 122060489244874)) (lf 3350935)) (node (node (lf 10330573015638421438472) (lf 109956263641128) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 175926223028272) (lf 8265123239698251857992) (lf 175926223028272) (lf 175926223028272)) (node (lf 108203214782563847118798886) (lf 747685504979615776) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424633)) (node (node (lf 123708011454623) (lf 1008922871206674476) (lf 123708011454623) (lf 123708011454623)) (node (lf 48933166964745) (lf 1144034160576069722) (lf 48933166964745) (lf 48933166964745)) (node (lf 1712305) (lf 7305793449980110340134) (lf 1712305) (lf 1712305)) (lf 119855827861548))) (node (node (node (lf 319495) (lf 1117009264881107028) (lf 319495) (lf 319495)) (node (lf 3288719399) (lf 126458870415456) (lf 3288719399) (lf 3288719399)) (node (lf 1745107) (lf 8560036922513145774088) (lf 1745107) (lf 1745107)) (lf 3178765)) (node (node (lf 11879456905) (lf 954846690597830680) (lf 11879456905) (lf 11879456905)) (node (lf 136352328261814) (lf 9150485882748046737466) (lf 136352328261814) (lf 136352328261814)) (node (lf 123710025195679) (lf 747678907909849108) (lf 123710025195679) (lf 123710025195679)) (lf 3457357)) (node (node (lf 1269787) (lf 1144030862041055272) (lf 1269787) (lf 1269787)) (node (lf 13356277955) (lf 981901273039798348) (lf 13356277955) (lf 13356277955)) (node (lf 9076843046387410583718) (lf 7453232293481722200100) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3408255)) (node (node (lf 6644097059) (lf 136347495776300) (lf 6644097059) (lf 6644097059)) (node (lf 114912455614601) (lf 1144050653250650218) (lf 114912455614601) (lf 114912455614601)) (node (lf 1859763) (lf 8560145027595900534826) (lf 1859763) (lf 1859763)) (lf 14228185172))) (node (node (node (lf 900799099506311300) (lf 136348770959460) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8781505959783715651750) (lf 8486340043499488362550) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14295908548) (lf 936849886690279432) (lf 14295908548) (lf 14295908548)) (lf 3277079)) (node (node (lf 1220629) (lf 7113900072) (lf 1220629) (lf 1220629)) (node (lf 102816283967642) (lf 900825483691229248) (lf 102816283967642) (lf 102816283967642)) (node (lf 53332690018385) (lf 7231862349700968775702) (lf 53332690018385) (lf 53332690018385)) (lf 3375457)) (node (node (lf 10335977612) (lf 12885426220) (lf 10335977612) (lf 10335977612)) (node (lf 55531042054213) (lf 126450683117644) (lf 55531042054213) (lf 55531042054213)) (node (lf 136904835915977) (lf 7674638258362913259556) (lf 136904835915977) (lf 136904835915977)) (lf 954846693215076376)) (node (node (lf 11074289796) (lf 116560715481146) (lf 11074289796) (lf 11074289796)) (node (lf 113263322349706) (lf 828743704423596040) (lf 113263322349706) (lf 113263322349706)) (node (lf 16712130743) (lf 104465953390654) (lf 16712130743) (lf 16712130743)) (lf 1138794)))) (node (node (node (node (lf 1204363) (lf 981886982677020730) (lf 1204363) (lf 1204363)) (node (lf 57727649128487) (lf 123158724870216) (lf 57727649128487) (lf 57727649128487)) (node (lf 7449862223) (lf 6051252706886319079432) (lf 7449862223) (lf 7449862223)) (node (lf 1007675) (lf 7674737355146901635140) (lf 1007675) (lf 1007675))) (node (node (lf 1433745) (lf 119856968712216) (lf 1433745) (lf 1433745)) (node (lf 837769598262853778) (lf 954863183674900534) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 66526963769417) (lf 6051225687487578062860) (lf 66526963769417) (lf 66526963769417)) (lf 3391789)) (node (node (lf 6715326495144419672198) (lf 100062672109608) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 140200551866551) (lf 1008916274136842312) (lf 140200551866551) (lf 140200551866551)) (node (lf 15504007363) (lf 6272631660065350516762) (lf 15504007363) (lf 15504007363)) (lf 3285391)) (node (node (lf 35736342749209) (lf 1008911876090232876) (lf 35736342749209) (lf 35736342749209)) (node (lf 15503777987) (lf 9150621005030519259220) (lf 15503777987) (lf 15503777987)) (node (lf 17114718383) (lf 999889283538681892) (lf 17114718383) (lf 17114718383)) (lf 9060515880))) (node (node (node (lf 9463472261) (lf 1144024265575612488) (lf 9463472261) (lf 9463472261)) (node (lf 102266259726474) (lf 14227898452) (lf 102266259726474) (lf 102266259726474)) (node (lf 12396644407632502292496) (lf 738665111585325064) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3252619) (lf 999913472794493008) (lf 3252619) (lf 3252619))) (node (node (lf 5435957261) (lf 864774698452910104) (lf 5435957261) (lf 5435957261)) (node (lf 135802505322647) (lf 1116992771199942710) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510321755) (lf 5903633724897170210836) (lf 6510321755) (lf 6510321755)) (lf 3506497)) (node (node (lf 88520954929289) (lf 109957874253864) (lf 88520954929289) (lf 88520954929289)) (node (lf 106115691389105) (lf 9150566955237920948296) (lf 106115691389105) (lf 106115691389105)) (node (lf 135805324288199) (lf 101165807894560) (lf 135805324288199) (lf 135805324288199)) (lf 3539321)) (node (node (lf 12953329809) (lf 1117009263874179116) (lf 12953329809) (lf 12953329809)) (node (lf 57730333745221) (lf 1035951066443448416) (lf 57730333745221) (lf 57730333745221)) (node (lf 974947) (lf 8560181054193896308774) (lf 974947) (lf 974947)) (lf 9329000492))) (node (node (node (lf 1368199) (lf 119856096378970) (lf 1368199) (lf 1368199)) (node (lf 7449468967) (lf 15435874404) (lf 7449468967) (lf 7449468967)) (node (lf 1794259) (lf 765686709349597192) (lf 1794259) (lf 1794259)) (lf 3162383)) (node (node (lf 14027202705) (lf 8486511163792654336024) (lf 14027202705) (lf 14027202705)) (node (lf 136352328261784) (lf 954865382295502906) (lf 136352328261784) (lf 136352328261784)) (node (lf 140202833862863) (lf 7305793440084505690132) (lf 140202833862863) (lf 140202833862863)) (lf 3375445)) (node (node (lf 14698143899) (lf 123152013983784) (lf 14698143899) (lf 14698143899)) (node (lf 13624729795) (lf 116555346772044) (lf 13624729795) (lf 13624729795)) (node (lf 66527500755045) (lf 8781397866791225835556) (lf 66527500755045) (lf 66527500755045)) (lf 3539327)) (node (node (lf 12013854883) (lf 12214435894) (lf 12013854883) (lf 12013854883)) (node (lf 1044949476249747652) (lf 6051162634893771505672) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 958565) (lf 8560172049193664806954) (lf 958565) (lf 958565)) (lf 14630469643))) (node (node (node (lf 221195) (lf 136348770959466) (lf 221195) (lf 221195)) (node (lf 35737416605737) (lf 9150449851752004452406) (lf 35737416605737) (lf 35737416605737)) (node (lf 14295793812) (lf 7305766411889671651336) (lf 14295793812) (lf 14295793812)) (lf 3195163)) (node (node (lf 117108257235091) (lf 12885426216) (lf 117108257235091) (lf 117108257235091)) (node (lf 69823350956091) (lf 981890277923455040) (lf 69823350956091) (lf 69823350956091)) (node (lf 12986944728738600517712) (lf 7305658333195195957270) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3514795)) (node (node (lf 6375612447) (lf 14630469676) (lf 6375612447) (lf 6375612447)) (node (lf 117111478853765) (lf 1117019159478976588) (lf 117111478853765) (lf 117111478853765)) (node (lf 58830516477995) (lf 855785095276511268) (lf 58830516477995) (lf 58830516477995)) (lf 83572212662296)) (node (node (lf 30239724216359) (lf 126456320278586) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535388921925) (lf 666607517547266056) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023655) (lf 1044943977549987910) (lf 2023655) (lf 2023655)) (lf 17046757502))))) (node (node (node (node (node (lf 286739) (lf 981884783385329718) (lf 286739) (lf 286739)) (node (lf 88859811120685952352403462) (lf 116561118134336) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12249052440094493458500) (lf 828744803935240200) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 13872496543863466164312) (lf 127555697705048) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1400971) (lf 864774695634173976) (lf 1400971) (lf 1400971)) (node (lf 12953460881) (lf 9150485880549023481910) (lf 12953460881) (lf 12953460881)) (node (lf 122059885166742) (lf 8560172030501967134728) (lf 122059885166742) (lf 122059885166742)) (lf 3244321)) (node (node (lf 14295408773) (lf 15033172008) (lf 14295408773) (lf 14295408773)) (node (lf 106115691405495) (lf 954868680830386240) (lf 106115691405495) (lf 106115691405495)) (node (lf 123710025113761) (lf 891813891356016662) (lf 123710025113761) (lf 123710025113761)) (lf 3506533)) (node (node (lf 10805829787) (lf 16643981356) (lf 10805829787) (lf 10805829787)) (node (lf 116561454579844) (lf 981901273710936148) (lf 116561454579844) (lf 116561454579844)) (node (lf 109412288176132714901618730) (lf 1044936279626416164) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 1143997877296545816))) (node (node (node (lf 1597603) (lf 102263910383674) (lf 1597603) (lf 1597603)) (node (lf 57727649128457) (lf 139651399532616) (lf 57727649128457) (lf 57727649128457)) (node (lf 13893198023) (lf 7305631303900850290696) (lf 13893198023) (lf 13893198023)) (node (lf 14093884496544902529086) (lf 936856480538820676) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1302663) (lf 136349643374616) (lf 1302663) (lf 1302663)) (node (lf 105015777091763) (lf 981884781439172662) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232909840411) (lf 738667310608580620) (lf 52232909840411) (lf 52232909840411)) (lf 3359031)) (node (node (lf 18143619768329) (lf 1035930175722176552) (lf 18143619768329) (lf 18143619768329)) (node (lf 7084410014100092207262) (lf 1144024264971223112) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 13134604255219359170596) (lf 6493992592248802672672) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3391859)) (node (node (lf 10625612834976808763408) (lf 1117002666804314156) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 48933166964805) (lf 1008926170010091610) (lf 48933166964805) (lf 48933166964805)) (node (lf 1958097) (lf 7674638259462424887334) (lf 1958097) (lf 1958097)) (lf 136348770959400))) (node (node (node (lf 11074117765) (lf 136348770959436) (lf 11074117765) (lf 11074117765)) (node (lf 26941055082509) (lf 123159932829786) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085524113) (lf 828753600028393480) (lf 123709085524113) (lf 123709085524113)) (lf 3547567)) (node (node (lf 5436088337) (lf 8486403077401597247512) (lf 5436088337) (lf 5436088337)) (node (lf 9076653869361651826838) (lf 9150449853951027707962) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241820749) (lf 7305631310497920057364) (lf 6241820749) (lf 6241820749)) (lf 3227975)) (node (node (lf 101715094446217) (lf 6711509032) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115624272032) (lf 109958277136456) (lf 106115624272032) (lf 106115624272032)) (node (lf 127008828350631) (lf 8560181050895361425440) (lf 127008828350631) (lf 127008828350631)) (lf 3416479)) (node (node (lf 123708011454617) (lf 123152013983788) (lf 123708011454617) (lf 123708011454617)) (node (lf 57729796874249) (lf 9372063005305799114848) (lf 57729796874249) (lf 57729796874249)) (node (lf 811091) (lf 792726998811541546) (lf 811091) (lf 811091)) (lf 12483387450))) (node (node (node (lf 79790579942186610048679940) (lf 123154362826848) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 16040468655) (lf 136354877866086) (lf 16040468655) (lf 16040468655)) (node (lf 51133264076869) (lf 7453277314084833198088) (lf 51133264076869) (lf 51133264076869)) (lf 3326223)) (node (node (lf 10134659219) (lf 1116976278525526040) (lf 10134659219) (lf 10134659219)) (node (lf 11585104751532957909018) (lf 102261695742010) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 140202699612367) (lf 828750302432985110) (lf 140202699612367) (lf 140202699612367)) (lf 3359067)) (node (node (lf 10805797013) (lf 7114358824) (lf 10805797013) (lf 10805797013)) (node (lf 1613893) (lf 1035947767908483148) (lf 1613893) (lf 1613893)) (node (lf 57731273269289) (lf 765702102512386084) (lf 57731273269289) (lf 57731273269289)) (lf 10201653272)) (node (node (lf 55528357404707) (lf 126456051843126) (lf 55528357404707) (lf 55528357404707)) (node (lf 1663051) (lf 7305541231908302716936) (lf 1663051) (lf 1663051)) (node (lf 8121147447) (lf 7305793455477668479024) (lf 8121147447) (lf 8121147447)) (lf 1106020)))) (node (node (node (node (lf 1138821) (lf 100064887128118) (lf 1138821) (lf 1138821)) (node (lf 1035923583015338118) (lf 126456722931776) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436465223) (lf 675614716802023432) (lf 5436465223) (lf 5436465223)) (node (lf 16712122600) (lf 7305793463174249873470) (lf 16712122600) (lf 16712122600))) (node (node (lf 9887797105876965343236) (lf 1116976278525018136) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3959840803) (lf 100062269636662) (lf 3959840803) (lf 3959840803)) (node (lf 1108007568218308758) (lf 8560181037701221892104) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3260711)) (node (node (lf 10256524826167014998022) (lf 16643981352) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 106115691372719) (lf 1035933474257403968) (lf 106115691372719) (lf 106115691372719)) (node (lf 123709957996704) (lf 8781505945485701529622) (lf 123709957996704) (lf 123709957996704)) (lf 3457383)) (node (node (lf 10671579287) (lf 1144014369366392876) (lf 10671579287) (lf 10671579287)) (node (lf 12027628456416746422278) (lf 9371927890719907987540) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 69826438291503) (lf 882795692824231972) (lf 69826438291503) (lf 69826438291503)) (lf 1138728))) (node (node (node (lf 2483101701) (lf 109956263641095) (lf 2483101701) (lf 2483101701)) (node (lf 10920940892388331913224) (lf 819276) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 16040714439) (lf 6493992579054663139336) (lf 16040714439) (lf 16040714439)) (node (lf 140204243271902) (lf 8781695121958818873412) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1695903) (lf 7084387477402337886232) (lf 1695903) (lf 1695903)) (node (lf 135802505339063) (lf 9150593966940080570422) (lf 135802505339063) (lf 135802505339063)) (node (lf 104576584816600607743361050) (lf 8560054939110678544396) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3391803)) (node (node (lf 48930482233365) (lf 105559827677224) (lf 48930482233365) (lf 48930482233365)) (node (lf 9371810785588483047582) (lf 954873079279550536) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 65428391796839) (lf 738678305724858400) (lf 65428391796839) (lf 65428391796839)) (lf 3252619)) (node (node (lf 15100813471) (lf 123151745384492) (lf 15100813471) (lf 15100813471)) (node (lf 57729796874311) (lf 1035947767908565082) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040730801) (lf 891813892429758502) (lf 16040730801) (lf 16040730801)) (lf 109960223064108))) (node (node (node (lf 1105927) (lf 1008922874092453972) (lf 1105927) (lf 1105927)) (node (lf 1351104630041640972) (lf 136354072559706) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1728595) (lf 7674593206973476683784) (lf 1728595) (lf 1728595)) (lf 3227913)) (node (node (lf 11879456909) (lf 83569595219992) (lf 11879456909) (lf 11879456909)) (node (lf 136901614297241) (lf 8265042167208377647162) (lf 136901614297241) (lf 136901614297241)) (node (lf 15101321435) (lf 8560027921910960783380) (lf 15101321435) (lf 15101321435)) (lf 3490121)) (node (node (lf 828746454143238280) (lf 1035944469373550632) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4765294659) (lf 1117002666804592712) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266394310) (lf 7010510435711887654948) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3539325)) (node (node (lf 2885984291) (lf 126450683117612) (lf 2885984291) (lf 2885984291)) (node (lf 114912455614661) (lf 136347495776356) (lf 114912455614661) (lf 114912455614661)) (node (lf 2023635) (lf 1044936280029069354) (lf 2023635) (lf 2023635)) (lf 622599))) (node (node (node (lf 110511187435657) (lf 1144037459715145824) (lf 110511187435657) (lf 110511187435657)) (node (lf 12819226791) (lf 139654620758136) (lf 12819226791) (lf 12819226791)) (node (lf 102762974726246480931749908) (lf 855785093397463048) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3162391)) (node (node (lf 10403111059) (lf 123151745122344) (lf 10403111059) (lf 10403111059)) (node (lf 104466155454634) (lf 1116994970223198266) (lf 104466155454634) (lf 104466155454634)) (node (lf 1843297) (lf 6272631657866327261206) (lf 1843297) (lf 1843297)) (lf 3490139)) (node (node (lf 87971266199692) (lf 1144050653250650152) (lf 87971266199692) (lf 87971266199692)) (node (lf 55531042021443) (lf 123152013983820) (lf 55531042021443) (lf 55531042021443)) (node (lf 66527500509225) (lf 7231916400593078714404) (lf 66527500509225) (lf 66527500509225)) (lf 900803497418096664)) (node (node (lf 11074289796) (lf 105565599039546) (lf 11074289796) (lf 11074289796)) (node (lf 99740291179273090748661770) (lf 6051198663690790535176) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 17114800375) (lf 936845485422542896) (lf 17114800375) (lf 17114800375)) (lf 868359)))) (node (node (node (node (lf 1204359) (lf 954865384644313146) (lf 1204359) (lf 1204359)) (node (lf 22542605918217) (lf 13422395464) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449731147) (lf 6493947543058389352456) (lf 7449731147) (lf 7449731147)) (node (lf 1040507) (lf 8560199081786545356862) (lf 1040507) (lf 1040507))) (node (node (lf 1187979) (lf 109961363914776) (lf 1187979) (lf 1187979)) (node (lf 12282388627) (lf 8265096208204882935862) (lf 12282388627) (lf 12282388627)) (node (lf 66526426865737) (lf 999873890375893000) (lf 66526426865737) (lf 66526426865737)) (lf 3457321)) (node (node (lf 12282175639) (lf 100060658843688) (lf 12282175639) (lf 12282175639)) (node (lf 140200686117023) (lf 9372062987713613070400) (lf 140200686117023) (lf 140200686117023)) (node (lf 7181475939) (lf 891795195497594902) (lf 7181475939) (lf 7181475939)) (lf 3457387)) (node (node (lf 14966579351) (lf 1144016568389681196) (lf 14966579351) (lf 14966579351)) (node (lf 127007486189767) (lf 1035944469373681748) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040911055) (lf 909817290588504100) (lf 16040911055) (lf 16040911055)) (lf 109960223064104))) (node (node (node (lf 4630618117) (lf 109960223293512) (lf 4630618117) (lf 4630618117)) (node (lf 90068884478223274941366282) (lf 17046683724) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53331750395977) (lf 7305649318299359805448) (lf 53331750395977) (lf 53331750395977)) (node (lf 1148553160883421374) (lf 999907975236354118) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1140957193) (lf 7822284261949826400280) (lf 1140957193) (lf 1140957193)) (node (lf 105015642841239) (lf 1116992771199893558) (lf 105015642841239) (lf 105015642841239)) (node (lf 122060489244826) (lf 855785093665898508) (lf 122060489244826) (lf 122060489244826)) (lf 3375425)) (node (node (lf 88520954929301) (lf 954873077803057192) (lf 88520954929301) (lf 88520954929301)) (node (lf 175926223028256) (lf 981894676641169480) (lf 175926223028256) (lf 175926223028256)) (node (lf 108203214755541699262988326) (lf 7305676353091263610912) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3449251)) (node (node (lf 10805780625) (lf 116554944118828) (lf 10805780625) (lf 10805780625)) (node (lf 57729259986953) (lf 1117012562409242714) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638077617) (lf 882796792335859750) (lf 15638077617) (lf 15638077617)) (lf 123154362794028))) (node (node (node (lf 581639) (lf 1117009265149542484) (lf 581639) (lf 581639)) (node (lf 7449485359) (lf 15033253984) (lf 7449485359) (lf 7449485359)) (node (lf 14698586323) (lf 6494019600652427411464) (lf 14698586323) (lf 14698586323)) (lf 3195149)) (node (node (lf 14026940553) (lf 8486457120597125791768) (lf 14026940553) (lf 14026940553)) (node (lf 1116998273120780440) (lf 9371846811632964010042) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 15101321423) (lf 855785094202769428) (lf 15101321423) (lf 15101321423)) (lf 3490125)) (node (node (lf 10404224882845061103626) (lf 119853479051304) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 13624713411) (lf 1008922871206674508) (lf 13624713411) (lf 13624713411)) (node (lf 9076870068535266164902) (lf 7674593222366639472676) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3441023)) (node (node (lf 11208532131) (lf 1144050653250650156) (lf 11208532131) (lf 11208532131)) (node (lf 128106595147913) (lf 936856482887630916) (lf 128106595147913) (lf 128106595147913)) (node (lf 1728691) (lf 8781505956480817807402) (lf 1728691) (lf 1728691)) (lf 14227767307))) (node (node (node (lf 900803497552822404) (lf 126450951569419) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1450033) (lf 9150422830154240180278) (lf 1450033) (lf 1450033)) (node (lf 14295908500) (lf 101164197281800) (lf 14295908500) (lf 14295908500)) (lf 3293463)) (node (node (lf 46730922074131) (lf 136347495268392) (lf 46730922074131) (lf 46730922074131)) (node (lf 855786745484361882) (lf 900825485301841984) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332690018337) (lf 738672808166719510) (lf 53332690018337) (lf 53332690018337)) (lf 3408225)) (node (node (lf 10738630796) (lf 13422362668) (lf 10738630796) (lf 10738630796)) (node (lf 55531042086981) (lf 7114358860) (lf 55531042086981) (lf 55531042086981)) (node (lf 16712016073) (lf 792723700276658212) (lf 16712016073) (lf 16712016073)) (lf 981868290710913048)) (node (node (lf 11074289796) (lf 119859250413626) (lf 11074289796) (lf 11074289796)) (node (lf 119860593516682) (lf 7231790284410349322248) (lf 119860593516682) (lf 119860593516682)) (node (lf 17114783975) (lf 107764488273988) (lf 17114783975) (lf 17114783975)) (lf 16644104312)))) (node (node (node (node (lf 1335435) (lf 1008908580172857402) (lf 1335435) (lf 1335435)) (node (lf 57727112241161) (lf 13422592072) (lf 57727112241161) (lf 57727112241161)) (node (lf 14027448523) (lf 6125039683181291503624) (lf 14027448523) (lf 14027448523)) (node (lf 208915397509212) (lf 891820484265033796) (lf 208915397509212) (lf 208915397509212))) (node (node (lf 1695889) (lf 123155503644696) (lf 1695889) (lf 1695889)) (node (lf 1499191) (lf 9150539923744552026166) (lf 1499191) (lf 1499191)) (node (lf 53332287234073) (lf 7453178237092054122508) (lf 53332287234073) (lf 53332287234073)) (lf 3522861)) (node (node (lf 1253401) (lf 1116992771199516712) (lf 1253401) (lf 1253401)) (node (lf 140200551866543) (lf 109957874286664) (lf 140200551866543) (lf 140200551866543)) (node (lf 15504007331) (lf 6493992588950267789338) (lf 15504007331) (lf 15504007331)) (lf 3309935)) (node (node (lf 53328528793625) (lf 109956263641132) (lf 53328528793625) (lf 53328528793625)) (node (lf 15503843527) (lf 9371981933915436531796) (lf 15503843527) (lf 15503843527)) (node (lf 140203773452495) (lf 1071946878650351652) (lf 140203773452495) (lf 140203773452495)) (lf 126450682626055))) (node (node (node (lf 10000343173) (lf 116557292929100) (lf 10000343173) (lf 10000343173)) (node (lf 102266058326154) (lf 126458065109076) (lf 102266058326154) (lf 102266058326154)) (node (lf 123709085573321) (lf 8191093033839028895752) (lf 123709085573321) (lf 123709085573321)) (node (lf 3318163) (lf 1044949469739286608) (lf 3318163) (lf 3318163))) (node (node (lf 2214731785) (lf 9371810764144247308312) (lf 2214731785) (lf 2214731785)) (node (lf 7010591510958326464662) (lf 1144014369366818870) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241869909) (lf 6051207677487115059220) (lf 6241869909) (lf 6241869909)) (lf 3522881)) (node (node (lf 101715631349911) (lf 1035937872303685672) (lf 101715631349911) (lf 101715631349911)) (node (lf 106115691389089) (lf 1008916274405441608) (lf 106115691389089) (lf 106115691389089)) (node (lf 135805324288167) (lf 1044936279357980704) (lf 135805324288167) (lf 135805324288167)) (lf 3187075)) (node (node (lf 15100813457) (lf 1144030862041055276) (lf 15100813457) (lf 15100813457)) (node (lf 48933166948361) (lf 123152416669792) (lf 48933166948361) (lf 48933166948361)) (node (lf 974931) (lf 936839987864404006) (lf 974931) (lf 974931)) (lf 136348770959404))) (node (node (node (lf 1630343) (lf 1035947770123173978) (lf 1630343) (lf 1630343)) (node (lf 7449600047) (lf 868452) (lf 7449600047) (lf 7449600047)) (node (lf 1728707) (lf 828759097586614280) (lf 1728707) (lf 1728707)) (lf 3211535)) (node (node (lf 7674638256168252833928) (lf 9371954879332323426328) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1531963) (lf 981886980059775034) (lf 1531963) (lf 1531963)) (node (lf 140202833862815) (lf 882786896731209748) (lf 140202833862815) (lf 140202833862815)) (lf 3391829)) (node (node (lf 12550627475) (lf 1035951066443415592) (lf 12550627475) (lf 12550627475)) (node (lf 14161600707) (lf 1117009263874179148) (lf 14161600707) (lf 14161600707)) (node (lf 57731273498697) (lf 828755800930730020) (lf 57731273498697) (lf 57731273498697)) (lf 83571943604235)) (node (node (lf 15235080355) (lf 116560447045686) (lf 15235080355) (lf 15235080355)) (node (lf 8560226109437932765320) (lf 6124949611188743929864) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 958549) (lf 891806190613872682) (lf 958549) (lf 958549)) (lf 14630871130))) (node (node (node (lf 352267) (lf 10200875032) (lf 352267) (lf 352267)) (node (lf 35737416605713) (lf 7822320307239519846454) (lf 35737416605713) (lf 35737416605713)) (node (lf 14967005383) (lf 855758701897170952) (lf 14967005383) (lf 14967005383)) (lf 3277083)) (node (node (lf 14295408787) (lf 13422362664) (lf 14295408787) (lf 14295408787)) (node (lf 69823350956087) (lf 105559827775552) (lf 69823350956087) (lf 69823350956087)) (node (lf 12986944728738600517664) (lf 747680007421476886) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3375461)) (node (node (lf 2080595991) (lf 15033172012) (lf 2080595991) (lf 2080595991)) (node (lf 116561655931074) (lf 1144040757645852748) (lf 116561655931074) (lf 116561655931074)) (node (lf 13355992209000575549514) (lf 882806693040783396) (lf 13355992209000575549514) (lf 13355992209000575549514)) (lf 1035911486239457304)) (node (node (lf 56628540153895) (lf 12483117114) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535388921869) (lf 5903633718300100444168) (lf 44535388921869) (lf 44535388921869)) (node (lf 16577781943) (lf 111063023157322) (lf 16577781943) (lf 16577781943)) (lf 837769595577647158))))))
set_option maxRecDepth 524288 in
private def p24161 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cfc31c46bf8d821afa34fc6c10d3d1a6636086988df71bf437d46ef8dfa1bba372c6fd0dc91b5e37e86d68d9f1bf436747178e461c5a387c7230e1d1b5639186d48e0b1c8c38246418ea61902388c7530e211c2e3a9870a8d6b1ad439046db8d6a1b6a379c6f30e3d1bc638e86f08d131c74344463b8e8218ea345c7410d15187e3a7861e8e931d3430f47458e8a187a396c74b0c3d1cae3a4861e8b971cb42e547258e56172a320c7250b95002e320800a8c7718ec00546398c72002a770c0bf00a23b82071c17901c53bf602e8efc9e3f17cc3094e97810e3a5a749c0871d253a560438e94841b017410643f581120fd21fcc08907f1084602e8210841f0174107421380ba084a11cc087047108ee043823a847b021c11e4e63810e398a11fc087047d0e8602f83a0823b016c08e407380b201ca03cc05900f101d602c80749e0704ec7814ea38be23a8a0c4c05b031204fc08e4ee19dc2019a766c18900b604dc76640e380fa038a78ec0450121399e0608e669e3703340484f19807a032c0484f1786aa0e0a048c08301213c562768f1388ba12ea369c6b50da500d603d80bb048e00d40464f11804a0e1a787c18901653c3601383869e1704542454e658732122a331c0871cc90f6602183d8812b198c04a40e381c6055a784c0dd0d8b108c05946a58d8a192a32ec0950d4a197236cc0510102190c36c4f07810e098405943f781120fda782c0cf1e090fee04483fa9e0b017413180b29d970364288400185420002393c5790c91199604a86650de61c7c2c946d9881a01441a983b107211a9639f86d90875199e3338094821f0144093810e8d23197404a463f8c7e081233bc7470e4e172a329c2fd1225080e0288217005e019a003c64f0d49000e09380bf04360954000c05100021bcc3488203000e000c765400180a2194c33b80009da7002c04a8ed30c753c0e073868e8d971ad4365465f8cbe0252770cee1034d19ce09386729deb176c77a469584fa0cea322c6450d293c0617e83348d5f1d1c357467380a202fc0bd81a7021a19cc343465b8db61ad432d4eff8e6a1aea77ec26304193bee3048ef98c3e1ccc3a387448d2f1c8c34b40718136029c0384ef783720d1a747ce8f09fd3bd62f186089de71d54374c7470dd11cd639b87349de3199404a4eef888a144236fc7470dbd3bb62ae8ae69dd707041a44ee98aba39823a8c7530ea23af2773c42501653b9621884ec9dc7075c0f7468f80b60654156811c840f0154331868f012a16341034ee18d0e193e397864e9ccf015410d8e669dbf014c087463d80a618f2356c7530d591a8e05783308d371a6c35182829d0f00fc7434e67805a019a32bc7410cad1a8635082828c93172c30f8e670e4918a632486289dbb176c3248ebc9db707041a64ed9807a00fc0ba46438d96025432186668cc3198404a46c78e5e1b1a000c06700020432351c7410d4501c601f80709daf022420f80b28ce71cbc339463d812a198431e8673022119be39f866e8cff1c7433f468d8e7e1a3276ac05900e119f63a0867c8d8b1cfc3624ed38e82197a768c34106593b3e04a86610c7a19cc0874ecd81ce0472765c10d00ce19bc39f864a8cd71d0433541f9810e07e2764c7550e271d1c389463f8d22025431f866483f309ac11e41f183e2004c0fc4165810a03bc0b246a1812a1a8439f865c80ef016403b4ec79caa181a762c5e91d87189c324c7510c921d0e3a1861e9caf02140b2432b8bc6395a194c32b015a0ca2760c5950c611aae30082cb022e0a5416146478c8e1aaa0eec1dd03be176275fc5e50ac6181a75ec5e31d593ace22480b28a03187c2808eb30e893aee2fa82cd0c2507660ec804703e53ae62f586289d6f069419b46b7866e0a9435b86a78ea61a9a75ac4fd0dbe3ace3a386f69d631154757c10308ed3ab630b86288c8b191435d460b8bb6182a394c7290b951b8639b86e09d5717bc3184ea989ba3a62753c04b03e53a9636e86e78ea61b9a751c5710c1d3a8606c82889d3f15dc3074e9d8382144274dc2f105e60a6411d4e99850e0a140594521804600942904e9783c609b411d4e9584d608e2749c26904753a4627e8e8f8e6a1cdc37c4e8d9976091c6f44e8b8112109c1ae83fa8787250c5af856b16b10ebe1e18c93075e32321e1c3c3192a0ecc64546158be618521e1c3c3075a323a744c05f0bfa0e82743c05901a6050c0394e858d9219d638e86748a7b017c21383a10a7314e429e85d89d07029405580289d0317742958e7f8c3e1c0c39b87489cfb17cc3074e7b8b9a174c2444e798bde184a246c05907b601d2243c48d0b9e121a73bc489090e17f473a43f381120d5c1f94e758842017c1e78355074139ce0c685071ce3108c27643d980b2035c1ec807287e7107c1f94e6f8c3e0cd43a287470d7139b62f384a10c1539ae240814c9cd3130430d83eb0952187c3738e678ea61d0a732c26d0479398e0ed82388b07186c1f585829cc3176c30485271cbf1ccc380c7470e01397630d84c107d612ba72dc4bd095510fe21f8447016539662ed85e30c2e15542ac855b0b12395e30486271cab1cc4729c7530ea139462e78e4f859e184a726c5d30b9e15542a782710419392e2ed856f093a1832724c5db0bce182a22cc45908b600a2723c61d051a0bec172422983fe08a2303c5db0c0d) (q (ReplayFast.packedGroup 6 0xb843ba4e4b88aa13642fc84889b9708cc1f58dca9adb0ddc2e5c5cb0f871b9423547758f8e1f92170c083010a1f0c1708d6d1ba2176c30e87df097a1b043998e6d0ed10b863e182e1098612f47f9884a85c313bc170861d0eea124c2ed861d1f9d0b86041808505c135b60818174904b3dec27f47c7810602143e348158bce39247258609092620542b28819104a11546b0c5fd1cc9199620b86649a9f1bcc77841ef83de4002677c5db06060caa619cc330f1d32760f4884f8a2e149a402c089010a134c25c47c7838205ca3bac5db0eea20144278ef91cd90b860dc817283df3fbc0518097001e007c1688ed5041a3fc41a1833f0f861f1c3c781ef0f5a0b84619c1e90fd50b860438c9d19de0b846a78c33043635b2677cd6119de0a846a450058106007400780852009401e24a845108d9401608481749ba3022404290029b4313143954d0184660fac6808dd09acb0fac6b24d019a020a846d04d1f8a2e08cc68ec3eb0b0932760418087010a327468e82431a3d400e22b84baa003020c04281731fff06e416c46b38e2e1aca7fec2d11e3d3fee39687050a490e4638b8580805700ac20a83909fcb18747f24ff98bce0a9430586478c8e1cf27fbc4d90a153fd626584aa9fe702240428f128d6f179c14682fb0d6d3fbe7f78ecd1fe3020c04281729fdf020c04281749fdb3e9c2354feb8e021b042e185269fd30f04112852312793f9e4a6894306e624da79fc11708aa11d4244848b085a3cfa762c6170b163b127f2c2330e861ab417241e183c2078c2ec4fe38bb2078c17a4fe180aa073431c4f3f86aa3cfa7efc0d906860a225edc0bb018a2f6a7eec5e90c4d3f6e06c8fd9831602ca7ebc0d9031a02ca3a8c7510e613f5672f86089f97016c7e54fd38a2e14a27e8c5db1f9f3be47244fcd8be6184e16986129f97017c2434fc9885e18ba025c04b0211055e0bf80e502ad3f1e37d87489d9f0124048405380a63b3a7e2c51d0bfe17627e1c0b1013e083c00980749f57109c7d54fc18b023efe17c823105dd3ef62de86249f77033c0484fb9860e0a4c1774fb78606392472a8eac9f6b394c3124dad83fe36b27d9c19b09fd3ec628a85269f5f1c2c37f4fad8ad6181a43bc26b065d21c626883f48f77115c23a438990ee1eec438871b0d3e0e227d5c35d07413ea629287a38dfa1c521c4c07b00fe1e8a1bfc37f002a0e227d3c6e50e913e962658fa3897a13fa7d0c45708ed3e7e3998f7e9f3b1b7c38085250b8e11aa7cdc601091d3e6630082c29f2f115423c4f958e5a3e4e38b85849f23115423b4f8f89923af27c6cf8108d93e2e17c82f09f131bdc27e4f878c02045c2444f8582c612da7c1c4cb09593e06372873b0c153dfe2f1860a9efb1ccc3054f7b8dee1be436f873508da16fc3054f7986ce14927bbc45709693dd60b18f7388ba12da7aac4bf1ea93dc62ce859b01663dac225850c9edf16740594f6d9dfe0cda7b5c1bf035e02ca7b4c2f9066d3d9e77c86069ecb177430c87429ec7020403f8f568f47093c0f487a29ec31cd438a4f5f9df2182a7aec6eb1eb71cd43054f598846112c0594877810201fc43888771eaf145c2c24f5588a212ba7a9c5f90c6d1a9604180cd01650e461a983b707221a940344f51831a036c3624f4f9e9e37b41df8de69e9f0eac1da8de89e9b13847a5c45d09693d262fc86308d0b023434281a8891b010c246418382760472086c183054204327a3c45d099e12d20e7c241039d0d8626c850886bf0d841af85d89e8b10841d04f4388aa11d27a0c59b0c5d3cfe1e883a09e7b17e426c86329e77065c08e4f0f80b63c3a79cc0b108993cde19e82889e6b0664193430b861602ca784c26503323c22799c26505111a1632b86849e631d141c24f2f898e187a15ec2bd056e1762796c023002207ca795c4210899011e023869a821f043c3254689804e0e0a328c6510d1206a239fc73f0cd13c8e79183269e5300640f74f2785c61922792c35507413c8e139862e9e430cfc1694edd8bf218ba75cc0e70239396e35f861e8ea718b4139832e8e9f39fc294474d8dce12a2087c66f021d1a6e0688090846f0d6c01441cf84a6073c34d82368e97187c35f83368e8f0e0c3a2c35b06b217623a0c5f909b218ba39fc66f1dbd050e0698143007e3b5239bc7490df613f2397c0db08991ca620386d70e911c8e30082c8858f011c04842bf857e1744163463f80aa18fa314c6170c51081e12e82068db3105436c453d86ba14f2390c6171db90cae30b832a875f156c1d7410f82f6043a001c17b00051c7e30b8eb880d30144034406780a2019a2c3c6190b0d161630c85848b0318642c0457f8c3215fa256c61b095912a630d84a88a531774294415780fa055a11bc07f046d056603e81588723015c1c8408d80f602321f7c08107dd0e3e02b838e8727015c1c9420580aa0812088c05302210436029810c811f01ec04744718bbe11c2237c5df08dd11b62ef846c8c13176c30446258c2e1892172c61d05c912be30d84ae8957186c255471d8c36396a174c61d05d10b9e30e82e68c1b176c306446b8bbe11aa313c6170c4d18ae30b862a8a57177429545258bba1492293c5dd0a4d1c3639b87288e071cdc38646a98e6e1aa233dc7370cf51bf639b87028d831d1c3a2469d8e8e1a72336c72f0cd91a4639f86908c73) (ReplayFast.packedGroup 6 0x40c3c24ce580be40bc71a4557876a0edc42283a3015602642268e3e8aa7155c2e6855299c321141d180ab0132017c672844d19c1339642283a3076a40bc6724fcd874640ba663c05f00b633a40918cc69aaf178c3124765842e1d92422c84507760f146ab83a300be393e00d800d0706387a422c4370402393c24e88449c9f355c02c805f1919386677c860c8c87190c1c94e158bee40d26d2c2fd1d79355e1d283b1075a016467bcc85105b0e8c3ce47a18bf2411a3cec01b001a0e0a3ccc4c309fd1e560cd87748f2312f43144575803600341c242018aea1d9c10087950f3a1e8402e800d00323c7c0fa879119aa35641a182211b511e4610b821b19ee0d0c6bb42018f22080421a805f00b2355c3cb47958f2a15d47e647958aea1e743c887a10bea1e5430787990aee1dba3ccc0a70132072c006801919aa085c0fa8cf68f2b17d405380990396016c00b800d0eca1e5467581230f311e763c885750f42029c04c80591e3e17cc307879d039630a42bb882c8f3b1e2c75d805d00b2314402d8c0f001a00640fa8c3d042a31ac19e8c7f05421f023c8c57500b21e84100805f07463c7c2f9879d1c323aec02f805d00b60ec46d28d171b760cfc8228e1500ca0a843c8479d814e026402f805d001a00640e5901107621e746dd8e4f0ec940461d1805f00b2386600d800d191a0e9470c8c849b4b017c02e83b10f3a41146dd479d80be016c1d88d17024e35123ccd04b199115d63d082010be6411c78f82cf0c1e15d43cc879d1b4a15dc3cb4da580be016400d800d07460dd41c28c850762387a2bac05f00ba003400c8da50aea0ec46dd8e4f842e07d46ca457580ba01646288ea30ae939062fa8e4e9b870e0c6404da78be6369674f87ca9aaf15dc1f14d539aa608846d24cff80be017402c83ad078a3132100c2010f431e842f990470fa9214e02e8059189e355c1108da68f4317cc74f87cb09221f822bac7c103fe1fb2100cf1f10a60b3c08f8fcb0be615d474f82008507085410b8c6a840317cc307805d00b2003400c81f5040231446df8d590b6e16ac01790111b52370c11080c104ae001c0334201801a00642f9860f03ea3a8c02c82010506085c8288c928507016461e8d9b043633fa100c05f0f221e8410087530b56414c2db8e41050637b2829c05f00b2326c2988c8c8507003400c81f500be03047208d952022080c003c007050539063cb801b001a0eac2988e2d1c33411c1c24753814e017c02d8d1b1c620a842988e190ea63902429c8530ecd410605580a700be016c82084eca0a3017402c8c51001a00642db8c6b03ea085461e4cff801a00642db81f51aed214e2ba80a70132072c2f98059001a00640fa8cff10a633dc8288c9318521e5410c8215193216dc6355051842e1e2a67bc05b00b233dc61e81271a5d413e5f781251801214e2f990491d3e214a826cc05024a2fca824c5f3208d33fe006801719aa412c6604cd580ba016c02c8c5119fe049c69a45758be63c7c02e805b00b2005c00682d10aea41246288cff0ece048c66a904ba08e0422824c017001a411c0848cc10ef21dcc2488e9f0edd330602e805b00b2412460181311981412602e8059025604945f8504380ba016c02c8c2b025633b22bac5f30c1e3c7c16682d1208615d4823c05f00b61dae22a848a8aeb1dac2ba88530ef21dcc248876e90a7214c24c84951069214e426849f10651dae3b590472092125442981ff1005412640481ff10d1411e3cd84950f31410e78f8fcb00b2410c649805b00b2303c16682d10156029c02f8017001a17cc245860f08aa117408484ed17fa3a8c3b5812118520cfc2d58eaaa0873c7c16682d100be016c00b800d2086346c2f9848b08aa04246728123208b3a8c3b550438156026422690338aee39f23b5c76520661daa820c45d091540fe63b8129180d40f600b800d02111e563cd81a50f293ed67da86f4a0770bfc38f833520731afc3ae4c6d842a31b281bc16302e120b641a876f034a20b281ac05f00ba16542ab503383fe1dfa818c2f91d5540be04c80ab089940b602e805b063a0a4c164502b8436085c6b5502984361d92813c05f00b231c410b8d809e530034794502580ba016c18982be819700f40658072a04710bc1d050218bf618c2259c4b31cad407e0ee820c8da30fbc2c886f30da1407622f83650bb1406e02683e30705406606580749a9f353c2c85017834a392e7b6860c8a8703a472b42b789b21d0479e8f911fee392c2848ecd056e115424284751cea150c2ec50158e5a1c5c2bf50139dde0e0a808c7e703d21e2a807c7330e021492806c5ef1d561694307500b8b2a17dc3174fef8bca181a78ec4551e2318042ec4ec1807e01da6e5c37510c7145c29248478bf60c4c319482986e615a429248278afe3b2431248218bc6181a40cc1731e3a05c240ac55f0a2a149420386d70e0d1ffe30084848f4f12f426584a88f27004478842e185fe0cda0f7c1ef201620a42ed87ff1fde1e4c3e38821102a0b8439986c10c32209a170c4c3097a20646e8881c83df0b840f78089010e402c3df87a71ba2218c4238dcb10f932ae2fb8ec090eb1bf43584857848e32aa3d3c1ef05c2402c3d3884710ae1efc010800f003e21d41c381f306ee07a46bf500b83de3c7a804c1e90a55400628a85dd0c911dd67e384fe85c3))) (q (ReplayFast.packedGroup 6 0x175c1644039905a00e2033c01b001a0fcc7d083808073019c01c805f011a02de7e680938a0e3f2a046c08d078a0efc70e408d9c3e0eec71840678072000402f8093011a34e40338099001a0242033c05f00b633a4070805d1a6603d4663802d0746013c00d800d194201ec05b80670cb2023c7948d2d04060734326863b0cd60da407d8d4108ca0e02033c05f194202dc02d8ce901c2017469980f5198e00b41d1864f0cda019c07d821f08ca351c2ba85b71a820eec6a1408d8002024c01c805f00b633a407080f5198e01746998e670c9619343358657018200b41d1804f01f611942ba8d4106e20dac047808d194234dc0ec8d2d0ec23f82049c03900be016c04980b9017e05ec68a83c51a2d02fe01c8001025a017c02e805b017e36e468a8deb01c2043a05fc039000204b405f802d0746017c02e805b077607440d486870c9e19b41008e6719fa069c6da420180be016c6f38d03034f15d4070846501f502e601c80bf000200b402f80f50132017402d820103a2069c6d78d0702f602e40bb82c7204d069e05480991e6e069a0e8c4ef1089069e1d18001007208041dd83c708d20bb407081a706660742234c05f00ba16cc6de42ed80be016c2d98d18834f04b405f802d00be05ec33981a705421a1c707866d01f611942ba4201812600e4000805f00ba016c6fc8db91a2a03840e88333067a19d433941d181520264144410f821e399a086c2171ae1024e5fb800101ea05da01cc05900be000401c8c70811b01fc0e8863a8073017c02c8c8d074600e4232801b001a017c02c84690702320201cc05900be016c605812501ea08040468be70072306c0b4810c807303d4100805900be016c605812501c205fc76f86710cd602345f380fb0072024c61b410d82963e443b9409381320b1a046c05900be016c60580e1011a306c0bf873f0ec90236019805900be016c60580e100ba313405480a7002e395c07d86690cda19bc32c810d1dbe31f4049817b05da02346138c5b04863f7c632420180be016c7d08487099e0804426849d10a91d9601980fa817701ec12a80bb0ccd1b3602d805918120e94606468d80b6016460483a5075230342d88c108173049c05c46518e72183231fc2331c8d0f2e02f805b0ba61734247400180020f062648fca875f0ecc1de8c80840b0ec47014031878a37e2002c05f00b200141d78031075a32520f6c1ed1c3e0f2471041ed877e0f0471c41d587560edc1da8e2a800b0ed4002403180be01641d78c98800b0ec41db8e3e800300140188000828b074431f40b98ca2019a018c031076a0edc1d583a30f3a16c47154031876a0eac1d883a30f3a389a000c1d50d1a001402f805b003200041028031078a37e468a8ea7025614446c981450ec900c602f83a31c620eec7274001800a0e8c02f8bdb000238e41e08e4e8003001402d805f17b6345c34680b90a0e351409380bf00ba36ec00081ed1c3e00c41e58067043616dc7a743cb80b6017c68b85071a8a05ec09380bf0ca107b62ad805b00be2f6c68b868d03aa001405c85071a8a01746dd843500320d9c75383cb1b2a1b3410b87010b6e07b46f64bdb800a0f241df83a300be16c43ce8e208d0b180479f40b980be38dc1e483c51c7616c471940058746017c02c80050172323464583b90f3a320205cc059074602e464983a50c871e7464240b980b20e8c1d683a70f3a320a01bc7511de9001634681d51f9600041d1805f00b2006c00680b9000a0ecc1de8dc2800b02e41d1805f00b200143ce8bf717ce0e9c5f2400581720e8c02f805d00b2006c0068005189a0e9c1c18c4a800b02e41d1801b001a0e0c283805f00b2106c2db85ab000a00dc6408531191100de02f8059074e00dc632441b80be01641a7cc8f074e321a002c50700be01642db85ab000a318c004c3a718c90016045807b00be016c02c804f04aa2f6c01b8c8118123094644812902f6106c029800500120e4a01bc05901162f6c02f805b00320e9c01b8c0b184e04a40bd8685048e3a9c61b40b98a0e017c02e805b00b2013c6468c0f18a230a40bd8bf717d201ec05c882d190a0d3c1d48c990b6e16ac63590531936095420d864297ef003434d47538bde183a364c16305260bc2363c5fb20591a3600087e08ceb0a84709420580be01746dd8cff1b71075602c805f03aa2fe41d18ce3077e081466e46619f220e020eac3a303aa0eac1da8f910aea337a0eac05903aa0e9c5fb83a3040b3e442ba41d580b22ff20e9c1d503a61902000c05909de211400082051f9a2fea002c6c90d8e19d433080051dbd08162778001074640bc102468b8ba61734245455798da3152102c8450402016471a8c928003155c2ad8ce1108a0e8c00c9011076a4114306873b0e7a1bec35f85031d4e02ac04c805d206a113400041ed839a095401780bf024e019c325864d0d1a1a2c0f6820504b714542924001817e017402d8d1b1b7e38f46cd812702f600bc0e680671dc2192c199868d0ea60cd412d80008ea701746df805b1a3609540018205053e1d4a822d011076a155c67088450402017400c8ea70f4a40d681a8217044236fc2db8da8a06b35646cd821b0b6e35da808cce1040238d42ab884500be16c47184ce58bfa411a2abc845074602ac04c805f0aae33941e4844d1c6133961d18ce49c6b1274248849f10aa) (q (ReplayFast.packedGroup 6 0x1212719c5691b9538ae2b6890a9c4317bc3174e138b124052707c5ed0bba157477d4e0d8bde3a7a6a1c5e51a8537e613b85b8839b0ddc2ef87490e561b3436b86fd081609140e64deb8e5a1c5c6f3c5190b1615fa6e1c293060e0bc26dec1bb0211200600088009b7315747f74daf8a4a397c41047659f3a1d926a9c58b1a21351e21b80c29a8b107c1fa4d438aba18226a0c377007134e618e8d378bf618ca5f4c57117d130366068a6c9a6b297c213c56b12190d761ae842707e934ce1ee804307c534b654a82ff171d346e0aa84ac9a33132c17f87209a2f16246884d158c32145c689ce7f0a4d344630c85172029341e2fe85d88497092c2434d038ade158c4b24cff8112116423a847706ae03fc0144cfd8dfa3f4a67bc8a90aea27b2674c49d09422312671c5f90bb1338638a86fd10c533762ed85dd14c1331e0b3850a8f9b0bec3e64ca1800220f241dc0011075327e17f87cc817f02fc19d4c9581ae01d2636c025002a042200dc01b18d932462e9854e991f117c0144c89822e121a643c5eb05fe189a0d5c1ab016531f61b3855b10c51fa65308a6f0fd22962636c0ab07f5319e2fe848498ab17f42ac4c278be61212612c5e309263d745f24c1b88c200a2608c5d30b9a1212606c2ff13d11eae30b87aa98171ccc30443f38bc60fcc38a47e98fd22f92604c4931c912fee80e83fa97f3171c3bc4bf786360b0a5f4c5f10a9d2f9e28c877897cb11443d34bdb8bf23d02426c4610bb121162f78f40905b11444168f549067293452b8a6b14da114424987a7105b3a94235481588c204647cd47f99f3a1cca3f4c5171f261bb23f1c39903a511c624984708673396c19c47dd8ea2182a2c3c5190b16161a3ebc5e31f191f467ad86ba8f9b3db472447cb8bb6177c52147ab8d821ccc77a47798c323e523b8c6170d821d9639988208ec300043e5475f9ec23fba39fc49109262d2238dc7330c0d1b7600088328db3177436646d18bde18ca350c0c90d411b3630c85171f291af630b868d8bc63d7a343c5e30bce27b233cc61d0c3227fa33ac8210ce739244f6466f8922124c512466d8c2e1864536466b8c323d7a334c4170da11966250901683db17ac7db40398aba00e2061c373102902ee06186d880ab015405d41d583aa07b232bc4bf200d193e0dd850a8c9b09947ed464b897a3e0a195c5db06550ade2fc82b68c870bfc38f45758bb639b2079c19301e500f601e90188a4709a4731441b8836148c048447b87ee0fd422b835708f5148e0098015047602c41fa44b382c612e2234c4b70bae0bd220dc09d013e08ec01383f48813102461c821b1ae5102610a821718cd0fce39a8608878f0704286439382c6043a1c6c2930581092e3ff8ecc80f701f4040807b0fe61f443f48f630e321b5c377824b08160d9c1bb87d7071a1f74257844f08e90e363f987e91ec61c6436b808100f61f44125840b06ee1f5c1b387ba84970e342ad87f30fd23d8c38c86d70e361a7c3e887ab049609dc040807b00fe131c26284c1049e1f5c3f187dd0a46102421a85b907261f342b4855f0ff23a8c1c4439388ae01f4040807b1dde142423a8fa102ce10c41bd816d07ea327a1c6c7f30fd23d8c38a86fd0a2e1f44292836706ee1f5c1c684c10f761f721c6c7e90fe63d8c3888f64849701ec03f87ab0fe61fa47b1871b0d3e092c0f4878c86d70c4c81043698ac207a47d842ed84c6084a163c56103d208ac7d882a98e021a4a12acf9106fd080e2ea85548403175c162404180823b8a0ecc431033218b427641d38bf21174271848483a33804706857b1b9d07361bb8fd28353180424182c4834f0ddc1ba893481e703cc2594183938e0ddc4da410f88ae12da086c5d90e8a03ee28f802881c7178c763862481c3076c74940b99aa6086c08640b781ce0aa40c140938bfa153a01cc5e50a2a403c3044001800200e41d18093016e0eac1db805b0f3a16c468940b7800200e41d1879d0d19024e1d1803900021e7402d86cd07560ec46884067897e114423540538c4a3954305402d81ea3e42002cfc70a09000600080f500b6016403380b70072014c1d883b5005a001400080930b6637ba049c05d1b7e048c814402d80ce0004029812300720eac01683b501c203d402e805b00b2013c049814b0ebe0f0405c8f9109b2133c3b987870eee177c2288617097e11ac36e86e7095212ac20a835302fe3b7c33886790cfa18ec36583930bd2146c0e986411a6a0a3c07140b9874600e41da83ab0f3a38a2049c09300cf0e8c0558099089a0004029803907620eac1da80f50746389c05580a700be016c00d800d090e0e047d087a109d9014e01c8053074e0eb402c8067105a320a05bc1bb0295019e0008053007202dc09280f50746016c02c814b0f3a0ecc1d380f500ba016420d8f9718961dcc24b87850ae21dfc29885ab1911014e000803901ea0e8c02d8059017203ec0a58053081e0e3420a8c930efe324467280670ee632141b8877080a702e402c800101ea016c07d814b0ebe30a401c83a3021e014c64c83a90c85043e02c800101ea016c0a58c9303a214443bc405382f6017402c8c5101c216dc6358255018a014a07dc039016e016464983a519ed02fe37d86bc8173016401c80010746029c04c811f024230a44168c85074a324c05c8093039502e60e0902e811b) (ReplayFast.packedGroup 6 0x42a62c484c91aad346e2648d1aa14f069419d4b5796c62d5a852c4c9213717e48354f8988a20dc421b909b00ce0fac36f90831f11428e7e789dca14309841a4509f88a20fac84ec49121370dc421b846b080e1b543714bf987d6101c20584f5048a2fe42544f819f02019a748ce910c154266228871c9e3705c478d81749cbb114472e4b85a0de2e1482e50978dbe1b0430d85c50c32425c2354b858bf60c741498d3920423a5c24085d896af2d5c5aac4c5097a2d525abcb5709822e12595cb19098a2caa5dcc61917713fd62288ff4a12f2da41b88b3aa12b138c7ba50938c3618645c550918bce179454d508f972a127459948d9972a128446c4aaf955e12445434e779d9a39da846c5e514d1422e13e83348cdf19bc5128a590922290a337d08b0cde127450c508b943a125c51d5089952e125c54050638142418a3b7c0010edd11c62618470905b12fc416507da0fa41da843c085003e409a842c5e30bce179455d47e58fca1f8483b508394da132c526508187ee10ae214842b1c4141fe30d861914993d6e1f58f5aa0fb02a411d4e198bb6386283dc4c5097a28aa83cc085010e0bca7f8c0970142072c7f85077a0e600a483ac15f204d41ce14c829b005109b617982f1010e174413640cd82e205d406681caa0e3186c30c8bb684db0c3474d82f304da18c2837c293063a17ec7d482c8a0db0bbc74b85d8a0d70c3431950698e861b9c72e506786ae0fd282bc3eb0f4d3f762fe90569cc7127c7314fc18a32162c7e08fdc9193128424e8eb111913cfe1188f3ea0cb06f41a45063815a066474d47a7897a18643a186e70e5a1c5c265864b0f4e05542e385bf0b0a18a4808c23120212ee630b861b1771418607a819b02e1417e149831d05e14176149831d05dd416e2488f8d8c363e3282cc5f70219415e01482990219309e22a8c26a0ab178c2f38abe9eb73d6c6d75053820611f25d5cbab098212f45b84bab975613145b5505185b20d1a816c5eb2059412e2ff90458a3e176281aca2d0982291a09ac06502693ea607082ee9bcf145c6f3855d1f5140be2ed8a4914c6283452989e50996178c816c2ff0c5140a650a8a5b1cc622a27b0d0270ba215647b080e104de0bca813c2f505e209ac11d4b6d8bb63f3c55c45878b0e12f42628b6ca00f2aa425e8aa2975b176c7af458796e613045d643f9a00e0fe42c35019886e13f21fcc3f906ae0d8c23a5015a02a405e25e84c516c940565b784c1174d24b62b4892c9ecf176c7b3501185f20bca747ce8f0c15403e1498f1ca00f0e4c2c349178ad6245a7f7c45708ea3e847f6c3570ac701341c143f38ac60fcc6f34fe18bfa04327c5c1e9120d13e617f8c9f09f213c419b90390e3d327e17f8e49193e1cc42798e530e3d3a2e5e184c516f536be26586eb0eae192c422cebd02aa3e2a2c3c587108a29026a9c5990419338613e8e6e908b354c2c38f751d160f9c1fb83f9083e10ac422836506ae2fa46d78ce096b72e242608b5a99c328f451f8ce10abe28625c7cb8f09822d827eac2930bea1762670ca45147a28a451f8a191bce0dcc6704fc79472291451d8a3f0996390a7b2c29305ed324664884849dd33f544314d538b0e290c6a98a3d0b0e34e44ef900b147e3dd451c8a290c3213047074d538b0e354c51e475f9bce15743af4d538b0e29147ba87cb14723a2c1f383f914520d8c2608d5318ce28fa721cde71d923e4a715c7c310c52f6e1ba8dcb0f871f0c38345878b0e3dd45ed83f69a8f39fc4314833897e131c51545879eea161c1fb841f0a11161e7ba83f707f20d5c1b2842b083e3a2c1f3883317d2161c5b18daf1f99161e7ba83f906ca0fdc2158e8b10662fa4058802704760d5c20f83e71eca2d8c6d78e431dd2351c2c38e2b1441351e5158a471496351c50d4f6587f20d941fb842b1d162fa45b18357083e0f9c7e38daf8aee0f72419cf7507ce36bc5b18a5f10663a961bb8a329b5f0f9c7ba8daf1d493d8610685589b5f18645b18f651b5e28d40e689869b5f145c30c8b631fc236bc3ad81cd145936be7b08dae9fc325fc3ad897c9ecb3d945304ea587ce3a927edc37706ea2c8a7e6ca5f14ae28cc5328d4714453d8e1bb8e3c8e2b12441ba846a8b0f114430c85df0a32162c2f48de70b0e1c543aa870d1ec6189a774cfc71c863ba437f88631b960ddc50b4ee98dce1c447744e4394a628bc5248a1f14ba132c21b858b1c853f1e52d8a63146e29a46a38a269f6f107c1fb4f95897e131c5b64f559dbe28d277ec6fd0d75161e28c84510c32177c37487130cee3d5477e85869f27162c2f486249f1b114471e4f7d8cee3df25f2c3771f391d6e22885170bc618642ef8be509961bac37686ef0e1a1c5c3ad828b1eae3efc75e4f8383d239826d7ca471456124c1bb8dae9ecb29246128a529d4b3a944c44f6385f20a2c1774b63897e131c2618b629ec315ac4824efd84623bf279fc15505e53cde2498aa89dfb055414582f49dd3379c5258be514a93b8e1188f56859b0a4c7dc83070bea0b3407082c09dc3004c77e4edf898e18640e64ec78a3e3bf2752c619146e298c26381cc9d2714542f28ee89cdb17944f34e67892629526fcc5891bf1398e0d280049cb71afc34a4e4f9f56121271fc45d0ffd38f62ef8fec9c7711747c34e39981a284271bca6f0b16299a71ac5fd0732)))) (q (q (ReplayFast.packedGroup 6 0x17c62f885710c210d962ce8e9920ca02ca0c1c74d0dfd030e0c180c314a5060e0618a5706ca030c0c190351f69060e2f985dd16ae26644d78183171234e24cccb57147628b452381cd8c320732368c3990aa50e361498fa90719161e011907486cb058c2f990951eea11746a384e109ca3c54149829b06ca3ff44cc43659eea11740b185f31a8e0a6c14984e1212a139478a8ff3217202744cc8f7509c211740b185f3026f0d741fa848b002a3c6c048813702e50b360e590ce8187161c36882cd01862c245808be906c92c067fe82cd20662c021b2ca631492132c1b245878b0e030c5848bb90bba1b447fe85f3059a41ec5858a4d21061fd44c289e9114a17ac39686290e0a0be458a8a411e86183c1b3855b184f40244864b158e861b9c7fa849502aa1dd41798e9b03364282585c5170b0e030c5848bb90bba1b441668fb50e861b9c58584cb20ae39f42ad8d39145211447fa837502aa2c5481989da962b1b043aa85eb0e3e192417c8fe2961725f458581e912092c2e2ee8b0a8b0f030c58485dd14da26242c3891103d22c2e7e68d1496131b447fe85f3059a058c7ba845d09ca12ec6a3829b133304744cc43659ffa40cc1b28b018be611547a18477009a0e0c07f8355184e3cec2454af98ada01947719008933317cc1ae848a8c572ddc764862a8da3030c6e586d11492298c5178a5f09960fac7218ea314b9234e7de85808da3030c6e58bb90bba234c4cc8af91602415c81984bd1772288c7c486d0960328cc25e90331f6a12f42ee90af142e11447b44af9818629b446980c3097a372c51b90331f6a3f1a4ccc0c31b96234c25e85dd17722c2c26586c10dee2c0482b903315f2266421b8b0909fa3ac424f88bc960312f458090331f6a266457d4b0b897a2c548198fb513322c2a7f1c28b05e12e262ad860e91a7372c5268dcb018628245288a2b098a17cc2ee90331f6a234c7518f1f0c1e0b3c2ad90d517113ed62f985dd1e86183c1b38fb491a713142ee8bb911a60ddc69c8fcd8ab639f27dac55b1a713da624883751c7907361f581cc8e3b132c25e82ef05ea0be40aa86290b7e1c7279fc4cb0bbe1b0479f87551f793cfe26584bd0d821d0c3aa86e70e2218ac7fa858105f23cfa731cfb509fd03360b880cd015a062c74d4b778a2e16024e8cb1111c627445da8b7712d1372e06181630be63fcc7ba845d09ca138425d8d4706ba0fd4149829b002a0d5c85c8f1b1e860274084809102e604dc2454d479fc6409a69cc6191a8d31f634f870897d3130c25e8b8696ab130c5aa4bd983d221fa5ebc61b0c322ec25bbc4bd0c3d270e069817687231cb428b839088d307fc29a40c381860c348064365947a28bc50f8eb51491030e0618a5f018611a48198365212a405a1b2ca1f147a28341b2909514910d9651784370c3212941f5908106ca256e75888a086cb127c5ec8e6281870d9406144e786ce3d0a1b2c4bd098a425451540c388d240cc0618a2312b62934520816308ae0e4c25d84e707ce0d741fa8fcd06ca16545f4495b8bba186c50886d19466290421b8e6309eb3ac445240c388d240cc06184f520b61b441b986190bba1cac37e90da8e53058c80144f5a06611a406190951435030e30c85dd018613d4368843706e60fac39446d18c32177439586fd0da22264514905318fa1d4a368c6c10d72127c0d2877509923da436844f59a72286478f8eb105a5030e5018a05086e0fac0618ea3141d11a681984650bbe130c1bf84f508d22ddc5a3843706e212447c68bd7176111a627a84c30bbe18644ad8a1f09222924517843708d1256e2618a1f213e28ba27ac46506fe130c2ef84f521b2372c7ed8a230922437421b8bd70986177c4ad89c2a1bb42545b44dcb8986437430c85df0e561bf457a8dcaa1bb18642ef872b0dfa285c1bb90db95ea218a86cc4f520b52f5e3a984690b622f5a82dd09514112bd62ad875289eb130c27a8fdb20b6288a27ac4c321b2114430d84c30bbe1d2436b8a1706ee0fac7348f8d09ea101a4ccc4c313323f6c82d8af89333130c4cc84c315ea436624890d786ea3e3276fc375142d266684f83eb1dbe2662771c7070d9e0f32416c0d300f11b8e1f5837700ce20b437181550e2e3b8c17a4bdb89222f6a86ac6190bbe0ddc6a350d394be0ddc7c650d18bba3452830c01300464182867c17102e6011408450cd8c321d22865c60b1caa189a864c0af0899431e24c8a1ca18b16242648e20a06316248184e5b8bb61af230fc1a51cb6187a861c45f0bb1430637384aaa12f06943ba4fc796ae3e2452083eb1d463f1a7c4cf89212e288a7c4c4911f11425e1f585df08a21e9c84e8a26a0c3042478d4eb586e210dc2488eb500cd3b1678d804902e9234e59488d31a5b10dc731495b96d2425c59d86b90dee10dc27e84c90da20be4845895a97132e245828d2d1d8911b623690610ee942fe43b809b0316206243bc2f510ee0bc274bc245081534e6149831d20de417469c8eab1d2e1204671503b84fa40ea85ec4c5098628a285dcfbb069909b6186826c88d31b0437b8163000a13f40cd84c902e611a420d84b8a1730cbc74d4bd58c2e18645ea50b788520fd285ac6190d8142ce35e8a50a1633f3c4f350af9452415c52246c3948229b424986bc8c730e641f143798c721b0c1bc50ad8732024a855c4c90c65) (q (ReplayFast.packedGroup 6 0x1b0e69a88208ce71ccc39886e91ca62114255465d8676031c236865d14d9031e06386110c5619cc2f1897907d636bc39a8fad11d119ce19d846d1312197622a8bce818f184431580c70bc60c147ad89008ca311dc294c1671a8d0fb6256860a818f031c28b862b07da2f4c48881e90ad619421f6c0c70676184425e861b0c56177422a8bcf0ce5031e19d86110c5611b42f184cb060a0fb406388f887db370c5848902860b07a43a640c78996178c25e817912061e343c4875b0dc60fb4063860a82f3145c3f440c78e661cc439d87010dd2394c37d8e331fea3af427f84fd02f20c14063865c895b1cc439d8e530df63af427f82f90336414219dc611097a18ac2ee833b0942124c337852909ea12b2337c97b1d622212294c5170c560cec2508611097a186c2ee866f1d62115423a90cd06ce1b5c377872b11321bf45fc85288cdf18ac19d84930c2212f430d85dd018611b433785e30996433437786c10e3a1d540708f930c4a2af451f433b8c2212f430d862b0bba0cec7e789e9095a2f4c3468a6c895b18dc361433b8c2212f430d862b0bba1a345fd84551d62184425e861b0c561774256860117a6285481488a90e561b0421a81a50e6a1ae43a5833b0c1a0be413b855b20da16e2256c4bd0c36177433984551d6212f430d85870bba17e46718d4702aa366426484ad1f9e425c44844ad9d6212f444a89d90aea1ccc37484ad07d628126ccceb102b6047473d4b0982aa2c223eec5e30fb92fee308862b0bba11b425e86bc978312f430d85dd1f9d194632885268c232f04758870d0c5625f4526889d094224140f4856b0c212f4e3638f1d08aa1804843905d1f22078c08384750e8a41da5e0c62b0c6e1c342ee8a3916aa124c8594bb38942327a5b1cb63092634524e2c16317663dd238cd07b0c9722742508d148c57030c1668bd3094a11545e08bcf0c563ee46e1860103e2056c0f0823b016213b45fd864b099629ac4c3890f03d227146cc464b818629ba315c455179e29bc2658a6b13d617ac31581550e3208c417782f91d5a1d54374864a8e3329ac6e587190dde192e51a83eb0c9518ae53582f105ea351c17c82310bfa38dc3154bc197a6030c2ee8bc11cbe3a6e53590571469397e5c28a6e97832f4c25e80c30bba2f042658a13205a27aa5e0c2cd08aa3ac45e984bd0c36030c2ee8a1314de229c2fc81a50e960be45e04dcb94d6145c4e2858497a7030c3868a4e979f0c342fc8bc1a0da3d225d9c4e510ed2c0607082c887df0fbc1fe80390b212af62c489d58ae61b423f4c56b1f0511b6166863708da29142498a6d14a21b8c51b47d98bb619ce36087330ce51e9e19782730d9b09bc2a9446d8c6e29b41668637148a124c261816305ea08c42ed86190e561b3437083e7097612cc22784c908d91c9e2628b60859b18dc0618bd5059a2f4c5e08b99179e130c2ef87d90bae0a2c2ea829905262adc2f586c10eaa1fa45d984510f4e1c9c79f47e9956e17ac5e781631f0a12ec2648f930c4a2f2c2c4835d1ec11f6606182cd178218dc5e98b990bbe2f3c3868bb320ae2de2166c0c314b2030c16689868e1b058c8138163004e3dd422e846f89c20fd425d42cd960218dc16682930516175c0618a6f0986030c2ee8bd514d627ac28b85eb08de293c22884cb0e1a1bac4e284a888df030c535816309760f9c7aa42cd859a2c0426180c30bba18dc5ea846f14de1f645db84cb0d821d0c3aa86e71fea05546e182f1157a0be438f47d981861f647dc82310fd2293a3ecc0c314de030c4f58a4f1b9605543ec82f913aa0bba6e5c2f513ab08c43f4c7e9138b0fac51a446f82c60bd48139061037205cc20d8f12859b030c2ee8637059a11bc4eb89d5138a415c4d8446f818629ac0618b0109860b342374b1587320f72237cb15149d0b36237813782c618dc2eb85d105260a6c7c284bb1fe6138427290b9013a04dc166446f82c6409c00982f105f2030c2ee863717aa2c04261872b0dc229bc7ba8f1b099203d451a83770c5216fc23747d98986132c7fa8ef30e3d18de3ec8a531b961f6451e909514be2f5c24984c30bb61b043a187330e22397c18e85fb20be41bc82e838d02aa0ac41188f5f0c1a16f42df85e50ab6160431b8589175e3d4c24185529cbf176c26184931c1f3f3c4f24dcb8fb226660618a608fb31f644bf87d914ae42543ec89988c6f43343a186ef0e2212ac31b85809713030c52c47d98fb22e246e58493098642542fc85dd20fe1d243778e0f1cbe417c0aa90ab2131397e24984c30bba1b043998db9195642c2707c5dd20fe1b043998db91956292a6e5c7d91712124c2619095063a345424985dd0c36130c7c68377214534562ee907f1f9e27825c4c0c3130e030c84a87d9149e29ac2618b15839a28d2328c7050ca12c2e5f2873296133d7484c47d9a12a17e40618b010fb209b4186906b010a056c31884e90faa0d923ecc7d916aa424c2ee8b0920ba08c43a18711204216245bb8a409613277c7078cab147d1f6684982f906420c7c18e8b57140e1f644ef49198ad624623ecc5dd0d821ccc2f38e0f1f9e1824737855b04ee1f643ea8a3f0cde402c2ca85b909d23aca308c6110c1918de26485890c6d2c060618a42948f09b4186906b02b618c4274836492bf15742b5895e935f241c7c5874d8ad6181c308ce5f109d) (ReplayFast.packedGroup 6 0x9b606381370c6e0b3414981a31eea13242f1860b0bae058c25d87310e76394c37d826d1d590bae2f185db0c32182c61287330e621c4c33b8e530afa15e446942cd818e1c3480b82cd019a1c348438137018e0bac1838fb917a611547588f1d03c608ec13082f319d211d41bd837d20f90bce1798a630bc6132c305873b0df613fc0cd834885e7176c35e8bb485d70b3409b80c71d620bac25088a085d7031c09b80cd059a11545e7810d821a178c2ed866a859b031c1798637019a04dc06382eb060e18041c682cb059a176c53185e30cd50bae3868637026e176c30c80c703460bac249849d170e2cb426586c10e5a1d0c3d587550e2e1b9c2ad8fc11aae1c745cb858901c21b42175ca490996178c51e8451033d068e5cd8493021b18645b640cd826e031c0d1810d052603341758eb1205e12f48038b0d176a2ecc46d42eb97d240ba086c0c705d60cec08690168677031c179c70d17d10bae0d18137018e0bac0868eb10bb6186417984a111b6238c82b88ce85e7176c34685db13a10bae0d18137018e1c3481786010bb61864175849309422e6c5c388d5219a178c26581170dde18a438e82f916010bae2ed868d14c50b3624984a111a9068e0639095202e068c31b80c7026e3ac47f8829305360a642e885d70c32176c3f08e0e834718dc5e990950c6e04dc2ed8619018e279480a8fcf0942256a09bc999018f04dc52b81a3018e175c1758477020e040c23a82cd026e0a6444f87e509460dec50e42eb85d60b3409b897f09fa296a175c0c7026e4254166829313c6179c30c85dd206a3d7a166c0c3026e29620d1c2cd026e031c149897f13c6179c3334137818e0a6c14c85d7018604dc0d182eb08ee11d4081810705e62324250837b0f021e0c83942f390fa21ec4738029093e0dec5a742eb826e17740618a6b05d629b433682f3149a12f434642f3818e04dc3f881a30532175c0b18f850976138423d810719fd0bae09b80c7018629ac14989e90bba425483f8a4d097a3f3a0d1c137059a068c2498a4084db13fc17c819b05e6106c0b941a3818e04dc52084c3059a18dc1498d3514662c2c33a413785d6031c14d82990ba2175c19d8eb1026e12843b487e0826f031c14982eb026e192c19d826d20f60a6c06183ed12fa26244b884cb03450fb6136833b1d62192c09b82eb018e0a4c14d82990bae030c3ad874d0bc60fb20d1ceb108da12b475884650cea15d42b48769034511b6236889c8eb73ac428b874d09961f6c4f087df113a15d43998a2b0e0220a450d84770fb211d2136c33b1d62192c09b82eb018e0a4c14d82990ba2175c061830d04da41ac04284c90fc241ec82886190bba1e5219dc2eb0c6e1d6c249833b12f51d6e31b864b05d6031c149828b0ebe25f44c4897b0eb60fac4bc475f8a2e18642ee874d0bc60c14482890308a219dc7cf474d93da179c0bc89108c97031c14c85d10bae058c7ba84bb09c2192c23d8107208e33fa38cce9906991bd626184c51511192e0b180c70bae12ec1f38f750992425417582930dea26244bd89710c96302237ad09505d61bd4249833b948a178c19d46f5818e425417582930dea27b42f1830511f11bd6063829b05260bac0b190951eea13242eb84bb07ce04dc85e86f5037205c408081730ba217742f3817912221d7c3b885690e3242ea325c7330e621c4c729864b1ead1c660dc8171027623fc732890a8deb433c7d986f70df21bd438987351ca63d5c67b864ba0223af209bc2eb018e033409b8eb11fe23ac4149829b053217442eb87e10e32192c25e874c8c97282452889e1193e192a38cc2930f121c623f0ceb1093a1284823847708ea225c3ecc10706f600a23c4c4bd1d62186414985dd1782276444881a51ebe1dd42f284c92016279a38cceb10e3104de06380cd16aa18dc1758293026e1d342498a45140e34644ef474d8c32177434686190fb104de5b18a38819b033409b46d388a23df2175c0c701861d34527829313d61fdc3fd86d3059a145c3c48a6f099617ac51a83eb1c86299c41385891f220a4c14d82990baa17440838029073a3d842a782eb02ce1e362d983488f13031c06187f70ff61744523474d859a031c14c85d701860e4c0b184bb09c211ec08387f719fd1b4e06382cd019a3ac430c85d10bba030c50988a7149e069425e8e9b0e9629bc17c8a350c620fac68b40cd9d623fc4149839302c6425427280cd2172041c04e81cb012205ca361c619098241a2339c5fd0bb203ee28e80fa821b0e4c271845702c6351c30089c4818f031c0868a568cdf058c17844fd8bc626ba086c0c712fe13f408685e30ccf05e4483462b9dca153a086c4fd018e161c843862b0fc2296c2fc84551f2211d40838367021a00e452a465d8bce05e2315c0c70c6e296a308c56b12c513f60638b8888db12b42ba419f8ce6182a063c62b018e1284249819f08a722941f7ceb11481067e308819f0c56178c06384a1092619bc24e8587210e068c758833b82f2240a0d1c89b112e1d9c22a8f9108ea041c44c836706f60fac6f38fdd1145067e31580c709420cec23684551d622f3c45440c78c2212f431580c70cba132c0cf88a51d6234d4520882108a219ca0cfc4cb0bc61fbc3f984bd0d861cc439d87350ce6394c37d8daf08a63af431284ff09fa103412f81a3033e199c36986b507dd))) (q (q (ReplayFast.packedGroup 6 0xcc0618305033e180c7c884551d62041c0d7847505ae3bbc69e851106ce0e0c7db85b50b620f6434d803906aa37fc6f18e0718ee32e46fd80c50ad600aa1c9c0c31f2211543008107072611d22bcc51710510c6600087ae833f00cc18c85d70ba20a6414984770206041c30981f705ae36143fb819f19fe37fc2bc8a6b07d6293a2bcc16309750c6601980c31f2211540838475063218041c9cd470e8a059c80943198066030c7c8810708aa11d418c8eb10b0e421c0f181af05ae3bbc288883b0b4e3f847048e3714d50c6681985f30e8d0c16061845702c6409c0138304835f06bc0b38876860b0e4c43884ba85eb0b7416242cd8a12169c317425f9ace365c2bd8d9e8477142428884dd1ed5078e06182b70065067e0f189b082d3145c2bf40e3888a0f8a019c16900660a4c11d403382d2073417a8bb9059a030c01990551482293418283c70992067c1458a6d1a6a114425f85dd0c0e038c39987310dd23e7433b8e5309520ddc1b785151d7a097c3344305888a3f6c7c0419fa0aa293425f8451033e29b217ac5790185073606181c1039a174427e42cd8a2e18640618169038200cc2ee82f50516174414984fd0af20b3418289890bc61b4c31b4305860a114428b86190bba196c22884bf0a2e18642ee89ed063228da166c5d1038213f4166897a8cb7178c7be46379dde182c4d187330e0238ca182ca510bc6196a11dc587018607047dc830706920d1c1428287059608ec0098109012205da166ca450bc60c1448141cd81861f1c0e082cd061a0bbc1a482850b6a08ec1e380191d5105a60e68637052600cc0b48a4d0c36199c52041cd8d7a18dc149828b006605a40e645cb897e131c54541cd8c32145c2ee883321460ddc0e6897d12e211442f385ca839b073468a43198bce35b20b4c0c30bae05a418c46bd8c6e0a4c2eb803301861af436a831914711b560b48a388d7b192c30c85dd1f9e277a31bc2f514821c3431b868d897e131c5b44637949a434c51942f5806618dc30c85dd01860bd425f86e31f1a1cac1b383750e6a36e450b866b14610bd601982f50c6e1c3430c8a510bc617744198f5e8ceb06ec777466b888a15cc58a463785ea1c340198a390bba291451484c10d790bd60199095170a0bd431b8a4d0c36199e25f85dd1f9e27a231bcb85059a425484385dd0c3218dc25f86e3214518de06186670f6a18da333c667100e18da333c5e70cb705e448242f594822e1484a8a3905ea192e2608a2885eb00cc84a8a39212617747e790cd0e561cb454486ef0e6a1c5c1f58db91eae2a6c118900b1a360bd231bc4d90bf2031a2bec31d1e7911b62ff855088370bfc19a42f386ce00e2019c0c300660a2c2e88293083611b40e084fd148615e4179857c84db0ddc136457d97aa177451a8a6b13d6293c53783770a2e11442f585ca8af307040b188190896144227ec30d069216a4318446d895a0c64179846d148512b606184ab8e82169c1b0447b89b2402a236ca3514d6261c0e68a4e887b06ec7fb441b8526030c78f841b03760704169441b8ba2183c20bc5b10a210c66149829b0bae030c0b18f8509761354268808921720fd404e8015103236f478d416989a63e12019c5dd018600cc04782f302d241c418c8b81176e0ddc7d38066880f02cc18483488633030c019808f05e605a4061808f20e2101c2228318880f030c0478a4f0dc6435c59243198bba0d8420d8a4f0dc626c436087430e563e343aa87110dfa0d9c7e08b7d07320f742ad884f03c707a44a541698066030c04782f3210e26f45d08b5f02d210d40478b8d07d618642ee872d0daa11142038373166105a65af8ba1011e0bcc74e808f171a0fac28b86190bba05a459883730e5a1de438286d51d2e3f4a0b4c08f171a0fac28b88550bba0d845d28d110ef216242c582311dde2e741778509037e06bc2b983990aa6135c059820b0f4d023e2678f748067030c27785f30c1e40cc2ad85b30b4a16c41bf87410a2214240e084d7099e078c1fb816702d20c642368fdb1c5a37a465d8cdf1c4e388c20b80c900660ffc047865b087911b65dc8b5d165e2e2c4dd895109820dcc0f48e808633030c2f9860f0b6214442d287410382078c0b481550a12133c26b83f7099240cc1bf85b30ab60c640f8846d097e114437184ab1c561bac1ba81a70dfa32744cf446d819a32ec713846d1c460ffc4d64319818617cc30785b10a2216943a081c103c605a428484d7206606fc0dd8079035e16cc78f90870dba02cc0f882d306320bbc070897b06fe11b47f381e91aee30f410d8d5888db3a346c7441b97761b8c5c143ed8bea3a7a0f1c2f1204e0bd485f81e31faa3944830438d82b6418a19dd0c10e85094663e8250863f40e431342f385e612fc2608b5e85e72e342638b6a85d7132428642cd8642056c178426d86ea2c920d1c3730ada4022066c377019904de18f859d0c61043626e8634819b0dd458d40c79ee218ba061c0c714a6031c52f80c3098a031c51740c3859a17442eb8137018e068c75880c3094233a47c88475208e1df4083837b20e5030e1668293026e031c0868137059a0a4c0d18eb1019a17442ed861901860c3483584c90f2a41420d1c2cd05260a2c09b85db018e18dc0d1826d05d6124c5c3905716b10bae5248a3d09961144175426d826e031c13684931479) (ReplayFast.packedGroup 6 0x179c2b287e70c8e3bd23b2c371098e15a43b247e783fe1f9a2abcacf0aae3102567cacf0436085c6bc4acf9ab608846d541d783ae3a9a563c4550c02045c2454ac588aa3e1a0c1c4bf08a2145c1bb852507d6060a560cf91009a11d255ec303051a0b9253dcb13158a0c0c53d4aaf955e361c6f282151b652abe55782230432368a557cd6b043a353254fc3730a490b8681c82e09517142406d850a950f07a4530497193ca07a44b84127a07e04cc0938d0894ff0ed46b842b38426083c15981dc94fb00841c14a778a2216d41a6423983c208e220fc1e11d290d2e20f906685cf0a3417342b185760ac41a54407804e00942034269832e39c20edc1db04d20832523c03f0211272e5de8b9709262f2a06ec0dd07aa01d21abc357216d09c626984b6818309c41094069822e0542003c0c1000e01a24dec5950a9d26d622285088aab14741ce85548c4b17942c586249117175c2e88488911326d444584931111223e4de89cb092a223a4dac4a1093626d2515c0db0b7106c60d8831106951d66387875890df1184245486d89c63d2a1c8c5dd07211b160c58ed0882b0774108438f81ae01640cc86c486a710541a9838e90d70c4c16c48699b620a846fa486785f242aa426c6fb099213fa41ac835059120fe26286c0906b0be43ee477b80721dea3f3c28d05451f1602f805d00b6343c67d85311a1919be2f987f70cde17e42fe80ab014e1fb47e584ed0f760d9c01c87e68cdf17e430085f3061202ac0538fcb099213b43e087f70ffa1f5424985d10fba0be4181866f0f89207e26184931d1d2026262883e8f6f17e402f805b08ba138c247479b80ba016c2ea85cd05890c263cd830910da000481988348613202443485e50612302c380880910d2219c1b487b6901320242b588669013017c02e8001106a15cc2a98e150b1221bc4358ef506561ccc17c8713109a2024677881f0bfa017402f85530b1215542ea886705de08c45bb484d80be017402d85ff0e9a175416446658c2e2132040c0810cc927462ee86c0938b17747f5480d901a3fda4ddc4c10e5526c601f80728b4317dc2d086308c6b16bc31a4381809a0e02407c0db1dcd203626c85f9101e203431786331e8209cc0c580b301b614224d7cf6d0c11268e2cd8f6e89bb13747a0426784ce3f5a4ccc317062a02ca0e4c1c90691258e66c8c77024634223a8c75110412586021807692b70124026816e8753075464283a919311bae14b86ea855f0abc2ec4953822e3e1c43dc5d71f31210e43d8afd098e2c12414c4bf098e210a0dbc09b036e20a24a8c4bf1f192506300848a8a9315242ec4923838205da48ac4c90a15239e08d82c891a7066419648c99656130c2638b1c8e9b17fc2aa465b8e9a196a3f4cd8b0fd2367a459c5230aa2166411c4187830e395a3afc75f162d22c630090c2912b08cc124487d899e3dca325c8330c9628e243dc4bf09822bea438c1031f41215e120833490ab133c285484d8c3a1864578484585fa422a3f2c7e51c2120ee6e288571abd1af635e8b95098e2dca414ce5702e51e0e0448782904f209c6e38cb3048a35da413c8270482091c6564827994e090c6b347e98c4636723f2ce290c4638b23f0c2970fbd0986130823c8fbf1174788479d81621e723ecc23305c91ed604d90c88f5f378465b82471af91e9e13e822e8e3b1c74799479d813e0a223cac18f01de04723c4c1911cad1e0e1ab80288e4f1c9c567849715b51c9e2498726825b04b46648bfd024e33123c0c8b3092622c2096c121181e04b467541218242048c614470d8e1a261a3a6d089093a1d323bed0411f9510b621683a08ebf2bcc17d8ac088df0bf419b43a987523232231cf45204616e20b0c46302c211bc25a84b707ea0584741475b82ba12da3a6ca7f1502124c54347479282254c2488960886f25044b0843712950e4e2ff82970bb106061c981808dc7131469646538dc6194c48a440d881a30c48158d4c8e4f127456547238332121a38ec09d01360cb2386ca01046629aa375c60110990a5e14a8296860b017405483048c6f012434d440d8c6e103214bc29700511ba6211844c8b47168c2dc46e385fe0c0c49146dd80021e5a36dc271041d1b562f190ca80a7178c02946d38b7e11aa0c0cac7060629f205dce031bfe36c46fa8dfb18ee3824690825d0a62060405d46bd89861c9a31bc221042a311a22cc459005203fc23b45878c6e161c8474683822e3e1c243845f074119de0ec84ed032e1c8a334c1130295199e08b82be8cb72abc54f463796a62e942488bc68b0f125c2498b4288770bf4172440d9b4640ac62f4407853a1d121ffc04d02110e4e17f82fd14ed0cee08d8f9a8617027c05781ca835706dc0d543098f3615944344299886e0a62182c05b014e0cb415f42df892e291214dc6091dea423214cc3710922389a0cfc3090615055e7ca8b8e817b114425f833a806717f42a8402b806600ac06187c70382115477785110a1611d4221844b0b6a0e343ce8406805700cc01585d70ba20a6c149847708ea040c08383050066067c01580c30bae11d423b81030c060a4c16b8299020e0a6c16f83a306f63a0c1fa8dff088a3bbc701816702da3b342068d21197234240ab80bd07fe1a0c36d843a860b0e0c1aa81e389163cec242402b80660e4c01541af87c634cc76a402b83c6)) (q (ReplayFast.packedGroup 6 0x299460f8a6b2066297c4868c1d184622941638ebb142206944c28c2586d23bf434a42c7944601944f481ff058e2612611cffd1c8238e260eca6d1816299452f890d1d5a30743aa4c1f8ab6307c52f4c21892612842294c1f921a29945368ef50e66307638083691309302e2ad80bd14ae15cc2b88a2314d61274410873b0df62f845194be59ffa2292589c5fd073232423f9c4c717c91fbe1cc85fd08aa12123d5c5db0f55193e28a8468882f392c508418b884a09ca077ce210ea616ac28440bd817a03bc3f887f51516142c79e818b162503be07788a5017a193a11bcc0b08e903be33680ef017a0fe420b8a23046e297c53587ef1482126401547ef9466105c51180bd1eee3a8c5268a6509821d92077c9ff01de284405e8b2a859b15c452f876514c903be16680ee8ecb17742af85151cfe2a7a077ca65082e288c0778a650cda28cc20b8a23017a297c2ee8515153e1c1439684c1098e29345208fef1eed0b362968417059a29b417e8a230fde1fcc2f184a30fba1b54305841d14be1cf42b486bf1c963c040d0819d04ae353a166cea314d508de20b8a23017a297c519898506e615a416682370e661c0461342cd817a17e41664417888a02f428442f19b42295a11bca6d0bc615a430384a30a1606ec45240ef8ace243205ec0bd09b229b452f8a33099e3bbc26d8a2301de29ac288844b103208dc52084970ec908de52f8eb11f22229407484a30056395a077c4171cf902f626c8a6d0cda297c2ee8a330992066c2678a4d0982070450886c10eaa190c4f4874b0c021fc43fa82f905fa27fc14982ef05e203840aa82c9017a03bc11b8a4084b3096471843d58bfa122a06ec3d50842035c02c826301ba2e941b1800f0bfa19347a8887b0911303e2ee85df165908de3008455201e2b0423a81e1046d302e2848e770a15302614e835e84cf122c07381e28277099c31940b788aa3e4423a804d070600941ad8355090a122c0cb813b023a02dc78e4bfd8bce26562ed8efa8e07138c71d46db86062652355c70308d1199e33386ab0db513ce17e8e5b1efe1f7439e84f317f9301e2508f7e97fb1afc2374bfb9d320d225fcce7d05a92f862629018868f266427589a284cf0d1c1a282670c61069e0d38be1128d2fde045824310752fd61378f3497d3285c5f1c37714312f867f381a706e224f25eec04d1e61069e0d38fe6848f091c1218d4897a71b4c3054bcf85963bda5e5cf230c652f1e09d8f0309d604721fec3fd0e6d01160b9804502e11ace39585c30a4903b60768c8e85cb160435982e48eb7132c73144d589aa1d6a5e0c4931ecd2ed65da8bc11842085c6984bc18442085460f4bb59a4e307410d8d2484a309442934ba9833232aa552ca49120a25f41b48a4a8227044c1498bf691bb170c730486191ba21843a049638a3a0e742a7486190c223762f18a5090c316542f28ba90bca179c55284d91e7a0c9442f88610bc2031a46bc8dd11ad1d7e5da8cb519520904657462392c6188c6618131180d188e095812517e90eee64b8c9b0c4631fa12ccb070776323203fc25900fd049e093875e977708cc55e4bb985fe422a48dcaa90ad6246a308c611178502f630d85df017917362ea85cd05811df6337877c84e709cc7ec4bb780b211625dacbb51b9209146bc4bb5848e090c6b440158d3600546a24bb382960b4a5d2c0751f8608925d0c5470a9a1762391c1111d0a0d4a2a4c5450a910bde07082f6832b065439140d981b23c3a5cec35f07412e461eb85411f860e82214c05901aa02ca1b1cee100e90516214836280ff01fc0a24b07960e32141d88e26960f0e941d58c92926f186449b4add893612845c84ac3960e0bf456e4a7b95722c4417d8ae894f329ec53c8303158529ee17f82fd14e529d653d82ff05fa29d23afcd3d184604ac673418183021d7a447c12b026204cc65e48899112223a570c2971f3124ee08d8601091124de30d861d15c1155e06281ce844b00541d0421f926e124c49d4219844a087c10c8c30844b35341128c46844706cc285421d8aae088c5c1821d0aae088c5c18c2e9363035c4d842238aae088c11282191889087610e8c2a817f069405f84fe972b010c03a4b8981aa01e24dec4551a0d212e2e985cf13791e3e5c487eb0ad61e3a40ec61b0c3a2072420c4a11cb520a6414884b098221025c9c2dd05850b861708642971f08cc1c84b8d8bba34425bec23316f9048e0918cd697133f343fd4b858246334a5c1c21f044e08946a54b818526421a5b9cb7317022f741208be29703090c1228c2e864f028c05081ef064d080e2e8820296fb162c6eb4085810e021418e8f6496e72f84616824718ad0a76013802505392db62fb904496d7138c76e431f85fa0c7c2374b6986ee218a5accb5914852d8e186831303dd2d661bb8a3496ab241c52981e912fd2d4e0f4897a9687058c6e14b2b8382142a58bc5151ff52c4e4d18740935f179c4d74b0d89d23d0239fcb3f0e7e2cb246bcb930942235a46ec49309362372585c599101d07160e2851096130e7c24344698bda11a2258c61d1cdd0fee137901e86c70d8c25883fa960b3e7438d4afd8bb215640ee8afc960330ec1da8d928d13004c3444afd84de0ad41064afb84de0aac80f4af18b2a17dc2b983990a9d1bae375802884cf10c413344eb8bf213ac31946478606) (ReplayFast.packedGroup 6 0x31bc1508c46860b0c143e043d78bae22ca182c79b201e0c12177c11f00b6016417741098212188a100c05f00ba016c1008f9a86c7016c35b8d0505fe20aa1a3c05b00b20542177d03d0c4508a602e805b045208043cd8fd51cf20c12114c7c90152029c30a82291cf20cbc1778571068e0bfc65043478002017441c8dad0f2d0bbe40082298aee1852004cc63001231aa0edc5731c29070e1108c5082d3070c1a6414f80b2016c0a7413d8ac208a2089c0d3172a11f207ece1b1c2e15ec6ea40dd864a13aa06bc34713323d22051c86301131e8c0b4404188c6044c06b8041007e01d2020c4630226035c1cf854d0a9603f41eb804106c604f406e81db003e003c04180a30111076e2318363073e044c3d980d700b2076c106c20b1fb2254a0edc4630226035c03a801306c604f43d9888b0a9a12242308a6d03b60834056826f05de395c76c47b38226035c33cc5070dd10d8e231811301ae0d8c241850b1e550d8e231814c84c72efc1198ae282270e7c2a583d700b216e406a826306c601d408b800f007e044c7eb814c822715342a583d70b720d8c02c80d5073e098c03a800f0166044c01f900b022e254c33c814c8113016409e8e871f2e225404380890f1e1d7c3de87b90f621ecc1ba8a9e912b00a40598461031a1222330c69f1129118e01e8149028e05da1e9c97b12ee12444bf40fd80860f4c1aa80fd00ee051c33040fd87a60d541eb8b9106c603f42314ba58482328a07ecba507a62e441b1804307ae010402c8355070a15342a584550cc203f40ee80290f06021c041878f0ebe07443de4ba587a625825c8c04307a601d41aa83d30086016404b809f052e0e8410485470dd5164e20982570b252e0e300848b0d16175c375c8b10dd52c366b0845f18352c1e288818d0a112bce30b861d15e5048e0918c6e87af0f5c5c88541004e2e9404e820e960b39ec0194acf9c9239546434a9f9c5e37742bd8e2494fb2a1c4944a7b83d2262253cc043070d29b622e84888ecb185c3b242af852e0aba128c27d03d209422eac5d10baa1542535c55f0a2a2a7a532c4c91cd112565328495218e28ea532c897113e124444d4495893e125450c4a5f8bba34e209ac49f0269295e22a8f91158e04141aa8474949b176c2b48d389483003c53e4a338bca15943044a2385fa26c2508c6f70d72069475b886709fd27fe26d893a93d304a45f549b1866e3bfc77a492d925a15ac2b78af6925b24b4497418b8c660d840c58ff6922b066c48a486190c23e424c2ced507c1258e57282c7161d243633790469167174424548a585fa1f7243eca7914f5218643e84cf198d13a62748fc8904317542e885d703c222ca082c0fd020a00a20c5c0db03150b1e0d282c68ff3039c5e3471589861c523cccb83159d058601181608ea313bc43047298bfa258a1b1c0d506c51b160418f048cf3099436245558bfa15520d8c2cb036119de2fc8b0c831f11545604165831e05922e7c4310ced13d62618bda82c300440b044b389863ad2090c12502410a5614a904a88a715a468143b9828e26c2100c5cf0401096612c8b07076a0eb41d38c8284b3096422983bf0772322a229ce1d078a320212cc2591c3d109e08380ff01f5105e137821287fb402c5fa8caa87df13141bb849316090b362ed849305990bc62ae8b4a859b11443a489510dde0ff425440bd859a29ac69a80bc858f11bc77f8c06817b0b3453580bd14ae109c5208493058e0be41f782f1082d109e16382f9059a29ac05e8a5705e22844758865911490b1e1638a6d0bf20b3453585db017a295c655863314ca138c2f2907f149a12f477d42c7859a29ac05e8a5705e2284431082c708a6109c2658a4d08ba12cc17e8f8513fd12ce1788a11059a29ac310845307de392a229c2cd14d60b1c1f782f1142202f452b8493094229044528ac513d230344d74427859a29ac31082c707de02f452b82f1142220843a8873b05fa1bec4ff84ff0f320fe425e8a410e5229321f7ca5f059a29ac21380bd14ae12cc5208a5f07de0b345358ea50986114a259c2f1142202f452b81a509e90fbe1788a11017a295c0d288a5059a0fbc53544538ff21832166c2cd2066288a166ce7d08a628cc3fa8a41096602f452b84c5059912ce1b880bd14ae13142e2907f0cf2427423583e70dbe1bdc5f084c909651fd62f987e7a0661dc605b8f1e8d531aa41514453817a295c8198a23093e124422943798a2a146c1bc45ed8bda1f9a178cc1d017a2614061867905e229ac4868a5f2066288c2b681e91d020d9c1ba8f4314810bc605e8be5018619e460e85db05e2288c52f89d10ad21ccc3b88f671d7e29b42f38a6513d21fc62ca836a85e32f943f88a41017a030c33c8c1d146602f42ed82f10e6a1b845e9837714bd1fc605e8a570bb6030c33c87f10fea115475884751f222294519837b06fa03fc52f82f108b21cd42ba8db913d2299410483990ae603ec3a64be5817a295c5f28a23206630845354be5817a295c24e849f17ca29aa116c56503fe08b2163c4c914da178c60f88a5058e39f45358c23181602f452b83ef89260fba611c0bd14ae130c1f74c0b9846284405e8a6d0fba0bf46054c23983e22943368ffd175a29aa60fc2c7183a19b405e8a571cfa29ac2508bac983b02f452b84c51465302e06189fe858f02f452b8a6d1816))))) (q (q (q (ReplayFast.packedGroup 6 0x6e30e861915a500660c38176801b08242364001801a00046d3400d8f161d8400680e31219005e6278c3b042a31a2006c0e30612006c04c819b001a005c00c86c7061a426c40188110992207c2f28cab1015006600d819b061202ac053804f099213b40b18dc31006204400c8812809f066c1848f7500b2200c4088813100e178c265881e802f005c006801b013206e40cd80e30612013c3c287730f0e179c852881e809f005c00680990336038c184801b0fee179c2ba84a10e761bec027881f0992426c3fe404f803621641868110802f1fdc07183090132066c00d81b9001a005c2ba84a10e761bec02d85eb03360c24264881f009d016e07183090132066c00d81b9001a005c25085750e761bec7d28f750fb5005e2f587850ee6207c26484cb1eea1dda006c01b013206e40cd80e3061200343fb80170ee61e1c1e080198bc6207a00bc7f7001a02640cd80e30612128400c8859180e1cec37d8017009f202427f401780320264006885900c6005c401401981c60c243fb800d0132066c02f805b009e1ff42f1881f0992132c0318019100d016600d805f00ba016c02c40638036017c02e805b0992016610086011f360cfc046404f81c60c2426187f70942176c00680990336179c724881f0e661ce4398873b0dbe1a5c35386fb0a0a104400b882b0c3a0a340728059009e018a02cc10b030a3fe2027c763086a0e8c02f8059009e114432b80670c8203dc07c836707be0c141a8851b06f210e476940638ec61044264805f00b6013c43284cd08ba1bc424780950bfa018c064822d10f1005e07183090992017c02d84cb002e0c0c40d801988ba19bc247401781c60c2426584c90152029c006829f06621fdc250809900be017402c86d50b12005c40d8f730796059c62a882303fe1f145c28c48802f038c18487f70942132c72487310d4e132405480a7001a0a7c19885e70132016414682a5002e048c0b383cb1ee6042200bc099053e3ffc00d400d8fee006c04c81b90336038c00c833f024a0c2424984c3014e017c02c8017001a17e43db86331cae132440f84ff0b7e1bdc37c8f7b0dbe1cd407a846b0c1a05d41b3855b0d360f7a092c5db06121dcc40b84a10c3a1edc08888490df612f43a441118bf21edc319884909923e8a00cc01b0372066c184902502221dcc40184a11c921cec37d85f90f6e212425e84ff099218cc1a0801882230c2424984c30036066c02e80590cde3ca4206821906821834319884d0e75026600d80e30efa19bc27e80e30efa029c04c80170f6e395c40c410980be0174323830310be17f472c40e5851a07f418082a281c7006c03ec1c11ddd006602e8059001a00640fb840c806b33445f982171999006e794801b029e04240548059006a30f40ed807d18d500d601a814f021202a410d831900fb3f7c0e5403580360d1c0a780a900ba33546ac8ea103b636a200dc347029e02a40e58f291d42006c18c821b0442410a00dc0a90396053c7948ea100ba016c02c801b180a300c10a8c00803702a40e5814f1e521854750816d02ce04941a387c900be017402c804f003631146268c1517be410c140827b00fa05fc01a86550d22103c231850710a5006e05480e30396053c79486151d42059c084805903e6085460b801b053e0a847908c60803703940bf805900be31940a7800102221c8c33884090cfa0564252801a83e702a407181cb029e3ca430a8ea10212059c09281f30a9a1f2402f8059186e30bc609828104f601f40bf80e50aee0b6c14f863d0832103c61f8507187518561a3814f0152016c02c8cc10c463a8430a8215209d188e098812b042e32fa30ac05b00b241320e5c1251dde07ca092c54d068e053c07187c9014e026402e80590612072c0d28623024a18542d98bb48c471f241a38309034a029c07180990396053c02d8059185204b466a8615042e34ba18cc347029e017418c812b1aee085c6d4431980ba016c678821719f107ce0a787c9063209f404c80a905120d1c000805b00b2003400c81f3106e07a46178cf1025635da2a6c019001a053c02e8059013202a4144854c8c2b038c08480170096412416e4347829e02a404c805d00b2003400c8289068e15360f9821c868f0d1c07185770edd118e02f805d00b2314c20c8c4c868f038c16e8108860b20f42b98878829f0c1473e814f0f490c160a783050f49049602d8059111e2ffc0928bec860b15dc36e422985f6215c723414f8212180c16e80e38f16042411482cf01c60c141148109059e1fdc071822900be17941a38ac7029e1174428885b0c360d8e25f8994868f038c51987330e020da43d440e381c61fb2182c5650ac221ca0edc05d00b2088410a8c5081c71d8402f80590ae6076c071877c845308a43b042ef8c3626ea114c10900be016416a85771d3e0f8c222866e829f017c02d8940821308a408482ef029e1e143b98f4319ca0d9c3bd877e829f053c17787d4829f040c0a742ef84521fdc0848767060a0bbc184430582120c1408487670926130c02f805b090e053c26480f510490c160cd83470ecd0bbe02d805903760542084c11f00b6016400b800d02121e8411487f700b6016417781270152029c02e805b060a0a7c197836310d234221b1c0a9014e0c1414f832f00b60164311816703361f2402f805d0ed6174443b83630256) (q (ReplayFast.packedGroup 6 0x12be2ff855b099a12bc28e8555073a1dac15c89bc899b133426ac8ff0ad6287a196c45509aa0b7419644d58a9615141ea811b05721f7c772432d8f1e156c26a819903b20cb47d08301201d00ce3c7852f0066082418240338f1e156c019851f060914be2ad872908aa1e3c16e81a90a360f542a384fe8a3708242ad872908aa1e3c08c8ac1005106a62a985d5035113fe560828089fb11543c7855b00662b0407d421f8c06133439f856b043d0cde19b819b0a2113562ff82c1057e120c10144d38f1e07160a781c50165088e11180b2899b15bc2b48497129912be0c783831e8512a62648483106911b626d84e50b9d11ae4f8856913f5118e0b68eee88b3165c228c3970aa510fe50c8569147910f6513856914c510e61bd8028884f0e6430081171ac20b2c644868b08ba21ec0ec854e8833211c218836a882318744e8440f82320d1a0c5c4d9031501be08b878f0ab635841cc85d319121d3426d84d7041602cc085806f0c7110261bd847487e3134425a83c707e2351210bc2090e99072e1cc85ff0f1e156c22a8f431f220f5471a837d06f603fc180811b03fa072c10b862a87df185c30c8bd08797298c60388a0878318645734393862202ca1c6c399158d0d963a589150c5108de22a82371f210d4e2678a6c85ef13144e842e785b20782151c00b144d03161818e530d5a1c7c26480c505cd07b62658790818b0554087407f86060a342f18acf1c921f3439987310e7a07b40be86af0d4e1afc20e8abd05463c04062807e83c3070453b400b8016017c2f78770839b078411f41978526065c0c982f7059105fe2ee8ffa80bf289402f81cd00be05fc50f89db12ee02f432e88fe82ff0dac331805f06d616742cd83130b5216941a481ad02fe07cc0f8878f0ebe1ec2106c0db03b5017e106805f112d07262b28b4480bf0724116805e823f08cc5bb405f8392017c14f800b023e17e41b2405f80be28942508a1c80bf33741a9802b00361b043998a03144a36e400d8a1d13e206943ba84c900bd0d4e00d8af715062cfc2fd835286f3053c066436f8dfe1c445bb418b831618ba138c4571f4209c42698cc6864f08cc7ab417586260c9c1364019803205d21b2c4551f2211d40838f1704cd0d4e3608a1086a333f4358422d943a131450b420d9d62002a0e4c2b70015043626f810d039208b209ec30d20f20e340f9410d850e043206bc67701ad0436088822d0219002e0058a1881ef07a41b4827d0e121a6409e400b81ee030c0054001800208321a3c0011705062e000818a86330004375430980022c32182c00114ad04160008104855f000415743018002109a09dc001027503b600080ec81f7000407d42f1800219ca171c00117f5035e00080d68543000476b4273800209ca14bc00115c10a06000839284f70004585426d8002266211dc001101d08b600089a2835700040d5421980021e0a10bc0010fc1067e000819e8403000422c40c78002031a0fec001052d07ce000836483b7000438c41d3800241ca0e5c00120b1061e0008f0683070004326417f80021a920b6c0011ed5053e0008f58824b00047a8412380023c22088c0011d3102ce00080b28217000421f4029800200a2084c0011c9903e617c8f4881ef03dc077c4d901dd03de21e8a1f08f603dc46588c11a82231a07bca1f144a126c510855d0bca018c50b40e586ee2302071c4c914d90336000823a8017002c064c86d06ba074a055c0010bf618cc19280c6814f000440284d308ba17e426a80c68133131c1bb83ef0b7a16fc3e1852480c71fcc38d405f8036402c02f89a5169616245c7405fa01618bc2fd8a84807700ec427400b942e002c50c405d86d207a413e803b8cc21c22005c00b181e00ec02e805f1d462ce202fc05d16760ddc26389390ac234e202ec377098e029c02e8ea3169500ee59b84510076402c2648e69168d00ee59b8451098e2d145a3851900762994710403b87d6006c709400b981e018c58c8b1b097e2c7c5648b250016165465582f9164600ec2e08fe5133d00ee02f856b1269002e5928451097e2c7c418882f00362c8428a855d0bca2c8c8688d390e921d0c800805f013200ec1b786ef0e160a441478589001612bc29986cb06a502a62b5855d127d018e607801b00c62cdc5948b3d019a131c39587350dc22cec69c855d167211ec59a849317a5018e0318c0f098202a40558b2f07d6145c3bc8233134102ae60780ab2016132422884c1003603241f5808d09521bb438b8d1f134d032680584c90982006c5a782cd08f62d02055cc0f08a2006c05580c9169e2d3428b83eb09821de45c686c305c614bc32440c98036023417840ab88a20ddc260801b01560fac28b818310c6028c26486ff0e0a162431786e70e22178472e858505c61c92055c01b162e2d2a051c3eb014502a62608063181e006c5968b4908a22d1c1f586c31cd213248058b450bca14647938be680c72b4456a8acd15960ddc2638ad307d625440318b8c814f2bd41bb83eb0306431405140998a2e006c02f86490b120b8c1c8408d8a2e0fac2288377098e38f469c86c30db2181479340638b121d04393405d8036017202fc01b17821d0458e405d8e5a1c1457a825a8037186430b801b16a1013e598826d1691006e02790950035016e00084d3100a062c02cc4d30c5d013e30d86191675) (ReplayFast.packedGroup 6 0x17c000800d00023a7402f400d801a0c442da8eea801b112c221878f016604440f8830f001a0d2202fc0c30ab617fc00081870622017c3da81ad069216bc1cc811b0d16153a02fc05f00021fc433280f50bb601c421e85e30232087c30587330e6a1b7c111856f0ad2069c4ae84711299046600081870136017c3c78455060206b4083809102e6064c19d839d050101c62ad805f030e01c41cc81cb07be1e4c08c418780021fc4332805f0f1e061c104843d03ca31b410f82551a8a117425a8f4d09921ba408881b50fb9079600081870412017c2ff878f0ab611541808107047e04443978349069a0a9c7e282ae830f156c00087f10cca017c2ed878f030e10f4760826906fe087c7bf81e50e6a16e41118111073e0962134c05f000217fc3c7855b08aa0c04083823f022216e42cc80b3137a0a0483282b50aa908fe2cb839f0a9d088e464872a83cb16242cb85990daa044405981b585f241920c3c0010ab6017c3f88399039631b408c80110f26058440a83df09da027c76a411987fe291c1ef405f800217fc02f811905260c1c7dc81b501c3112c22180e10592046c0c38eea836b030c08cc05f000204640f881e5001b112c221855b0f1e06d4059811104f60c3c10582750baa003411f41e5924605c434d801500223d1c3c481a98b6a0d2208cc0010fe2017c08c878f03ca10f410f87b50446132421187dd0e5e06a2111c0010fe2199421e8255043e088c71f84210e5d09562f1821f0365079600087f10ab617fc02f878f0732054c104811b03ca1a2c2438e730a9e16bc1a4422386fe156c0bb803d01a23cac72d83a9119108263c7815304121e3c0a984410bfe156c037811104f6082c13a85510a3e08fa104c4410f1e0b8a101ce5b0e6e18420f2c45d09ca0cea02fc05f1d3a00020d4c2f905c5017e02f855b000204643f881a916ae2c5421e821f1cb506a602f811900021fc43c7855b0352132427084e5022216e42c48b15087a087c02941a99c7e0d747a5405f82320dfc02f80c303ca06a400087f1040613b404d818d03263b3c0b7420382321e4c0d4809f1d9e00620f2c11906fe17fc2ad83990c72121422f8a78835304641bf80010ab61e3c0d4839908ba18e427084e5035e0f5453c811101a60ac42aa41a982320dfc1cc8e3e823304647cb400d8a3e003208cc2551f2e1fbc00087f1023211141e78fa104d211541ea41198f1e0dec1be81fd073226f408c868a801b0824006866303c9054e188830f00dd01ae192832300dd000603580010c0606a20a5c14b055a054a0ebc37d03ae0f920ecc37d07ca00fc23e41d7807e11e20d4c78f0ab60e641c6845505ba0f5471a811b0352165c2cc80b300de18e406985951dde0cb20d4c4551c6a0e641ea855b0a3606a2037c441089202ca035c00100de01aa0d9cb57175906ae4aa856b173501be2ff878f0ab60e6408b806f19123584345845d00d2212c3a68ee504120634184806d020219a2035c0010ab606cc0eb8001073201ac2eb82b907a906660c9881880d700041cc81d700d606ac2ff855b0332153c10185ff0c060b7416181d908ba1522101c4810a910666035878f03ae082c101855b0a8a16e400081190a3a0e640d585ff0c060b74161819908521b141ef822316d60c7480d87930031088e06188d2840700040eb820b00d617fc301878f089202cc08d81991725075e035855b0bfe0004301878f0732154c3a682030b2a166423680b308920bd408cc3990f1e156c08c8d3301f507160088793130901ae000855b00d606ce22085970f3a16e2035c001073217fc0e2806b01b3175c15c848e80d70714104800100d6151410583990f1e156c243811b063206cc059406b838a08241058001073220542ff878f0ab61ca404980290ba60eec19d80b3089201ac2dc83df01b21b141ff8176838b00041cc855b18221d320d9c4491a6506ae02f8000830724cc2b58b1080bf11143c7855b07320f8c1ee8d3314f21e4c013855508be0d1c15c82f080831e3c2ad814f01663b2c2dc40338ba60c0423b40018002115425785ff006616242ca843d00a61324020854b038a123a020c001006616242578595087a014c2648603158a0b7436a82f908aa1e3c2ad85550b9a13fa019c0010c0601040198ac48083000430182dd0082017c15c80331115017e30182dd000200cc000804108aa17fc5d08484808317fc2ad85d5058a046427e40018002132425780410b121654029843c8083000426481b30c06010421e805f16d615bc2b4895d129a251c2598956808312bc00081b3099224b4452804080d3174c23f854e800300042c4900b036612bc21e892d0daa0bf4020c0c308d5000611180010572222a000c2230ab61ca43c7843f022e2c24243804103560aac0348001030628aa0d5c43f0f1e088c08b855b0e52121c0208b090416402c25785ff03562f740eb41ab8356052a0ebc1d706a610f221fc4af0999088e2ad84af160a045c26641c5857215220d9c1b30b32165c25784cd04461e3c26d81c4844716642cb878f1516088a1ddc5d30a8e123a1a9c7e507763fa43f441b388f612bc2ff855b099a045c1a9843f087a20cc0d984d709b6134c10585530baa12a20d9c1170ab61ca43c78a8b1f0e121c5848b05089e082c02080b3036619a407a87d6899b0dfc30182dd1bee069c2b5856f143d))) (q (ReplayFast.packedGroup 6 0x8d60008ab50ad62472111c61d0c322baa10fca170982286a107c5b51d39083626d8236841304147c84203801a079630182e683bb131451741cb95c6131456c41c99d3a18dc49141c7952a130454441b78bc6185c54c8bad098612fc554808f154506d6251849711a906c626a856f0ad224220c2ca0b098a2812067c61d0c32264a029c3230b3a4082020c45513fd003608181bb1f2e144431b8176800b0fac6f54001800a033c2be8001001a033c2228005052606d40c2815300a61594020849b0a222e5c3008f9108aa14a2020c1b500a6159400080cf01b2010402f800d1efe1cf435f8eef03361a544e74053800206d40c2815301b200340678445000a0a4c2ad8965036e06fc4b3858b00a6126c28481af03622532029c053099214220dbceef001906d6000800d019e111400282930ab615742b5818511063bbc0df802b093614240d7894f036311fc3008650830b00040068675019f030c002c0cf000201042c4800501c60364006815d888a0d82071c00d088a178c0ae81850aca2c3c0718ae4830b178c492892f01c70bf431380e30eb905762f1855d0ad6249c498831f03363bba071c6bf066d00160678589008200042ed80e3036603a406c85fb000a054c0ae81850aca2c3c57281a50c3a061c262874b10ce1dd20c2c92512ca18742f28187098a2eb2002c0e901b206cc2ed855d0ad6257c1c4879f124e220c498896b0c3a06940b4894907222e343a581b50eea001411a823307d2061435040e3819e162400085db01c603640d8815d036e15945728bc90c3a061c26287430e221c0c5d785830466273a0dbc0cf0b1200042ed892512ca259c30e8519030e13143a187110e0615fc1f58956836b18743ba8867067106c6067800101c603642c4855d0ad625ac0b48949171a0fac3818958819f000400680410ab6033c22285b90e8206a613082770bb60364332871d0362061c0da8565161e2b945e481a9139d06d6492892f12ca259c47882fd16f906c62ed855d0ad62524493893112d623cc0d4c2fd1e0239bc11986b91ba61a74202824c819f000402085db0ab606a42dc8277019e03a406c902105f206c40ae8187098a071a0d8c5db0aba15ac0b48927096224c2074c1b502a60574074856512c503a649282c7125d033e2ad81a90b7201040d8902104ca3a8414480cf02e605dc0748b6b036d071e0e38565161e12c457241c7924a12c449741b18ab606a42dc82770082000406c81cb1d6205742f18603036215945878ae513961f4478041b18bc62494497894d1e02124c3e841a980820004006878f086a06c403580d9038e00043c7800d036201ac06c85e3086a072c0ae8187098a18047588117039206a20e5c55d0ad6242a0e4c4c9099629b44ab8565175d06c600084350082408406c81b1038f06cc0da815302ba061c60384c50e761bec28281a500bd06d62ae856b12be249c44182c7126106ce0d9855d0ad6257c25088828367054c250815c8363000481080d901c7000402086011d62045c07141a98352257c0ad8e908353180c0ae8e910153124c05489ca82b715742b5895f0926253a071c1190352038c2f185db1cb618a40a8849302b506a65ab85e30c2e176c3958e5b0dfa05442498aa503da056e561855d0ad6253a02fcb0f0aca24ba020c05f060e370c000878f001a06a42228041078e056c0e0843105c506a6061805e829b0044048405f80be000403e800c815315944a64041888a156c2dc8285088a142458384d7008101c60e38eee80bf01c4189805e80eb18741e0407180e2017c3c7814c80bf000402f80a900ea061c0a9815d0942069e2628e5a82bb05744ae41539102159447040a98aba15ac4af80a902d22104441414d8b36037406b811120c9017e1658071029a0c3c188805f085e10c4644414d80e20004165866680e301c4188855b00021e3c00681530b720d041438111000200342ad814d072a06ba0a6c001001a20643008117072a3224079848a80eb25a42b28bcc80e3156c00080710b7200340a68074830f2dd42b2894682d315742b5895f098a25220a6cbcf050e1e3c2ad860108aa3d0c0d781d906f60e5410081fd02220774473407580022f3c1b580750233180c0a884c509860f0a03ac0751cb6036653180a98aba15ac4b6407186d600043c7807105960034220811900de0444171819b01520364276814c82bb15945de414d88aa3d0c7c88e750495036622b847702ce3c4c1a58f4281530004332843501520534264860108ba3d2c0e68d4506ba09d406c901c829b01d40ae8f7f0d7a05320aec73b0df6140c0a8c95f14a505362ed8202823306b40d440e1835a057440c40a98cca2d5c03a8e5b211a06ca03ac8d70aca157456e888080e30d1414280010f1e00340378345050a046c3c782bf041e004c0138296801b114c0548453039224f2000c07100020034165878f00ea10942d78599036208ec0ed40758ab60004038800d05961e3c070830f0622054c03a8553057606e40a68151007e325203ac78f08420834059407180020034165855b01c20c3c188805f0b2e16e41a08511000203842ad800d05960c3c188805f0b2e16e41a08071073e027c2a982bb029a0544080807481c300045e7800c80e3156c00684270001017e3c7811102d202ca006c0010bfe017c0068293060e3ee40708e9c801b) (q (ReplayFast.packedGroup 6 0x1eac52f8ab883632aa4540823f1e860bcc555418b81d606c40d9818b04ce179c02f86090e661abc380861904d22ff423384bf10c6236c047824c84d306c40d9889a84cf179c02f86090e661abc3018889018618fc3c0418b836606c407582670eda062c45f88b70bce186402f8ef50e661abc134808f06c622e20d9c0eb0bce06c424d84a104e6017c0d9827b0c32265451489f50982023c51c427b81862b6a139c0eb0936281c0d8c1b100be22842f386090e6a176c774889906ce0bbc3dd889c8363179c02f82730c121cc472987330e0203ac25181b11e860adc1b38863143e298c11f8c870b1629720d8c0eb00be06c2139c05f0bce182439987011e860d9c4318a0c84cf22dc24988ba84c3226c249889e8477055c5fe41b38bce182439886a7051a0bec1528129135d06c625085e70c121ccc380845508ea0d9c4318a5281d702f4075805f0c1a1ccc38088f912e2213c4f240cb80f2032c76089c281f309dc2d680f9066903ae0d8826100be179c303873d0d7e1ccc35786190366242451e89810c7e3f4434a89fb097e066c0758a488363017c2f386070e66098435781b3005608ec03181b0836706cc130c05f0bce181c3998701141a213c12ac8fd03d225d211dc05f0bce181c39986af12f618fc01589f48367017c2f386070e661abc30c823b130218fc5fe89fb0186023c52484c103650936446863f116908ee02f85e70c0e08d6399870109ce218a0d8c1b112f1088e0058b32832f0c6c0cb40698bfa01a20c5c5f9031505d618681748133124c04c420d8b7623720ecc041041905862fc84e8804b00940b041d3897a0b320e6c5dd0d6507162f98770837f12f43ad41b980862eda0dbc27717ed06ce5028a2f12f200ac0d8c63f13e501363a2804d070d06a61ba83731199069e0b68510830f017c4ca41258b2a402c18a81250b71060e1208b7681d7058c81b90cf004603ac813415f8c32203412640e1813603820a8ca55098a28c208cca31098e28fa071c635069103662eb85d1203e1752054c15f0051024e1fc84b880bf02a406c80930002180c15b80c303060b240a880e300be3ac42fc84551e863e440d982db039a099c6e68e75046a380c7e884fb0f99038e06c80a91d620004301878f05b2035e33b80d7013606f40ed40a981b206c40c380930152024c06181830232038a0c3c4450f1e136433b87411e7a2a2c139850e8307187430c8eed044505a619084ea82a7179c736410d89be3d4a074c62d0219038e0008bad0b7e179c2f2909104c23d8c55940d9812603640718093036200043c7855b01d2111433a85091dde07645838e9d099206fc048815303a6059c7c841538002180c16b819b210a176c16283290c5237cc65b840504a903a60718093018603a407181530186024c000878f021206e40b4818314a6128426288ce83070ac452941698aba05a452a84a1098a23420b4c6170bb61b043998a55180e228a074ceb101d1054e0498153018605441648303051a05a40d3818682d3176c2ae856b02d223cc7f2896a82a70004842861703062eb2071c09301b20b0c04981b10002156c0e2844505e2017c07181a9057e14240a984c9093608ec4db903b129906a6015827b036d038e0d884450126156c0718589035216e2178c1c500fa06c2164c2c9124a157449342c98ad6159457242c5800221f42ae8a74858706c433a81c58186024c054811903890afe2ae856b129e126c44142b580022ae42ae8aba8563176c30b86c10e660f2a02fc05f0aba15ac49842af973e124c5e242979cce28fa0adcaab09262a6a054c15b0c0602a40a84093800206c4142809283a721dc2eb840903a50a16758823f8bfa0e6422a82671f2106e6829810303723b3c0bb418380020984262891a8127060c23d81832016024c2718b56835f42f451d84c71459060e0d88183088a19d477781bf035d060e06180930002180c0f8823f05aa0ca40c18d7d217a2d52134c2691155092e37a8a8d098e2a5a11fc78f0002030c084809316ae03840d880010ab617f41cc845d047e02c480f8458847f0004301878f0ab6044405985990aa609bc1a28fff05c5024e04981b10cea111477781bf035e06c20f1c02508be078a08acab109262a82049c093018606c4000855b022a16541fe86d0822b024c06181b10cca08fc1258114847f030c0e2c665047d06ae0d681950691024e00081b101261e3c2ad85f70b2a32ac18b831500de16e4088839708b2212c1fd4109813a026c04f81bd06620b8a049c5db018619943a18e53036200042ad823f022a024c58a863914f2009c3948d530aa9024e000855b0892024c084411583561842084c3990bfa07140f1810900263c344c24093888211241cc878f0ab606e404982e30166169c366409387320a1408a85d3090e42a404942858bfa0e64785427b9c921cf435f8acf1bf2106a134c8bd110e2eec457424b8306156c12587210b1213245894183800221f4142856b030609ec17d8920846b08d4134424b8bb6178c1428ec2846b08d4119824a850b0004329856b10f909ee495856b15d109d62cc8552835f156c0d742698002244c2b58a7284c3000448b8a8e84ab277451b82e11409093630b8619157d092e000898b0ad623aa11fc0011cb62eb42f38921000215ac4f241ab892606aa0d7c399035d08ee00089191531) (ReplayFast.packedGroup 6 0x6a648281e912f9068e5ec888482b70dd451441438bba131c0a141558a4a17140aa870681f70a4c07d41558dca1c520a9ce950a460b0209ed0d10179049613988d88227098424d84a1147500960f8802481d307fc52e40e39e860b2478e40e18bb607342de85bb1ff5037630e82808133291404c8a3680e706a403940d78ac2193a046c61706c901f630d808c800b18640024071824a32aa031ce87022501161bd81b8804b009402f804508320dac423813d0b121fc41898bcf00e2198c03e83f701ae018c06e81f280c71eb405e8c3300c5035e49b80e3202e38644ca84a1058501f607081f31ba24012022c071004a011406180c9126e16540f7805f0c06035c16c8eb116ae054c4ca404580e2009403e80e9018607bc02f86030bf2035c31782d909923ac449b80bd008a2d5c16b8905120e24040e9890281d3180c012805f00e2030c03e893703de035c16c8eb116ae056c70c40e396aa271c5b78ba7177e098c6b2407d96d60092038c0250e821f1c07487c703820f1c22580e280c70bcc044823313e60fac4fb404592fe25e404c897a804b01c401280450002244451b8a7b00c6296c262820d05662652031c04500e228dc4c48911004a018c00681c1115201f47778a2680fb0dcc2518af9086a3a72031c001122229144c48a3706ee02648048a5b0e0e1b94031849b03c20b2c4544063898e0ddc3698062808b01c4012807d008a000477a87330c2e176c0aa8306808b0094038807d00023bd439987010346011448041a38382000477a87330e02076c77781a311fd076e03e81558002055203ec0011dea1cd430b85db12f201f46d0897e80fb25e40008ef50e661c0403e8977034715e405e41559dea1ccc3808045993a02f2012ca6300e209344c081e50002068c51787eb1dea1ccc35783170982292422b8b4301c227ec1f881c105c6076c05e802505f20a9c11980fb05d20554022431780021eaa126c0710002093403e81a2849b000477a87311ca61ccc3808a5d143e28bc05e862507e613241f383eb1e962a920f2c001063501c602f80710bb6079448886171dea0c1c39941e580e2079412689890d0e0c52126c07103ca178c18a897900e2178c30b824d12fd079653181a3945e178c30b824d14a501c603881e5001a244477a87330e02068c481890116d202f20d1c947062e2532038c1a30c060c9453d8323001a01c2192c1a314c501c60d1860314c629ec038832385b23b6c2d98d8680e3068c5318071064640245228377146d01c64c789b3137e179c031849700e226a2191c7050e721a1c304420386ee0dcc11141a38406068a18ccc31075636020d1cef50e661c0418c831b2012068c301807105cd068e0d18edf1451068e0d18be286371eac51784c714790c663d5897b098e25e218bc4c70f550c1e1838906862b05e405e4311853a4072063c379018d02e605c82fb186d04ee18985fb02750c1e41f890081c7110c0714273892609ca180c1c70b56096206fc3db01bd02460488ec085f702e4626821518c90bd62cf845085e70dbc42742f18ae616e216bc1e921a10b3618a85a0856307a4140410b821614420a1c377162d02460a182b11da9006600c80911d89013e141804e83f317743a740ed8c3a186457740e78cc607e43184029805203b407384888593144c7bc42c589b21a0a161c5e511c10afe5ad84bf098e2d9a159c5bd05010246024809081cb177458b4073918603944624043808601ca158c4470a21024604880188253381c69f81291a150246048809b1cad056e5fe815a854b17ac31386a90ead0a0e1418b9906e20dd45bc428386e60dd45af42818bba344a099c1331a7d09ce24d88de83ab136c26b8110838f0ea40ea83af038d09b65f7821517e106360c68ee4840b09bc15940e384da038a018c031040909a662683a7189508166fd820518ed070e0e18283187a086c6bb41c39b52070c6ac4267987a366c1d88d94830f13a40c3424b9b020ec46c1423f98a236dc1d58dba847730e4621857b18590226044884e838f07541a741bb877e0ed47a782211b1900c60188c75075a31c2018c3b5006106ce0f4803a830f02c4351415f8bbe1cb438283750a4a171c71e40ab89b202aa08ac8990982227207dcfc501f60a02075c115047603ac548815f0982131c55388711539057e0d981150476203482a815f030d06ce11d8115152208ec08a8aad01d63ac454e805f01322ad20d8c4cf1e8e117413441158476279402f80eb047604540d881b3037621542e581c683670adc7a18367047d06c602f823b022a06c430c85db13be265439685bd0bc21c5c0d9874100b616243a8857f07d627720d9c7ab03662ae41bb8a92836308ec02f81150bb642d43998ef5056e27b208ac23b01d60454758824a82b73cdc54c41158476186402f86030bb606c439587350c1238643d585e50cb604540ad83990b2a15cc2a980c307f9073630487330e6a1c040e6423b817a099c07586190bce017c0dd8eb11fee142c26484cf04e618243988e530c8608ea139ceb104e509ee28c858b08d109ce30c81bb0a16133c4218bfc84d30d74633426781d63ac402f8619035e2ff2126c4c5132906c675880ea831718642ed86c081d702f40c5889101d6126c0d8818b13bd06c6075805f0316128c25081b11e860d9c15b89e5047f3ba42f189ec8367)))) (q (q (ReplayFast.packedGroup 6 0x17c02e80b30c1a1ccc39e87010d5e1c4c35f80f1035e131408e802f018627cc5188fb104523ac44ee8059214e196417c90210b1202c208ec025030903c60598e190c3202f2059c0b30e660174250805909263ac40d7841113a2186c4fa9095147102ce02e84a100b2127400584931a8618242f38eb1052e277c08b83990d162bc2058c0bd0306085a011c023016502be1878392815b0d542b1407998120e8203bc5950225012e28a85610561008e0d68348802717cc3078013120204b402e8e9f038a23fc481837f0b620a6200cc07900ee027c11240139d46004c819804b00460064510402381e240cc75d8f1f041e0b440bc8023038a3a8c0258fab074210b40f880b1013e02bc146823d042602b424a81c2815b3c7c1688ea31d760d0c05689e71462292c4fe80bd1a02260a078c0231d4640cc02585f31d7603c40c383a0804717cc011860e81e33a8c07885f30c1e122c437845d004640cc78f833f038a0b443c490ce813b027404f8449050e168a078c5f31e3e0b4475d8795024206ac08e846101e214842ec412186860a1c40c40ad8f2a3ae408e814d02dd012e2f9860f1e3e0b4475d81e306be0a74011c5b11d3a030a00ccf1f05a2032c011837f0ac60062011c1c70b620962009cf1f05a2016409690330a5a004c2f9860f038a1254011804b0f1a3c7c1a181f10385012e78f82d1067e0cf40e18f2d00961a3c0904023a0663c7c16880ca802717cc78f8ebb049a084420b821305da004c00f8023004e077c05680b106923bac0c481fd08ba13b42438e9f074108fe11f8269077e0ed46da42218bba242201ac03504da088410d8cca82c305845ce4215842a30d211cc5ad1d560994129423186e607e210bc0bd00be213a004cf4f0011072621583f483470004304418b8472422a00ec0110039036e06d86788123147c10b407d8bba01f201fc03f0121042604b810882f32e248328078825b3a742d88e7c8153421c0549026822b092c618405d80ba29540968ea314b1017605e8a5300ba030c4fc405d92fe08cc28c812d14b2241c5aa856106d2017417986ff141616242c586a70e16296c08a836b13c504b60bc8a55025a294a0bcc2c10002294c4bf890716aa05e43f88cab14160c7413e89f9007602f20bcc90712fe294c52d85e3062904b65aa8e92822b11a481885ec822701bc178410d825a2632051c51703f1016e17b873280333e5c00c81c90185016606388a100b2229c3a988991142031c02c88a700b6227c26285710aee228c0518896818f044c4548899021a031c45141138226228402c81c5114d044e81988a700b22282086c8a100b23a8c45340c7914201644539033112e226c263876480b3180c11888a3018e05e402c88a8818f180c160823111461fc408a405b85ae016c44b8e0d1132177445380c700721cd41bb82ef113609c444e405b913229ac3828739018e016c44240c79a86229a051c55f06e6297c05e405b8abe226453586ff0e220dcc02d889d017a17bc3b48d1f0146224c2c48137021a031a02dc5ef00b501662ca8741058217fc02f80bd0bb6227c02c87330c1218342df849d0226225c3f787e309922264734889c80b301640c580bc82f3229c11888a30bc60b240d18573112e0dd40bc4231914e08c41618115822a22a2161c5e5058508c645380bd0a2e0b046a187330e260454454836b0b1216041188fb91126047c4424115914e178c08a888485cb047c05e42d79d46228a06bc0d71f5e096a13dc58b04f61d6464341fd8bb207f420a42cb817a162c537412d825a2ada164c0bd00be3ba20bcc02f1135045605e817910fd016644c8115098a016444f42c380be18243998713017a145c075888505861614118823320ba224a161c0bd00be3ba430487330c32274420088988347017c30182dd03e2361c0d188a0851b3a8c22e85f32066393c7a541f385fa07ca133c3bf078a35bc73a8d74843f08cc146821e803b0074011840e84a717bc7108f350c6108e677e8368821b0c8408641e59b7e37bc10d8c92837b17740f240b385c606f4059422d921e2a1c4c3420f841e3baa10fc30305c9086602f87aa83eb099c58083c5075a30da0e8cc2f1ae20ed46bb41a781a612320a9c6db131903ee5aa81a5008b0954506403187b62582017c05f000f0b042ff800680333e8423b8f9708b60062003cf91020603fc08382c10c063d0c1b3847301f6009416e8007052a0864022802f0ae616c40a98383073600c421980e1045a134410f41539e8611cc16081030c06009416e8007052a011408383670ae616c4520838300660d542ac8031041603840d3822c805f0b04017882102a500be0e880bc800f040c30182c11e8611cc01282dd020e03fc07d8599052a16a411c81f5008a16946c38dcf1bca381c63d824104a608840178007094621fa022c103020e3b5403b8097008903ee5c080fa847b030c11e42c1804a03aa0e6c1cd11fd04be63c84a7183100162608004825b07a448f4121825a223c1608121025e2ffa160c88f13d22fb2159cc5d1bbe0eac6ed4261837609841d38c62850340746a2427386161cba131c09d1e7102362f5808c84c30bec6b8424d882e0304755420d863235fa0f9c001065506e60dc868483df28340d288a083cb177c51e41db86fe36420e9c6170c3a265a0e6c1e912ed06e622a82950609) (q (ReplayFast.packedGroup 6 0x131c4bd40e38016000400387ab0e661cc426387011ca627d43e982fd1b4a3c040f98a2301f2107413f827902fa11140b6801b0de629ac2bc85908017030c2ed808f001a017c075800705261ccc39a870101c6002c1778b5d135632744a1411b86ce0bbc3dd800c8017119403684a5097e002a08bcef50e7a1afc845897881f326c401b819b05d503c614f833301d503be077805d002612445038a3d1d461d4c07780f1035e07c41d183d30ab609f44e286930d72021407c816081e32d542488b531479029e053805c811b0bfc04640c7993a21d43ec40b188e60e02055c007058102a64c4891113da285407b8a68812b025405480ab048236341da8d8e815737641da82b2815302541df83ab056609046ca4095815202541208c5d074e316a054cc350482316204acc37074e30f2044c1471d81015e11f81c3017209840dd83a70429012e364800c8067029c006c0331412004c00640339492012c006803314a227842fa89051c820fb4063801b0ada019402b89f712fa0214322884480af24140068033018e006c032802b019607c40d48499186202dc51c404b920a00340198a510096015c05e404b949600342b8804b0be1015e2b0827a803b127c00d400d801a293c528806d056e0222006c0a9149e03ac5278621000e1ccc39887350e26394c0068a4900ae27dc00e82931f82192c0178a4a80af293c02b8a49001a001c39987010002218c427871304320c9c20080b080af293c05589c0801b0034527862117161a34005400d976200341498a4f000e1ccc380800101c500360548a0912fa293c5d8802f000e1cf435f87311ca61ce438787330d5e000414f85e3013200344fb8a4b00b221145118f0103e636942c68e930342073c0be827905fa10ec17485c905220a3c0ac86810cfe1bcc0b480950b22015c29b40cf85263efa058c9ad03d22512055c0070e661c040d482168153009452740a186ea006a048c73d0d7e1ccc357846f1e02155c21d408992fa0264524408583d21e9a025c29f06662fe200dc2a3017a0214510858b0a3202445018977142e287c00d88ff039a012c050808908060942042cea3010902862b08a1e8123004c042403f807e0b02042ca2500be287c16080070e661c0405e8863029a08d4003407d856e01b603682c080eb01d4360406d8bb601b40d780070e66030c3608073819e026403a406d8582001c39980a70bb602ac4148085103a1b02026c83b01e22e94658403f9df2001a010c1730a8605da00ec5db0cda1caa005c0070e6600042ed86c10f56186c52840078042001c005801d0002068c2f0829b088a0a4c33585730732024469987450151001e00580010c1a3bd401f804d000e02c2010c021007e002c0008ef500da007430681b114a2001c0ab8073164e2d44111807d15ad01ce24b8b611746080c52640078002001a01fc00b0002183477a8a1f092e128c5cd88e31f223d0c0568ac6804301b41cc801d00422b1c01f4021888a15cc28484d70cd60e640ad863914f20084231403f888a15cc31c803f1f2101b6005804d80020a6a005c01d000218340d185e50bc216ec2de84dd014e11ec0ae82b7058a002c0da84a3057e01cc0bf401d823a0134000860d0346179477a806d093a028400e89d301322f32050ca1f013226a2036cbc30132273200ec4550fde15cc1cc8d610122056c00e811b00da02946e884ec80db15cc22a806f03ae10e458a404d800218340d185e50bc23bd43018587024a0abc08b8573073235840488c8907ae11740348ee5031a0284184806d0cd201341f0411d800218340d185e5023a057c51d84970016060c5de80991391057e000860d0346179477a8493093a088c0af81838b2a32ac80585730732275403482bb07a9057e30189cb013226e208ec0010c1a047402e40cd892203340af407b80f618ea04ac07b012905e603d865e82db01ec778416980f6081a0adc20b04e905365f4837302b504867208058806700cc2d987528067004c3108033025a05342af8a0912fa07c40d48aa5120a1c2413e8699024208ba0b0c26714fd05562f78160829b292c096c5710ea504860308d7704ce0742085cba9201501e633b84eb02d201e40ca41038026184a066c3750b860552019ca510066002c8198a4e80670094081800b02162b7c0858033088a21740758053019900ce085861d174e405c5d3885d00be265470c85e509262ebc5c3803315e1042e4fb805f0c3a042c3a88609132a1ccc3258701005e2a92085c09912f9040e00580eb0bf6000418e808500a640846558d370b36065c0858b6517ae2ebc2f28995098a040c5d3410b92fa15f404c410382da042a078c83b036e09146b540c58bbe3cba058c2df144d02660628099016203c402e810316fe131409087330822030c57641219d6223942ba84a1056a1832081c02f013103c604c84e70071031601280c5000203c42f18617030a2652062c0f1030a03c406189ef13b2176c30b874301e2178c04c80c5060601740f68a0881e3030c04c80f11cb6040c4fc811d89423ac402c41038bb6185c36087550d72396c2378da509ee0172078c0991f22030c0788001023a0264081805d098a13e416388ac823b27e426284f914e103c62f186090e62394c30b89950186017426289f3016713cc2788da481330b0400081af016201743d580988163) (ReplayFast.packedGroup 6 0xc040048eab083e0254474403d80e6003c81985ef000601e40318bcb1e3e03cc0248149007a05ba024c00f206617bc00180790036018c5e5806b01ce120422f844f00e607c42648e7d00d2156c1268f1f00e20154006861b09562ecc02b819b070a0124028804d104e2dcc1e281f1037a06bc4138b73076a00842808b5480e7003c81985ef000601e40318bcb00d639f4034855b049a3c7c03884ab028e1fe41eb848b003607c407381011e62015e227847f00ae002404a804c80e3018c00785ef08aa3abc309406b981210b2034c0630472003a031c013001d01862b080d680ab003c43685ef06220722028c0ef0385013647688f511de13d4478401f89c60032007c0a7022e0004001811b0a2a12ac02e8033011e13142b080dc800716546558003061a04b40008117001e156c5b580bd001a145c42786ff0e22029c07c8d1c801f04b42ca8099022e07c4655800316c6042c166807706260c342fb900b095616e403880d9017a039c1c7834d050208ec43585f70e5201a41fd8b6d0f3208240ab825e800702642ca8003001e16e42b880aa801f000c00f800f03ee1e3c05280970106021c04c84ab089a15cc3af8ea300e500866b18ca5048635c2001c0990bee32ac085859503e2000c2f881170042044c2b9813704de09ac5578d5f017a00dc119805e8043000c2f881f10132045c6b585951b120004655900b0a5a12ac310801b0042018401e8ca3009a16e46c180bd0ab6104c0878593109e1ad438486990456015402881a700c603ac6bf40519a5205ec679803d019604e40bb404d84c60e3a010c01b0be2045c00081f1013232ac805859509560084374826301b603440288d870ada00dc11e804c80a330c400d85f700661034032853b0a82016457e820d06b202c47354021803617c42dc8d83022a043c2a0840c800707c4655900b004215c42b9811705ba0b5400d82a7000601440a481f508fe14e2028c1f1004215c416a8cab022e15cc15582ad05ba014401e808902ed014604c8571053e15cc0dc806a800700842b881170ae632ac16a803305560ab4153805303e202642fb900b0b2a14b425586210dd2036c1c780b5176a000c6178d4b19e235ec028825d02f602041408d72800702640f880210ae215cc08b82d5053e32ac15682ab2016036c029838f00d612ac37480b5054e0b7400085f70b2a14b400186890e8a04140a54003803618840018c3506e6029a001c01b000633d46768373043600fa001c051003605ec0018d5d1aa2095c04083730756355401f80b9028a14f2035c01b06fe03ac67a8d6f1aa230d40018d2a80430264655810b2016165425585b900d604b437480db05aa034418e8b6b004101ae035875305a9026604c9033015602642b98cab0b2a02cc189828702ea42b476382f4816702642b98cab2016048c132828901aa18e204cc59516d6056c00d827719560be408584ab001a186c33b8111025a02f408b80b30002337428b82310131056e09680aa813339bc04c4001800229820acc00114f9055e0008746821b0004086415380020b2a092c00114b104760008152823700045334117800208b2087c001086d03e6000870c81e300045ac404f8002013a076c00101d903ae000828281c7000457940e180020602062c00117a902ce0008baa815700043fd40a7800228d204cc0011605024e0008b7081230004509408f8002280203fc00113d501f60008a4280f700044b740758002275a039c0010f7d01b60008a6e80bf0004494403f8002252a01cc001130d00de00088f68067000448740258002247a003cf4b0019000600085db00720b040038735007e003401282ef15b1009601282c1006e00cc00080070e7a1afc3988e5314c6017c23789151b4900fe01b8861007d017e0008a0c807f0b040038733006600041f785db0d8200fc2638a2e807f000451e40398072003402f803f1dea1cd400085db05de28ba01cc05f007e3bd43988e5302c6009407580390d9100fe01b803f00b7023c006403f800200cc5bd83ef0bb6130401f403985f23e3c04940378582030c01280070e6601743988e53006600041f785db0d82131474581cb01662bfa019c03300fa0172019c4ef01860b0400387330002176c0ee807480030094000402f896a0032005c10f0019000600580010cca0b0400387311ca6016c01b803900f601ca000c2c1000e1cd402d85db0066187400082f705de029c006400180da00bc160800100b61c0451884e704b500ce16080070e6a016c00589f30bb601cc177803280e7002c04c807313f20bdc4c8407b8132176c4c4805d01661b0202dc733015500de03e80368073002c1608099133a001c0e9805b133500de2ed807f1d6200bc02c807b006e281401c8a0e80f7176c51b8a690073350c01c8735023500de005803700f63d0c77789b506ce066c264803905c227f44f38001144501ee2f1801b06e60b2201bc00b12f21f3c4f98a3105fa350c2ae8e930072062c51180f9006e0cac0f581e7033a0684222841d0b16163c00d809102f20db4148807a80ff002c0628a0513e628dc51482fd00fe006c2b48117120101fe17e8675088a016407c849b000215ac2ae807f13b9031607085e3018a281c1bb82c8818b185c07186bb0d7e1cd4062800701e2277a070ca4506ee131c02f80e081c70b0400080e30f56))) (q (q (ReplayFast.packedGroup 6 0x9c0034013802e004c0e1401783ca02e404080168087000c488401180220142020c011015100063078000807f00440f7403d8022095201dcea3000100e61678000806f17d400040358022281a019c011141d00be00888fc805b0044506402b80222852014c01113b1009e00882d2804b03a44f240238aee000200fc01100e2283200dc06b0142006a00ece7d000100562b880008027020c05c401180260002006c4c909960032007c0712011002e8198000800f3c7c000c0090001001602680e48003002c002800f038200540f881170002001c00e892302e23c645f780330022333c2d885b30a1a3bac01a80f315f614fc10240118382001c0388227088a3334008850c803b003c0e0801503e2045c74e8eef0772013c1bf8d8f186a16c402b8d90802b0054005c1af001500560f0800f812201f4001800501c61f2c047806d05fa00e405384c719c200ca006c0230019002e0018001022e03c405e80c5014500263fa8001001e0024038800b006e009400180bd00f600fc0268117002a001402f400983e23ac400787f5001601640048f9103b23ae476082d9022e33cc618812b1b0900263fa800b05b21fd402c8009001e045c00e8d29105a30c40328032803b1fd408b8001017a434427d805c801300743fa8001001e002c22a802704c61ed40018029000a002419880bd047a1ba422682a1084a00bc2d8808b01fa007c09e4029803a009c00787b504c6000c005832f0fea3ac4002805904e60b6c0708d3b01f635f2013c01d0fea003c0058f43056e009c31b806d008e00e4758800505b60ca401485b70f5d009e75887f500160b9a00eceb10fea002c16c801c803f04340218159060601b200ecd830fea045a007c00f00160a12007c7f502361fd400085150006002c00280bd00fe00e4036808f02a6087a005c00b0c021f9a005c00b1e860d9c00180bd0002045c7e980890065002e22a8475000a3e4407f802b000211541b3801f02ce002c00e837b216e02f4076803d0a2e003a00ecf91000a03fc015801f0016059c0d680ab1d620164083860108aa158c3448fed015a02dc06d8e8706b60d1c01e813b11620af402982b9086202ec00e805c8017059c00088470016038c05e851706ce0004007c08b001d007e0028f9101fe115400f893b0ffe211c056835d0fde0f440178045013a206200fcf91020e02ac020802d00b605ac22a803b003e018c013835b06aa0d1c15e82e280c711541c18201052a0b8c18780af022201bc06f809c80b711541ab803c8083026c0cc402d800a3e4407f802b020e01140b9802d00a60c4c7dd8348805b027c767402b9e86010459581c11d3a00b431b804502e5001606180050055011e03f82ff012100ae001806c800b016c05380bd000200ac01c83eb0982185c2ee90cd000a1cac36c86d702361bf4023824508160d9c335804c808f145c2938fd306ce19ac034401586a22eea003c0f5038205c43e38923000e064c0088eeb1e323a74023814f0b62004c137821d006500463e381d4800f070428685b50382143407a89230d36004400a8443089605c43e38eeb0322067c02280068087047403a402987b2010c3c78059005231dc03c8dfb08420d547928e8900c6049c241850a80530f64021878f00b2015c03b8c7108420d547928e891f22063c22a8063024e120c014834b052a00bc6398795025d018e22a818f1f22141c11b82950051010e02c804307b231ec70381330262141c66d8e0b08e60d2c0b38e01005e129c69140439c0a010c63d80631c0d010e70280590086034c703850f0252020c2418dfc811712f42608092811300e40f4809104fa01b438486bf0d3e21145dc908b0492023c067807e80370f3400d4087874a006a041c3ad003502061da801a80f30edc00d40778766006a032c065003501ce2b3801a80e315b400d406b8932006a034c3bd0035018e1e2801a80af0f2400d40558922006a029c4a509d901162528e56801b12dc006403d8976003201dc4e1001900b6267800c8047058c006402188ba0032004c10900070154255805d0012000c30e8049007a15dc00d80231c82008411080590dc6251a010c03d0042008c51e8e41001201242bb801b0666260402c81ef0d2a1aec33d802d0269008e01185dd0012000c30e8049007a15dc00d803b1c82016437189788077002400180490ab609f40d980bc8047177400480030c3a012401e85770036390402c86e31201000e004803d000612b4720805913f606944b989fd184a23ea010c049007a15dc00d84ab001211940d784ad00ba156c06685df13f624244c0861d0c3e0482004c0210122012425580c30012014c189836b083202ac2d68022804301242bb80030956015402984ad1d76015c03182f9008a07c42ad823d141a3ec437f87090e221a7c47e89ef12ea02f411980c7023e00ec6af824f051609dc155808b048e0554298802080c7015475d8a0d00aa12b475d90210b12015c02480450ab63ec437f871113de0b944ba40578006283a02ac4ab01860022028ca051462277407b8978809b0dcc00d40498ea600f600080030236032400684ab022e049425e813d0ac200ca007c11703f1002600785ef0206003c819801b00e2018c02a85ef000639f478f824d00d201e45e5806b007a122c0a0813f02ca0024203895b070900260f880510bde) (ReplayFast.packedGroup 4 0x298c2f48027001a001c4f2802500230bfc008400d801200140018a6309de06bc007801300b200fc0df831f004227ec4c0800d0071000600780050002391401b80c1004a3702007c005002e12ac024800f00b9005e00e8009000a156c5318a3d002e001c02c802300d5005e009800513ca0bfc01d801714ba0094008cc87054a1d5c2e486aa801f002451e802300a90016004800b0006001452280a10076004c4c48041001e001c0328058800b002400580710076004c002800700b2019400d897b147e00441b4401b80160014003805900ca01c401d8013014201ac00789830a2a17a4013852500261bfc3838e530dca189c03382f905fa012c4b9400f80e2003c008c2a90109001600b80050012002c01d814d00220464263806113bd0016004800b007605340088617001601c401d8005008e3a02009c00b005a0024017801f006a00f405081f103b600540198013000600aa009c0090a2a00bc00f8035014200f429587090d321c1c36786ff0e1607c42f480270a6611a429a838b005207ec003805900ca01ac00d822f086a09dc00980cb1881004e6c780310025005e01d8027008a005c005804d14ba00cc2ee808d1d620462026c90b14ba01c40a8813d008f07a44c14045804e00ec4f3403984fa02fa013c58b0179001e01c8006802f)) (q (ReplayFast.packedGroup 2 0x156c0008903002a242448581431201000e02180018002001401d8a5c8003002c009800104fa00144c0400180e6000c02e84ab0a5a003c002801314c6009c006800113ca001c02c8065002237c463585ab12c200646f78de9010e37b2008c5ad1712326a006c02703fe0042001c00b00e6004c29680050006) (ReplayFast.packedGroup 0 0x240018617003a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24161 : (runProg 6 (evenMask 217) (s24161,get4 s24161 0) p24161).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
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
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4169 := (m.poolC true [19, 50] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6657 := (m.poolC false [36, 43] [57] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h64 h78 h84 h90 h107 h108 h118 h120
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u54 := (R u118 Z2772 118)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u128 := (R u126 (R u118 Z3201 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u94 := (R u126 (R u118 Z3208 118) 126)
  have u117 := (R u126 (R u120 (R u118 Z2800 118) 120) 126)
  have u114 := (R u126 (R u120 (R u118 Z2809 118) 120) 126)
  have u102 := (R u126 (R u120 (R u118 Z2812 118) 120) 126)
  have u86 := (R u126 (R u120 (R u118 Z2813 118) 120) 126)
  have good : Claims4 f s24161 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4322,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z935,(R (R Z5338 u26 26) u90 90),Z935,Z935⟩,⟨Z1929,Z6750,Z1929,Z1929⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7757 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4762 u84 84) u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1199,Z5447,Z1199,Z1199⟩,⟨(R u107 Z2228 107),Z6856,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3447⟩,⟨⟨(R u78 Z477 78),(R (R (R (R Z5077 u26 26) u84 84) u90 90) u102 102),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1564,(R (R Z5604 u102 102) u117 117),Z1564,Z1564⟩,⟨(R Z2478 u64 64),Z7232,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3776⟩,⟨⟨(R u7 Z719 7),(R (R (R (R Z5202 u26 26) u86 86) u90 90) u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1760 u102 102),(R (R Z5748 u102 102) u117 117),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2741 u54 54),(R Z7524 u28 28),(R Z2741 u54 54),(R Z2741 u54 54)⟩,(R Z4034 u117 117)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4396,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z982,(R (R Z5358 u26 26) u90 90),Z982,Z982⟩,⟨(R u71 Z2010 71),Z6782,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3211,Z7801,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4793 u26 26) u90 90) u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1358,Z5472,Z1358,Z1358⟩,⟨Z2261,Z6939,Z2261,Z2261⟩,Z3545⟩,⟨⟨Z547,(R Z5101 u84 84),Z547,Z547⟩,⟨Z1595,(R Z5658 u102 102),Z1595,Z1595⟩,⟨(R (R Z2556 u114 114) u117 117),(R (R Z7358 u28 28) u108 108),(R (R Z2556 u114 114) u117 117),(R (R Z2556 u114 114) u117 117)⟩,Z3825⟩,⟨⟨Z775,(R Z5248 u86 86),Z775,Z775⟩,⟨Z1814,(R Z5784 u117 117),Z1814,Z1814⟩,⟨Z2869,Z7572,Z2869,Z2869⟩,(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4516 u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1077,(R (R (R Z5378 u26 26) u90 90) u117 117),Z1077,Z1077⟩,⟨(R u120 Z2062 120),Z6804,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3327,(R Z7845 u108 108),Z3327,Z3327⟩⟩,⟨⟨(R u7 Z340 7),(R Z4838 u102 102),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1389,Z5508,Z1389,Z1389⟩,⟨(R u62 Z2356 62),Z7040,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3620⟩,⟨⟨Z580,(R Z5136 u84 84),Z580,Z580⟩,⟨Z1640,(R Z5689 u117 117),Z1640,Z1640⟩,⟨Z2649,Z7461,Z2649,Z2649⟩,Z3868⟩,⟨⟨(R u78 Z800 78),(R (R Z5286 u86 86) u114 114),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1834,(R Z5841 u114 114),Z1834,Z1834⟩,⟨(R u57 Z2941 57),(R Z7628 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4254 u26 26) u90 90)⟩⟩,⟨⟨⟨Z141,Z4632,Z141,Z141⟩,⟨(R u71 Z1158 71),(R (R (R Z5406 u26 26) u90 90) u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6830,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3385⟩,⟨⟨(R u1 Z389 1),(R Z4889 u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1461,(R Z5562 u117 117),Z1461,Z1461⟩,⟨(R u107 Z2438 107),Z7153,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3710⟩,⟨⟨(R u78 Z632 78),(R Z5176 u84 84),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u65 Z1701 65),(R Z5716 u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2670,Z7503,Z2670,Z2670⟩,(R Z3931 u102 102)⟩,⟨⟨(R u65 Z854 65),(R (R Z5319 u26 26) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1868 u108 108),Z6719,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z3018,(R Z7688 u28 28),Z3018,Z3018⟩,(R (R Z4286 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4342,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z958,(R (R Z5344 u26 26) u90 90),Z958,Z958⟩,⟨(R Z1947 u54 54),Z6756,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z7765 u28 28) u108 108),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4774 u86 86),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1229 u84 84) u86 86),(R Z5454 u102 102),(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨(R (R u107 Z2238 107) u108 108),Z6862,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,Z3472⟩,⟨⟨(R Z490 u90 90),(R (R (R (R Z5082 u26 26) u84 84) u90 90) u114 114),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1581,(R Z5613 u117 117),Z1581,Z1581⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R Z7253 u28 28) u108 108),(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩,Z3783⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5207 u26 26) u86 86) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1764 u102 102) u114 114),Z5763,(R (R Z1764 u102 102) u114 114),(R (R Z1764 u102 102) u114 114)⟩,⟨Z2825,(R Z7530 u28 28),Z2825,Z2825⟩,(R (R (R Z4125 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4416,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z992 u28 28),(R (R (R Z5363 u26 26) u90 90) u102 102),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u71 Z2018 71),(R Z6789 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z3234 u64 64),(R Z7812 u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4798 u26 26) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1370,(R Z5488 u114 114),Z1370,Z1370⟩,⟨Z2316,Z6957,Z2316,Z2316⟩,Z3575⟩,⟨⟨Z553,(R Z5113 u84 84),Z553,Z553⟩,⟨Z1601,Z5664,Z1601,Z1601⟩,⟨(R Z2585 u54 54),(R Z7401 u28 28),(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3837⟩,⟨⟨(R Z780 u14 14),(R Z5257 u86 86),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1821,Z5818,Z1821,Z1821⟩,⟨(R u120 (R u118 Z2908 118) 120),(R Z7584 u108 108),(R u120 (R u118 Z2908 118) 120),(R u120 (R u118 Z2908 118) 120)⟩,(R (R (R Z4190 u26 26) u86 86) u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4558,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z5391 u26 26) u90 90) u114 114),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u120 Z2075 120),Z6809,(R u120 Z2075 120),(R u120 Z2075 120)⟩,Z3341⟩,⟨⟨(R u7 Z344 7),(R Z4845 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1393,(R Z5521 u102 102),Z1393,Z1393⟩,⟨Z2401,(R Z7078 u108 108),Z2401,Z2401⟩,Z3647⟩,⟨⟨Z589,(R (R Z5143 u84 84) u102 102),Z589,Z589⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5696 u114 114),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2657,Z7489,Z2657,Z2657⟩,Z3876⟩,⟨⟨Z804,(R Z5293 u86 86),Z804,Z804⟩,⟨Z1838,(R (R Z5853 u114 114) u117 117),Z1838,Z1838⟩,⟨(R u57 Z2946 57),Z7641,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4262 u26 26) u90 90)⟩⟩,⟨⟨⟨Z164,Z4654,Z164,Z164⟩,⟨(R u71 Z1167 71),(R (R Z5411 u26 26) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2151,Z6834,Z2151,Z2151⟩,Z3412⟩,⟨⟨(R u65 Z418 65),(R (R (R (R Z5057 u26 26) u84 84) u86 86) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1471 u30 30),(R Z5576 u114 114),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u107 Z2444 107),Z7195,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3735⟩,⟨⟨(R u78 Z680 78),(R (R Z5182 u84 84) u114 114),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1713,(R (R Z5728 u102 102) u117 117),Z1713,Z1713⟩,⟨Z2680,Z7510,Z2680,Z2680⟩,(R (R Z3988 u26 26) u90 90)⟩,⟨⟨Z877,(R (R (R Z5323 u26 26) u90 90) u117 117),Z877,Z877⟩,⟨Z1874,(R Z6727 u108 108),Z1874,Z1874⟩,⟨(R u57 Z3029 57),(R Z7708 u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R (R Z4291 u26 26) u90 90) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4362,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z967 u84 84),(R (R (R Z5348 u26 26) u90 90) u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1986 7),Z6762,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z3119 u122 122) u128 128),(R Z7772 u108 108),(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z4784 u26 26) u90 90),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u57 Z1254 57),(R (R Z5460 u102 102) u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2253,(R Z6870 u108 108),Z2253,Z2253⟩,Z3505⟩,⟨⟨(R Z519 u43 43),(R (R (R Z5087 u26 26) u84 84) u90 90),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1585,(R Z5642 u114 114),Z1585,Z1585⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),Z7267,(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩,Z3801⟩,⟨⟨(R u71 Z745 71),(R (R Z5224 u86 86) u102 102),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1788,(R Z5768 u114 114),Z1788,Z1788⟩,⟨(R Z2848 u56 56),Z7544,(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R Z4130 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4471 u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1023,(R (R (R Z5368 u26 26) u90 90) u102 102),Z1023,Z1023⟩,⟨(R u71 Z2023 71),(R Z6796 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7823 u108 108),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z332 71),Z4816,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1375,Z5493,Z1375,Z1375⟩,⟨Z2332,(R Z6982 u28 28),Z2332,Z2332⟩,Z3593⟩,⟨⟨Z561,(R Z5122 u84 84),Z561,Z561⟩,⟨Z1605,Z5670,Z1605,Z1605⟩,⟨Z2632,Z7412,Z2632,Z2632⟩,Z3858⟩,⟨⟨Z790,(R (R Z5266 u86 86) u102 102),Z790,Z790⟩,⟨Z1825,(R (R Z5824 u114 114) u117 117),Z1825,Z1825⟩,⟨(R u120 (R u118 Z2916 118) 120),(R (R Z7593 u28 28) u108 108),(R u120 (R u118 Z2916 118) 120),(R u120 (R u118 Z2916 118) 120)⟩,(R Z4208 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4566 u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5396 u26 26) u90 90),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u57 Z2089 57),(R Z6814 u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3355⟩,⟨⟨(R u71 Z364 71),(R Z4854 u102 102),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1439,(R Z5526 u114 114),Z1439,Z1439⟩,⟨Z2429,Z7096,Z2429,Z2429⟩,Z3668⟩,⟨⟨(R Z597 u108 108),(R (R Z5153 u84 84) u117 117),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u1 Z1669 1),(R Z5704 u117 117),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2661,Z7493,Z2661,Z2661⟩,Z3880⟩,⟨⟨(R u1 Z823 1),(R (R Z5302 u86 86) u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1847,(R (R Z5859 u114 114) u117 117),Z1847,Z1847⟩,⟨(R u121 Z2957 121),Z7654,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R (R Z4271 u26 26) u90 90) u102 102)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4675 u114 114),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u71 Z1174 71),(R Z5420 u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2162,(R Z6841 u28 28),Z2162,Z2162⟩,Z3424⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5067 u84 84) u86 86) u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5583 u117 117),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2455,Z7204,Z2455,Z2455⟩,Z3754⟩,⟨⟨(R (R (R u78 Z701 78) u94 94) u110 110),(R (R (R Z5193 u26 26) u86 86) u90 90),(R (R (R u78 Z701 78) u94 94) u110 110),(R (R (R u78 Z701 78) u94 94) u110 110)⟩,⟨Z1723,(R Z5736 u102 102),Z1723,Z1723⟩,⟨(R u120 Z2697 120),Z7515,(R u120 Z2697 120),(R u120 Z2697 120)⟩,(R Z4006 u102 102)⟩,⟨⟨(R (R (R (R Z912 u84 84) u86 86) u90 90) u114 114),(R (R Z5328 u26 26) u90 90),(R (R (R (R Z912 u84 84) u86 86) u90 90) u114 114),(R (R (R (R Z912 u84 84) u86 86) u90 90) u114 114)⟩,⟨Z1908,Z6735,Z1908,Z1908⟩,⟨(R u121 Z3046 121),(R Z7729 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R (R Z4298 u26 26) u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4384,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z974,(R (R Z5353 u26 26) u90 90),Z974,Z974⟩,⟨(R u7 Z1995 7),(R Z6769 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7787 u108 108),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4788 u26 26) u90 90) u102 102),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1279 121),(R Z5467 u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2257,(R Z6879 u108 108),Z2257,Z2257⟩,Z3515⟩,⟨⟨(R u107 Z535 107),(R Z5092 u84 84),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1590,(R Z5653 u102 102),Z1590,Z1590⟩,⟨(R u57 Z2518 57),Z7276,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3808⟩,⟨⟨(R u71 Z751 71),(R Z5235 u86 86),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u107 Z1799 107),(R Z5777 u114 114),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u120 Z2858 120),Z7554,(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4494,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1070 u86 86),(R (R Z5374 u26 26) u90 90),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2045,Z6800,Z2045,Z2045⟩,⟨Z3317,(R Z7828 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z336 7),Z4830,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1381,(R Z5498 u114 114),Z1381,Z1381⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z6997 u28 28) u108 108),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3615⟩,⟨⟨Z574,(R Z5130 u84 84),Z574,Z574⟩,⟨(R (R Z1630 u30 30) u64 64),Z5682,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2642,Z7437,Z2642,Z2642⟩,Z3862⟩,⟨⟨(R u78 Z796 78),(R Z5272 u86 86),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1829,(R Z5834 u117 117),Z1829,Z1829⟩,⟨(R (R u120 Z2929 120) u128 128),Z7613,(R (R u120 Z2929 120) u128 128),(R (R u120 Z2929 120) u128 128)⟩,(R (R Z4232 u86 86) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4586,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5401 u26 26) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2117 121),Z6821,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3375⟩,⟨⟨(R u71 Z368 71),Z4867,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5536 u102 102) u114 114),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u107 Z2433 107),(R (R Z7133 u28 28) u108 108),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3689⟩,⟨⟨(R Z621 u14 14),(R Z5167 u84 84),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u65 Z1694 65),(R (R Z5711 u102 102) u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2665,(R Z7497 u108 108),Z2665,Z2665⟩,Z3884⟩,⟨⟨(R u65 Z843 65),(R (R Z5314 u26 26) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1857,(R Z6657 u108 108),Z1857,Z1857⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7660,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R (R Z4276 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z192 u84 84),Z4706,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1184,(R Z5437 u114 114),Z1184,Z1184⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z6845 u28 28),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,Z3430⟩,⟨⟨Z455,(R (R (R Z5073 u26 26) u84 84) u90 90),Z455,Z455⟩,⟨Z1553,(R Z5594 u117 117),Z1553,Z1553⟩,⟨Z2467,Z7216,Z2467,Z2467⟩,Z3760⟩,⟨⟨(R u7 Z707 7),(R (R (R (R Z5197 u26 26) u86 86) u90 90) u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1735,(R (R Z5741 u102 102) u114 114),Z1735,Z1735⟩,⟨Z2731,Z7520,Z2731,Z2731⟩,Z4022⟩,⟨⟨(R (R (R (R Z916 u84 84) u86 86) u90 90) u114 114),(R (R Z5333 u26 26) u90 90),(R (R (R (R Z916 u84 84) u86 86) u90 90) u114 114),(R (R (R (R Z916 u84 84) u86 86) u90 90) u114 114)⟩,⟨(R (R Z1922 u102 102) u117 117),Z6741,(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7749 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩,(R (R Z4307 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4330,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z938,(R (R Z5340 u26 26) u90 90),Z938,Z938⟩,⟨Z1933,Z6751,Z1933,Z1933⟩,⟨Z3071,(R (R Z7759 u28 28) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4763 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1205 u56 56),(R Z5448 u114 114),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u107 Z2233 107),Z6858,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3449⟩,⟨⟨(R u78 Z479 78),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1566,(R Z5606 u102 102),Z1566,Z1566⟩,⟨(R Z2479 u64 64),Z7241,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3778⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5203 u26 26) u86 86) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1761 u102 102) u114 114),(R Z5752 u102 102),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨(R Z2743 u54 54),(R Z7526 u28 28),(R Z2743 u54 54),(R Z2743 u54 54)⟩,(R Z4036 u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4402,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z983,(R (R (R Z5359 u26 26) u90 90) u117 117),Z983,Z983⟩,⟨(R u71 Z2012 71),(R Z6783 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3231,(R Z7804 u108 108),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4794 u26 26) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1363 u28 28),(R Z5482 u114 114),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2262,(R Z6949 u28 28),Z2262,Z2262⟩,Z3546⟩,⟨⟨Z548,(R Z5102 u84 84),Z548,Z548⟩,⟨Z1597,(R (R Z5659 u102 102) u117 117),Z1597,Z1597⟩,⟨Z2576,(R Z7360 u28 28),Z2576,Z2576⟩,Z3830⟩,⟨⟨Z776,(R Z5250 u86 86),Z776,Z776⟩,⟨Z1818,(R Z5785 u117 117),Z1818,Z1818⟩,⟨(R Z2877 u117 117),(R Z7578 u28 28),(R Z2877 u117 117),(R Z2877 u117 117)⟩,(R Z4171 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4524 u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1079,(R (R Z5380 u26 26) u90 90),Z1079,Z1079⟩,⟨(R u120 Z2064 120),Z6805,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3328,Z7847,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z341 7),Z4839,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1390,(R Z5515 u114 114),Z1390,Z1390⟩,⟨(R u62 Z2360 62),(R Z7043 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3632⟩,⟨⟨Z583,(R (R Z5138 u84 84) u102 102),Z583,Z583⟩,⟨Z1649,Z5692,Z1649,Z1649⟩,⟨Z2651,Z7469,Z2651,Z2651⟩,Z3873⟩,⟨⟨Z801,(R (R Z5288 u86 86) u117 117),Z801,Z801⟩,⟨Z1835,(R Z5842 u114 114),Z1835,Z1835⟩,⟨(R u57 Z2942 57),(R Z7629 u108 108),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R Z4256 u26 26) u90 90)⟩⟩,⟨⟨⟨Z158,Z4644,Z158,Z158⟩,⟨(R u71 Z1161 71),(R (R (R Z5407 u26 26) u90 90) u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2128 121),Z6831,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3386⟩,⟨⟨(R u1 Z392 1),(R Z4893 u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1464,(R Z5566 u114 114),Z1464,Z1464⟩,⟨(R u107 Z2439 107),(R Z7154 u108 108),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3712⟩,⟨⟨(R u78 Z635 78),(R Z5177 u84 84),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u65 Z1703 65),(R Z5725 u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2674,Z7505,Z2674,Z2674⟩,Z3971⟩,⟨⟨(R u65 Z856 65),(R (R Z5320 u26 26) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1869 u108 108),Z6720,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u57 Z3019 57),(R (R Z7693 u28 28) u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4287 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4350,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z961,(R (R Z5345 u26 26) u90 90),Z961,Z961⟩,⟨(R Z1949 u54 54),Z6757,(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7766 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z247,(R Z4777 u86 86),Z247,Z247⟩,⟨Z1235,(R Z5456 u102 102),Z1235,Z1235⟩,⟨(R (R u107 Z2239 107) u108 108),Z6864,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,Z3489⟩,⟨⟨Z499,(R (R (R Z5083 u26 26) u84 84) u90 90),Z499,Z499⟩,⟨Z1582,Z5616,Z1582,Z1582⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),(R Z7255 u28 28),(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,Z3784⟩,⟨⟨(R u71 Z739 71),(R (R Z5216 u86 86) u114 114),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1765,(R Z5764 u117 117),Z1765,Z1765⟩,⟨Z2836,(R Z7535 u108 108),Z2836,Z2836⟩,(R (R (R Z4126 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4418,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z994 u28 28),(R (R (R Z5365 u26 26) u90 90) u102 102),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u71 Z2019 71),Z6793,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3235 u64 64),(R Z7813 u108 108),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z4800,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1372,Z5489,Z1372,Z1372⟩,⟨Z2318,(R Z6972 u28 28),Z2318,Z2318⟩,Z3579⟩,⟨⟨Z555,(R Z5114 u84 84),Z555,Z555⟩,⟨Z1602,Z5665,Z1602,Z1602⟩,⟨(R Z2586 u54 54),Z7403,(R Z2586 u54 54),(R Z2586 u54 54)⟩,Z3839⟩,⟨⟨(R u78 Z785 78),(R (R Z5258 u86 86) u102 102),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1822,Z5821,Z1822,Z1822⟩,⟨(R u120 Z2910 120),Z7586,(R u120 Z2910 120),(R u120 Z2910 120)⟩,(R (R (R Z4191 u26 26) u86 86) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4560,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1099 u54 54),(R (R Z5392 u26 26) u90 90),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u120 Z2076 120),Z6810,(R u120 Z2076 120),(R u120 Z2076 120)⟩,Z3351⟩,⟨⟨(R u71 Z361 71),Z4847,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1426,Z5522,Z1426,Z1426⟩,⟨Z2404,Z7082,Z2404,Z2404⟩,Z3651⟩,⟨⟨(R Z594 u108 108),(R (R Z5146 u84 84) u102 102),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R Z1657 u128 128),(R Z5698 u117 117),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2658,Z7490,Z2658,Z2658⟩,Z3877⟩,⟨⟨Z809,(R Z5296 u86 86),Z809,Z809⟩,⟨Z1839,(R Z5855 u114 114),Z1839,Z1839⟩,⟨(R u57 Z2948 57),(R Z7646 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4266 u26 26) u90 90)⟩⟩,⟨⟨⟨Z180,(R Z4658 u117 117),Z180,Z180⟩,⟨(R u71 Z1169 71),(R (R (R Z5413 u26 26) u90 90) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2157,(R Z6835 u108 108),Z2157,Z2157⟩,Z3413⟩,⟨⟨(R u65 Z421 65),(R (R Z5058 u84 84) u86 86),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1485,(R Z5577 u117 117),Z1485,Z1485⟩,⟨(R u107 Z2446 107),(R Z7198 u108 108),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3737⟩,⟨⟨(R u78 Z683 78),(R (R Z5183 u84 84) u117 117),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1714,(R Z5730 u102 102),Z1714,Z1714⟩,⟨Z2681,(R Z7512 u28 28),Z2681,Z2681⟩,Z3990⟩,⟨⟨Z883,(R (R Z5325 u26 26) u90 90),Z883,Z883⟩,⟨Z1879,Z6731,Z1879,Z1879⟩,⟨(R u57 Z3031 57),Z7713,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R (R Z4292 u26 26) u90 90) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4366,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z968 u84 84),(R (R Z5350 u26 26) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1987 7),Z6765,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),Z7777,(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4785 u26 26) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1274 121),(R Z5463 u102 102),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2254,(R Z6874 u108 108),Z2254,Z2254⟩,Z3509⟩,⟨⟨Z525,(R Z5088 u84 84),Z525,Z525⟩,⟨Z1586,Z5646,Z1586,Z1586⟩,⟨Z2507,Z7270,Z2507,Z2507⟩,Z3803⟩,⟨⟨(R u71 Z746 71),(R (R Z5231 u86 86) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1791 u43 43),Z5769,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2850 u56 56),Z7547,(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R Z4136 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4474,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1032,(R (R (R (R Z5369 u26 26) u90 90) u102 102) u117 117),Z1032,Z1032⟩,⟨Z2024,Z6797,Z2024,Z2024⟩,⟨(R (R Z3260 u125 125) u128 128),Z7824,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z333 71),Z4819,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1376,(R Z5494 u114 114),Z1376,Z1376⟩,⟨Z2334,(R Z6988 u108 108),Z2334,Z2334⟩,Z3594⟩,⟨⟨Z564,(R Z5126 u84 84),Z564,Z564⟩,⟨Z1606,Z5671,Z1606,Z1606⟩,⟨Z2634,Z7416,Z2634,Z2634⟩,Z3859⟩,⟨⟨Z791,(R (R Z5267 u86 86) u102 102),Z791,Z791⟩,⟨Z1826,(R Z5826 u114 114),Z1826,Z1826⟩,⟨(R u120 (R u118 Z2917 118) 120),(R Z7595 u28 28),(R u120 (R u118 Z2917 118) 120),(R u120 (R u118 Z2917 118) 120)⟩,(R Z4216 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4570,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1132 7),(R (R (R Z5397 u26 26) u90 90) u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2100 57),Z6815,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3357⟩,⟨⟨(R u71 Z365 71),Z4860,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5528 u117 117),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2430,Z7098,Z2430,Z2430⟩,Z3670⟩,⟨⟨(R Z598 u108 108),(R Z5155 u84 84),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u1 Z1672 1),Z5707,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2662,Z7494,Z2662,Z2662⟩,Z3881⟩,⟨⟨(R u1 Z825 1),(R Z5306 u86 86),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1848,(R Z5862 u114 114),Z1848,Z1848⟩,⟨(R u121 Z2961 121),Z7655,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4273 u26 26) u90 90)⟩⟩,⟨⟨⟨Z189,(R Z4686 u114 114),Z189,Z189⟩,⟨(R u71 Z1175 71),(R Z5425 u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2171,(R Z6842 u28 28),Z2171,Z2171⟩,Z3425⟩,⟨⟨(R u65 Z431 65),(R (R Z5068 u84 84) u86 86),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5586,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2458,(R Z7205 u28 28),Z2458,Z2458⟩,Z3756⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R Z5194 u26 26) u86 86) u90 90),(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨Z1724,(R Z5737 u102 102),Z1724,Z1724⟩,⟨(R u120 Z2698 120),Z7516,(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z4010⟩,⟨⟨(R (R (R Z913 u84 84) u86 86) u114 114),(R (R (R Z5329 u26 26) u90 90) u102 102),(R (R (R Z913 u84 84) u86 86) u114 114),(R (R (R Z913 u84 84) u86 86) u114 114)⟩,⟨(R Z1919 u102 102),Z6737,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7736 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,(R (R (R Z4299 u26 26) u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4390,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z976,(R (R Z5355 u26 26) u90 90),Z976,Z976⟩,⟨(R u7 Z1996 7),Z6772,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7796,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4789 u26 26) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1280 121),Z5468,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2258,(R Z6880 u108 108),Z2258,Z2258⟩,Z3519⟩,⟨⟨(R u107 Z538 107),(R Z5095 u84 84),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1591,(R Z5655 u102 102),Z1591,Z1591⟩,⟨(R u57 Z2522 57),(R Z7283 u108 108),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3809⟩,⟨⟨Z758,(R (R Z5236 u86 86) u102 102),Z758,Z758⟩,⟨Z1803,(R Z5778 u114 114),Z1803,Z1803⟩,⟨(R u120 Z2859 120),(R Z7557 u108 108),(R u120 Z2859 120),(R u120 Z2859 120)⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4506,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1072 u86 86) u117 117),(R (R Z5375 u26 26) u90 90),(R (R Z1072 u86 86) u117 117),(R (R Z1072 u86 86) u117 117)⟩,⟨(R Z2053 u56 56),Z6801,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3319,Z7830,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z337 7),Z4831,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1384,Z5502,Z1384,Z1384⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7012 u108 108),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3616⟩,⟨⟨Z575,(R Z5131 u84 84),Z575,Z575⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5683 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2643,(R Z7444 u28 28),Z2643,Z2643⟩,Z3863⟩,⟨⟨(R u78 Z797 78),(R (R Z5273 u86 86) u117 117),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1831,Z5837,Z1831,Z1831⟩,⟨(R u57 Z2938 57),(R Z7614 u108 108),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4235 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4626 u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z5402 u26 26) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2119 121),Z6822,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3380⟩,⟨⟨(R u71 Z369 71),(R Z4877 u114 114),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1445 u84 84),Z5544,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u107 Z2434 107),(R Z7135 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3696⟩,⟨⟨(R u78 Z628 78),(R (R Z5168 u84 84) u117 117),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u65 Z1695 65),(R Z5712 u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2666,Z7499,Z2666,Z2666⟩,Z3885⟩,⟨⟨(R u65 Z849 65),(R (R Z5315 u26 26) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1860,Z6716,Z1860,Z1860⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7663 u108 108),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z4282 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4714 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1187,Z5438,Z1187,Z1187⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z6846 u28 28),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3434⟩,⟨⟨(R Z462 u14 14),(R (R (R Z5074 u26 26) u84 84) u90 90),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1554,(R Z5598 u102 102),Z1554,Z1554⟩,⟨Z2469,Z7218,Z2469,Z2469⟩,Z3762⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5198 u26 26) u86 86) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1740,(R (R Z5742 u102 102) u114 114),Z1740,Z1740⟩,⟨Z2735,Z7521,Z2735,Z2735⟩,(R Z4026 u114 114)⟩,⟨⟨Z917,(R (R (R Z5334 u26 26) u90 90) u114 114),Z917,Z917⟩,⟨(R Z1923 u117 117),Z6743,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z3057 121),(R (R Z7750 u28 28) u108 108),(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R (R Z4308 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4332,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z940,(R (R (R Z5341 u26 26) u90 90) u102 102),Z940,Z940⟩,⟨Z1939,Z6753,Z1939,Z1939⟩,⟨Z3079,(R Z7761 u28 28),Z3079,Z3079⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4768 u26 26) u86 86) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u120 Z1217 120),Z5449,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z6859 u108 108),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,Z3470⟩,⟨⟨Z481,(R (R (R Z5080 u26 26) u84 84) u90 90),Z481,Z481⟩,⟨Z1571,Z5609,Z1571,Z1571⟩,⟨(R Z2480 u64 64),(R Z7248 u28 28),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3780⟩,⟨⟨(R u7 Z725 7),(R (R (R (R Z5204 u26 26) u86 86) u90 90) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1762 u114 114),Z5761,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R Z2744 u54 54),(R (R Z7527 u28 28) u108 108),(R Z2744 u54 54),(R Z2744 u54 54)⟩,Z4042⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4404,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z986,(R (R Z5361 u26 26) u90 90),Z986,Z986⟩,⟨(R u71 Z2013 71),Z6785,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z3232 u64 64),Z7806,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4795 u26 26) u90 90) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1364 u28 28),Z5483,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2295,Z6952,Z2295,Z2295⟩,Z3547⟩,⟨⟨Z550,(R (R Z5109 u84 84) u114 114),Z550,Z550⟩,⟨Z1598,(R Z5661 u102 102),Z1598,Z1598⟩,⟨(R Z2581 u54 54),Z7398,(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3833⟩,⟨⟨Z777,(R Z5253 u86 86),Z777,Z777⟩,⟨Z1819,Z5788,Z1819,Z1819⟩,⟨(R u120 (R u118 Z2905 118) 120),Z7581,(R u120 (R u118 Z2905 118) 120),(R u120 (R u118 Z2905 118) 120)⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4546 u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1082,(R (R Z5381 u26 26) u90 90),Z1082,Z1082⟩,⟨(R u120 Z2073 120),Z6807,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z3333,(R Z7851 u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z342 7),(R Z4843 u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1391,Z5516,Z1391,Z1391⟩,⟨(R u62 Z2362 62),(R Z7049 u108 108),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3642⟩,⟨⟨Z584,(R (R Z5140 u84 84) u102 102),Z584,Z584⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5693 u114 114),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2652,(R Z7470 u108 108),Z2652,Z2652⟩,Z3874⟩,⟨⟨Z802,(R Z5290 u86 86),Z802,Z802⟩,⟨Z1836,Z5846,Z1836,Z1836⟩,⟨(R u57 Z2943 57),(R Z7633 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R Z4258 u26 26) u90 90)⟩⟩,⟨⟨⟨Z161,Z4646,Z161,Z161⟩,⟨(R u71 Z1163 71),(R (R (R Z5408 u26 26) u90 90) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2136,Z6832,Z2136,Z2136⟩,Z3388⟩,⟨⟨(R u1 Z398 1),Z4897,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1469 u30 30),(R Z5572 u114 114),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u107 Z2440 107),(R Z7163 u108 108),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3713⟩,⟨⟨Z651,(R (R Z5178 u84 84) u114 114),Z651,Z651⟩,⟨(R u65 Z1704 65),(R (R Z5726 u102 102) u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2675,Z7506,Z2675,Z2675⟩,(R Z3978 u84 84)⟩,⟨⟨Z859,(R (R (R Z5321 u26 26) u90 90) u114 114),Z859,Z859⟩,⟨(R Z1870 u108 108),Z6723,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u57 Z3020 57),(R Z7695 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4288 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4354 u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z964 u84 84),(R (R (R Z5346 u26 26) u90 90) u114 114),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1981 7),Z6759,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7768 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4778 u86 86) u114 114),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u57 Z1248 57),(R Z5457 u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z6865 u108 108),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,Z3498⟩,⟨⟨Z514,(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),Z514,Z514⟩,⟨Z1583,(R Z5626 u114 114),Z1583,Z1583⟩,⟨(R (R Z2504 u110 110) u128 128),Z7258,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3787⟩,⟨⟨(R u71 Z740 71),(R Z5220 u86 86),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1771,Z5766,Z1771,Z1771⟩,⟨Z2842,Z7539,Z2842,Z2842⟩,(R (R (R Z4127 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4422,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z995 u28 28),(R (R (R Z5366 u26 26) u90 90) u102 102),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u71 Z2021 71),Z6794,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3257,(R Z7814 u108 108),Z3257,Z3257⟩⟩,⟨⟨(R u71 Z330 71),(R Z4802 u102 102),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1373,(R Z5490 u117 117),Z1373,Z1373⟩,⟨Z2319,(R Z6978 u108 108),Z2319,Z2319⟩,Z3589⟩,⟨⟨Z557,(R Z5115 u84 84),Z557,Z557⟩,⟨Z1603,(R Z5666 u114 114),Z1603,Z1603⟩,⟨Z2613,Z7404,Z2613,Z2613⟩,Z3840⟩,⟨⟨(R u78 Z787 78),(R (R Z5260 u86 86) u102 102),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1823,Z5822,Z1823,Z1823⟩,⟨(R u120 Z2911 120),(R Z7588 u28 28),(R u120 Z2911 120),(R u120 Z2911 120)⟩,(R (R (R Z4192 u26 26) u86 86) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4562,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R (R Z5393 u26 26) u90 90) u117 117),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z2078 u102 102),Z6811,(R Z2078 u102 102),(R Z2078 u102 102)⟩,Z3352⟩,⟨⟨(R u71 Z362 71),(R Z4849 u102 102),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1427,Z5524,Z1427,Z1427⟩,⟨(R Z2427 u43 43),Z7084,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3653⟩,⟨⟨(R Z595 u108 108),(R (R Z5151 u84 84) u114 114),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5700,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2659,(R Z7491 u28 28),Z2659,Z2659⟩,Z3878⟩,⟨⟨(R u1 Z814 1),(R Z5297 u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1844,(R Z5856 u114 114),Z1844,Z1844⟩,⟨(R u121 Z2955 121),(R (R Z7648 u28 28) u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4267 u26 26) u90 90)⟩⟩,⟨⟨⟨Z182,Z4666,Z182,Z182⟩,⟨(R u71 Z1171 71),(R (R (R Z5414 u26 26) u90 90) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2159,Z6837,Z2159,Z2159⟩,Z3415⟩,⟨⟨(R u65 Z422 65),(R (R Z5063 u84 84) u86 86),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1487,Z5580,Z1487,Z1487⟩,⟨Z2451,Z7202,Z2451,Z2451⟩,Z3738⟩,⟨⟨(R u78 Z689 78),(R Z5186 u84 84),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1715,(R Z5731 u102 102),Z1715,Z1715⟩,⟨Z2682,Z7513,Z2682,Z2682⟩,Z4000⟩,⟨⟨(R Z888 u26 26),(R (R Z5326 u26 26) u90 90),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1885,Z6733,Z1885,Z1885⟩,⟨(R u57 Z3033 57),(R Z7714 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4294 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4376,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z971,(R (R Z5351 u26 26) u90 90),Z971,Z971⟩,⟨(R u7 Z1990 7),Z6766,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z7778 u108 108),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4786 u26 26) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1276 121),Z5465,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2255,Z6876,Z2255,Z2255⟩,Z3510⟩,⟨⟨(R u107 Z526 107),(R Z5089 u84 84),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1588,(R Z5649 u117 117),Z1588,Z1588⟩,⟨(R u57 Z2509 57),Z7273,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3805⟩,⟨⟨(R u71 Z748 71),(R Z5233 u86 86),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u107 Z1796 107),Z5773,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u120 Z2856 120),(R Z7548 u108 108),(R u120 Z2856 120),(R u120 Z2856 120)⟩,(R Z4138 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4486,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1038,(R (R (R Z5371 u26 26) u90 90) u102 102),Z1038,Z1038⟩,⟨Z2030,Z6798,Z2030,Z2030⟩,⟨(R (R Z3261 u125 125) u128 128),Z7825,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z334,(R Z4820 u114 114),Z334,Z334⟩,⟨Z1378,(R (R Z5495 u114 114) u117 117),Z1378,Z1378⟩,⟨(R (R Z2342 u110 110) u125 125),Z6990,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3613⟩,⟨⟨(R Z572 u28 28),(R (R Z5127 u84 84) u102 102),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5680,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2635,(R Z7419 u108 108),Z2635,Z2635⟩,Z3860⟩,⟨⟨Z794,(R Z5270 u86 86),Z794,Z794⟩,⟨Z1827,(R Z5827 u114 114),Z1827,Z1827⟩,⟨(R u120 (R u118 Z2920 118) 120),Z7605,(R u120 (R u118 Z2920 118) 120),(R u120 (R u118 Z2920 118) 120)⟩,(R Z4222 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4582,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5398 u26 26) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6816,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3372⟩,⟨⟨(R u71 Z366 71),(R Z4862 u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5530,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2431,(R Z7103 u108 108),Z2431,Z2431⟩,Z3675⟩,⟨⟨Z599,(R Z5156 u84 84),Z599,Z599⟩,⟨(R u65 Z1689 65),(R Z5709 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2663,Z7495,Z2663,Z2663⟩,Z3882⟩,⟨⟨(R u1 Z827 1),(R (R Z5308 u86 86) u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1851,(R Z5871 u117 117),Z1851,Z1851⟩,⟨(R u121 Z2962 121),Z7658,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4274 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4688 u114 114),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1177,Z5426,Z1177,Z1177⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),(R Z6843 u28 28),(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,Z3427⟩,⟨⟨Z440,(R (R (R Z5069 u84 84) u86 86) u117 117),Z440,Z440⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5587 u102 102),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2459,Z7207,Z2459,Z2459⟩,Z3758⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R Z5195 u26 26) u86 86) u90 90),(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨Z1726,(R (R Z5738 u102 102) u114 114),Z1726,Z1726⟩,⟨Z2700,Z7517,Z2700,Z2700⟩,Z4012⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z5330 u26 26) u90 90),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z6738 u28 28),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u121 Z3048 121),(R (R Z7737 u28 28) u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R (R Z4300 u26 26) u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4392,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z977,(R (R Z5356 u26 26) u90 90),Z977,Z977⟩,⟨(R u7 Z1997 7),Z6779,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7798,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4791 u26 26) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1282 u90 90),(R Z5469 u117 117),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2259,Z6918,Z2259,Z2259⟩,Z3528⟩,⟨⟨Z540,(R (R Z5098 u84 84) u117 117),Z540,Z540⟩,⟨Z1592,(R Z5656 u102 102),Z1592,Z1592⟩,⟨(R u121 Z2547 121),Z7308,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3823⟩,⟨⟨Z764,(R Z5240 u86 86),Z764,Z764⟩,⟨(R u107 Z1805 107),Z5781,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u120 Z2860 120),(R Z7561 u108 108),(R u120 Z2860 120),(R u120 Z2860 120)⟩,(R (R Z4166 u84 84) u114 114)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4510,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1073 u86 86) u117 117),(R (R (R Z5376 u26 26) u90 90) u114 114),(R (R Z1073 u86 86) u117 117),(R (R Z1073 u86 86) u117 117)⟩,⟨(R Z2054 u56 56),(R Z6802 u108 108),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3322,(R Z7843 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z338 7),(R Z4834 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1386,(R Z5504 u117 117),Z1386,Z1386⟩,⟨(R u62 Z2351 62),Z7038,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3618⟩,⟨⟨Z577,(R (R Z5132 u84 84) u114 114),Z577,Z577⟩,⟨Z1637,Z5685,Z1637,Z1637⟩,⟨Z2647,(R (R Z7449 u28 28) u108 108),Z2647,Z2647⟩,Z3864⟩,⟨⟨(R u78 Z798 78),(R Z5275 u86 86),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1832,(R Z5838 u114 114),Z1832,Z1832⟩,⟨(R u57 Z2939 57),Z7616,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4240 u86 86) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4628 u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5403 u26 26) u90 90) u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6825 u108 108),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3382⟩,⟨⟨(R u71 Z370 71),Z4884,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5545 u114 114),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2435,Z7145,Z2435,Z2435⟩,Z3707⟩,⟨⟨(R u78 Z629 78),(R (R Z5172 u84 84) u114 114),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u65 Z1698 65),(R (R Z5713 u102 102) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2668,Z7500,Z2668,Z2668⟩,Z3886⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5316 u26 26) u90 90) u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1865 u108 108),Z6717,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7665,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4283 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4716 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1193,Z5441,Z1193,Z1193⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z6849,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,Z3443⟩,⟨⟨Z470,(R (R (R Z5075 u26 26) u84 84) u90 90),Z470,Z470⟩,⟨Z1557,(R Z5600 u102 102),Z1557,Z1557⟩,⟨(R Z2475 u64 64),Z7220,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3763⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5200 u26 26) u86 86) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1753,(R Z5745 u102 102),Z1753,Z1753⟩,⟨Z2738,(R Z7522 u28 28),Z2738,Z2738⟩,(R Z4028 u114 114)⟩,⟨⟨Z922,(R (R Z5335 u26 26) u90 90),Z922,Z922⟩,⟨Z1925,(R Z6744 u108 108),Z1925,Z1925⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7752 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,(R (R Z4310 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4338,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z943,(R (R Z5342 u26 26) u90 90),Z943,Z943⟩,⟨(R Z1945 u54 54),(R Z6754 u28 28),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R Z3092 u64 64),(R (R Z7764 u28 28) u108 108),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4771 u86 86),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u120 Z1228 120),Z5452,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R (R u107 Z2237 107) u108 108),Z6861,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,Z3471⟩,⟨⟨(R u78 Z484 78),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1580,(R Z5611 u114 114),Z1580,Z1580⟩,⟨Z2489,(R Z7250 u28 28),Z2489,Z2489⟩,Z3782⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5206 u26 26) u86 86) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1763 u102 102) u114 114),(R Z5762 u114 114),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨Z2745,(R Z7529 u28 28),Z2745,Z2745⟩,Z4046⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4408 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z989,(R (R Z5362 u26 26) u90 90),Z989,Z989⟩,⟨(R u71 Z2016 71),Z6786,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z3233 u64 64),(R Z7808 u108 108),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4797 u26 26) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1368,(R Z5484 u117 117),Z1368,Z1368⟩,⟨Z2310,(R Z6955 u108 108),Z2310,Z2310⟩,Z3572⟩,⟨⟨Z551,(R Z5110 u84 84),Z551,Z551⟩,⟨Z1600,(R Z5662 u102 102),Z1600,Z1600⟩,⟨(R Z2582 u54 54),Z7400,(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3835⟩,⟨⟨(R Z779 u14 14),(R Z5256 u86 86),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1820,(R Z5817 u114 114),Z1820,Z1820⟩,⟨(R u120 (R u118 Z2907 118) 120),Z7583,(R u120 (R u118 Z2907 118) 120),(R u120 (R u118 Z2907 118) 120)⟩,(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4548 u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1088,(R (R Z5390 u26 26) u90 90),Z1088,Z1088⟩,⟨Z2074,(R Z6808 u28 28),Z2074,Z2074⟩,Z3339⟩,⟨⟨(R u7 Z343 7),Z4844,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1392,Z5519,Z1392,Z1392⟩,⟨(R u62 Z2365 62),Z7075,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3645⟩,⟨⟨Z586,(R (R (R Z5142 u84 84) u102 102) u114 114),Z586,Z586⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z5694 u114 114) u117 117),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2655,Z7472,Z2655,Z2655⟩,Z3875⟩,⟨⟨Z803,(R (R Z5292 u86 86) u114 114),Z803,Z803⟩,⟨Z1837,Z5852,Z1837,Z1837⟩,⟨(R u57 Z2945 57),(R Z7639 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4260 u26 26) u90 90)⟩⟩,⟨⟨⟨Z162,(R Z4650 u114 114),Z162,Z162⟩,⟨(R u71 Z1165 71),(R (R Z5410 u26 26) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2147,Z6833,Z2147,Z2147⟩,Z3390⟩,⟨⟨(R u65 Z415 65),(R Z4899 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1470 u30 30),(R (R Z5573 u114 114) u117 117),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2441,(R Z7192 u28 28),Z2441,Z2441⟩,Z3733⟩,⟨⟨(R u78 Z679 78),(R (R (R Z5179 u84 84) u114 114) u117 117),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1712,(R Z5727 u102 102),Z1712,Z1712⟩,⟨Z2676,(R Z7508 u108 108),Z2676,Z2676⟩,(R (R Z3986 u26 26) u90 90)⟩,⟨⟨Z871,(R (R Z5322 u26 26) u90 90),Z871,Z871⟩,⟨Z1871,Z6724,Z1871,Z1871⟩,⟨(R u57 Z3022 57),Z7705,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R (R Z4290 u26 26) u90 90) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4356 u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z966 u84 84),(R (R Z5347 u26 26) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1984 7),(R Z6760 u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z3118 u108 108) u122 122) u128 128),Z7769,(R (R (R Z3118 u108 108) u122 122) u128 128),(R (R (R Z3118 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4782 u86 86),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u57 Z1253 57),(R (R Z5458 u102 102) u114 114),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u107 Z2241 107),Z6867,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3503⟩,⟨⟨(R Z515 u43 43),(R (R (R Z5086 u26 26) u84 84) u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1584,(R Z5638 u114 114),Z1584,Z1584⟩,⟨(R (R Z2505 u108 108) u128 128),Z7264,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,Z3789⟩,⟨⟨(R u71 Z742 71),(R Z5221 u86 86),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1787 u43 43),Z5767,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2843,(R Z7542 u108 108),Z2843,Z2843⟩,(R (R (R Z4128 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4469 u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z996 u28 28),(R (R (R (R Z5367 u26 26) u90 90) u102 102) u114 114),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u71 Z2022 71),Z6795,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7817,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z331 71),Z4813,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1374,Z5492,Z1374,Z1374⟩,⟨Z2320,Z6980,Z2320,Z2320⟩,Z3591⟩,⟨⟨Z559,(R (R Z5121 u84 84) u114 114),Z559,Z559⟩,⟨Z1604,(R Z5668 u117 117),Z1604,Z1604⟩,⟨Z2618,(R Z7407 u108 108),Z2618,Z2618⟩,Z3854⟩,⟨⟨(R u78 Z788 78),(R (R Z5261 u86 86) u102 102),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1824,(R Z5823 u114 114),Z1824,Z1824⟩,⟨(R u120 Z2914 120),(R Z7590 u28 28),(R u120 Z2914 120),(R u120 Z2914 120)⟩,(R Z4206 u86 86)⟩⟩,⟨⟨⟨Z88,Z4564,Z88,Z88⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5395 u26 26) u90 90),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2083,Z6813,Z2083,Z2083⟩,Z3353⟩,⟨⟨(R u71 Z363 71),(R (R Z4853 u102 102) u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1430,Z5525,Z1430,Z1430⟩,⟨(R u107 Z2428 107),Z7093,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3658⟩,⟨⟨(R Z596 u108 108),(R Z5152 u84 84),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u1 Z1663 1),(R Z5703 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2660,Z7492,Z2660,Z2660⟩,Z3879⟩,⟨⟨(R u1 Z817 1),(R (R Z5298 u86 86) u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1845,(R (R Z5858 u114 114) u117 117),Z1845,Z1845⟩,⟨(R u121 Z2956 121),(R Z7650 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R (R Z4269 u26 26) u90 90) u102 102)⟩⟩,⟨⟨⟨Z185,Z4670,Z185,Z185⟩,⟨(R u71 Z1172 71),(R (R Z5417 u26 26) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2161,(R Z6839 u28 28),Z2161,Z2161⟩,Z3422⟩,⟨⟨(R u65 Z424 65),(R (R Z5066 u84 84) u86 86),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5582 u117 117),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2454,Z7203,Z2454,Z2454⟩,Z3739⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z5192 u84 84),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1720,(R (R Z5732 u102 102) u114 114),Z1720,Z1720⟩,⟨Z2686,Z7514,Z2686,Z2686⟩,Z4002⟩,⟨⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R (R Z5327 u26 26) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨Z1894,Z6734,Z1894,Z1894⟩,⟨(R u121 Z3045 121),(R Z7723 u108 108),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R (R (R Z4297 u26 26) u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4382,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z973,(R (R (R Z5352 u26 26) u90 90) u102 102),Z973,Z973⟩,⟨(R u7 Z1993 7),Z6768,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7785,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4787 u26 26) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1277 121),Z5466,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2256,(R Z6878 u108 108),Z2256,Z2256⟩,Z3512⟩,⟨⟨(R u107 Z529 107),(R (R Z5091 u84 84) u102 102),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1589,Z5652,Z1589,Z1589⟩,⟨(R u57 Z2512 57),(R Z7274 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3806⟩,⟨⟨(R u71 Z749 71),(R Z5234 u86 86),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1797,(R Z5774 u114 114),Z1797,Z1797⟩,⟨(R u120 Z2857 120),(R Z7553 u108 108),(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R Z4142 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4490 u114 114),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1046,(R (R (R Z5372 u26 26) u90 90) u102 102),Z1046,Z1046⟩,⟨Z2041,Z6799,Z2041,Z2041⟩,⟨(R Z3263 u125 125),(R Z7827 u108 108),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u7 Z335 7),Z4828,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1379,(R Z5497 u114 114),Z1379,Z1379⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6992 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3614⟩,⟨⟨Z573,(R Z5128 u84 84),Z573,Z573⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5681 u114 114),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2637,Z7427,Z2637,Z2637⟩,Z3861⟩,⟨⟨(R u78 Z795 78),(R (R Z5271 u86 86) u114 114),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1828,(R Z5833 u117 117),Z1828,Z1828⟩,⟨(R u120 Z2923 120),(R Z7608 u108 108),(R u120 Z2923 120),(R u120 Z2923 120)⟩,(R Z4226 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4584,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z5399 u26 26) u90 90) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2115 121),Z6818,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3373⟩,⟨⟨(R u71 Z367 71),Z4863,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1443 u90 90),Z5531,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u107 Z2432 107),(R Z7128 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3677⟩,⟨⟨(R Z620 u14 14),(R (R Z5166 u84 84) u114 114),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u65 Z1692 65),(R Z5710 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2664,Z7496,Z2664,Z2664⟩,Z3883⟩,⟨⟨(R u65 Z840 65),(R Z5312 u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1854,Z6611,Z1854,Z1854⟩,⟨(R u121 Z2963 121),Z7659,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4275 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z4695 u117 117),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1182,Z5429,Z1182,Z1182⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R Z6844 u28 28) u108 108),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,Z3428⟩,⟨⟨Z444,(R (R Z5071 u84 84) u86 86),Z444,Z444⟩,⟨(R Z1499 u125 125),(R Z5592 u114 114),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2461,(R Z7211 u108 108),Z2461,Z2461⟩,Z3759⟩,⟨⟨(R (R (R u78 Z704 78) u94 94) u110 110),(R (R (R Z5196 u26 26) u86 86) u90 90),(R (R (R u78 Z704 78) u94 94) u110 110),(R (R (R u78 Z704 78) u94 94) u110 110)⟩,⟨Z1729,(R (R (R Z5739 u102 102) u114 114) u117 117),Z1729,Z1729⟩,⟨(R u120 Z2709 120),(R Z7518 u108 108),(R u120 Z2709 120),(R u120 Z2709 120)⟩,Z4018⟩,⟨⟨(R (R (R Z915 u86 86) u90 90) u114 114),(R (R Z5332 u26 26) u90 90),(R (R (R Z915 u86 86) u90 90) u114 114),(R (R (R Z915 u86 86) u90 90) u114 114)⟩,⟨(R (R Z1921 u102 102) u117 117),Z6740,(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R u121 Z3055 121),(R (R Z7744 u28 28) u108 108),(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R (R Z4306 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4394,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z980,(R (R (R Z5357 u26 26) u90 90) u114 114),Z980,Z980⟩,⟨(R u71 Z2007 71),Z6780,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64),(R Z7799 u108 108),(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4792 u26 26) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1341,Z5471,Z1341,Z1341⟩,⟨Z2260,Z6926,Z2260,Z2260⟩,Z3534⟩,⟨⟨Z546,(R Z5100 u84 84),Z546,Z546⟩,⟨Z1594,(R (R Z5657 u102 102) u114 114),Z1594,Z1594⟩,⟨(R u121 Z2548 121),Z7309,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3824⟩,⟨⟨Z765,(R (R Z5247 u86 86) u102 102),Z765,Z765⟩,⟨(R u107 Z1808 107),Z5782,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2868,(R Z7563 u108 108),Z2868,Z2868⟩,(R Z4169 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4514 u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1074 u86 86) u117 117),(R (R Z5377 u26 26) u90 90),(R (R Z1074 u86 86) u117 117),(R (R Z1074 u86 86) u117 117)⟩,⟨Z2061,Z6803,Z2061,Z2061⟩,⟨Z3326,(R Z7844 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z339 7),Z4837,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1388,(R Z5505 u117 117),Z1388,Z1388⟩,⟨(R u62 Z2354 62),Z7039,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3619⟩,⟨⟨Z578,(R Z5133 u84 84),Z578,Z578⟩,⟨Z1638,(R Z5687 u114 114),Z1638,Z1638⟩,⟨Z2648,(R Z7451 u28 28),Z2648,Z2648⟩,Z3866⟩,⟨⟨(R u78 Z799 78),(R Z5276 u86 86),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1833,(R (R Z5839 u114 114) u117 117),Z1833,Z1833⟩,⟨(R u57 Z2940 57),(R Z7623 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4248 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4630,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1149 7),(R (R (R (R Z5404 u26 26) u90 90) u114 114) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6829 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3384⟩,⟨⟨Z386,Z4888,Z386,Z386⟩,⟨Z1447,(R Z5560 u114 114),Z1447,Z1447⟩,⟨Z2437,(R Z7148 u108 108),Z2437,Z2437⟩,Z3708⟩,⟨⟨(R u78 Z631 78),(R Z5173 u84 84),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u65 Z1700 65),(R Z5715 u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2669,(R Z7502 u28 28),Z2669,Z2669⟩,Z3895⟩,⟨⟨(R u65 Z853 65),(R (R Z5317 u26 26) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1867,Z6718,Z1867,Z1867⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7669 u108 108),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4284 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4752 u26 26) u84 84) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1196,Z5444,Z1196,Z1196⟩,⟨(R u107 Z2226 107),(R Z6852 u108 108),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3446⟩,⟨⟨(R u78 Z473 78),(R (R (R Z5076 u26 26) u84 84) u90 90),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1560,(R (R Z5602 u102 102) u114 114),Z1560,Z1560⟩,⟨(R Z2477 u64 64),(R Z7223 u108 108),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3775⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5201 u26 26) u86 86) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1759 u102 102) u114 114),(R Z5746 u102 102),(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,⟨(R Z2740 u54 54),(R Z7523 u28 28),(R Z2740 u54 54),(R Z2740 u54 54)⟩,Z4030⟩,⟨⟨Z926,(R (R (R Z5336 u26 26) u90 90) u117 117),Z926,Z926⟩,⟨Z1928,Z6749,Z1928,Z1928⟩,⟨(R u121 Z3059 121),(R (R Z7755 u28 28) u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4316⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24161 ok24161)
