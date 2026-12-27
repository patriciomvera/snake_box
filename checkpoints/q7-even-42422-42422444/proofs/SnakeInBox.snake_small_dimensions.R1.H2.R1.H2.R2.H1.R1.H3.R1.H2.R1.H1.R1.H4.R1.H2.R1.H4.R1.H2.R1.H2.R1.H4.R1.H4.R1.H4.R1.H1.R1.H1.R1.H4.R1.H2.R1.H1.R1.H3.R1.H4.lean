import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s30359 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 119858848161882) (lf 90117) (lf 90117)) (node (lf 1351717) (lf 125356809289828) (lf 1351717) (lf 1351717)) (node (lf 113813212455107) (lf 6272586616372495335436) (lf 113813212455107) (lf 113813212455107)) (lf 69826438291503)) (node (node (lf 1206973497100812292) (lf 1053965465221333003) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 10994736874783047434250) (lf 1080966177365033014) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 123709085556881) (lf 127556100014100) (lf 123709085556881) (lf 123709085556881)) (lf 16577781975)) (node (node (lf 7674638256168252833928) (lf 8855401009271242670104) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12550856883) (lf 9150666041026793046100) (lf 12550856883) (lf 12550856883)) (node (lf 1794139) (lf 828753601639006240) (lf 1794139) (lf 1794139)) (lf 3162395)) (node (node (lf 120407060603027) (lf 119858848432218) (lf 120407060603027) (lf 120407060603027)) (node (lf 516145) (lf 5903633718300100444168) (lf 516145) (lf 516145)) (node (lf 15772442819) (lf 891817192172601406) (lf 15772442819) (lf 15772442819)) (lf 3391851))) (node (node (node (lf 1204363) (lf 1053942375476805643) (lf 1204363) (lf 1204363)) (node (lf 15369412773) (lf 1008922876843917396) (lf 15369412773) (lf 15369412773)) (node (lf 44535388921869) (lf 7010528436916257636364) (lf 44535388921869) (lf 44535388921869)) (lf 9372026984762365821102)) (node (node (lf 7527046280383705464964) (lf 102265051611160) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8633913991695749628042) (lf 1144026468021420108) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14295916691) (lf 6494001593950499291158) (lf 14295916691) (lf 14295916691)) (lf 17114783983)) (node (node (lf 1237015) (lf 12081004700) (lf 1237015) (lf 1237015)) (node (lf 105015642841239) (lf 8855446081551400173658) (lf 105015642841239) (lf 105015642841239)) (node (lf 1826911) (lf 1044943975939096608) (lf 1826911) (lf 1826911)) (lf 3162411)) (node (node (lf 2214846491) (lf 123157785968736) (lf 2214846491) (lf 2214846491)) (node (lf 15235375299) (lf 828747002958528520) (lf 15235375299) (lf 15235375299)) (node (lf 61029808365607) (lf 936859785516154954) (lf 61029808365607) (lf 61029808365607)) (lf 3424633))) (node (node (node (lf 4630814725) (lf 1144026463994478603) (lf 4630814725) (lf 4630814725)) (node (lf 15503581351) (lf 1026940573888315482) (lf 15503581351) (lf 15503581351)) (node (lf 1695823) (lf 7453367388276404027404) (lf 1695823) (lf 1695823)) (lf 132506789224625)) (node (node (lf 1695889) (lf 918833290231250968) (lf 1695889) (lf 1695889)) (node (lf 7449468971) (lf 9150539935839179931724) (lf 7449468971) (lf 7449468971)) (node (lf 6376054807) (lf 7305766419586253045782) (lf 6376054807) (lf 6376054807)) (lf 3162371)) (node (node (lf 7896026202252887867526) (lf 128654941323370) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 136901614297241) (lf 8855491123045232099428) (lf 136901614297241) (lf 136901614297241)) (node (lf 140202699612319) (lf 8191147093527231856678) (lf 140202699612319) (lf 140202699612319)) (lf 3293511)) (node (node (lf 14966579355) (lf 1117009267364134996) (lf 14966579355) (lf 14966579355)) (node (lf 125907840311429) (lf 891813890416492552) (lf 125907840311429) (lf 125907840311429)) (node (lf 9076870067985174806694) (lf 7674755366246876266558) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 98966248185880))) (node (node (node (lf 1630343) (lf 1035945571099918422) (lf 1630343) (lf 1630343)) (node (lf 11879620745) (lf 1053968768722354278) (lf 11879620745) (lf 11879620745)) (node (lf 16040714443) (lf 101165136265236) (lf 16040714443) (lf 16040714443)) (lf 8121147495)) (node (node (lf 2214731785) (lf 963872585039921176) (lf 2214731785) (lf 2214731785)) (node (lf 7583703087) (lf 9150548947436481200212) (lf 7583703087) (lf 7583703087)) (node (lf 794711) (lf 7231889373497756303386) (lf 794711) (lf 794711)) (lf 3293453)) (node (node (lf 101715094462601) (lf 963886878959517780) (lf 101715094462601) (lf 101715094462601)) (node (lf 4228309023) (lf 675614712372822024) (lf 4228309023) (lf 4228309023)) (node (lf 123710025113761) (lf 891813892698193962) (lf 123710025113761) (lf 123710025113761)) (lf 3490139)) (node (node (lf 1008894837821472912) (lf 102266796671030) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1035945575865442438) (lf 8191246156226359771144) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 131407411962059) (lf 1071984267951456326) (lf 131407411962059) (lf 131407411962059)) (lf 116559775956999)))) (node (node (node (node (lf 548875) (lf 126455917625355) (lf 548875) (lf 548875)) (node (lf 1315106069256880132) (lf 136351925567608) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 129206375243971) (lf 7453178237092054122508) (lf 129206375243971) (lf 129206375243971)) (lf 132507192090831)) (node (node (lf 1207006482449645572) (lf 1117015861950873696) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 102816082665643) (lf 8634040096878999814198) (lf 102816082665643) (lf 102816082665643)) (node (lf 1080978823360118928) (lf 127556636950548) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 2039929)) (node (node (lf 1812127763) (lf 9371927857734559154200) (lf 1812127763) (lf 1812127763)) (node (lf 12550824083) (lf 9150566962934502342742) (lf 12550824083) (lf 12550824083)) (node (lf 1558297154224209946) (lf 855785095008075808) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3211553)) (node (node (lf 120409073868947) (lf 128654941454442) (lf 120409073868947) (lf 120409073868947)) (node (lf 175926021586976) (lf 6493929528659879837704) (lf 175926021586976) (lf 175926021586976)) (node (lf 195719848542276) (lf 1071961177267748926) (lf 195719848542276) (lf 195719848542276)) (lf 3162479))) (node (node (node (lf 1597587) (lf 119859250413579) (lf 1597587) (lf 1597587)) (node (lf 125905692565637) (lf 1080980470881976404) (lf 125905692565637) (lf 125905692565637)) (node (lf 12248998395249496195084) (lf 8191120057635816423436) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 62129856716849)) (node (node (lf 253969) (lf 1053928084913078296) (lf 253969) (lf 253969)) (node (lf 792728653582860428) (lf 1144031965579558998) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698569923) (lf 6494019608349008805910) (lf 14698569923) (lf 14698569923)) (lf 140204310388959)) (node (node (lf 84023517546408279848181766) (lf 117659288174678) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 135801968320663) (lf 9372026973210245202010) (lf 135801968320663) (lf 135801968320663)) (node (lf 69825364451415) (lf 828753601907441700) (lf 69825364451415) (lf 69825364451415)) (lf 3326251)) (node (node (lf 2080595991) (lf 131953878990960) (lf 2080595991) (lf 2080595991)) (node (lf 55530505150531) (lf 1044919785072312328) (lf 55530505150531) (lf 55530505150531)) (node (lf 128108608643271) (lf 1071978769453793374) (lf 128108608643271) (lf 128108608643271)) (lf 3187075))) (node (node (node (lf 11074117765) (lf 1008922873824018516) (lf 11074117765) (lf 11074117765)) (node (lf 8486322024707295297670) (lf 1117012566435889242) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449747535) (lf 1044943974596919308) (lf 7449747535) (lf 7449747535)) (lf 974931)) (node (node (lf 1302663) (lf 1008905282778824728) (lf 1302663) (lf 1302663)) (node (lf 11879702699) (lf 9371909871923351961676) (lf 11879702699) (lf 11879702699)) (node (lf 118211661586583) (lf 7305793441184017317910) (lf 118211661586583) (lf 118211661586583)) (lf 3293443)) (node (node (lf 18143619768341) (lf 102266796474422) (lf 18143619768341) (lf 18143619768341)) (node (lf 16711622809) (lf 9150666050922397696102) (lf 16711622809) (lf 16711622809)) (node (lf 8265145767599913156766) (lf 909828290939273254) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3342667)) (node (node (lf 8191210140627843104918) (lf 1026938374328189014) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1026932878448541828) (lf 127555697967112) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16175145191) (lf 8781587032269226901566) (lf 16175145191) (lf 16175145191)) (lf 1116976279532273688))) (node (node (node (lf 10268844169) (lf 1117010364392734806) (lf 10268844169) (lf 10268844169)) (node (lf 12416589961) (lf 1080992565509881962) (lf 12416589961) (lf 12416589961)) (node (lf 8781650092566125297862) (lf 1071939182068416532) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 8523800663)) (node (node (lf 5436088337) (lf 7896125281440327368728) (lf 5436088337) (lf 5436088337)) (node (lf 132503030849709) (lf 8634085149367948017748) (lf 132503030849709) (lf 132503030849709)) (node (lf 712729) (lf 8191120065332397817882) (lf 712729) (lf 712729)) (lf 3244303)) (node (node (lf 101165808427158) (lf 1117009266290393172) (lf 101165808427158) (lf 101165808427158)) (node (lf 105015911309487) (lf 747672307484491784) (lf 105015911309487) (lf 105015911309487)) (node (lf 1859683) (lf 8191264189316566958122) (lf 1859683) (lf 1859683)) (lf 3408225)) (node (node (lf 2885984291) (lf 981884786405228598) (lf 2885984291) (lf 2885984291)) (node (lf 4765294601) (lf 1044949471886704648) (lf 4765294601) (lf 4765294601)) (node (lf 130857656139978) (lf 1071984269562069086) (lf 130857656139978) (lf 130857656139978)) (lf 128654404042763)))) (node (node (node (node (lf 1106053) (lf 128654941184106) (lf 1106053) (lf 1106053)) (node (lf 15369281699) (lf 981896881033134156) (lf 15369281699) (lf 15369281699)) (node (lf 129207314768067) (lf 7010483400919983849484) (lf 129207314768067) (lf 129207314768067)) (lf 131407411994831)) (node (node (lf 112710479126669) (lf 1144039658134208523) (lf 112710479126669) (lf 112710479126669)) (node (lf 129205167038635) (lf 9371927874227233570870) (lf 129205167038635) (lf 129205167038635)) (node (lf 1728595) (lf 6493947550754970746902) (lf 1728595) (lf 1728595)) (lf 16712016057)) (node (node (lf 14161207443) (lf 9150593950447406153752) (lf 14161207443) (lf 14161207443)) (node (lf 12349513906) (lf 8855446079352376918102) (lf 12349513906) (lf 12349513906)) (node (lf 122610245066907) (lf 127555698163744) (lf 122610245066907) (lf 122610245066907)) (lf 3195173)) (node (node (lf 8043618172539877081226) (lf 102266796605494) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 13356277955) (lf 7453160220494521352200) (lf 13356277955) (lf 13356277955)) (node (lf 125909316706469) (lf 999906881764573252) (lf 125909316706469) (lf 125909316706469)) (lf 3441009))) (node (node (node (lf 872488965) (lf 131953878499339) (lf 872488965) (lf 872488965)) (node (lf 10846928735012479320070) (lf 1008923976355545174) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114912724082885) (lf 891813890684928012) (lf 114912724082885) (lf 114912724082885)) (lf 202317723467824)) (node (node (lf 647179) (lf 963864888458526744) (lf 647179) (lf 647179)) (node (lf 96768634421388) (lf 1144039662160953444) (lf 96768634421388) (lf 96768634421388)) (node (lf 5704818709) (lf 7231916392896497319958) (lf 5704818709) (lf 5704818709)) (lf 1148553160883421374)) (node (node (lf 100615985504407) (lf 12483723420) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076626847213796245654) (lf 8634112177562782056544) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123710025195727) (lf 936849888569327652) (lf 123710025195727) (lf 123710025195727)) (lf 3359031)) (node (node (lf 6375596055) (lf 1008918478260535372) (lf 6375596055) (lf 6375596055)) (node (lf 6778691653) (lf 1044923083607244808) (lf 6778691653) (lf 6778691653)) (node (lf 131407143526567) (lf 7674728344649111994430) (lf 131407143526567) (lf 131407143526567)) (lf 3383707))) (node (node (node (lf 1105927) (lf 1144030862041055239) (lf 1105927) (lf 1105927)) (node (lf 15637733541) (lf 1053965470187470944) (lf 15637733541) (lf 15637733541)) (node (lf 6375989319) (lf 8781559983183671934988) (lf 6375989319) (lf 6375989319)) (lf 2023635)) (node (node (lf 1695903) (lf 1080962876816883736) (lf 1695903) (lf 1695903)) (node (lf 11745452199) (lf 9150611993433217990732) (lf 11745452199) (lf 11745452199)) (node (lf 1108007568553951382) (lf 1044943975268007958) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3178761)) (node (node (lf 2214797335) (lf 131953878859888) (lf 2214797335) (lf 2214797335)) (node (lf 105015911211163) (lf 9372063014101892137072) (lf 105015911211163) (lf 105015911211163)) (node (lf 9371950412022486253726) (lf 1071957877524906022) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3490125)) (node (node (lf 88521357631641) (lf 1026940573351444570) (lf 88521357631641) (lf 88521357631641)) (node (lf 6912860231) (lf 7674701293364533772296) (lf 6912860231) (lf 6912860231)) (node (lf 16712081641) (lf 1044943978355015748) (lf 16712081641) (lf 16712081641)) (lf 12080873611))) (node (node (node (lf 221195) (lf 1053962166686400523) (lf 221195) (lf 221195)) (node (lf 828759099600830600) (lf 1144046258828066928) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 7583965261) (lf 101166210138132) (lf 7583965261) (lf 7583965261)) (lf 7986667575)) (node (node (lf 11879456909) (lf 8265096191712208519192) (lf 11879456909) (lf 11879456909)) (node (lf 132503030833297) (lf 9150611997831264501844) (lf 132503030833297) (lf 132503030833297)) (node (lf 6510256153) (lf 936849887898239002) (lf 6510256153) (lf 6510256153)) (lf 3178773)) (node (node (lf 1269787) (lf 1080981568782991446) (lf 1269787) (lf 1269787)) (node (lf 140200551866527) (lf 882780298318872584) (lf 140200551866527) (lf 140200551866527)) (node (lf 7181492323) (lf 936849889374634032) (lf 7181492323) (lf 7181492323)) (lf 3391845)) (node (node (lf 12013838499) (lf 1053942380443287606) (lf 12013838499) (lf 12013838499)) (node (lf 663621) (lf 693631310173995020) (lf 663621) (lf 663621)) (lf 1071985919098699946) (lf 112162266251275)))) (node (node (node (node (lf 1597573) (lf 139650057355275) (lf 1597573) (lf 1597573)) (node (lf 12148121765) (lf 1117004869854494796) (lf 12148121765) (lf 12148121765)) (node (lf 8634058123378647646346) (lf 828753600296828940) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 140203773452463)) (node (node (lf 112711552835717) (lf 1144046255204073483) (lf 112711552835717) (lf 112711552835717)) (node (lf 6862972516324592599178) (lf 9372062982216054931510) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6107586579) (lf 1044923084546768918) (lf 6107586579) (lf 6107586579)) (lf 1720444884563640414)) (node (node (lf 1243006692703223812) (lf 9371981900930087698456) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 34638307581975) (lf 9371981935014948159574) (lf 34638307581975) (lf 34638307581975)) (node (lf 122060489244826) (lf 7305793446681575456800) (lf 122060489244826) (lf 122060489244826)) (lf 3211559)) (node (node (lf 87971467575436) (lf 1053942379906416694) (lf 87971467575436) (lf 87971467575436)) (node (lf 13624729795) (lf 8781325793804024987656) (lf 13624729795) (lf 13624729795)) (node (lf 1044961022799544484) (lf 936857586492899398) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3424627))) (node (node (node (lf 1409392645) (lf 1008918473160097799) (lf 1409392645) (lf 1409392645)) (node (lf 11745419427) (lf 1080981570393604182) (lf 11745419427) (lf 11745419427)) (node (lf 114362968260804) (lf 1071957875780075532) (lf 114362968260804) (lf 114362968260804)) (lf 16175194321)) (node (node (lf 1187979) (lf 1116987275789402136) (lf 1187979) (lf 1187979)) (node (lf 4228259887) (lf 1144050657277231224) (lf 4228259887) (lf 4228259887)) (node (lf 14295908548) (lf 882806692101259286) (lf 14295908548) (lf 14295908548)) (lf 2040049)) (node (node (lf 118209782145171) (lf 119858848301146) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107974297) (lf 9372063005305799114848) (lf 101717107974297) (lf 101717107974297)) (node (lf 123710025162911) (lf 7674737337554715590692) (lf 123710025162911) (lf 123710025162911)) (lf 3522881)) (node (node (lf 12819112095) (lf 1008922876307046484) (lf 12819112095) (lf 12819112095)) (node (lf 125907840311491) (lf 7674593206973476683784) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870068535266394278) (lf 7674737351848366751806) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3506559))) (node (node (node (lf 581639) (lf 1008923973335646294) (lf 581639) (lf 581639)) (node (lf 12416508041) (lf 1053967669210726500) (lf 12416508041) (lf 12416508041)) (node (lf 14966989007) (lf 738672804676943892) (lf 14966989007) (lf 14966989007)) (lf 1728691)) (node (node (lf 1140957193) (lf 7822239225953552613400) (lf 1140957193) (lf 1140957193)) (node (lf 16040452263) (lf 8265105231896812109908) (lf 16040452263) (lf 16040452263)) (node (lf 6510272597) (lf 7453223280784909303834) (lf 6510272597) (lf 6510272597)) (lf 3293449)) (node (node (lf 1677893641) (lf 1008918477186793548) (lf 1677893641) (lf 1677893641)) (node (lf 104466155389082) (lf 6272523563778688778248) (lf 104466155389082) (lf 104466155389082)) (node (lf 53332689952801) (lf 7305793449980110340134) (lf 53332689952801) (lf 53332689952801)) (lf 3359067)) (node (node (lf 123705863938201) (lf 1117018063457157220) (lf 123705863938201) (lf 123705863938201)) (node (lf 127008023044291) (lf 7674728314962298044424) (lf 127008023044291) (lf 127008023044291)) (node (lf 1630363545429098570) (lf 1044946177512521798) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 123155772399712))) (node (node (node (lf 1269899) (lf 1144034161448697946) (lf 1269899) (lf 1269899)) (node (lf 1044936280432230536) (lf 963872587053187126) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 101553901350691461298487312) (lf 114361557975060) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 16712130743)) (node (node (lf 14026940553) (lf 9371900836136794882072) (lf 14026940553) (lf 14026940553)) (node (lf 12282405043) (lf 9371981933915436531796) (lf 12282405043) (lf 12282405043)) (node (lf 991329) (lf 7674755346455666966554) (lf 991329) (lf 991329)) (lf 3162391)) (node (node (lf 87421711769747) (lf 12483723436) (lf 87421711769747) (lf 87421711769747)) (node (lf 1144019321196298414) (lf 999873890375335944) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 15369789603) (lf 8781505959779352690736) (lf 15369789603) (lf 15369789603)) (lf 3359079)) (node (node (lf 15235080355) (lf 116560716267604) (lf 15235080355) (lf 15235080355)) (node (lf 1663051) (lf 7305586270103599759372) (lf 1663051) (lf 1663051)) (lf 69826572574823) (lf 117659824873558))))) (node (node (node (node (node (lf 286725) (lf 123157383045216) (lf 286725) (lf 286725)) (node (lf 160531180961796) (lf 126456320917606) (lf 160531180961796) (lf 160531180961796)) (node (lf 120410416455883) (lf 6493947545257412608012) (lf 120410416455883) (lf 120410416455883)) (lf 110621361574202983892762670)) (node (node (lf 9887797105876965343236) (lf 1080987063388209159) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1342130966160039946) (lf 1116994974384062518) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 132505178579089) (lf 891820483057057812) (lf 132505178579089) (lf 132505178579089)) (lf 16577781943)) (node (node (lf 1204243) (lf 9150548914451132366872) (lf 1204243) (lf 1204243)) (node (lf 12282388643) (lf 9372026969911710318676) (lf 12282388643) (lf 12282388643)) (node (lf 52232909840411) (lf 7305658338692754096160) (lf 52232909840411) (lf 52232909840411)) (lf 3195163)) (node (node (lf 120409073885339) (lf 123157383315552) (lf 120409073885339) (lf 120409073885339)) (node (lf 516129) (lf 6051207670890045292552) (lf 516129) (lf 516129)) (node (lf 15772442787) (lf 936853188446388286) (lf 15772442787) (lf 15772442787)) (lf 3441003))) (node (node (node (lf 1335435) (lf 1080963973643681803) (lf 1335435) (lf 1335435)) (node (lf 15369281669) (lf 1026937275353432148) (lf 15369281669) (lf 15369281669)) (node (lf 42336231399437) (lf 7231889365801174908940) (lf 42336231399437) (lf 42336231399437)) (lf 9372026984762097385646)) (node (node (lf 7527046286980976582794) (lf 954848893110747160) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 97318390292645) (lf 963886880972783700) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698602707) (lf 828753600967917590) (lf 14698602707) (lf 14698602707)) (lf 17114718431)) (node (node (lf 84022336846697872777953286) (lf 100067102130230) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 100617327796375) (lf 9150593986731289870426) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332690034775) (lf 8191291205416773091360) (lf 53332690034775) (lf 53332690034775)) (lf 3195179)) (node (node (lf 2214846487) (lf 125356809224292) (lf 2214846487) (lf 2214846487)) (node (lf 8338874188302428700867) (lf 7305604282303086018568) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029808136231) (lf 999913478834339920) (lf 61029808136231) (lf 61029808136231)) (lf 3449251))) (node (node (node (lf 9463472261) (lf 963886877550231636) (lf 9463472261) (lf 9463472261)) (node (lf 15503646887) (lf 1035947773143072858) (lf 15503646887) (lf 15503646887)) (node (lf 5436465227) (lf 7453376395475658784780) (lf 5436465227) (lf 5436465227)) (lf 16174948529)) (node (node (lf 1302667) (lf 954862087250280472) (lf 1302667) (lf 1302667)) (node (lf 4228243495) (lf 9371900864724097204300) (lf 4228243495) (lf 4228243495)) (node (lf 5839052823) (lf 7674701301061115166742) (lf 5839052823) (lf 5839052823)) (lf 3195139)) (node (node (lf 7896026205551489900678) (lf 131953476206704) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12416622745) (lf 9371999957110039068772) (lf 12416622745) (lf 12416622745)) (node (lf 140202699579599) (lf 855785095410728998) (lf 140202699579599) (lf 140202699579599)) (lf 3162443)) (node (node (lf 12819095703) (lf 1144030865128407124) (lf 12819095703) (lf 12819095703)) (node (lf 125908377182341) (lf 909828288926007304) (lf 125908377182341) (lf 125908377182341)) (node (lf 132506789404901) (lf 1044946176975650878) (lf 132506789404901) (lf 132506789404901)) (lf 954846692946640920))) (node (node (node (lf 1122313) (lf 1053959967663112203) (lf 1122313) (lf 1122313)) (node (lf 12416491657) (lf 1080990366486626406) (lf 12416491657) (lf 12416491657)) (node (lf 14966972615) (lf 882787994900283412) (lf 14966972615) (lf 14966972615)) (lf 8121147479)) (node (node (lf 3288473609) (lf 1008908581313708056) (lf 3288473609) (lf 3288473609)) (node (lf 7583703057) (lf 9371909876321398472788) (lf 7583703057) (lf 7583703057)) (node (lf 8120967255) (lf 7305676349792728727578) (lf 8120967255) (lf 8120967255)) (lf 3326221)) (node (node (lf 101715631349897) (lf 1008922875233304660) (lf 101715631349897) (lf 101715631349897)) (node (lf 8523341879) (lf 693629111150739464) (lf 8523341879) (lf 8523341879)) (node (lf 15101321377) (lf 936849888971980842) (lf 15101321377) (lf 15101321377)) (lf 3211615)) (node (node (lf 1008894837687255184) (lf 918834391621926966) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 8486466157489704943750) (lf 1044943974328483848) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407411962027) (lf 8191291228506517274698) (lf 131407411962027) (lf 131407411962027)) (lf 116559776374868)))) (node (node (node (node (lf 286739) (lf 128654940913671) (lf 286739) (lf 286739)) (node (lf 160535408844804) (lf 139650460450942) (lf 160535408844804) (lf 160535408844804)) (node (lf 129207314784459) (lf 7674539165976971395084) (lf 129207314784459) (lf 129207314784459)) (lf 132507192090799)) (node (node (lf 95117487743109) (lf 1144037459110920203) (lf 95117487743109) (lf 95117487743109)) (node (lf 129204361732267) (lf 8855401025763917086774) (lf 129204361732267) (lf 129204361732267)) (node (lf 8855446076609906966672) (lf 999913472794427412) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 25233924214)) (node (node (lf 5570256915) (lf 8412724187497681911832) (lf 5570256915) (lf 5570256915)) (node (lf 6863008549520194945170) (lf 9371927891819419615318) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1558295504352788506) (lf 882806692772347936) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3244321)) (node (node (lf 6862900449933387776138) (lf 131953476337776) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1597507) (lf 828744803935240200) (lf 1597507) (lf 1597507)) (node (lf 195719848542244) (lf 891820490707484740) (lf 195719848542244) (lf 195719848542244)) (lf 3285391))) (node (node (node (lf 1597603) (lf 125356808634379) (lf 1597603) (lf 1597603)) (node (lf 125906229436549) (lf 1117009267901005908) (lf 125906229436549) (lf 125906229436549)) (node (lf 1495239061920104460) (lf 8781415867995595816972) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 202317723713616)) (node (node (lf 385041) (lf 1116978479696379928) (lf 385041) (lf 385041)) (node (lf 96768634470564) (lf 1026940574290968666) (lf 96768634470564) (lf 96768634470564)) (node (lf 14698569875) (lf 7453250300183650320406) (lf 14698569875) (lf 14698569875)) (lf 140204310388927)) (node (node (lf 84023517546408279781031942) (lf 125355869569124) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 7010591510958326464662) (lf 9372063002007264231514) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825364451359) (lf 7305658340891777351716) (lf 69825364451359) (lf 69825364451359)) (lf 3178801)) (node (node (lf 4228112411) (lf 136351925502072) (lf 4228112411) (lf 4228112411)) (node (lf 55531042021443) (lf 8781343808202534502408) (lf 55531042021443) (lf 55531042021443)) (node (lf 131407277777095) (lf 130857454469230) (lf 131407277777095) (lf 131407277777095)) (lf 3219847))) (node (node (node (lf 13221601413) (lf 1026937269984591883) (lf 13221601413) (lf 13221601413)) (node (lf 11879637157) (lf 1144034164200161370) (lf 11879637157) (lf 11879637157)) (node (lf 5302214727) (lf 7674755338759085572108) (lf 5302214727) (lf 5302214727)) (lf 811091)) (node (node (lf 1433735) (lf 1026919681288339480) (lf 1433735) (lf 1433735)) (node (lf 11879702695) (lf 8265123241897275113548) (lf 11879702695) (lf 11879702695)) (node (lf 122609976533143) (lf 7453376400973216923670) (lf 122609976533143) (lf 122609976533143)) (lf 3318163)) (node (node (lf 13745439023113) (lf 1053942378832674870) (lf 13745439023113) (lf 13745439023113)) (node (lf 1116994424628740248) (lf 9372063008604333998182) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 9371954918371161194654) (lf 936849888703545382) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3375437)) (node (node (lf 1318945) (lf 1053959972092461142) (lf 1318945) (lf 1318945)) (node (lf 1026937276495052932) (lf 1071957875511640072) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16712016103) (lf 1044957172092092478) (lf 16712016103) (lf 16712016103)) (lf 1143997876691730443))) (node (node (node (lf 684626317392527492) (lf 1144031961552699403) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 15637881009) (lf 1117021362528911466) (lf 15637881009) (lf 15637881009)) (node (lf 1712209) (lf 101165807435796) (lf 1712209) (lf 1712209)) (lf 8523800631)) (node (node (lf 5436219409) (lf 8265060162915189489688) (lf 5436219409) (lf 5436219409)) (node (lf 16174686383) (lf 9150593983432754987092) (lf 16174686383) (lf 16174686383)) (node (lf 8120885273) (lf 1044928582373425178) (lf 8120885273) (lf 8120885273)) (lf 3260687)) (node (node (lf 101165338640520) (lf 1144030864054665300) (lf 101165338640520) (lf 101165338640520)) (node (lf 105015911309471) (lf 765686706262409224) (lf 105015911309471) (lf 105015911309471)) (node (lf 6913040483) (lf 1044946175633473578) (lf 6913040483) (lf 6913040483)) (lf 3490145)) (node (node (lf 2886000675) (lf 1008906384169500726) (lf 2886000675) (lf 2886000675)) (node (lf 663623) (lf 1044957168468213768) (lf 663623) (lf 663623)) (lf 130857656139946) (lf 136350985707640)))) (node (node (node (node (lf 1138821) (lf 131953475846155) (lf 1138821) (lf 1138821)) (node (lf 99517413499043) (lf 1008918478797406284) (lf 99517413499043) (lf 99517413499043)) (node (lf 8043708269824413548682) (lf 7305631306099873546252) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 131407411994799)) (node (node (lf 112711552868493) (lf 1080992560946429963) (lf 112711552868493) (lf 112711552868493)) (node (lf 102816082649251) (lf 8486511180285328752694) (lf 102816082649251) (lf 102816082649251)) (node (lf 6107603027) (lf 7453178242589612261398) (lf 6107603027) (lf 6107603027)) (lf 136905708339384)) (node (node (lf 12013756563) (lf 9371954879332323426328) (lf 12013756563) (lf 12013756563)) (node (lf 12148162724) (lf 9150593984532266614870) (lf 12148162724) (lf 12148162724)) (node (lf 122610245001371) (lf 7674701306558673305632) (lf 122610245001371) (lf 122610245001371)) (lf 3227941)) (node (node (lf 88521223397517) (lf 954863188104085558) (lf 88521223397517) (lf 88521223397517)) (node (lf 13624713411) (lf 7674521149379438624776) (lf 13624713411) (lf 13624713411)) (node (lf 128108474179749) (lf 127556503666756) (lf 128108474179749) (lf 128108474179749)) (lf 3457393))) (node (node (node (lf 1409359877) (lf 136351925231736) (lf 1409359877) (lf 1409359877)) (node (lf 10847144907794593103878) (lf 1026938374865059926) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912724082829) (lf 909828289194442764) (lf 114912724082829) (lf 114912724082829)) (lf 16175194345)) (node (node (lf 385031) (lf 981879286968041496) (lf 385031) (lf 385031)) (node (lf 1433647) (lf 1144040761672581222) (lf 1433647) (lf 1433647)) (node (lf 14295908548) (lf 7305703369191469744150) (lf 14295908548) (lf 14295908548)) (lf 2089209)) (node (node (lf 118208171548823) (lf 112162266906700) (lf 118208171548823) (lf 118208171548823)) (node (lf 9076653869361651826838) (lf 8855473106447699329120) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123710025195679) (lf 7231979450987862016036) (lf 123710025195679) (lf 123710025195679)) (lf 3408183)) (node (node (lf 6375858207) (lf 1117004869317623884) (lf 6375858207) (lf 6375858207)) (node (lf 55531042086981) (lf 7674584199774221926408) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805726941351) (lf 8191237178713918963774) (lf 135805726941351) (lf 135805726941351)) (lf 3408255))) (node (node (node (lf 73735) (lf 1144030862645379156) (lf 73735) (lf 73735)) (node (lf 12416589991) (lf 1080987067951743072) (lf 12416589991) (lf 12416589991)) (node (lf 7449731143) (lf 8781650055176219508748) (lf 7449731143) (lf 7449731143)) (lf 2023603)) (node (node (lf 1695919) (lf 1116991673835913240) (lf 1695919) (lf 1695919)) (node (lf 12819226795) (lf 9371972922318135263308) (lf 12819226795) (lf 12819226795)) (node (lf 1108003719927611542) (lf 8191291199919214952470) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3211529)) (node (node (lf 1677910025) (lf 136351925371000) (lf 1677910025) (lf 1677910025)) (node (lf 102816351084699) (lf 630578715964833800) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843297) (lf 7231979452087373643814) (lf 1843297) (lf 1843297)) (lf 3244369)) (node (node (lf 123705863954589) (lf 1026943871886327904) (lf 123705863954589) (lf 123705863954589)) (node (lf 6912925767) (lf 1044939576281907208) (lf 6912925767) (lf 6912925767)) (node (lf 1117024664621465828) (lf 1044946177378304068) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 12483526795))) (node (node (node (lf 352267) (lf 1080983764853276683) (lf 352267) (lf 352267)) (node (lf 1044936280432230564) (lf 1144050656874578040) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 62128917192781) (lf 104465953177620) (lf 62128917192781) (lf 62128917192781)) (lf 17114800375)) (node (node (lf 14026940557) (lf 8634031073187070640152) (lf 14026940557) (lf 14026940557)) (node (lf 1080961229026328720) (lf 8634112170965712289876) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 991317) (lf 7674701303260138422298) (lf 991317) (lf 991317)) (lf 3195157)) (node (node (lf 1270031589404983306) (lf 1144031963566293078) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 140200551833775) (lf 891787497707831304) (lf 140200551833775) (lf 140200551833775)) (node (lf 15504023779) (lf 127555698294832) (lf 15504023779) (lf 15504023779)) (lf 3424613)) (node (node (lf 15235063971) (lf 1080963978207559734) (lf 15235063971) (lf 15235063971)) (node (lf 5436383241) (lf 6124994649384040972300) (lf 5436383241) (lf 5436383241)) (lf 1957999) (lf 116560312827911)))) (node (node (node (node (lf 1204359) (lf 918834384642424843) (lf 1204359) (lf 1204359)) (node (lf 11611185285) (lf 1144026467618766924) (lf 11611185285) (lf 11611185285)) (node (lf 8634058124478159274122) (lf 7305658327697637818380) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 9372026984762366017742)) (node (node (lf 112711552966797) (lf 94568470216728) (lf 112711552966797) (lf 112711552966797)) (node (lf 8633859947400709554314) (lf 954875283671515212) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14430150867) (lf 6125057705276382412822) (lf 14430150867) (lf 14430150867)) (lf 1720444884563640382)) (node (node (lf 10182981044251920580612) (lf 9150638986443679940632) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11437512784544503578646) (lf 9371999949413457674326) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122060489179290) (lf 7674728328156437577760) (lf 122060489179290) (lf 122060489179290)) (lf 3227943)) (node (node (lf 10537353356) (lf 1116992774689718326) (lf 10537353356) (lf 10537353356)) (node (lf 14161600707) (lf 6125012661583527231496) (lf 14161600707) (lf 14161600707)) (node (lf 125909249589412) (lf 999907981276201030) (lf 125909249589412) (lf 125909249589412)) (lf 3252619))) (node (node (node (lf 2483134469) (lf 1008918473160097803) (lf 2483134469) (lf 2483134469)) (node (lf 12282290339) (lf 1117010367412633686) (lf 12282290339) (lf 12282290339)) (node (lf 114362968260748) (lf 7231979437793722482700) (lf 114362968260748) (lf 114362968260748)) (lf 16175194289)) (node (node (lf 1187975) (lf 1144008873553674264) (lf 1187975) (lf 1187975)) (node (lf 7449485359) (lf 8486457149184428113996) (lf 7449485359) (lf 7449485359)) (node (lf 1745092) (lf 891813891356016662) (lf 1745092) (lf 1745092)) (lf 2040033)) (node (node (lf 118209782210711) (lf 123157383184480) (lf 118209782210711) (lf 118209782210711)) (node (lf 136901614297269) (lf 8634112179761805312100) (lf 136901614297269) (lf 136901614297269)) (node (lf 122610245099727) (lf 828755801064947750) (lf 122610245099727) (lf 122610245099727)) (lf 3547567)) (node (node (lf 14966595743) (lf 1026937274816561236) (lf 14966595743) (lf 14966595743)) (node (lf 125908377182403) (lf 7305703361494888349704) (lf 125908377182403) (lf 125908377182403)) (node (lf 8781695141208057757862) (lf 8191246185913173721150) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 10470121479))) (node (node (node (lf 1122439) (lf 1008923970718318603) (lf 1122439) (lf 1122439)) (node (lf 15637880999) (lf 1080989266974998628) (lf 15637880999) (lf 15637880999)) (node (lf 16040730831) (lf 747680004065902612) (lf 16040730831) (lf 16040730831)) (lf 135255098540210)) (node (node (lf 2214731789) (lf 8264961083723387158552) (lf 2214731789) (lf 2214731789)) (node (lf 16040583343) (lf 8412679184486756958292) (lf 16040583343) (lf 16040583343)) (node (lf 712789) (lf 828753601236353050) (lf 712789) (lf 712789)) (lf 3178765)) (node (node (lf 2214797321) (lf 1053954473460580428) (lf 2214797321) (lf 2214797321)) (node (lf 102816283967642) (lf 828739306377019400) (lf 102816283967642) (lf 102816283967642)) (node (lf 6510223393) (lf 7674737338654227218470) (lf 6510223393) (lf 6510223393)) (lf 3391835)) (node (node (lf 123705863938193) (lf 1117021361992040554) (lf 123705863938193) (lf 123705863938193)) (node (lf 963883583311200390) (lf 1044942874816839688) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1630363545429098538) (lf 8191291226307494019142) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 128653330300939))) (node (node (node (lf 1400971) (lf 1026943867054456839) (lf 1400971) (lf 1400971)) (node (lf 1044936280432214152) (lf 1008908583326974006) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 123709085573325) (lf 122058139484180) (lf 123709085573325) (lf 123709085573325)) (lf 17114783975)) (node (node (lf 11879587985) (lf 8043744270026546003992) (lf 11879587985) (lf 11879587985)) (node (lf 12550840499) (lf 8855491114249139077204) (lf 12550840499) (lf 12550840499)) (node (lf 794649) (lf 8191291202118238208026) (lf 794649) (lf 794649)) (lf 3211543)) (node (node (lf 102815008792731) (lf 112162267037772) (lf 102815008792731) (lf 102815008792731)) (node (lf 1144019321196298398) (lf 127552475791368) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 15772475619) (lf 7674737344151785357360) (lf 15772475619) (lf 15772475619)) (lf 3424615)) (node (node (lf 12013887651) (lf 117660227895382) (lf 12013887651) (lf 12013887651)) (node (lf 58829979623499) (lf 7453160222693544607756) (lf 58829979623499) (lf 58829979623499)) (lf 69826572574799) (lf 117659824472075))))) (node (node (node (node (node (lf 155659) (lf 125356405981195) (lf 155659) (lf 155659)) (node (lf 160535408844834) (lf 128655344173162) (lf 160535408844834) (lf 160535408844834)) (node (lf 129206509478091) (lf 7231817308207136849932) (lf 129206509478091) (lf 129206509478091)) (lf 132507192090855)) (node (node (lf 9887797105876965343236) (lf 1080987063388209163) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 10994736874783047434250) (lf 8634031089679745056822) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1080987069898670284) (lf 936857579513495572) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 16577650871)) (node (node (lf 1543675923) (lf 9371909843336049639448) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 9372062998708729348180) (lf 12282388627) (lf 12282388627)) (node (lf 1558297154224275530) (lf 7305703374689027883040) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3244315)) (node (node (lf 102815008776339) (lf 125356406571108) (lf 102815008776339) (lf 102815008776339)) (node (lf 4228259873) (lf 6124994647185017716744) (lf 4228259873) (lf 4228259873)) (node (lf 8634112179769926238370) (lf 999903583229689918) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3457387))) (node (node (node (lf 1597579) (lf 112162668904459) (lf 1597579) (lf 1597579)) (node (lf 99517413499013) (lf 1035944474608189524) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535388872717) (lf 7305676342096147333132) (lf 44535388872717) (lf 44535388872717)) (lf 9372022478413690945710)) (node (node (lf 7527046286980775231620) (lf 963856092365504536) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97318390292621) (lf 1117009268303659092) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430134467) (lf 7305658333195195957270) (lf 14430134467) (lf 14430134467)) (lf 17114718399)) (node (node (lf 84023517438318590189256710) (lf 12483657884) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015642742935) (lf 9371954915616207143002) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825498701915) (lf 1044949473497317408) (lf 69825498701915) (lf 69825498701915)) (lf 3244331)) (node (node (lf 4228128799) (lf 126456320852070) (lf 4228128799) (lf 4228128799)) (node (lf 1613893) (lf 7453178234893030866952) (lf 1613893) (lf 1613893)) (node (lf 13208400242012121219142) (lf 127557308973136) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3473785))) (node (node (node (lf 11074084997) (lf 963886874261880843) (lf 11074084997) (lf 11074084997)) (node (lf 127005875298467) (lf 1053962171652587610) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436465223) (lf 7674737324360576057356) (lf 5436465223) (lf 5436465223)) (lf 1085498367650955440)) (node (node (lf 1433739) (lf 963869286505037848) (lf 1433739) (lf 1433739)) (node (lf 7449468967) (lf 8265105227498765598796) (lf 7449468967) (lf 7449468967)) (node (lf 52232641372183) (lf 8191210135125922136086) (lf 52232641372183) (lf 52232641372183)) (lf 3227907)) (node (node (lf 7896026205551422750854) (lf 136351522717816) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16711622837) (lf 9372026978707803340900) (lf 16711622837) (lf 16711622837)) (node (lf 140202699579551) (lf 882806693175001126) (lf 140202699579551) (lf 140202699579551)) (lf 3195211)) (node (node (lf 14966579351) (lf 981902378054402134) (lf 14966579351) (lf 14966579351)) (node (lf 1026937276964839618) (lf 936849886690279432) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 136904835916005) (lf 8191291221909447508030) (lf 136904835916005) (lf 136904835916005)) (lf 963853892201398296))) (node (node (node (lf 9739988966106397196292) (lf 1080981567373705302) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15637880997) (lf 1117019163505655910) (lf 15637880997) (lf 15637880997)) (node (lf 16040714439) (lf 891795194289242132) (lf 16040714439) (lf 16040714439)) (lf 8121147447)) (node (node (lf 5435957257) (lf 1116994972370796568) (lf 5435957257) (lf 5435957257)) (node (lf 1369155862660497424) (lf 9150566961834990714964) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 6510272537) (lf 7453250302382673575962) (lf 6510272537) (lf 6510272537)) (lf 3162383)) (node (node (lf 828750302635278472) (lf 1026937273742819412) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8523341871) (lf 720650709317615624) (lf 8523341871) (lf 8523341871)) (node (lf 15101206689) (lf 127555698245674) (lf 15101206689) (lf 15101206689)) (lf 3277151)) (node (node (lf 1335331) (lf 954863188640956470) (lf 1335331) (lf 1335331)) (node (lf 5436399685) (lf 1044946173351772168) (lf 5436399685) (lf 5436399685)) (node (lf 131407411765419) (lf 1044949476315889738) (lf 131407411765419) (lf 131407411765419)) (lf 117659288002646)))) (node (node (node (node (lf 548899) (lf 128654941151338) (lf 548899) (lf 548899)) (node (lf 11611185315) (lf 954875283268862028) (lf 11611185315) (lf 11611185315)) (node (lf 129206509461699) (lf 8781343810401557757964) (lf 129206509461699) (lf 129206509461699)) (lf 132507192058031)) (node (node (lf 112709673787525) (lf 1053967664244621323) (lf 112709673787525) (lf 112709673787525)) (node (lf 102815948431523) (lf 9150548930943806783542) (lf 102815948431523) (lf 102815948431523)) (node (lf 1080987069898670224) (lf 130857453862932) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 16712130793)) (node (node (lf 10403111059) (lf 8486511163792654336024) (lf 10403111059) (lf 10403111059)) (node (lf 101716973740197) (lf 8412724221582542372950) (lf 101716973740197) (lf 101716973740197)) (node (lf 12765570287405265141786) (lf 891813892027105312) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3277089)) (node (node (lf 8043492070650799079562) (lf 136351522848888) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5033730115) (lf 7231799291609604079624) (lf 5033730115) (lf 5033730115)) (node (lf 1603336999258325028) (lf 909834889216999492) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3375473))) (node (node (node (lf 7158066364012550996100) (lf 126456320278539) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8412526040113556504708) (lf 1144030865665278036) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1495237412451287052) (lf 828759097855049740) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 202317723713584)) (node (node (lf 253963) (lf 98967590469656) (lf 253963) (lf 253963)) (node (lf 96768634470540) (lf 1117015865373425760) (lf 96768634470540) (lf 96768634470540)) (node (lf 8043744303020015894674) (lf 7674611229068567592982) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 140204310257855)) (node (node (lf 100615582834835) (lf 136350985846904) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651925158) (lf 8855464099248444571744) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 105784551419033653416149022) (lf 882806693040783396) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3211569)) (node (node (lf 6375596059) (lf 139650460385406) (lf 6375596059) (lf 6375596059)) (node (lf 5704884293) (lf 828750301493461000) (lf 5704884293) (lf 5704884293)) (node (lf 135805324288199) (lf 7305793463174249873470) (lf 135805324288199) (lf 135805324288199)) (lf 3416479))) (node (node (node (lf 13221798021) (lf 1080980466318344203) (lf 13221798021) (lf 13221798021)) (node (lf 12416508069) (lf 1026943872423198816) (lf 12416508069) (lf 12416508069)) (node (lf 6375989323) (lf 8191264172823892541452) (lf 6375989323) (lf 6375989323)) (lf 1666396739890462770)) (node (node (lf 1695879) (lf 1035926880543096856) (lf 1695879) (lf 1695879)) (node (lf 12819243183) (lf 9371954907919625748556) (lf 12819243183) (lf 12819243183)) (node (lf 1108007568553951430) (lf 7674737329858134196246) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3350935)) (node (node (lf 1677910037) (lf 112162669559884) (lf 1677910037) (lf 1677910037)) (node (lf 105015911276715) (lf 9150666053121420951658) (lf 105015911276715) (lf 105015911276715)) (node (lf 9371954918371161129118) (lf 999900283486847014) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3391821)) (node (node (lf 6509830169) (lf 1080981569856733270) (lf 6509830169) (lf 6509830169)) (node (lf 8412670172895966150788) (lf 7231979435594699227144) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175145189) (lf 1071984267414585406) (lf 16175145189) (lf 16175145189)) (lf 12080873607))) (node (node (node (lf 1138699) (lf 1008926169741606923) (lf 1138699) (lf 1138699)) (node (lf 15637815433) (lf 1144042960293183594) (lf 15637815433) (lf 15637815433)) (node (lf 7583965263) (lf 891800691847462932) (lf 7583965263) (lf 7583965263)) (lf 7986798679)) (node (node (lf 9731940489) (lf 8855355973274968883224) (lf 9731940489) (lf 9731940489)) (node (lf 11879686289) (lf 9371954912317672259668) (lf 11879686289) (lf 11879686289)) (node (lf 794709) (lf 882806692369694746) (lf 794709) (lf 794709)) (lf 3293455)) (node (node (lf 828750302635278472) (lf 1008923974744932438) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 140200551866551) (lf 792708304429285384) (lf 140200551866551) (lf 140200551866551)) (node (lf 7181475939) (lf 882806693846089776) (lf 7181475939) (lf 7181475939)) (lf 3514795)) (node (node (lf 11208532131) (lf 1026920782679015478) (lf 11208532131) (lf 11208532131)) (node (lf 5436399625) (lf 1071984263790706696) (lf 5436399625) (lf 5436399625)) (lf 130857655943338) (lf 100067638165515)))) (node (node (node (node (lf 1204357) (lf 136351522422795) (lf 1204357) (lf 1204357)) (node (lf 125905692565667) (lf 1053954475071193164) (lf 125905692565667) (lf 125905692565667)) (node (lf 8634004080183119200394) (lf 7453205258689818394636) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 140203773485263)) (node (node (lf 95118293049477) (lf 1117021359777448042) (lf 95118293049477) (lf 95118293049477)) (node (lf 129205167055019) (lf 8855446061760190873654) (lf 129205167055019) (lf 129205167055019)) (node (lf 5704933395) (lf 828750302432985110) (lf 5704933395) (lf 5704933395)) (lf 2089087)) (node (node (lf 14161240211) (lf 9150611964845915668504) (lf 14161240211) (lf 14161240211)) (node (lf 12349513892) (lf 9371954913417183887446) (lf 12349513892) (lf 12349513892)) (node (lf 120410684874907) (lf 8191210140623480274976) (lf 120410684874907) (lf 120410684874907)) (lf 3309861)) (node (node (lf 87971467575436) (lf 963870387358842934) (lf 87971467575436) (lf 87971467575436)) (node (lf 14161584323) (lf 8191029983444245594120) (lf 14161584323) (lf 14161584323)) (node (lf 127558718603460) (lf 1071964475802632260) (lf 127558718603460) (lf 127558718603460)) (lf 3482023))) (node (node (node (lf 2483101701) (lf 139650460008459) (lf 2483101701) (lf 2483101701)) (node (lf 10847144912193109417990) (lf 1035945574119817302) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 112713566560397) (lf 936849886958714892) (lf 112713566560397) (lf 112713566560397)) (lf 132507192074449)) (node (node (lf 385055) (lf 1008900884732313624) (lf 385055) (lf 385055)) (node (lf 3288719403) (lf 1117024661466447984) (lf 3288719403) (lf 3288719403)) (node (lf 1745106) (lf 7674638250666331865110) (lf 1745106) (lf 1745106)) (lf 2089201)) (node (node (lf 118209782161559) (lf 116560313417812) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653868811560468630) (lf 9371981940512506298464) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123710025162959) (lf 1044939578160955428) (lf 123710025162959) (lf 123710025162959)) (lf 3350935)) (node (node (lf 10805829787) (lf 963886880033259604) (lf 10805829787) (lf 10805829787)) (node (lf 55531042021381) (lf 828753600028393480) (lf 55531042021381) (lf 55531042021381)) (node (lf 131407143297191) (lf 1044942878440718398) (lf 131407143297191) (lf 131407143297191)) (lf 3441023))) (node (node (node (lf 188423) (lf 1144030862041055243) (lf 188423) (lf 188423)) (node (lf 11879637129) (lf 1117015864970772576) (lf 11879637129) (lf 11879637129)) (node (lf 14027448523) (lf 693636807732150292) (lf 14027448523) (lf 14027448523)) (lf 1859795)) (node (node (lf 7600842271574581133446) (lf 1144013271600185368) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040452267) (lf 9372062994310682837068) (lf 16040452267) (lf 16040452267)) (node (lf 1108007568553853078) (lf 1071984264730230806) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3227913)) (node (node (lf 18143619751945) (lf 139650460254334) (lf 18143619751945) (lf 18143619751945)) (node (lf 104466155454634) (lf 5534653800828964536328) (lf 104466155454634) (lf 104466155454634)) (node (lf 6510338129) (lf 1044939578295173158) (lf 6510338129) (lf 6510338129)) (lf 3260753)) (node (node (lf 123705863954585) (lf 1053965469650600032) (lf 123705863954585) (lf 123705863954585)) (node (lf 98531217821735768159698950) (lf 8781505937789120135176) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925227) (lf 1044949475913236548) (lf 1925227) (lf 1925227)) (lf 116558702633044))) (node (node (node (lf 614411) (lf 1144034161180262490) (lf 614411) (lf 614411)) (node (lf 1044931881714614408) (lf 918836590779400246) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 7584096337) (lf 107764488110100) (lf 7584096337) (lf 7584096337)) (lf 16712130791)) (node (node (lf 10805715081) (lf 8855392002071987912728) (lf 10805715081) (lf 10805715081)) (node (lf 1466419) (lf 8855473099850629562452) (lf 1466419) (lf 1466419)) (node (lf 696345) (lf 1044942876024799258) (lf 696345) (lf 696345)) (lf 3227925)) (node (node (lf 1270064574753816586) (lf 1080987066341130336) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 140200551833759) (lf 909801896485748744) (lf 140200551833759) (lf 140200551833759)) (node (lf 15772459235) (lf 7231979457584931782704) (lf 15772459235) (lf 15772459235)) (lf 3457381)) (node (node (lf 11476983971) (lf 1116992775226589238) (lf 11476983971) (lf 11476983971)) (node (lf 565257) (lf 6272568601973985820684) (lf 565257) (lf 565257)) (lf 62129856929895) (lf 116560313245780)))) (node (node (node (node (lf 1335431) (lf 1008906378532012043) (lf 1335431) (lf 1335431)) (node (lf 15369347237) (lf 963886880570130516) (lf 15369347237) (lf 15369347237)) (node (lf 1679437) (lf 8191102043237306908684) (lf 1679437) (lf 1679437)) (lf 9372026984762366017710)) (node (node (lf 6346382602072256233604) (lf 98966516727832) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8633913991695816810634) (lf 963882482926272588) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14698586323) (lf 7305649325995941199894) (lf 14698586323) (lf 14698586323)) (lf 1720444884563509310)) (node (node (lf 1243039678253408274) (lf 9150666008041444212760) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 101717107957927) (lf 9372026971011221946454) (lf 101717107957927) (lf 101717107957927)) (node (lf 120410617757850) (lf 7453376406470775062560) (lf 120410617757850) (lf 120410617757850)) (lf 3260711)) (node (node (lf 10738704524) (lf 116560716202068) (lf 10738704524) (lf 10738704524)) (node (lf 15235342531) (lf 6272586614173472079880) (lf 15235342531) (lf 15235342531)) (node (lf 127558718357668) (lf 127556637884486) (lf 127558718357668) (lf 127558718357668)) (lf 3375481))) (node (node (node (lf 2483200005) (lf 1053954470104891403) (lf 2483200005) (lf 2483200005)) (node (lf 15503515811) (lf 1144031965176905814) (lf 15503515811) (lf 15503515811)) (node (lf 112713499443340) (lf 7453340366678639755276) (lf 112713499443340) (lf 112713499443340)) (lf 132507191877809)) (node (node (lf 1302673) (lf 819754098428919832) (lf 1302673) (lf 1302673)) (node (lf 3154468903) (lf 8634031101774372962380) (lf 3154468903) (lf 3154468903)) (node (lf 1761367) (lf 936849887629803542) (lf 1761367) (lf 1761367)) (lf 1974497)) (node (node (lf 6715326495144419672198) (lf 125356406440036) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12416639129) (lf 8855473108646722584676) (lf 12416639129) (lf 12416639129)) (node (lf 140202699612375) (lf 7453250308979743342630) (lf 140202699612375) (lf 140202699612375)) (lf 3162439)) (node (node (lf 10671579287) (lf 1053958872580833364) (lf 10671579287) (lf 10671579287)) (node (lf 125908377247941) (lf 855785093397463048) (lf 125908377247941) (lf 125908377247941)) (node (lf 9076843046387410583718) (lf 1044943977952362558) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 112159246352395))) (node (node (node (lf 1237127) (lf 1026938369496236043) (lf 1237127) (lf 1237127)) (node (lf 15637733513) (lf 1117018063994028132) (lf 15637733513) (lf 15637733513)) (node (lf 13893198023) (lf 765694402843820052) (lf 13893198023) (lf 13893198023)) (lf 2023543)) (node (node (lf 3288473613) (lf 9150404799263056248856) (lf 3288473613) (lf 3288473613)) (node (lf 8781505959783715651750) (lf 8634040113371674230868) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8120885333) (lf 7453232287984164061210) (lf 8120885333) (lf 8120885333)) (lf 3195149)) (node (node (lf 88520954929289) (lf 1080976071224852556) (lf 88520954929289) (lf 88520954929289)) (node (lf 855786745484361882) (lf 7305541231908302716936) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1585320401457250336) (lf 1044943976341749798) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3440987)) (node (node (lf 1008894837821505688) (lf 1117024660526923888) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1035941177349128326) (lf 7453376393276635529224) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1630363545428901930) (lf 1044949476047454278) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 12081004555))) (node (node (node (lf 1663115) (lf 1026943867054456843) (lf 1663115) (lf 1663115)) (node (lf 1400875) (lf 1026922981836488758) (lf 1400875) (lf 1400875)) (node (lf 132505178595533) (lf 882809985133166612) (lf 132505178595533) (lf 132505178595533)) (lf 17114783959)) (node (node (lf 14027071633) (lf 8265105198911463276568) (lf 14027071633) (lf 14027071633)) (node (lf 12148170915) (lf 9150639019429028773972) (lf 12148170915) (lf 12148170915)) (node (lf 8120967193) (lf 1044949473094664218) (lf 8120967193) (lf 8120967193)) (lf 3227927)) (node (node (lf 120407194837147) (lf 116560313548884) (lf 120407194837147) (lf 120407194837147)) (node (lf 1144019321196232862) (lf 1071931485487005704) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 15504007363) (lf 1044943977012838448) (lf 15504007363) (lf 15504007363)) (lf 3457383)) (node (node (lf 15235113123) (lf 119859251150938) (lf 15235113123) (lf 15235113123)) (node (lf 99739700883462732043010058) (lf 8781325796003048243212) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 69826572574767) (lf 119858848129114))))) (node (node (node (node (node (lf 286731) (lf 125356406300772) (lf 286731) (lf 286731)) (node (lf 1315106069256880132) (lf 131953879056496) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 120410282221763) (lf 7305604284502109274124) (lf 120410282221763) (lf 120410282221763)) (lf 140203907735787)) (node (node (lf 1207006482650996746) (lf 1117015860944044039) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 96218878664867) (lf 8265105215404137693238) (lf 96218878664867) (lf 96218878664867)) (node (lf 1008921229322190992) (lf 999907975236206612) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 9372063017957162926262)) (node (node (lf 1812111379) (lf 8265123213309972791320) (lf 1812111379) (lf 1812111379)) (node (lf 12550824099) (lf 8855419057754612645974) (lf 12550824099) (lf 12550824099)) (node (lf 1558297154224275482) (lf 8191147090228696973344) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3178785)) (node (node (lf 120409073901723) (lf 126455918198886) (lf 120409073901723) (lf 120409073901723)) (node (lf 401441) (lf 6272568599774962565128) (lf 401441) (lf 401441)) (node (lf 1876069) (lf 127556101013566) (lf 1876069) (lf 1876069)) (lf 3506539))) (node (node (node (lf 1335443) (lf 117660227125259) (lf 1335443) (lf 1335443)) (node (lf 125906229502117) (lf 1053958873117704276) (lf 125906229502117) (lf 125906229502117)) (node (lf 1495239061920104516) (lf 7453250294686092181516) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 1974385)) (node (node (lf 139275) (lf 1026906487148806168) (lf 139275) (lf 139275)) (node (lf 95119232770189) (lf 1144030866067931220) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430134419) (lf 7674593214670058078230) (lf 14430134419) (lf 14430134419)) (lf 17114587327)) (node (node (lf 84023517546404981246148614) (lf 116559776546900) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802505322647) (lf 9371981937213971415130) (lf 135802505322647) (lf 135802505322647)) (node (lf 69825498701911) (lf 1044957170078826528) (lf 69825498701911) (lf 69825498701911)) (lf 3309867)) (node (node (lf 6375612447) (lf 128655344107626) (lf 6375612447) (lf 6375612447)) (node (lf 5704818755) (lf 7674539163777948139528) (lf 5704818755) (lf 5704818755)) (node (lf 13208400242012121219110) (lf 1071971072872398928) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3539321))) (node (node (node (lf 13221568645) (lf 981901273039798283) (lf 13221568645) (lf 13221568645)) (node (lf 127005875364007) (lf 1080983769416859738) (lf 127005875364007) (lf 127005875364007)) (node (lf 6376005711) (lf 8191246158425383026700) (lf 6376005711) (lf 6376005711)) (lf 974947)) (node (node (lf 1695883) (lf 981883685014552600) (lf 1695883) (lf 1695883)) (node (lf 7449600047) (lf 8634040108973627719756) (lf 7449600047) (lf 7449600047)) (node (lf 122609976631495) (lf 1044939577221431318) (lf 122609976631495) (lf 122609976631495)) (lf 3260675)) (node (node (lf 1253401) (lf 139650057601150) (lf 1253401) (lf 1253401)) (node (lf 136901614280857) (lf 9150639029324633423974) (lf 136901614280857) (lf 136901614280857)) (node (lf 9371954918371161194702) (lf 891813892429758502) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3244363)) (node (node (lf 14966841503) (lf 1008923975818674262) (lf 14966841503) (lf 14966841503)) (node (lf 954875284410613892) (lf 999900281473581064) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15638257893) (lf 1044949475510583358) (lf 15638257893) (lf 15638257893)) (lf 1008889888475185176))) (node (node (node (lf 10268778629) (lf 1080981565829988363) (lf 10268778629) (lf 10268778629)) (node (lf 15637717129) (lf 1144040761269928038) (lf 15637717129) (lf 15637717129)) (node (lf 16040845519) (lf 127553415331860) (lf 16040845519) (lf 16040845519)) (lf 8523800679)) (node (node (lf 3288604689) (lf 1144016570135068696) (lf 3288604689) (lf 3288604689)) (node (lf 11879702701) (lf 8412724220483030745172) (lf 11879702701) (lf 11879702701)) (node (lf 991319) (lf 7674611231267590848538) (lf 991319) (lf 991319)) (lf 3211535)) (node (node (lf 87971199107208) (lf 1080980469271363668) (lf 87971199107208) (lf 87971199107208)) (node (lf 8523341855) (lf 738665108095533064) (lf 8523341855) (lf 8523341855)) (node (lf 123709957996704) (lf 1044939578563608618) (lf 123709957996704) (lf 123709957996704)) (lf 3318163)) (node (node (lf 2617548835) (lf 963870387895713846) (lf 2617548835) (lf 2617548835)) (node (lf 581701) (lf 8191291192222633558024) (lf 581701) (lf 581701)) (node (lf 129207851638955) (lf 1044957173300052048) (lf 129207851638955) (lf 129207851638955)) (lf 126455380754443)))) (node (node (node (node (lf 77978150488493595035746308) (lf 128654940913675) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148056227) (lf 963882482523619404) (lf 12148056227) (lf 12148056227)) (node (lf 129207314800843) (lf 6272613637970259607564) (lf 129207314800843) (lf 129207314800843)) (lf 140203773485287)) (node (node (lf 95118293082253) (lf 1080989262411497483) (lf 95118293082253) (lf 95118293082253)) (node (lf 129204227498147) (lf 9371909859828724056118) (lf 129204227498147) (lf 129204227498147)) (node (lf 1080987069898653840) (lf 6272586621870053474326) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 16712130745)) (node (node (lf 12013723795) (lf 8855446045267516456984) (lf 12013723795) (lf 12013723795)) (node (lf 101167217918116) (lf 8634085150467459645526) (lf 101167217918116) (lf 101167217918116)) (node (lf 122610245066955) (lf 936849888300892192) (lf 122610245066955) (lf 122610245066955)) (lf 3178789)) (node (node (lf 8043618172539944263818) (lf 139650057732222) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 5033746499) (lf 7305586267904576503816) (lf 5033746499) (lf 5033746499)) (node (lf 195719848296484) (lf 936856486981271620) (lf 195719848296484) (lf 195719848296484)) (lf 3408241))) (node (node (node (lf 1089541) (lf 128655343566859) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 981902378591273046) (lf 1368103) (lf 1368103)) (node (lf 1495239061920055308) (lf 7305703363693911605260) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 1657386792661942320)) (node (node (lf 385035) (lf 954857689203769368) (lf 385035) (lf 385035)) (node (lf 95119165653132) (lf 1144037463137697888) (lf 95119165653132) (lf 95119165653132)) (node (lf 1744981) (lf 828759098526138390) (lf 1744981) (lf 1744981)) (lf 140203773386943)) (node (node (lf 118207768879251) (lf 100067639001142) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653869361651925142) (lf 9150612004428334268512) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123710025195735) (lf 891813892295540772) (lf 123710025195735) (lf 123710025195735)) (lf 3309873)) (node (node (lf 4228112407) (lf 954875282731991116) (lf 4228112407) (lf 4228112407)) (node (lf 6778626117) (lf 7305631303900850290696) (lf 6778626117) (lf 6778626117)) (node (lf 131407143526599) (lf 7453367415764194721854) (lf 131407143526599) (lf 131407143526599)) (lf 3359103))) (node (node (node (lf 882795696314450053) (lf 1117009264881107028) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 11208532105) (lf 1035951071677956192) (lf 11208532105) (lf 11208532105)) (node (lf 7449731147) (lf 1044946173620207628) (lf 7449731147) (lf 7449731147)) (lf 2023651)) (node (node (lf 1433759) (lf 1053941279052611608) (lf 1433759) (lf 1433759)) (node (lf 16040468655) (lf 8634103159368411021388) (lf 16040468655) (lf 16040468655)) (node (lf 999917328870719638) (lf 8191246163922941165590) (lf 999917328870719638) (lf 999917328870719638)) (lf 3482023)) (node (node (lf 18143619768329) (lf 116560716070996) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015911276699) (lf 9372063010803357253738) (lf 105015911276699) (lf 105015911276699)) (node (lf 9371954918370892693662) (lf 127555698212902) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3457357)) (node (node (lf 10625756950164884619280) (lf 1144031964640034902) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1026937276964839556) (lf 7305766411889671651336) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16712016101) (lf 7674737355146901635140) (lf 16712016101) (lf 16712016101)) (lf 12080873483))) (node (node (node (lf 106507) (lf 1026940568519524363) (lf 106507) (lf 106507)) (node (lf 15637880969) (lf 1117024661063794800) (lf 15637880969) (lf 15637880969)) (node (lf 6510223437) (lf 127554086502420) (lf 6510223437) (lf 6510223437)) (lf 7986798647)) (node (node (lf 10805715085) (lf 7896161310237346398232) (lf 10805715085) (lf 10805715085)) (node (lf 16174686381) (lf 8634103163766457532500) (lf 16174686381) (lf 16174686381)) (node (lf 8120967253) (lf 891813891624452122) (lf 8120967253) (lf 8120967253)) (lf 3326223)) (node (node (lf 101165808427144) (lf 1026938373254447190) (lf 101165808427144) (lf 101165808427144)) (node (lf 140200551866543) (lf 101164196724744) (lf 140200551866543) (lf 140200551866543)) (node (lf 6778806307) (lf 891813893100847152) (lf 6778806307) (lf 6778806307)) (lf 3375461)) (node (node (lf 11476967587) (lf 1035927981933772854) (lf 11476967587) (lf 11476967587)) (node (lf 581641) (lf 675616911396077580) (lf 581641) (lf 581641)) (lf 129207784521898) (lf 12483723275)))) (node (node (node (node (lf 1335429) (lf 136351522578552) (lf 1335429) (lf 1335429)) (node (lf 125906229436579) (lf 1080976072835465292) (lf 125906229436579) (lf 125906229436579)) (node (lf 8634058124478226456714) (lf 6272640659568023879692) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 140203773485231)) (node (node (lf 112710479093893) (lf 1144042956669141003) (lf 112710479093893) (lf 112710479093893)) (node (lf 129205167022243) (lf 9371981917422762115126) (lf 129205167022243) (lf 129205167022243)) (node (lf 6107619411) (lf 7305631311597431685142) (lf 6107619411) (lf 6107619411)) (lf 69826438225983)) (node (node (lf 945853788618670227) (lf 9150620972045170425880) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1499191) (lf 9371972927815693402198) (lf 1499191) (lf 1499191)) (node (lf 122060489244874) (lf 1044939577892519968) (lf 122060489244874) (lf 122060489244874)) (lf 3162407)) (node (node (lf 10738704538) (lf 1008906383632629814) (lf 10738704538) (lf 10738704538)) (node (lf 15235326147) (lf 1044917586049024008) (lf 15235326147) (lf 15235326147)) (node (lf 127558718603428) (lf 909835988728627270) (lf 127558718603428) (lf 127558718603428)) (lf 3391859))) (node (node (node (lf 4630585349) (lf 981896874993221643) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 1053959972629332054) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724033677) (lf 127555697999884) (lf 114912724033677) (lf 114912724033677)) (lf 132507192074417)) (node (node (lf 81605370723245044590002182) (lf 1080958478770372632) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719399) (lf 1144046259230720112) (lf 3288719399) (lf 3288719399)) (node (lf 14295908548) (lf 855785094336987158) (lf 14295908548) (lf 14295908548)) (lf 2089185)) (node (node (lf 118208171532435) (lf 117659825045590) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416639157) (lf 9372026976508780085344) (lf 12416639157) (lf 12416639157)) (node (lf 140202833862871) (lf 8781505953182282924068) (lf 140202833862871) (lf 140202833862871)) (lf 3440961)) (node (node (lf 10805829783) (lf 981901278542774356) (lf 10805829783) (lf 10805829783)) (node (lf 117111747289283) (lf 7305658325498614562824) (lf 117111747289283) (lf 117111747289283)) (node (lf 9076870068535266394310) (lf 8781532989073698357310) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3473791))) (node (node (node (lf 319495) (lf 981902375571374166) (lf 319495) (lf 319495)) (node (lf 15637815463) (lf 1144037462735044704) (lf 15637815463) (lf 15637815463)) (node (lf 14027448519) (lf 720658405899026452) (lf 14027448519) (lf 14027448519)) (lf 1859763)) (node (node (lf 1187857) (lf 837769596450029592) (lf 1187857) (lf 1187857)) (node (lf 12819226791) (lf 8043744303011894837332) (lf 12819226791) (lf 12819226791)) (node (lf 9076798001593970114710) (lf 6272613645666841002010) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260681)) (node (node (lf 2214797333) (lf 963882480913006668) (lf 2214797333) (lf 2214797333)) (node (lf 104466155454618) (lf 5682227753418909384712) (lf 104466155454618) (lf 104466155454618)) (node (lf 6510338081) (lf 8781505954281794551846) (lf 6510338081) (lf 6510338081)) (lf 3342673)) (node (node (lf 88521223381137) (lf 1117015864433901664) (lf 88521223381137) (lf 88521223381137)) (node (lf 118211393151171) (lf 7305793433487435923464) (lf 118211393151171) (lf 118211393151171)) (node (lf 61030076604459) (lf 1044957172494745668) (lf 61030076604459) (lf 61030076604459)) (lf 117658214260822))) (node (node (node (lf 1155211) (lf 1144034160575987723) (lf 1155211) (lf 1155211)) (node (lf 1044936279761125512) (lf 954865387798429750) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 7583965201) (lf 108863999754260) (lf 7583965201) (lf 7583965201)) (lf 16712130775)) (node (node (lf 11879456905) (lf 9150539907251877609496) (lf 11879456905) (lf 11879456905)) (node (lf 3691405331) (lf 9150621005030519259220) (lf 3691405331) (lf 3691405331)) (node (lf 8120868889) (lf 7453376403172240179226) (lf 8120868889) (lf 8120868889)) (lf 3293461)) (node (node (lf 10404368998033136959498) (lf 100067639132214) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 860289795624386718) (lf 936823494652624904) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15369789635) (lf 1044939578966261808) (lf 15369789635) (lf 15369789635)) (lf 3506533)) (node (node (lf 12013854883) (lf 112162669756492) (lf 12013854883) (lf 12013854883)) (node (lf 663561) (lf 6493929530858903093260) (lf 663561) (lf 663561)) (lf 69826572574827) (lf 116560312827915)))) (node (node (node (node (lf 1597575) (lf 1026920777309929483) (lf 1597575) (lf 1597575)) (node (lf 12148056197) (lf 981901279079645268) (lf 12148056197) (lf 12148056197)) (node (lf 44535388921925) (lf 828755799320117260) (lf 44535388921925) (lf 44535388921925)) (lf 8855513644349823500462)) (node (node (lf 7526974222789667537028) (lf 819740904289386520) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8633913990596238000266) (lf 1080976073238118476) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14295916739) (lf 6272640665065582018582) (lf 14295916739) (lf 14295916739)) (lf 1720444884026638398)) (node (node (lf 10182981044251920580612) (lf 9372062965723380514840) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 105015777091735) (lf 9372062999808240975958) (lf 105015777091735) (lf 105015777091735)) (node (lf 999919527894007962) (lf 7674737335355692335136) (lf 999919527894007962) (lf 999919527894007962)) (lf 3309863)) (node (node (lf 1302559) (lf 119859251085402) (lf 1302559) (lf 1302559)) (node (lf 14161633475) (lf 6493947543058389352456) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 1071965575314260038) (lf 1892455) (lf 1892455)) (lf 3408249))) (node (node (node (lf 4630683653) (lf 1080976068271767563) (lf 4630683653) (lf 4630683653)) (node (lf 12282355879) (lf 1008926175378800730) (lf 12282355879) (lf 12282355879)) (node (lf 114362968211596) (lf 1044939576550342668) (lf 114362968211596) (lf 114362968211596)) (lf 16175145169)) (node (node (lf 1433745) (lf 102266662223896) (lf 1433745) (lf 1433745)) (node (lf 4228243499) (lf 8855392030659290234956) (lf 4228243499) (lf 4228243499)) (node (lf 6376054855) (lf 999900282413105174) (lf 6376054855) (lf 6376054855)) (lf 139654621692128)) (node (node (lf 7895918115861830975622) (lf 126455918067814) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16711622839) (lf 9371981942711529554020) (lf 16711622839) (lf 16711622839)) (node (lf 122610245099679) (lf 828759099599880230) (lf 122610245099679) (lf 122610245099679)) (lf 3227975)) (node (node (lf 12819095707) (lf 1080980470345105492) (lf 12819095707) (lf 12819095707)) (node (lf 117111747289221) (lf 882806691161735176) (lf 117111747289221) (lf 117111747289221)) (node (lf 9076870068535266164902) (lf 8781541996272953114686) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 85772108619800))) (node (node (node (lf 1368199) (lf 1026938372113596502) (lf 1368199) (lf 1368199)) (node (lf 12416589989) (lf 1144039661758300260) (lf 12416589989) (lf 12416589989)) (node (lf 14966972619) (lf 792716001010696212) (lf 14966972619) (lf 14966972619)) (lf 8523817079)) (node (node (lf 5435957261) (lf 954865385785163800) (lf 5435957261) (lf 5435957261)) (node (lf 1450033) (lf 8855401042256591503444) (lf 1450033) (lf 1450033)) (node (lf 5839167513) (lf 828755800259641370) (lf 5839167513) (lf 5839167513)) (lf 3244301)) (node (node (lf 101715631349911) (lf 1144026466008154188) (lf 101715631349911) (lf 101715631349911)) (node (lf 1564735) (lf 7453115184498247565320) (lf 1564735) (lf 1564735)) (node (lf 15101321425) (lf 1044957170481479718) (lf 15101321425) (lf 15101321425)) (lf 3473755)) (node (node (lf 1008894837821505680) (lf 1144050656337707128) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1035945575395639430) (lf 7674737322161552801800) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1630361895557480490) (lf 1044957172628963398) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 12483657735))) (node (node (node (lf 1155085) (lf 1035951068658057312) (lf 1155085) (lf 1155085)) (node (lf 1342097980609806346) (lf 1035930181091246134) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 132506252353741) (lf 936853181466918932) (lf 132506252353741) (lf 132506252353741)) (lf 17114783927)) (node (node (lf 14027202705) (lf 8412679151501408124952) (lf 14027202705) (lf 14027202705)) (node (lf 12148170899) (lf 9371999948313946046548) (lf 12148170899) (lf 12148170899)) (node (lf 991257) (lf 7305649331493499338784) (lf 991257) (lf 991257)) (lf 3277079)) (node (node (lf 102814874558611) (lf 117659825176662) (lf 102814874558611) (lf 102814874558611)) (node (lf 1144019320927797406) (lf 5682272789415183171592) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15504007331) (lf 882809992917844030) (lf 15504007331) (lf 15504007331)) (lf 3359083)) (node (node (lf 8338730055520019054755) (lf 123157786034272) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99740291179273090748661770) (lf 6125012663782550487052) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 69826438324327) (lf 119858847760395))))))
set_option maxRecDepth 524288 in
private def p30359 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ea61cb83950cb51e8e16d86a506fd1e6e35b83788f3303f424343338aca1232195c32b0ca60cca3cbc06f1d151e5602b8796846b015c11a478b81b63a323c4c0611c71133e26784d08f0b018475b408580de02123bfc2bd1d0d1df61fb8e3e80cb014c032417380e205ca118c05704610226037808882ef01c40bb408180de02021ffc07507fd0f5602c83d4846f015c11b412b80aa04aa092c0550249049e02a812682530154094412380aa048a1fec07507f9020e0378082810f01bc043428580e60a12141c073050505d603881748ef71e8c3cc47738f461dea3b6c7a30ee51d363d6874c8d8b1e6c36247138f361c4a37ac79b0de91b963d486e48d831ea436047438f521e2239dc7a90e851ce639d87388ed71db43b547618eda1d823a8c76d0ea11de63ca87848eeb1e543be474f8f2a1d3a3b3c7950ee91d963d8877e8eaf1ec43bc47358e6a1d5a38ac7670e291c463c587648e1b1e2c38646c38f561b0a363c7ab0e21003e363800e8d8b1b1400746c38d86003a360c6c1001d1e4e02b87929da706847694e4b80f6392a703c0611c0d388607e8e20882701f420940a580ee0292050c0770141105603e8414883301f420c424980be0922150c07b05410a6603d8298853701ec14d429d80f60a7214fc07b053d0f7603083dc827b017409e414380ba050a0a2c05d0289027e03b809e813b01dc04e40a380ee028a0a0c05d028104fe02e813e9be301e46f8418d80f206320c5c07903150f7e03083de87c301841f043db80c20f6a717c3991c5d37b602f8dec9db30b6c74d4ed782b6073a76ac05d036e057c09e4ed380e2041c0b94ed18b0200b2767c43709113a560718e949d9b01740db815d02793a9e0d5805706323a9a765c1471cdb010c02d8e6c87c701841f14ec981fa1232763c54d0a9e3b16251851c9d8703f42444ec18a4e27123a4c7350e911c063d487008e3f01bc06e803b01011b2600786c90e3d3afe03c81c11d693af6014801507953aee0db80d49d7304b408b4e0380f6380a705c0471c151bae16a86248467015c119406b80b601aa05bc6eb016d3ade07f845701a93ad607f845901a925261b189489d670cf41964235846a02da3c9c2bd0f251d163d587449d6301ec16480d4882f01f420b4e7f85e20352737c0b71cfe049220dc07d0835021601880848dcb1b9405b47979cde08ca326c7ad0f2e1932757c053006a019273ec55910b508d673e82349d5b1bf43824e7b80f639ea755c1ef05591b9e37380b69d531b5436f4ea78212048a752c4970a46141a13fc07304fd3a8e37e870a8e4f1c9c3b386e08d9b1b343ab46c98ece1b22750c65f0d153a7e3d9875b8f5a1d6a3d0c7a30f411bb637680b69d3b19a4293869c8f5f1ec43d78e649d37116c06a4e7988ce1532377c0ed0ddd1c8e02e81c3063e04f2140c281016e39e439147218f521c8238dc79b0e353a6638586d58f361b5274ac0571d293a5e1c9843e8e5b1c8c39682e49d2b00cc03246dd8f561b72395c72b05c93a4e6f9876e9d0f01cc02b81eb1d0e0a0438c8e918f561c8a73ece7d0e353a3e02b8e869d1b0684745c0b701061b943d486da9d13037417246ef80ee010c04e46cd816e1b3437746e98dd202da39fc79b0e7d3a1e0f582329d0b1b74396c7ab0e593a0e03e8e8188aa0352397c72f016d1bf63cd86fc9cff1bf473ec79b0dd11cbe3758e3b02451b2e365872e8df31ea437c47178f521c5a381c7ab0e0539ee0f782a08e7b1ea439e4e798f561b9a383c707039d063e03c818e8dff1bfc3c5871c9cef1be43d486d09ceb1c24379c7ab0de538b603e8e2c9ce71b2c38f4e718f661e063d687809cdf1c7c05b86cb0dd9064603c81908f2707ac1184191821a0642395c0b70e561ea437246cf8d9e1e4a736c0ed00d537d603c819086f7197c6fa437986f6033c1bc4e6b81a20df20fcc1f703f2196a734c1350661399e048843e9ccb197c34e4e6385f20c42730c0d30a9d397e718802c9cbb19ac34e47318f621cc272dc2fb068f0d1c1884e5983ae065a72bc4970a0d395624d84b49ca70d0c728c2fb06211e663cc864c8eb31ec43ac4e4f8eb21ec43ce4e4d86ae0d64183829a9c970b4414d4e498d3218ac247c7af0f621e32242c4850182123a723c01500520f1a722c1f103de0d6a721c35706b601ec0f782d30535385e1cc8e169c8301f422e8399083538fe1f58be29c7b01841ee868107b538ee3c586fe9c730f7471bc5a90b5a196a71ac2fb061d38ce06380cd005938c60f881f30cb5133e34084cf00c211741ee4e2f80c211741ed4e2d88be106a715c46701a938a6327865509a1389e33a86929c4b110c23c4e238a4a15720f1c0bb0192077a0eec1e3017a0772710c5611c3f11642464e1d819e077a70dc0fb05e5386616786229c2f01f422e841289ab135432884ce9c2b116424680bd0a99384e110859c9c1301f41c98e089c23115c2a5c06107220f722a3c54b01a2151a707c1bb0ac211642a64e0d80b6115c1ee4e0b80b603e40354e09886211542094e0788ae0f6a702c22b042e00b2701c2d505393806345858b1bff1e7c3b8c7ad0ee137f632c8651067a090c1984dfb8cb219440de81bf065d37e61fd850a9bef04540cb4df58d161a6c3ce8df38f621eba6f8c115031937be24f84a1005937b60fa82d1049137ae29184970a09) (ReplayFast.packedGroup 6 0x57c2688e8d1fbe134c03084630cae00bc01b80e517fa2fdc166837701aa0d3417d8fe281cb194c32c815f09a60184268846302c606e418b8f4b059a0b4c5c4810b01ca32d42d082bf00960fd465842bf83720afc0c9856105561a9c7d484331d8d16860dc82bf03261a9c02486590ca638c403b81b906f20c245c1410b82be194c32c84d300c206e426884631e960b3416b8ca102c62e247ef803305a632a415981470b42042c0ef8107032632422d0c15f02c6194c32c84d300c206e426884631e960b345c48033062e0b4c65482d719420acc0a3879b069e3244083810b80e607ac02b80650da21c5c3608e8f07163c1a01bc1b918be2fbc1668f4a805f0c5c0dc86590ca6057c2688fdf09a601842318163028e2d5406282b305ae0b4c36a8c5b17de31745b080e3005e158c0ef402f862e06e47468c6900c2118c32982f50cb20d7c0c98c55021600bc01a803718b2318c71883910d4e00b4184837882170194369807303d6015c03286d10e2e3a3c2cf866f0b420c6c399864d02161b0c1c583dc8dab0c5c0af86590ca613447ef86d517e71a9c1bc4b85822637d236ac15f0cb2194c26881b91d1a1b525aac1b91d1a195c1bb834d05f63f9236ac30706120d3c17d834d0ca619640af84d300c213442318163028e195c0dc8fe5018a0acc16b836f16aa1b545c38c8f193e041c5c28e950a9a1b44280870102e92e162b083f719591b5632c865309a2134c5c181471fde1b525c1c06108c600b41cc8fea8dab194c32c84d309a2118c32b804919361c9436a8bf31d8e15846538b851d6e2e0a5f9c5eb17e5329e74a83f7194d326e1428fcf03d6326a7f7c6530cb2134c26884630baa3fb65f98feb8ac63b1a5f9c06108c60e647208415005a14bc04b81de96ab2d545fe8bf517e63a540f586d10e420a142ea85d717f639047f4c52f1fcf066c0ef4fe583723d2c06a8bfd1fc72fd403e85f117f63f862eb88109fbf1964329815f09a206e418b80bf0d4e0dfa7eec5d50bae39046044e6f80aa39ba7edc1051d5b06a40b98ead02493f66026802c9faf3f5c17d879a9faf1aec1a54fd58afa3f4e341865a9fa3024c1564fcf856a07a41424e859d0a0b927e6c1bd021a05127e5c46307c13eb622e8fac9f9306fc1a882d306ed3f1e2ed8fc586be09f41aa4fc38ec21ee43af87790bee176432386989f830c041aa4fbf813606727dec653068e19dc32889fb0d7627fc25a84d913f13eee2b5858a9f730d141884fb784320c3a7dac34306213ece25185189f6317dc34d4faf85a60dfa7d6c39907b93de62c4876d0f050f3e7bc842c878b0f1400c83ce9f5710cc2424fa981e602827d3c04b086a3e961c983c69f47195c2cd4fa1893a12d27cfc40b1e753e7617d835a9f370ecc2164f998a5214327cbc49d09713e5611383129f270bec1894f9181363e3e0c1819a9f1b0ef425c4f8b8d0a135a7c4cf791efd3e1e3bc85de9f0b0ef42cd4f838d0a04d41974f8185220d6a7bfc5f70bb93df62ba85e89ef7102c28b4f798eca1d2a7bbc685026a13427bac1830a313dce2bc802c905b1494284480985a60df23f3c82d10120bec18987e7043220227b8c21906253dbe2bc857700593db624e85169ed701d403985dc9cff0ba473f4f6983b6074c06a4f67852217aa7b2c5750b2d3d8e14883549ec31d3c3af4f5f85223d7617d83549eb707bc14d4f5980ea01bc7a94f5780ea01cc7a84f558f421e0a7a9c47308551ab635683569ea315b42ef4f4f8926142a3a0c67d0d611cfe02b87410e7e39cc374800704653d3603a844f0dc93d2e03b80ef01a93d261c883da9e8f012c04f4e97882e3a5c20d42bf81fa0afa7a2c57b0bd13d0e021809e9e8314ec79fc4a30a2d3cf60de810d03153c0e0408f03039d3bae19e8144857b0af40f58eea9e77128c29785169e730e442658ef6831f062c0c781150a2d1cb60f4872c9e6f06dc0f04f3583720782799c09b033118f631e848c9da3160c7684f318b0a196a797c2cd05e53cb61ce839b0cb53a9e18c8ea70dfe08c23c9c319020a1e4c37f81229e571ea41e34f2988ae0f72793c49b09653c963bd875d0a093c8e17c830e9e43071409e47078df21c1a78fc5750b290a0615e81eb00e6015c1404ebb80ba3aea78ec41d01053c6e06c803100c93c6606984869e2f15942434f158a0205da15fc56103bd002e15f87010e423c5400582849e2b06ac0b94f1386fa3c461bf830106b53ad616681c71d693c3e0e38e2a9e1b188c3108f0b8af617ba784c60901a93b660e1805d1db13c1e2cf83dc9e0b073c0418f038dba1c22780c7a907953bd62338ef4864f0c9c190865a9c570b6c7154eff8aea17ba77ec6f50dbd3bee2bd85bc9df318fc2464e999d32073a77bc46307b53bd63578ee48f571bd437e87aa8f5b039c01c87ac9de7156c0e7400f824a38ec00743338c7e0cca778c457090d0cce07783329ddf1b4474a4eed80560f22775ce950da21c841424ea38aae13040e78ea302493ba637c86f09dcf1b943834ee585b6188a771c4b102353b862f785750b0608b276fce3104593b76232854a9db701140354eb783d60ad401e82850e4a1c4e38982028e5b0ad439682849d1b1abc16d837e9d17164c1e54e878daa019271fc391079138e6079843701411ec61c883ca8f5b0204393c72705091eae08d84db0249)) (q (ReplayFast.packedGroup 6 0x416282ec05b00c22dcc02e8c6502a615840b3801f0022395429783c7193610dc82cc1950f7d415681e8c6b111213cc27388491caa216243fc3ef10fd326e06680c90176006c0c6819d16f318fc7674b778b8e0f2a43fc87f0d7631aa43fc05b16f640f402d8b7920aa2ddc64d887f20ad326e02e805b20b2059a43fc05b00be2da4030805d19362df42d1887f0d02170432a84d296ef016c1f58b770abe1f1c27f8888a0ab016c5bc9055205e016c02e8b6120b22d9482dc15109861f1282cc56120af0fac5bb505580b62de402e8b61207a41545b283eb09862ddc2b08858a0ab016c02e81cb02cd40f62a9903ca0a715cc2cb50518caa193c269478b80e21e2a2dfc061191116ee2df864f0b75413e1f78d9ca09b0fa46c74e8b803e0044745504b8c7e190c13c504987ee2f023cdc79b0105411e2e683c8a08b02ec0f04c6d80c2017464b814b18d9410e24d8f8ca083197c34c503f881617a281ecc6b09f213b427088691caa213a81dc09b087d2e660d48b989dfb020c77e811aa07340cc5e050378ad6162281ac5d110c940ce1f683f31b1531ae635805d00b60d240b54c6b98d619dc81750258cf20cec812503180c2017c02d83eb07ee2eda64ac4ed09b62162635d031205e325463550318f8e40bc64a84ed0f8540be81784e909f62162817c7c709c21f1264ac06100ba126c2694c6b89ea13ec42446ff8dfe053c0aa8c608dff31ac0a58c94825708dc37f812aa05b1ae42464cbf8176033477c4c7b978e32fc0a58c7a9bd3357c6ef85a31bd140ae6cd85a31b5140a6180837ca04f060c0cb4c67829e0554633502580be017417c8330a047173c1e54c9b819a02ec64d50218bca179c2db501f856e1e5280ec6550cb207fa80dc2a120330c041ab5017858a08ca80ac019003e009401590139bde12da808c46507b9403e308857b0b6d403621a900b8726104a804c10702ed401e15d80dd0dd140162888df4a00703bc0c9809ca00312947ffc3a10cb53ff62018f409ff711842f083a108293fe63bc875e9fef1e7c3b885889feb126c7f9c6850cb53fc625d8fef893e0f227f6c3b11fd715b42c443398672398a7f4c3af0b113f9e0dc85a09fc714947f1864b0c923f962ec8e710d313f8e2928fc31e0d3f86205843c9fbf1d443bb4fa58b2e16540268fa49fbb15d414585ea9fb71a142664fd7880a10ea7aac5f70ada3de42ec4f4b85fe0c4a783c5250a093b8e2fa85710bb13ade04d82ac9d5b01f403d8f0a9d2317e46c44e8f85be18b2707cbb51a8a0fa46a34dff9a7635242eb8d50996b1db43c84cb180ee01ec11382ae995b086418a4ca980fa01dc21d4ca780fa01ec32785ee994311c43154c9f80fa01e428d4c9b8c6a1232648cdf30d35318e03e807b1dfe01dc012801318c5323e33e854898d317cc34d4c63879610f262fc07700f60ab262ec56d0b15316e1fd85d898b30fec2824c0380fa01e46014c5587f6177a601c49d0a392ffe03b807b055d2ff610c82ae97ef123421d4bf38a4a141a5f8c07d00f23b125f7c07700f207640cc4bab80ee01e40cc47d38fa62e9603b807903352e7e3bd87b4973b012c05041fb83f607f432d4b9b8cb607f41ad46c180ae079c3604b99821239ba372c075089a1b920d9c2c303661ba25c4c1e704052e1e07882a501412e0e333869a96eb03ec5b5c1b901a92d8e0dd80d496af11941f04b5585920a8c3d7c1ef05311d0e3d7879c8e7715b4700472d8926141a393c58f0db737fc345416380ba058a36ac4a31ee9180e2b6858c857f168406a807906b50a167aa85da83d718b436787a482e73a7c283416380c21352085c5d70e5902262eb83fe805f00bc18b8fd7062e00bc0dc81e1017e0ddc17d808881cb06a4084817281130c5c05f837f0d660d2a017c6570ca619640dc831702c6057c26884d308c601847ef8e8d01ca1684017807f057e042c5aa8089174a2d8c5ce8bab00720b042eb82850daa0b5c1668b9b173e07ac06e872701050a16231841d0842180c5d34089828e058c0af86590ca613442698fdf062e06e474680e5005e01fc15f865708c601842d0810b16aa022425e81b908c601842d083171d1a1b6c1428fdb16e90a167ed81a90212049437d87451d222dac5be82c10bae113c14246db88c610747ed8b7508422ddc301c561090d02260dc846300c216845c88b6117322e1c5bf8039020e0b042eb844f0e762e4c2b08e0f0d2a180c044841d090d180e36f86db0dea1d0c08d86030962167c7088b8c8e77113c2eb82c101be108404186db0e421cec142c3ff001a0a125aac02f01b200c40a387338e661e6e74386de8e67036401880808dab1964329815f09a206e4072837f0a6e3f9a15fc1b91fd100de06c80310ac23c74243402f806e0afc017466f807e3b8a2d0c07b05a6035215fc147097a0af60848eac821717ac7204037805e06e432c865302be13447ef84d300c2118c0b1814702160b5c7a5803682170af41a6831703720394746806108c6051c15f8fe902160b3401b42bf860e0c241a681b901ca3a3403084630cae01dc7a5836f0bd63fb215ec31717e5042e6008c0317e22d5c6068bff1fba0af2072c113069e37d429e8378806f0c5c0dc8e8d0cae12f41bb80d5069a0bec1a7807d0be200dc082810917e100de03e8ead180230347f08c08805f0c5c0dc86590ca6) (ReplayFast.packedGroup 6 0x14401b80cd0176017402d801f0022121c1e38e550da215840b586e5978e12fc3e246d180b601740288b8b006e059482d8bac8d83033405d8437095f121c1d3c6bd091102a60d884c5024901461f780378152114402e8061006e32ec0a583a700b64154827816b197e15840b187d51b3500de1d380a908a2033405d8061003e004436087bd006e05641fb8d7b1afa34ac0308b5d185e0364019841d00a21b4c032405181b200cc36e8082806f1ef41d38451015200cc030801f00222db40a58105006e01445ae8c831d2a1b4c37986c704ca31940f3884f0796161c103405180c2033405d84af1e2e21fa01bcb6d0296038c06680bb00c2017c0288b7310fe31245d18d5d1bb20adc74a86d10da61b7401b86e51bbd2e8e00f8011171f10c47048b799f420f1a5b9cb6d0296038c019806116e6320c74a86d30dba1b1c1328c6516f20fdc6224b7983ce007c0088083083a081c2c383c896e7033405d801f002234ac218841d0296038c01980650da21b4c36e826518360adc0418b730c7e38825b9c06100a2311c62186e583621b925b6c0e30066018402e83f702b233340328cd10da61b6436e86cb16ba2fe478e805d00c2017c65282b7019a02ec244862705c92d7606683328f7b02a40309031074e02a403087bd019a02ec2b28ef88fc737441f98ddc8f7b0fdc1fa8dce8d8309ac030887f019a02ec2b28643091912be43f843720610e9e03087e31a1a0e9c682826b1a410e9e22880610fc63434054806100ba325c0828c6d00be340c74a86d10da61b1c37986dd01c600cc08d84af16ba347c5b68d19075a0e9c69080831826099467f86c100ea1ef42198d1c96db018400f8011078e107421b808318252d7602f80611a06007c008846b07e632146908e8b079633fc2c381e7040d1f8e054806100ba1f8c5ae81a307ee33325aec0a908a205540708033207a2db2427c4af02351f8e3f181a300ba01840d38ccf0abe017403080cd0176123431f8cd08fc702a422880cd01761f8c243848d109e2d7420e80610c7e190c0aa8033189235f43df8ea91d292d7606680bb091a121c21980610c7e190c31c8de1058a0554070806100a237646be8f4d1ddd213e06680bb091a018402f863f1ab91f8e054845102aa038401987e31d0e1c2a3f1c553015211440aa80e1039d1f5626087c48153018402d845117822de405447bf81b6020a0f1c685066902a605484f30faa1efc0f185630d76058c43447d5815212bc030805b09622f5c27984ed00ba2e3c0a681050faa06743f1852102c61f140ec8c948fc7018402d8be10ac62dca3eac01f00220f1c02f806100b62edc02e8b8f1f4e10dc04d8bdd17be01d43be844304d62eec15b80eb1cde068c0d48baf20062e8a054c05b00c201745c7814d0192006c42180a916ba1f545d1818d0326213a3eac8430fc61f5c72a87d48f7f016c030805d171e05340b387be8fc7016c030805d171e053408281a9024a1bec379870301522d74066811b02ee00fc5eb900d17ba140c5f087e3109f059c3e18e550f891f8e06680c9003e00442b185491caa0f1c04d87e2815300e402d806100ba2e3c082811b0de21bd437c86df024a02a4040484380c201747d0884309aa14bc6358849909213e44274b7988a2016c030805d171e2f045bc8c9d17be05343be84c109ce32cc5f04d598072046a665c11b19931bd43824cb380ba016c348856302ce1f2264ecb7900b6018402e8b8f0982157c5f04c898072036c77e4b7d8caa12e25bcc4e109ce2dce635888896e3018402f86810b79053e0a78b6d9d320192366c6cd08f12da60f3823096cf17e42d24b5380c2017432a864f09ad21962fc8363170521865b78c7707da31e23fcc6590fcb194c26b47978b7e2f041fa8d8a8b7f0fbc1f38bbe88a32de422883ef0b7e415c22887e50a42058c06680bb00c2017c02e87f9194a0fd42608d590f2e35723fcc5bf20ae11443f28861019a02ec030805d00a21fe465983f501c60adc6648cd10c7e09942b28489193a325c218803502b6069c66580650dca1b423cbc63f0f2e12223fcc45102a616fc3f2852102c613043e283430ff12186290816300c20fbc8178861206a3222430c4e109ce0d2444447e588a216fc290816300c2017482787e507de32ec26090348fcb114403085bf0a42058c02e805b07de41623cbc265086e0ac43f24451a0ae16fc2908163019a02ec030805f00ba016c0288b6d16e62dbc5b08b6908a206c426282b707ce2dec5b8903510c21224432841d086e0b8c5a9879704ca00ec5b3486180b6017c5b4806116e6007c008847f0c6a0f245be85c310c140d606680bb091a216431384f9206a21a282bc05b20ae2dbc1358b7aa0af0fbc0308c7704d632225bcc06120ae0fbc5bc505780c2016c82b8b7290c3168c4305059997613040a987c50aca05b269cc0611a7241561f783f71b31411e02d83ef07d62fa2818c3f51ba1356e2fc8d9e9a57411c2444c1b81c6018402f8d2b183600d43cd47438e863a8269cc06100b6346e5e083eb1789326e5f183e717b5321e68783ed1a19321668c83ed1a35320e030805f2062356a632c3f71a7121fe1fb8ddc8b7f21fc030805b16e616fc5bcc3f7190916fe02d806110fe2dcc643805d18ca033405d85bf20aa15840b3815307ea320c82e87c509b61f0c7d08c9b16f2))) (q (q (ReplayFast.packedGroup 6 0xdb4839507d80fa0ee41e0907b805a41e60bf819a9dfb1adc77e50778d6a1adc04d84610d42187c20d8573073e0e4c32d903b06a6123407e81989df31ae435e8ef8a0eb1a0426650738cfe1ac2838c46105aa41aa837c3a107261652836c1fd03de165a835c2a10056106a802d00520d624d257dca1f15f6289a835c4f3128941a68118d1d9a3a1ed2833c6550c9e1332832c32f20c706f4086818ca0c30d8c4f8505f89de24ea82ec67b0b8e16da82dc4610c412bee57d8a2ca0b33dfc32f905797461e0a74cce991fc5413e1af817106ad412e2e28573200d411e2e78d588ef705c41af877b05ea0d5a81ec781206b1e3c315503188ea18aa817ca5114d229b45138a4514c214947f18e9f2047199c2fc869895f728a45c48a2095e72bcc57d5017a02e0b7c15882010762163a80bc4750c6140163ec86b31e060fe435d8941127640144a342a384f20a8c13b50078cea16da579c5f915e5401649c8b8912852cce2fb85ff16652bd62fb85ff15e93fde2fb85ff14c53f8e2498f069c9f124c783865f1c9d3e6601683091f17129c32d4f038d7a3c0a7c3c4a702723e2a781cf0312693d3629487429e8701341e54f1d8c7e10fa78bc5250e853c0e276893a9dfb289c77cca5109de29aa777cdf31891393e727868a9daf1d647a74e998ada3e1c3af47d98fb2026c0cd8f910806101c0c0817d1d313a9e5b9816c9d33026c74c8ea705613a6603e8e989d4f3a8c1768eb09d47007406582a09d3307bc10d8e4a9d2b033c0f04e8d8bea2be2667c3d30b491f663ec8cce9d1707bc2cd4ccf999e24c2743c3db0b81392e15080cb005938ae6f98d389bb3171c2cb4d7d809a10fa667c5190cb20d5c1af8fb304fa0fe46ec8d7d199e1aec4a0894712863dfc2fb87790f6e1a6c32f86691475333e6be835f07f225044a3893b199e24dc3bc8de18f6e3a726efcf7f0bee1de43db869a9afb1adc3598d7c9bb33ecc35e86b91afb24d465f893a9af70f04681c2290b351f663ec8d03126134763d08ea09a070a340c48403080e01f43e68d03005a12040498d1c9a7317e45c14d1f836a035268cc2df056133361e0843e8fb334e44ff828d031234e46668403080e01f468c87d91a3d346614681891a723334201840700fa10fc3ec8d031a3200b26aec21d0b35356610e859c9a3f340c68f802c9a7313b449a4d2b843a165a56ec4e115b934860fa82d10541347e07f821b0561347621f8d19809a341617682b0999b101c04c8ccc9a070a240c380d499ff298c2ff8a7099a30b543104ccd999a06244984ccf92863dfc4a34ccd80fa1f34016828d126132fe27784d9147532ce06d8f02994b069c75147bd81b61ef25b3c66716cd327603790068367015c0d94c9781c23b5a3c9c1af0f251eb615a87ac8fc711ac3f1486980ee21a264ac1071ab1321601d808299070fbc8184b898bee3f8a01ac03517112dd61668b7498db00e40404c65892e3e623e4c1c10f9111460e084508f7f00e43df4c4986c63972609c1c71d19021606c808496bb07045ae4bb7976e304c0504c45809208b2617c5c907b9306e1c984b89827005c00c829b01a610525fcc64b0a152f760c1851a9777060c5dcc5190cb20d6a5dbc0bf01820a6c01584149767119c5d7c2d501a9218e03a88631bd621c25d3c65306a92e8e3d0868a972b060c42b4b9386020cb25c8c76d0b152e3632b85bc96ff19641984b7382de050a051c0f30145187e23082d50bca187a5b6c53d1f6522ae45184f3115521fe33686630cd22d2a37fc6ff17161bfc0a88bac8fc70fb43f1477d90fe1df45f4487f87de21fa399c0310e652d7608a900490d3016c0768e2a8463079c161823090b303b47a14857893a1462429c65b0f52213e2bf802c90930e4470348438b5640423ebc1f51c951cce06c87328fab045428a8df48f93117c289854c8e47043439147c78b0210242f447c583860dfa30ec1ed0491186e30d80d30c391f0e14882aa89bf1b1c38c416389be13942758aea8193011c03540378cc215ac7fb868a8037168c80b4011806e00441f7805d00b60fac1f38b93171a2e5c5d18b91197e157c0b18b95097e006c35d88688037017402d80c9003613cc27f88430f8a215c0b3850303b206345bf47bd80723c12372c71904611b46280854888a3144c0c6414f83460384019814e80a312b432d4011806e0fbc01b84c300221ef442c84f900a21f1c8174011806e0f9c1f5805b0da22f648238451029a130c02886e50f8600441a487c48023007c0088e5520451f0e02d806100ba1f2443481670ac61352372c03707ce0fac02d86d117b2017c5dc904708a2053426180c900c2017400d84f310861b9426a8e550a6e14843e18e8b10a6059c0ec8bb30e8606340f383651d4e2e9a372c05d00b61f140b381d90fad1b46228814d006e130c02886e50da21f542b081d902c61f5a3eac7bd10b213e43e3c34910d11ef672a8c6b109213b427988888da3018402e87c509aa158436846e5829a130c030805d00b6059c3e284d50abe1b463e38c6b09f21f22360c6b506fd01462288051029a00dc02e805b07de2e2a028cd3900b600dc2df805b00be033405d805120961232028c7bd083a114402d80510d822d6c01c805d171604143728bad0da2068c3df84bd0dbe1bf409246e580a200dc02e805b0ac205ac0b186e48f7b) (ReplayFast.packedGroup 6 0x41761de84baa02f187c03e8fc1003e417480b8def1c96420c25c505d8c3e3f0400f807d1242434c86b8def003e1f6425c843520b9435e04b83bf087d43561ad835705a60a6a869c4551c12106c1cf84b8a0d7106400c802b003e41ac30f50d186023fd2429c57f10a60d54328837f048a1702429c027060e214c1aa868306fd420e21a9082a19f195c1aa50cd874a1b6a85ac5790422165a857c5730b861652853c6810cb5425e19e8cbea09f0e9425c4fe386020da41aa4fc19f42187a6d9d04f1cc9187e30f8db3144d39c62ff90b11ce22e0a781c3010cf2196a3f2c7e5053537861bf835486bb0c041ae46db8db63faa6d9c6bd0d6a378430f8a1f144239041fc8a2d0a4a36cc7e090a7083611f47814fc19c820fe420b84551e07118485a8e99144936ce30f8a211bc2287c516852507f2288c74c8a251b6643344be4db39bc2187c50f8a2d0a4a105c20c8a0d01a603441cf8393213a28b44f2837f06c60ebc6d94e99a16239c474c461f8d6a187a745c39f0999393e2e485b68c3f1ae435e861e8fcb15e4745461f9bc2187c1fc8a6d148a29ac7278a508c3f1ae435e8de10fca187c72090a70836118420c847d216a263c1fc8f029e3b0d7c7e04f039302260c7f185251c9e1d8453287b91d3317fc33386988c3f1f946f0861f212e106230fcf031bc23c7430f809b042a0aba65fc243215d1f963f28de107f2263c4c089831c9e26323f2cde1219a39041fc84170832034c1cf84f31492295474c827d0fca32fa866cf030c3e42ee1778eb6a15b0bd41ad4f11831a3c441ac47578eae1e726f0c6b51bc142562b586611c01378685690952176378486589349bc31af41fc90bb144e24d45168a231442060c36a8bbb0a32287413e86591ea20d5c3bc835f1bc13dce2ce859707823dca85dd095215a42ec49090cb8806060c5dd85190caa196472183570b360b4c21a829b033242fc00e8fe6a193195c72150c786021a0c19850c589463f6a861c5150cb542ee35e90bb212a430c35c89daa18742ec84a83f9218624840c186d517761ae428c827d0cb23d441ab877906be1edc52a8a3b1d3a29ca861c6b914b943067f38196a177425435e90baa17f02440cd50bd89463dda85dc4ef130542e61218eb29fbf10b47ef858ca16f198434540a580920292856d095215a2eec4904fff873e3ffa85ac5c3214a16ec1258644a16713742778b0ca16315c42ff85d8976f2edc7c750af8d062e4a856d095176e3e3c49050ab8092027a5d3c2ef05551f967ed87e5099a0dfc5d3509f85de424a84bc3a10b9a3e9284ad0950d72427c84b8934a153216415850a787420e4c2e68594a14b15cc2e18596a13f425484b86bd213d428e25581890a31428622a8414a13f417c4a2509d86023f52830d06114d9426e1cc845d0829426632c8356a12f060c28c8bb909560e7c14684151c6602540cd50958c3e2eec7815093843a0aaa847c3931ab93c460c68f108fcb423c0df81c30fca0d6a847c35506b2194c0de84d692db13744b6508b86020dac1aa508986b642161aa81bf0319420e17782aca1030e7c08a8e33083541f633e865aa0f7115424650778d021702835c07d1df9417603e839320f5415e29485049c970a3403e8e4b003e3bf400c83bf0132411e20d8455087d40be27c84ff1215405e00c83bf0132106c23e843e9e0f03441bf4efd9bde12d2725c07d093a101c20185191dfa3a8c80b809b030205f43ec8f071c95405e24e85191dfa24c2802c7830eda3faa783c1ef050e0ac406a80fb1f7d3bf6203807d03061f340c4828d093a00b43ecc3bf0971187e3ec90050136187c77e8f071bea066a783c02700520a84069841a9dfb033c068906a9df306fc1be4afb8d7629aa30fd0050fb2187a3fec1d91f7d007e00f90808feb0bbc158461f851a0a2413e83f90c3e3c743fa87fd15f63be477e8a29145a41645154efd87f2420c2798a6f1efe29ca77cca49148e41645254afba02e289a3fecf1d20b639041fc904b0d762bec81787fd210617742ef8ff70ae2299a3fec09b0ffa41f482347f5851a187c04d827d0d6641dc77c87f520fa40ec22a841b0742357277cc3f91dfa1adc77c8e412106177c2b4857120ba29942778a4e9df3421450f461f84fa0fe477c861f1e0e4224845878121061e3c5118a2920ae28b2845c5df0ada297c7bf8a5aa107026c1fc9082a11329045238a4b1efe1e043c790578bee3d5431583a508d640ea80dc66b06c61a6a783c09b14b2289c783901789e629aa783ca45144e124c5368a6907f21aec5288f070eba1d7c3b686cf202d187e77c827d07f21acc80d861f20e6422c35b9089144628ac82b89e4a1134224847909189de2932847c56d0bbe1e0c3d084ef13d64236332868aa113026c8448a5ca117290452489e920af15b433290570bbd187e04d84610c3e106c33d839f0742066c1a9865aa10f074406a501b8d663bf277cc28d051209f41fc86b90d6a3be48438a23143e28b4515856d0bbe1e1c3bc87610f6e406c35e8a20a03714944168e65189205c41af901b13c9421e35e86b901360fe48438e9909de2934844c56d0bbe420e3c3876121053a6652e8a731d322952843c6b9210b29242778a3e9df33be451350839e9e05c40cd4f1d81363c741dc907d2103033420d4f1d813640ec78e84550b2a41fe1d0841aa0e7)) (q (ReplayFast.packedGroup 6 0x60c35991510cb2435485f835706b6007428d84032181454e0c18f750a3a39348415151830614747ba84031c9a153a8a7ccb50c61152622f8548a26b3d3c894cff90bb1448600f8984976f43541ad8027176d43263ac876e976f00ac25681fa884f11c421347e58182153a00fc01f0306448489486b921924484894801f0d66060c5db8e4d0fca3ebc32c851d08be449620a80192275448600f818305f6390c189401f803e43943599128a20b03f40f0904581a2122a812c337062138d622f841696e308842cc4b53894a196a115c455082d085e2fb81ea803f007c10b86bf225217341154b0187f23d3a115c01105f644d40bf822b1bc644142ca8597077238123b4c3f9074a10e210bc769042e26e410b801f09e6275a10bc769003e085c27689c3136e26f458083fb135d2c062928b891d3213e457b85c31601085e3b4801f22520bec1158de3224205fc27689c3136e26f417d89af0a4a0fec74c897b09f2085c57b49b18f0237cc87442178ae61a045b8865b094a454a00fc5cf1362449435c8a97003e0ee410b89831362449435c8a97003e0ee410b8769229d085e82282fb1eba0d6c0df817f042e38d47b9833b003a032a10bc217204a38124d8cb5322aa26c25a9c769083a45445a991571372396c8acc4db09ea23f28abc41d22ab1da48a88b531cb6399e276915496a70bec1158769224205ec0bf8de316a6399c8a9801d204b4094065515589c213ec4775153878e38142cc4e67894a454a065c2fb1bc600b473380cb06fe3d728a9c67716a6196a115c22b062545464c1914f89da25f28a6d13b2297012c0cd5121a2424354721801700560f1c2cc51498bee406a8a3c33f0d25007e892801f220a16528a2c3410d25450e1fd8ee29f5f0d6c7d783568fcb060c3b483010fc944be2fa8b34a19331ac2e790c907822a5c897514185920d527e3c78f0f1a1e046f986990d3e191c7e3513f8bee19ac34c513d88be10523f2c35b06ae0b4c3f24bb783062edc28d50b1847a16f2392c135216109fe0f486c50e4a09fa856c27d215944ee0cb819b01de02820f1c13503c51f963f2829b2273005c01583c6a26f011c13a5135a242390c2cb4fd38ae63f4a5f9c49317e544ce2e682230b3944162bc8577220944c629e86d4a25f44842ca859707723914882512d8772166a894d12909e62632895c01121f544a63b4897ca24f13d488a4285850a1a2a666c0971999449600c80970782411a891c4f915d92d4e0bf817b030601e42bc85771c662d4c88251218cae15e486a511f8cc2299a88ed11b14aa13b4515511b89f213cc5105115922213b447b50fd812e066a726c0c31c9943be22c84030871420e22f854e952f01dc03e80b9018e2fda4bdc97b152d41168368e669cb343ec1aa4163952e13b427c88f702c62b8254bce5909e62a5a733d1152209396656c84e715d5378e03c802321a92e5607e8e66952f136c589401f8176007a4bdc4ed09f2138457040cd8cbe19943308a96803f033400f848d08711da625d83bd07760f0c877876905f6396c5d28313042e390c87e910502f641123b4ce5521de1acc25d83bd21de1ae42428b950a8e420c6f1911708ea412c72c84b502e212444bd87690aba072c0ce8b9d01da43e40b783411f9943be25d83c30776446c17d8ba50626085c0089104972b12745ca81830a3a117c8774e599cb22e740cd511b9caa260c27c84e11475446677189eea1cb0bec1108312848316f42db82410c41412e27d84e11189378e88b90e51bc619d4720904a9bc7285c5238a6907f6378a88bd1171496148c51e50e59472285c5238a6914e2298c29190e4a22f149c2928a2e96a715345a95083947e28c45098a5114ae294c1fd9082a22b032c14d5113a21e23242758a30a22328e474e8a70a21f13f427188c4a21b43d41ab910b8372065a4bdc75b131225ec6fc8980a2130d5c1ac807b21f5441e03c807b06b12eae05c80c303c22eaa882d0fb005a440e0bf90d4a1ff432c0bf90fea20313fc27388fca1ff432c858817b027d43f65d2819d032e2e740bf80bb0059345687e8dc50ab6345287ec5570aaa344a87dc307061200b287cc1d7033a03b40b350f78af207fa87ac197033603bc0f05047a08e10f2879c43d21e303cc2464a878cc6199454350b186020db433f90b1066939d608d8e75039d43be1de90ed87261052875c5f7208143a62b885ff1f8e2e0a6f1c46f1bc5439e34182430ae6171c2dc50e587f63a6285cc6832171438e0b88df8a1931654864859ca1c32e8c3c841eb83d63a8286fc35f0fad43762fc862aa1b716f42dc90d988ca0f6a726c0cf038e3932825c5730b8a412a60dc39f1835420e24b85291f861412825d04b0b7a118416c8620a0af125c82b47d78cf20c041aa83570fae05ec0bf9082a1a7172c71350cb86020db41ab50bb84fa41ae180836d06a93f061d08594976f2eec8658bb69c970e4c20c461f8c3e3f048354853827a135a30fc8530c3e2624725894110a642ec4c45083866a2e4c1a0813ea02f1a0c2bf865a9ef314a42928b1290a73f0483586b51f82405c013802b0836034c0688853051a42ec78848539f82405c015841b08c203440698307002e187c00f8e4100fa0fe47bc898f09760e948418853130d42c63eb83549ef341744c2485390a615b413e8f791ea1420e2b68f792161) (q (ReplayFast.packedGroup 6 0xc14016515b88b2121a8abcd9b1b460fb45e349cb939643d28aacd830ab63422584c5271611449e09e84d4a22b449c88a84fb15d5454e7a5831305fa00b28a8c4ed09c22872891c4f3224544be3428e68a24b026c21d5121826a0caa88fc659065929e61b18a78920f07642b348fb91f6241c29488fca2232424881c52312092a0e1b18a82938b197c4e250ff818203440f050bf8376153a843c1d7210d423e0dc837c939706ec0cb46378aea34ac2ba85ef08c20874155863713954106047819c9e2712ac28c4d1d89e628b2667c5390276135a58cc66116312ee63458ea1223d272e2cb82ab0b8e38620e6c575052217ac0e6818317720d6416d86af038e3c4a0e6c9cb0399276e2378a16939f0d8c4dd49cb8522026c10e82ae938734748204993811e0ab2355c6ab0cb5073614885750bde17ac230908f0825032e06581cd1326270c4e58ccf13b6197c1808313097608041d287269387264c0e689cb1386273a4e5c9cb217d40962738a389c9b39347d849cb81960c0481249938196264c27989caa1bf07ac866c38106f5272e4be8339115d264e06590bf003e0ce435d88b9938213d445c48f791ee13d486f40cb803e1af406581cd1326273c4e184e71395273e2738e55139d333e2738e9e93b7139c72a8b1a9387197c4dfd0cd0975264e06581cd13b6262427989c3137e264c56bc36306f5277627f88c293b70bec7da80cb115f13cc27f88ae91e713cc27f88f291df13cc27f88ee9163139c27f88b0936b26d426e84f7116126d64da84eb115d266e27984e715ad032e85f80cb039a1a644e089db13be2774667899aa1fb1a042dc49bf938617dc4df4ae19f9a059a47bcae109d223da86fc4db12053d767ad8f5c9e43134c79084cca1ab15b47f450c99f9a065a688cd111ae60e146c350ad84fa42b2860c1830a3942fe34c898ca16318a436646038c0637e2856c3f90bbd40d605f80bd06fd40c61d190fa9fef0e441ef4fed8ada17624cac2791db609ca065c1cd05f60c4c721817b062226540654fc7859a0dfa7dcc6bd003d39367e28bf09bc71a0c2dc4db39c460c3a667c5f71fda3a4c80d4b338bea333a576c52f0da92a363b89034938b19a43358a8c8d331aec00f41738cd214a424b81730d3115460608550936f124c24b8ae0932f120423d80d4839b1adc00fc1cd138a26dc72a8997039a007c5764b1586c61a7a56dc4e315b52bb627189c8932f265c0e6caed039a0bec4c14aed89f2073417d8b3293ab195424f90da937b1a0432d884f8afa213a392c57f216107364de81cd13a914ee0c18356839b26f44c181cd0e4a15b432f853a939b14a46d94725839a26f439289cd1caa2a1e2738a30939b26f472a84bb074a27342738b14939b3ed41898201137a43fc54387268e4b07344de872515da295c27b8fb5122522261db84b8839b26f40e68a55137a07344e683131112378c72649cb9caa272a4dec4f913793b0672a8a269b671e7c3ce875b1be636cc2834e9f9caa28da74ec4e309de26d24decb331d3a26f2065ce9f041e087c19b80ca9d3f127c25a4e9d8626378c72dc0111c9b087c1078efc9c47083c10f802c99230dfc16d82d70b7531ae8858fae976f12947ea49bb8a4a2fcc74f8e5c8e4b1c944dd89c5803e274a4ddc9c5003e1c9427789ba938b1c944cbc01f039a2762392c9b713062edc4e689b7138a31ac4cb872509ee22d2635c9cd136e27542b686651f2608047004bb7936e26e24e6c9cd136f13b44db49d7843e0c4a4dbc9b712f91cae075862905761caa4e2c9c51306275c27789c5166707344c649d792fa271617d8fb505f627144eb90ff150e27542b6853b8a763802562c7710a7631724ebc9c5139b07344eb49c585f626f67da89b7039a13bc27888b8936f0bec7da81cd138213f44574999875e00da301d0c90c051c46648878c816f02dc388852c8d3f19a424b852902e61a720e6c1cd0d3e260a4cac027220522ee2948ac4916f025c0ce48b3966644bc59b42f789320bdc326453b84020c4a0e6c53b039a1ae44c541cd8d72073429d8e5b1caa22dc27889be8a7714ec0e684ed1caa25f229dc1cd1166395429d89950a4a13b417d88bb1379265627689b6917717dc7e3903091671acc4598e5b131d22ce35981cd1176395427889c28faf0d24349469f85f63ee20e6cbb702e21ae429d81cd1cb61a7c4c58e5b1d8226043eb897e8d3f31ac0e6cbb702e21ae429d8e4d039a273427288b6839b3b0445987d71162272c0e685f70d3e1ee43b584751c451a7e624869f21be26523ebc6691d4a1d843dc8c491d3a1a641af85f70fae2662459c8b309ca2712583c5250a4e2c1a19dc33b0621393635989cf09ca22ea5dbcbb71c9a396c8904bb78d6614ec7268bb71fed3b062928ec0976f396c35c9117215a0c0433c87d7176e0d7c25d8989074a3fac3b78df3222217dc34f50ad9cb6445c35c89890ada26044bb898b12fe19ac62485f7092e1ecc3c0864d215a2fc27fbce4d18d7396c63548fb8a4a149c47d4e4da21a0bec8254c6b8d66263a5f8c56d0bb52e6e7fb85f514cd14ee359818317362fc436a84a30a76449428e4bf18306454c32c90d5002e44ea5cdc1831c9a19dc5f884a30a3a31ac2038b9b21fa43ea5cdcb9b21a939360c186b3003e454432c849d0952435400b83cb217e3934877854ea17f) (ReplayFast.packedGroup 6 0x46b41be52b981860dfa5c6c65317194ade05c801300d50d7603d807906da0d7295ac30123594ace03e807b0bdd3e7603d80791f394ac6015802906154abe73682b0a55b0ef45be8f849d470abc1588ea31d614aae15282cd06b606fc06a4f55887e10ec1d283f91ea94aa6953828d1cb14a9e016818922114a9620185310a2d4a8e2ba802905220c247b38eff06b611840c48412a54301ec03e8efe9a070f0c681529f85221f0c15780f1013d4a762bc82151f094a6e10c82aaa5330ecc7f54ea988c23b92042cea901094a5694a8a2aa52f17042e9529587662862093c105024d4a4e21a8f46a5231dc42c7528f886603cc22a8488a51b0adc11947bd834e1ef2945c4371e8d4a260d7918ca50f03ec158528582ce09bc0b44b2f95e213b4597511189e64442934c33d24d1444627c8ae691f723ec8888912a5071a0c19a52818af617aa142c5710bea0a1293fc57b0c1e17aa93ec08f056147e616f91f8a4f70e7c287841aa4f3172c6ea5277851a0d6a776c0171dd949d60718eaea2d745ac016514fa29e163a939c40b17b9469e0e091a6a4e319ec30785b8a4df128c8c4401d8056008c00e80171cb149b624e830103123ae2935c685026a134a73ac105034639d28e5c0432395316624b8c58a4d304d40b551b38bee176a861d0c306b51b1e2bd91b284071c6436382029e470cdc7914e498bf2199c72452678c0a3d128f8c07b05aa47c2932d223123d447e328911e99d701cc0388ceaa4c7130c8f9526185aa0a8292fc45707c13bee2e68f648e2b188477d8622824b1c5437041098212049292ec1fb0531496e0df8351031d496622f900aa4af14040c652558c4216e2929c0ff0911494605e80d1091104460888144a1db11548765247802a491a927c04d005a0eec91b524d80e601c4600524b8e061c22924c591246d491e01483c8a48b00ac014830b0f51490e6a383191b013cde07a8f36a06340c41aa4ef381d23bca2e2c5730b8a165a920d0f5036e065a8cfc10d233d1e5607a81e0801b11741cc83e2801300240068794a47f0e4c89e4dd98ae6376291ece6d04e148ee205851ca47304d40b65237809a08b2187c34504420c3a91ac6550a3214741d0913c973f2e7c34e523388be104a918c6590ca61342917c52d02ee1c0c3b1522d88e20ebc65ac62b196a162219dc2f9067548ae341857b0b7148a63ba87b6a44f15d46ec52258822145a911cd3924433a4c7dd521f9bda09ca8fcc56d0ece1de48fc858aa07b40f42ec521d809a464a90dc53d1e7d017602e9109021a00b290cc5a31b39485e14a8289003d3a060da807901fa3a02816c6bb205948560d884c123190b4603d82d101a9484e08381a102ed07f614e829903fa17a264bc557034e325a908c10d08a1483e2f28cd0a41b15d42f5520b8c0e17aa904c57b1ecd42660c190988d5b194c32881830d5a3dd2903cd890b463602902c3f90bd1480e2f28414a4030fa46ea51ff84023eea870d0e10c592ec60a58149176147f632b864f066147ee5da85a3178147e65f8820104fa0aaa8fbcb7d0b351b267b38291219d08c60f386c9046147ce0a491f2a3eb026c21e50718bca41c2434c1c710d1321606e8c8498db036c63647ab829a1eaa397c0550e5d47ce0d1918c973301c45cc4e5f808a397a1a3d165068d47c607e8e9aa3df149472e51ed817e030431051eb819e034431051338b9a44cc1109166a3d301dc03e843ca3cf01e403e851ca3cb04e48f1c4d3230213428f0c07900fa030c7638c9e825b04b4198516ba2ba45aa175c2eb0c1619128e6c6830486436a8e5c0ed014144ce8e591330b9a42d48e65133878644ca8efc579042208ec18181fea3bb08ec0ff51db8e061b4a8ecc5b30cb5475e0f0819ca3ab071c1be51d3a1fe06728e8c5170a3a3d040e080d4a39f1a0c2de51cd974a3bf60088efca3971af488e51c981f209e28b1c3c322c5471e24e84a11be947160dc81bf0331470e2bc82150b2d41b683682a09d2b02fc74a51c1836a37d27bcc18103352c8e1828df496133de45848b22a37f11f47eb51bd805a05fc88451bb894a0e8a5a9c301225d2c663428b5290ff21fc58c51b983723eba8dbc52f1f6546d61dd9014a36718142f54f8b8d023e2a8d8c1b9235f45b40f051ad80f201ec1ad51ab9afe364434b8d94a32701f48c951a98a9a1f248d3c1c706ad46961b189909fe745747f951a39d8a146c87ec4590a9d16ee2dd90fd1c5d3c4e0c08f129fe7128c7f951a185920b3c2f5519f837a04fa8cec04d0b29466e0f7829ea33306f4086813ca32f06fc6fa51958eb220b28c9c3930059464620c85770726166a8c7c0d3053146360828124a3170b4c1505189873e104a8c3c331065a070c09f46378aea18da818c6590cae40c22a8c0bd0aa14616841851ca307064c0b7462585b618928c0c46307b9321e2038438975b321c5d6517f9e524044322517b895606048bd917da27a14728bdc5170a3210540c08e32a2f305f428c41c982f60dac0e88131039145de8b28310a2eb1a0c8ae865aa2e704140d18e6ea2e30e448b2510189f244028b7c3310222196a8b6c0bf017a0df28b5c6851f150c3e2cb8657061d45a62f7860b0531459e2cb86570625459617e82ff0059458e1dd9152a2bb0c0c8ae51618a2e37d271cc04b1c71457e05f80c10c4918de31b85eaa2bb))))) (q (q (q (ReplayFast.packedGroup 6 0x486341824306023acc19a83571caa467a043c12107021aec53586bd14d204844c486b714da021c50a81c925ee296432f8ea106f61e7c31487710e9a15ba0e4ca6914c217e41bd4121928208d435b8a6d0d7629ac32f812107122e8c39b4121839608d435b8a6d0d7629ac32f8a05204e29140e4865905ea194c18089f1211a1e746f987310d3a0c6c294812109a228da0e4c6bb14d61af4534856708d607244f8908d0f4a1b3c31841c98d7629ac11a8a05039213fc46741c9a04e291440688110392078c1b482e3146e04d419e82d085c71adc53686bb1e9a29aa168d2390a6a159c07c80d483c7072435b8a6d101a0d5c1aa81710306291434f8a37026a078c29a90f905a108d61c189410d6e29b4502835f20c20c041ab8183148a0d5435d8a6b046a233c48381d905c613cc51342e39caa12ec51b819d0a5238e41528d06846b1aec53584f709d63a7c51340878d7629ac27f823508da28dc46786bd0d7629ac20e86b714da29a4405880f101a204475087a50f3a1b3c6f990dd0c6218ac530898905be0b8417185fb06ce27c48308c4908ee1b9c36e83871282021c04d81d91d6e06647e48c1088ef14ac5228a050daa25021b3c33d06cd11b635d84e714d50d9e35b82cc846b18bc52c86bd14d211dc23686bb14d61adc5368ea10f4a1e9c3ba87390b4a1c4c2fe8629140a08d41c481cb12823efc4c4423594c229b4407835f06ce41841b18697197e08d41218d5f04d63502389c6bd14d21aec53586b721be29b22d2c65f0bf200dc1f285a48c5f1af435d8a6b0d6e29b4534898925ee29842fc90de891f1a6c247862e8adf0ebc7f4842f0e4e15bc38f803b0e261b7a5a7c5f90cce1c425a6c45b16d52c9e1088b268b4b15ac2d24b49a66637b41aa4b47968e2d242ff8b4c968f17dc2fc8b4696972d2c5a885f5169d18f622d863c8407079c01d8202a68315c42ff85a6a67f474420780d50a7f14fc8bc533d8af615fc150533b8b9a34aa546c5f7151a3faa8acc5ef0bd2399e16a86228e231c443154ad98bf232d2477c4e711dd23c6733915911e213a456c533981f6078299bd2b11e5948a62fc8d392452169a99ac29703fd4cce16b82489c5738ac3b753318402425285ec53d217931a62b4864718d217aa2d9ced10bdd16c612185b30b6207e4185532f8346073a779c1571de545c60ab866e80c301848b84089889e0222996cf2d07b54cae013802b22723dcc1e54e939d263faa994c5f717e114b622685570a594c9e024819aa64b02e406181dea11308ec89745358a6a159c22b84d49b670d0c25a8659093e12846d946eb85224a8c0e690888c4b1bac3128354a6473dbc113859aa643089c8a9531f9e5a0f7a98ec4ab09523812734d1650cb50b3634082431cd2448409a8b530cb2195c26884d322da118c0e383d901aa45d41668067263209c298dc5ef055e11848064b3996122ce2299c53322f13c260158299053e0b543e34b7586860c52593cf6f0b312c9614882ae96170e8420c47f584361fd2548c49b093e4732484d2670d8e385c81048798c0a482243ac60b1e1119761d9858882db1adc33186610cca197c32e8875164a2c2c5488b2710f213fc4848135048637f419e8f7709a644bc195853507b24574033931902da2dd413845b78afa0f642db5319808a05aa791c2191e454c5e1128f92a62b1154219841696c701f422f8b62a62732f463c814b17894c462928b109653148c58e4b2196422c1c5944c618052104a2a4c1c10a912e2e0e08df496470c045914b6f96de31840ac8b8a96df054c0a68b6ea5e3194432c832e9f870fec7e18508996b15ac65a405f80be4bc2987c0ff1c3d4c3617f8f94a6170c0484149cd892e2732984c5f719414c1e20885e8a60b0e941fc91f49d1f4a0415585f31d1d43268648164a1073dd486091a721054c0e0e3854ea6030a442f752ff881617ba97ec0bb172a03f490e843aa5f703cc04e52f9812e0efc21e52f7843a37625b5c2db16d5239e21a8e4a91af235c1b188e68463041418c8230a5eb10cc7d48019214102261c68088a5e7012c8c94eaf8c36188c23085ee9cef01dc04b91bc8247048c73b8eaea5e307b47ec52ef88621222976c06101aa00941ee52eb8aea166a8f8c01123e14ba61c888429d3703fc74d473f8bca4982004c73f00120f52354c6a90cb547661ab82a08b6316c48ec4e9b859e3a6a973c1fb05414b961cd84b887c711941f1412b800a001c09552e38c520b92970c3991c0d3f663d48fd8a4f7117c93d413182620cba876c43121d94b7e2898e40a22b445496ec4f309fe13e447852db954a13c455652d985de4a6a541ca8315622acc01b8ab895072a0c53f803714fb0d8c53e4a7f86c629fa8d2d1a51359187630e827a98af2a0c55c415b82a605640ad8c56827704ec34284d0a253125c89452d78346130c09452d5820a1cba969c04d07994b0e96182aea5a30d6c0df8354a59f196c1a685eea59b08043e14a7b86c629ea965c54d23c20352964c3ed07ca2f6a963cfa507894b1600b802b0795429e24d90a69dd705bc77581669cc70cdc7314bfd80ee01ec5fe52c38026008c177822ca2530fec8948504a3c3031c8f052bd818a030c03d8079256a4af2154c25305514b0632986570b6d20ce7ce8832a57f3c342f652bd86fe0d628a3c679228d4aee06280c30d66) (ReplayFast.packedGroup 6 0x198c5474b1980e601bc03a8c268fa32c648b547cd8982130c6dd46c1996e0e14657460b8cb6181e25584a90059178632a8c1088a315d4142cca522b102ee33082848117022c05d857b08a2250c30386c08177022c490893105223d9c905860f18c1022e490893105221f443e685e12602022c05e92d1061202ec17790610f8631cc20490aa817724c449082910bc23d9c305930112863a3c757408b926224842f08f670c1602ec609930105221f443e6837f01aa0d541ac830901160632305c6130c16318622889428bc302ec49089310522195c2bd835525a211441bf894305b61b0205dc92112620a443e887cd0602422c1aa83690bc21f0c59280f101aa304c2c0857b08a2250c43a80bb0bd9304e98084611ecd1786498892105220c041aa836921161f342f093011ece118415f8c1321f23aba609c92112620a443e887cd1cfe4184049808b18c11786100893112420a44180835506be251c2ba857b127a24fc33385e10bda17cc910869a8bc315ec22889430bc21b0635c893f128a11444a1892112620a443e887cd0bda48347b3893d0cae16041aa92d10d8224bc8358369266202ee14887c31cfe1014207929f002a02ea360c317212a08043e182e90d81114649f892112620a443e887cd0c4e114432b85751f020d54968893d1826251486185f30bf217b44a3836f212a08043e18b2501e20354202840f253e00540c650c3928a2484498866121c2425416f92cc9827189c228893f218617e460950c392622484148865706aa0d7c2ba893d127e430c31682df0f8608049118c12a1870d7c3c68df31706304e359894688a324c449093011ece11842f9893f0522250c3e887cd218624f4609862d0f1e1e443b887a11f7608043e18b252342386407880d506e24b4485b8359128a061c2284c139262248498087cd05be41843e18049040242544a290df1826104487d4e8f924224c414892090c1e17cc4a390f9060224bc80d87b70d9e3a3c49889212412183c4a385f321f20c04497901b0f6a1e8433583090af601f449087cd0d1631cc4a28411182543e649889212412183c4a385f30af60a441aa90df06be0dec4a250c3924224c410e87c3164a4bac07892929827248449890df0ca619648618f670be64c04148845106b2304c16d86b3127224bc1fc89470f8a406c3d9875b0d7624ec6f590f888a324e449883090ca619640b8845120c61acc4a3817321f3134449b50dfa1863d9c148835525a21e8a861d30105223c0c33c83012116430c6f88f8081773c44068841281170bb4830808b0f8602ec05c841118e643ec0c48f8098c3030405e80bf18c23c42840d21323b60192832c583051e17aa830c291055938a62309202976701ec5d94955817a0344246494992922552518ca570a5228c22ecc41f0bb1333e6678e289a4b155c2aa8d24a08f128c26850399b5648646a750178372077a804ce2f0b813d361bc90fb1f5d019601980e102aa01925a5c0ff09192d1e5a38b4a984b01cc0378c249e7b0a449064f378cb2127c2508e230625330625f84c119813b0632986570b713ae604d90469d3f15ac7f44e8b851e160c8ee4e87851e07fa742c3051d71397e33385250d39373e6e784fb09ea28826e7c8c909da230a6afc45b09193566230841294cf4bdc53345398a7204ea5b0c15116c1350614585ec9a0f13cc4fc41178cae195409c8116999f46048284ca58c263d1264cce172312134a639c20d043600b2637c0c506f927861b189e09823045c4274bdf9be62e0a5eccc6f176232625a8c4a316a12f5e2ba8baf8b9e34aa5a8cb510a2d2db6251853d16da19f479e84d0974731cc6848149196d2dfe10e8f6496a3128c7d98f3d099d2d366f6824905b24832595c5cd1ab12ac68b681de94fb29f45584afb8ca619649734a998cae194c32c81fb1a4249842dc4589a09e1622547c6650cbe2a3a338c9c50ce22a62565cb09165529b623a8471159529ae07e8b4c94d3199c9a04a6182a24b5a405c027101518f607f863c82db154c0b64a598692434a2dbc6810b6d29461a18cac948b15ec93841f383e6492251bc15d1e6d2856230920e940b053490a47d78d121f5a4f8c06f249906460de8190861f173c18748f781e64a2a02dc05b1cbd1eae08287aa91df117c8d448cf8946474243fc30522dd1cae224872a90230e64745480d8cea3a1a405c01522f51f5e32f887e8f4f1a14667473991de23da39bc303202d1cc628a90808e270e4497246ed9c5e212421d46d58bd217bc2328bae8c3b187413c464da012332464a45498a261522084c1a902110ca6014802b065204f40a080cf07b20922194c32306523cb2317c055035e1bb22fec04b072610d41e445fb88aa4bba2d2c047086e38e410e856f87920f141ca84b48a5706fc2d0447782a23292040c0dd1d0a0202236c65116fd0e261c483ef07d60f9c5ec438987120fd41f88bde8713373c1fb8bd6870f40e46cc43838c9e195c98f43678be6439a18dc3870c610b4616f846b0c61021e0438a5105a228dc2768ec085c707bc93042d1810e138452842358b9e1f5a0f1c2f50c99044608884b4810f021c57d41c98cfe432c180836d20c9021e04386b714d904862338620810f281435e8a69010e14844e185f914c23a843cf875b0e860d7c34a9061060225041ab817103060484522872d144d)) (q (ReplayFast.packedGroup 6 0x2a9e04b804e94ef2a9c1b18a76a75b13cc27f88f48b830f642e053ab843e0c529d4c2fb1e02087c7c953a787b24e4a9d2c7d922c90afe1b8836f057d45de1a19176a7471004120539b847a4e6a9d0c19b21fe28fa9cfc8931eae223a67fccff010d4e760a084a109694e6e14681fea73327ac27789e492cb259426e896e967f17dc59f539788b618823d1c1bf0f4542062819080a16706f40b247f5812a1fd20c3c1872166146c32c91a6a167061c28e4cb7996e09d20c2c029002a39648848289030a0352559c61f0a3529fe53f8ab295b742cc56d5395862a087c8bb48538a7e128c7898852a727196417f8f20a723007c4bc538fa5b208641778ded056209d413983431cd94dce9b982aa9c0b46d48b784b5094238125bac22116e94e367368274a7170f2425c5389803e26a2829c22120a54e1e1b18fb0a70b14842358906a707213c2dc538196460cd21bac0c105e504c61ba8130a6ff483477f861508254df6024819ca6f7421c0ce5379894e47924b6c3bb12d94dde2508ae6a6eb0c048744d5f9e76426c8624ae784460844016496d8ae60f0c573460da3da357a123c6830c1a091c2dc496392da258a8f2c68523c944f689e861ea6e742ac156537191ee19129b7c3b90b293dce2ce83b91ee54db62918b34a6d74d9c21f53698aee333a9b3c48308fa03529b2c0c101a2077a9b1c2ef05223ada9b0c49b09ad14fe251853e83fb07f42f6535f8caa145a9aec0bd018215323f2c0bd0fc94d6e721801f1d1d4d6624e865a95cf37bc8ba4adb95b62b9a9abc28d05554d561b4836b01a90c8e32c832309ad4d4e1c890d8a6a312d46f783bf09754d3e32a84b4865f0c041978356a26f013489b534d838e0352166c33d0599304609c8c10a18b14bc862412d860a04b2635c245239d21fe43f9186937b12944de453b8f3a37cc0c18c490a423dd432c8c6b0a7539d60a48e74a4070bec98b8f8102fe492287dc18305f643ec90181c71f5d4d2e1d28f26a69314bc82353439f66128c9a18f3ea68f2e9479b5341974a4d029a2c34302d14d0e8cc84cf89aa133c1ec8faca6833cdc25a533f8bee374a999c1d9032e06440b453318c22184c06a500f8c22403c22e8f44a01340247a2532b83f60a7a991d0630669089625c8d1f0942127c112821300594c8617382ed01a9387605f8e1c828706dc0a1531d9b3a36941f28d928a87150c06a52f39f4212d425091d1a3a2066a977cfa1096a12ec250849f07924bbc02591d09fdf45bc25d84b5009a3fba168c2d120754bbe8a583c8a5af070c26b52cd819209c2920d19f2481432613390c8a21746649204a918caa2a4286fc1bf2215004600890dea02700448094bb380222eca51fc011147d30460088c108c17004430546078022181a2f0c0110bc11f4600887d09e6f004479b4c73802231ca7a6c0111e991b5600886d4a597004499f4a6b802229aa295c0110a5536ce0088db2a593004499052ab80224c72954c01126452d8e0088b62a54f0044995484f8022213a4dec01113790b3600882cc9cd300447344875802221d273bc0111ced3a0e0088e82a52f00449794fd980223f6290ec01124393a6e0088e9a96d700445b5529380224aaa945c011255145d60089174a4e300449534f6f80223dba92ec01125953e660088f98a49f00449274e5980223962818c01120613a060088e80868f00441a35177802245da8dec0112379421e0089086919f004446751938022464a7f9c0111fe545960089164a2c700448b149978022265a8a9c01122a54576008915c9c4700447115109802244227b9c0111ee53f9e0088fe69d63004475845a18022168215fc011057d39fe0088e7e9ed300447b44f0f80223c3a75ac0111d693afe0088ebe9c0b004470240d580220352016c011005937be0088deea4b7060c865432fa33e0cba926c2fb06863eda924ced11ecd072619e81c8831f063c28d52398022026c7df903b23ea3a040cd51f98e0a1bd408c4dd781360aba6e9c6cf23f218b267ac0f3091116ce6eb8dd30a0633d2046c011247606247bd840b06a216cc2f68f0f0906023421d50cf8522433c9805099a1324302912c6592181488691083512475488e2338ec6a443102c97f85ed0af63bd290ccf7b24e6195420592ff24b6146a90ac0110c0e4894016509786da425a907c65b1da30044768520b8c1e4822901d31723b548060479060964f004459351db80222eec7ba828d0c0d47468e0819c8247038c09151a98022418414893010bda195c9688e9aa2f7009c14691c09bc709146f14b338ae22cca282c2270561107e20f85049a3f347c189516f9b760c4a8b5c5010825331610c8f928f9b1f34662511781360ac287dc2fb0a7543e625c8659062143862f5801ea1bf196430390c3852e0d6a74ec2911f020d6432b8301038e1e8c7b34e8f893a37c23f1c7e317d248046ee4dc3968e37326ddc6590969359e12892969a4f17a42f782d524b92f8e1698afa8fc71f8c9648be29a3f196425c42358cee08d22ecc5d90c55271e6e68dc30bae359a0f6c57903da165a4dcce9d138e13744dc4cb79a420aaa51fc0791a3d28c688b8a31147d30b665b8c3501d630b265bc0dd01be35c2657cd270ab6379a652c45d24de38ba630ce5520a60f2a604c06f00ea3022287c50f08be4622608c68509a6414432c87d0951f) (ReplayFast.packedGroup 6 0x13cc275924d04261cec3328935269624f2109c2f70e76259c275821314a219944dc8a008427026c3448a5b0ffa3e7483c82fb262e3e4c35f82130cfa00b47ec900123e9296e332868b137239543ce8df314b6299c8a486b714bd2b168218934929f39544a74a67a122288a50bc3432665272611383131392195c89649c9844e32c418991530cae35ea0f1c56d03c62b124dcc68b0f3e1e043b8892692e725e40658984929b07640ce49278ada1b6c9df8c5c85ef1cec275853b05ee253472a897309e6249a4b9c1d90d6e06740cb91cb02ce25c40c88f930092028405f90351eb925c679d852f25ea241a4a6c2f7129a24824b7c68b0f3a37cc4c7914913152536275853b05ee259c35b8665131e262c4a6868a85ef13ac17b8b750cca1a2c3ce8df30a76259c4b78961928645244b0496f8e7614ec4b382f70d6e1994345879d1be625bc57689730cca1a2c3ce8df30f3e1e044b8901b22924bdc67f497194e2292c1fd8ee314cd25be5059149140d0bde2758a510e7639544b8873b0a7639544b386b705ee1994345879d1be625bc4b9ca1b2292285a4b7c6650d161e746f9879f0ee24a644b7914914b50bde17b8a0c92e324d449986650d161e7c3b89299127925ae03d807712d525be332868b0f3e1dc494c8a5e92d74b0c15649678d7a14ea4b2c4f31269258635b894692af09f416f9092929b1e746f987a50d9e17dc89f892ba70a18aa3f9d09b20e914ee275853b0fe64f4449047f38a761cec00f8e55133a13bc4d0453b89d6294439d8e5522350bde332868b0f3e1e043f98a2313f215b436d8e0100820ea429d82f7143d14ee898853b145924a67c9894c85ef0fec17b827e90bf2ffc73f927d01a91cee27589c916ea13ac4e4873b12ae217c495892909d6272439d895703b2065c7e69344925719943fe868b0f4a1adc4b2892b09ba1af44b9933f12e124ae35b896b0d7a4cfc4b3485f92ae199425d83a50db624ac25a84a10cb2194425d916f04263f64273885e92af1a244ab905d12f5255e9c889b90cca4e4456d856d1c02080436d83a50d161e7c3c0896312c11cee9e784eb0e7625bc4ab4929924e1374494495789ce24a239dd3cf13721cec4e484eb1c0a4f4a39dd3cf13921994345879f09d61cec7f7896f124e1dc44ab496f83b2067457081968e7726e433293870e7645ba4abc4dd12de255a39dc2010e7525be94c896e84ff3d5c7f68f51058209fa9e3d1bd278e00b2495cdb312552b868e58ae0a7a74a2c9e8ce5312494f3e2758a51139327242758a87279e4f3627993cca79f45f449bc4e7126d2a1e27c8a86a7931a2489949c993924f2451984dd14454f26332868b0f3e1e043b8856d0db638041d28201279a137432e8a0f2792258c4bf53cd89ce28729e4c93509ba24da4e4c4eb2722272449e8665137d27263328ff109760e9427386db13914e4633284bb074a1b6c9c3c4e709f22c329abc02b05de31cc9ab528595ce37626d9cbef1b653fc60ec819d012a3efc7f884b4a2fb2fbc0ec84b5033a065c25d8fcd07860ef40b38def23964a148e148d996ea13aa454d3910621229e24e917d10ad227e89986be89d713ac47984eb09fe22a49a0808689d713fc275889f09e6236244fc4eb09fe227c27f84eb268222f2275c8a7115e395445384eb09fe229c9a088ac914f1a249c384ff11564f2494584ff270e1994345879f0ee24f3479383a51fd6229a9e6c4ff270e4f32474c4e711d14f3627388a4a79313fc44e9387a79a13fc332868b0f3a37cc9e493410d7a13cc35b88f9270e23d29e6d3c926824b729e4c4ff279213cc46153cb918613bc46453c98cca1a2c3ce8df30d124f244df88cb22661adc468938711a94f2627c88c8a6974d2c36d50a78ae6429a716ce2d0c3d4f1e0bf90df1e994f1681d919322490b4616891169323007c4c853c39f2624928b1c04b00c1347e8b18d1e885f11c421753c191be24822a2c3f92435150e2a28542a47b0bbc91e53bf84020e944b142cb859609229a3d347097140766f7828d20394e9635a88d4a47b0aac1588ded24794a2e10e8d1f07760f0c94552e5a5ca0f7a9c8c65927494dbe9c88920830b00840c253698ae64da2901cf9d24050c8e3298322a3b7327c8ed46718cc619c2938c02324e104ae057812a9c0b2e947024de38afe378a98dc47f087d202e014880aa5fb15dc9b74c0980e230225f1c34d17c54b2e24f8888a5934c6c2f5423180ae08c2954c09125f94a4e1a48168a20f01dc9495031a20e40c2917c1ad245d1eae01987aaa54f128c965528b99624b22938c017254d14b60d3852c825702b409550ada38e12d2829d10724e10176883805c902319dc4084e5999624aa2599d107251526d68838e588cdb19b4599420789be081a4b1cdd7215a47d24b0c96309de138c4b048df91be29444da8fb50cb212d4279899c936b394c46fc8df136a395445748df998a26d472a84f309fe237a4dad3bf136a4d04275c89b09d624a2551c5c720a5238655184dd09ee2382551c8df09d62a8a4a7c4f3129d4efe66284ff09ce2382682c0931a094ef61d186510b794eee1d78abc9bc34b446f053b99b7a2f4c1f48db48b831a0432b85c122c94ed615893b5055d4ede6eb9117276b0b9c15053b39d424cfc3d253b189be08ca129c25305553cde79b888927294ebe27984ff11f1))) (q (q (ReplayFast.packedGroup 6 0x18361c8860d08710d1e5d8834713672e949ca434797620824165802b07220e7487c834717b21ae4015926125b20ed462b839100320de48998ac11b5e25ec1ec915f1de202846d88c3b084226ca5ecd26717b22aa610c8a5124790d1e10483471b660e74165846521a645621a3c209072243e41a3861b07b225ea52dc22125d50d1e1a38a5104120b2c1ce839b0622194c693434784120e4452d42cb80fa0e649ca420997620d1c16582090d7218cc31c843b087201dc04b939515520ed462b83791b0d08265d8834705961afc1048db3a1a6186a104c30f13824eac10483cb155300ac0148397137208649e2863d222d27068f491f5272a160439fcf0916410b2e1a382cb0d722ec403e939500561cfc1a382cb25b210241da839321f20de462b8aa916ea27046d986331ca70ec46da4aa980fa4e541c98a5ba1f24452165c07d272a1024203861b0d7e172c33a82ca868f394c35c8e53061e2aa45d88a5b27560c4432c8657096a0f141d18ba5068d296e729830f15522ec4800812517564e5401580290032434c3498b2914b54006729830f1762049472985cb15524002826c0bf0182188a800c61b1eba0c42594c61b1da2178c0628b289ebb196432b90009ca72aa41bc8bb11eba0c445ba8a51062a195c17e86bf17b20ed462b81251ca643e4819cac11b693a360928e8ca0030e8c95993949feb16045ec4fef8afa4ef27c5c2cf05e53d765d88f51a6824452771c26706293abe05091d095532aa418a807d272a0e4c2308e8d090e1e64034816e9ca718d413388ec9553394c1884a7994f22aa2746c38904ce3742729c07d272a194c9c9839321f223c2597d111165d37765818e8d15fd37466ee8dd507d637426eec3f107ce3772700cbd31b8e0fb46de4dc397aa36dc1f98dc895e3174c6e14ac1922e2b045784db383c627625a8c52f16a1299e9d58a670af60c5410789b895a3315c2798a76859715f472093a284f709ec1658276937317bc4dc85e895830eb41d88ad0922f0ebc1d88ac0922b247448b92651229346e32a92b31bdd33fe0f189529937315c5a38d889907174c633cbd307de36f25f4c653274d2f962e586be86eb034c1ba4bb1995a2ec2577caef1cda03dc1584b3f85f645947848b3e97b70f748088fad01a607f25ecd1690bd12ec67288924972f06347d745f187c2463c2f84b3f8cae2c848b24b398532279a59bc6530cb2071c96b4b298b0226747198622964310242f74b1388be17b2587c5f5167d2c268c28518960f103c7a04acb96122ce45658523163d2bbe76d831495db3cb4269499193222b124d7c3af076226ba567caef075a2b3a574c4091dfd2b8665e8d830632352a4c8c99107952b762818be492d3319c5ec48ed92d223b41f483f31b7125a66d88bcd07da36b2455c8ab09ea13fc4b44adb8af63e2c4de802c959b402c8ac4ac5958a0fd41f88be8958b2f6c1fb8dd4917322bc45c48a988723eb43f14209974a22a2092d341078900ee01d871f024a0822544c4851c5e115c21e809109192a165d88b9691db2f3c1f28bd0917711c423a88bb15991a1e3438fd891d723b4487847111d517c671785f094db38bc5ab8f7c91db11bc23a88ec89d3440427448bb929629b423a88ba94cf01f4204917694b719441d1415382a6328a50bd2eb23263bfa2f8cb570be1279e75785ea93c703048ac49b985aa0a624d1c99d1c323abc2c08e32933b17ac2f6807d1da126461c8877c925f320c64d491188c63d22481cda517920fcc6c94387870e24bc8268bc491530edc45444e989d213ec270890289d324442748b1292e7369c6d085d71ac525c682a8d1a92df079c101928c92cf12141c4494f979236941f68d9c9297252c4a749618cae0e8a4a7cb11166e14a4590494b960e2ca4590492fa0660f945df448b81fa122a495c92b09da136c587492b95ba2ba2491c685026a4d2246ccf6f22ba3fd2453c3c31f2d1d5e3ab868a8aa32e747d485510acd1da63b887811fd61da47f647f3893a229c1c9851c8e77445c6eb82c925cd13ae9a790d0877b0bbc12185c9271a0ac20f1c3bd03c6252c1dac3bd03c60ed472a84f315090ed61de81e315120ed427584dd150a36cc04344958bee24ac87543bd8e76078c4bb81e3125e0ed427581d91f7e12541da86b725ee0ef23efc52f1e76128c3f943bd83c61f7c1da83bd019a1a2c3cf878111b227cc4f189ef228627a246ccf3b15da0fe488c8a068fbf1af41da43bd877a1cee46c8494877b0ef40f189e709b627921dec495076a078c27583bd0a8b39548be449591be078c24a853b89e6279224ac3b509d612540f18a511b66248a24ac4eb03c60ed44978ff112ed0ef6491928b125d0ed61de81e3076a248a1dec1e313220ed62758a5103c64e6472a81e313ce138c4f541e391be078a1d5c1832469078e0f1808685ef4ab41de929d0452404a109c2010b15078e27581e316ea14ec35b821312ce19944b741e384264f04109873b09d60bdc72981e303b206744b88a1683c713ac39d86650d161e746f9896704260bdc7298e55271245244ce868b0f3e1e043b889a30fbe26b436d8c5d03c60ed41d58493092a267c2a2827e85ef25cc109c2f7042627244a7873b05ee084c4b386650d161e746f9896120be2b124a7c21305ee272417b84eb0e76084c82187fd2235084e39d8213129e) (ReplayFast.packedGroup 6 0x246e2b6922c8417053c10c87eb0626194c7c98967174a00d439f900f0416445c7df81d326411cfe3f5814f043204847c9803504d6445c105d2ef0789053e3f59341041600d43f589671172053c48d8312829f259c3f58035029e04841a2891f06861ce417f865317d20f2c8a5804b23324d248e8414f806a0f1410589670fd615ec45c89910e7e053c4eb83ca93233e4c48dc21f1321082e01a89670fd604841a1834504d6099412d8f9306264d04329865906f20f140a7932b041522e671c85650339082e17f86530cb22e94105806105bb3c8439c420b974a452c02588b7233247440e981db254a035416e85ab09a61ce20a7c2ff05fa195c5d289b90816053a01ac7eb12ce04841a29347117208647c9831306f21964329803504160ed439d8c572065082e1898653201e2b142b290411f7e122201ac121068a22e410c8f9306f21fac1898ba5268e167c135825b222e082c1da803484170864090826b222e096c32b865306860ac494d8095011e4594105900912364944998420ba2ca17041ec8a150415246e32b865317d2246c1c4403598ae2b045e68d331aa635d401a81e7056e4ec24d3c57b047a3a1a48fcba502420d141a182fb1f26083c10f8e43278e05fc4de8738923b03fc797914105e522e63f5934702420d0c1a288b891570c4c5d288ab167e3ea4761819c9157013c04b8cf48fd7048445587eb123922ae0908343068a22aa48ec4b512d219641268312923716ac80447eb8242096c132826b12ce0d141a1916f1f260de456887eb078a22542d485ab0b5a24740f18ac118fa2f346db8159123524767c98ad106f20f1444a8f452012385c2088b508fd73e4c18982fd123a1fac49282ab0562498404c85c10e712476568837918c62494158809922ca24743e385ab11292476329806127261ce23f5c07b05561faa48dc91b123a17dc48f49a1872617a2119c1e7040608ca4b4c4b51caa19444ea496782420d1435f496192d22a145bd414f829e012c8e8491780522e5a48acc5709fe235a476cf2709d123760db81108413160c1044895912a2372188c61b03c60de418848dd9b5a0fbc5e647eb83c61faa44ac3f507ce2f3a3e9c221244d1c4e1b18a748be3346c25c457da6ca3b22297d07b08790c4662b8af084133b44594807b133908167d68bdb073a0f5c8ac4121840a1af40904165922a23741b1891e8243394410286bb0242059430d8bb1076a0de464d416586222ec4090865725664e5400c831502ca104410c8b3f0442082417e85f1024a3d72104cbb10cae4acc9ca80190ca61964102852f062a059610c814f85fe474459f913b014202f46fa41219ca20c441bc82050d7615f45d887d3024229440ec819d032e3f340b291cb14ce0ed462b8d8682431f4c10286bb176204849ca8ead018e03141da8621041104862be82050d760484389873882431f4c32c82050d7615f45d892c1171a0b640a791eb0242416c28b88ec829f0c545c6824f25820b6401282ff02820de42a986111ed21bfc46b8bd31a2e331c0a78c808fa715f45d88205112a1f4c4d94895862a076486447d38b9615f43e9839121f21ce23e9c57d003200942e585c70cae194c1028bb1195a0c541338d670fa647b444a80a1033a159474648ed976232b417f8019004a37d489d88959e6e1ce23e9c019004a18443098b3f1ed206747d48125070d15f672883110d0208145d886590a5e4ccc5f4857c8a5f479c79d852f272a0e64266457d8fa64e52102ce5104090c3e0c184a908221472165c1b90f290a7e0698f06841301f403d8379112a315c4e34205976226cc14f820504122ec418782cb1f6e4b6454c938e85972ec410286b904120a7c18783b518ae0de42be8391059625846e6457d876a0de487c8e130d72315c4ec89a112f616dc72989a6861f160418785e91f6e4e3c1cc92c0853f08141048379176217442e4829f0afa0c3c1da8967040a245c5d8857d04120c3c1da829f0b9a17442e4837921f227644d089a7076218fc21c83991b5a23b44d285a304ba354a4d3cafd15ee17fc58249a19b6e0ec45524917976208142be8209061e0ed414f85cd0ba217241bc891712cf0e4418a863f04ce25846df8dc907da2f5248bc3b506f243e44ec89171b6e25864ef89a50bfe269a187c019005200ac3e38ff5133a1044187457d8b922aa2187c299017e3aba14fc5d118ae078c2c085e9072643e45684205841208143e38bb100560c3c14f857d06f225846c4460d9bba2bd4579457d9762082410287c700564694187c219276d0a7e1048be50b6e08145d8829f05960e4487c897a85974b04188429f8afa0d1c1658391151210e2102c60d040a0e741c8830f16e243e4165802b0412259c4d089c106f20a7c6da8dcd138e2b3c1d88af31bb9268665689a092cf08141ce82cb041217a2306c205072243e41ec90d312f50c3e6568209040a0b2c1c890f9061e18341bc820921f22684242831504ce259a4d0ca7709da26824b3cdc312c326a44d385f5134918361ce85e8861f0f642e5897a840b2ec43068e05061e0812306cbb1024a183410583108747194432783a2841719644b0420596ea4452001c2050006082a306c3930c1a259a4e0c21914a22bbc13d4967890a3742306c3931dc6259a1a3c5cb200d08265d8820905960d1c5d293950722270430686390871)) (q (ReplayFast.packedGroup 6 0xec728803b0a7e048673181208a7f00ec65686b30fa5141679189aa86232ce40698acc85ff11d4238895884d319542c0938a82834dfc1c98efe8077050410c8f9304d20cdc01a803b0cfa0d0c17f853d0622486c84d885286230bfc01d833716da00d217fc8df068a09a40a08337006a00ec282834311521adc419831122160bfc96d88e485ff0bfc10c80350cfa4d1c8e8808f012a39b40308cb726c20b9c2a143119ee20502134c14104323e4c134814117fa00ec282833706860c4429f8b0726421c4a188c337006a00ec5b682698282086401d8505066e00d41a1834511be0c4c32c865705fe254c38787128283050419b803506860d141884141868a237c9a0892c807700ec1a1834526821ce201dc03b04323e4c19b834306260bfc0a08505006a1adc0ee86ad04d242a2301c3b30c05141619b80350d6a0994135833706860d143f583130a0a0cdc1a28343006a1fac47186b702c5141617f86570ca619642e98f21196214148b1859a91c70d1494585d29157193c35085e891530d14450c8df12a51fae1328f930fd5226e46f892c8077237c01d46b1a32e2d7435847eb868a1f4e46f89aa8ed3006400b86170c2a0a6420985ee8e7f17ac2f6858108251c5e682809b222e0b9c9d0819c8e270864158929b1bda4e32387c67d23a20a942f78e171e4115062a091788d5b258445043118d6e4452028c7a900a10c368b6832c85bb21d42f54233933a01ec7689307005908862b585a6843f119c8ac420b8c5611ac3b44205866e059635b8034829f1ab40c180110cb50336132824d148900d601a86bd02420d14066814f155a053c0668121068613fc471414f82420d14066834309f223944a984f126822a92092ca7b155d033666280cd268200d435e812106860d1488a40cd82420d0c06684ff11350336090803b868a24b201ac121068a03340f1803502ca2ad201ac121068a03340b2803b02ca0de401a822102420d1406681e318ae04945a3861b1a6e08147028587029e459c986800304d6096c137870f0a0a445c6bc8d5717aa1c5c04a82b716d2396433583c70e220e441f68dbe840b05940668121068a33fa092caa300690336090834502ca033455a80cd02ca2adc090803504423d94066816514b609ac092837b0be63df44a88e051f4e0ac44d440cd82420d140b280cd006a1f4c52d82211eca09ac1a18205251626aa102c5750d0e08144d58505261a445c7d38095078e3df48ac839501a2119c09e8f950ca6135c39c4205935614147d38f7d209a27247a340cd82ca00d43e98a5b0aea1a1c09082211eca09ac1a28343019a081470289ad0a0a4c3488b8095078e0e547ca865305b9081601a81650416048401a87d304423d940b2826b2542296c49285051f4e012c7be904d043e3d1a066c121006a1f4c06682211eca1a2c3ce8df30f4a1b3c0b2826b14b6081470282330a0a445c7d38f7d0be60dec65087128467469469c89a4840b4a8468f857504662494102850484674a841e0821f8772454a105d28b124908167d389e31e8d05968728034829f078c4d5412586c62a02052d1991f5e070c1ab40a38be63f9201dc1e3157100d60908343068a00d42e980a300760ed430d8311168e0bec7c98c8d0402098c10c8e4302ca053c5f6403b92ce028c0908345006a174c1a180a51cda09a41318259056206740cd8f930626074c0ed8379170a01ac02393471fc2245469a8db51aee355461f81e7135e00ea052c967014604841a280350ba60d0c05281250432087c1028233061a1df2092c5d31f260c4c32b82050d0e1df42b28fbf024902960518967174a04841a280350ba6029410c83130cae2b142b2892f1f7e41047d692510da902960518ba502420d1401a85d30686082c107821f014a4f1c1bc891527723ca439f40a5958a24bc2c080a48417174c7c98379122a4ee439f84571155028e0908345006a174c05181e30c360c445a3820b17da098c7c9420b806a04841a280a306220bec1a181e3168e186c2e98f93191a080410c8e4302ca053e8cc814b19a9028e0908343029e04841a2803501460e9410582191f260c4c1bc86570d0e2a0c64146879f5a3b742f4420b82420d1401a80a30686082c10f82330fd60c341bc891519050c36090830d041e00d44b383451f3a22a41e292471caa1a1a454cf9d08f610c48ac8e5b0c9e4ea23f5c2330ba61df2119cff71caa1ec2105cf93040b0de448a8c83040a3fda051c20b00ee04841a280350ba6028c10c8f9306260de432b822515a24ee439f80a59f5a115c8ac40a3841604841a280350ba6259c05280a325f64a3c23d8019043e45641ee8f930caa0de425c8ad1277102962e988a9014a4f0a105c121068a00d42e989670fd60864105823305611fae2e987eb124a0bec1059251125e3eb492f8f291e76245a3f5c5d315891cfe5e98db507e6371a154c0d3049108ce4978ac508ae494a105c43d1f5a24ba01ac96702420d0c1a2859f006a09bc736826304b2082c15483b51f260c4c1bc8c571d822e3423286210566355469a8233187d0aa6736819d06262e940e981db26623b02105c121068600d40a7c26904c639b415893c2806b04841a287eb006a053c10c8ba51f260c4c1bc86590ca6195c10583b50e76315c1e28e550e7e2a6415480612582090422d8e008553006404a82a921b5) (q (ReplayFast.packedGroup 6 0xd49b74051802214d433f92a125d615d4028832307860eec8ae865b12b237ba191c30f0d1244549758689002214d435a85750d0e0c3c19e897b026a49ac26a853d25e101460e4830f0a6a4bac2ba86870282004497586890aea19fc18081cd24b60db41ae8e4700a2445419e83228a6b0c3c2f081c8872b0254027430f8d6e00440e4830f06220e5429a80350a8a15442cc91f711b2282c01a87d70d161e9450386cf076a4c240434599804601dc9da455186024af48fb83c31dfa15e414691dc8a8b0504008830f0aa200d42a245519caa0e5229ac61b03b239547d084b5236a128425d83df08320f0c0ce80770aa23bf40cb8535047640722a2c7d70d160c042a2898e872b00d41ca93cc8a6b37d4067925103821c3a1cac53500220c3c0e4803512f20e542cd86550af215dc9da8ba5012a479401643959abe1a1472391d1012a0f1c1ca83910f4e37d40cb8563099914d6008868506220c3c0e48301257a14d42e085990b3619542bb889f23ca4eb49d78f6f012a34640f5459986220c3c0e486891e560254158861505be23cc9d68217275d14d60088535115e227c47485988a8b1e746f9879f0f02262487489868a6b072400883010d0a3cac025819d03b222ba188d3c903910c3e35b857525420c4429a86a3061d14d600881c9062205041aed2a125d60eec1e1915d0aea07344a9854486231a240e4913306ba4bac008891706221a8c2ba913325d61a1c72387390ed2158c29a43118aea23843439139218a0c4248bc1c906ba073445745358aea4a848628fdb23a2196448f435d8d6e1a240e485752266004497581d906ba14d4453c03527991da67238575033a065c04a8fa7078e3df48ac839501a2119c8b044279942109c2f992048a6b076495083c31f423bf4351855103390d763428135269214d20e4c035122e25948898035126200443b4867f124a0d740e4830124da4d644538f6e92cb1adc3b449179caa24923b4c95d006a00443b4891692bb00d44a3495984763a1a4a9c23b2669254627384ff120924b601a8934924b00d44b249179d421e7c3ce87811be6245a48fc59b00961f4248bc941128e24c49ba893e8b8313cc306453d9dea143c2f44323a2423e0c18083230a7a170248ac0d31cd523a619e8b5304ba49a2122c245066923960c8938091b3126c1dd91e507860eec46c48e39fee392c23448df802a4742454c23b21ed227e09a93688fa704d40b44541838a215a1dac4ff11d10d1672a8a86828300d44bc4011831e0ed40a092a125d615d444f80110b520c3a008c141031e227c3448011093a44cc95086bf0a821f4c1a2920c8fa715d4950828f061d053e01a911a8283063c1da803525424bac3e9814f0282227c1e1897911430a5c77e489f8d1200440b2c0352239053e3e992eb0aea4a840c7803502ca229c1dd89792256053a0b2c7d325d64a840c780352272391c4bc8183229605923e9c011031e1786344889e8a8b0f0c1dd802d0a6705fc8a64011831e0ed4008818f0d6e00d49508575039a1a8c683830f9a063bf2008c18f076a1adc0c7857525d6004445080350d120c3c6ec87d3159a0c4406980c122720bcc2a2834b25990c3e0c78689114215d49758011006a0c3c6ec8e47159a03045ce93cd25d615d46ec86870c2a1782008c18f00220ed2187d2eb07860eec950912b278e15d499a8dd90fa500460c792eb254200d44bc8183061e1adc8a59109002214cc7a648a1a792063a44dc047078d214e2798a288fa715d46f68b4d0472279a2f0c575159a034409e85e109aa119c7be471388de25720c7c1e31bb23bec3e987130aea226c429840b207e4c048ac846701a2063a429c1e30aea4bac42987129137078c2ba92eb0fa60ee43898d7b25421aa4429c61710670a4496446a9881640fc97f828f005a181c28e8f7b02261aa2042c0851e351fae53c83d314fd1f4e0f18769a5d61c4c30b8717a53e012c5924617806a24c22e0d2eb0aea44e472385c10c2e1da414c8a168e2700d449045358a6a2b32387c56708d23da2351c28f0c6d08ce99882328c4b189473f86448cf74c8c1ab4615833a076435f45e1959a496406891268b8348347be829901a6402a2dbc0bd208916a614792c88a871ea410c45058b5241420ffc1ff0cb50d1610282ab01e20aba0ffc1ff1bdd0d0e7d690110bd90cde6f8906309a10be620280d484b700341f185ec843338c4798420fa64e44ea102c6170c2a03520b2d2150d4608ca090c3fb207903361fd8fde80c3195c2f0403b881648ec28d86550d4640fa01ace63006a1acc01d80350cf6018417d8f9d1ca23e4c1078219019a09941268e43024205fc7118fd91e5a3ffc7f741218a0a0186090803b00c20be41028337176e237c419939480c31c3c46f8343040a00d4030853d268501860b2911502ca00d401d82050d021f4c10c83131e9622845d2934722164744047809504b6018430c854284b70864189803b0b82454c12d85b6840b0814090c3450d660482387c8df14a226aa102c20511be0d0e65689aa840b22841a182052682058a356c04b276900ee01d833b00761acc01a403b9cc600ea2a1c54326c100ee01d80350d6e1ab417d8fb51ea11ab601d8505998a226a01dc8df0076141401a403b914200ec35b87d30432294438b41318cfe04c2028c0510b3514fe1e0859a8077) (ReplayFast.packedGroup 6 0xf7c1948f6d0dfe23ea091c1dd065e1504091432f890a0cba027c4e9009e451a1c3c255049e4aba027c8f104a2097411d83870b52013a1c3c23b06bb0efc77e432f8a8e28c48ab423f89d2451c11f86b309d10c960ce819b036a1e5211fc23f11e1048e2428861062e2eb437f88eb178a35c46988cbd020a068c091423f8486174c33c825104ba08fc11d83250caa196424e8def263e248445c88fb06ba007c886832f24820d4437f90ff0c4617aa1aec48513be45341c343258486174c33c825d12f22adc490835d065e151c47d8325146231ea47dc547090a23ac47d8da2956f08ec4e04ab588b6188a027c04f20252abe013801504592ab67fb89029553173c8a34aa7851a43da552c45f0a992a8e8e1802d04523dca544c1b526712a1633392289507099c2cd4a819f9600341ef839b0a2d29ee2ba89e694eb4d9c21d4a67a55a004252dc3831fee16523e8c5950b2e01343e84a5187720f048ae4a458bf22d0a50bd1930875268e8d089a293c7104410f853c93bf37ec8e349dd951a4c1481e452f8a5e121216ec30105de41847b18f810522023c1b589d905b90a1e1808f6312ca3e041b489d9050e0bb490049d98b0205fc7688c73012a2c924ebcfff0831250e0c982ac91bf0c0c4a1487f8cf2195432c887e8a83467c2a088de93ab0ec450649c98bee3a4c34d49c39c5640da4e0c7d91df926ce1808f628ddb38bc376843c935b160466749a995aa0ecc582497da09a3e2a4b2c30106da3d8a0c2d35503091a96352802c9287083474548ed98e6407246fc49d161122e61df8aa691630c0c84448a1a66217aa3fec99d0bde11845b547f58c8610ea319c4670c891846147853c8b5302648094539826a44bc236923124d646041eb92ec8a6f0a3400e447f812a237a204d2810bde18448c442cd84861a1409a912116a637f426885390a6e31bc16642f984da099c88b420b8bee082a13bc027060608ec8c3408185de4182018c08b04ee026c2d4862703c61a2401a82ef0fea3adc830828b0d6a0de417c847d090618fc2ec834b00d62f246b98c371b0e0ae4018808085f309dc2d4808b03c60bbc88b8eb7224a101420485e50c8a30bc132826712e109de01a85a90c66120c23f81e301161a242c387fd02824af488d863f0c720be41a588ed08620efc705926704ed0be625a865512ca074417c47fd8d6a16a2319c5a90d7a022c0f1814f1142435c01a85a90c661ad417587fd12f122861db8409087118ce0f185a90d6a022c0a790d702824af431989428ffb4af489588a11bc109ee02383ca84ef00d44dc827704f637b42c185ee8c2b025c6be45a9935a078c04586150b5200d439c89ad01161ff430ac9070c2a39544584615935a022c30a8907117212ea483c035116f13cc4be4615935a022c0ec81e30d12161c48386b7116e12d425d8615032e19542fe81c1136522de04589ad03b222dc5f786b7120e148401a81e30d1213cc51689c30e8617cc1af89a915a116a67df85652076449486b807d08163bf410685830b5126f61458eb6937308b40f78ee0936710ec2f485ef01222eca4d7c17f06b5087e10f85e8935b00d44a94991881200b24a1c8a11dfa009c4ce403b8076250a4a9c3452235250e4a986551285259645b899112c926a63e3891e8077060c01d453d9e2614f24d2c1ef04e107f6069840512da07f24c8c17f032d25b6202845b0871259e8f58e9b20b644924b2c7c70bd60a5c01649599cda10f24a9c40b218113f69e584f709fa288217cc5eb0bd2485c17c4943881640fc9398183030e488a49bcfe11be924a67769247252d247e45791bc922f466409e830906ad022e01a808a91e736f42d18d54857f0a44592809901261a1c03b912b136a4b4415f820511d310142f640f185221f0c592868700ee026489589b5053e03c2471c9210be617e4904893e8117022c0f148e1881647842518ffd1d8a3dec0e088e10876024c92e88751a81238631c8d4126cd23661488de0915f0a5c4da48a9a3c202362059301219e1954046489f852248243098de08faf3eec5ef876e8f4f1e7c3b8870f875e163a298c3070e1d00de01a8037002224f201bc037006a24ca01bc035126e00dc27c893a831b14a489440379262248401b818d0d6e25044a3865f0db60e941d98f27126906361808b25253e3e047b187c301e200540df818d182614c4207935e8ed315ec8ba4037806e24a44994037806a078c49089310f860a4418882df126a0ecc01b893f24fe4a0443c89470be607ac4a1473989e62772387c58326691a9601193568a8b15fc2a246a380524de229ac0170a6919c625e86708d0f160459045e18cb24d6a2d8c0350b6117665d2937a8b833e7487d4599806a3b7a118c03d046115460c990b28a8b0c1c9cd453d993e4852046c08d2442486229ac023164d1146069845086bb496c98540f181e2441a188c291253e1c5c00a80191f2e0c3c32b90851f010c3e9808c1308250a1e1488f6725a24cc44f341c98bee17620b2c3b30b1d04c615d90b080a3300c24e8f970e6e25b2008cdd9061e072400885350cfe0144188848506ba05945d291f707860eec29e915d0a8a236477e9101004e22a411d833d23a20a1c7598131011e035435386a511c51516835828d1df90596344830f02c914f61dd83c3180645744058f6f26b10d76028830f0647)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c1c8f94611817a02fc05c912b22ba0dda0aac0f301f230645da81550c223c6a350c3f507de35146a792e91a8d184607e8d0101e6306463886d307831b74636415581f203f40aa406580ca31c20aacd01176a055463842998ada026c7aa846b13b9074604d8fe10532102c81f90650bda195432b864f051648ec0e88fd905610ee685e911485ef060c1488af085c700d451142c9843a004214cc181095648ea01dc03b003d095e106853c83b70ac415580950c21075e0eb82cf12cd075e88b82e31d6d074e97e8ae71ee507468928ebf0a2d058e7df81d705322bf404d819b036a074495082f703ae0a642ba8d7b039a074c35f86a923a22e1408a865b20fa1a844558fdd080a421c0b141d783a24a8404d86b70aca18dc7eb828b1ed1074e5eb81d183a607440eb81db199a087404d819b0876375c88b8eb1080645ec9da817f2789076e1dc8257013608742e78bff2386076c55142578772074c0ec809b22662a5c16482570336087417c91c3154605fc9da42c983a607640eb809b03362a5c04d821d067a375c88b852f1f920b2413583c120da470c8de425783a607648998a970772075c04d8af7160a1e1488b92ad04ae14bc528912f12f52bde0e981d922662a5c04d91c31546066c0bf821d27691e160f181d303b244cc54b83b903a2051c04d841d160a375c88b82c90f0a095c97b8a6523e22bdc5e5808518712bde8fd808515ed2c1604d85930b3a3de475c43b9877215dc6ae4af79862168c60c41d395ee074c0158029003215949e241d395ee159410e81d3004e026c0edd0792769074e04d843b15ee333465481d3080616747198dd722f6066a0e9c1db03a63a5c2b18f1323b616747514af785322a5c57b86b305ee445257ec09b005600a400c83b9278a2e542974af785321afc14c90ff15ee173c97e8afc95ef449407e8af695fb0a6454b8b0521fe2bf420d4b058b9e2a8a57ec09b1ef12bde2469124906707344194af5a3424dca579c49f094231ca578ce9d17752bbe1fc930113b2236a574c08f250e4102568c2890559299601a8a64959f23647b182db24052b362188e091f420f1255cc0e11dcd2ade7569330955b21640ec8e6c85b3186c16c8ded13cd2a2626684d5094e3b52540c2fb1bc1296601a808693bf05a470549ab8a2648ca11cc459269907de11c81f71bc1253e2808546926f041c281922e925f087c28b4909a1ce078a481c5f306f520ce2ba8d7b011a0a447b3930115d226d48958ea91f024b4444f8df10ed11c5e2ba81cd05224bac41992ff0e2d1f5e2ff87d6901b078c85d80ba8c7725943554541867e32fa02fca590b96017a122c6590ca2091202fc63b093e128424d86590caa194435d90ff03ba1acc25d86b9064a4bcc0cd817b03c24ce405f805f20c24cb42a0405f8c42007c406805f056118ee35d8639974a4c922bcc2911e21062e31c906f0316385c20c84131eca11842bc8644831741bc31c818b0c8a3fec71485950b2e01344da8035267625e22cec229042a00b20c5c18b12061af435a87c920de01f42ce90a315cd16760c58b550c76483484d86390af3098412f894e831741bc2cb859d00223d942bc84150d7203040c583c32266414c7a393b51355062e2cb906f1eca105406886b90cae167448186bd0d6a1f24723913303160c4c30f49039212240c2cb49098aea48d2481c63b20de01f4481845f0a3212ac5734903882a15d478f85eb009a44245aa46398d7a24247b28211121215d478f8f6508aa402c963890310ae48740c483291eca2dfc3d786392419246632d8e3102264872484d0a121da3f02481c6bd08aa3c7c80583930a260ca478f8f65009a15d469591090c721ebc2f544538b46114c80f488980b201d422586e88fb30adc5b4460589a61354251935c8b7716ec0f186830c091ab602686ac8c0b181425c85c90b762a440f1429d803e0a72302c5bb03c6090c2e48605269e16e42e485bb03c6090c9a791cf0b0e38fc31d91368c0b16ec0f1934f0b9218141db8e55239918162e48a910fb247a444491748b7717242bd92b30c0a499c36385bb096a3e8432889088b774d440fa85ba85d72f0c5e3850317410a6635c9132808b1af435c81ef13be00d40228299017e033c06982eb090e44cc47d9237188a005449b9326808b1ae489980448fc72b14794892e808b07bc4ef803511f6011400c9237242e24649be8a811206181480887e2920707bc47d8045006a191412f923712052a0601a92370f32115c49749198d7201ec48c9367226605ec99388fa93bf007c8cd49198c2a44cc47dc1ef006a08b246dcf810cae4c02228ceff08a21eba355c08d0aea3cf41488d7b0d0e26d489582db1f024b4446c8df10d5522ee33b8692917316ac5ab487f89963f321a7c34f1709056e0ad887f029a055c5c0487f82b62d845b2486192260d8c46d47cd99821f322e9c28b055d16a60ce8a89033515063be8e390d760cbc0ce44e9a3720d5a1c3cfff08250cbe87f8ec8865302fc78c42279f2a089c7d1423f98622d6c1f68c34824724641e98904809f39b4192400d801a13a443f84b511e1003600686b909d10036274823f0d660e1c121800d009e12140918a81129d048e2428aad065d0036027825d001a23c49208fa1090a151c47d931318f622ec4a5400d84a2095c12e824311e20774091800d1f96) (ReplayFast.packedGroup 6 0x6ac1fa8ca31a862ed41938ecc822f31c405c8cdb020e02dc33786f512cd002e2ea850f08be336c03e8055032e2d8c0dd8563051634ec0058d431e1e1a9c2f5899d0e7e2c2408b837882eb143c22f80b90072306403e8055088e2e740258393247e3d1c25a8197079a2d8c0dd85631fba08142a7411b817200e460c8c7100aa070408d84b102e9070605c8039183231c402a803f02eb351421a8b9d1d3a48fa08dcc710172336c08380b71996046c2808c710172336c08381748237117c05c8cdb0072306463880b700aa40346a2803f096207046808b630236390436c41c1820e332c769411b8baa31c401c8c1908be40346a284b1007e02e466d8107016e0acc14a8d3b02361bc43908282817302e46a583f108423512071c4350e6502e60e0851500aa00e460c80b90866038c8bc885911ee05561728bb481c7015401c8c1908660fe4741815510b2038a0aac1c100aa00e460c80b90866115403e83f903263c4c6808155082a038c02191cb005a0b3c832415587260e640aa41c1807230642198455201a385c0aac6d91a8902e6219807d0a2607044d59315005200642c08df501423d9c2af82051cf100e663880b700fe00e405c8d0101b615bc0418d4d08aa055466d85131c12351425886111946041473a8c890aa610743e485490cfa3262308c19d2421055605c8d0118e2020c08381a112ce1bd48b887851a8a1c2470487031e2902e60aa8bb50f1205545da83f5017235120aacc71016e015437083990dba351425880831c0e38343088155097a328c3718cdb192a3ba408446e39c8215ec03e81b51d021b8c450829523811b8e1cc845d1c7a3eb4717807d004e005408a811309a22b6c96f46e18db2351436ec8ab01051b661f38d468c9b01540ae806b008e12de1f38d4482ab057402a8e2f1f5a01ac264804721a612dc6a2911507e205522b7c3f901c631c401c80b700aa036c0d385571e0a020c20e88ab1a8a0f9c2b78d468c2331c402a856f08623514258841d0732117471e8fad1c5e01fc05b84a30c223534823864d091a154c2b287bd1a0119366a68c711a8a12c472a931b0d7242bc88a8b2f1eee00c457583f50aae2ed40ae8d008c23140463880b70996144c6518cdb035219322b7c45d095d038e6a480b5976a02d45da80e308620b92071cbb501c60b961fa8d4481c738248768fa101c6036496385750789038e02a85fa81bf115c3c440d9976a036469480b70c4e190431a8d3f1aa2038c15d92750db21b2c17240d98b2601342b7841d086e306406c8c71006602dc3cd40838106184205ac3f71a95020e04182671a9d020e6a786dd1a5231c4041810719b601e40828ca30f7e352c06f8039016e015413680c91a7e057438f8d010dc2156c65983850d9602d40d38d4305ca3534787889a81071efc6a5842101051b7e1c98b791c2d10861f580b91a8d020e3df8d4b01be31c401c80b71a92108404186df0dc61bd439a811b07ee2ed41f584ed1a8e353c712826d25d234fc44dc6291aa11efe6a5873387e2351236ecbb5016e1cca223ce551f4d02e61c98e2f1f5a02e45288e55176a011c36983ca817338bc25e8fad072601f463880b700aa35342238cdb15462bc420e8431086a011c6a58c1900d600e406f8e5501060f2c36f92850dfa04bc05c44478726117471e8fad1c5e0154223909b194a15ec48c86dd1a9617ec8528e5507891b7623586111caa226a223ce2f097a3eb422e839300fa107421884351a96306406f84470dba328c308810d1caa011c94283ca8dbb01bc63880b700aa04140d88e6f231a0acc37d8a3f0dba1efc6804af1976a294455184310c212a8e7178fb31c2d2946717805507ee352c70484310a2646dc8ad49dd98e2041401c80b723e61bec37981188f0b31c408380b70f0a19bc5da88ab1a89259e63887051da50b3e16782db1a7e0e146a148ab8726011c5c7478598e206847798d4b0f0a325c1fa8d4d1a8a3ce43c4c3ef1a8d1e160d08c71020e328c3c28bb50f560fd43828d4502ee14047044785839605a46518c71020e02dc7058d450cde1bc437c92630212351c25e92e08a57015403d8f0f1a9a31c405b8a6b08b6340429580e7034e336c28181cf2496484a369c5c71a9d1b3620e8421078e012c60c46a988ae1aec71f91330911184606b8d4a8983354415d8d3e884b189c32086351a7e354415d8e8882a70acc06a4151897a13041ed84631a9902e60848ca2810b02dc0428bb4816f01540a380b71a0205445da8153036e078405b8d01017205562b28d4a82a302e46a580b71a02159463880b71a02053451b8ca2817331c40a88ecb017105460ac8bb4817302e46a2814700aa032406bc3f7176902e660c80df028e015421283e507e6351c5da8d4f04ce01ac1368d29003234fc64288430dc2354436582bb25c502de0ab8c7080ab05546a580c107ee0fc41f58bb51a8a351c6a780f701da03d41c892e91a7e306468083db1aa218a42ad84bd0576035c6a680b9034e1e2405b84c900aa328a06bc1551a960fdc5da83eb1a8e0fc46a280c107220f6c25e80f51a02156c06b8f39194605440d186a8817305546a583f11a8a0fdc5da804707d6351c1c880b922ba44ac07a8d010ab603041ed8d4f25d2159c3088d430e82049205bc1551a96111c03780d70d9a02dc20e84210a02385c6a446a998e2)) (q (ReplayFast.packedGroup 6 0x351c0078d0100aa010c60c83ef176a01946a681b100c6037401c40658ac2456a031c3ef176a130c638810500163524225805900ea02dc02a918d1cde1bf46a7826d01b634fc2448c9d08b63542021c0b31a9610746a3800f1a02010c03183ef1769018e2d28aad090a18fc13940438c861594242400f81c602240d3800f1a96156405b80e9010630640218d4500aa018c20e8f47039e1c2c37e804b014201dc29081cb0016352463883910d9a0f247b6819700ca328c8f984bd25ee3fda032c191021a44ac77e859d154d018e00780831832010c6a280891a96156429081cb00aa018c0298059176a351c73683910ace20e46a7826d25d234fc6a88629110630bc35c85c90b9a034c06888871fee14e4018887a80c702240078d4b0ab203a40058d49089a069c03a80b71dce003c0418c190086351402580770112352c2ac80e90016352422681a70a4202dc02a82b300c6328c07180651aa20aec69f80df0c4e02aa071c00f1a9602ce1f58d4680cb0e4476e92e908ca436434085af01aa1324734865b027604dc630912b03e20c2a031c00f0112352c2ac80e9034e02dc0328d3f0166189c06f8d510e0e31c408280431a8a022405b806281bf0acc0078083183201541608d3b054a0bca059c00f0112352c2ac80e90016352422681a7016e02ae23c87550e1a073a032cc71020a010c6a28089001e352c2ac80e90016352422681a700ea02dc0988d5105c211e43a986fd00c747cc05484bd26a6351a021c117001f02ac6a2800b1a9231c425880890086336c03a844d034e003c1fa8bb501c6018c280906309760f9c6a384571a9e155c05b80550c7e09b42448d3f23ea039c3f08ee680c731c40058d49011202ac6a2804319b611341fa8bb5071a015407180650a5a1d8c1f3874500c501960de8521001612f425f8fcd1a8e115c70383e107363f5428b8b2280c70ff46a3841d008b115c1d38ef08087041c28191711992484a007c0ab1a8a0224290800b1a9231c402a82b3001e12f40218bb5008a351c22b8e0707c200941cd80d501c6405486984b1037a336c28f850313362b92022c4bf0111010e031800f097a02ac0058e0f1a9e115c1f085ab0b5a35447a2932d058e0b046a18be31a75003e0558155001e328c01c805505720ad415d8d431a76354403d8ed8801f02cc159800b1a9202ac6a2838d18e200fc044844d034e01d405b810523e6003c37d874500ca2ed44ee8c19008634fc15a80df1a76036c13982a7008a1bba021c04303ca002c6a482611a5207a469d82a5170e0a6c20e85d507fd037e0058d4900aa0ae415a82bb1a8634ec6a8852b08b6154c24640659c761b5c03240db8c8218d426040ab81be328c638808901b647cc37e870b016e046c055932f0aa601544ee8c19086e38e4242848705de116c260411b8112037c65180db18e204140058d49089a069c0e58075016e39bc07089df1769036e25e84c501b5037e08d8bb502ea336c03c81bd00a6002c6a48089089a069c03a80b700aa155c06f8153157105d65da8c710016352484080888237002c6a48089089a31c42ab811b02ea24dc66d4175808e01e408681751a8e115c1c888491c2238f40168e550992016c5bb927082eb02242ab800b1a9211340d38075016e015402c8d4f04da34fc07383851dce350c15d8ed91aa1046e25e84bf01b721246a340898396002c6a48d4d0112112c2278d4701b63542071cc710962072c0058d49016e328c0b481051cda05dc60c40db80aa1a845da8d4f1172210c265801902d201aa044c0db1aa21a845da80890235036e63880e31832036c0ba8d450112350c16381a51a9a002c6a4807503522ed402983ef0dd2351c3d58f39194506a60718c1918e2036c0ba8d450112350c16381a51a9a072c0058d4900ea0154023806b02d23ce46a3805907821b9a071c1751a8a35340e5805503562ed407181a88357012c02a83f707de352c6a388f7086e1aa477841a99a96116421b855f090d05de2118c8882eb02241fa8bb50237353c6a1826d070a34fa044c1751a8a027c63881751a8a12c46a6800b1a9202dc02a80891aa221a47878c1900f2108c644810719b5022663881751a8a00fc6a681c700aa046c22c85a11a76072c0058d490582022475a807900ee336c0ca8c190f76108c3c540898016352469d85d71a8a015469f8d4f04ce34a47e787290e92022420e84ae82eb353408d8175176a353c0e3805508b2168469d800b04ce09b46948d3f02ee354431a82db0d5e4e5c7858ef482ef039c0f4800b1a9231c402a85d702161eb43138ecf183105d66a681c700aa046c22c85a11a76002c6a4807518e202dc07083ef0d42351c6a888491e720b0425e91731945046e6a580d71a9a352c0418c190396038e1f883eb1cda35146a38f3902d102e62f28e02816b140420d40399a7e09b46a7400b8072306405a804301c6002c6a284350dbd002e071839908ba02e466d800b1a9a06b463881070072306405b866f0de21c040bb8501082610cc08bc3f11a95038e6a380b507ce351445584211a95002e01c8c19001610cc0718d4a801700e460c81751a8a002c8e5809e801705d46a280391832002c021809f87ea2ed2005c1751a8a143c08d845f18e202e466d81070072306405b8055013e19bc3788701022e34040058417101648d428081770352) (ReplayFast.packedGroup 6 0x4bdc4c1410b8b3e04ec52b810b14aa2ee43ce8df302a627ac80d8c490be6148408d898303c60a4479e86c91ece293414f8655011600c47ba873e82a7167c085813b14aa2ee43cf878114ae05d4043815306f617cc08d898310060c041488f3d1ece3e0452686550c9e425410082af127605fc04a920e82eb15c42ff85db06f609f478e811a821704ec52b859f0d72294c0ba88651a7227ac08d81530602021c87487810f1e0e0408541758276295c35c8a5302ea055452641758f6e1b3c3d987810276295c35c8a530bf2167c4c18175010e15c42ed8957021505d65eb898282ab15ac2fc87b30f6a1edc3b887730d9e40dc5b383e50c55054e4c1835f136627fa09dc13b0d6a294a09dc9ff130604ec5268175142605544c182bf04023eec3b387a5216e054a0bac56b08e20ebc74f922d0eee1dc42f985f50ea21e3c043863105220b7c2f6906107f201fc214413b82ea284c09d815282eb260c401815102ab021c359880d14a9054e3598a5482a3058c31d413b9306107416441399426246c2fb8a57026f1acc4a98a548263034c209412185d22b4208fc0a10e2d046e01a89fe822f1acc092410d8bf207aa085cb9b0c59040652481011475042610292488203042c50c40839f0a0042035c03b1c59000e0358e5501061aec469800311960404084406b9b9e01ac08d88c1022e234408f810d1159047e97b88ac8237046c35d8dce8237234c00181011195045e08b84f90d7a232208bc6b911a501ae03588ca8107412c464406b80061aec46940038d12000c456808311a24e94344806a8107045c46a8083115a259445f40838d12078c01880831181045e34481168107020c46a8117915a01ae03588be8107234c04189991199020e4698083118e22fc44e88ad0306432c17b81e281071adc464847311a6045c04188bf241222b208bc5f30c1e021c2b681208007234c00188d501071adc0f188c909fa443c27588be8007000c469406b91a601ac08b88c10106046c466408385224a042f980828237266446941178f8202341bd8743118e3a842f985250f3a48244648df3119a1af469c88d0821b233408b810d0d66235208bc41d11a6266416488ca821b04341af806b06c6021c45f88bd26121504180878f0f1a26c4466410d88e210743138b4f119a172c97b88cb075e2a34043857b113a1aec2428dd51dda491c45f829126020bdc90e92c882173164043410980220874456410189ce1ce482188c481c746742cb40df860219ea06ecd8107de2ef201dc03501ba1af401d892081bb00d408080e30d6a1af48f080df030e037408488a90d72026c04986bd0d6a49747f181e31289042617780dd01c63d0487780d30d6a1af48f080df0132061c35c810b06fe0424599410b8d6a1af48f080e301be026c06e810108fa119c32282ab21de164c01a809304ce3d040c381df04ca05bc006410181c61ad435e91e101be02640808189030e024c35c828d051200b49b380d5190e3d04084c3b712f5040628e865924ee181a071c2ef01c6101c03e8c7305620aac04c828d0059038e7c8840b01ba49ec20384030a2601f401380150612414c8d3835b0b4239fc144809309060ac49b586b50d7a3d3407193031fe61a1409c81010b220864131824f218d038e18491a70d6a005401390531e9a1af474281dc81bb327c06e90a3193e145c25480df01321a9206fc18708761fd4568936681bb023401a861e81b7060c2fb93291fda09f41fc80d9a44a0d6a06bc5f7053102de01a89f281674cc490440ab82c60b22054c21d0e2d02862ba9301042a08a495184110059027e042885281131b6c04340859caa4092035c35f06c601aa041c8d306f62b5c1af806b917a26cc45f4003915a3a843ce8df30f3e1e043b881e3010e22fc180806b0006317446592f721d22332035c56d0ae2232c97b88cc8007080445f81e306023a843d287750f3e1e0418b808700d60d7c1b2835504fa46cc46883bd119a17fc5348bf116d2137c001406b9d421e746f9865f010e3ec41bd88d10bfe0ef44664065809a0f2202ac6610eae169a022c02b003208b2021c095055900fe01a8a2080733494657400f8042009c608400b801e3514005809e801f003c6a5800b01ad003e6a7800b0072015422b800f01b21222007c0550072003c60c841d00160212007c4370089002e6a7803900860e440078d0100aa011c035815d1946054463881050016352401f8d4b088601d405b92e904ce09b46a88d291a7e0aec07586291cde042c0d881af1a7635346a184631fcd010e6a28117007f00e401f88491c22011c72a86d30f6100fe0078d0118e202dc6a284b1008600fc651815d0976228a01fcd450072115c0078d011a9e00fc1998c18807f31c4258803f020a003c68080b7023e1bc437b86cb0df228146a684251c41010e005803908ae003c680805500860764778843d0666353a021c4bb18e2351425880b700aa3b6c18a88c28073003c6808d470072193402140399a8e328c2618ca300721bec379804318e2041405b8d4f04ce34a401e811880c70d448c54039801635246a38ca300720e3c225804318e2041402c8075016e049c054810925120c5c6a68cdb1a86353c1338d29007a018c1ff87470d8a07a47e48d3a80c7015403c8f0f00163f246ff40438f122ed201ccd47096e328c0598d4b083a))) (q (q (ReplayFast.packedGroup 6 0x25404d817f04ae05cc29085471caa0cec2198347078e13b442643c780e201d40378f5307fe1d2c8ca8870868f01c403a806f113221dc42a8f531ec21cb219dc07110762204442888b1f8621b212bc177260105ce03286b90d6601c403a807304ae2204442888b10da3dfc2fb878702e60c563b0885b1e9e395401f4257813601c403a806f0866095c33b8e55062a226443b88551ea63d847a74315862a21c41ff8872862b05fc04a806d00e201d4039882d0a4a1d7c6b4874f0ef20a9c1a98351051a3d649cf91bd1ede1ea42cd42578166095c0f5833b102502ce038807500de226443b886b1ea63d8475240658d721acc04d87c9062a0a9c0328479086602cc58584170832034c0688029073e37d47818811150220640f5c1eb04af01d40378f5307fe1d2c3ac886283d701c44398823162a219a059c43303061132032c3150d661f2404a8257068e1acc18a82a70c6e08043e486b90326025404d80b3106a1acc3e481eb00ca20aa0f5c1911c2e19dc3fc84d7070e03443ea406583220ccc15386b900da01943f386750af6102448c90130851019610081eb0be20e4c03241eb83d62092059c09b0666023c04a806d02f605fc0599249252e00b43f38ea9202620447af89b310320f1c0f587f0878f01c440f884b139e21ba0f5c07500de15ac7ef83b3109a21140f58846868f1acc18a82a70c6e1f2435c808f012a026c036883b110a222c43e834710da0ccc08d817b02fe02cc01687e7102207ac42d43478306046a18ac6b30d7201b42018315011e025404d82f702f605fc14887c301660ccc0bb89a2862b01b420183c70d661ae404a831500521604208840d073e0e646fa847f054a28541a384830d1a19e420f4483806a10440c880291bea465c2fe806d07320e7c3e48fab241e135c958833f001a0cac2a8825d263911fe06786b90d6626744f386750b62172c38a431580da100c1e385fd0d661f2435c8193012a026c23f82ab062a14f40168e1703220b946fb864f09ae17c42144315811e026c18a906502fa103c55b8e1888ff064c04a828f054a179c0168df70226196c34686790cea107e347921e878f1acc04a809b0c6e4bac14783931dfa0f1a201c6b30f921ae404d847908661134219807500de060c7c98e4b08324644212881108061d2c7ac842d14520ecc44744038eb21d94201841f10c511e603a8073110222144458f7f0ef21edc8a4811b103a060c33c830113ad113e219844d9062111e41783ff106910ce03a883f108220f45c4883703062092214d29311e1109625c8f97093e1062211cc1d18a6168c623442180de01cc5ac83f51845107e7ab886e880701c403a8f4f1bd621121ffc07500de01cc7c48f5287fb00d440a43bd89f2161c0f183bd029e022c0188ba5078212e4776924707fa046a1dec4f907790ff61ea85fd243a2c921eac291219e236c3d185ec87831954250849d093e0ccc187847f00590ef601a8982876f00d44fc43ad85f62b3a1d3c07b00fa031406392be86cb026c297903a869f0e3c22583d486973aac1584345806a2972199c02b062b160c18a432780f60b9218ac28f05c90c2e016912b24ed0bce03e899085cb17ac6ac85ee85c335bc6c083851a190b3e29b801e85932e94163c4bb0583011c77e42bf938a19c458f42bb8796012c15842b9894637c204ec2ab01390ace3be8ff715890aa65c584d480430084923429b87be0f8401582a884bf099412f8644852b0ad435b84e70536229c0f183390566197c0438295137e28ca14ac29b114e078c19c80871d421e9436782b50d7a417451c82950bee328449942b385360acc51e42b5806a2a1a159c33903c5085e2fb90cd042d0a6e01a84ff00050a6601a81b0852b3a843d2879d0d9e37cc24a4283806a042a134d2eb04ca3c7a127c04d0b3108b62ba85eb14f6413457a40d983060362114cc5d010d08965d28224843300d4512421591662cc2010c02700424d4475e4209a28e0cfc2e7800c840b00d41a541f1806a22fa0aac1551a7105460a8883283d7125c2948e4920461ecc3b8875b083e40da08fd2a1023d045e35d811680d701ac89e400f802a003a0f4c3410fa507962bd89ac822b194408a41cf8afe31aa0e5c33d116107061068544837b009c29a41b1813e29ba0d6c1bf069d06ae2ba8268835312945764115822a1ac20bbc57b041105d618080a10dd5054e2e690b5043a2cac84f82ef276a49849b8413b95260d8c59a41398aea4a8498081cd243a1aac95141378ae2316a085c10b149e04ec043815314a604dc4c1813902e904ee49d8177007e042c527815314a604dc5098471090a0eb40d4813b078a49e20d4d11d02ef260c0858a4f02ea260c0a98a53026e284c23883af02ee06a48a78201164a046a0d4c98305be41844ff417782ee0d1452a41779306023c09b8a13075e161c0858a4f0af6200c359817713fe304c0c3d355136505de52b813702a612145298a1308e2260c0858a4f13d619ac1b187110be648247a28379125236c209bc13702ee295c0a98a530216293c4c1893b13fe058c52680d7010e15ec44f920901e24c0418483070c26487491c417794ae054c529898302ee021c49d816301ae29320bbc1531306200c49d828713fd05d697b8a4c82a71ae488e86b902a62934899893a82a71ae452a810b0b76293a09dc10b149e) (ReplayFast.packedGroup 6 0xa54036807500e607440c8800f07b239046b58b190a0a16ac024811522e9003e0c8800f05510746038807319be0994675417d806a20120b9c07500de3e6a032c07100ea01920a8c69b1a7217cc94087e681670a440a8822c80cb1fdc7a787fe80c7001403a807320b1016e01a87dc800b001401a87ce803300d43fb400587fa1aec01a87dd044e0064032805b0d661ae403180b3154a0012059c6b30d72018c038806f00e602f4068817b18020a4420d839306c90016032819b00b61acc03280a7000a01bc03980b306a23adc6148fc703d6307c99c8723181e11dc5fa40b38a6e05fc032801900b61acc35c8063016602fc90b8dd7243a0d92059c17f00ca006402d86b30d72018c03780b320764f1430a8047222e2c942d48e41069208fa059c6b30d72018c218923880c7058c036807500de01cc8fa843b184e30241d291a9051a0a240319397187a314470a8c4d0d2e225c44890051ead016e032807500de074402d80b3068230ca059c06500de01d402d8073184e0a341488c0900c630f40bd80190166148435c86b30a9a151c19d84591caa10cc625834708e60d8c41140b380ca01bc03a805b00e6309c14682911812018c61e86b3189a05cc72a86b9016505ce02d807500de01946268073184e0a341488c0900c61acc61e817b00321ae40be80b30cee05cc0ce869718a211945448c32816700644a58315078e0d8c40e405b80320194038806f1c2e016c1488e3504562c2c7258419073e3c0c40880b3180e30141f28c0a81671acc059405b83a2006403289f102f607ac0eb805b0d6638d420c88110165075e0d681d70d660a7a0f5c06f00e60d0460f41d7882e0e1c83086790ce63f1a0e8c6b303a2006403281d7238a07ac4f881ad0466105c1c390610cf23f1a119c06523a507ae1a88291032a43fc20b41d780ca00640e881d71c2e01bc02d8b0b1c96106420b8425073e118487f81731e0620440ca81eb06a6275c33a87e71bda108c01a8a3083d701bc0398c2b18521a5c610405b80da418414886c913e2118402d41d780e201bc0398e350f920a4460041d180ca1acc8e9806500de01d46048073184e0d4461e817b0522006435c817d80de01d40398c2719a215346288c4d0d2e0c5444c40b380321ae423c843303d602ca02dc17b264100660328f8f006a1ae400c86b300ca08cc0be81d100b6282a0e8c06d00ea01bc039840b03a210ec61391f11f7d016e00c86b300ca1ae4036807500de075c417824b00b63142125c6b900321acc417810b00ca08cc3e48515080e1acc03686b903ae08cc0c0806f106217dc6298527104e19dc639873a846701c40378073181230042058a15181a282c417805b8bee20c200cc6b30d72019408d8019033220c44128c0900e201bc2238473081e122c60540198d72046c227801900b6144c036806f00ea01cc0328c270516233c1478b07030205f435c904115d21764882879518962d7c1fa8c41009a00b41c883ed1885016e00c84a30cee06040be8fa10d7201940368f3f082208cc95383710ba60a2c7ee805b25a61082119c0191e7e10440c0824a803300643f280c1017e060411985170822092e0368c7315d108ce032807500de194432c8515189a209c11985d9248108ce03a806f17f613149968c42803301940be86b900da01d40378073003219542888515184e313436a85e90516310c55b8ab5189608cc8cf81e117f630542628e7c846701bc03a83491865006603680650d7208cc00c817d05f60dc412585eb0bd20a2c20785d8849701bc039857b0fce0ffc15782ad04b63094615824b0b46305a1ffc07500de179c627869118650dc603a806f00e62adc1b88c270bc624ba1b8c40f142a38641564233830205f40bb8233005a0d2c147906523422adc4f34233830205dc0be802b0466278a17dc17d00ca475a113c0350fdd0196359806483b73e04148830906b20dc408440658d7201920b9c07100ea01bc43b884110aa3d3c3af874f085a0e941d98819044e2242032c065013605cc0ed831505f6046c03a806f08061d2c204431580e201d44458877108202cc7ac8e550e963b5c42a42fb80ca05cc0ed808f012a026c038807500e60ffc43682fb11020cec7bf8529062a1e1a17dcf8105f6042a1ffc06d00e201cc1e38f8111b60a4432b83091f56267467383590ffa3c3c66b855919d10f1e03a83c7106e2e2441e41db80e201d4442889910e620c441685250ebe1d843bc87b91892208c180901906b63e041af82a7273e397c2e287e682e7019404d8173081a0ffc41f889908de076c1af83631046406441841db81361034047809500e201d40398cf919ce33cc15382a505a6076c8ed845f038e49720edc44d23aa076a1ffc09501360ffc04d841f08e6209220fc07119e21a4467e440d9f5616dc8d143ff80da0bdc8ed880b246a148418584a91e06170440c807500e60ffc41e881b0cd60d8c6ef43ff9eb20ffc3a58eef104105ce0328095013601d40398885111605cc08d82f723b648d4440850f0bee3dfc7818779103a1edc80d417380da147425584a90616046a032c6b30d7201940b98183023605f40c0840d0306026c227440d811e02540bb85e90bde0a3c5d9853c82e71ae4359809b00ea01bc0b9811b08061d2c41884099ea62092201c8290eb201c403a882d106905ce03286b90d66)) (q (ReplayFast.packedGroup 6 0x4e478f42b18fe612e2154cf9f11c10a9e35e83bc844f00d44a08931101a24fa0edc223044d042618390c280fb078c03cc291050a0abc83082ed043601e446d807d03b501e61488285055e086c83082ed00f20422142c077011e02540ed810982fe05ec0844283806a2802132c03513ed096e35b814e849700d4520424795063c7a11fcf43057508de3e6812d11e637320a9d0ff1d75030e0dc8fc680bb00d40094025802644cc0a940138b9a009435e85cd23861ad402e8013234e4bdc595909f05de087414482b1018618cc31240c388b2217c47b40258cae34aa009c07b0026009406292b5047e030c063854e80bb08dc02e85cd23860c0495a87d10ae615dc59582ef043a0ac402586a522fe3e1a02ec2370d6a17348e192f716560bbc99d821d0caa193c2bb82ab056245fc144804b09ae1f1402e423f9bc2195c3298f99257226d211bc6b922660a544a24233807601ac30f8fff0802469c64788ee84631e746f9879f0f0224fc4a390e9128108b670e9365147e077c274836b06ad07462ba82911f4a3bfa096c035146904ae1a0812c821b172c8a340558bf21a542b5831703a20154834810d212a0dec3d287d90eea1b3c38d8b6721ba1114075812a8457149472442278a7e0042103c2432172467c94141eb806a229c2b992f70b8e2a448e6909d12f106ce34581d103660a54331803512fe25944fd41d1806a06cc750868b0cc628f20d9ce55029e1adc0e88ea103664ebc0ebc33d0599074601a8bb883673a848914191823e1b92000c00125a9062e000845282fb00043174173800208c20b6c0010e550546000872e825700040d9411f80021b0a08ac0010dd102ee1df8dee8163413430d8ab508b617ec14240af88ea276a056d28114c9029e33b84a509a5028614f930280eb0ebc4ea40738b0e25aa038c035148501be01a898080db1aec0854065859e46f2031cd730c7a369202dc0351495014607d8eb0801319e48a24007806a2922002cff918a9000600086b7000d000600280010f3e1a2c3318ea110d639540044007800a00043cf84f909e61a2c331803f1caa216a000c0350fde00043f68007211a0012000c05b000e000400289651d422062003c0350fba089c003879d1be6001401a80510216395427187fa80a3000414880050d12395435e86b70ff606c440c866302a20d7c1b189b30fd90066202896d0bd1003e08f86ea800f001c02d875b001e006401a806480330004036808d044d003e01a87f0800f001c02d807500e21d6c00c8f4f083a003c0008005002200dc43782f71055003e20e80350eb60004036880500ca02843f740078e9a05cc00c4001800200140f1807100ea29647ab87830f0e1e843b687611d421a2c7f58295074a3c9c00386b710aa3d3c27b816d12461f2a003c005003213bc14140018002223400387e9006a058c4a04007800a00044468011043a1fa2000c001000a01c403a806f000e1e0c3c387a10ea21d84750868b1122192433082950fce003c42080511bf2226443b8f530fbe222a007c005208600262798854800f000400281e3000e1f9c00480631ed60d9c44840098002001c3f38009001e05f4028c00503c61a0c03a806f00e615cc85285c3048e029c180805113ae35ac62782a71eb5029e03a80731cf635ac6758ef9031501462b985c301c642bc852800503c61a0c036807500e60c047e987a90c164aac89e81ef1ad5003e004800503c6000400387e700da01c403a8073111e20fc44c80111d42177c3cf864b0eb637e4418887306023f4c9558812801300140f18001000e1f9c341807100ea002444788990ae63a843cf875b10620c047e9800f10e63d3c632884d214e219a007c00509464d6443384dd1099002600281e30002001c3f3807500e6003c2b486470d161e7c3ad8051001217cc2ee405180e201d4448882b007621bc7a78c651096434442e400f80ea01cc2ef400992120012003c07500e6003a000c009000e1f9c000879f0f021d34002807300a202ec3f486b711023d643ed81631079014635a807500e6224c007c5710bbd002600387e7000a01cc44680bb0d6a223a003c0010f3e00d4402800503c6001c865800503c60c047e984910eb600d4038807500121484288850d0ffd002600281e30f0200d483985f31ed6203a003c00503c601d403980071fa6439c6ec85c7044608449308d6b0e6233aa003c0070b8e2a62003c00503c60c14036807500e6001c18e8dd90b8e2b9c5c683991ad5001e03985c71ac9000600281e30d16198414a87e70d6e001c0008301212e001496e90a7205d001e34490bd077201448174001800a078c34586610fce0004121800503c60a5434586610cc60c5c03a8073000e06440078e41195604ac69e400780e201d40378073180233944738e41262a338467183e519cd000600281e30cfe34840008007019e0dcc4724007832234841508afb004e465c19a40019a42045400281e30d1619843f38295062e002499e80011c8241c483b4001800e0004057807100ea336466e8207046d002600281e30d1619843f382950cc60c5c05380b1015a02bc038807501a60dcc30c874103a233740958c930012132c67b4115800a078c34586610fce0a5433f811503de34848cd8e7b24c2462c15380cf01a6239460481d19c8241fc83b4115800a078c34586610fce) (q (ReplayFast.packedGroup 6 0x1b3c039803b013e082c4a34073806a00c40d9879f0ee2005411482010f02021c0a7856d1fd60e944b18930802b00d40a780150d6a01cc35e82a9150d01ce0188015029e0bbc01a817900e61ad404682911fc6422c8308f110126061443a88e8811b00d40bc893080e701cc0a7401582f200d40188015256a24c200ac03502f200c4498809f03661e94367879f0ee2053c14883011fc6422c1ad808d12ca1a1c2bc8df1002a1da44f385690b16080415582df0c5a238c4a34179829e026c01880350b0e1a240bc82990d7a0ba48df83870bb213f20bcc14f0062237c0d987a50d9e1e7c3b8817904b62e949a841798c4e053c04d8689074e1afc0bc8201222e174c16f863108d63f5c7b4819c82f3026c2c5858f0ad20e94145903b05a210f400c8f69132e086c17981790331075e28b800683ab215c003414f806a22dc01a89790b0e01b40d9879f0ee2053c15a849b21a215a42c4414f806a3e8400386b7131e3a844bc85871caa25fc4e6830100d904d619e813502d2053c036892303aa08740d9879d1be61a140ec8035067a075c30b83011f060d7c1108e650a420cdc4908f81046108860ec895d043b395412d41d983b2053e72a814e841f409c003420593b24c020e4ce9d11b63e0470b86590ca613320c7c2851649060601a8a2882ab36446c6850319d904c604d8291164a4184143868704360b9c89588d8821b1e043b8856d03923faa078c379046e29e40928a7f0a4637a206bd2b513660a440c38f0f162501f67d083328023004401a806d00fa087449040858dda115c878408385fe1c4c4ba407d802201b40f192a1236a01f49bb84b880fb01b400881e3078600d4950821d06e225e203ac3c307764a849278371041e0604098401183c601b40088575010601d40b1890680eb063c036406f8d7a053a036c03509e601bc4f2868900da01f4042806f00620f14102825b077a0d8c03a8a0d1afe0a7c81a86bd013e12242388d8e80fb01bc03e806c810b01bc12d8d1c80fb0ef404581d9116e3efc0ce807f0a7613cc1de86bd0cca1a2c3cf874d00ea28342178a2880df01b41de808b03c601f4037806d006239541da406f80da01bc06b8ea10f3e1dc43d286cf0e9a0ef41d78fe90ad2078c35e8427010901be037806c81af39544a8407d896a25340ec84bb17de3fc432a85fd009638e40cb85ef1dfa159c14b8b5c80df1adc1de406d806a27b40368063006a0c74500807d09f2274a036c6b700c700d44c28035127a00d44f680631caa2a3c01a81e300da00d41b18a5e80db1a2c3ce8df3140228cc17b8a5f000e14a472e4063806a13cc511405b82fe4182003c03500b628bc00384e100d9016e003805b148208d400380030d7613ec085405b806a01bc4f4800700b60434521405b800e1ae452380630d66016c2b580d7045e0e0454240d780de27a400386b9148e0cfc359805b02aa001c33c80d680c701bc4f480070d72291c19f86790d66016c0318a430cce17e431687910f1a1dcc6f98221170608bc06bc35f172627f2031c0070d72291c359805b0486172c03185f30bee48ac0434063800e1ae452386bb0216172c19f847500c636aa037c035130200d44fe806f006a291c00386b300b60d8c335831701ae284407886bb0522042c23982a70cae3d9c98085f307f2406c24787b305be1d34156807f08550a9e14883551bc20a7c16d873e81e300d406b8a1100de291c00386b300b6021c2b685f72459035e1b3800701361aec15380d70b52066c1a98eb681af0a9c183830906ce01bc01a8a47000e1acc02d83630cd60c5c07880d7010e0bcc1ea42a786ce026c0378035148e0c5c00386b300b6035c04388d905ce4182078c0350436019c1ca80f1074a272404340718bee021a037c6b9000d01760bf8b24800f001c02d86b505c9001e038806f000e01740f1869506ce0a9c01a81cd13f90a9e1b38a41075a2aaa038c06f05ca0d9c89989d080df001c02e82a705c9017601a89fd05ca0b3403785d500ba01c2125c09b02420c0495a87f514ea3adc1a5817b06d64762038c301000e06cc3ce8df30f3e1e0403790e900e2092c037800703661e7c3c087710cbe0b941b385bb124e0e7c94c803514210e7e01a8a1e859b01bc2ea82e506ce3ee44cf406f859a01ba1c3c03512d6237c9a842cd806a0b321c1c35f12050b361c189fd010e0b9416683668707001c055836686e7073400942e5800e0d9c03780ab00de001c17281e303661e7c3c0877106ce00d40438373148208042b68feb21aa0e944b18a1086e708a452042e5806a291c00383831d421e746f9803500de0dcc4f48ad710ca17cc17289fc86e701bc01a880106e50e0e01a805b130200d41b3807913f90dce1b3828713f90dc61088def236a404c7c6853315cd0b969048a42826315d417291330f5e04c422840ad8be617e40564367806a24e2187c9b305220c3c1b5836900523c421a3c583004e0a5c183810925fe421219dc03514bd0c7618b808a8197035c0654305860a17fc2fa8b44862b2cec5878b3c860b29145a0428b851646841564005800a2fca17dc52505f502ce1d381cd01650bee2498b9e82ff023c04a89b306024d547c08c1302fe3b42057c0af02150aee2fb82ba85db38bc36a857b07050ba617489bc859b25ac16e42bb8f061ed472641398b9a470c01a80250e2e) (ReplayFast.packedGroup 6 0x3adc194417982f20b5c31f827882f306e435e80fd03be040435a8e5106e6317c53593671d0605e401282910bd905e607e8ef1078a1e5a080c1b90d7a03f40ef86b51012245475b879881b700dc012c0251caa25ac06d809b011600ec2a3861f23ea1fd41a5835c81b7022c0468e5501b6053c52c8025002215b40bc809314b2001c06b849707f63c9417a810082f312740c182b081b7022c0128a59002215b40b28e550602036c06b8101800e29640808055011a1d7c3b0866907f61de43dc869d1f8a177a0b2ce55012500460088344815b0044056414f80220afa080c011020104d60088a64823700444d4410d80224a5206fc0111581035e0088aca815700444db40a98022263204fc011102d024e0088a3a811b004450c408b80222822043c01113e901c60088a2a80bb004456a4055802229ca01bc011128900560088a7300e206c2008c01100ba00d400a893d124224c472a80a90529004602e8035002a004401b8055130a280495a808d041a086c6f789c080eb3c4c003406d860a0c52031c49d000d015601b905d00b900de02e8011006a021c031867f006e02ac53392a10aea076c1088def01ad00de0318087006a005402a80371401018e02e8e55010e017400880350d12018c0558a670aea07ac108807514da09a4123879680c7018c043805d00224af4037806d0942127c02a8ae714cd01b604392bd00ba00440378035002a12e44c2805d0022021c95e806f006a1a24533806d00e9021e02e8fa1000e022c043805d002200d405592b512f1022e02e8011006a022c0558a670422088c6f78093013e035e4bc83010cb5027e04580ab00ba00440d9879d1be61e7c3c080350ca619fc341898712f2263c87489888127017453380ab006a07cc5be408b800e021e00a805d002206cc01a8a011caa0c0451989cd010e05c4865833a810f017400881b30f3e005401a8a010602395451989cd092e1d6c271850b149a1adc56983fb168501be16e828680bb0174492406d852e477a02ec03500ba02ac45b4063802a0a0a02ec015006a280402e825b006a005419d806d100e2614143806280db00d404f8217010d017635e8035021600549e484ef05c5015601a8015130900de12d89650021005600a806d00de06cc3cf877100aa00dc100870e80ab053c049820117fe01740a780550116194432c806f0caa0abc04a8def047607fa045c14f00aa017432c827d01160c4c036806f0366015402e849d000e053c00a80890f3e1e0406b856d010d035e62a8086812701bc0d9879f0ee21c3c036408b80f62bca044c49d093e195419383c080bb01bc0a780890116005401b809300ba06cc3d286cf0f3e1d343b8803500da01541d78fe91d3e15a450184270b76281a049c055097206cc3cf8771074a00d47f580868117053c5ff808980de01b410087a7036501b6086801500aa053c72a808900da078c0d983010f3e1e943d087710eb6022c62e80d7040200dc1898a1b2196496c0b880071ba617cc83985211cae283a045c01500aa39540368ac70cc6078c0d9879f0ee20c04045809304020c4c043409380aa053c39383a5044a08a2045c01512b501b6344814f0112189c049801500aa053c72a808900da1adc564865f0236022c1d68a0e80db161c33180df00da046e313814f0d6e0e9c148830121163e041438055002a00dc7478201209e1c9a06fc14f0c4e1a24049c3bd12ca1afa044c089006a1ad404f40898112005404940db893a420a044c089002a2a7c35e80890236005402a8e5509c62a72044c0551caa0a5402a814f011226cc1af837b0be64d3c7b34089829e1a541de808b075a1af404f405580aa01be2c3806c80ab096c00a814f0b0e06cc3cf877100de015404483a701b613740b284f7040200dc02e81f1026a0ce44fd40db8112015406d80df021b005413240df829e06cc3ce8df30f3e1d6c3b88015060226cc1488f8106be05c41bd8c690be617b41fc8f4f000e0bdc109803681b70224037825b029e0e9c02a81b30f3e1d6c00a8aa106023e040b8895f05ee081458080068113005403781b304b6015404487a1006a27dc1808087013e286c06bc65f057502260d9879f0ee2197432383b3006a0222049c03514350156049801500de2afc54d825b1586015455d865f03661e840a7830105762af44d983832411024e0378181125a0edc06b8093000e00d4043803504b606cc3cf878101b628b2049c92d076e035c180825b03661e7c3c0875b0ee2024c06f885115fe15b47f583fb18aa01041d4827d04fe0d6c24c90e281bf080418081b30f4a1b3c3cf810d0626289a049c92d076e024c06bc301029e4ad40d9879f0eb61dc47c0805d05ee05c41028201000e0fe45fc858a812706cc3cf801525220ec43b88c5d27764a42046cdd7051a4d42039d1e9202500c695a88790522061c06b868706861014304847d08d1005601881b30f3e1dc401a8015045208043c08087029e15b47f583a512c61a240398007011a24c4180894704624ecc34182430532037c35e835f1e2e042a046c1b30f3e1dc401a822904021e04043814f0ada3fac1d289631262096c72a803506021ad4865836d013e081c1134073806206cc3cf8771006a00540438feb074a01cc7cb825a80e700c40d9879f0ee200d400a822904021e04043814f0ada3fac1d289630f4a))))) (q (q (q (ReplayFast.packedGroup 6 0x38bc04284388027004c780404d9b3633bc2818d968023451c2e591470b260944008804d0cf2028c32a86570a861acc0bb40a38682451c2c982510022028c052804d006a19e447d824f1372267488f86b31d51029605192b3228e0944008820d18e648743e3843b0d6602c2051c0a3228e164c12880110606487433c8659049e0c0415686bb054202fc0698bf68147451c12880110b2601341a086bb0cf2196c3d48f011d660cc435992bb038605bc63985e125e62ac2042c0850909027e096852926d90266052810f0279024e67e8de70a063792047c027060e39140f792d124ad023626383888117009c0158583011501c6038865a811700b414b899d0bde11848b5403b80ea001c01d830a80f701ec6d04005806a0012043c04300b9020601b81d680ff2fac56e8ba880f7368c2818cf080f340d414f848c80e7018c25a40718a0212b2037c5010a9901ae2808df4800f1464003405d8a36001a02dc51d000d015620580068093145400340438306001a01dc4a9000d00de2518006802b3a540a94013802e1ab2007c1f5001d004633c812a801f08ec0fb4005800a1adc88e80050d6e003c0854005802206c404580050076022a008c08b002a01540098011011600ec52c80cb006d005604686270026004401d80150091004e00981b125ee010a009c08b0026027c2e68005027205d47b240438116004c02a8627016604d452c85710bf202340218093031a001c02d87b72046148402e84db00e101767b683f908e240f202dc7750cd9010e52c81350bf2023402d800700863954038405b826a128c02d83f9218200da02dce990a423dd401b40438ae2199c09b83fb09261e0c89a877b1ce1004e0b18036801f13840b24005806e1ad402a800f0d7a042c06d807100864264003800506b20d540b88301139e021a002c00f0086426400386b50d7a036c03882cf0216296400980110ada015413e9217000a021c335836305f626ec17a817123b1001600780432132001c35a86bd01b601c40858a59002600442b680552032092c0b880050119010e00786bd14b2004c008856d0d6a01541fc806b0c3e0e841cc85210f923a641ab9019026a194c0438e4f0cd6028a01dc09f0522010c0d8800f006e433c364835926c611847fd817b1cfe264c01d4043806e027c02d8aef0085016e02d807900a9016e3d98291013e02b480d806f010d010e04f8043000e189c3b8875b00b6015482b80931caa01c47a781710262072202dc1cd0022482c0c791ff02690126238805519421e346f983af151a2964024835f2036022c4d98086809311c491686470e21010e17b805a80774acc43a403194f2136c53b4025806a02a2007c6b50076003c35e803501b5003e01d8e550d7a009401d86b500621b1c09a805d256a0dac180835b001e05c4008856b0086418459282f11cfe080443a85ed07f2103c00380d70a122e443ae40438d7a009401d86b500620174180835b256a05fc188804300921f940398f6d03121044352407380761ad4012803100ba4ad40bf8311009206ac187405d804a00ec35a8031053e40d4040804305ee0f5460d8412808742ac18840318d6a010c01883d526c601740908a81006d01761a38099086a01ca021c2f11fa100ee0128ba70d6a00d401d80250d7a0d7c021805d0b9a074202ec0550d8e04d400882010ad60434085858d006e1dbc17b8df31cbe001a021c201006a00ec012804306be29640098011006e01ec09a805d02e2060c047800680bb296402e800700aa39c41fd808c80bb15b406c83f9033239c403f805d02363f7a03dc03b006a00dc012807b030603645dd835b2136071c18085c9192101ee01d8035040229640098011000e01ec0b8808f80e20234249860280f700d401b802500860d6c03d8095032901f618489ae80f7001c52c8035002600442b6896b0d7a080401d802506be0bd4180912b05de1724156807f00f601f41ec8b37192101f600380d70156053c5cf407b8ada017408d80cc807700d401d80250d7a010c01b8f331d6e06b43218178804b00d401b807d000e00d403d8351008600940cc407d84fa0a4403d8035006e0d440218013002229640cc807f00fa023203dc35100863ccc02d40258522004c1a6828d06a20b4c03d86bd07561ad4405808f012a0094559830b0c160f140e3925d08be118c1d1407d8ada0fec62a83af079d010e177804300fa06e435e86b5235d01f60dc86bd00b6037c156835121ea010e021833d00f9037e03e86bd06da016c01a8c5f02fe009488e407d8086016c35e81b90d6a0dfc14f82db05a63adc155879904bd010e02180350115010e021805b806a00da021cc5f02020d7c02d836f05b60b4c1b481210c8a0aac02181391ca2064c1008e4500224f1c2e48029026a267452c87d700a9016e08086bd037201f402d81e101de1ad483082ad069a00d41b9802502f2037a02dcc5f210e1ad414f805b0d7a040462f8e510d6a0dcc843829f060205e403e802501bf037c1e28d8f03030fdc5df407d98be040435e81b90f2a394484386b5053e0c0403e8179a6c608cc892407d83721af435a8c5f0f2a421c14f83011ca20dcc03e80df078a25ec6c9825d225d01f6012807d0591040635e81b901fa077c62f81011ca21ad40bc8a3703024d9c11c8e831de22f7426a897b004a0ccc164418185a6) (ReplayFast.packedGroup 6 0x11ec09592c5002e00648fa8322829702cc06d87248293037c6bf41338272074a00cc177003102361c484b308c61964046932c824b0de40998db114ee13b4092413386f200441fa8bd0802329dc1d88a7c800b0044002412f95520012094c699000900260048004814f029c00241278412001208bc1170009047e5d7800480bf017c002411d83d2001208cc8bb0009044e8a38004821b40b400241079f7a0012081ce270009039e348800481cb1a3c00240e18d1a001206ac6790009033e33b8004816719d4002409d8d26001204cd311163901ee58b85251619014e1c88edd18c24362020c349000900be002801b067e00d404e8041005d010e1b181528067247c167402f800a00cc0178035003631fc661814d019d00ce0178035013a154c00d803302be28dc0db8003122e278463f815917a100ce059802f006a02742a9804300660106020807a80671a5400d8c7f1a2637140e28157000605845e8805301c200cc06a8cf30342041c04c811900de253c37886f50882118c233845f097a1cf408a8db91b923704300834e81ab21fc052c3ef1b71026608391f92425010e2908525041e278468a402f800a006c0178695063e070c1bc8349013100be002809d006a00bc059804100360cfc002817106be154c34a8379053e27940218525014a47bc34f87b3143a1d6c33b84d10922141a020c00500360d2402040b381aa02ca017c02f01ab00141a4801a805f00bc059c035013a24d4020c4f1000500be01a809d0aa61a54017800309ca02cc02080d51396001a06ac5530cb200dc88689fa8083154c34a8525014a0102059c00500360cfc14f40419916334c0a4814b1a460b2c5f3402f800a00d404e85530d2a006c0a38341053e00bc29280a51916334c67d8105057a039426c80b30e0900be002869506820de495e855321be066c0cb8faf0cb2001c02080d5005e02544bb40d5800a0a7c05081c71d8e19dc01b84d307323d32067c3490005019648f8064818b03ec00a409d806a0094085407b86c6279203bc3b11385016e480812d1c922412020c00700b6117c981401b800a434c002817f003605547d68041178a0fd46c78da50a963fdc06884630cee020403d8059094e04bc089810c80b3001492b9183087608d41e24041800a006c359817f00ee002c0628d3100820c5c02c83e107be034414f8029028a2b8202cc00500363eb40aa86b302fe1ae40348067046a01643d8809d1b1e369c01e85e9074e3b4409781e4818b099c6d24077800a097445d800905350106002801b02aa1acc0bf86b900d2019c02c809d1b4e0b145b4871d1c760314068804107be3fdc0148d8f1b4a173c01e8077040630d2020c00500b202746d382c516d21c7471d80c501a2031c0f380571f5a36840bf82350f62363c1c68041007a064436a81031da103160bf817507c24bb425e8133033e04a465e409d88ca188a03bc07702fe01a47d682ed00ee01a406a846300ce0f5c71984390102072c8e5807b06fe05940354059800a3eb40bf80c5019e034c1f083dd0a9608d41ce8d8f0daa186c6d3803d80da0ec4306401b800a05fc6cc83ef07ce2f146d28d8f04da35c40c285cf04ba099c2fe800b1a62368408e801b0fb205f46c182db05a6369c6b189730b461dfa00dc0051b320fbc5e2817f1b4a173c12e82671a620f9c6c785fd1b42047406980cf071e002c0f3802101da09b46b880470d6600d418b801b1a1e1aec01e81451caa19dc78083cb0cb24ac4266806f1d8e010c1a9809c807b039c0058cbd15c2068c16d818b1b4d006e00581e700b2057465e8ae118f2041416d803d023e369c38c801a823b00141f78bc50d6605fc09383170312057408e8ae0831300140938317089636941f78bc504da35c400582b70d6605d468780e7031232f457084c317320dfc0df8cf083131f141c28d82824f00146d283ef178a0f9c6c7826d1ae2002c15b80470d6605fc3ec871d0e3638ec0be8d83024e343c35d80e714c2222465e819f034e1f141be8da30cf20c045a98187929e01cc780412782ea057465e8c790986049a0bec38f056e05f40738d0f02ba32f40b98c7882fb39cc38d844b111205f40d28cbd02ba343a0c2c0051b4a0fbc5e286b30ba236941368c2d186a35c40bf82671a62097400582b703ce25bc1018b6900360f446d3861b0baa061416a82db1ac6360c1b08280830b0c5c311829f1b062b840ae83851a1d060e869800482ff00d40ba800282f700940ee417989ea13ec01f417582ea2f140ac8c7882eb05d4687815718f105d600286bb146e32f40a68c7882cb44ac14683548243034406080d308b20482065ce551222032a0b1c03514ad055672a8ff725c9054e4f689f315b227ba0a7c33f0009017635c8004809b013402e40a98152253c02183570cb2016a09cc5cf000904de93881bc826b382c07c852e82571acc00241219d0602aa049d0f3090901fe03f85b307e6024a026c04d02a904760dc837e820304048818912820314a4080411b977a0fbc1fa8d811fee35fa026c2eb07d20132087c2b91f5d04360d48e3723c5040629288fc81bf0f9c17040db8b96001206cc5d10009035e6ed83ef17cd03364b088d718cd009635d8005800a0092065ce2f015502ce37a811c815302a45b140ad8566164c1c440ab80c6075a054c0cf1cc102960e3806e8147)) (q (ReplayFast.packedGroup 6 0x50c00e8091a06a3cd200ec12b257a006c00e935111d602446dd8356812306d43ca8b6e803b005c00e82931ed1023e02e808b804a3b22041c12b16de235c08d403380ba009401990ff1d92009401990ff0232060c15983e101ea03246e84033813a00cc083404592aa43f4246845503ad00ce0958025022602743298033008a04640c1805d006a3d8c1ab83550c363f341448ded054603d41168a3f0152064c02886ed08ae02bc00d4051804a044c08c8183025608dc81c812d09c204ea022c379206a0a7c7f380c309d2250c1164033813a193c0898025025600cc0228379206a0a7c7f390e1202d0116041809d0ca6044c08c8055030601740a0835506ae37b47e681b5008a09cc1ba8050808b4c6447d403381060274327865102260464012805503060174095803512fa0b64826861b04e609e46538045155e019c1f1802d137212d401984610919020e01290ff03063a54089805d1c3600d404e86530c3a03d479a8a3f06ae25e202ac139030602743298055004a01740458357010602444aa81b5011d020e09c8119013a060c52d864f0b2a017409580b1010500060758000815b0fac00d4091811604e40c1811914b602743298055235a193c0718595023e165c85a802500ba0244052857d03be03d405640a5803e26848de409182720464097809d0ca6015404583571f9a42d40c18b490c9e047c02e809101820dd40b48994812304e4097809d0ca6015404590b503062d24327811f004a0174047891d23921232047c11914b602743278597003602b413083eb05c1022e09c81190306296c012805d025604bc03c808380360fac6ce4069938e24aa02ac139013a193c08f814080a70fac6c04033819a00ca024c04907ee0fac5e74049814a2f42019c3891ba209bc00d83f107d6362a002c05d0009008e1f58d0c802f00ac01180170065009e26d84e1007d001600780f90012039c00d8025000a03b4015813700d209ec192843f01050026002800f01da03e406080bf0056009c01180170256002409b806902260964131827b206a37441ee8e3d27060094192843f0c4214c407e80831b8d0026002800f01f20304015811907b6374409b827a800b01cc00281392169001602480c10056003c07c84bb1dda03b421d80b5000a009405e8e550da20f6c07b8027096a19440ce805502560d2c1a3805303ea02e48108009027e044c0784009825600240b080f080a704ac25d8eed001e03b400b802b018203e421d80b50046009c7688e5507b602fc0294055801e09bc024c0170046009c060802b001e03e425d8eed01da10ec05a8ed1000a009405e8e550da20f6c05f812b096a06741a3804900a7052c4f34049825645b405e802b01820f6c0078005004e07d488f8145129201a43e68ba31149003e0248055001e0a5c00b8023004e3b4402980bf0256279a007c00f00aa00ac011801702ca00d4490802b0046005c0b28128801f003c0959034801f003c72a802b002e008c02a912b000a02f401380d5029e08ec775918680930364045400f811603640074019804e008c00b8ed1052e17aa007c09100aa0304015805307ba009c07992c5071203ec0959035001e03540a7802504e200640478e311c8a012404940fb80aa00ac011801702ca03ec01a8129124103ee0158017115d03ce09c808a819b04dc962409181fe0304015805307ba022c13589708117014c02e802b0fc6022c89c8e55029a0aca045c08b0046009c099408b80a600ac3f1812b00aa030405e92c51dda3954159802501fe03cc218854f01560d2c089802b002e008c89580bd017e009c7d78de124ae0a5c14e405580aa022c00280bd01220024037409180a6015409580c101160acc01a802b0fc645b41ee8005017a009c011813f01223bb424081270199024609580cd0056008c00b80d522ba07b419a408b8056015402987e31caa49c410892c480ab015400b802b0046457406a814f047604ac1864055817a001409c80d900aa39540378027028a02fc1bb80c10056014c1ee802500e6056c368812b11ae04043e680fb00b501be0208ea680ab0304015805307ba009c962838900320304015805307ba02f405f8377112a04ac4a4405381b6008c0138017109e017405980c1017a02fc015812b02060094045873703f2196c0fd8e3121b616f49c182fd22563c342cb80531caa188404884cf00de01542428109815e0492048c0bd008204f2045c12b00ba030405f802b0116045c04881cf1bc60f6c2648621048a04248b64091825602f405980910cb2022c08b8faf0046009c00b884f000a08f42de84c902ce056c0f84091818200ac0484117818202f401582b90121022e060802b011602461ed814a811700140cb8037017a009c03580250046005c08b808b0122067208bc1c1003d03f608b84ed14ed035e06b80fb87ee0fac5f040ef8a4614a40b14005825603f407a802b0182054c72a83db0712005c0a582b302720f2406c80fb01de413407380e10876055c11d8277000a09c20abc0f501f603040ab8ded1349055e0158027002e267405a807282a703bc07e80f501f6030405f802b004e008c00b8137258a0e241ee8e3d07b6036c02e823d270604ac13a8621087e31cc0f7859924de4afa00cc137003200942468ec901e6067209bc139042204da00cc019029b0094242401988aa) (ReplayFast.packedGroup 6 0x11d402e800d001e0d8c05b400f804a00d40c1805d001e0044067800d00aa060c02e812b002600541bc829f1dca007c7d6854b07ba0e741cd92cf00da0fc46ca401f825601740c1800d053e3b94012800100aa007c1f581631ab62cb200ac01300aa060c02e812b002a014c7d6854b07ba0e748ac861b00da0fc46db401580260094235800100aa0174095805308ca118c68a81631d222cb2009c011002a11bc0958e55004a004c006846b0002060c02e9155053e007c7d6854b087213b455f401f8ab6008a00ac12b00223954012801300ba00d4529401388ea058c03b803e80230034000818300ba04ac00880251fee008c1f583f71b3a2f04136825d1ade002c02b82e10142366c0d3816d053e3b946cf4011801a11ac000818302560fc41f58d8b07c23f2c14f8567010100360c1812b01aa0094006801107e20fac6c583e1263e034c0689029010100460898183001a004c12e800b0022019c133826d00aa00047fb802307d603a402b802501aa0c5c0958d6f1a5e0adc3ec871b040630c42fe8d97088604540d281a7034636046cd8cbb0642061a009c03d07d63fdc8244011801a00940c18035024e031c95b8014801b01540c1846b00023954351811d001a0e9496283c5002200541f580c1003e012c3d88012803f060c23580550d46000408e800d1caa4b141e28011002a03041f583a508763eb4009c3f700f900460238e6d142d0036000811d00ba00942358035007a39b421f80ae800301540c1805d025600cc00080d3001a004401290ff003e010c0268ebd002611ac1f583f700b1004e02a8033001a01740008011004a060c09580d3003e010c02692c51d7a4d9487f80d5018e006c710845b08aa020c009806b060204c43d4858524d201c2035c0550066003400880d500ba000401293650256034c00f8043009a006c710845b08aa020c00984371d7a0344035819a8027075c04386550cb217a400940838002034c09580330022009400f803521fe49a44c184e112fd01369b280c1007a0d9400d8e2108aa115c297809720060132021c12b006600040698011004a007c006805500ba12141e2801b007b0fc40c0401f81aa097451b808e80230004069818300ba04ac02183a50022186c55a896d0106006a008c043074a0004012936502560a7c006805503060174045845508ae12148fa809f007a007c00883e71b7d027e242845523ea03042f487c703fa14bc2c18e768117010c1f8801a8107009402e8035015d010e012812b00020a7c006805d004e010c040801b1c42116c22b91ab1b16058c2df84ed146e1354571408187d6362c23284631b2246ac2aa8162808700340128027000243fc095829f00aa060c75e80430102006c02983eb07ee1ec4033805881030004069818300aa0034962824900160094095829f08b6115c90380dd025a28dc053827a80870004069818300aa003496282490016009475e802700ba04ac06880810036388422d845508ae020c0a290670bd2010c0b184ed0c1a2be45818cb505c5010e01a8042810704ac02a80330002031c006829f004a43fc9b2805d0036388422d845702d60f149628a3700ce09ec17c84d5072e029453c408180020154019800d1d7a43fc0c1846b07d60fdc02c8267146e019c13d87b1071632ec63b81731a5d01660688bc11fee1174231808100b20baa03ecd8b01922f02006c00d0002017403e802526ca12d425d80ad0caa031c22d8455090a17a497c80bb086e08ec97984a1093e23b400f407d800201f4041816b004a43fa041c12b00020a7c00680330306055472a80c700aa09b413382c709763bb40129365002e445c3f592f300a638e400d400d810600cc00683f707e2060c0aa8001088203040958d8b17820324136825d028e057463b84b51ade002c2368cbb020a03ac15b829f02a206bc6c04083806600341fb818302aa00040958317053e01f465d8bc104ba490a006c0010036048422a845b00ba38840c181551caa0344063812b1b36367c6cb850319de009424280ef013e42b425a84bb0176026400c85f9001901f672a88dc801f042c23a8a62801b17d458d400180ba022c00d802500660fac0c1801504ba002c006815d028e017409580011dca399c00780531ac232ec3c98c76801f017409581830c360f8480883990106079410f400180660fac1f88183002a0974005826704da00340ae806701ea003c0a38055025601f400081550f620f7463a8d7f197234b41c581728003014c16180008107060c1f083dd019e48c4796400180a632ec6cf8c771ade0c640d78449000101f61bc8fe7202e01f4155899d003d003e019818300ba04ac01a80251d92006c00a80f5146e09b4133825d065647f47f38ee50bd60aac9b7400d8066060c02e800d1caa033c0128ec903ba2eac00d80830d46003c12e801587e20fdc1f58bbf0a962f02007ce950256023c51b8015001e28dc0628271002a077402e8179255223aa047c33106560c04847408380ba00340128ec9003604ac0c18e5500aa0fc40bc808302c6243c430890d1386242a041c47509da23d2006c00d00930094478400d82f6009401a800d1756049a006c00d025646c4047818307c2050c02480f5010501268d890bf1d2a28fc0ea801d019212ea00ec04901ae03bc53c400d811e015402e812b006a05ec95e8025001a))) (q (q (ReplayFast.packedGroup 5 0x6c2428a97000204ac4aa90fd24be2b7c9a8800504761234005845b0242026481540158026003c012805d0306003400d8485152e00d4000812b12aa43f492f80d5002200549a8800504760c0c246800b065a116c090902b06be03bc5a78a3c802b0004012803522a200fa008c0250002060c09680270002060c096800f004a0174006801b090a2a5c095895521fa03549a8800504760c0c246832d01a6116c090837d01de00646d484e10429000601280350216000472a818309da0862000ce55004a0174095801102c6005400084ed160500060088035004a00340958001002e058c81b87770ee21dac3c7831b0ab90006012812b0022058c02a80351caa060c02e800d003600042908017196a17cc00f8acd1c22419c27685e90c19007e2ab8d0a802f39541d88a2c80230174006801b001e00940c180350022042c00a8ad91c9208ac1d28521006e007c7ed4015804a395402a8035021613b45114011804a395402e8035002228a2007c05d0256003c006801b004a01e2007c00d0036000402a818300ba04ac0078e55019e00944aa80171c223af400a813d0042133470f80f902dd008672a800100aa129413d816e802f003c02e800d0036009424289550232033c72a8001030604ac00f80210182115422c852f20ce13348dd801701fa22541368148802f196408780171ced0086006801b000201745a580df0041007e22b8fad0125005606786051c3e1352007c00d003600040c1925f002a037c00f800f1c160082007c00d0036007c07c805d00ce003c0128e1e804335fc6b683851a15003e006801b003e03e40c1925f0002005417080df001e015402e812b006a00942468023004209746884021825a006c22a845b24be008400590390242075c2d180e10cb23c046ca402389c2042a010c12d0016168c8158cb500f5007e006801b0002017400f806f004a255200fc015001e007c9ce8048803f0004006801b0306497c17083ef01be015409586ff0246007c26186c11701007e0968ad911fd0056006801b00ba0534006801b01fe060c92f805d025600541368255013a009408686510c9e18f4987845506ea17a400f8067004210dc15284b3206200c4034402180ba0094006801b021a11544aa818324be015421e8021028a014200fce0b12b1005601280350002003400d805d12aa3a9c5b986ff0005003e02e800f006a28a4009c025006a0046276810a801f003400d805d004a25540958079030639540aa8111001e2a2c2708a94801f04ac006801b00ba255487e800f06c6058c2708b1c801f000402e8d090f9a36142ab8b10801b00d4012810b0256017401a847514e2) (ReplayFast.packedGroup 4 0x18400c801b22d6105403a8007005a19644d3401b816600940ee8bab0016005474a90ff001a04ac002800f002e2ba451f819b012a018402e801b047a16e4310828f1e19006e0128e9521fe0774006800b0256024400a8005001e005c5748a3f03c206ec97b819b012a2eac0308019079a3744032805d00364afc2f48b870b6a4e3200dc0010166188415082530b710066059802503ba003404a803521fe002c02e812b005600a400c9297248a0e441ea824080330014059802503ba2eac005800d1ba24cdc1cc801100fe00ea00bc00125ee00d40598025175601740958263049a086c10683c51ba2005c9e3802907324e0c12b8620802f0f14084400fa5ee00940ee809b207644941c985a9047d0036000814f0256009400780130122395487f90bf00e6077431c84bb096a0034965805f077e0f6c0328e6d1c72007200ac02522160772009c0410001003e000802500ba003c020832e8023009402781dc801f00d40078001004a01040958179002213b445a4011805e23e2007c025001e11d44c1400f80ba262a006c4bb096a45340c9805e8017053c0004005804a01741974001801a006c0c1805d025600944aa8485152e000492f90fd0022002c1e9802709c2366c9a881630a52001403180448017004c0088015001e009402e8183001a)) (q (ReplayFast.packedGroup 3 0x540078f4901963bdc14f8961007204044308dca801f39540088015077e01740128a97001e003400387251df90056012805d01460e22008c00f1caa0034012800700ba12140428a970e4a4d42007ce550016004c9ce8005001a04ac012805d02aa0acc235807912aa121487e92cb0fc610c44b080ab18ce040443084e100b50016006802500ba39540028013065e0044159400184b20002006c0e70001001e0728000800b036c0008041016600940ee8bab21fe3a54006805d025600149a784b500be025404d8efd011208f492a4005801a002c0128005001e07745d5801521fe3a5400b8ae903c228fc0dd819b012a) (q (ReplayFast.packedGroup 2 0x4c00280c900124adc16040059caa002c009939d000a0044007815b000e04ac0128e55002a035c0808072802b39540958025129e01ca003ce5500164e74012800700ba38bc00a88eb002e24440464017801a04ac0128e55015604046f34015800a056a007c01100163954009939d000a003409580252596) (ReplayFast.packedGroup 1 0x4c01a8003004a05e4012805d002600147368001026a001a000c005000200344b48154800f00346e8805d001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30359 : (runProg 6 (evenMask 217) (s30359,get4 s30359 0) p30359).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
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
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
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
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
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
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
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
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h36 h44 h52 h64 h74 h84 h96 h100 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u108 := (R u44 Z2242 44)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1516 30) 32) 62)
  have good : Claims4 f s30359 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4284 u26 26),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z864,(R (R Z5334 u26 26) u29 29),Z864,Z864⟩,⟨Z1898,Z6920,Z1898,Z1898⟩,Z2843⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z4659,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R Z1046 u22 22),(R Z5428 u29 29),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2071,(R (R Z7143 u52 52) u74 74),Z2071,Z2071⟩,(R u121 Z3058 121)⟩,⟨⟨Z386,Z4873,Z386,Z386⟩,⟨(R u121 Z1274 121),Z5786,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2295,(R Z7413 u28 28),Z2295,Z2295⟩,Z3441⟩,⟨⟨Z632,(R (R Z5200 u22 22) u26 26),Z632,Z632⟩,⟨(R u32 (R u30 Z1608 30) 32),Z6749,(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨(R u121 Z2550 121),(R Z7734 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4355,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z905 84),(R Z5375 u26 26),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1928,Z6973,Z1928,Z1928⟩,Z2875⟩,⟨⟨Z296,(R (R Z4737 u14 14) u29 29),Z296,Z296⟩,⟨Z1075,(R Z5541 u29 29),Z1075,Z1075⟩,⟨(R u121 Z2119 121),Z7216,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u128 Z3242 128)⟩,⟨⟨Z493,(R (R (R Z4921 u14 14) u22 22) u26 26),Z493,Z493⟩,⟨Z1379,Z5820,Z1379,Z1379⟩,⟨Z2401,(R Z7472 u52 52),Z2401,Z2401⟩,Z3517⟩,⟨⟨(R u7 Z707 7),(R (R Z5228 u22 22) u29 29),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1704 65),(R Z6769 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2626,(R Z7754 u28 28),Z2626,Z2626⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4551,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z950 84),(R Z5391 u26 26),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1977,Z7010,Z1977,Z1977⟩,Z2923⟩,⟨⟨(R u71 Z322 71),(R Z4788 u26 26),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1145 7),Z5715,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u44 Z2196 44),Z7258,(R u44 Z2196 44),(R u44 Z2196 44)⟩,Z3317⟩,⟨⟨Z543,(R (R Z4948 u14 14) u26 26),Z543,Z543⟩,⟨Z1430,Z5857,Z1430,Z1430⟩,⟨Z2443,Z7585,Z2443,Z2443⟩,Z3649⟩,⟨⟨(R u71 Z746 71),(R Z5275 u22 22),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1757,(R Z6841 u28 28),Z1757,Z1757⟩,⟨Z2665,Z7782,Z2665,Z2665⟩,(R Z3988 u26 26)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4602,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1008 84),(R Z5408 u26 26),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u71 Z2019 71),(R (R Z7043 u28 28) u74 74),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z339 7),(R Z4817 u29 29),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u32 Z1191 32),Z5759,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u44 (R u36 Z2247 36) 44),Z7335,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,Z3378⟩,⟨⟨Z580,(R Z5012 u14 14),Z580,Z580⟩,⟨(R u32 Z1559 32),(R Z6731 u74 74),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2489,(R Z7645 u28 28),Z2489,Z2489⟩,Z3739⟩,⟨⟨(R Z809 u96 96),(R (R Z5313 u26 26) u29 29),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R Z1816 u100 100),Z6866,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2757,(R Z7832 u52 52),Z2757,Z2757⟩,(R Z4213 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4295 u26 26),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R Z5338 u26 26) u29 29),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1903,Z6926,Z1903,Z1903⟩,Z2854⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z4666,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1051,Z5477,Z1051,Z1051⟩,⟨(R Z2079 u100 100),(R (R Z7156 u52 52) u74 74),(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3071⟩,⟨⟨(R u1 Z398 1),Z4882,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),Z5794,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7444 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3470⟩,⟨⟨Z644,(R (R Z5204 u22 22) u26 26),Z644,Z644⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),Z6753,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7740 u28 28),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4391 u29 29),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z909,(R Z5379 u26 26),Z909,Z909⟩,⟨(R Z1947 u54 54),Z6979,(R Z1947 u54 54),(R Z1947 u54 54)⟩,Z2888⟩,⟨⟨(R u7 Z304 7),(R Z4747 u14 14),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1123 u94 94),(R Z5558 u29 29),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2126 121),Z7227,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3254⟩,⟨⟨Z518,(R (R Z4928 u14 14) u22 22),Z518,Z518⟩,⟨Z1387,Z5836,Z1387,Z1387⟩,⟨Z2413,(R Z7491 u28 28),Z2413,Z2413⟩,Z3525⟩,⟨⟨(R u7 Z716 7),(R (R Z5232 u22 22) u29 29),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1718,(R Z6777 u52 52),Z1718,Z1718⟩,⟨Z2642,(R Z7767 u28 28),Z2642,Z2642⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4562,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z969,(R Z5395 u26 26),Z969,Z969⟩,⟨(R u7 Z1987 7),(R Z7020 u52 52),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z327 71),(R Z4792 u26 26),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1158 71),Z5724,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2230,Z7265,Z2230,Z2230⟩,Z3325⟩,⟨⟨Z547,(R (R Z4952 u14 14) u29 29),Z547,Z547⟩,⟨(R u84 Z1440 84),Z5866,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2449,(R Z7591 u28 28),Z2449,Z2449⟩,Z3670⟩,⟨⟨Z754,(R Z5279 u22 22),Z754,Z754⟩,⟨(R Z1761 u100 100),(R (R Z6846 u28 28) u52 52),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u84 Z2699 84),Z7790,(R u84 Z2699 84),(R u84 Z2699 84)⟩,Z4042⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4614,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1013 84),(R Z5412 u26 26),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z2024,(R Z7052 u74 74),Z2024,Z2024⟩,(R u57 Z3030 57)⟩,⟨⟨(R u7 Z343 7),Z4850,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1212,Z5770,Z1212,Z1212⟩,⟨(R u44 (R u36 Z2251 36) 44),Z7340,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,Z3385⟩,⟨⟨(R (R Z595 u74 74) u108 108),(R Z5019 u14 14),(R (R Z595 u74 74) u108 108),(R (R Z595 u74 74) u108 108)⟩,⟨Z1590,(R Z6735 u74 74),Z1590,Z1590⟩,⟨Z2507,Z7675,Z2507,Z2507⟩,Z3759⟩,⟨⟨(R u1 Z817 1),(R Z5319 u26 26),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1822 36),(R Z6876 u52 52),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7852 u52 52),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,(R Z4239 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4300 u26 26),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z894 84),(R Z5365 u26 26),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1914,Z6937,Z1914,Z1914⟩,Z2863⟩,⟨⟨Z288,Z4691,Z288,Z288⟩,⟨Z1058,Z5487,Z1058,Z1058⟩,⟨Z2083,Z7177,Z2083,Z2083⟩,(R u128 Z3115 128)⟩,⟨⟨(R u65 Z428 65),Z4887,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1337 u74 74) u94 94) u122 122),Z5799,(R (R (R Z1337 u74 74) u94 94) u122 122),(R (R (R Z1337 u74 74) u94 94) u122 122)⟩,⟨Z2334,(R (R Z7451 u28 28) u52 52),Z2334,Z2334⟩,Z3489⟩,⟨⟨Z651,(R (R Z5208 u22 22) u29 29),Z651,Z651⟩,⟨(R u65 Z1689 65),Z6758,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2596,(R Z7745 u28 28),Z2596,Z2596⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4411 u29 29),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z938 u20 20),(R Z5383 u26 26),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1951,(R Z6994 u28 28),Z1951,Z1951⟩,(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨(R u7 Z310 7),(R Z4775 u22 22),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5576 u29 29),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u44 Z2151 44),Z7240,(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R Z3263 u125 125)⟩,⟨⟨Z525,(R (R (R Z4938 u14 14) u26 26) u29 29),Z525,Z525⟩,⟨Z1391,Z5843,Z1391,Z1391⟩,⟨Z2429,(R Z7526 u28 28),Z2429,Z2429⟩,Z3572⟩,⟨⟨(R u7 Z723 7),(R Z5261 u22 22),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u36 Z1726 36),(R Z6791 u52 52),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2652,Z7771,Z2652,Z2652⟩,Z3881⟩⟩,⟨⟨⟨Z88,Z4585,Z88,Z88⟩,⟨(R u84 Z1000 84),(R Z5399 u26 26),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u7 Z1995 7),Z7026,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z331 71),(R Z4796 u26 26),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1167 71),Z5741,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2238 u108 108),(R Z7276 u52 52),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3351⟩,⟨⟨(R u44 Z553 44),(R (R Z4976 u14 14) u29 29),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1487,Z5872,Z1487,Z1487⟩,⟨Z2453,(R Z7596 u28 28),Z2453,Z2453⟩,Z3677⟩,⟨⟨Z785,(R Z5286 u22 22),Z785,Z785⟩,⟨(R u36 Z1771 36),Z6851,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u84 Z2710 84),(R Z7801 u52 52),(R u84 Z2710 84),(R u84 Z2710 84)⟩,(R (R Z4060 u14 14) u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4635,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1017 84),(R Z5416 u26 26),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u36 Z2042 36),(R (R Z7097 u28 28) u74 74),(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z363 71),Z4861,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1224,Z5777,Z1224,Z1224⟩,⟨(R u44 Z2255 44),(R Z7357 u28 28),(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3412⟩,⟨⟨Z599,(R Z5026 u14 14),Z599,Z599⟩,⟨Z1595,(R Z6740 u74 74),Z1595,Z1595⟩,⟨(R u57 Z2518 57),(R Z7692 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3776⟩,⟨⟨(R u65 Z845 65),(R Z5323 u26 26),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u44 (R u36 Z1829 36) 44),(R Z6885 u74 74),(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,(R Z2771 u125 125),(R Z4271 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4311 u26 26),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z901 84),(R Z5371 u26 26),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1922,(R Z6961 u28 28),Z1922,Z1922⟩,Z2869⟩,⟨⟨Z292,Z4727,Z292,Z292⟩,⟨Z1070,Z5508,Z1070,Z1070⟩,⟨(R u57 Z2102 57),(R Z7200 u52 52),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R (R Z461 u14 14) u26 26),Z4897,(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨Z1358,Z5810,Z1358,Z1358⟩,⟨(R (R Z2344 u110 110) u125 125),Z7461,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3500⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5218 u22 22),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u65 Z1698 65),Z6763,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2610 u122 122),(R Z7749 u28 28),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3837⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4525,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z944 84),(R Z5387 u26 26),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z7000 u28 28),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R u128 Z2912 128)⟩,⟨⟨(R u71 Z318 71),(R Z4782 u22 22),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1137 7),(R Z5586 u29 29),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2187 u74 74) u110 110) u122 122),(R Z7249 u28 28),(R (R (R Z2187 u74 74) u110 110) u122 122),(R (R (R Z2187 u74 74) u110 110) u122 122)⟩,(R u128 (R u126 Z3301 126) 128)⟩,⟨⟨Z535,(R (R Z4944 u14 14) u26 26),Z535,Z535⟩,⟨Z1423,Z5852,Z1423,Z1423⟩,⟨Z2434,Z7547,Z2434,Z2434⟩,Z3619⟩,⟨⟨(R u71 Z739 71),(R Z5270 u22 22),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1744,Z6813,Z1744,Z1744⟩,⟨Z2661,Z7777,Z2661,Z2661⟩,Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4594,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1004 84),(R Z5404 u26 26),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u71 Z2012 71),(R Z7039 u74 74),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z335 7),Z4803,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1174 71),Z5754,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u44 Z2243 44),Z7314,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3357⟩,⟨⟨(R u44 Z561 44),(R Z5005 u14 14),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6719,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2463,Z7605,Z2463,Z2463⟩,Z3733⟩,⟨⟨Z797,(R Z5301 u22 22),Z797,Z797⟩,⟨Z1805,Z6858,Z1805,Z1805⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7821 u52 52),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4094 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4648,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1021 84),(R Z5422 u29 29),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z2054,(R (R Z7132 u28 28) u74 74),Z2054,Z2054⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 Z367 71),Z4867,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1265 121),Z5782,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u44 (R u36 Z2259 36) 44),Z7383,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,Z3422⟩,⟨⟨Z626,(R (R (R Z5194 u22 22) u26 26) u29 29),Z626,Z626⟩,⟨(R Z1601 u96 96),(R Z6745 u74 74),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u121 Z2542 121),Z7704,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3784⟩,⟨⟨(R u65 Z853 65),(R (R Z5330 u26 26) u29 29),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1871,Z6910,Z1871,Z1871⟩,Z2830,(R Z4278 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4288 u26 26),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R (R Z5335 u26 26) u29 29),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z1899,Z6921,Z1899,Z1899⟩,Z2851⟩,⟨⟨(R Z269 u14 14),Z4661,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R (R Z1047 u22 22) u29 29),(R Z5429 u29 29),(R (R Z1047 u22 22) u29 29),(R (R Z1047 u22 22) u29 29)⟩,⟨Z2072,(R Z7145 u74 74),Z2072,Z2072⟩,(R u121 Z3059 121)⟩,⟨⟨Z387,Z4874,Z387,Z387⟩,⟨(R u121 Z1276 121),Z5787,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2310,Z7416,Z2310,Z2310⟩,Z3443⟩,⟨⟨Z635,(R (R Z5201 u22 22) u26 26),Z635,Z635⟩,⟨(R u32 (R u30 Z1609 30) 32),Z6750,(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨(R u121 Z2551 121),(R Z7736 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4359,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z906 84),(R Z5376 u26 26),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1931,Z6974,Z1931,Z1931⟩,Z2876⟩,⟨⟨Z297,(R Z4741 u14 14),Z297,Z297⟩,⟨Z1103,(R Z5542 u29 29),Z1103,Z1103⟩,⟨(R u121 Z2121 121),(R Z7217 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u128 Z3245 128)⟩,⟨⟨Z514,(R (R Z4922 u14 14) u22 22),Z514,Z514⟩,⟨Z1381,Z5821,Z1381,Z1381⟩,⟨Z2402,Z7480,Z2402,Z2402⟩,Z3519⟩,⟨⟨(R u7 Z710 7),(R (R Z5229 u22 22) u29 29),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1706,Z6772,Z1706,Z1706⟩,⟨Z2632,(R Z7760 u28 28),Z2632,Z2632⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4554,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z952 84),(R Z5392 u26 26),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1981 7),Z7016,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u128 Z2924 128)⟩,⟨⟨(R u71 Z324 71),(R Z4789 u26 26),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1146 7),Z5716,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u44 Z2198 44),Z7260,(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3319⟩,⟨⟨Z544,(R (R Z4949 u14 14) u26 26),Z544,Z544⟩,⟨(R u84 Z1434 84),Z5859,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2444,(R Z7588 u28 28),Z2444,Z2444⟩,Z3661⟩,⟨⟨(R u71 Z748 71),(R Z5276 u22 22),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1758,(R Z6842 u28 28),Z1758,Z1758⟩,⟨Z2693,(R Z7785 u52 52),Z2693,Z2693⟩,Z4010⟩⟩,⟨⟨⟨Z141,Z4607,Z141,Z141⟩,⟨(R u84 Z1010 84),(R Z5409 u26 26),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u71 Z2021 71),(R Z7045 u74 74),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z340 7),(R Z4819 u29 29),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u32 Z1202 32),Z5760,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u44 Z2248 44),Z7336,(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3380⟩,⟨⟨Z589,(R Z5014 u14 14),Z589,Z589⟩,⟨(R u32 Z1560 32),(R Z6732 u74 74),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u128 Z2490 128),(R Z7647 u28 28),(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3752⟩,⟨⟨(R Z810 u96 96),(R Z5316 u26 26),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1817,(R Z6867 u52 52),Z1817,Z1817⟩,⟨Z2758,Z7834,Z2758,Z2758⟩,(R Z4214 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4297 u26 26),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R Z890 u20 20) u22 22) u26 26),(R (R Z5339 u26 26) u29 29),(R (R (R Z890 u20 20) u22 22) u26 26),(R (R (R Z890 u20 20) u22 22) u26 26)⟩,⟨Z1905,Z6927,Z1905,Z1905⟩,Z2855⟩,⟨⟨Z285,Z4671,Z285,Z285⟩,⟨Z1053,Z5478,Z1053,Z1053⟩,⟨Z2080,(R Z7164 u74 74),Z2080,Z2080⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u1 Z405 1),Z4883,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1282,Z5795,Z1282,Z1282⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7445 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3471⟩,⟨⟨Z646,(R (R Z5205 u22 22) u26 26),Z646,Z646⟩,⟨Z1659,(R Z6754 u28 28),Z1659,Z1659⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7741 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4399 u29 29),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z910,(R Z5380 u26 26),Z910,Z910⟩,⟨(R (R Z1948 u46 46) u54 54),Z6981,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨⟨(R u7 Z305 7),(R Z4749 u14 14),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5560 u29 29),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u121 Z2128 121),Z7232,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3255⟩,⟨⟨Z519,(R (R Z4931 u14 14) u22 22),Z519,Z519⟩,⟨Z1388,Z5837,Z1388,Z1388⟩,⟨Z2417,Z7494,Z2417,Z2417⟩,Z3545⟩,⟨⟨(R u7 Z719 7),(R (R Z5233 u22 22) u29 29),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1720,Z6778,Z1720,Z1720⟩,⟨Z2645,(R (R Z7768 u28 28) u52 52),Z2645,Z2645⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4567,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z997 84),(R Z5396 u26 26),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1990 7),Z7022,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z328 71),(R Z4793 u26 26),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1161 71),Z5725,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2233,Z7272,Z2233,Z2233⟩,Z3326⟩,⟨⟨Z548,(R Z4962 u14 14),Z548,Z548⟩,⟨(R Z1443 u96 96),Z5868,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2450,(R Z7592 u28 28),Z2450,Z2450⟩,Z3671⟩,⟨⟨Z758,(R Z5281 u22 22),Z758,Z758⟩,⟨(R Z1762 u100 100),(R Z6847 u28 28),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u84 Z2701 84),(R Z7794 u52 52),(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z4047⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4619,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u84 Z1014 84),(R Z5413 u26 26),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z2030,(R (R Z7072 u28 28) u74 74),Z2030,Z2030⟩,(R u57 Z3031 57)⟩,⟨⟨(R u7 Z344 7),Z4852,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1215 84),Z5772,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u44 Z2252 44),(R Z7341 u52 52),(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3386⟩,⟨⟨(R (R Z596 u74 74) u108 108),(R Z5020 u14 14),(R (R Z596 u74 74) u108 108),(R (R Z596 u74 74) u108 108)⟩,⟨Z1591,(R Z6736 u74 74),Z1591,Z1591⟩,⟨(R u57 Z2509 57),(R Z7676 u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3762⟩,⟨⟨(R u1 Z823 1),(R Z5320 u26 26),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u44 (R u36 Z1823 36) 44),(R Z6881 u52 52),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,(R (R Z2767 u118 118) u125 125),(R Z4248 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4303 u26 26),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z895,(R Z5366 u26 26),Z895,Z895⟩,⟨Z1919,Z6939,Z1919,Z1919⟩,Z2864⟩,⟨⟨Z289,Z4711,Z289,Z289⟩,⟨Z1060,Z5489,Z1060,Z1060⟩,⟨(R u57 Z2089 57),Z7182,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R Z3121 u108 108) u122 122)⟩,⟨⟨(R u65 Z430 65),Z4888,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1339 u74 74) u94 94) u122 122),Z5800,(R (R (R Z1339 u74 74) u94 94) u122 122),(R (R (R Z1339 u74 74) u94 94) u122 122)⟩,⟨Z2336,Z7456,Z2336,Z2336⟩,Z3491⟩,⟨⟨Z680,(R Z5212 u22 22),Z680,Z680⟩,⟨(R u65 Z1692 65),Z6759,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2602,(R (R Z7746 u28 28) u52 52),Z2602,Z2602⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4416 u29 29),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z940 u20 20),(R Z5384 u26 26),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1954,(R Z6995 u28 28),Z1954,Z1954⟩,(R u128 Z2909 128)⟩,⟨⟨(R u7 Z312 7),(R Z4776 u22 22),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1129,(R Z5580 u29 29),Z1129,Z1129⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z7241,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,(R u128 (R u126 Z3291 126) 128)⟩,⟨⟨Z526,(R (R Z4941 u14 14) u26 26),Z526,Z526⟩,⟨Z1392,Z5844,Z1392,Z1392⟩,⟨Z2431,Z7531,Z2431,Z2431⟩,Z3574⟩,⟨⟨(R u7 Z725 7),(R Z5266 u22 22),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1729,Z6801,Z1729,Z1729⟩,⟨Z2657,Z7773,Z2657,Z2657⟩,Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4586,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1001 84),(R Z5400 u26 26),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u7 Z1996 7),Z7035,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z332 71),(R Z4797 u26 26),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1169 71),Z5742,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2239 u108 108),Z7284,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3352⟩,⟨⟨(R u44 Z555 44),(R (R Z4977 u14 14) u29 29),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1490,(R Z6713 u74 74),Z1490,Z1490⟩,⟨Z2454,Z7597,Z2454,Z2454⟩,Z3691⟩,⟨⟨Z788,(R Z5292 u22 22),Z788,Z788⟩,⟨(R u36 Z1773 36),(R Z6854 u52 52),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R Z2713 u100 100),(R Z7806 u52 52),(R Z2713 u100 100),(R Z2713 u100 100)⟩,(R (R Z4068 u14 14) u29 29)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4639,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1018 84),(R Z5417 u26 26),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z2044,(R (R Z7128 u28 28) u74 74),Z2044,Z2044⟩,(R u121 Z3045 121)⟩,⟨⟨(R u71 Z364 71),Z4864,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1232 u96 96),Z5779,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u44 (R u36 Z2256 36) 44),Z7365,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,Z3413⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z5028 u14 14),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1597,(R Z6741 u74 74),Z1597,Z1597⟩,⟨(R u121 Z2535 121),(R (R Z7695 u28 28) u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3778⟩,⟨⟨(R u65 Z847 65),(R Z5324 u26 26),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1831 36),Z6904,(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z2825,(R Z4273 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4327,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z902 84),(R Z5372 u26 26),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1923,Z6964,Z1923,Z1923⟩,Z2872⟩,⟨⟨Z293,(R (R Z4734 u14 14) u22 22),Z293,Z293⟩,⟨Z1072,(R Z5532 u29 29),Z1072,Z1072⟩,⟨(R u121 Z2112 121),Z7202,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R Z462 u14 14),Z4899,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1364 u28 28),Z5813,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7463,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3501⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),(R Z5220 u22 22),(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨(R u65 Z1700 65),Z6766,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7751 u28 28),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4527,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z945 84),(R Z5388 u26 26),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z1974 u110 110) u118 118),Z7001,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u128 Z2913 128)⟩,⟨⟨(R u71 Z319 71),(R Z4783 u22 22),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1139 7),Z5712,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R (R Z2188 u74 74) u108 108) u110 110) u122 122),(R Z7250 u28 28),(R (R (R (R Z2188 u74 74) u108 108) u110 110) u122 122),(R (R (R (R Z2188 u74 74) u108 108) u110 110) u122 122)⟩,(R u128 (R u126 Z3302 126) 128)⟩,⟨⟨Z538,(R (R Z4945 u14 14) u26 26),Z538,Z538⟩,⟨Z1424,Z5853,Z1424,Z1424⟩,⟨Z2438,(R Z7568 u28 28),Z2438,Z2438⟩,Z3620⟩,⟨⟨(R u71 Z740 71),(R Z5271 u22 22),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1746,Z6832,Z1746,Z1746⟩,⟨Z2662,Z7779,Z2662,Z2662⟩,(R Z3898 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4595,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1005 84),(R Z5405 u26 26),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u71 Z2013 71),(R Z7040 u74 74),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u7 Z336 7),Z4806,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1175 71),Z5755,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u44 (R u36 Z2244 36) 44),(R Z7322 u28 28),(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,Z3372⟩,⟨⟨(R u44 Z564 44),(R Z5008 u14 14),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z6721 u28 28),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u44 Z2472 44),Z7613,(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3735⟩,⟨⟨Z799,(R Z5308 u22 22),Z799,Z799⟩,⟨(R Z1813 u100 100),(R Z6861 u52 52),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7824,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4107 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4649,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1022 84),(R Z5424 u29 29),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z2058,(R (R Z7134 u28 28) u74 74),Z2058,Z2058⟩,(R u121 Z3055 121)⟩,⟨⟨(R u71 Z368 71),Z4868,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1268 121),Z5783,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u44 (R u36 Z2260 36) 44),Z7389,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,Z3424⟩,⟨⟨Z628,(R (R Z5197 u22 22) u26 26),Z628,Z628⟩,⟨(R Z1602 u96 96),(R (R Z6746 u52 52) u74 74),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R u121 Z2544 121),Z7713,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3787⟩,⟨⟨(R u65 Z854 65),(R (R Z5331 u26 26) u29 29),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1879,Z6911,Z1879,Z1879⟩,Z2833,(R Z4279 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4291 u26 26),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R (R Z5336 u26 26) u29 29),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z1900,Z6924,Z1900,Z1900⟩,Z2852⟩,⟨⟨(R Z270 u22 22),Z4663,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1049 u29 29),Z5469,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R Z2077 u100 100),(R Z7153 u74 74),(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u1 Z389 1),Z4875,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1277 121),Z5788,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7437,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3445⟩,⟨⟨Z637,(R (R Z5202 u22 22) u26 26),Z637,Z637⟩,⟨(R u32 Z1614 32),Z6751,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2556,(R Z7738 u28 28),Z2556,Z2556⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4379 u29 29),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z907,(R Z5377 u26 26),Z907,Z907⟩,⟨Z1937,Z6975,Z1937,Z1937⟩,Z2877⟩,⟨⟨Z298,(R Z4742 u14 14),Z298,Z298⟩,⟨Z1105,(R Z5549 u29 29),Z1105,Z1105⟩,⟨(R u121 Z2123 121),Z7220,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u128 Z3246 128)⟩,⟨⟨Z515,(R (R (R Z4923 u14 14) u22 22) u29 29),Z515,Z515⟩,⟨Z1384,Z5822,Z1384,Z1384⟩,⟨Z2404,(R Z7481 u52 52),Z2404,Z2404⟩,Z3521⟩,⟨⟨(R u7 Z713 7),(R (R Z5230 u22 22) u29 29),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1712,Z6773,Z1712,Z1712⟩,⟨(R Z2634 u52 52),(R (R Z7761 u28 28) u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4555,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z958,(R Z5393 u26 26),Z958,Z958⟩,⟨(R u7 Z1984 7),Z7017,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R Z2927 u118 118)⟩,⟨⟨(R u71 Z325 71),(R Z4790 u26 26),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1148 7),Z5718,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2207,Z7262,Z2207,Z2207⟩,Z3321⟩,⟨⟨Z545,(R (R Z4950 u14 14) u26 26),Z545,Z545⟩,⟨(R u84 Z1435 84),Z5861,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2446,(R Z7589 u28 28),Z2446,Z2446⟩,Z3663⟩,⟨⟨(R u71 Z749 71),(R Z5277 u22 22),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1759 u100 100),(R Z6843 u28 28),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2694,Z7788,Z2694,Z2694⟩,Z4014⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4610,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1011 84),(R Z5410 u26 26),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u71 Z2022 71),(R Z7046 u74 74),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z341 7),(R Z4824 u29 29),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1205 u20 20) u22 22),Z5766,(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨(R u44 Z2249 44),Z7337,(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3382⟩,⟨⟨(R Z593 u74 74),(R Z5015 u14 14),(R Z593 u74 74),(R Z593 u74 74)⟩,⟨(R u32 Z1562 32),(R Z6733 u74 74),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u128 Z2500 128),(R (R Z7650 u28 28) u52 52),(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3754⟩,⟨⟨Z811,(R Z5317 u26 26),Z811,Z811⟩,⟨(R u36 Z1819 36),(R Z6872 u52 52),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2761,(R Z7835 u52 52),Z2761,Z2761⟩,(R Z4218 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4298 u26 26),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z891 84),(R Z5363 u26 26),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1909,Z6931,Z1909,Z1909⟩,Z2858⟩,⟨⟨Z286,Z4679,Z286,Z286⟩,⟨Z1054,Z5479,Z1054,Z1054⟩,⟨(R Z2081 u100 100),(R (R Z7172 u52 52) u74 74),(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u128 Z3102 128)⟩,⟨⟨(R u65 Z424 65),Z4884,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1316,Z5796,Z1316,Z1316⟩,⟨(R Z2321 u61 61),(R Z7446 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3472⟩,⟨⟨Z647,(R (R Z5206 u22 22) u26 26),Z647,Z647⟩,⟨(R u1 Z1666 1),Z6756,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7742 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4403 u29 29),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z915,(R Z5381 u26 26),Z915,Z915⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6982 u28 28),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨(R u7 Z308 7),(R (R Z4768 u22 22) u26 26),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5570 u29 29),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2131,Z7233,Z2131,Z2131⟩,Z3256⟩,⟨⟨Z522,(R (R Z4935 u14 14) u22 22),Z522,Z522⟩,⟨Z1389,Z5840,Z1389,Z1389⟩,⟨Z2423,(R Z7523 u28 28),Z2423,Z2423⟩,Z3546⟩,⟨⟨(R u7 Z720 7),(R (R Z5234 u22 22) u29 29),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u36 Z1723 36),(R Z6783 u28 28),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2647,Z7769,Z2647,Z2647⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4579,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z998 84),(R Z5397 u26 26),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1992 7),Z7024,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u71 Z329 71),(R Z4794 u26 26),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1163 71),Z5737,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2236 u108 108),Z7273,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3328⟩,⟨⟨(R u44 Z550 44),(R (R Z4968 u14 14) u29 29),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1484,Z5869,Z1484,Z1484⟩,⟨Z2451,(R Z7594 u28 28),Z2451,Z2451⟩,Z3672⟩,⟨⟨(R u32 Z777 32),(R Z5282 u22 22),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1763,Z6848,Z1763,Z1763⟩,⟨(R u84 Z2705 84),(R Z7796 u52 52),(R u84 Z2705 84),(R u84 Z2705 84)⟩,(R (R Z4058 u14 14) u26 26)⟩⟩,⟨⟨⟨Z194,Z4623,Z194,Z194⟩,⟨(R u84 Z1015 84),(R Z5414 u26 26),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u36 Z2036 36),(R Z7075 u74 74),(R u36 Z2036 36),(R u36 Z2036 36)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z361 71),Z4856,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1220 84),Z5773,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u44 (R u36 Z2253 36) 44),(R Z7354 u28 28),(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,Z3388⟩,⟨⟨(R Z597 u108 108),(R Z5022 u14 14),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1592,(R Z6737 u74 74),Z1592,Z1592⟩,⟨(R u57 Z2512 57),(R Z7689 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3763⟩,⟨⟨(R u65 Z840 65),(R Z5321 u26 26),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1825 36),(R Z6883 u52 52),(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R (R Z2769 u118 118) u125 125),(R Z4255 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4307 u26 26),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z897,(R Z5369 u26 26),Z897,Z897⟩,⟨Z1920,Z6940,Z1920,Z1920⟩,Z2865⟩,⟨⟨Z290,Z4716,Z290,Z290⟩,⟨Z1064,Z5491,Z1064,Z1064⟩,⟨(R u57 Z2093 57),(R Z7192 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3211⟩,⟨⟨(R u65 Z431 65),Z4892,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1340 u74 74) u94 94) u122 122),Z5801,(R (R (R Z1340 u74 74) u94 94) u122 122),(R (R (R Z1340 u74 74) u94 94) u122 122)⟩,⟨Z2339,Z7458,Z2339,Z2339⟩,Z3495⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R Z5213 u22 22),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨(R u65 Z1694 65),Z6761,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z7747 u28 28),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4419 u29 29),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z942 u20 20),(R Z5385 u26 26),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1957,(R Z6996 u28 28),Z1957,Z1957⟩,Z2910⟩,⟨⟨(R u7 Z314 7),(R Z4777 u22 22),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1132 7),(R Z5584 u29 29),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R (R Z2185 u74 74) u108 108) u110 110) u122 122),Z7243,(R (R (R (R Z2185 u74 74) u108 108) u110 110) u122 122),(R (R (R (R Z2185 u74 74) u108 108) u110 110) u122 122)⟩,(R u128 (R u126 Z3292 126) 128)⟩,⟨⟨Z529,(R (R Z4942 u14 14) u26 26),Z529,Z529⟩,⟨Z1393,Z5846,Z1393,Z1393⟩,⟨Z2432,(R Z7537 u52 52),Z2432,Z2432⟩,Z3613⟩,⟨⟨(R u71 Z733 71),(R Z5268 u22 22),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1732,(R Z6808 u28 28),Z1732,Z1732⟩,⟨Z2658,(R Z7774 u52 52),Z2658,Z2658⟩,Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4587,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1002 84),(R Z5401 u26 26),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u71 Z2007 71),(R Z7037 u74 74),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z333 71),(R Z4798 u26 26),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1171 71),Z5752,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2240 u108 108),(R Z7292 u52 52),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3353⟩,⟨⟨Z557,(R (R Z4978 u14 14) u29 29),Z557,Z557⟩,⟨(R (R Z1495 u94 94) u125 125),Z6714,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u44 Z2459 44),(R Z7603 u52 52),(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3692⟩,⟨⟨Z791,(R Z5294 u22 22),Z791,Z791⟩,⟨Z1791,Z6855,Z1791,Z1791⟩,⟨Z2719,(R Z7810 u52 52),Z2719,Z2719⟩,(R Z4082 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4646,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1019 84),(R Z5420 u29 29),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u36 Z2047 36),(R (R Z7129 u28 28) u74 74),(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z365 71),Z4865,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1235,Z5780,Z1235,Z1235⟩,⟨(R u44 (R u36 Z2257 36) 44),(R Z7375 u52 52),(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,Z3415⟩,⟨⟨(R (R Z624 u14 14) u29 29),(R Z5039 u14 14),(R (R Z624 u14 14) u29 29),(R (R Z624 u14 14) u29 29)⟩,⟨Z1598,(R Z6742 u74 74),Z1598,Z1598⟩,⟨(R u121 Z2538 121),Z7697,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3780⟩,⟨⟨(R u65 Z849 65),(R Z5325 u26 26),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u44 (R u36 Z1833 36) 44),Z6905,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,Z2826,(R Z4274 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4343,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z903 84),(R Z5373 u26 26),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1924,Z6968,Z1924,Z1924⟩,Z2873⟩,⟨⟨Z294,(R (R Z4735 u14 14) u26 26),Z294,Z294⟩,⟨Z1073,(R Z5533 u29 29),Z1073,Z1073⟩,⟨(R u121 Z2115 121),Z7208,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R (R Z463 u14 14) u26 26),Z4901,(R (R Z463 u14 14) u26 26),(R (R Z463 u14 14) u26 26)⟩,⟨Z1369,Z5815,Z1369,Z1369⟩,⟨(R (R Z2346 u110 110) u125 125),Z7468,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3503⟩,⟨⟨(R (R (R Z704 u74 74) u94 94) u110 110),(R (R Z5225 u22 22) u29 29),(R (R (R Z704 u74 74) u94 94) u110 110),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,⟨(R u65 Z1701 65),Z6767,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2612 u118 118) u122 122),(R (R Z7752 u28 28) u52 52),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4539,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z947 84),(R Z5389 u26 26),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1975 u110 110) u118 118),Z7003,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z2914⟩,⟨⟨(R u71 Z320 71),(R Z4784 u26 26),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1141 7),Z5713,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2189,(R Z7252 u28 28),Z2189,Z2189⟩,(R u128 (R u126 Z3304 126) 128)⟩,⟨⟨Z540,(R (R Z4946 u14 14) u26 26),Z540,Z540⟩,⟨(R u84 Z1428 84),Z5854,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2439,Z7572,Z2439,Z2439⟩,Z3642⟩,⟨⟨(R u71 Z742 71),(R Z5273 u22 22),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1755,(R Z6839 u28 28),Z1755,Z1755⟩,⟨Z2663,(R Z7780 u52 52),Z2663,Z2663⟩,Z3931⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4599,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1006 84),(R Z5406 u26 26),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u71 Z2016 71),(R Z7041 u74 74),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3018⟩,⟨⟨(R u7 Z337 7),Z4811,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1177,Z5757,Z1177,Z1177⟩,⟨(R u44 Z2245 44),Z7326,(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3373⟩,⟨⟨Z577,(R Z5009 u14 14),Z577,Z577⟩,⟨(R Z1499 u125 125),Z6724,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7616 u52 52),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3737⟩,⟨⟨(R Z807 u96 96),(R Z5310 u22 22),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R Z1814 u100 100),Z6863,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7825 u52 52),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R (R Z4191 u22 22) u26 26)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4651,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1023,(R Z5425 u29 29),Z1023,Z1023⟩,⟨Z2059,(R Z7137 u74 74),Z2059,Z2059⟩,(R u121 Z3056 121)⟩,⟨⟨(R u71 Z369 71),Z4869,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1270 121),Z5784,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u44 Z2261 44),(R Z7390 u52 52),(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3425⟩,⟨⟨Z629,(R (R Z5198 u22 22) u26 26),Z629,Z629⟩,⟨(R Z1603 u96 96),(R Z6747 u74 74),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u121 Z2547 121),(R Z7716 u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3789⟩,⟨⟨(R u65 Z856 65),(R (R Z5332 u26 26) u29 29),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1893,Z6916,Z1893,Z1893⟩,Z2834,(R Z4282 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4292 u26 26),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z5337 u26 26) u29 29),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1902,Z6925,Z1902,Z1902⟩,Z2853⟩,⟨⟨(R (R Z271 u14 14) u22 22),Z4665,(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨Z1050,Z5474,Z1050,Z1050⟩,⟨(R Z2078 u100 100),(R Z7155 u74 74),(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3069⟩,⟨⟨(R u1 Z392 1),Z4876,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),Z5793,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7441,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3469⟩,⟨⟨Z641,(R (R Z5203 u22 22) u26 26),Z641,Z641⟩,⟨(R u32 (R u30 Z1620 30) 32),Z6752,(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨Z2560,(R (R Z7739 u28 28) u52 52),Z2560,Z2560⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4387 u29 29),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z908,(R Z5378 u26 26),Z908,Z908⟩,⟨(R (R Z1945 u46 46) u54 54),Z6976,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z2878⟩,⟨⟨(R u7 Z302 7),(R Z4745 u14 14),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1108,(R Z5550 u29 29),Z1108,Z1108⟩,⟨(R u121 Z2125 121),Z7222,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u128 Z3247 128)⟩,⟨⟨Z517,(R (R Z4927 u14 14) u22 22),Z517,Z517⟩,⟨Z1386,Z5831,Z1386,Z1386⟩,⟨Z2407,(R Z7486 u52 52),Z2407,Z2407⟩,Z3524⟩,⟨⟨(R u7 Z714 7),(R (R Z5231 u22 22) u29 29),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u36 Z1714 36),Z6774,(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨(R Z2635 u52 52),(R Z7762 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4559,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z961,(R Z5394 u26 26),Z961,Z961⟩,⟨(R u7 Z1986 7),Z7019,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z326 71),(R Z4791 u26 26),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1149 7),Z5721,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2226,(R Z7263 u52 52),Z2226,Z2226⟩,Z3323⟩,⟨⟨Z546,(R (R Z4951 u14 14) u26 26),Z546,Z546⟩,⟨Z1436,Z5864,Z1436,Z1436⟩,⟨Z2448,(R Z7590 u28 28),Z2448,Z2448⟩,Z3665⟩,⟨⟨(R u71 Z751 71),(R Z5278 u22 22),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1760 u100 100),(R Z6845 u28 28),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u84 Z2696 84),(R Z7789 u52 52),(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z4022⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4611,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1012 84),(R Z5411 u26 26),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u71 Z2023 71),(R (R Z7051 u52 52) u74 74),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u7 Z342 7),(R Z4825 u29 29),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1209 84),Z5768,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u44 (R u36 Z2250 36) 44),Z7338,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,Z3384⟩,⟨⟨(R (R Z594 u74 74) u108 108),(R Z5018 u14 14),(R (R Z594 u74 74) u108 108),(R (R Z594 u74 74) u108 108)⟩,⟨(R u32 Z1563 32),(R Z6734 u74 74),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z7658 u52 52),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3756⟩,⟨⟨(R u1 Z814 1),(R Z5318 u26 26),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u44 (R u36 Z1820 36) 44),Z6875,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨Z2764,(R Z7846 u52 52),Z2764,Z2764⟩,(R Z4235 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4299 u26 26),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z892 84),(R Z5364 u26 26),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1911,Z6934,Z1911,Z1911⟩,Z2862⟩,⟨⟨Z287,Z4683,Z287,Z287⟩,⟨Z1056,Z5480,Z1056,Z1056⟩,⟨(R Z2082 u100 100),Z7176,(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R u128 Z3104 128)⟩,⟨⟨(R u65 Z427 65),Z4886,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1336 u94 94) u122 122),Z5798,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2332,(R Z7448 u28 28),Z2332,Z2332⟩,Z3488⟩,⟨⟨Z649,(R (R Z5207 u22 22) u26 26),Z649,Z649⟩,⟨(R u1 Z1672 1),Z6757,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7743 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3827⟩⟩,⟨⟨⟨Z35,(R Z4407 u29 29),Z35,Z35⟩,⟨Z917,(R Z5382 u26 26),Z917,Z917⟩,⟨(R (R Z1950 u46 46) u54 54),Z6985,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨(R u7 Z309 7),(R Z4774 u22 22),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5571 u29 29),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2136,(R Z7238 u28 28),Z2136,Z2136⟩,Z3257⟩,⟨⟨Z523,(R (R Z4937 u14 14) u26 26),Z523,Z523⟩,⟨Z1390,Z5841,Z1390,Z1390⟩,⟨Z2428,(R Z7524 u28 28),Z2428,Z2428⟩,Z3550⟩,⟨⟨(R u7 Z722 7),(R Z5258 u22 22),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u36 Z1724 36),Z6786,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2651,Z7770,Z2651,Z2651⟩,Z3880⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4582,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u84 Z999 84),(R Z5398 u26 26),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1993 7),(R Z7025 u52 52),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z330 71),(R Z4795 u26 26),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1165 71),Z5739,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2237 u108 108),Z7275,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3335⟩,⟨⟨Z551,(R (R Z4969 u14 14) u29 29),Z551,Z551⟩,⟨Z1485,Z5871,Z1485,Z1485⟩,⟨Z2452,(R (R Z7595 u28 28) u52 52),Z2452,Z2452⟩,Z3675⟩,⟨⟨(R Z780 u14 14),(R Z5284 u22 22),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R Z1764 u100 100),Z6849,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u84 Z2707 84),Z7798,(R u84 Z2707 84),(R u84 Z2707 84)⟩,(R (R Z4059 u14 14) u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4627,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1016 84),(R Z5415 u26 26),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u36 Z2041 36),(R (R Z7080 u52 52) u74 74),(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z362 71),Z4859,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1221 84),Z5775,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u44 Z2254 44),(R Z7355 u28 28),(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3390⟩,⟨⟨(R (R Z598 u74 74) u108 108),(R Z5023 u14 14),(R (R Z598 u74 74) u108 108),(R (R Z598 u74 74) u108 108)⟩,⟨Z1594,(R (R Z6738 u28 28) u74 74),Z1594,Z1594⟩,⟨(R u57 Z2516 57),(R Z7690 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3775⟩,⟨⟨(R u65 Z843 65),(R Z5322 u26 26),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u44 (R u36 Z1827 36) 44),(R Z6884 u74 74),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,(R (R Z2770 u118 118) u125 125),(R (R Z4259 u26 26) u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4308 u26 26),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z899,(R Z5370 u26 26),Z899,Z899⟩,⟨Z1921,Z6959,Z1921,Z1921⟩,Z2866⟩,⟨⟨Z291,Z4719,Z291,Z291⟩,⟨Z1067,Z5502,Z1067,Z1067⟩,⟨(R u57 Z2095 57),Z7195,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3231⟩,⟨⟨(R Z436 u74 74),Z4896,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1341,Z5806,Z1341,Z1341⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7459 u52 52),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3498⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),(R Z5215 u22 22),(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,⟨(R u65 Z1695 65),(R Z6762 u52 52),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z7748 u28 28),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4523,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z943,(R Z5386 u26 26),Z943,Z943⟩,⟨Z1963,(R (R Z6999 u28 28) u52 52),Z1963,Z1963⟩,Z2911⟩,⟨⟨(R u7 Z317 7),(R Z4781 u22 22),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1135 7),(R Z5585 u29 29),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2186 u74 74) u108 108) u122 122),(R Z7248 u28 28),(R (R (R Z2186 u74 74) u108 108) u122 122),(R (R (R Z2186 u74 74) u108 108) u122 122)⟩,(R u128 (R u126 Z3293 126) 128)⟩,⟨⟨Z532,(R (R Z4943 u14 14) u26 26),Z532,Z532⟩,⟨(R u84 Z1422 84),Z5851,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2433,Z7538,Z2433,Z2433⟩,Z3616⟩,⟨⟨(R u71 Z736 71),(R Z5269 u22 22),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1743,Z6811,Z1743,Z1743⟩,⟨Z2660,Z7775,Z2660,Z2660⟩,Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4590,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1003 84),(R Z5402 u26 26),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u71 Z2010 71),(R Z7038 u74 74),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z2962 121)⟩,⟨⟨Z334,(R Z4799 u29 29),Z334,Z334⟩,⟨(R u71 Z1172 71),Z5753,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2241,Z7295,Z2241,Z2241⟩,Z3355⟩,⟨⟨(R u44 Z559 44),(R Z5003 u14 14),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6715,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u44 Z2461 44),Z7604,(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3696⟩,⟨⟨Z795,(R Z5296 u22 22),Z795,Z795⟩,⟨Z1802,Z6856,Z1802,Z1802⟩,⟨Z2735,(R Z7815 u52 52),Z2735,Z2735⟩,(R Z4086 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4647,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1020 84),(R Z5421 u29 29),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u36 Z2049 36),(R (R Z7130 u28 28) u74 74),(R u36 Z2049 36),(R u36 Z2049 36)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u71 Z366 71),Z4866,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1251 57),Z5781,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u44 Z2258 44),Z7377,(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3418⟩,⟨⟨(R Z625 u29 29),(R (R Z5193 u22 22) u26 26),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R Z1600 u96 96),(R Z6743 u74 74),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u121 Z2541 121),(R Z7703 u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3782⟩,⟨⟨(R u65 Z851 65),(R (R Z5329 u26 26) u29 29),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u44 (R u36 Z1836 36) 44),Z6906,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,Z2827,(R Z4275 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4347,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z904 84),(R Z5374 u26 26),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1925,(R Z6972 u28 28),Z1925,Z1925⟩,Z2874⟩,⟨⟨Z295,(R Z4736 u14 14),Z295,Z295⟩,⟨Z1074,(R Z5539 u29 29),Z1074,Z1074⟩,⟨(R u121 Z2117 121),Z7215,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R Z464 u26 26),Z4903,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1373,Z5816,Z1373,Z1373⟩,⟨(R Z2347 u125 125),Z7469,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3505⟩,⟨⟨Z705,(R (R Z5227 u22 22) u29 29),Z705,Z705⟩,⟨(R u65 Z1703 65),Z6768,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,(R Z7753 u28 28),Z2613,Z2613⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4543,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z948 84),(R Z5390 u26 26),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z7007 u52 52),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R u128 Z2921 128)⟩,⟨⟨(R u71 Z321 71),(R (R Z4785 u26 26) u29 29),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1143 7),Z5714,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u44 Z2194 44),(R Z7254 u28 28),(R u44 Z2194 44),(R u44 Z2194 44)⟩,(R u128 (R Z3315 u96 96) 128)⟩,⟨⟨Z541,(R (R Z4947 u14 14) u26 26),Z541,Z541⟩,⟨(R u84 Z1429 84),Z5856,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2440,(R Z7578 u28 28),Z2440,Z2440⟩,Z3645⟩,⟨⟨(R u71 Z745 71),(R Z5274 u22 22),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1756,(R Z6840 u28 28),Z1756,Z1756⟩,⟨Z2664,Z7781,Z2664,Z2664⟩,(R Z3974 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4600,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1007 84),(R Z5407 u26 26),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u71 Z2018 71),(R Z7042 u74 74),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u7 Z338 7),(R Z4816 u29 29),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1182,Z5758,Z1182,Z1182⟩,⟨(R u44 Z2246 44),(R Z7333 u28 28),(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3375⟩,⟨⟨Z578,(R Z5011 u14 14),Z578,Z578⟩,⟨Z1553,Z6725,Z1553,Z1553⟩,⟨(R u128 Z2488 128),(R Z7630 u52 52),(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3738⟩,⟨⟨(R Z808 u96 96),(R Z5312 u22 22),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R Z1815 u100 100),Z6864,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7830 u52 52),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R Z4197 u22 22) u29 29)⟩⟩,⟨⟨⟨Z247,Z4654,Z247,Z247⟩,⟨(R (R Z1044 u22 22) u29 29),(R Z5426 u29 29),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨Z2070,(R Z7140 u74 74),Z2070,Z2070⟩,(R u121 Z3057 121)⟩,⟨⟨(R u71 Z370 71),Z4870,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1271 121),Z5785,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u44 (R u36 Z2262 36) 44),Z7404,(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,Z3427⟩,⟨⟨Z631,(R (R Z5199 u22 22) u26 26),Z631,Z631⟩,⟨(R Z1604 u96 96),Z6748,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u121 Z2548 121),(R Z7733 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3801⟩,⟨⟨Z859,(R (R Z5333 u26 26) u29 29),Z859,Z859⟩,⟨Z1894,Z6919,Z1894,Z1894⟩,Z2836,(R Z4283 u26 26)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30359 ok30359)
