import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s29495 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277151) (lf 90117) (lf 90117)) (node (lf 55528894308389) (lf 116560312827956) (lf 55528894308389) (lf 55528894308389)) (node (lf 14564335753) (lf 972874282441244708) (lf 14564335753) (lf 14564335753)) (lf 57731273498665)) (node (node (lf 81000834017453136196747268) (lf 810733703893778460) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 129205167038635) (lf 136354743648356) (lf 129205167038635) (lf 129205167038635)) (lf 16174948559) (lf 9372026984762366017742)) (node (node (lf 14161207443) (lf 918828887084204056) (lf 14161207443) (lf 14161207443)) (node (lf 3959873587) (lf 1103486372243030036) (lf 3959873587) (lf 3959873587)) (lf 9076770979996205891734) (lf 1810621)) (node (node (lf 12550627475) (lf 8855491083462813499420) (lf 12550627475) (lf 12550627475)) (node (lf 140200551833775) (lf 7969849200743446724620) (lf 140200551833775) (lf 140200551833775)) (lf 140202699579599) (lf 3326241))) (node (node (node (lf 1335431) (lf 3457387) (lf 1335431) (lf 1335431)) (node (lf 100616656707747) (lf 8855464075059188760628) (lf 100616656707747) (lf 100616656707747)) (node (lf 15772278987) (lf 882809987549134910) (lf 15772278987) (lf 15772278987)) (lf 13355938164155175485482)) (node (node (lf 647185) (lf 1080963973643681803) (lf 647185) (lf 647185)) (node (lf 103365905588394) (lf 9150666036628746534988) (lf 103365905588394) (lf 103365905588394)) (lf 14295916739) (lf 140753663541456)) (node (node (lf 810733704834072708) (lf 15033171992) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 104465886920854) (lf 1103503968992739416) (lf 104465886920854) (lf 104465886920854)) (lf 14564384981) (lf 1148553160883421374)) (node (node (lf 8117414157133615890572) (lf 126455112319016) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13624729795) (lf 855765300040679444) (lf 13624729795) (lf 13624729795)) (lf 9445746397716005191888) (lf 3260721))) (node (node (node (lf 13221568645) (lf 3375481) (lf 13221568645) (lf 13221568645)) (node (lf 57727112241189) (lf 125356808634426) (lf 57727112241189) (lf 57727112241189)) (lf 990904631520952460) (lf 925741)) (node (node (lf 1433759) (lf 1080976068271767559) (lf 1433759) (lf 1433759)) (node (lf 11879702699) (lf 8855464099248444571744) (lf 11879702699) (lf 11879702699)) (lf 9003002018649834406084) (lf 8523817079)) (node (node (lf 118209782210711) (lf 1008923970718318616) (lf 118209782210711) (lf 118209782210711)) (node (lf 1405189058061467672) (lf 7010555456314998652936) (lf 1405189058061467672) (lf 1405189058061467672)) (lf 122060556353690) (lf 3227913)) (node (node (lf 10671579287) (lf 112161729380396) (lf 10671579287) (lf 10671579287)) (node (lf 14295801989) (lf 747680008495218710) (lf 14295801989) (lf 14295801989)) (lf 15772442787) (lf 3350935))) (node (node (node (lf 9739988966106397196292) (lf 98965106622475) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7046766601) (lf 136353669906516) (lf 7046766601) (lf 7046766601)) (lf 16040730831) (lf 110621361574202983892762670)) (node (node (lf 14026940557) (lf 1144046255808168048) (lf 14026940557) (lf 14026940557)) (node (lf 11216124826914660876304) (lf 1103464381204840456) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 103367511432038939215052822) (lf 16577781943)) (node (node (lf 1677893641) (lf 8855247889082935050268) (lf 1677893641) (lf 1677893641)) (node (lf 12685058221) (lf 7969660049559096819724) (lf 12685058221) (lf 12685058221)) (lf 69825498701911) (lf 3277079)) (node (node (lf 88521290514576) (lf 9150539918246993887276) (lf 88521290514576) (lf 88521290514576)) (node (lf 15503777987) (lf 7969849211738563002400) (lf 15503777987) (lf 15503777987)) (lf 61029808136231) (lf 3211601)))) (node (node (node (node (lf 155659) (lf 3375457) (lf 155659) (lf 155659)) (node (lf 88255274378863047984037892) (lf 126455917625396) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 118760544960648) (lf 104460584468516) (lf 118760544960648) (lf 118760544960648)) (lf 62129454227497)) (node (node (lf 112711552868493) (lf 1080949681536499740) (lf 112711552868493) (lf 112711552868493)) (node (lf 1053937981860438178) (lf 136354877866086) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 132506252353741) (lf 9372026984762097385646)) (node (node (lf 46732801122323) (lf 1116987273641295896) (lf 46732801122323) (lf 46732801122323)) (node (lf 16376103093) (lf 1103503964429336596) (lf 16376103093) (lf 16376103093)) (lf 53332287348821) (lf 1720444884563640414)) (node (node (lf 18143888236557) (lf 98967321215016) (lf 18143888236557) (lf 18143888236557)) (node (lf 1144019321196298398) (lf 7969687075554907602964) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 53332690018385) (lf 3227943))) (node (node (node (lf 1597603) (lf 3260783) (lf 1597603) (lf 1597603)) (node (lf 127005875314855) (lf 8633913996089433210934) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535388921925) (lf 8191291221909447508030) (lf 44535388921925) (lf 44535388921925)) (lf 129207851638955)) (node (node (lf 385031) (lf 15033171975) (lf 385031) (lf 385031)) (node (lf 103365905588364) (lf 9150593983432754987092) (lf 103365905588364) (lf 103365905588364)) (lf 14430134419) (lf 140753663295664)) (node (node (lf 7822230220957683957892) (lf 16107044888) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1107989974220062870) (lf 666607514057605128) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 15101272277) (lf 17249018097)) (node (node (lf 4228128799) (lf 139649252048936) (lf 4228128799) (lf 4228128799)) (node (lf 15235375299) (lf 8191291198819703324692) (lf 15235375299) (lf 15235375299)) (lf 9445746396616225063072) (lf 3227961))) (node (node (node (lf 882786900221427845) (lf 3473785) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 2751782921) (lf 136351925076026) (lf 2751782921) (lf 2751782921)) (lf 5436465223) (lf 1957999)) (node (node (lf 1187857) (lf 1080981567373705302) (lf 1187857) (lf 1187857)) (node (lf 11745452199) (lf 9371999957110039068772) (lf 11745452199) (lf 11745452199)) (lf 9003002018649834291348) (lf 8523800679)) (node (node (lf 963870386419851398) (lf 1080989262411497496) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1414164371814629418) (lf 5534689831825006821388) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1843421) (lf 3178765)) (node (node (lf 14966579351) (lf 126455380754476) (lf 14966579351) (lf 14966579351)) (node (lf 125907840311429) (lf 7969849206241004863510) (lf 125907840311429) (lf 125907840311429)) (lf 7047258149) (lf 3227973))) (node (node (node (lf 11342520453) (lf 125353386082315) (lf 11342520453) (lf 11342520453)) (node (lf 96768366002312) (lf 131955757547606) (lf 96768366002312) (lf 96768366002312)) (lf 14966972615) (lf 132507192090799)) (node (node (lf 11879587985) (lf 1026906483658555416) (lf 11879587985) (lf 11879587985)) (node (lf 97318390276241) (lf 1103503963624030216) (lf 97318390276241) (lf 97318390276241)) (lf 122610110881943) (lf 8121032793)) (node (node (lf 5972893705) (lf 112160655638556) (lf 5972893705) (lf 5972893705)) (node (lf 69823216705591) (lf 7010438364923710062604) (lf 69823216705591) (lf 69823216705591)) (lf 105785658228184424395685918) (lf 3195163)) (node (node (lf 123156108132496) (lf 9150611975841031946284) (lf 123156108132496) (lf 123156108132496)) (node (lf 127008023044291) (lf 7969876233336327274528) (lf 127008023044291) (lf 127008023044291)) (lf 127008828350631) (lf 3342673)))) (node (node (node (node (lf 548883) (lf 3514795) (lf 548883) (lf 548883)) (node (lf 56628540153895) (lf 139650057355316) (lf 56628540153895) (lf 56628540153895)) (node (lf 99740291179273090748661770) (lf 999890383721447462) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 13282196222757368004648)) (node (node (lf 112711552966797) (lf 1080956277062172683) (lf 112711552966797) (lf 112711552966797)) (node (lf 1417261) (lf 136355548954736) (lf 1417261) (lf 1417261)) (lf 15101206673) (lf 62129856913489)) (node (node (lf 46732801187861) (lf 1026919677798285336) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228309031) (lf 1103473178908606496) (lf 4228309031) (lf 4228309031)) (lf 53332287348761) (lf 140204310388959)) (node (node (lf 1279038238836817932) (lf 9150404808059149271080) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1597507) (lf 8191075026037589147668) (lf 1597507) (lf 1597507)) (lf 1585320401457315920) (lf 3162411))) (node (node (node (lf 2483101701) (lf 3482023) (lf 2483101701) (lf 2483101701)) (node (lf 8486285992611741450374) (lf 123157516910646) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535388872717) (lf 8781623061066245931070) (lf 44535388872717) (lf 44535388872717)) (lf 129207784521898)) (node (node (lf 81605370723245044590002182) (lf 15301640203) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228259887) (lf 8855491114249139077204) (lf 4228259887) (lf 4228259887)) (lf 48933972254741) (lf 2023651)) (node (node (lf 47832447000599) (lf 1026932871938015256) (lf 47832447000599) (lf 47832447000599)) (node (lf 3691323417) (lf 7969669054559328321544) (lf 3691323417) (lf 3691323417)) (lf 14967087307) (lf 3187075)) (node (node (lf 6375596059) (lf 9150666016837537234984) (lf 6375596059) (lf 6375596059)) (node (lf 11953940565911115702276) (lf 8781650059574266019860) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 15504023779) (lf 3473723))) (node (node (node (lf 319495) (lf 3416479) (lf 319495) (lf 319495)) (node (lf 26940786647049) (lf 126457528238156) (lf 26940786647049) (lf 26940786647049)) (lf 6375989323) (lf 69826572574799)) (node (node (lf 3288473609) (lf 1053965467167572064) (lf 3288473609) (lf 3288473609)) (node (lf 16040452263) (lf 9150666050922397696102) (lf 16040452263) (lf 16040452263)) (lf 48934106488855) (lf 17114800375)) (node (node (lf 1677910037) (lf 92369446043676) (lf 1677910037) (lf 1677910037)) (node (lf 105015911211163) (lf 6124985642184786214924) (lf 105015911211163) (lf 105015911211163)) (lf 15101305045) (lf 3211535)) (node (node (lf 53328528777241) (lf 139649520484396) (lf 53328528777241) (lf 53328528777241)) (node (lf 56630687883331) (lf 7969849208440028119066) (lf 56630687883331) (lf 56630687883331)) (lf 16376439010) (lf 3260743))) (node (node (node (lf 221195) (lf 98965106622488) (lf 221195) (lf 221195)) (node (lf 1400875) (lf 126458870415456) (lf 1400875) (lf 1400875)) (lf 62128917192781) (lf 140203907735759)) (node (node (lf 1204243) (lf 11274616856) (lf 1204243) (lf 1204243)) (node (lf 797232803100295312) (lf 1103473177566429196) (lf 797232803100295312) (lf 797232803100295312)) (lf 118211661586583) (lf 140754200477940)) (node (node (lf 10404098780955983101962) (lf 136349911810076) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 11732696719070832541726) (lf 972854491231846412) (lf 11732696719070832541726) (lf 11732696719070832541726)) (lf 140202833862871) (lf 3375389)) (node (node (lf 2885984291) (lf 9150638997438796218412) (lf 2885984291) (lf 2885984291)) (node (lf 14564253893) (lf 972865487422292000) (lf 14564253893) (lf 14564253893)) (lf 135805189808295) (lf 3490133)))) (node (node (node (node (lf 1204357) (lf 3211625) (lf 1204357) (lf 1204357)) (node (lf 88859811120682653817520134) (lf 8855392017465150701620) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 129206509478091) (lf 8781442906086034505770) (lf 129206509478091) (lf 129206509478091)) (lf 7449960547)) (node (node (lf 918828892453732493) (lf 1026919680147488820) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 26941055082509) (lf 8855464088253328293964) (lf 26941055082509) (lf 26941055082509)) (lf 1728595) (lf 62129454063665)) (node (node (lf 99516339626117) (lf 12482723864) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015642742935) (lf 1103503965234642976) (lf 105015642742935) (lf 105015642742935)) (lf 66526426865689) (lf 1153061708850118878)) (node (node (lf 8117288054694580748428) (lf 116559507521576) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 13356277955) (lf 81370840072212) (lf 13356277955) (lf 13356277955)) (lf 123710025179297) (lf 3309867))) (node (node (node (lf 2483200005) (lf 3473779) (lf 2483200005) (lf 2483200005)) (node (lf 1384489) (lf 131953610063926) (lf 1384489) (lf 1384489)) (lf 114912724033677) (lf 876621)) (node (node (lf 1695889) (lf 16107233392) (lf 1695889) (lf 1695889)) (node (lf 7449468971) (lf 9150611998930776129622) (lf 7449468971) (lf 7449468971)) (lf 119311307530437) (lf 2040053)) (node (node (lf 84023517546408279848181766) (lf 1026937269984591896) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 8120606761) (lf 972852292208590856) (lf 8120606761) (lf 8120606761)) (lf 14967005339) (lf 3318163)) (node (node (lf 10805829787) (lf 8633886968994110799916) (lf 10805829787) (lf 10805829787)) (node (lf 14295867589) (lf 7969714098252183502870) (lf 14295867589) (lf 14295867589)) (lf 15772475619) (lf 3244351))) (node (node (node (lf 1368199) (lf 3441023) (lf 1368199) (lf 1368199)) (node (lf 57727112224777) (lf 117661971955796) (lf 57727112224777) (lf 57727112224777)) (lf 7449862223) (lf 110621361578709332567834670)) (node (node (lf 5436219409) (lf 1053967666190827620) (lf 5436219409) (lf 5436219409)) (node (lf 11215841098488869093392) (lf 9372063010803357253738) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 52232641372183) (lf 17114783975)) (node (node (lf 1677910025) (lf 6715425576528734748700) (lf 1677910025) (lf 1677910025)) (node (lf 104466155389082) (lf 7231790286609372577804) (lf 104466155389082) (lf 104466155389082)) (lf 14832803997) (lf 3326223)) (node (node (lf 87046200935750735069642768) (lf 8855355984270085161004) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12027736550504384708614) (lf 7969786161343779700768) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 61029942616135) (lf 3244363))) (node (node (node (lf 42334217805837) (lf 116557292929048) (lf 42334217805837) (lf 42334217805837)) (node (lf 90068884532267569981440010) (lf 139653010145376) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 12396716473473078755344) (lf 131407411994799)) (node (node (lf 10134659219) (lf 1080956277062172696) (lf 10134659219) (lf 10134659219)) (node (lf 1080961229026295952) (lf 1103503963892465676) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 135804116066455) (lf 2105565)) (node (node (lf 10537361555) (lf 8855392004271011168284) (lf 10537361555) (lf 10537361555)) (node (lf 105015911309471) (lf 7010555458514021908492) (lf 105015911309471) (lf 105015911309471)) (lf 17114587351) (lf 3178785)) (node (node (lf 15235113123) (lf 100067638165556) (lf 15235113123) (lf 15235113123)) (node (lf 14564253833) (lf 91266444738596) (lf 14564253833) (lf 14564253833)) (lf 1108012517094375590) (lf 3490135))))) (node (node (node (node (node (lf 155653) (lf 3293535) (lf 155653) (lf 155653)) (node (lf 29140078338053) (lf 117659824472116) (lf 29140078338053) (lf 29140078338053)) (node (lf 118761216065732) (lf 96764002959396) (lf 118761216065732) (lf 118761216065732)) (lf 66528037642343)) (node (node (lf 112709673787525) (lf 819740903148535836) (lf 112709673787525) (lf 112709673787525)) (node (lf 129204361715875) (lf 139653278580836) (lf 129204361715875) (lf 129204361715875)) (lf 15101206733) (lf 9372026984762366017710)) (node (node (lf 14161240211) (lf 954857684640038936) (lf 14161240211) (lf 14161240211)) (node (lf 1482805) (lf 1103489670777962516) (lf 1482805) (lf 1482805)) (lf 9076798002144061472918) (lf 140753864720572)) (node (node (lf 837756402579759250) (lf 94569274638376) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 140200551833759) (lf 855760901994168332) (lf 140200551833759) (lf 140200551833759)) (lf 140202699579551) (lf 3195173))) (node (node (node (lf 1597575) (lf 3539307) (lf 1597575) (lf 1597575)) (node (lf 127004935774371) (lf 8855473082258443518004) (lf 127004935774371) (lf 127004935774371)) (node (lf 15772246211) (lf 7969885257028256448574) (lf 15772246211) (lf 15772246211)) (lf 131407411962059)) (node (node (lf 253963) (lf 12482723851) (lf 253963) (lf 253963)) (node (lf 96768634470540) (lf 8265105231896812109908) (lf 96768634470540) (lf 96768634470540)) (lf 14295916691) (lf 140753663541424)) (node (node (lf 954848892909928580) (lf 15301640216) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135252682399910) (lf 5460866824533992112136) (lf 135252682399910) (lf 135252682399910)) (lf 15101272279) (lf 17249067257)) (node (node (lf 1302559) (lf 128654135607336) (lf 1302559) (lf 1302559)) (node (lf 14161600707) (lf 8781541973183208931348) (lf 14161600707) (lf 14161600707)) (lf 8302034753247350751392) (lf 3309873))) (node (node (node (lf 10000375941) (lf 3408249) (lf 10000375941) (lf 10000375941)) (node (lf 3288670247) (lf 126456320278586) (lf 3288670247) (lf 3288670247)) (lf 990906280989720716) (lf 827469)) (node (node (lf 1695903) (lf 1053958870097805396) (lf 1695903) (lf 1695903)) (node (lf 11879702695) (lf 8855473106447699329120) (lf 11879702695) (lf 11879702695)) (lf 9003002018649834406036) (lf 8121147495)) (node (node (lf 819742003734659206) (lf 1026938369496236056) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1531963) (lf 7969786148149640167432) (lf 1531963) (lf 1531963)) (lf 122060556288154) (lf 3260681)) (node (node (lf 12819095707) (lf 116559775957036) (lf 12819095707) (lf 12819095707)) (node (lf 15369543813) (lf 7010555464011580047382) (lf 15369543813) (lf 15369543813)) (lf 8634112179769926238370) (lf 3547567))) (node (node (node (lf 9740061023700435124228) (lf 116557292929035) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 97318121824393) (lf 125358687682646) (lf 97318121824393) (lf 97318121824393)) (lf 13893198023) (lf 132507192090855)) (node (node (lf 10805715081) (lf 774704900767711256) (lf 10805715081) (lf 10805715081)) (node (lf 97318524526761) (lf 1103473177297993736) (lf 97318524526761) (lf 97318524526761)) (lf 119311441748167) (lf 16577650871)) (node (node (lf 2214797321) (lf 9371756723147742019612) (lf 2214797321) (lf 2214797321)) (node (lf 12685058205) (lf 8191020978444014092300) (lf 12685058205) (lf 12685058205)) (lf 69825498701855) (lf 3293463)) (node (node (lf 1008894837821505680) (lf 9150548925446248644652) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14430101703) (lf 8191210140623480274976) (lf 14430101703) (lf 14430101703)) (lf 108203214782563847118798886) (lf 3244369)))) (node (node (node (node (lf 286731) (lf 3408225) (lf 286731) (lf 286731)) (node (lf 88255274414891845003001860) (lf 128654940913716) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 118761216065672) (lf 7969786164642314584102) (lf 118761216065672) (lf 118761216065672)) (lf 66527500738601)) (node (node (lf 95118293049477) (lf 1116978478555529244) (lf 95118293049477) (lf 95118293049477)) (node (lf 1053944579064430763) (lf 131957099724906) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 123709085556881) (lf 9372022478413690945710)) (node (node (lf 29139004497941) (lf 1144008871808172056) (lf 29139004497941) (lf 29139004497941)) (node (lf 134153036538004) (lf 1103512760522489876) (lf 134153036538004) (lf 134153036538004)) (lf 66526426882133) (lf 1720444884563640382)) (node (node (lf 15944730714125) (lf 8412526037910170271784) (lf 15944730714125) (lf 15944730714125)) (node (lf 1144019321196232862) (lf 7010483405318030360596) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 53332690018337) (lf 3260711))) (node (node (node (lf 873787397950718084) (lf 3285391) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005875298467) (lf 112162400469046) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436448843) (lf 936853183077679166) (lf 5436448843) (lf 5436448843)) (lf 130857656139978)) (node (node (lf 385055) (lf 15033491552) (lf 385055) (lf 385055)) (node (lf 1433647) (lf 8634103163766457532500) (lf 1433647) (lf 1433647)) (lf 1728707) (lf 1666396739890462770)) (node (node (lf 954862087519248516) (lf 16643981336) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 3691421737) (lf 7010429355525432049672) (lf 3691421737) (lf 3691421737)) (lf 16711885013) (lf 17249018081)) (node (node (lf 6375612447) (lf 9371909852132142661672) (lf 6375612447) (lf 6375612447)) (node (lf 1613893) (lf 8781587009179482718228) (lf 1613893) (lf 1613893)) (lf 1859683) (lf 3277113))) (node (node (node (lf 1105927) (lf 3506553) (lf 1105927) (lf 1105927)) (node (lf 7046766631) (lf 9371981919621785370682) (lf 7046766631) (lf 7046766631)) (lf 6376005711) (lf 62129856929895)) (node (node (lf 1140957193) (lf 1117010364392734806) (lf 1140957193) (lf 1140957193)) (node (lf 12819226795) (lf 9372026978707803340900) (lf 12819226795) (lf 12819226795)) (lf 1761367) (lf 8523800663)) (node (node (lf 7896026205551422750854) (lf 1117018059967332376) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1414164371814629402) (lf 5682263784414951669772) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1810645) (lf 3195149)) (node (node (lf 14966841503) (lf 128654404042796) (lf 14966841503) (lf 14966841503)) (node (lf 125908377182341) (lf 855766399552307222) (lf 125908377182341) (lf 125908377182341)) (lf 57731139018789) (lf 3162439))) (node (node (node (lf 11342585993) (lf 128651921014795) (lf 11342585993) (lf 11342585993)) (node (lf 11342758024) (lf 136353804124246) (lf 11342758024) (lf 11342758024)) (lf 16040714439) (lf 140203907735783)) (node (node (lf 14027071633) (lf 1053928081825431576) (lf 14027071633) (lf 14027071633)) (node (lf 132503030833321) (lf 1103463281961631756) (lf 132503030833321) (lf 132503030833321)) (lf 135804250415303) (lf 1693419988264484952)) (node (node (lf 1269787) (lf 125354795368476) (lf 1269787) (lf 1269787)) (node (lf 69823216705583) (lf 7969687071156861091852) (lf 69823216705583) (lf 69823216705583)) (lf 12913288357382309134366) (lf 3244315)) (node (node (lf 123156108116112) (lf 8634112148975479734316) (lf 123156108116112) (lf 123156108116112)) (node (lf 127008023109831) (lf 8191237162221244547104) (lf 127008023109831) (lf 127008023109831)) (lf 135805726941383) (lf 3375445)))) (node (node (node (node (lf 548899) (lf 3391845) (lf 548899) (lf 548899)) (node (lf 56628540203047) (lf 8633995059783214399540) (lf 56628540203047) (lf 56628540203047)) (node (lf 12175328513094859710474) (lf 7010555475006696325162) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 13282196226605860044840)) (node (node (lf 774704907479523460) (lf 12080701492) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 26941055131685) (lf 139654083887216) (lf 26941055131685) (lf 26941055131685)) (lf 16174948497) (lf 62129856913457)) (node (node (lf 99516339626131) (lf 1080962874132037656) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228309015) (lf 1103486373048336416) (lf 4228309015) (lf 4228309015)) (lf 66526426882073) (lf 140204310388927)) (node (node (lf 103914654638235) (lf 102265856147496) (lf 103914654638235) (lf 103914654638235)) (node (lf 4765294659) (lf 720657311219318804) (lf 4765294659) (lf 4765294659)) (lf 1585320401457315872) (lf 3195179))) (node (node (node (lf 4630585349) (lf 3359091) (lf 4630585349) (lf 4630585349)) (node (lf 8486322021408760414342) (lf 125356540198966) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912724082885) (lf 8191291225207982391364) (lf 114912724082885) (lf 114912724082885)) (lf 1071985919098699946)) (node (node (lf 1187975) (lf 15435874315) (lf 1187975) (lf 1187975)) (node (lf 7449485359) (lf 8412724221582542372950) (lf 7449485359) (lf 7449485359)) (lf 1531272257522516036) (lf 2023635)) (node (node (lf 84022336846697872777953286) (lf 1053954470104891416) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8120623145) (lf 7010483398720960593928) (lf 8120623145) (lf 8120623145)) (lf 14832787659) (lf 3195139)) (node (node (lf 4228112407) (lf 98967589650476) (lf 4228112407) (lf 4228112407)) (node (lf 14295802051) (lf 1071938082557460500) (lf 14295802051) (lf 14295802051)) (lf 15772459235) (lf 3506491))) (node (node (node (lf 581639) (lf 3359103) (lf 581639) (lf 581639)) (node (lf 57727649128485) (lf 128656551526476) (lf 57727649128485) (lf 57727649128485)) (lf 7449731147) (lf 69826438324327)) (node (node (lf 5435957257) (lf 1053965465221333003) (lf 5435957257) (lf 5435957257)) (node (lf 16040583343) (lf 9372063008604333998182) (lf 16040583343) (lf 16040583343)) (lf 52232641470535) (lf 16712130791)) (node (node (lf 18143619768329) (lf 6641602571436743295004) (lf 18143619768329) (lf 18143619768329)) (node (lf 104466222637226) (lf 6272559594774731063308) (lf 104466222637226) (lf 104466222637226)) (lf 15101305037) (lf 3244303)) (node (node (lf 53328528777233) (lf 7822338316140471222316) (lf 53328528777233) (lf 53328528777233)) (node (lf 56630687948871) (lf 972865486348124192) (lf 56630687948871) (lf 56630687948871)) (lf 16376438980) (lf 3293511))) (node (node (node (lf 352267) (lf 100064618266648) (lf 352267) (lf 352267)) (node (lf 58827831877675) (lf 128657893703776) (lf 58827831877675) (lf 58827831877675)) (lf 12396644407632502292496) (lf 140203907735727)) (node (node (lf 1543675923) (lf 963862685005709336) (lf 1543675923) (lf 1543675923)) (node (lf 1080961229026328744) (lf 1103486371706159116) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 135804653068487) (lf 136905708437720)) (node (node (lf 10404224882845061103626) (lf 139648446742556) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 11732696719070564040734) (lf 76972793561100) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 140202833862863) (lf 3440925)) (node (node (lf 2886000675) (lf 9371999926323713490988) (lf 2886000675) (lf 2886000675)) (node (lf 13356277897) (lf 792724797103849508) (lf 13356277897) (lf 13356277897)) (lf 1108016365720846534) (lf 3539285)))) (node (node (node (node (lf 1335429) (lf 3228009) (lf 1335429) (lf 1335429)) (node (lf 88859811120685952419553286) (lf 8412724202890844700724) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13758980291) (lf 7969849217236121141290) (lf 13758980291) (lf 13758980291)) (lf 7181262891)) (node (node (lf 918828892453707908) (lf 1053941277911760948) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 103915728511147) (lf 9150611993433217990732) (lf 103915728511147) (lf 103915728511147)) (lf 5839167571) (lf 141303419363505)) (node (node (lf 117108525670533) (lf 13690830872) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802505322663) (lf 1103496269055787046) (lf 135802505322663) (lf 135802505322663)) (lf 66526963769369) (lf 1153061708850118846)) (node (node (lf 8117414157133615939732) (lf 117659019165736) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 13624713411) (lf 1071938082556903444) (lf 13624713411) (lf 13624713411)) (lf 123710025113761) (lf 3178801))) (node (node (node (lf 4630814725) (lf 3506547) (lf 4630814725) (lf 4630814725)) (node (lf 26940786663461) (lf 136351656640566) (lf 26940786663461) (lf 26940786663461)) (lf 990906280989769924) (lf 876589)) (node (node (lf 1302663) (lf 16644104312) (lf 1302663) (lf 1302663)) (node (lf 4228243495) (lf 9150621006130030886998) (lf 4228243495) (lf 4228243495)) (lf 119311307530389) (lf 2007269)) (node (node (lf 84023517546408279781031942) (lf 1053958868151468056) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8120606745) (lf 74773770305544) (lf 8120606745) (lf 8120606745)) (lf 14966939803) (lf 3350935)) (node (node (lf 10805829783) (lf 100067101294636) (lf 10805829783) (lf 10805829783)) (node (lf 15369609413) (lf 8191075027137100775446) (lf 15369609413) (lf 15369609413)) (lf 15504007363) (lf 3277119))) (node (node (node (lf 1630343) (lf 3473791) (lf 1630343) (lf 1630343)) (node (lf 3288670217) (lf 125358553464916) (lf 3288670217) (lf 3288670217)) (lf 14027448523) (lf 110620845065368920025317422)) (node (node (lf 9731940489) (lf 1080989263955099748) (lf 9731940489) (lf 9731940489)) (node (lf 11216124826914795126824) (lf 9372063014101892137072) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 65426780905495) (lf 17114783959)) (node (node (lf 48929945346057) (lf 6862999529118679597084) (lf 48929945346057) (lf 48929945346057)) (node (lf 12685107381) (lf 7305577262904345001996) (lf 12685107381) (lf 12685107381)) (lf 14832738461) (lf 3162391)) (node (node (lf 10625756950164884619280) (lf 9150503889449974857772) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12027736550504854511622) (lf 7231979448788838760480) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 61029942616103) (lf 3260747))) (node (node (node (lf 80999653353768227677749252) (lf 123151744958471) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 102816082665643) (lf 126459138850916) (lf 102816082665643) (lf 102816082665643)) (lf 14027448525) (lf 140203773485263)) (node (node (lf 10403094675) (lf 1116985074618007576) (lf 10403094675) (lf 10403094675)) (node (lf 1080961228892078224) (lf 1103512759985618956) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 9076798002144061571270) (lf 2105533)) (node (node (lf 12550643867) (lf 9150539909450900865052) (lf 12550643867) (lf 12550643867)) (node (lf 140200551866551) (lf 7969786150348663422988) (lf 140200551866551) (lf 140200551866551)) (lf 14967038111) (lf 3244321)) (node (node (lf 124256223805603) (lf 8855256909476329340980) (lf 124256223805603) (lf 124256223805603)) (node (lf 14564335813) (lf 972870983906312228) (lf 14564335813) (lf 14564335813)) (lf 1108016365720617126) (lf 3277145))))) (node (node (node (node (node (lf 286725) (lf 3318163) (lf 286725) (lf 286725)) (node (lf 55528894341157) (lf 123157382692916) (lf 55528894341157) (lf 55528894341157)) (node (lf 972891882010476680) (lf 1071953475719790628) (lf 972891882010476680) (lf 972891882010476680)) (lf 66527500754985)) (node (node (lf 95118293082253) (lf 10469212171) (lf 95118293082253) (lf 95118293082253)) (node (lf 129205167022243) (lf 128658296356966) (lf 129205167022243) (lf 129205167022243)) (lf 16174948557) (lf 8855513644349823500462)) (node (node (lf 945840594210685075) (lf 963864884028997656) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 3557187605) (lf 1103490770289606676) (lf 3557187605) (lf 3557187605)) (lf 9076798001593970114710) (lf 2089087)) (node (node (lf 1286173) (lf 8412490009113151242280) (lf 1286173) (lf 1286173)) (node (lf 860289795624386718) (lf 5903633724897170210836) (lf 860289795624386718) (lf 860289795624386718)) (lf 9371954918370892693662) (lf 3162407))) (node (node (node (lf 1335443) (lf 3162479) (lf 1335443) (lf 1335443)) (node (lf 100617059377319) (lf 8855491096656953032756) (lf 100617059377319) (lf 100617059377319)) (node (lf 1053955576194228418) (lf 7969903271426765963326) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 131407411962027)) (node (node (lf 385035) (lf 14228185172) (lf 385035) (lf 385035)) (node (lf 846773498580123788) (lf 8412679184486756958292) (lf 846773498580123788) (lf 846773498580123788)) (lf 1761491) (lf 132507124760752)) (node (node (lf 954862087519248530) (lf 15435874328) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 135252682399894) (lf 5534689829625983565832) (lf 135252682399894) (lf 135252682399894)) (lf 136904298930391) (lf 17249067249)) (node (node (lf 2214846491) (lf 131952670539816) (lf 2214846491) (lf 2214846491)) (node (lf 15235342531) (lf 7674755343157132083220) (lf 15235342531) (lf 15235342531)) (lf 9445746397716005126304) (lf 3326257))) (node (node (node (lf 13221601413) (lf 3424633) (lf 13221601413) (lf 13221601413)) (node (lf 26940786663433) (lf 128655343566906) (lf 26940786663433) (lf 26940786663433)) (lf 1695823) (lf 827437)) (node (node (lf 1695919) (lf 1080980467862077524) (lf 1695919) (lf 1695919)) (node (lf 12819243183) (lf 8855491123045232099428) (lf 12819243183) (lf 12819243183)) (lf 9002984002601856041108) (lf 8121147479)) (node (node (lf 963857191810515078) (lf 1117010363385823256) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 34638576115755) (lf 7969849198544423469064) (lf 34638576115755) (lf 34638576115755)) (lf 120960373571738) (lf 3293449)) (node (node (lf 14966579355) (lf 117659287601196) (lf 14966579355) (lf 14966579355)) (node (lf 125908377247941) (lf 7231979443291280621590) (lf 125908377247941) (lf 125908377247941)) (lf 1876069) (lf 3178821))) (node (node (node (lf 9740061028098481635332) (lf 117656804573195) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 96768366002312) (lf 126458199326806) (lf 96768366002312) (lf 96768366002312)) (lf 14966972619) (lf 140203907735787)) (node (node (lf 11879456905) (lf 10469212184) (lf 11879456905) (lf 11879456905)) (node (lf 132503030849709) (lf 1103486371437723656) (lf 132503030849709) (lf 132503030849709)) (lf 119311441748119) (lf 9372063017957162926262)) (node (node (lf 48930482233353) (lf 100066027552796) (lf 48930482233353) (lf 48930482233353)) (node (lf 12684992669) (lf 666609717644263436) (lf 12684992669) (lf 12684992669)) (lf 12913153249393488019486) (lf 3326231)) (node (node (lf 123156108132508) (lf 8634103141776224976940) (lf 123156108132508) (lf 123156108132508)) (node (lf 15503843527) (lf 855771897110446112) (lf 15503843527) (lf 15503843527)) (lf 131407143526599) (lf 3260753)))) (node (node (node (node (lf 548875) (lf 3440993) (lf 548875) (lf 548875)) (node (lf 1368103) (lf 131953475846196) (lf 1368103) (lf 1368103)) (node (lf 118761216049288) (lf 792724800862027814) (lf 118761216049288) (lf 118761216049288)) (lf 66528037642281)) (node (node (lf 112710479093893) (lf 11275395112) (lf 112710479093893) (lf 112710479093893)) (node (lf 1053944578930204834) (lf 136355146301546) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 132505178579089) (lf 1974385)) (node (node (lf 46731190542357) (lf 12080021528) (lf 46731190542357) (lf 46731190542357)) (node (lf 16376045716) (lf 1103469879702585366) (lf 16376045716) (lf 16376045716)) (lf 48934106603545) (lf 1720444884563509310)) (node (node (lf 18143888187405) (lf 100066832859176) (lf 18143888187405) (lf 18143888187405)) (node (lf 1144019320927797406) (lf 7674566191972782178324) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 53332689952801) (lf 3309863))) (node (node (node (lf 1089541) (lf 3309935) (lf 1089541) (lf 1089541)) (node (lf 127005875364007) (lf 116560447045686) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388921869) (lf 8191327250706466537534) (lf 44535388921869) (lf 44535388921869)) (lf 130857656139946)) (node (node (lf 647199) (lf 15301640199) (lf 647199) (lf 647199)) (node (lf 3288719403) (lf 8855464092651374805076) (lf 3288719403) (lf 3288719403)) (lf 1728659) (lf 2023669)) (node (node (lf 1237015) (lf 17046683672) (lf 1237015) (lf 1237015)) (node (lf 3691421721) (lf 5903633718300100444168) (lf 3691421721) (lf 3691421721)) (lf 16711950553) (lf 17248952545)) (node (node (lf 2080595991) (lf 9150611973642008690728) (lf 2080595991) (lf 2080595991)) (node (lf 11953940561512599404548) (lf 8191327227616722354196) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 6913040483) (lf 3309881))) (node (node (node (lf 73735) (lf 3187075) (lf 73735) (lf 73735)) (node (lf 57727112241161) (lf 8855491099955487916090) (lf 57727112241161) (lf 57727112241161)) (lf 7449747535) (lf 69826572574827)) (node (node (lf 5435957261) (lf 1144031961552699403) (lf 5435957261) (lf 5435957261)) (node (lf 16040452267) (lf 8855491124144743727206) (lf 16040452267) (lf 16040452267)) (lf 52232775721031) (lf 7986798679)) (node (node (lf 18143619768341) (lf 1117019159478976536) (lf 18143619768341) (lf 18143619768341)) (node (lf 1414162721943142426) (lf 5903624713299868942348) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 1810637) (lf 3244301)) (node (node (lf 8191210140627843104918) (lf 131952938975276) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8412670172895966150788) (lf 972859989864153110) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 13134550210374361710628) (lf 3211591))) (node (node (node (lf 756683911430455428) (lf 85770966892568) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 96768366002312) (lf 139652339056726) (lf 96768366002312) (lf 96768366002312)) (lf 16040845519) (lf 132507192058063)) (node (node (lf 14027202705) (lf 1080949679992307736) (lf 14027202705) (lf 14027202705)) (node (lf 132503030833297) (lf 1103464381473275916) (lf 132503030833297) (lf 132503030833297)) (lf 119311441649815) (lf 141303956299993)) (node (node (lf 32437673631771) (lf 128653330300956) (lf 32437673631771) (lf 32437673631771)) (node (lf 69823216705567) (lf 7010483400919983849484) (lf 69823216705567) (lf 69823216705567)) (lf 15101321431) (lf 3277083)) (node (node (lf 1335331) (lf 8855473077860397006892) (lf 1335331) (lf 1335331)) (node (lf 8486466157489704943750) (lf 7969930276531855818784) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 135805726941351) (lf 3391829)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457383) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88858040197222780681601030) (lf 8855355988668131672116) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12175328513094792527882) (lf 7969786166841337839658) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 13282196226605860028456)) (node (node (lf 918820095555379332) (lf 12080021515) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 26941055131661) (lf 139654620758136) (lf 26941055131661) (lf 26941055131661)) (lf 132506252353681) (lf 62129856716849)) (node (node (lf 117108525670547) (lf 12214255640) (lf 117108525670547) (lf 117108525670547)) (node (lf 3691307031) (lf 1103496268653133856) (lf 3691307031) (lf 3691307031)) (lf 66526963769429) (lf 140204310257855)) (node (node (lf 88521223348365) (lf 8633913988392851816488) (lf 88521223348365) (lf 88521223348365)) (node (lf 5033730115) (lf 8781370836397368541204) (lf 5033730115) (lf 5033730115)) (lf 123710025212121) (lf 3244331))) (node (node (node (lf 1409392645) (lf 3391859) (lf 1409392645) (lf 1409392645)) (node (lf 8486322024707362447494) (lf 126456051843126) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 114912724082829) (lf 8191327254005001420868) (lf 114912724082829) (lf 114912724082829)) (lf 925803)) (node (node (lf 1302673) (lf 15704580202) (lf 1302673) (lf 1302673)) (node (lf 3154468903) (lf 9150593984532266614870) (lf 3154468903) (lf 3154468903)) (lf 1531272257522515988) (lf 1859795)) (node (node (lf 84023517438318590189256710) (lf 963886874261880856) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8120623129) (lf 7969714090555602108424) (lf 8120623129) (lf 8120623129)) (lf 14832722075) (lf 3227907)) (node (node (lf 6375596055) (lf 7527082324569524437036) (lf 6375596055) (lf 6375596055)) (node (lf 15369543875) (lf 7010483406417541988374) (lf 15369543875) (lf 15369543875)) (lf 15369789635) (lf 3522875))) (node (node (node (lf 1122439) (lf 3383707) (lf 1122439) (lf 1122439)) (node (lf 2751766537) (lf 136353133035596) (lf 2751766537) (lf 2751766537)) (lf 6375989319) (lf 69826438324303)) (node (node (lf 3288604689) (lf 1080987064931844192) (lf 3288604689) (lf 3288604689)) (node (lf 1450033) (lf 9150666053121420951658) (lf 1450033) (lf 1450033)) (lf 47834326425623) (lf 16712130775)) (node (node (lf 2214797335) (lf 94568469331996) (lf 2214797335) (lf 2214797335)) (node (lf 104466222637210) (lf 6493920523659648335884) (lf 104466222637210) (lf 104466222637210)) (lf 15101304989) (lf 3260687)) (node (node (lf 53328528744465) (lf 8412634126500250615852) (lf 53328528744465) (lf 53328528744465)) (node (lf 12027664488512300269574) (lf 7010510433512864399392) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 1892455) (lf 3342663))) (node (node (node (lf 614411) (lf 196615) (lf 614411) (lf 614411)) (node (lf 90067113590792198824411146) (lf 131956428636256) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 12396716465226540220432) (lf 140203773485287)) (node (node (lf 1812127763) (lf 1008898681950502936) (lf 1812127763) (lf 1812127763)) (node (lf 8855234388183685070992) (lf 1103490769752735756) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 122609976533143) (lf 140754200461528)) (node (node (lf 10671595675) (lf 8412670146501176623132) (lf 10671595675) (lf 10671595675)) (node (lf 96114251522628260181950494) (lf 7969759128750899150860) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 140202833862815) (lf 3490077)) (node (node (lf 11476983971) (lf 9150666019036560490540) (lf 11476983971) (lf 11476983971)) (node (lf 14564335815) (lf 855775192826560548) (lf 14564335815) (lf 14564335815)) (lf 1108016365720846502) (lf 3359063)))) (node (node (node (node (lf 1597573) (lf 3309929) (lf 1597573) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 8634085131775761973300) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129206375243971) (lf 855777394668585002) (lf 129206375243971) (lf 129206375243971)) (lf 61030076604459)) (node (node (lf 253969) (lf 1080962875676033076) (lf 253969) (lf 253969)) (node (lf 97318390292621) (lf 8855491109851092566092) (lf 97318390292621) (lf 97318390292621)) (lf 14430150867) (lf 132507191877809)) (node (node (lf 117110136348821) (lf 14227767320) (lf 117110136348821) (lf 117110136348821)) (node (lf 135802505322647) (lf 1103496270666399806) (lf 135802505322647) (lf 135802505322647)) (lf 12691900407449987498008) (lf 1153061708849987774)) (node (node (lf 8117414157133615939724) (lf 123156577386536) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14161584323) (lf 8781397857995132813332) (lf 14161584323) (lf 14161584323)) (lf 123709890961569) (lf 3211569))) (node (node (node (lf 9463472261) (lf 3539315) (lf 9463472261) (lf 9463472261)) (node (lf 2751782949) (lf 139650191573046) (lf 2751782949) (lf 2751782949)) (lf 936861435992506508) (lf 925797)) (node (node (lf 1433735) (lf 17046683659) (lf 1433735) (lf 1433735)) (node (lf 7449468967) (lf 8855491115348650704982) (lf 7449468967) (lf 7449468967)) (lf 117112149942421) (lf 2007253)) (node (node (lf 100615985488019) (lf 1080980466318344216) (lf 100615985488019) (lf 100615985488019)) (node (lf 8120508441) (lf 7969741112153366380552) (lf 8120508441) (lf 8120508441)) (lf 14161633435) (lf 3178761)) (node (node (lf 12819112095) (lf 8855256905078282829868) (lf 12819112095) (lf 12819112095)) (node (lf 13758931077) (lf 747680004066017302) (lf 13758931077) (lf 13758931077)) (lf 15504007331) (lf 3309887))) (node (node (node (lf 1122313) (lf 3506559) (lf 1122313) (lf 1122313)) (node (lf 7046832169) (lf 128657088397396) (lf 7046832169) (lf 7046832169)) (lf 14027448519) (lf 110621361578709332567638062)) (node (node (lf 10805715085) (lf 1080990363466727526) (lf 10805715085) (lf 10805715085)) (node (lf 91882494582086001678942224) (lf 1103458883646619656) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 103367511432038939215151174) (lf 17114783927)) (node (node (lf 5972893719) (lf 98966515908636) (lf 5972893719) (lf 5972893719)) (node (lf 12685107373) (lf 7453151215494289850380) (lf 12685107373) (lf 12685107373)) (lf 1826911) (lf 3211543)) (node (node (lf 123705863954589) (lf 7896161321232462676012) (lf 123705863954589) (lf 123705863954589)) (node (lf 98531217821735768159698950) (lf 7305766425083811184672) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 57731273252903) (lf 3342667))) (node (node (node (lf 81000833945388945089052676) (lf 123151744958475) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 129204361732267) (lf 128658162139236) (lf 129204361732267) (lf 129204361732267)) (lf 132505178595533) (lf 140203773452495)) (node (node (lf 14161191059) (lf 810742494416699416) (lf 14161191059) (lf 14161191059)) (node (lf 3691421747) (lf 1103469879568367636) (lf 3691421747) (lf 3691421747)) (lf 8191327264458147414166) (lf 2007261)) (node (node (lf 10671579283) (lf 8634103132980131954716) (lf 10671579283) (lf 10671579283)) (node (lf 140200551866543) (lf 792710507210866700) (lf 140200551866543) (lf 140200551866543)) (lf 17114587343) (lf 3277089)) (node (node (lf 29140078338083) (lf 8855274923874838855732) (lf 29140078338083) (lf 29140078338083)) (node (lf 14027366537) (lf 93465468026916) (lf 14027366537) (lf 14027366537)) (lf 9076870067985174806694) (lf 3342681))))) (node (node (node (node (node (lf 548869) (lf 3342687) (lf 548869) (lf 548869)) (node (lf 88253503491431971867082756) (lf 125356405981236) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 114362498449544) (lf 972881979022753828) (lf 114362498449544) (lf 114362498449544)) (lf 66528037642341)) (node (node (lf 112710479126669) (lf 954848891969896476) (lf 112710479126669) (lf 112710479126669)) (node (lf 837765199746654370) (lf 131956831289446) (lf 837765199746654370) (lf 837765199746654370)) (lf 14027432081) (lf 9372026984762365821102)) (node (node (lf 1220629) (lf 1008900880973791256) (lf 1220629) (lf 1220629)) (node (lf 3557072917) (lf 1103496267847827476) (lf 3557072917) (lf 3557072917)) (lf 1777753) (lf 69826438225983)) (node (node (lf 18143888236565) (lf 8486276985408123666472) (lf 18143888236565) (lf 18143888236565)) (node (lf 1144019321196298414) (lf 7010438369321756573716) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 1843297) (lf 3211559))) (node (node (node (lf 1597587) (lf 3244399) (lf 1597587) (lf 1597587)) (node (lf 127005338443943) (lf 9372026952319524274228) (lf 127005338443943) (lf 127005338443943)) (node (lf 1679437) (lf 7969930293024530235454) (lf 1679437) (lf 1679437)) (lf 131407411765419)) (node (node (lf 647179) (lf 14227767307) (lf 647179) (lf 647179)) (node (lf 103365704237196) (lf 9150548947436481200212) (lf 103365704237196) (lf 103365704237196)) (lf 14430134467) (lf 1153054011731607728)) (node (node (lf 954862087049461892) (lf 15704342552) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135252212498582) (lf 5903624711100845686792) (lf 135252212498582) (lf 135252212498582)) (lf 16711885015) (lf 17249067233)) (node (node (lf 2214846487) (lf 136350717116456) (lf 2214846487) (lf 2214846487)) (node (lf 14161633475) (lf 7969930269934786052116) (lf 14161633475) (lf 14161633475)) (lf 9445746397715736690848) (lf 3178809))) (node (node (node (lf 13221666949) (lf 3449251) (lf 13221666949) (lf 13221666949)) (node (lf 57727649128487) (lf 131953878499386) (lf 57727649128487) (lf 57727649128487)) (lf 5436465227) (lf 630829)) (node (node (lf 927837191354318982) (lf 1117009264881107028) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 16040468655) (lf 9150639028225121796196) (lf 16040468655) (lf 16040468655)) (lf 9003002017000365523092) (lf 8121147447)) (node (node (lf 963870385950048390) (lf 1117015860944044056) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 34638576050203) (lf 855758702970912776) (lf 34638576050203) (lf 34638576050203)) (lf 122059885199514) (lf 3326217)) (node (node (lf 12819095703) (lf 125355869110316) (lf 12819095703) (lf 12819095703)) (node (lf 117111747289221) (lf 7674701301061115166742) (lf 117111747289221) (lf 117111747289221)) (lf 57731139264549) (lf 3195205))) (node (node (node (lf 9740061028098951421958) (lf 123154362793995) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 11812544678) (lf 128657222615126) (lf 11812544678) (lf 11812544678)) (lf 16040714443) (lf 132507192090831)) (node (node (lf 14026940553) (lf 1008892084880637976) (lf 14026940553) (lf 14026940553)) (node (lf 132503030849705) (lf 1103490769484300296) (lf 132503030849705) (lf 132503030849705)) (lf 122610110881991) (lf 2039929)) (node (node (lf 5972959257) (lf 7822239228152575868956) (lf 5972959257) (lf 5972959257)) (node (lf 1564735) (lf 8781316788803793485836) (lf 1564735) (lf 1564735)) (lf 12913288357932668928030) (lf 3162395)) (node (node (lf 1008894837821505680) (lf 8855464070661142249516) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15503909063) (lf 7674728328156437577760) (lf 15503909063) (lf 15503909063)) (lf 131407143526567) (lf 3293521)))) (node (node (node (node (lf 286739) (lf 3490145) (lf 286739) (lf 286739)) (node (lf 56628003282983) (lf 136351522422836) (lf 56628003282983) (lf 56628003282983)) (node (lf 1663051) (lf 855775195645329446) (lf 1663051) (lf 1663051)) (lf 13282160193960349040680)) (node (node (lf 112711552835717) (lf 1080956277062172679) (lf 112711552835717) (lf 112711552835717)) (node (lf 1053944579064422562) (lf 139653681234026) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 16175079633) (lf 7584211049)) (node (node (lf 46732801155093) (lf 963869282075574296) (lf 46732801155093) (lf 46732801155093)) (node (lf 1499191) (lf 1103496267982045206) (lf 1499191) (lf 1499191)) (lf 66526963769431) (lf 141304358953199)) (node (node (lf 1279039888305635348) (lf 7896026211044618059816) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 9371806279240076607646) (lf 7969714097152671875092) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 53332287299617) (lf 3326247))) (node (node (node (lf 872488965) (lf 3342703) (lf 872488965) (lf 872488965)) (node (lf 6715398561535624495238) (lf 117659958689846) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 42336231399437) (lf 972881980096708670) (lf 42336231399437) (lf 42336231399437)) (lf 130857655943338)) (node (node (lf 647215) (lf 15301927012) (lf 647215) (lf 647215)) (node (lf 3288719399) (lf 9150621005030519259220) (lf 3288719399) (lf 3288719399)) (lf 1744981) (lf 2007251)) (node (node (lf 47830836387863) (lf 1008918473160097816) (lf 47830836387863) (lf 47830836387863)) (node (lf 8120623157) (lf 7010438362724686807048) (lf 8120623157) (lf 8120623157)) (lf 1117015867454570708) (lf 1157564758855909600)) (node (node (lf 4228112411) (lf 9150620980841263448104) (lf 4228112411) (lf 4228112411)) (node (lf 11953940565910645915652) (lf 999880488116797460) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 7181492323) (lf 3359035))) (node (node (node (lf 188423) (lf 3219847) (lf 188423) (lf 188423)) (node (lf 3288670245) (lf 125358016593996) (lf 3288670245) (lf 3288670245)) (lf 5302214727) (lf 69826572574823)) (node (node (lf 2214731785) (lf 1026943869403299936) (lf 2214731785) (lf 2214731785)) (node (lf 12819226791) (lf 9150639029324633423974) (lf 12819226791) (lf 12819226791)) (lf 52232775720983) (lf 7986667575)) (node (node (lf 13745439023113) (lf 1117021358502264856) (lf 13745439023113) (lf 13745439023113)) (node (lf 105016045559979) (lf 666609713080860684) (lf 105016045559979) (lf 105016045559979)) (lf 1810589) (lf 3162383)) (node (node (lf 1318945) (lf 136350985551916) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 7969714100451206758426) (lf 1630279) (lf 1630279)) (lf 134155788370116) (lf 3227975))) (node (node (node (lf 106507) (lf 92361661284363) (lf 106507) (lf 106507)) (node (lf 11812544648) (lf 125359358771296) (lf 11812544648) (lf 11812544648)) (lf 1712209) (lf 132507192058031)) (node (node (lf 7674638256168252833928) (lf 837761893560287256) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 132503030800529) (lf 1103469879031496716) (lf 132503030800529) (lf 132503030800529)) (lf 122609976631495) (lf 1153058410315284696)) (node (node (lf 32437539397651) (lf 131951865233436) (lf 32437539397651) (lf 32437539397651)) (node (lf 11732412989545260630046) (lf 7969714092754625363980) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 15101321375) (lf 3326235)) (node (node (lf 2617548835) (lf 8855491092258906521644) (lf 2617548835) (lf 2617548835)) (node (lf 14027382981) (lf 8191327234213792120864) (lf 14027382981) (lf 14027382981)) (lf 131407143297191) (lf 3424597)))) (node (node (node (node (lf 1106053) (lf 3178857) (lf 1106053) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 8412670159695316156468) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893214411) (lf 792726999885283370) (lf 13893214411) (lf 13893214411)) (lf 1925227)) (node (node (lf 918828891648401540) (lf 954862086109429812) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 24741897609229) (lf 8634031101774372962380) (lf 24741897609229) (lf 24741897609229)) (lf 8855446076609906966672) (lf 7584161873)) (node (node (lf 117110136283283) (lf 1026920777309929496) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638307581975) (lf 1103500666699710496) (lf 34638307581975) (lf 34638307581975)) (lf 53332287332377) (lf 140203773386943)) (node (node (lf 6936696433977169445004) (lf 112161460944936) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 5033746499) (lf 792714901499183124) (lf 5033746499) (lf 5033746499)) (lf 123710025179345) (lf 3260715))) (node (node (node (lf 4630618117) (lf 3424627) (lf 4630618117) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 128655075131446) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 112713566560397) (lf 972891875701358672) (lf 112713566560397) (lf 112713566560397)) (lf 876645)) (node (node (lf 1433745) (lf 16107044871) (lf 1433745) (lf 1433745)) (node (lf 4228243499) (lf 8855464093750886432854) (lf 4228243499) (lf 4228243499)) (lf 1531272257522401300) (lf 135256306630866)) (node (node (lf 84023517546404981246148614) (lf 1008922871206674456) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3557105689) (lf 747672307484622856) (lf 3557105689) (lf 3557105689)) (lf 14967005387) (lf 3252619)) (node (node (lf 6375858207) (lf 7822230229749414133804) (lf 6375858207) (lf 6375858207)) (node (lf 117111747289283) (lf 7674566193072293806102) (lf 117111747289283) (lf 117111747289283)) (lf 15369789603) (lf 3162431))) (node (node (node (lf 1237127) (lf 3408255) (lf 1237127) (lf 1237127)) (node (lf 7046766629) (lf 139651667968076) (lf 7046766629) (lf 7046766629)) (lf 7449731143) (lf 69826438291535)) (node (node (lf 5436088337) (lf 1117015860944044043) (lf 5436088337) (lf 5436088337)) (node (lf 62125695672361) (lf 9372026982006338224234) (lf 62125695672361) (lf 62125695672361)) (lf 65427317907527) (lf 16712130743)) (node (node (lf 48930482233367) (lf 7822194192156302082076) (lf 48930482233367) (lf 48930482233367)) (node (lf 103366643761306) (lf 7010429357724455305228) (lf 103366643761306) (lf 103366643761306)) (lf 14832804045) (lf 3293455)) (node (node (lf 10625473221738958618640) (lf 8633995055385167888428) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 12027736546106338197510) (lf 7969759139746015428640) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 57731273482311) (lf 3195211))) (node (node (node (lf 1155085) (lf 196619) (lf 1155085) (lf 1155085)) (node (lf 90068884478223274941366282) (lf 136354475212896) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 12396716473473078771728) (lf 131407411994831)) (node (node (lf 3422740499) (lf 1026913080728420376) (lf 3422740499) (lf 3422740499)) (node (lf 1080961229026328720) (lf 1103496267310956556) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 135804653068439) (lf 2105589)) (node (node (lf 102814874558611) (lf 8634031075386093895708) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911309487) (lf 765688909446594572) (lf 105015911309487) (lf 105015911309487)) (lf 14967038159) (lf 3522845)) (node (node (lf 15235080355) (lf 9372026947921477763116) (lf 15235080355) (lf 15235080355)) (node (lf 14027382921) (lf 972868784883023908) (lf 14027382921) (lf 14027382921)) (lf 1071983720075411622) (lf 3424599)))) (node (node (node (node (lf 1204359) (lf 3342697) (lf 1204359) (lf 1204359)) (node (lf 96218610196643) (lf 8634103146174271488052) (lf 96218610196643) (lf 96218610196643)) (node (lf 15772262603) (lf 972874283515314224) (lf 15772262603) (lf 15772262603)) (lf 58830516477995)) (node (node (lf 385041) (lf 954863185621057590) (lf 385041) (lf 385041)) (node (lf 103915460059277) (lf 9150639015030982262860) (lf 103915460059277) (lf 103915460059277)) (lf 1745107) (lf 141303419117745)) (node (node (lf 117110136283269) (lf 14362001432) (lf 117110136283269) (lf 117110136283269)) (node (lf 135801968320663) (lf 1103503967247908926) (lf 135801968320663) (lf 135801968320663)) (lf 123709622509781) (lf 1153061708313116862)) (node (node (lf 8117414155484147122316) (lf 125355600674856) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15235326147) (lf 7969849205141493235732) (lf 15235326147) (lf 15235326147)) (lf 123709622460577) (lf 3244337))) (node (node (node (lf 10000343173) (lf 3252619) (lf 10000343173) (lf 10000343173)) (node (lf 22542605918217) (lf 8855491097756464660534) (lf 22542605918217) (lf 22542605918217)) (lf 990906280989769868) (lf 925773)) (node (node (lf 1695879) (lf 954875280248963148) (lf 1695879) (lf 1695879)) (node (lf 7449600047) (lf 9150666042126304673878) (lf 7449600047) (lf 7449600047)) (lf 119311307415701) (lf 2007221)) (node (node (lf 118209782145171) (lf 1117009263874179096) (lf 118209782145171) (lf 118209782145171)) (node (lf 1405152774043533336) (lf 747672311913824264) (lf 1405152774043533336) (lf 1405152774043533336)) (lf 122060556353738) (lf 3211529)) (node (node (lf 14966595743) (lf 102266124582956) (lf 14966595743) (lf 14966595743)) (node (lf 15369674949) (lf 855766396733521942) (lf 15369674949) (lf 15369674949)) (lf 15772442819) (lf 3326271))) (node (node (node (lf 79790579942186610048679940) (lf 85770966892555) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727649128457) (lf 131955623329876) (lf 57727649128457) (lf 57727649128457)) (lf 14966989007) (lf 110621361578709332299202606)) (node (node (lf 11879456909) (lf 1080992562489983082) (lf 11879456909) (lf 11879456909)) (node (lf 11216124826914795094032) (lf 1103463281693196296) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 103367511432038939215151126) (lf 16577781975)) (node (node (lf 2214797333) (lf 8412526031313100505116) (lf 2214797333) (lf 2214797333)) (node (lf 12685107357) (lf 7674512144379207122956) (lf 12685107357) (lf 12685107357)) (lf 53332690001999) (lf 3227927)) (node (node (lf 123705863938193) (lf 8634031084182186917932) (lf 123705863938193) (lf 123705863938193)) (node (lf 14430036163) (lf 7674701306558673305632) (lf 14430036163) (lf 14430036163)) (lf 61029808365639) (lf 3178833))) (node (node (node (lf 81000834017446539126980612) (lf 126452897726488) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 102815948431523) (lf 131956697071716) (lf 102815948431523) (lf 102815948431523)) (lf 15101206735) (lf 140203773452463)) (node (node (lf 10403111059) (lf 11543085080) (lf 10403111059) (lf 10403111059)) (node (lf 3959857203) (lf 1103473178103300116) (lf 3959857203) (lf 3959857203)) (lf 9076798002144061571222) (lf 2007229)) (node (node (lf 12550660251) (lf 8855464061865049227292) (lf 12550660251) (lf 12550660251)) (node (lf 140200551866527) (lf 8781442889593360089100) (lf 140200551866527) (lf 140200551866527)) (lf 17114587295) (lf 3293473)) (node (node (lf 55528357437477) (lf 112162266251316) (lf 55528357437477) (lf 55528357437477)) (node (lf 14564237449) (lf 855780690384781348) (lf 14564237449) (lf 14564237449)) (lf 66527500755045) (lf 3162463))))))
set_option maxRecDepth 524288 in
private def p29495 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x315e35f8c569873016461c4d8785a633c2680cd0100bd327e02b8c9e80cf163c03345bf8b7e00aa0ccc0570376050a0cbc1990e02065a6c2c36105411bbe29386d50ddd360e1588d8181aa0b62665c3110f111e4e665879299fb06bc028831719f90fb602d83ec992309146484d7f99821ee268dc4a50a89345e33287250e3d1ef640287bc9923034468d4789857601440d78d170f1232426bec3150f1935ee15d81af068e32441ba87898f1220fc3dc47dd8f821f726bcc48508751d9e42687669aef009c1e64d75838a359a6b9c1bb018d35c62368d449adf03941318d6d85860be2676cced04f135460b381da8eab01446a840b18eaa02c26b5c0ed1ad311740634d6781da1d2622f80c680ff1d2403f4d6188d6031a3afc48f0b511d4e07280c68e9f0134058804d0e9e1d4c426883f0e7a1d7c02f8d610265359634a84749ac7123c3544d6184720c3c1174d5f8f961cf239cc04d00ea1ce466b4d5d81c2024a4bbc97703b5356e1cb8d26996b32d40584d59856a32426abc0ed1aa535563e687d7909e1f5a6a9c2c1018d3546188821c9a9f0134058874f109a1cf403180051a39353617680c69a97011404a4d498e0e15aa65dc0b1197604d26a3c319071d351602c82c3018d350e24486a880cf019c67381da9a7b06bc0388d3c9a83161c23b4d3f862e1e3269ec0f51a770c5c6714d39890e031a69bc0b905f1335e223804d19ad34d602683d69a6702c43a7884d0fbe11d2698c2cd051d34be1fa84fe80c3013400380608eb31d640584d2d8e0e0dd2695c045012534a602681530269349e30e84149a4b16346244737809a1cda67bc15319ed348e3a780b09a4301340334d1f81621d3c426873d00c5347664982169a3705643c6485198ba0b7a41ac851106a1aaa68cc04d047e00c402f4d17868e0dba68ac7410f3d322e64580669a27054c0678245055e1e32688c04d00c1343e026803300c134362c684769a1702d406087070cbe327634682f88f1b013466688050f1a085400780051939333602687450ec6333265accb50435328638383728f7720ac3dd4751816232840ed4733802a02c43a887328f3320143cc4d09838e0c8a683c2c70d15341602b81c909d205123e4c83f0f911f563e087d48e931d240584c49816211dc624874e9a070b1c3504d0199ce075a03dc04d019601ea67fc0b505e101ee03d80610e821d3267ec0f5026509d61a3827499f701cc13a4cf985860bc267bc04d019e069c0eb813312ef33043bd493b83ea0b2414748eb91d6042c087897691d724ec08888ea99eb0b0c1174cf3816a02ec6634c7f99821e523abc75701611fe63fc881110b91fb642887ec86971b2c2b0870c86030c041b4834a90a721544298c7e80db038c0364cf188c2031a39dc0db0e7533be354868699db02c43a887928f2321343c84ceb83e6178410e4ce9907e1e22673c77b0e8320fc3a04ce582a6075a671c04f016232ec09d47af90aa1eba2cfc0eb0b3e07a2670c79319960b723a5c84f0e95337e64682dc99b31e6c16f4cb9909e1e4a65accb90f111e160288cd88e931d3c42687488e7700f404947398faa02c439d87588e631e143c687310e721cf43e98cb48f9f1d4c058473781621d3c3a987310e6e1cf43e78cb5996a018a66ec83f0f9d336e3c688050fa533660f9821699af0e5c1eb4cd5872e13641ee4cd3809e00bc0658cd182b232c2667c04f01a2096c0ac80b10e9e1d4c39887370e7a1d7c666c05f000604ca665c84f0f3933260de838a998f00fc0364cc588b6031a661ccbb016132de65b80b0998320fc3af4cbf8ca62a1a65ec0d5191d32ee3af8cb9907e1d4a65bc75518b204ca3d1c7390f4532d600383d68eb721343ad4cb3809e00c406781531963017c645c0b119161cf23b6c82b0ed932be0e1838a995b0b2c1c54307860e1e12655c1ad026532a64268784994f01540364769909e1da2644c0b519111f2e42687ca994b02c43b48751909e1d42651c2c5071532866458778993f03e40a147618ec220ac3c54c9d8266017c64dc75b060f213439e4039860e00e41034c998e721e3264bc0c507153256167832699271e3405887390ead32460f98214991f0b64646c0b10f36322e426874e991302dc1c54c3d8d821c2c4e2cc3d0dd50e2628589c4870f0e240608386990f1c94335871a990b1af41dc85570981320e0fb86b6990307442c94c7f8d821c32185c6bf061531f60e5838b018a161263dc7ed10a2202a41bc8370d5531e624686a698ef1dcc3f7c8470fdd31d635c86d30de131ce07482f098e31ae437747f590aa1fd2637c6b718db009401385c298d707e416682888d9f1b3c288813109bd31a6165828698cf0b241444c658a9a107c21d48458b222114423880c8b9f1aec2e74c638e461bc2630c4f509de041262fc2dd18bb1e14426879a8f6f21343db41e38172030c0f14c5b8fa23166415876098af0d6c18440bf817e00aa62ac6a10d520b1c629c46d018d1ffe42687fe98a303e40914c4f8aa6110a0f5c0b30176079a0f2c1eb016a079237ac52d0de9313635c86f498971f2c624c84d0fbd140e163868889fb140c35984fc988f1afc2e94c458ab61c0a621c1f5050d204e428881298831acc0e081c3064930fe2f78c3888ff11fc24880c6987b210461dc85510a5128e25084a3005530e60fa82c9046d) (ReplayFast.packedGroup 6 0x37ee6fd83d49d272d840ad8b489d23016c27e4e8f81d603745af4e0b8892382c1ed4ce18c3a3382746c5ef046d3a2e069844719753a2630e865c9d0f0b2c0634e8581e603d45a54cbb809e32ea741c5bb1d031b8435b4e7f817202dc38b86869cfb02241524e7b855a0b643c98cfa9cf30ab40f8829304ed39de22b85d907ad39d634a82de9ce7070407f814a9987069c66181389ce30d8c1854e6f83860d44165838485f70d4463442f385f602dc1794e6d8ab602440d04e6b8936142425a4e6589363992734c5931ccf203c42e4e658a120d2c25a87ef10b1398e2a884c09cc31b5c72fc7290de139762528540825703ec0c14125825600640924e5b89821ad42e74e59893e321272bc2cb0719395624f84c09ca71acc6384e518e521c0a727c6d518e139362a5849f0985392e1dc84c69c93127c2634e478a9a02440bd819e9c8b1b8c2824e438dc60c92720c49d098938fe07485a1037e31523afc72d0ebd38f624e84c29c7714a42604e39878a173a71bc54d083e14fa71ac54f1c6705ec2a04e31877e173a717c6fb0d4138b63e387e09c5716dc2da802a9c53127c29f4d4d85ca3532713c35d0e05077e33980c683bb077c0ee80c69c4b04440c8434d869a1ebc3b84e23850218b2710c28106a5387e17f834c9c3b04741854e1b8db61c8270cc0510fa6337464c87cf0016085a70bc07508a6204270ac7010875384e2a685449067178c40a88329c230d1c1ba4e0f872e38361eb8e0b9abe018a704c1bf01d61d22703c04f09b220ec62d813a9c0b0ac41b74e038066034412f80629c0316e43154dff85621d5c3de836e9bfb00cc1eb8dfb9abe34426fcc03d012937de163869d08c21a126fac0ff033115de2bb84a50a7d37ce0e080ff030537c634885d90cb5169e18981328b47169c37c85a29bdf06a46804ded83660c5c0994deb894a15242b6853e9bd31ba43094de78306040c29f4ce1852607c46704795856a07cc1a383170f291706267813a8b7f17042df4de58bca17ac35b4de381d207826f0c3a507461ada6efc7d507a937761b1830899db01cc15b834719d90c1e183821699fb0c5c67e876104290d2635583489bb7347410b4dd9849235626ebc03100c91e563ca82789bab19c438c4dd383de3464183821499b7336c10c4dd188d20fb26e7c057038e031a2b8c6db0e4e15c438e4dcd8392050a6e5c019194d37262d985ce9b8f19943174dc5858e0bc26e1c3111ab135ce02b8d729b831a7c3814dbf858a072c6b34c538396314a6dec521093a32126ddc39307a9199e33380c69b0f071c02b8d869b73085c6dbc01307ad36ce2368db29b6b0c3c10d4ce7855e176c349865a98a70b4c6294cdb99b60f6a0eccce703b136ce38b8da89b630c546554daf85fe0d226d6c8110eb21cf43ea8063000e0f5262fc2af0bb61a4c62f8216875f085c3c3878f0f8e1f5440f83af07b2142c3084dab89b204ea355c7b50d5536a616986889b4f0c3c1c24da587320fb26d1c4cb1a7b17541f647959a7a1e526d0c5dd1b3f0e4c1eb4d9d88ba0fb26cdc2d31ac1366624286a899c30ab467082769b2f33a43f14d958e2e0b4c1c64d938eb632aa6c8c3430709363e22488109b1b326c02f439f873e0e7435b4d7b80be326c6554d6b8e5231326adc0e3007e329a6a4c59b03d134f66748d589a6b054c6554d29842a32643a280629a4f051437183229a47086c68eccdb07ad344e37483409a1b1d04031474f80b21d3a685c4591a15019e026806680ff01bc03f4ceb80a2347265ac05119691ce622787388e63014c3984cb3834e32ca669c06f19a533560288d7a84eb01cc13a4cc78896343242ac2b105bd213e03a8d26909b01d46ad484788b2352241fc2bb1a7920f60298cea9077114466a407b80de01ea41bc05b1ad520c60d38d28905f069c689482d889234d237ac6b90de9018e026806280bf013402f4065809a019210ac05104290206037808084ef01cc13b417180e205c20b9c07102e50f6602983d887af014c1eb441180ea10421eac05307a90f7602983dc87b7014c1ed421980a2086210ec0510439085e02882168437014410d413b809e04ea09ac04f026904de02781368273013c09c4133809e04ca209c075082501f6037807c84f301cc13c441580ea1052377c6b90ddd20ae02b8cc6904b211c41b47f7908e1fda00ac83f0029206e41f881a8f5320fc3d44811909a348a3e1c84d10491ed63e187b48eef1f0c3bb480f9022203a3f8c8110fe11dd64088774904320c441048159062205239ac8550e691f063e0882e903f1f0440f48078f82201a3fec7c10ff91fa63e087e8900b2014416481d900a20723d6c8050f59200641588008ff720ac3fd47ab90561eaa3bec82b0ef91f1e42787c68f07213c3c146ab907a1aaa41cc83b0d5520ce41c86aa8e6b20cc35540158e6a0052680c0cf009a34026c5c347035e0adc1b74d5980a23562655c0f5009e32aa6c4c0db007a329a67ac05919e901b602a806c98c71ae463145d18d761742186c6bf061930fe02c8c3e845f0164117423780b208da119c059046508c602c8230846b016411a44c38d7a130a0a1c0570285052602b81488297015c0a5414780ae051a0a2c0570289174e35d85d289931af426444c58d7a1312260c6bd0981131e35e84c686131afc18446f18d721bc2379c6b90de5)) (q (ReplayFast.packedGroup 6 0x282c5c6c637140d2c863928a1e962f1a9c50f470f962e1634590429f853e0a743874a258372079a387c2cd1d3e289437b870f0d0e1a2c394889300563ac436f852f1ed91c3e3878eb3112600aa512c7030d5a1c746774a2189622ea42c58b8c943f289450f86351441289631e863714493db637b82cd1eda00ac758870f0d1617ac2014f6d80aa016c2024899913218dc44d4ee981a63ba2676c1af19d9019e06980669ed7034c7994f2788ce3c9a6f7c1631bdd018606980609def0ac477b4d7d849235f2770c2b11dc139d606c8e74986b014461a4ea988be3aa25f5c44b17d5382e0698e0a9c0f06d47034e11856e38426f8c4571be133f615d8cfc98bf091c62f4c91855e324239cc0d30e713be61648ef89ed306c40b94ecd8a9a3b3276cc6bd1db117060da85c09d4b115c7524e9b858a3a6a753c1bf1d4d169e0d985a69c8f0d7c7234d638e5a358a13ac2b704e9331e06b8cc690ab035442a4e3b88a6213a426c44f1099211e0db8846907b0ae441e483b80a620ea03dc02f00f515462a88e3a9ec7153c7b14f598a963d62751c55b1d45351e0e38d469d1b0b447464d9583963652719c54f1c651bd639586f48a4b1cac2924edd8e4a3b72635c62518d5310e1648c429ecf109424f839b098d3d962f087309ec705ec2a14f6182f60d5a7afc07100e6387a7aec46d059a031a7adc28905960d527acc17b1e593d5e0878eba9eab14842604f538a52127c7314f5186b60d4a7a7c2c304693d36408800d07a937f66fe82189e9716cc2e84f4982a617ea7a3c0d10e613d1664d8d109e870d6c1aa4f4187260f6279fc2931b053cf623382cd0c4e1a12398cdfd0e612f3e0f7823d042924e60f98938831715e472e4187830e062c5e74f3b8aa2130a79cc0ed01d2168a79bc0e505f13cd60888e649e67163c23b4f31815e02b410a876102713cbe0f782bb042937e606d8df898a300fc6284f2d893e1502795c1c502550e7e35b839f1e5316f401549c58d8227143844f278c4e3a82633c1f518cd3c9615d831119693c8e0b180cf00bd3c8601d85cb075920661b083088aab03a40f081e905e20be42aa83650e5a1c0a341c1c707191a0634080c50d05172622486970bba17240f7860f1032205c40d87830f9632a43f183d7042e001c04f82091e3f191c23a4c49856203643cec699189100e612780390f3a0b62554c50d0a22144c5544eeb8bc23baa11dc1ef04753aae0d380d519752dae67d87991d55061e0c6818716d53c760da8f1b89b204d2748c54d087d232e74888ca9e33156471e4f178d6a131a78ac317105d3c4e02d80570d6a1ac42824f1183e633aa3c2c2b50f09374e11f8dd28f3b1e0c3ce423b84763bca68cc157034e076a0ecc1d91a313c3e3e88cdd18b21f3c00481349e1b16c42e845018d6a1ac42804b978d7e2e5a785c7d70f0d17ee15d8d3e8bef17ec35885f69e13069c5a44f078eb604ca782c6c10e113c0620f862a9d4702442214b998db22e62706c1ad1d452c9605d80b303d22c926fec013000a38325c2c0331a220eb43e3873e964b015c02a8b248967126c2594b43872637f2596c23b047e2d0a593c15d16592c965c28b2702be05545924b2780ae2e1402a8b2d02a22c9a5c2c16302c205645c24e6d843a1d8409d4c4586ca39b2367cf010d9d2e6602d80590cd617ea5cbc363188921b6440886c96532e5c5cc825f1651318e3688c629e0716c42fc4f018fea202277fc10f1cd5082e0f787cd0fa61e0c64c881d0416086419786109dfb329c00d822e80c31d0c3e8806107a93bee31386290be53be60fa8eb905d60a22702c1a91c093bde12182de9deb179c35b4ef3855e33aa6bec1591af91cc639882169de30a3c1448eef86ba0d52776c1ef1dd70af410b4ee988e6343668687e29bab1c946ea4ee78cee16e42f94d47859e351a772c0b9016e1c5c3454ee38dba1c6a770c25d05bd34b60db82bf1a59285e0d680f5027525d602781b50ead257e1d486b692730ad410e4911820213c40a548e9836604ea44bc6b7110f119c31183a9084907760ee8ed290f321e444388e9021e25d2443c10b022224e243cc91112be043450b486d90da21e408888709103225c440810f110d225e086810b112d3b7e02b80c69dbb19ac36c87189db71b0c3754ed9893a3b5e37186b69b3b10246ce840c9dab14ac6424ed38aaa1692768c1bd1d0d3b3e36086ea9d9b107c2204ecb8b62173a764c6e309f53b1e1da83c3005535de00c8d769d8b011404d4ec3805e01fa183c30700c52fd61898bf49d831fac3fa84de990f1b646434e4f8a5a31c2292c5251c9d20e641c87f109653afe229865f100a1d5a75ecb83052e30225bcc29705262de275dc49b0a1a12d2707c44f1c1d2f465e88be103122e020c5c18b16dd3ae616481f504613ade6878eb5993604ca759c6f71d6307e435b4eaf8d6e07e41ab4ead9016164a755c073055a1d5a754c585016a125a6aac44f072e0f746aa84149d4f16642c24ea58bc20f6a751c0f519753a86212854d1cb930d615d81b70f9d0e8e27883a307d9056e0ad813897d716242b44be997d216242c78bea97d330d42c68be89d3f070c1a881829d3b1b243854e9b81d23a660de80c69d2f03a40df80c69d2b009c74184a30245214e429884087bf0f7c0154e9180ae3a42719c4a51c6510b6216842916b1) (ReplayFast.packedGroup 6 0x1aec4be8893113e232c08888c891972c2458087071615227e5268a3f15620da40888b0091272b2431e8ad68097153420b835d0e06227c449835d0a9a012a44fc54d06ba12242d2889f11570224176489f82fe0782449c6bb11250a762a68417053a1cbc44cc8d9141522062d281b903c11cbe0c684890b4a06e40c18025003e0a3c6a982cd0d4d1c7e2a684170e3e22041668489051e169401081b9018d0a762a6841706ba1c0c560804b91a2122c04485a501d20aa201ac417053a00d402587b51be6063449d8aab140a1cbc53b832f064228c2397c7290e5d1ed637d8417083601ec455827f0302153444c802b0792110a176c2ed055101ee0a78a72809700d414e854d009601ec35d870305363664397ca730c6a29d2180c3bb0b9d01ee20b818d15561534180807a829f18dc537407b9436053c38781091276063421382911b320a6c1758703194e01ec475863710f10c06242814f943a29ca066c04f198501ee5758aff00a2053a01ac29d006a033403d848514be18d452e407b9196121c20b818d155624ec06684330a7a0c042428ecb1e7a01ec3da872e80f737cc39185cf0d62227c19488dd0c6a25bc0888a3914d22a4c03d8a4691bb299c4b68111148a2a3c03d8a368603232c2438417031a2aac49d8df3019a10cc0b58271081e12147658f3d14160c043dac7210d62173a180c635144e27f451186530b5e188441187b506020c844fd48d98c6a2832465c0cd090a2c5a438cb2510e1226646887f381da0aa2243c487019a10cc2e946ed951a0ce44d14487819a105c2438be6877b141c28a8509119503362a68443019a0eec5d340cd877a153422183bb0e1e04240c6853d02d628945d4889911ba033439786dd0dda18dc3f98a7e8ddb2c8446c40cd8e461bb436a86d712861fcc06648dd87561ca44ac8637126a237c46e895b83a2248a4acc3ab126a237c46e81d1124d226637d8eb311320a3a4a1c63710f2222428b8509128524d628a8517129618dc4a743bd8a9a110c1dd83bc91bb044425b8c77031d0ef613f81810a9a110c20d83bd115e00aa436c86d111100d6025818d0e1e237401a48df92d618dc4b648dd886612142e98b16918f237c545489f9a5e1412440c71f0e3a1b6479e47f38c6a18f453e474d87ea17da387c01b00320a3c0608182831b02dc05a828f004a060a01ac29d0a9a110c1dd8034821303ec09440cd93022af451f8ad7149a044403dc3691cc900d620b829d0a9a110c0258427006a0a6c03d8d9911b901fe287893480f7105c555841b144a01fc29e807b1b320334441897c819b0a7c37f83ab1be605ac08880cd02121c3c01280fb051e0b240c6470f82220eac6f9816b030604a405d802b03ea06360c68507096e1fcc3bb818f03a214bc371892b065e24520c6c8890a2a145c284818d09fa2afc31e8ab8831b0fcc13488fb1296080459441099be63ac414780c1059204ac35b85c302120fc42fb410989fe222428a850914d503360b583ab0222313428384b70fe61ddc0c781d1010324a431a892680ff366450f407b8e3e1c7436c8d991e7900d65558df305221c0c35c86ad019a01ec46e86a905820a3c010802503ea031c0948329034606e40798881006a01fc0c6897b065e259a03dcaab1be60a4415482c1051e008401281f5018e04a40dc80f3110200d40878111021201ec040874d1982227c38783f107fe2b9c5748f1d15c1227e58d8b1d1bda2c3a066caab0e061ab438e8291019a226616082a8819b1ab45558df3051e008401281f5018e04a419481a303722204079803500fe06344b1895b12b20da458e858d163d01fe58a8b1916262c3458880cd0896013c15d807e80970a742a6841708360a441ae818106a209fc381804b11a200ac243888b877a110a441c6350c6e25fa440cb09160e163457e40f395ee2be42c68aee80971aec35686b9084e005c02b805902520ca407984331132227c02d805900aa012c35c8881118e0444445832f1105231e5848b0116062bfc5828adf036e00dc15d8455019601fa440c05900ae2bcc5758aed15e2044418b888281e7016c02c805700aa012c35c8427158203cc0a7888115ba044444fc8c7065e227a56ec05900ae015403d888315ca2b8c18b8ae0829f2c245838b0115fe2b7c22580cd036e0aec76140f395e62b745758af515ee2be45768af1036e053c069845501e6136415d8cba95831aec44c429d8a9a105c20d8437086a023c044829c943b18d431b8ac09437286c31b8a1c91a309ec0bf80c6919f233c31b88d0853b0a742e98ba794ba2ab631b8a5a91bb238446e470f8e1e16242c78b1895570b2c74f81c3003e031a470c6350c6e2ab246ecab1119318f4555429d8ba60a72444cb8f174e16345d6434d9112237447088c90222194c2b08bb0853b01dc1a6829c92fb25f431e8980869b05ac1388be717d218dc520834d12d52fa64b68a45069b044417f834d03212f9e13d817f018e22be457863711692e465468b21865e28da58bc8db144318d446fc63714fd236e53e863d1515236656a863d158d224e44986350c6e236a449c8d90c7a237a14fc2cd0d0d0a7614e853d053e00940c0828f059a1a9450f44b18a0e224c2c4858f17d212c45c84893944230cc2c58be6853f0a7414f8b170dee2c84352889300563ac439786d50dda1b4c1f684029753))) (q (q (ReplayFast.packedGroup 6 0xd41ae8339134609ee1378df9055101de07986bb002e0bb403b8e270a6a18e413f827b081e3c3452a8a5104e21b0c52b86530b56208442d870b06ce3bc203bc63900ed0df64b8833b11c901de13f86f905363c34138808f006a103c52a80770d3e1a6c77c85d10ba61ad41d48541084a0d4405f804712d229440888a570ca61c7c5d58b9d17362e8c30285c880ef25a4528835d0d86295c32985ab104620843bb885b0e160d9c777816b1c4a01dc15442ed8c72005c4ff42a588b6119c353429d9d8e174a14dc4ad030215020f5c45b0849063e39286b90da20d3438c8533112d04a61bd86dd0e3903ce00b80f30c6e04263218a5281e7005c53e8639149d02f636f85f2811f0e84231842480df100c020840a806b0d742a7817b0a820d5c35784ad074e09fc71384250e5a02e406180bf011607a40ce401786ba00d47b080168097119c3454017806a005c1ae841706ae05fc0c6805500b6012a00bc03506ba0d5c0bf8417002e22941ae80f2802f00d420b854d06ba0d5c0bf808f00de14f41a68129002e015c02d80bd02120a9c21a88cf06a60e3472283bd03d614bc436418d9a9a0a82037c35d09121cb471386ad06a601bc02b8059017a063a037cd4d00de053e16986a6825300d41ae841706ae05fc079c3531a9a01bc15282d3086a1a92047c35d0a9a105c01a837f05360df4457806f9a9a39f40634035831a00d40478895114e2214038806f1c4a1dc43d78f5f1145023e047829d0251023e13f835d006a01c4037841b0a9a04a40c080f30d761c0c0a78437011e173c0158f1310c2219c431885f10ca04440c88c771cd503ce09483510a9a105c1ae803500de03cc21a814f1c4e1ab457c8af30e3a21a446882ed053e2bec38388bc829f053c09440f3825206042a68417083609fc1ae803510d200ac468808f055203a40798703029f121c3da40f380de03cc0a788d290d321a431b886a913b1b6c35b489b8676248244cc95b12d5224e2ab889301f6392a449c5570772048426347f3830209fc1ae855711a200ac04483c70fe6110a445c33b1239222619d892891070cec4934881894e00aa438c2290bed212e1bd86dd0e411fc60fc85d08f671b8419147b188ce1a8227dc6b50d6213ea3bac3bb1d951cd65c88a0a8da716c4369472f8d92193c38446d38da617ca38fcbb317421c1c5d7470f857635f2355c6f90d411886015861989521ada2fec0f9064d1696254813f1c890dfe1bf829a89630364699448b896222221a6c6b91ca10d2639685a485371c9438e86ad0e0500d601a818d8a9a02440c6829b06ca067c2a084ad05520b04147801b024d0a6e0c6841702f205d4048836505520a6c1608d53051e03a400d812718890a6e01080bd051d063604883650a9a105c0bd8e47033a150407e8eef031a005c093418d9d360aa201ac035031a15342a086b514ba0c04556418d806a04a42a685410d6a1abc24c8e5d031a0d241a6829b091516ae2d786530c410a6e2e8829b0e5a1ca431b8a8114c625ac5378a8314821b14088856105fe39ac3f58c3b0e6a1864384429b8a9a1c0c14d8d98869b17445c6434982520d241a6448b860228821a4c54d1cba150424c86b30d6a122c1a48a20891709c43928edd0e3a0d9c180863714c6290453d82ff1b5e16bc36686aa869b15342a086b506022e321a4c54d0a821ad4180418d806a04a42a685410d6a1acc24c8e5d141606341a6893b0692174446d43c98fe2212c76743498e5a0d221a6c6b50a9a0c0435787030536366446d4349948a29cc4b68a67151e1c7c284856102221b2c1b38369096a28dc3f583290fea04b426f418d94161ad43598499031a1c941a4418d84e21c7438c8367031a0d2618088da831b19ac1808a4514ce29f454282ff0d9a16b41a441298a9a150425686b50d661abc72e835d04fe3bbc381818d02521cb420d848b116a00ac1e488da825309fc13d84170b561c3c14f85ab083604a41a688e1079200ac31a88c4869b2ac4461802b07922322094c5ab0e1e0d9c20d872f0eea0f24094802b00b2016c2fe8635069a23523bac637143a1dd43d881110c6a25fa3d8ce65113d1dd631b8635156d1cbe53983670e3f25b45338f35151d1c3e1bd872308362e44245ca210792122c01545ab8e4a105c20d835d1156373c1b385ab00560f24387863714b62a0c537896b02223994531470f94ba2a3c539896d0222399453345ab80b202ec0c7c327071906362a6854104fe12b435a818d0836063c01583c9143d06362a685410d5e0d74381827f095a1ad43968a0b083618dc0c68a0707930f242e7418d825221c4015404b890a0eec2034035882e00d4025872d0e560a746f9818d155622642d58635082e37cc0c68aab12762a441978321147116ae49d8a8d065e0c8451b429d84fe060420b804b0e5a153420d829d116a122e31a88b8853b2344015848b0112222a0c7c89b0c6a2272025c29d00961c3c084854d1be624ec20b872f031a2aac38f829f110614f4449818f0b561ac44408a208b5705ac138840f0d6e16ac31a8a210b62291c70f87b1104232fc310418f84e225b452e816b0a9a04445228e1f0f661dd40c781cf09061692449c54d082e0634555871f0e5e224a440c5cf08662202449ca8f0c6a2a4a441c6ad06521aec44986371106227c465811111c1227e31a8aca9127) (ReplayFast.packedGroup 6 0x2bd655586a495e71bec35149e393c630545bd82971801278e4f1829305322dd24f1cb71052a2fea0bcc17913c52bc62528ed695c303145704aef85820b1c3164aed85820a1a574c1c102892b9e0608cfe95cb322416282f095c72aac6e24ae181720bc256fc39b00551efe3e087be95bb04d4004881084ef187413b4ad7864e0c8c0e3814495970b3c1184ac98672243419e898891c323842a24ac585a61a2a477c34711dd2b066938320817f153c2568179017e2afe4ac8544817f153c5288541084a05e405f417582ea150255ec3231573373c1934ab7864e2ace08086b6956317442da85b70616044e089802a955b0d8c70e4aab816e02e43454aa585a208c2384c7090d922a2254ec2d1046d28ee524836914752a5e51b865314690a6e14d8a0a8c331b8c30c4a8f925a2a5419d8a1094ef1b9435b4a6d941e269c19b892a94cf28ec4d38331125529760a08e4494af03f435b4a53866e24b2528c54f0a7d0d362a7834c949b07241904a4783e633b24f1c4ad0a8127764f1850b13c6146448f438987122774289890293c72964289891c93c327844f1850d121104a676781290dd50bb617685c8948b1acc2604a3f816e02d41c64a278dc217d2512c6cb0e2a1c22395c6d70e56393a511c18f140d288621a850f1549287e34c8cde943b1b7c35b8a1b8b763ca2487c3b91af123762de82230bf122f64a08aa30a2624da38ac7f909bd0d5e3f4878082f70d7c0bd87150dc6237435e849d117905ee46e871506be3d640bd890f06ad284e4688a0e917b05ec4eb471591ba05ec38a43578af60d5a38ac35f06aa1af424f8f59117a1c544eb49fd8a4238f24f8c6450c6e27c24fdca3313ef0cd449149f58e4a19ac76e86a31b7e1a824f9c2ad16d527be06c86950566337a4a0c5190a1625024f2c3311339230e36b88c293bf39a4386495f8daa257a03bc0770c6a18ec31b89e693af3abc19748bd8a9e05ec1af8e350a8a22f447048dd8a9e05ec62b88dc93a71b5c37949cb9372100a46ec35f11ba0cba23dc47b1a7126f602d8d60937337841f649b589363b024c0c0b90b0925fe31a863b139925f619e891a92f70ccc48a46cf8d9e16420a6c14d0b2521b6405885710d925be25386b68fdf1fbc25a8107061521b6365856110d925a62b0872e92cf2074308435786ae395c1aa48dd8036009446e49638786173a4afc5270de51bbe39486ee92b70eec21d495988ca10924a1c67109021a8249ac6e107ce17e234dc69b0c8e18e44ef469b952e18ec4e943bd877a1a6a487c5791c65237609388dc882f117c20b843a91c311942c248df940a146c287890e91bb0d7c06e8355037a066a46dc8db1852163c5f148db8b1616245ef48d997c2309c2c68c2c91ab01d4745432b86560cb419b898c8657245419588f091a7143c28d891e81bb066c0cf80dd03d123461768a3b065a24aa467ca31065a2482465c39b08492216442863b0c6a27da464c49d1ea91bb637686390c7618d44ec48a7914e18ec31a89f48b5716ac4f88647153d231631d86351379121e37082290b6217d2011c4870045230e29586f2917f0efc76548bd83960d5245dc5610a1e271245cc37b06a922d636a86f2915f1cec20348ab951619044e548a795aa19044f8488595ae19044f946ed8dda2a7432389ee8ddb18fc32089d682131c8c376407780ee190431e89e480ef2b1432289ee802f01dc00b8885021222961df85d280ef005c03b88a38e5214ac626489f85861a8a44bc6e10b7a1ada1e3c04301be024a046c557011a0f1c221432f9eb60d5a176c32f067624520c6c4070e76110a03bc2ed00ee005c24f854b0a82105c20d82ed112e22ec0c648978c76273a44ac5b70ba106360bf835d03192216442801685db005c1768885893e152c7ac88850a810bb617686390676246a449c6df0d6d22161dc8893090a131c3f9c043088506363f9818c873f1b841cf4845908a3b3a102c2eb055108061028201130521b638486af0b2121ae11487b28097218c02547778aa61dda434c4d916c5219e40e87d290cb158438445c993f20cd448640178b921ed400b48639a061aa2430cd070d51217e37083268f6b0eec2e94017802e1ed453e88238c8a272a410c33711fd1ed600b87b18c6e18ec4e347778912168239ac4890d411c7e17782e7018d0a6e14d8a108e17121435046ed8da21c62357c46f0c921a82356c35f1ec1172600b85c900450e9e1d3895e8d3f1c0472e469b9426191c4dc45c9802e121a2d5c6390c76276a243c63b0c72270221bc6d70de110d6285851515650ef631d863913690dfe3948c7481e7123c350403581e6008e4e5864714a5005e1ae8023002e0d3429a8356802f008c00b835d006a1bb450540178046005c03b835d006a0bb419cc339067623c2176c63913fd0a6e3298a088213042453e427f81c202520c7c33b124504a63628a6c81e718e431b8a4e806b0bac1504023802e0d740798035031e1c940948735004601de31c8a5480471c9409480230c720cbc51540238e4a04a401182eb13f20ccc4c440238e4a09fc15284250046009c14e403581e6005c03b80350536297413f82ed004e109422d87b08537005c13f80f300ee00d437c829b05da230c14e42ed8c7222fc14e40778e5217441d48887084a116c350403580ee2a3400b8077141600d417586ec806b)) (q (ReplayFast.packedGroup 6 0x306c5c08b4502c60a5c4834f7785a217bc5d28dfb1eee006c7bc4f778bde2e946fd8f7b1eee3a340128a959bba048c1864a3b94762a527bec369122933962f78dfb0a4212745b88e4d0a9615ec1e08e7502ea048263fc0cf19c926de13a8c7f142d255e53089710222283a4a9c4f90d6d23f637184fe91c7238c47e8957021e254a47ec10b021a26da471c90311c6044447e4f7b8bde2e946fd86ef1eee17220bac54f02e9160e3928582974b17bc168846b1ef60fb41d286310d161c947bd85ef05a211ac1f68029046e1a2c36e857f0e3910be2ad843a885310a45d2842f16bd10a6218842916b9278e4f1818712a93dee2f782d108d63df43928f7a9eff0d1c13c4d0d81a634346b24f7d8bde0b4423585831ef71a2c31881f71ef308dc7bbc1411c853dd60a981389ee711ac5ce85ef00520fb27b8c1a709a204e2799c4491e6515ce2b98dd48fc310a46b2861d08231f843eb84109acb10a46b24f6f857a09346a74f6d98b23d963a180649ec711646594e8985723a227b0c17f1e85347e3318d1e97f300441ea4b379ec22fe41308b369ec3095412b8b3e92a323c44ce81d112a126264c48201133d1cce57786690d45049e02380f9024d12d62d8866b0db21ccc2f941898936142c25a4187830e06227afc3bf11911c2e392870a8e671c9476583ef0d4105be114826c82db05b40b787329eb71bec3784f59969e172c5ac45498b0a15242a24f5599ba0f5a7a3c2a705ed3a2e36c85b91d153c5e25285469c731ac42e843c58aae0f1478b8e389c27009c2558e131c4b389429f4095854e037c04a4f3b8b1a06ac0ed4f3588d635ca796cc9b026d3cae0f7823f04313ca61758d989e43357c03247c58f961f1221cc4391a9516062c08dd49293180c4a44f138286009411b4f0f8ce61a8a71fc6fd0dee38fa77ccaa10d4138fe2478d631c7e1d7a770c4930d51323606c8c8c9d87148427f4ec19af23d3c351492f920e01e44974ebf87060512759ca5700553abe35e8323064e071c55b8ed902893a767098e959e5614fa745c6750be5026e021809a9cfb18640154aa188da2a8273dc41f1ec5160e36d85830e392a1636c86750be9290e4e48a8504e6290a38ac52907991c0e71e82511a290d2e35e854b0e05025e24d86cb069615842848714807b00f404b4af78b722bda73ac0fb01fa15022acc559098d2aee3318e00955f0c44734494d8d7e1ada286cabb129a14345574e698576086a691c5dd1a6d23762ee82bb1a450fa636f88dd07d200aa72bc4571ec930360d480d70eb12fce340868508da1c725c4cb8904ba095c1258bf297132e2411e824f18192e26601824317f106265b08b8903122e3a58bcb5916a22d6c22b81ef07262c5a71ec0311c79395612f8d209ca300c46884e4f85a61a1a598c15502c6059c5984e4b9d620a1a723c1c306a2379a68acd1505b138f6128805e9c6714a479d48cb88b6232a712c1c5030538860e481489c3b1e8c42a4c8d856632345c84e1183e20a4c73d479596ae2d245a58b510f2a2d4a706c1a712ee04ca647c073055a0a4c6474bbd855a0b7a46dc3111779236646d88d88333066400c806c9bff07d4164822e9adb03e46798142833703946b640dd81ba06ec0cd4ae981fe2ba26fdc46307420fb26f0c5db1dda1e3c40f860e8417177410583d69a6f38641eb8a79801a004c675497394f224b40e889728a070b1c69b85029bb334e42a285410b9e0e6c4ac4dc588b219826d7c41f1c2536ae07c81469af30b4411a4d65888e11d22fcc10d096d0fa62dd83e90bf10f2624d850b079212d269cc6b50a8215141d489589a5f1b6c2bc87189a4f047472649e18712278268fc5b90be934761b3820d0645216e74e881510b5342e61c82669a0f015c1aa80ff0055340e1578f4699ff06e40758cc499df06e40c14ced81b23592661c04d1a3d32fe2148f20996f0c546ec4c9188aa36ea3a4c0e700aa072c3a44c778592031a619c44f072e0f520fcc28b050e07e43154c2d835a04d2614c1b51b550a7e313829e984f16cc3164c158cca1a8a5fdc6650c592fa62a58f2c97cf03440314be38196383a5d9c7431a212ec626f81550b252ebe3588326975b13640304bab8e4a3b8a259c7ed09652ea63708328974f0d747104b8587262e125d1c46f080d2e861668eb11de12e762f78aa497370d841854b91856639d25c6c1af1c212dee18a8c90921f155c48741798a9e05e25bac35b06152dc62a58e5496d700a474a4b29857e342a105c25704152c9603a8ebe9643013c65b4b1f835237fa0ecc0cf03b12c760278f0e96370c447974b1985621d5c3d18ee0962f178468e8eea80c3054c0308c59106200440018dfa962b01c4706470d8b22399c3864b1386c21c0a588c0eb19e1077e33881de95430b1c74b486190c21a8254fcaa115aa18fc54f4aa18c6a18e4550485390a63b3a587c13f0a01294609f832687d70fac33680bc94270b9c33786a481b70b9c33486a4810f021c21f409781b6025a468c54f14a1172650988d10b912c361c5832296171744584c6b106492c1e2f686b6960b072c1c54a5194a215142bb81c5018d2c0e37085f88fe31fc41474b01808e049a57fc02b02ee0d524b7c6e312dd0b9615382a905ca0a3a536cac914d92bf64bd8afb931a2be619a88f092f70cf44bd42a595c20a9257bc6630c59) (ReplayFast.packedGroup 6 0x380c29a8b2301c6031c0d181bd0f9e1a0e1588b568a633e1c1eb420b8a3a14345b083ff16b20e4c0718449169e3d6401d825704162d441318ca7061a006c55285d51d960f5c4c588f70fa60cec4b3451d8a1a2d841ff8b5907262d9c3488531169d1436286851c8a63095c7c4451d879e141c23784028a1b038c02a844900a6010458d800d00260e5c5ae850d0d06119c29885dd07a22d441688d73018e2d240d181bf037a2d8c5ab858918922d543fd87650dd205743fe851c8a63038c02a844907b6132c26884cd16922d8c0dd806d15d23b7c5508c5304722d2c1688b5516ae06bc5a880d91de514360208b1b072e2d742838449079e2d9c5db85d916aa1ba47c683db099613442668b4916c606ec710806d028a14c44e982630202130c2fb850c9f1b1a442ec80e30fa620746f48239194d2c6e58d8b670bb239dc34887d3103a37a466dc257169d2c6e07184490d060f5c1ea85dd09a213345a88b4916c60b440dd846d1dbd1a0e071805508921f443e98cdd18b232643f186830ff62d547c68f8e8ff7038c02a82c715423a6c0638d7316c62d5c0dc8b491d0a0c4c614468399ba1f8c3e98c990fa220043fd80e3089203142368b63099a16247c78b550dd214740ae8ca716922d3c11c826316a2177458d81ef19b6085c5ab830f01561a0c3828bea9f1f036434c84769f1b16245b181bf018e0aac16682d116a62d440f985dd048e085a7c5cb6107fe2d6229ac5d500e22d2c03a8b5d00e62d4c5758bb70bba2d9c5a882cd08ce189c3458f3d1276319c39285351c4d3e262ec8f591cee3e1e433860e9f0b098403247d9872e21343ec8cdd1ced3e0e0aa8caa9f030e5c1ca8b5b07e62d62675c0510eb233ac3ee801308293c460398f109efb091c5b24f7b84863dec3cf8b909ef7178422b8cdd19d20f5c0098eea9eef036415e82451cad232e21988ca9edf03540d58c5e9daf11243a48b5e9d8714ec5ae4ced813a176c12387850f1e1f04428861d19da2d7271acb5f1be30fdc5ad4ce78d26176c12382af00a207b40058013000a07cc5a982cb05120a3c148835105ba2d2c3cf8cdd0e8239dc0318b5b1646339c5b18459036208ea673c05b059611a40e587491d0e2d7c071844d13de06945a648518d26176c12382af19ce196422c870516c6072c6f881f316a60b2c428821b061e0e326f8c6930bb6091c1578851042d317e34985db048e0abc11d807300e2002c5a98b4b18be085c1a882cb05221e3c14587c10c2e196a11dc23b169d34fe2ed83071edd33b612381a3015a04242378ced1d1e14f65a681a5035614f2676c46300b61a4c2ed8247055e3a1c5a987850f1e32a43e0873d0cb6185c047843316b2380c1fb8b2282131a4c2ed80ad03460abc5af8bb716b6016c23183a116f62d5c0848e8716a61e143c787e90f8233b432d84270c2e10925bdc1b7035e14f660d8b62832720143f3410996be2edc5ad82d50d26176c05681a3055e2bac0848b4b035a06c45a48b6309ea14dc2988dfb02920c3c740821b0b721e3c69c87e9084e33b2084c5db0c9202b4106853b0a7a2d8c0da81ab16922d3407f81091d3e2d4c3c2878f0fd21f0423b85630cbd042607181931c6a3224136830b021229b233ccb5f0baa0abc183805d05aa2bac6a78449089a112c5ad8b6716c6016c2f58b4d01de314c5ab8f15169207245bd43078002002c18345eb8baa06fc234805b0bde2d445b282af048e19e470480c716be038c5918d270bd62d72693c075088e353a5bdc3e70bca24440a281011d0119fe5bd8b488cf32d942f78b51048e0abc2ea82cd0cfe19e45a9807303e61e14675878f0fd206fc23483e70b0a161c2cd8b5f0d32111c23c8b5d084e023a672c1b3169213d45744cd39a422c8a2f5c5e50bd62bac29b86b6983714ec5a54911922237925f7cb491d2634fa5f6c7050b092eee5db8b64977309445a74bb7976e09745c84bb78bb20acc34a80d908921e7c3cd87a519ba1f0c3f48e7707b637c432f8ced08ee0e441cb85610c2e109c5ae895916c52e965aa82b30d2a08e406c8b65166a2dbe3e987451cee001c0314b358f460b7a598c24b16c92a5632f8beb100220a237ec6910d262d7c5aa82c5106d06861a7836518d102161b2808503411a9e39280c703be375422f86a6874b0bbc1d1c6a901ce09ba1a5c5ef05a211ac1a583a307da37ec1d243a38dde0e8a1d2c029074a08dc31883830d150e8e25285ef0696072c1d1846b05a20e0c34581c30df9246e48d89ff0676295237ec5471cba188c37e8af09263191c49843a38696072c0e383a30db62a5424e8ec2952b3a34012801b152a17224e8c2eb1b091bde537851514b50e8e1a5838718ae17221a5c5ef08d62e946fd86ef06961bdc37d8b3102820e8c27c8c831d1913ae51983691481138e27584e30d6d26fe4dd89bf06d22742277c4ef09e6320a598c5ef1bf6390c18485c8964f23fc323891a91b309bc11a434b85a217bc5d28dfb08d6160c3458623034602d47bb86bd1b7a148424e8ce51dae3d446938b710a960d2c2bd8541046a0fcc1f78d4b06c206e40e082390b4223645938b3112e63df448c4b27964e248459a891506262edc2c48bba966b2fbc5b78b3517da2f5c5dc844b056e334a593cb27166a05645dc4b2782d22c9a46cc8d9183624845988f7982d22cca60dcbe1180e)))) (q (q (q (ReplayFast.packedGroup 6 0x176c5ad8d9b16cd3dae1a381729cdb06cc02783171ca21f3c6718ce9001e0872728c009001639b250bc21d0ec2285a258c6950961382e0d381a91a532d24219c31916ad082603985ef16b6014c5b280c9017202d405b82091646039c071875316be2d345aa84490d320ab4149825319be0b740d587a516c61fa47c98f3316c108260f885ef16b62d942ea80c9017200c412c80631c1e1cf439f874516ba1e4469487830f462d5415682931cf2082416e86171eb21a641cd8b5f08661092694c0ed16be34a4224844d16b617bc5b34d2981d22d340768b5f019202d43ad87cb006217540398aeb1a522d6c705882d0996004472880ab056e0ae45ab8b670bce17b47398b4902a613640998b63061e3652739c3191566052a728c04d196620445a481a503522d2c5ab83191ce534a60748b4d01da2d7c01887fb0baa1cf43a28747195220743f48d2916a217bc5b38b6504b21a443078f6b1eb235061f88b609a5307c415a823f042d24460728b23006203b45af80c9016a2bac05784470892112c2268b5d16b62d8c5b384f51bf624442f7830f04aa34a45a844e381ca2c8c01880e9169a03b45af80c9016e069c0a98fc316a2138c22384491f8a2d745ad8231046e37ec11c830f0996017c64d8f7489c703240728b2301d22d347e18b5102a6069c0188073017202dc5758d4116b6138c118823704720c3c02f8cb30e7a0adc3ad8b5702720c6c26589b89a8303a45a680e51646054c0d38073009a03b45af80c9017202d403084d91ca2132c5b1873d0e8e1d0440887e91f3a0ae45ab8b671b661c5c3468d410b09138e06480e5164603b45af80e9169a3f0c5a881f70052054c0d3804d01722bac1f684e3099613bc5b08e5116c6163c39e87410eb61ffc7ce81390ad22d5c1878705147d3f1657584470892112c5ae8b5b16c613bc6fd4fc3834e0ad46be4d9182a6050c5a44cfb855a0a4c6c88cfa9f832d9c7d9c5d916c9312626584d918913b960da81b103562d245a58df5169935861678aeb004a358435b86190dbe08da6b0c0f1004a04b40e184cb059e016435885e7046208dc11c830f1ac204dc3b28c590faa1d0c7d98b5b0b4a314c772862318662d727d9c1c308d6031c7d980c919a535865a4815d02aa05645b08b4d1646376c0718d610a093efe3e5875b1f7e0c3c18c8b4902b204e27dfcc3f18722d6c2ea83da91f72d8437981690dd223ea47ccb650d320b5423781cf01de01ac1fc8b610b1e059c12e88f89f7b13d45b14d25889634927ddc0c916be3a3c07383f5169a2c8c5b08b6502ca39520c9c47f032611345af41938566161c23f8b5f0d2a11dc0c9865a9f73072c38b86270a913ede1a8853903960b2c49d8c4305220e1402d81cb08d23a1c0648aeb061e0c6c18c86b7169218a42f4862516ba3ae44dc8b6700ea114c7d982390996139c1598b231d2634840668745169a1e8c747869505b93ed66be8b509f6703945aa8faf1f6309745b24faf81c62d340738b5f01ca2d5403583f916ca2d8434c81570b1e23e647c88f51f5b1cb43544fab8c2e0a3a7d4c011002604d43b082169f4f1f443e98c59193204d4007821695bb1f8c3ef8cc115b937f676f8dfc8ea701543a94f83861e0c647c18b489f4b1c14187834306f60dc45ab4fa386863e860c281829f3f06a415888109abf09841eb8d5f1a413e7603982b70f9d17ae05080ad0892111c225844d16b62d745b18b671bf62a842f58b549aaf0abc15a8b551aae2d4a7cdc4610e2e165c2c24f9984c22d927cbce3d169d3e460b48f909f2b0f5c73b85d50bba2d9c5a8826313162a926edc05501c60ffc0df8b5907f210045ad8b5f072611245b2820b0a3a2d5423680c705560b341688b5316a207cc2ee82471bb53e4e0d181a7034a2d245a584e901fe05127c8cd0516c13e3618c8b509f0f07240a24f3187ae3b7e2ee8b649daf0964716c0311c1d30360fa82a316be11240298b65041630345a64c4982962d22606c1f5054603946a28b5f05862d4c039805903361a3415386fb06ba31544a18b630716331c5ab87e9056e30325fcc44d16cd2c6e5a789851317006c653496796a62d3c5aa82a30526259a4c2c1f703ea2d4c0728b5505460a4c1f98b650b9e3d644b3c2531309172e5a4804f16a60b3c2e58ca70192038c0728b4d16aa069c1278c8e90d3314c43447fd81ca329a29ac24f0a69172e22a8ed716c514d629a8b5102ba1ff42e582ab015e0ab415882b316a62d5c5b381f518660f6c5ae85d50c4e119c11b8ac506f624ea3fec0590fa21f5462c87471ee204dc09c8b4d000602740d981b500be2d5c5b18b23059e038c3a48c5316ca14745af45cb8a6a2d440ae85cb1646034471e873d0eb604dc09c8011015a0f522e5c15d0b96112406c83d5001a03345a6850d16c9172e02c815d16be172c056845708aa04e45b38b630ec60b4476b87a31c122d5c5a688550c82360a2e5cdbb07fa2d6229ac15d055e0c540f78bcf1e621e2c3c78c590faa2fe409b403b8726112428e820b0b962d5406c86990a6217745a882d100760f5429a846716ba35947168cbe8a6b038c02a8d73018e2d240df88688077172c01d83930f9a1f1c65f8b5d0faa1d1c3e9881d0ff62c8c28e820b08ce2d5434c85350c1d1fee06980628a6b17645b385dd16a20b4402c87d50e8e3374224805301b2) (ReplayFast.packedGroup 6 0x2d3c30a8b5901c62d6c036815d16ca00ec5af819b16ae01540f38b4903760524186895f0b91079e189820a80db1854016806d044a038c5ad815d16ca2d3c01d8b5f04c62d5402a8b59072608cc5a481bb03cd08ce0168b4f16b2038c5ad8b6500aa057401d8b5f03362d5c187820b033310045b0406d96ca038c5ad815d0a3a2d84016819b16ae1ba4036819916921344189899112be263a036cb6502ba14745b086e901c62d6c2868b5f07fa2d64016819b16ae01541878b4f1eb2082c5a4806d063e006c37989ad1d962a944d785d916cd082e0d984d11f8a14d43b28b550faa0b0c6488e0916c5038e071815d99b62d92071c02d15d605740dd80e316aa098c161855481c7038c5b2802d02ba08cc5b3861503362d5c16a869304ea09cc105427596ca2d9c34982b105aa2d64222846908ba118c5b18b5f0d4a2d7421e8429036e01d446084b084e700b45a7819b16ae0ac40dd80e300aa031c63b822516a637d414981f116960b6c3c9827484670b4479a420b82ba00b45b2851d033201b45b0831f00360fdc37486f3173a2d7c3528b670d2226c20aec02d03362d5c5b28b4904162d8c6ed846916c2057418987be82bb00b402a80e3037e031c1688b671a8a2d541558ddb16c2066c5ab87a90f3e1e9c3ad87b7037e06cc189815d06e62e4409c870516be132c2cd8584841700b40cd8b57169206cc1058b67057e1c1c11982d90f4e0c4c3db837284672d2410587950baa00b40cd8b5716ce1c1c2ae81b30a3a2d8426785c10466200c3564233805a3ae45a9820b16ce11640cd8b570e0e2d94402823308ba118c5af8b5d0d223a22119c8050f7a00b475c8b5300e6082c5b3845903362d5c38382bf0366013c5b280e3163635141198b55061e1a4c696865d04e627bc1d7420b805a082c3b187ad05b22c6c5ce42d9805a066c5ab8b6504c62d5418982d916c21efe0ae8d128f2b00b40cd8b57169206cc5b28b67057e1c1c22c879504c62d54189869306e61efc32f479596ce1164016819b16ae1c1c15f855d169206cc5b2851d16c2133c2e0879508ba2d7c3488a948f2b1164016819b16ae1c1c15f8b6501c635145aa86930cbe20a440086ad97d60eba2e0c02d0336030458d8231045e17c43908e431355082e016819b16ae038c02a82d108d6031c0dc8e8506261702016c6ad16c200b40cfc3f916b500b63568b611bb62d8c1ff8b59033e00b411c8b5116ca038c02a85dd072611541eb87d319ba32643f1878516a60b343ca8b49037635cc588846716be2d741058b5501b21a646b2479596a200b411c8b650bba1ab45b083ff16b20e4c6ed8b6308aa0f5c3e98c990fa2316418a8219001e30a2356c19f005a08e45a88b6501c6015430a8b590d5a2d7c230881f16b60e4c3ca8b531da20b345ab8e091ae62d8c5a48455062e23723cacb5116ca207c5ad85dd033e1ab45af861516b200b411c80e300aa1e5406087850f1e1f547a084cd1a922d8a433c3171ab21e3c3ea84d11e81207e35683ae8f2b2d440f982b504e211845888e091ae61e52356c19f005a08e45a88b6501c601542868b5b08d62f3c5a982b503e61ab40638d73037e1e560de81b916922d8c5ab8b4b0f2a133c18b8a1719aa185c2ea87050d151ab60cf802d04722d445b282d3058e2d5c5aa80d90d320c4477b8c5d1ab1067e0cf861587fe2d845b283fd07e62d7c2868b5a833f2d945a88b67005a08e40cf8b5916ca2d442ed802d0472038c348869316be2d545a78f591dda1e3c3ea881f0c262d846ed8b6307ee11645ad83931f29184e3748610805b2d445b280e3005a2d9c6538b4f008209047ac8de10d222c5c1d7c3f716bd067e5a78f591bc100b65a88b65033e2d540168b5b179e0fcc7ac85d312cd00b65b282470a3a2d842868b5f07fa2d641c985dd055e038c653802d169e3d640f783ae8a3b2d942008b5f07f22d3c01d8b5a833f2d940cf840116be0fe41058b5a833f2d440cf830f16c201545b28aa116c60b1c07182f918e61a741488b5f04162d6c2358bcf1d361d4c6b98b5316ae06e45a481f31696133c4db419f96c201545b28aa116c60b1c07181991692133c17c8c730d3a0a445af820b16b611ac5e78e9b0ea62d4c5ab81b903e60c5c4db8b4a8337067c0718ca7059e06f407180550472098c5a78b5516ca066c0638b5b0a3a11845af803b807614347c5451d80aa2d9c28e85d90d262d7c704840108b62d8c5b08b5d0dd2133461988670c25067e16781bd00aa01045a78b59033e08e41318b5516ca066c5ad839300762d7c0f3cb1116ce1a4c7c4419f96ca0b3c00d822f06322d2418782310baa015407181bd018e11140208b59169e066c12b8b5b00760e4c5af83d71c121f442008b6318b22d840da8fc48337015407181bd059e031c22e8b5f08d62d9c348846916c611140cd8b5504ba03647e186e90b1211dc3f1881b0c2a0fcc7ac419b80aa038c0de82cf018e11ac22e826303361a8471786f90e5a1c940f38cc9033e0d44356465187ea2d7a16cc1b305620fe459180d11afa056412d8b51199a1ef43d1837306de0b6416f870506860a443468c4316a601cc66784450ca22d9c16885ef0d113f16268815d02712f3e23580e300aa3b441668b57018e35cc15d81bf03722d245b183171d0a17043b18c99179e2d3a2e0c5c11f870fe45b04d9b8bba)) (q (ReplayFast.packedGroup 6 0x2d400d8ca716922c8c3ca8b231692054c3d7850316c11e560ac860f969a06f45ab81bf16c606e45a5815d0182263c118822f09fa17541878b671956116415f87630c1e20140688794931f2d340de8b5703722d2c0ae81f516a60d641a389928f5f2c8c0ae80cf02a6263c5b384fd169e00c402f873d0eb61ebc0d181c300423a1409a498f9646207c3f2815302ba08d406781a3131e017c0048eb4931f21a4026815d0346033c11a8d7b19622d2c15f81c316ad0dc65918b611182133c5b188ef16c9079e26581e716c213445ad83f71ee62d7c1b88b6683cf0fe45ad84d916c6072c5ab81e7169d25d605a80c11df923de12e8b548ae30bd45aa44fd818208c45b28b9d16b608bc18785d5034613f42b88b2311de2d8c22a88f3169213644ba48f388aa06ec5a680cf168634845ac874307f61df42588b5e91df07240e581bf16921e045a6457196ca0ffc7658f5911ed13f65ce8b5b018208c45b28b61045e0c3c2ea80b509fa15c45b181c9037e2d245a6878109a23dc4653876500821f547a08b588ae32e745ad80c1045e1154266898f11e605045a444fd96c2071c0e58b4909fa2d8c26788f28a072c8c0d18b4f00623e642818b57037a071c0e181cb169a2d247428b63019e133c02f8c9b0269140e5918f9903ea2d4c1b38503169a06e45a5835911dd140e0fa8b53056e0d9c5918f9900e62d3c018804d0346033c02f8cb10e8a1e8c79f8b550a062d8c5b281c90f022d22281c58b11ea11545ad85ef1ee60d2c2b88502931f133c0d180c1046208bc5ce85d5061e2d6c4bac1390eca1f5432e48dd8376059c5a648c196c23a4c0b281bb169921a60b18b4d037620960ac8b48903f115c226865116b51e565948b548cbb13641ed4615847219740de86151699197611c81a316ae0afc32e803b04c62d345b28b5502aa1a4c06a831305be1e7c3cd8cc10f6e32ac1b98b4b0e0e1e52401c73d0eb6169a32ecb2302b22c8c5ab87af169a19743f2c031169d19760dc8e8504723db42d346158386072c5a58b6300e2185459180bb0cba2d3a30ac45904c62d945aa82b30d26035459a8974817702ec5b24235861e02d4060822f1bfe08d45a98b4f00e60ae43df865d0c2a2c8a3dfc31316ad033658e80cd00e600345a983dd0baa3ae23d7cb650f032c8c1308b5706261e045b38b23019e068c5a780311af6017c5a5873d0e7e07143ad87c716c63dd409984cb09b2133c0088b5b16c217bc1f88dfb07ea2d645ae8cbf16bd1e9e69a8b4a8f2b07145b147819646033c3c08b4b038a02ec1308b5706262d5c5b18707019e068c66687bd06e51e065ab80bb0f022d6c22b860e8f0303d45ab80bb0c1e11343c08b5e8f271a4c16f478183462c8c3b8830f1d6e1dce1f78b588ee32d5c18989148c1f03d403881a306262c8205dc0c3016a030405d8b23013e0ae415f8b5316ae07d476881c70386072c5a68b4916963a145b18153169e00c412c805f1af61cf43a2830f0eb6207411b88311e3a17542678b5b16c20fc47ac860f07ea1a445af46e987e22d62356c05b018e3a1c16782c516a62d445aa807303e6366c0688ced1de5158e15e824d088a11a422e84630cbe2d8c5af8b5d01a6349c2b184768d2f176479083da8cbb06f40e58b4d1ec62d8a30ac223131500860fa8b53169e008430a85ef041221a45ad461583ea2d4c5a784cb005200842e58b5b09b213445b18b6108da314c38b81cb09c63a9c7cd80ee8baf07d45a98b4f099600a401082b916ce171c6298b6309b22d6c2f785cb88d60fb22e3c2b916ce0ab45aa820909c5170676b8b4e8b37166c5ab85c116a602bc04f82ab01da351441b846108b62d6c5b38b5d0bb20e5c26d8b230b8e37fc11c8e2d169d171e18c8b4902b2357a2cdc2b1057e166a2e0c2ad0572166e5aa8b6701da11846a245358bb20afc73b800d072e1cdc5bd8b5c8a3b11945b1450d81ca098c1618231194e2d940208ecb00823d645a78b4900762d34131815504ae23da26dc26307fa03b41618b65131608c45a78f591d96095c4cf44d581d235ca215c44900621fec3a387e90e8a2074069842b16ce1a442ec84750c86183a215c44900621fec3a387e901a6119c5ae8697085611d2258c0d302c63cea1b8c44d01ae163c1b887810fd211dc21ec69116c90dc606b858f1a310b6e5ac83931f1109d6131827397762d5207bc1e716ae3f042ea827316a204b407b8b5504c62a9475c801b0b9503de224827500762d3402a80f70fca314c16ccb6316ca16347c742758baa09cc5a8803b169a035c0d3805301ca2d546478b5300d63ae2139cedf03de086407b878a83cf10045af806d04ae2d92036c05300762d340d381550892035c0368b5106260d9c1e780f70fa2079c3b18cc10f7a1eb43bd8f9d06820cfc0ed81d716a616340fa82c9032205ac03880b105620afc5aa8b6704c62a942f68ef10baa3bec119cb5d04170e5c1eb419183221dc461d87af1c3e0dbc1b882bf1e09079e01d8b4d034e014c09c813309b200247428b630162071415882bf16aa2d9c0728d7081ef00ec5a680d7089205540d38c590efa04e40998cab03ae136c26a801101ee06443b9882516ca175c2e380e38d2e14c2036c31303de08f415d82150f1633a462c87cf001204ca01dcb6501c62d6c0ae8b4f00762d7c036819883370c4c5a4406d805a) (ReplayFast.packedGroup 6 0x79e05d8b5f0346035c2c7815712ee079a05dc02116a22d9412580ba83cf055c0108b511ee20f4410140bb83ce2d9405d8b2300422d4427e8b49038e2d5c1d88aae89fb02ec59181e716ca00845a88315169e07bc1d8821883cf1e3c3ea8b6501762c8c0108b5108020fdc1fe8b6116b62d642ee8f41099a13440f38b62876317746f841e783922d2205dcb6500422d4412680bb019e2d340dd81b9037a2d245a58b57062e21a40f38cfd18b200147b240bb817600845a8824d03460ec45ad85dd1a6e0aec5ab84ef0a060f421d8c869076113be0de81c7169a054c5a443b187622d7403a802116a209340ad8b630176125c5b084ef1a1e1ba2277c07500422d4439e87410eb630d45ab81c703862d246d88b4a892f00845a8824d02b62d8c690873d0e821d6c61a8b57038e070c5a48b4b099e3a1461643b180422d4412680bb03460fd41f788c116b23484019873f0e8a1f1c40e843516ce08d415a82af16a62d5431383b11bed08d6460802116a201440d18cb100e22d2c0e081c3046910d612682bd1a7d0ec61f385d507de2d641fa8b61011e109c24187751eb2184421a83b089173ac414740bb80422d44126848b16ce02840ad8b6308aa2d6c05d873d1a420fd4460415b80422d440d181c9039606fc5a4815b16ad122e05080af00422d440d18459103e2d8c0e481cb046b2fbc5ab4203862e2d5a05dcca90ece1d6c057802116a202ec2ea8785042e086c5a981ed001e080c5a4831716ae06f40e58b4d16c620c426783f516c1080e0d180c1038207245a58b6308a22d743138199851e03361a1817281771d6c3c880a100422d440d180cd16ae02ec5b181c9037e2d240adcf49169903360de81c70386072c5a68b491d0a2d8c4188451099637ec5ae40bb814202bc0108b510346030c2ae845116ba0e846fd83f517de07045a58ea11e4e185c5a981f31efd008601080bb169a00ec0dd8825164502ee01080cd034602ec591826302aa2d945aa8b4901aa071c0e081c916ae2d2c5b1807102b62d7c225858d0d322c6445b8fad1151056e01080bb1646059c0cc40bb82c6008606681a3046a1d6c1018b5504c62d94591802111de01340ad8b5716c61d0c3a0877d09162d3406781db0f0212c42c3858b16922d7c5b081c1169601c424b869d16ce02ec22c87ce892f030c05a849707ea0fec2138b5b16b23d645c2448b8376066c0f3420384060dc606a80d101c72d3401d8b22804308d43ad80e3019a068c0e381c307a22d247428b5b0c2a04d45b380211d19080e11a87c30eb6038c066815d034603041b8879f0f421d0440d877d02b62c8c01d8b4d16ca2d3c0ed84ef16b6122c148829316a607d461c8c3f051217545b3861704061854159865b169211640e48b6289df00ec5a683d116ae13bc5b1858b0b1a2d842008b5e89df07240e28b491d0a169a245c0cd16ca00ec16a82350f86038c0ae8aeb091617542f7820316ce18545a481c703922d5c5b1870708b20acc32f448b8186030411b8c3900520a8c1f683f707f20fcc2778e410916240a1b8c37105aa09bc0664371846a1d6c071815d018200ec5a68b65169e07f45b3837116a607d461f8b5b00a60f445ab8d8305220a243138b5d00ea113c7cf43d18346071c0e181cb16923a1478d8b62846b038c066815d0e7a1e6c40b815b164600ec1318b4d16aa2d3c11a8c3916a60dc615682931b0108d60ae80cd16ca098c5aa803b169a03540fe8b670182175411185ef0bda2d6c101885505c22ef45ab829116a6071c0e582891df62d245b1861716ba13646aa42038d322d7c20083fd16c23d6430941fd85661e4a0adc15d1bae2d3a071c0e316460c3c0ae8b4f0062019439e875b02da2d5c07180cd169e056c5aa8b6511de2d8c591803104520884187815d0186030457587b70f961d6c0f38b4d019e1e047918b490e86070418f81410efa1eac5a589b90962344c1a08d8b16b62d7c5b08b5308aa14d47788b6707f623cc7a5869d1eb225220f3c1bb03722d246558b4a82b7038c5918031061e05740d180d100be1cf43db875b02da056c5ab416d837a071c0e18b4d0f4e2d220adc0d105621c0c1b78291052605b2071c0cd04520c3c0ae826301c6056c5a4416d96a60d0c621415b96ca068c0ad84cb02721d8c3d683411a262d8449285ff12460ffc2e9415b96aa03dc5a581c516c6247c26c84cf1f862d6a07bcb4f19561d8c3d68d1316c20fe420083ff16b62d7c5ac8f59072603dc29840e3819a0c34114830f00762d341318b5501aa2d3c0ae81a301862bac0e381c1063e05045ab8b4b032e21d4486891f11ca26e443b892505622d6c1e983d1197a2c7c0fe820302d903360ae80b5018203340dd8b4d02b62c8c653801b046223c42ea80b5194e01045ac816716c210041fc8b5f16b62d9422483931eb2038a0adc0cd03762d340b1815d11e103360ae8b4909fa2d9c066823502b503360f38b5b131e03320f3cb6512ea0c3c01d8b4d09fa2d9c5a4815d03462c6c2868b5501aa0acc349815503ce04e416f87a30ec503364ba830f00762d3427e8b671692068c22b83710a1a2d5406a82b303ce03321b8c0b51315056e5a4815d03462c8c434860f019e1ebc5b0837102b6140e62c87431a4113f65a4815d0a0613f44c7899182b22c8a4c7cb4900761e560aa8b4c8a631a6422485308a07))) (q (q (ReplayFast.packedGroup 6 0x2d2c7b4876b19ba3cc200ac2bd16ce119c5ae846b16b60e5c2368b63003e1c3c5af82b516a60aec5ab80af015602a405282ab01e20094382867b051e0d0c1a88b4f169607bc7b4876b0ede005440380310ace2c8c2c681e68e1f0af45b3800f08c2355a381c7130c4a1ada315c7190d6218aa30ac4670c463a82214c16916c11046226846f16ba10a411a861d072a10422b1c5db057a093410b878f0fd21f042b14613809e01447c68b488c1f113422b8b5f106e2d6a281cb4d01922d540a981a7061e003c12d8ccd0f7a3e94033833f8a0604ca033c153034e03c40018e851f423402008c2d1006208e4069800f16ca0cfc0318d450e7a1d0c07482ef05d21edc3e5875b0ffe1df45a6816300ce2d240d386110022183c271868916a6310c7d28c3880cf2d340b180d3001e2bac3098b57035212c403381db16c62d842c384e90b0a1c143888615061e3e941b98c430dd30adc5a9461585a2373401281011dea08da309c2d1001e2bac18c8d95147e2d8c3828713089606ac2c68569099639cc0fb85e7046d18465a6800f034e169c0998b57061e0e1429aca3f16ea318c2e440f583661d0402780d31f3a2d4c39e87cb025a003c0048011000603d440882bb05622d445aa85351646183c75c8c3904722d3c5b2833f061e35140c880e916990cfe235842b16b506463a187ab0efa1cf43db81b302a637bc258834103220cfa307c5d50bde20b45ad453583ea1432298c1b3009e034c0a987e509fa1cf43a087cb0eb63dd409984cb001200442798b671ee62d6c224882d1f3a175475c8b5289fb034c68844f3889a0afc3e744ef848a2f9a24bcb5b1f662d6c1c9844907ae33743f1843d198d11e65ac8b5b0726112402980d3001e119423c8b67092e2d345d1805501ca1d4c6a28d53058a2d445a98b570bc206a47aa8f9c892f2d6c22480d3001e00ec0748b231a8a2d442f082bd040511e6232846f001e0b1c3a9840688e71f545ac858f01a610d45ad805308923ccc1c98dbb0d1a1a541eb84cd16ce17545b18f3d1b662d4c5ab807303523e7c3bc8d50886b163c13b8b6308960f467c78b6484ef0e842c780d315d62d9434c8f8f08f211342138b67110e14dc13b8de50b9509de57584f30d6d08d6069846f16ba10a42238472842711ac007820f858e1d4a0e0c0d316a22d6c0f78eeb0f1e1fa401d8b4d087a3cca0ddc2c719e106e606781651a21068e3c78ca90faa1cf41eb800700c9067e13185f682db2d942158b4e82b70ae413b40bb80e60a4c66f402d889a00b2010c00f05560acc010402d834e013c069858f0d222b7423b40218ea62d52007c0bb16be034c0108b51001e112c5b1802d16460ec40ad40e39a1e2d62016c1b916b63f0c0108b5101762d7c007844b16c6072c5ab81c916920c5c0df8b4d038a3a14069858f02ae3832007c0bb16be034c0d1802d169a003c5ab81c70386072c5a48e8516c616340aa80e316c2133c09a87650fd2331c31f847281c7038c59181b9033d003e05d8b5f01a605b40718b23037600b45a681b916b600845a8805103460aec058877d001e2d240e48b630b1a076c1fc88dd16c1003e0108b5100a202ec5af80d30376068c15d87cf19d206e45ad8317043a003c1fc8b21037b055c5b041bb81762d7c06981b916b600845a88071014a2d2c0e081c3038a2d245ab8b631cda133c7e140e3805a2d3405d8b5f01a600845a880e300e200040048b4b0382070c5a48b5702a63d146f640e381762d7c069816d00422d440d18b65049a353c15d8b57038e070c2778b491696035e690873d0eb636c2016c0bb16be034c0108b51034600b40dd81bd16462d243878b5681a7034c06b80e283cf00ec5a6416d8baa06e45ad80bb16be00845a880c3018205b4591803b169a0fcc1fc8b6516b22d842ed858f16ce079c0dc8b5b00422d4402881a3041e37ec2658213016220042bd856516c5084e0dc8b5b074200845a882bb056a2d5c5a981c303963c9a107c0bb16be2d74214839508e61f8c3e48cbf169d05b611a802116a20aec109820f16ae13bc281816c846b17540108b5107a22d844608b65049a125c000823487a306e45ad802116a2068c06180c107e22d945ac824d086a00cc5b38cc303cf01cc03a807116a62d745a58dfb1e7a189c0e185830d1506e605d8b5f00422d4422481b91692071c0dd8b57169a0aec06b81e716463b7c39883b1849a2d92101c2490e61079e05d8b5f089206e45a481c1169601c40d1802116a201440dd8b4d01ae071c5ab82bb016220043e78cdd03922d8c06180c11a4a1a3414f8b61099a2fac1ed8ea50e0a17543448b66837302ec5af844900422d4402881a303ce2d840dc8b4d01ae080c26c8b63039607145ab8b4b1d0a0aec18b80710f9e2c8466e815316460a7e1ff8b651b422d62101c0bb16be06e45a680d70892080c5ab81c316960a7c0aa8b14853f0ec405d8b5f03722d341018b5703962d8c2c6844901ae018459181e716c200845a881a301860af415a8b6716a60ffc1ed8b590fa2337440087e30ad211cc23b870508521a3414f43b180423b7c5a8420381762d7c0dc8b4d0892035c0108b5105763b7c73641b981762d7c224802116a200b40dc81bf037a2c8c5a58b6316ae034c26c883e83cf02ec5af844900422d4426881e7169a00b40dc81bd16462d2c5ab80d3107d) (ReplayFast.packedGroup 6 0x29449d845716a60d1c2f887570f7a362a2aac555169917c649d8b530032007c00780c901a6031c6538b5f08b62c8c5ae8f990c3a26521e9c0ff0202007c00783d30192034c063854796be116c22f854687a7009411882b716b6014c07f8b4b01aa0c645ab81af02022bac18f86b7061e01c400a85f116ce0f4c5af84490eae1ef40d78015004a362c1b78b530686189469843d381fe2d2c06a830f06322d5c15b8b5b004a08c42f88b670472014c0d7813f00e2005400f800f162211845a680c701ce2c8c0b18925123e0f4c64545f18472014c0d78071002a007c012800f08ae1d5c3de87a304ea2d7c2f880c71d1e03b45a68b551b0238141488d8b06860a1c5a945f196be06bc00a845f19422d8a13ac457047209d45918fb30e6d0ade07f80d502022bac18f86b7027e009c2f48dfb07da11a42a340d582020094575823701aa2d6c07bc5e90be21ada06acaeb0202009411b80a916ce175411780ff169600541e780f701aa2c8c34182b703622d8c232845f16ba2d7c3108ba48d07115c078802501a62d7c22d845f16ba2d8c5b2839707ae1f643e68b530ed21f5c7b48413882a0d0c7d542b795d602a406a8b2316ce115c11c85d500e21cda06acb6708ae014c1e7823900e200ec0cf8b4d16aa2d940d280d50eae079e3d181fc81ef2bac0808025046e02a45b3822f003e003c06380f7164609d40738b5e81ef007c00780c701922bac0808025046e02a45b38457045e08e42ea80ff169601c400a8737003e003c06381b1034a2d8c5a68e8f1d2e2e9200ac02515d60aac00a841316ce03dc11b81e71692040405441e78556007c00781e708262d9c012801501ee08dc33b80c70cea08bc15b8b5b015603c4341806b164605640078f1d026a2d8c26584d10b0a2d842cc86108dd3003c614813302762d8c26584d10b0a2d842cc87948d070aac00781e708262d9c012801501ee08dc33b86750baa0adc5ad80af004e00643b287d507ae19741ed839707262d8c26584d116ba2d642c28b610a6e14ec6d78f0d0e290cfe5af8e8f01da039c5a68b551646054c72a40f788262d9c00a8aeb01ee12b405440f7861e104c5b381e7002a02ac04f82ab01e20094575823104721a0c5aa82ad05622d4c5ab862506320c6c35b8b4902062d2c19f8b2300762d345b2815501ed0cfe0ac833e8d07003c1318b4f16462d94008859b16bd104e15b8b5b03ce0054057809f0556009432482bf05662d5c5aa841316ba0e5c310831916923804118826316462d940ac85d91abd18865ad8237045e175411c819f169e38b45914413857e2d5c15b81e7002a0aac012800f082608dc745838c8827079c15c8b530c520acc5aa82bf16ae192415b8015013e0aac0128aeb061e0c6418d86b71692040c5a585f3046208e41318b4f164600c40ac8d7a856f079c00a8aeb056e2d7429a8b67057e104c5ab4535804e009474685ef0c461882209c2ab003e003c15b8b5d08c6031c00a802505720acc5a98b55082608bc1748535050d104e15b8b5d03ce0ae45a98629002a2bac18d84ad0d6d0ade0f380150156027c15580f1004a103c209830f056e2d5c18c8b490d062d9c1598b55169e3804118850d04722c8c0ac80311b1a04ca341cb49004e17bc2e584a91ac2041215bc1e7002a009c57582bf056e2d9c5a985ef0c4a188630c85ca885b0d445a54413881e079c00a82ab004a08dc7468e0083cf005415580f1003e009400781e716ce0afc15c82b316ae2d4c5aa893b18ce0d441a18b4b169e104c117823905d2098c5b280c71646166c0188b5f08561fec5ad873d08d21d9c7b48b62882700540f38b6705722d4c49d82bf16ae0d4418c8289895a0412104c4130275079e00a82ab01e200940f3846b08da119c5ad8b6316ba082411b830f05122d2426c8c290827316c6194289804a00541558209046e2bac07f8101063e0c645ab8ba10dd1029607f8319014908260f3846b16b6119c5ae839708da2d8c00a80af01e22bac2ea83d70f9a1da410483431ed202a40818b4a8413079c33e85d508ce2d742368b6308d62d6c00a82ab01e20094007828f16a60adc5ab838f1a8e0c3c7038b4883cf0054155801f004a003c06381e7051e2d4c1568b55047e08245a7423f8d0a0bbc11841e78556007c00780c7002a009457584ad015208dc34282310d160bbc1bd868316a902a62f38b06814b3bbc6338358802b0aac00f8025001e2d4415e82bb055e0ad45b38b5716aa2d4c3878b5f002a3a6c0638753169a2c8c05282891a9a2d3c73f86870d0a00c411f8b630e26163425685d5015e027c57586b71bca2d6c7078ee916ba109c44340a596a20ad45a982bb16ae02941a88027003e006400a82bd16ce0094575862501522d8c0f384a90c4213dc08241e7895a3ee2054cb51056a2d4c15e8b670c4e2d7430b82bb16ae02941a88b4b06860abc5aa800f055600543a98b23003e3a6c5a6870f16be02bc0788f690ed61dbc3a087dd082a104c0038397085a2d6c1f881b916c102965a882af16aa003c15580150ea62c8c15d8b57003e3a6c5a6870f16be0ad45a982bd16ce02bc04f8027004a2bac1478625070a32b430c87170e0619d45b181010b962d245d68b5a802b2d4415d8b570556003c00a838b057a2d9c2338b5d08d62d6c1cb846d16c60ad45a982bb16ae02bc078834306a2)) (q (ReplayFast.packedGroup 6 0x2d5c06a8b5100a203fc5a58071002a03c413c8b5b063a04fc630838f16c60d0c0d88ca51ed10c7613c8b5b03a62d9c229840f04e2007c0078017018e03240b88b5701aa2d4407f8b4b02020054078802707da1754209854916c509e60e98b6701aa2d442f0841483a709c400f800f002e031c0b88b5701aa2d4407f8101004e2bac1a7842708522d7423a81d304f21adc312838d16a60c3c09f8d590f0e1f5c18e41d3801e05c40e98b5688eb2bac007810102e22d5c213842916ba17546f2841516b510a631181d30d6d109e1a78271003e003c00b80c7019205c45ab80d516a2040407f8015004e2bac56286870baa37943468b5b082a2d743108425084e12346ca8b5f061e112423a8d9704351056138801f001e005c06380c901aa2d4407f8b4b002a113c69b81a5169a00ec3988b228827014403881b1196a02c4187876d071e0d0c7b4434f84e2007c0078017018e03240b88b5701aa2d4402880ff169601c4080801501e2009c0128aeb0e0a1c4c38b86b716c606c41018b5d08a202c43ab87590eda200464c87dd1ed215ac1a184cb063a0a3c5a98da71ab10c7630b85b9082a172c1cb8b5a84e3005c06a8b51041719545b242038c4618820e9c713063a0e3200bc0d516a22cc406a8b5103a6005c5a9844500a203fc5a58071002a080c5ad846908c611ac5b18b5d16ce06c470b861d0eb21cf43ee8270840703545a881d3002e2d4c222805101fe2d2c038801504062d9c236846716c62d740d883970eb21f7430d8414840707cc22280ff1696005477585e10f1e3c443ea81b108262d8c1cb846516b9074e07f810101a6151a00bc44501aa2d4407f8b4b002a005c0d881a516c62d34236846900762d9c5ad8b230bc2080a00bc445017205c45ab80d516a2014407f8b4b00e2005405887570f9e1d643b68c99100a33743ee81d316ce082c231846516b6178420980131dd608e47be8b55002e185c64e865a802f0094147834f0616005c17c4413888a0f5a105c0ff169601c400a844501aa2d4402880b10eda1d643ee81d316ce1f3c66e80f1004a2d74209828f06863da4105441396ba1114038801500a21d643ee87cf0e82185c138420b96c611a45ad85e1041509c62228415072e0e545ad8b5907e60fc45918b650852093469041d3888a03c4012846b08da119c5ad8b6316ba3da41cb841282e303545a8805101fe2d2c038801501e200941b381af02e2078c138876d09ee1114235846d08ce1d645ad8b6316ba1f747b48397068e074c20a44f784e21db40b881e301fe2d2c0d7836701aa2d440388101002a00940078aeb09ee17546f28b5b16ca19543418b531de213e430b862716c62d7422a8cea8d0706bc0788f6a8cab003c123824d16aa1d4c59144f99de2189431386750d6e1b7c2a444f7803e003c06382710eda05c40f180ff169606bc1b380d516a204040788027004a09e427c8b5d09ee1a0a27cc02702e213e42b38b5b03c603fc5a58071002a06bc06a8b5100a2040400f800f018e09e43ac87dd04e21db41b380f1004a0e5c32a86839de23dac5a946558c2e105227cc17103c603fc5a58071002a06bc06a8b5100a2009c080801f001e031c13c87590fba09c43b6836701e200945758b630caa2d747b4834716a63bc431286170d6e10541cb8b5b09f2172a32acb4b09ee1886212854d0a8113de02886170c4e291c5a9427995d609e45b1845508a22d6c5ae85cb0c2a254a13cc00f15d6159c5ad844916be09e42278b5c84f309e4246849512b2221c33286b709ee16122b3c4f50b9509c60b881e301fe2d2c0d780d516a201440388101002a007c0078aeb0e8602c422280c704e22d8c2b38449088e2d6c5ae84f51bca37ea2b3c10102e21d0c07f8b4b035e01c400a80d516a201440f180b1003e003c22280c704e22d8c3d0878b06ce00945758b5f1ace039c5aa8b23048a0b7c3468fbb16b6113c5ae82790baa1e145a986271de109e634286890c461c4435b4271889611545af8b5b01da3eec5aa41e3803e003c06480d3018e11845af417181fe2d2c0d7836701aa2d4400a80f1003e00940078b6704e2032406980c716be117422f845b16b62d8c5ae85e10e0e05c441487db1b8a21340e9c6171de22d4a0b8c0d316be117c5b180a10eda20040b88567030a161c0e981e3169909c65b380ff169606bc06a8b5100a201c400a8279056e1d5c05887cf1932200466e827109960c7c5ad85e107ba004c3aa431f899613d44238b6284e303fc5a58071002a06bc06a8b5100a20adc3ab880519320c7c5b182710be3176c5b242718e0e0d9c06a8b5101fe00540128dc50c2e3bc45a98939061e09c218fc0d516a2014407f8b4b00e200540d782b70f9e33743ab8c99004e37445ad85e1062208766db821c856f03fc22c845708a62d8c5ad8b5d18c237ea13cc00f04f21b7c370814884e303fc5a5836701aa2d4400a80251de22d4c188827084f32d9c07f8b4b035e0d9c06a8b5100a201c4080801501e2009457586b70b723bc45a981f3068e0c7c13c861d16ba0f4c15b80b087a7009c00f800f088a1134212847b16bd0c7e0788797056f1db40b94271835e0d9c028807104e20d1c49c835914521e2c67487bb0f9e19545c640d581fe2d2c0388101002a2bac06a830f063e0c6435b8b57035e0adc5ad805307a608a405485b916ce) (ReplayFast.packedGroup 6 0x64c62c80c901a21d0c0638b5500ca0b0c1268b5082e300b45af80ff01aa005c5a4801f001e05c45aa81999b7e03b45ab8d45062e2d420b8c0ff005a2d7c1fb8b2316ca005c5a4801f001e0dc412f8193034e06cc5a68b571d1e314c3568b66805b009c07f83ed002e2d2400a801f03322d8c273802d16463a4c0b880ad034e06cc5a68b571d362d5459180d316ca395434c825f0e8a1d1c3d187e91e3e0b720b8c02701fe0fb40cc8b6309ce005c0168b231d26034c2658b49002a03c40c988d502e22d72016c02701fe0fb40cc8b6309ce2d84265801716920054078803b07e6066c5a68b6516b2069c2c7802d026a2d9c3b282130fd22d5421a82348333034c237802701fe0fb425484cb002e2d24027801501e215740da844b03262c8c01d83f903362d345b28b6109fe168c65d8add198e162c36a88b30c06235a0c9c02701fe0fb42658017169200540788193026a066465d4193802e209207fc0d5061e005c5a48025018a08dc18a8b5081ab005c5a4804f002a03c406a844508d2118c22e846b16c62d745af8b67036a01d4069875919c61fa42678b6107e22d645b286911ac9035600b819318b21d0c11f8b2304762d4407f8b5504863a4c1f880d516b1090e1b88f9681c70fd41f780e282e3005c2258b630a7614dc08240ff804a003c57580ff0586351441b860f02e22d7a11dc23f1646064c62c87430ec6326400a81d304762d5405080fe847f064c3b287e900760fdc1f983f9169a2d7c5ac8b610b1e08d42398b5501fe084c5fc423b802a0ec400240e39d26038a002c00500c5074e12284ef000b001410a4193802e2d24013800f15d6074c5ab823b013a02b40da81a7035a03fc5b18b4d16962d5401d81031646064c5a8824504860fb411f8de51d1e03360668b668487005c5a480f10996139c7498136847f03fc5aa8015004e003c57583ed0baa379410d8b670f1e1a543f487c108ee197c2c38bec8327027416781928477005c5a480f10266066c4c841d3802e2d2400a80f1004e007c0d988e90266132c1f685d503362c8c749815307e20fd45a68b5916be2d942f5803301a603fc0de8b5516a21a6412f85ef19861a944488229114106f612683071969066e01d83f9037a2d3207fc0171692013c00a80f1004e066c16382c3058a0b045b38b5116ae2d4c0d9807301fe1f3c0698b5f07ea2d942ed893919320fdc3b18b231d2637b20d8c7611271066e00b8b49002a03c400f800f018e1d4c06480e916462d340a981a702662c840cccc5900022eca0c9c017169203c4013802515d606d40d381ad16c62d345a5803b0a722c8c07b823107da08e426584e71d263cb46904171888e2d9c5ae85ef0a6a08fa084c017033503fe6608ce90276368c49c40d59c062d9200bc01702122d9c1638b5505a22d4412182d316ae0b345a98dc3002e04245b380ff16960b4c5ab82cd16a60d1c06a80f102e21e1a084c01702122d5416282c105862d5c5a98b5103261e1c0cc85d5062224e20ccc1930f0e005c0848b5505862d441628b5705822d4c0cc8b5b062220f20ccc01702122d541618b5101fe2d2c1628b5705822d4c1a383590c92031401383ed18c2386c5b18b650e0e176c525419381fe2d2c00b810916aa0b145ab82c116a60d1c06a80f102e31da40b9410981fe2d2c00b810916a20b3c5ab82c916a60d1c7d883711c222d3a084cf7d01aa005c07f8b4b00e200540848b6308b217c41b88f1116a60b2c7928b5682130424226881f08ae0adc5af8b6116b617541f783f716b22c8c5b286931c061d1440e8de8821301441b880d501fe2d2c03880150eae1e8c0848b5702e22c8c01d8b4d10aa1a4c5b2417181aa03fc5a58071002a005c062802702e22d6c2f08f2482e313d41f685d51a9d04261b88c5f16c9035600b80c5016e03fc5a58015003e027405681b1034a06bc5b18b4d16ae314c01d8e9b059e2d9c5918b5516a2091406a8e5716b5035600780cd8d5a2d9200bc01f001e03545a88017018e032413881d316ce09e45ae80cd169a03ac26a8b5502e204245b24171803e003c00b80c7019a2d3474781d316ce13545aa844d019203545a880ff169601c40b8823a819b0d3c5ad827916ba074c5b3801f001e005c06380c901aa05c40668459089a183c15b83d316c62d7c5aa85b90c2e13d40c98a8508f6124c75440cd81fe2d2c0d2817103a62d9c138801f001e005c06380c901aa2d440288071002a03c401280b10eae1db440280cd1e2219845a98617033105c60e98b6701aa17c45a840cd81fe2d2c0d280d516a2074c5b387050be203545a8805101fe2d2c0388015003e003c00b80c7019202c43b6827102e22d5c0788cb5061e03341c7434f83a62d9c138801f001e005c06380c901aa2d4407f8b4b002a178422b834e84f3074c5b38271003e003c00b80c7019203545a880ff16960054229827916b617841a7c34f169a069469b434f81920c7601d8e57164509e613c870503a62d9c2298271003e003c00b80c7019205c45ab80d516a2014407f8b4b020200540138aeb063a0fb42ea86d90d6e16e45b286fd164a197c0d28827169a33a426a821719ce2d5218ec2790e0a074c5b38453003e003c00b80c7019203545a8805101fe2d2c0388015099631845b181b1016220042b5427983a62d9c229801f001e005c06380c902e2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c8c0ab8cdd0475040e0718b6301a204240978135169600b45ad80171692006400f810316aa35d45af8137047204ec5a680610ffa2c8a09dc13701622d4401d83b1164504de06880e316c600b45ad80b116a21784084812f002e2d2400a8171034e0c745a64103805a2d6c0588b510bc2038c5b180d1021204bc00b8b49002a007c7be8171034e2d3401d8e0916463ddc5af40d1825e02c45a880e316c604d45a5801716920054078853b16ba01d4068810316ce0b4c5ab81b31a75040e06881351696038c5b1853b16ba04bc0588b51005a2d6c00b8b49002a17847368d5516ae18741658b5281a3031409780e316c6005c5a480f1013a034c1b88b5f16aa034416382c102762d9c5a9875d0fae040a097c0b116a2038c5b1802d16b604bc069837102122d7c5aa80c501a20b1c1608b6716a6178449c8f0b020504be0168b5b002e2d242688b61099602c45a880e316c6005409781a703662d345ab803b03622c8c5b382491cad04be00b8b4901622d4418a816b16ae00b45ad8017169213445b084cb01c62d8c00a80f1025e04dc5b3819903621e54590416b805a2d6c00b8b4901622d4418b812f026e2d9c0cc8edf002e2d2400a804f0f9e33a466e80b116a200b410e8b5a826f02c45a8802d16b6005c5a4804f002a17840cd87cf19ba33a410e412f81c62d8c09a8b4b032604bc5aa80b701622d4400b8b49009e005400c87cf19d204dc5b382cd16a6356411c8245194e2c8a09bc02d16b600542f08f7d043504be0588b51005a2d6c00b8b49009e005416382c116ce2d4c2f08073192624e2058c0e316c602c41648b5305a22d9c039801505862d541b880171692013c1678b5703661d643ee8103826a2d2c0168b5b0a7621345ae40d581aa3a4a058c0e316c604d45a58103002e2d2400a80f1004a003c5758109016204bc5b380a9033208dc1878ce303662d5c38b8270825f02c40b580e316c604240168b5b002e2d24078802503c62c8c0308b4d025e17541ed87d10faa31643a38177045e0c3c0ac813682ef005c5a4823902db0564690412f83c62c8c0168b5b003e00941188239174a05b474b40b182d6038c5b18109026a2d2c0168b5b002e2d2400a802502ee04bc0588b6703c62c8c29d8b5d00ea1ce413a85d5046102c600b8b4902ee04bc09880e316c6042409a8b4b020600b45ad804f002a03c40128aeb0152066423682370162316437487170dba0c920bbc16b01c62d8c08481351696040c00b8b49002a03c40128aeb02ee2c8c01d8b4d034e078c5b380a9033208dc1878b2083c700b45ad8017004a2d942868bb716a905de0168b5b002e2d242688b6102d6038c5b18109002a03c4012819b02ee069c0d98b4d16ae078c05c823484e306041c5423581c62d8c2cc800f03d1078e265802d16b6005c5a484d116c206c45b3801f1d2e09ca0d8c46d0e2e3a9a0cdc0e316c604d45a5819380ea3b0a0bbc04f16421d643a7830f0faa001c11b85d5105905ae0718b63021204d45a580171692013c00a801f001e2d7c704845f169a031c0d3853b16ba01d4408873d067e2d92084c01f001e032406980c708be2d7a071c1351696040c0168b5b002e2d240128aeb09b2038c5a88109059e05ac1878237045e02a411c8b6702ee0dc45aa8263169e2d94591803102b21a5a0bbc135169604240b5830f004a038c5a882cf046e2bac08180a91cde2d4c0398b670baa08bc00b8b49036a00b45ad84d9009e0054078801f19761d6413a87d516be20ec5ae815519fe2d320b5c0e316a204241678017169206d40168b5b09b204d45a58103002a03c40128aeb18521d943ea816b19c601cc03a800d16a62d741ee83510baa24ec11b862906361ada0b5c02d16b6078c0b5410981c62d440168b5b003e003c5ab810902ee0324069837116be2d540dd82c302d72d9c7d9816a82ef2d5c0168b5b01e2005c5a4810918521d943ea8cc101c62d440da84d9009e00540128ce31f3a00345a983dd059217540cc823716ce0c9472186dd0e0e2332071c0e303262d540168b5b02ee2d9c2f0819b002e2d240da84d9002a03c40b58e5119c5066e0168b5b002e2d2407882c1058a2d4c5ab8317036230a20bbc19316aa005c5a481b5005a2d6c26c813516960054078800f058e078c0cc8ce303360c3c18b8b4d16ae03a41c2817703c1066609a8b4b004a01cc03a8b5303322d720cdc19316aa0b1c0f18017169206d40168b5b09b20054078823e8327005c5a481b5005a2d6c26c801501e20dc40c98b2300762d3411a8b67033608fe0aa8cba84770a7c5b0419b804a01cc03a8b5316ba066c3138d30846b0dc400b8b49036a00b45ad84d9002a17847be8170833704d45a5802d16b6005c5a480f106860d445ab8317185235fc702419386e2064a0ccc62703020a3a0c9c017169200540da8d7c82e3386453c83dc82d700b45ad8017169203c400f800f0192034c0638b5f08be116c5b18e0716b904d60b58017051103562cc81e8805b2bac01680d516a212b407b40ff88ba2d7a071c017062a2d2206ac01716920c5406a40d1802e2d2400f800f033100b600b8b4901e2009c07f83ed099600b45af83f507ee2c8c74980d1015a028409a8c9b01c5034601380ff005a2d7c1fb8b2307de2d6401983f5002e3a4c5b283ed09962d24078801f001e05c45b181b5026a) (ReplayFast.packedGroup 6 0x75c45b8c8c83af06d40db8d28837700a45b1844b01a62d3c018819108d6118c5b38b5d16ca096434880631a1a1d1c5ac87e908ee16246a0402988d206440dd8b6108d20164026800f16aa00a41f684f516923a4c121874103ae031c0f1c19b16c9075e06982cf05920b445ab8b5316ce06cc03984f28053034c014839107320e845ac8b5d088e075c11c8eb9154a2d4c5b386950fc1075e1cc8b5900660e845ae8d0d0d322d920ddc46907e2139c5ac8dfb00662d745b2819116aa097c34c8d0c8323003c0088d4482730d0c702406796a62d540338b5703c62d540338b5702c6382c1878371002a003c0c88229123224941a38b4b030606140eb877b0efe1ea43d181bb0681019e156807302c6382c187837106322d246678f97088a0c3c007873d0e861d6c3be81330272076c03384cb0b0e157c1bd858516c5078e0b1830f06e20d0c70287b90e823e5a0ddc371177a180c5b2419196aa096c478401181d22d340b18b4f006203a45a680ed16be032400a81911e9e30e411c801116a6017c5b384e30e8e10f45a487e9198e37345b1419196ca03b45af80e9169a0c3c5a780c9002a096469087430efa1eac0c88b491a2612c40dccb61034734145b14191819203b45af8b4f04b2348439e875b01d22d34187803109c632ac5a98b4b03223ae40fa8b5705d20bea0cdcb5504be06643a187ab00ba02dc0b488d9061e344a0cccb4f006203240dc8063169a09440748b548297005400784cb09a22d2418c814a832709141578371002a003c3a08ce91a42074c7498177861e050a0b9c46f048a0dc433c416b969206cc5f7413b82d2348209bc67f164504d602b805d06e22d540698b5f014203240078065037620dc5b38b5b025e09843f28696825f0054007810989960512081c37116aa034c5af800f00ba019441b8b5b0142027c5a48825020613645b18d6700b209845a885dd062a068c10d4103904a2d241b88b5501a62d7c007805d00ca20dc5ad80a1013a027c0818b631ace117c02c8b510caa17747d48fa707ad040e4128b4906e22d540698b5f001e0174032883716b6028408180e30cba01642ee8b5082071f443ea8c590e8e3c740018f8480cb2c8c1b88b5501a62d7c0508015001e0b1c16182c116ce2d445a985db049a1e143c787d500ca2d6c73b8ea503460e4c2658b59028a0fec749406596460dc45aa82c316a209341638b670bb60b045a987850f1620041628b5700ca03c600a800f063e0512032cb4906e22d541618b51049a0b1c5b385db05822d4c3c28ca90e7a1e2c62c82c516ae05642d3800300c9034659180cf169a03445a8837116aa034c5af80a1019208e4007805703762d9c2ed8aaf19521cf42cf8b6102d201940d180330ee62d6a071c00f0192034c5af837116aa06ec5b38837018e2d6c22d8e77072e2d72068c37116aa034c5af80c90472003c02c82c304c635140dd8837169e2c8c22d8b6716b600c40678b5d169a0e5c73b87d50e8e01940b4859f16c1013e02d800f009e2d9c00f826c809f013c5ae83ef16b2003c068883704d903465b28b510bb60e5411c80d116a60b0413640d18f0a1e1c3eb8e3a809f2d4411c8b2307de2d6401983f516c22d9400a800f009e2d9c2ed8061016e03445aa82c1058a2d4c5ab87850f1632a4400873d0372018c0328b4d013a02847498d49028a07a45b184cb0b0e1c1c2b440d196ca08e459183711c06079c3a2406187de2d640198b6508ba016c237800f018e20dc23d80c91d1e2d540478063169a1a4c30b873d0e8a1f0c3d1885110aa2d5a027c3a100b608e45b283ef16b22c8c22e800f15d6007c5aa8e030e7a32a403080c708f6124c04788870c4e2d4c3c285d5009e172a058c4a5113901865918b6507de2d64007805b003e2d54701873d19521d041b8823905a60b345ab8b5300e61e146ac85d5062e2d242b38b63186a012600a800f15d611642288b6716ba0e8402d801f07de1174134804905a217bc01580c70b9607dc249804f894a2274344402d802e2d8c22a8b5b07ea2d34591815316c2162c47a401f81da06ea00bcb23014202b4057801f001e005c1638d66803f01647da4017969a2c8c5aa801702a602840568445001e031c00f8b51005a2d5c030830f0a06013c2c385971c1a076c5b080030ef61d040dc404f861e2d345918017015a11140078aeb0b0a013c26586e3094a3a145a58f750eba1d8c3b487bd0f4605cc6c5834316a6392c148825b1b05018659181530ee1013e222853b16ba113c5ad85ef09261a22016cb4d1646007c5a88445001e005c0638717005a013c29d8b5d089e2d6c2f784931b51013e00784450e2e1614265815301423a144188c590e863e5a016c00f08fd007e05080ad015e35f200bc2d105a62d4478a8b56802b00b45ad81351696005422a844f1d862d8a00ac1351696005c5a4801501e2007c00780e316c604bc068810316ce066423680c7009e2d7c7478d7501ce2d345aa8b2302a63aaa027c0d101c62d8c0818b6703320424097801716920054078804f169a069c11f404f805a2d6c0588b51003e040c5b380e316c62a845aa804f00762c8c76f8d02809f040c5b380b116a2038c5b1801f009e2d3401d8aa1164609145aa404f81a2040c5b3819901c62d8c084812f01622d440168b5b002e2d24027801501e2069c0308cbb0f9e)) (q (ReplayFast.packedGroup 6 0x845af83fd013e2d445a78241162d027e05088b3013a2d6c22b806d00422d7c1fe8b5907260f5c3ea805300762d3475c8b530572029c705875906e22d541618231112a027a053c06d1d722d4c5b28f4f16aa0a8c5a782530526261a050c649013a17dc5ad845716ca01b40108b5f07fa2d641c983d719ba039c029803b169a01540078b4f1d96027c26d8dff18ee2d5424083710d26094c4488e0b05661f3a04fcb6500da00845af83fd1eb22d3c04e8b5b08ae2d641c983d70f9a32e4073800f16a6259c0f88d450586116c2408b5d05ea0a440ad402180422d8404e8b5b16ca2edc5aa869101a600ec5a683ff16b205dc24b8cdd16c61f8c23c809e80430284459809d16b62d9434880d308ae014c01d8b4d1e661f8c3f48cdd07ae0f6c1cb84cd16ba2d8c29e846500421d62050c09d16b62d945db8b5501ca1a4406984570c9200ec5a6800f0bee35140508b5907fe2d8479987e319ba0f5c1ed8397099a14745ae40a1813a2d6c32485f716ca003c5db8b5501ca351434880d300762d340bb849719ba2d8c3f18465013f35945ae409d813a0f9404e8b6508ba2d7c348803b169a11a45b1858d013e2b0c1fc85a2813f192404e845d16be00ec5a6846916c61634538872d0d4102765b2809d11ee027400780e51a8a2cc45a8409d801e02745a8809f16aa03946a2409f80da02745a88b1b00762d3404f8b6301422d5c0d483f716be11345b2869305aa19240368b5f0d4a22444478c8c81432d9434982d50c9201b401d8b4d059e1d241178b5f0d4a382c309844d0141027e5b2869305aa0084324806d00762d3402a800f08b206ac04f8b57059e031c11780e70c262d7c35280a19122323204fc4590e0e215432f87c30f3502765b2803b169a02745b180a116ae029c5aa8693013e2152053c09d16c600ec5a681ab08b2008402a800f01ca354c5a98f1101a60eba050c45916ca00ec5a6800f1ede2d541628752813b2d94010809d16aa1a4c11d809f8f3e33a47768b4e813b015400780e51aa61d4c5a982c516ae0c443c287870fae1e245a5853b16ba114c7c0884e80db029c0698b5f07ee08e40368b55169e098c5a8800f16ca015405380d316be007c5b385db1dda1e2c3dd809d013e03940cf80a11aa61d4c5a982c505c62d5c188878906de0dcc5a583430e0e290c5b1853b0c5d02865ad823900da2d545a7826316a2003c5b28055014e034c5af801f16ce176c776878f0faa028422d8232814f01b45aa8b4f04c62d440f780e504722d9401d8b4d00aa005400780a70ea611140e080ab0e1e0af415d8b5f16ce2d5c109820f08da366c5ad8b5d16c60e5c2c683d70fa21f4c4008c9904320c3c624856483832d94007806d16aa029c3a9844504c62d4411c803b169a07045b3821308da2d6c5b185dd035634da0e0cb65001e01b45aa80a70ea611141318b5100a22d3c11c803b169a176c7768ce9043a1f3c0d58b6308be3e4c2348b5f03822d8210ecb6516a2176c324807511662d7423185f6814f01b45aa826316a208e45b2803b169a0aac16382c505822d9c5ab8b530bb606a4788844d08ae38d2036c06d16be0fdc05341398272060a053c06d16be039c1b8823900762d3402a800f16b6029c10e8b6708c2031c16882cd05a62d445a98b5700e607cc0d48ef3089e11545ae8b630a76332c5a5421d96b601b45af823916ca1a4c1fe82da814f039c5b28055001e17742ec8b5116ce0b44678406d847200ec5a680a716a208745a481a702aa08fc0368b5a847f2d9434c837100762d3411f81db0ef61dfc66087a3177a215417081fd16a62d5c1488b6703ea30fc17d8f83169508fe01d8b4d0b1e3f0a036c03b169a08745a48155034e2d3c1b8823916ca01545db806d16ce2d5c11f858d16c601ac629423f8892076c1ab8f8e843b00ec5a680a716a22d9434c8239002a003c0dc81431c160c645ab82b110aa08743d28b5b0fd211247c740a796ca1a6411c803b169a005400782af014e2d240dc815716b608ec3d287e9198e2d8c27a814484770dc416f4157855e11242ee8f8f0fc633746748db8814f0abc1b8823916ca00ec5a681a7014e2d6c2248d22814f08ec11c8fc3014e00ec5a681a7055e01445b2869906e201546928b631f5e055c226844716ce2d74629827716ae38743f34157855e01443ce40a780762d340d382af00a20dc45b28075014e002c5ae83a108c60fe45b081571f1e1f8c56e8ce9099634f410b423b80762d342c68b63047601d40388c1b16b908ee01d8b4d0b1e2d840d382af00a22d9434c837104720fe416f8b5b1b1e1e6a11ac37103b5083e233820e843b2d34069846f002a003c0a284ed09ea2d845b185a302ce112c43e887b0ea106e601d8b4d002a16342c781b882ef11246cf412f80762d34224846d05b100165ad8b51055e034c2228f7b16ce119c2368b5d16c6001476f8d36800b005400781ab036a2d345a4803b025e2c8c61987d30faa32643a38177000902ee5b3846716ba11b45b1839700ea07b402980d3088a0054007820d03ea2d3c5a982ad0526087405d87570f9e27cc34c879919ba39e41ea83d70c3e312426b84d309b220cc5a48345086508760eb8ee484372d5434c846f06e211ac2318b670d4a2d7410d81f5169e2d4c1298ce08437118c5ae807508d22d8c2358b670d32111411b82310472) (ReplayFast.packedGroup 6 0x2d741698cc480af00845ad805716c6112c328405780422d6c2738651000a2c8c056802116b600340018b51088e2d740b98dfa80a700845ad805b000a2c8c006800316a2091400a800f0286051418784f516c6112c22c845116be2d9c5ae8b65198a0b345a98d5919521cf401dce030ee5008600a800f00a602b401d81090041014e0018b511dbe00341578005164609141b88730804300ec02b8053089e00845ae4053801a000c5a882af000a2c8c122837100a33b7c0b8402180422d7c0078cc5001a000c5a882af000a2c8c12283711cae2d9c5b282cd0bba2d4c3c2878f19521f5439e83d9000e13ba01dc00d00062d440028136804300340018b51055e0014591824506e2112476f87308007000c00682c916a60aac1b8800516462d3c0188251052634540314003801a0014591800316b6096c010400380062d7c02c800f1ad100860018b5f00b22d940068371000a2c8c00780c708c22d9c0f38b6e80070164006837105aa0014591804d001e2d9412f8699018e1114010821b16b62edc5b380bb08da119c11b8b6316ba0c3c0eb807500062d2418c8b1916ad000e26c82091866000c050402196ca00841f28b5a8043175422280051646003434c800f176e2d9c236846716c62d7466b8cdd0fc63e3c663858703d22d3200fc2ad013900365aa8b65000a2c8c007800d0baa336c0108b5100b206445a7803b16b617645b3801f00a100ee0028b23037603fa010c00d001e176c2ee8b6716b60b1c4de400d801a0014591802100ae2d240ac887e8043003402c805710be003402c800516462d4402b8b4902b20c54439400d800a2c8c130800d16ce0014591800f0076014c5a885f7057a00846a980c716a60194162878516ae1e2c65488010e7a34840788b491d2606cc18b881f0379014e01d8005164600540078d45088a0f945ad80a716be116c22f859b16ba2d8c0678b4f00a6050c08140cf800a2c8c03a82c3001e2bac11481d70e6e033c2aa40a781a6014c5a740a18faa1d1c3fd403b800a2c8c007803b16a206441618b4f0142014c5ad883703762d7a050c005164600540078aeb020604d4789814502d20c643718b6116ae1394068806d990608c2029c005164600c47078b5d08b601462158b5e807700345b380051646003c15e80211aa6031c5a98065058a1e145ab878b1952200439e803b16b6115c398403b800a2c8c6908063006603c45ac83f11d25008615e80051646003c062844500421cc45ad883716be1a442b181ef169d00860028b23002a003c08180e30fa632646da8142801b0014591800f003e0b1c5af80c701a611ac2338b5b0b822d72002c00f00aa00845b380a1001a00145aa82c7014e19b40634005801a02842ea805116b600845b38b6500aa0054007800516be11841fe80c716b20b4416682d307262d445a98b570802091c3c28b610f1e219c3ea8b4902120f62002c00d014217540288b5b00422d9c5b28055001e112434c800505a2031c233812f16ba1f8c1cb8f54801b2d940728b5504ba02840108b6702ae2d442f685e716ca03945aa80e716be1a640288b5b0892175401d8b4d001e2bac0068b4903723e3c3f187e719ba1e8c1ed8855099639cc5ab400d82ae2d445b280e516aa039c5af869900a22d6c22480c901421754029803b169a015400a81a700da3e3c3f187e70fbe33743d183d702ee0f6c42a800d072e2d645ab881116ba01042eb8ade80db02840108b6702ae2d442f380e716be03945aa80c9017217540288b5b00da2d9401d8b4d001e2bac2c3858d16c6056c15682b116a62d5c6ff871715e216120adc1a70892014c0ad87cb102200341eb415b8d3233620abc05116b62d940738b5f089203945aa80c9017202dc05085d500762d3432a82af033e055a050c05116b62d9401d8b4d01422d442ee815b016e02e406480e501ce19545aa8b5f02ae0abc224819f83723c2469b415b80a22d6c5b280a116a217740108b6700762d3402a800f02b600145aa801f058e083c5af80c716ba1124236839716c60f5c6258cc6800b2d44028802116ce2d9402a800f048e067c0638461000a2d7a0cfcb65048e01445ad85dd00422d9c01d8b4d059a0b4c5a98b570f0a317442a415b80a22d6c5b280a116a21774036868d014e2d5412389a0814f00845b3806d058e0be2050c05116b600845b3806d16ca00ec5a68055001e0b446bc8eb9154a382c5a98b4f0142031c2308b5f181a029c34686990ae1029e01d8b4d00422d9c2308b5f08da2d8c069807300a22d6c029806d1a4a0ab45708b54814301cc0288b5b00a62d9406480e501ce2d545af82ad0526094c2248a1e80a300845b3821316aa01440738b5f007623e45a6409f9f7a2d22028c02116ce084c5aa846b16ca00ec5a68055001e031c15582d1059a0b4c5a88b5316ae091c0f980510baa085c674879f10aa1a641d7405180762d340108b6705a62d5c0d482cd16a601cc1098b5516ca0b445a8824700a20aac1b883f716be1a6442a879f0f3633a44088d59088e112c18b8b5d16c62d241d0856680432d3c5b280210bb22d6c2ed8b510baa01b404f80b7130a08c204fcb6500da00842ea85d916b60fdc5af8691089a034c2ed8b511d722d4c15c803b169a003c1f983f916b22d842c7847708221f9c23187a31a8a2d54129809d85260b72010cb65013a))) (q (q (ReplayFast.packedGroup 6 0x3245a78031002632cc02f80091005004e0028b23169e00c40018007169203a45a6815301da2d7c0d980c9009a08e46ff8b531f3a1d0427e4011800a2c8c5dc800516461f940038b4916ae06cc0028b23009a000c0648cd1169e2d5c0028b23000e2d240ac8005164600240038b490366000c06483130065002e5ab800b16a2004c0108b5900ea2d740018b4f00e22d2c0048001061e001c5a481b301920014591801116aa00cc74980510e7a1d6c1f88b5b185214ec5b14051800a2c8c128803b8006032403140338266326c71e4011800e2d240018005164603a40088b4d0452054c12a886e8043004c0048001061e001c5a481b3000603240028b2300422d540748b4d02a63ad46884021802601c45a58009061e001c5a481b3000600145918015001e00847478b4d02a604cc67b8763030a1ef409c4021861e001c5a48005164600843ad8159026500860028b230e7a096c0194013861e001c5a481b3000603240028b23009a20443e787791982004c0038b490366000c06480051646013400a800f16be3a3c0768b4d16aa34d458f8b4b1f4631fa009c007169206cc0028b23061e004c6678b548027000c0028b23000e2d2418780e900222d3411485308017001c1068320800f000c0028b23000e03a45a6816300b600846548003000e027c064800516462bac01d830f0dc601445a8801304720ba46ac8b5300160af45b38c6b0d6e37f42788b5a801701445a88021195200ec1878013047235645a98003000e015c04f86e300b603a45a680c9000a2c8c02682150016204419181a50859004e0288b51000a2c8c124801280b7000c00380ed16be027c224844b1f7a2d6a009c05116a200ec187802119521edc001800701d22d340768b5f01920014591804d002621bc6ac874116a6015c1a1805b16ae06a473482bb09e60dd42ea881116ce1c1455584470c4e2d7202dc09f0006001c0748b4d06a22dd40cb8a6d0a4a254202bc05116a20084654803b061e1ffc001800701d22d340768b5f013e132c064800516462d3c0f78dd31e5e244405582bd16ae2d9c64487170e0a2d8c2c6856880a713942054051800a2c8c0018007007600441148b4f04aa23c201dc00f002a050a010c003000e03a45a6809f019200145918015001e2bac39e802116a2004436f805116c21394641805319ea364401d40538006001c0768b5f01d22d3404f805116c213a45b1858d00422d443bc80c9000a2c8c0b18e0b03b50146001800516461cf40cc40218e7a001459182490027000c00380e9169a03240028b2302c63482003c09f000e2d6c27a8b6309da2d840028b2316aa00845a881930ef61f8c0098b5f089616241e84013813e001c5ad84f516c613b45b08b55000a2c8c00180eb169a05940d5858b0469001e5aa802116a20abc0028b23048a027c26580070e7a1f2c6548edf042e004c1ec4007802a003c0a1800516462d540108b51048a027c265800301920c3c0038b6309d20272003c2af000a2c8c122800308aa01440d58b4d1d1e1fec0e980071bbe1e3a028c00301920142010cb55013e132c00180c9000a2c8c0268015001e050c18c8b570562096c0298b5b00421cf47cb8f9102c62d8c5a6845503ae3a3c6d680010ff500860298b5b000a2c8c5aa800f002a050c12d831916ae0ac404f84cb0006032402687cb16ca00840cd8b611a0a2d8c22a81d71e99008600780150286027c37184cb000a2c8c2ea82290042068c47d4053800a2c8c04f800315d613b42788b6101ee078a01dc2391a41008622a87cb07b50036287851514b1000e00a800f00422d6c02b800308d22d8c0da8b49028a015c0108b5b000611a45b181b500762d22001c057000a2c8c0078053169206d40d38b63169a03540108b5b000a2c8c0018b5100ae014c5a481b316ae003c02d8e8716a6003439e8ca9196d014e029809f802a003c0a2400d800a2c8c006800316a209141b88d20813b04ec5b04053813a2d5c02b805300422d6c02d8005164600340018b51048a003c01d8b49036a2d8c62980cc807700ec5af805300422d6c0018b51001a001459184ed09ea2d845b1858903261f8c1e8409d80ae00845ad81b3036e027a02bc09d16a6014c0108b5b00b600340018b51055e0014591824506e2013400780570f9e01d45ae8463018e0b345b380a10baa0c1a050c00316a217c4459409d80a600340018b51055e00145918371009a01cc3e78057800a2c8c006800316a2091401d8b5f0e8200cc5ac802116b60fc40c9403380661fea01dc05300422d6c02d800d00062d44157800516460dc4026800f08ba015c5b280c7059a2d4c039809d0f9e1d0401d409d80ae00845ad805b08ba003c06382d316ae06dc0d78b6319ca2d2a032c1a71699015e5b3802116b600340018b51000a2c8c122837107ea064c5b2879f03f9014e0108b5b00b600340018b51055e0014591824506e2003c222805300ae05ac7498b571d0e2d4c0328b5f013a2d9c1f78b590066017c39e8b651952176c3c2406580ca2d8c006800316a20abc1b8800516460914029805702d62d5c0108b5b00b611346298b66813b01945b1800d00062d441578371000a2c8c122805300ae05ac5ab802116b6016c6294065801a000c5a882af06e20014591824500a6015c0b58b5700422d6c02d800f089611642288b5f16ce) (ReplayFast.packedGroup 6 0x170a0b8c0f714e505b6443853e82d70fec1f7850082d3281c4918337133d05962748df31cb905762758a8282b7281c0c78a8082af38942a240e38a96038a068c6c901a1054e1d4861482971b2c43241438836384a09dc1bf1a9102fe01280be8237046c64340658e4a019204fc2c3013d004e1b08012800f03b4003413980b231da09bc54b1c5104d636d858081c3038421c413386c62ac2097cf050e1104861af8afe817f006405f411b973227d2087c54d082d042e39289428213046c08a8a1a8207154c241895a81ff1cb43bb40f7924e07444b640f58ac21c32078c57d1ba903be2068da5081503a62d88f030be60b44236868681c72dc44658e2881af035c568865315a9035e326864f159d03565698adb0c962b62069c637104503462d786530bc5033e2bf80cf0a8614fc0e186b30e410336063857d0cf60334067c6f90c5503362a1853f1bce1acc35a884b0e4239bc31940c991a21084063857b02e902ee36e83231d7e0c9a05bc2a905460d7469840b3891e14ba057c41f1d3a12b4091804700863b32056cef90d5101b61928327059e01b203ac5bf0c6101ce03a8072815713a457440a789d23882051c49f083e3a7426340a191fa3b2409f83de8037006c0128122813f098c118409d81fa2202042ce951a3501fe021827e80eb092c59b4073966e092411e8b3a80e3107c6e340678bb21372032c6650e35018639282e71e1d017e44a829c80b719a433340578b62258a028c3e710e1013e62b8c88809b009c00e812080930124086810f12c101264bc810b143100ce55480330a32146c551400980122df45b9829316ed00ce5548033156900ee2418c4e80672aa428b8aa6805b00b44a3893f0a122512016c02d128224da016c51500fd00a6060823080431afc589401f8396161200bc2810c61005620f86308027047c18540118d620c8a007c2d31d31002e48a892d06d22462004c009182e0a5c601400985320a545fe4007858e1a7417b40058a9a110a001c6810d12119c3184001800e2d2400887bf00162d440ae8007169200145918009169a054c0008003019202dc00a8b4f0062171c02f8b530e7a07d43ad800f1d0a1842008c00b16a2001c5a48005164600245a681530002000c064801500222d5415682b116a62d5c5b281f51caa003c39e8d93169500460058b510002001c5a4800300222d4c2e38b4e802300445ab800b16a205740038b49000a2c8c0048b4d02a6000c064801503ea003c5a587e51af5004600180ed16be05740038b49000a2c8c0048b4d02a6000405780ab01920afc3f28b6700be1cf407a8f06801f3a7c17d854f0109002e0ae8007169200145918009169a054c00080ab0006032405b80b3002a003c38782bd05760ad45af8b6716ae2d4c18a8ccd1932002c5a583511d3e06142a78b4f03b20214795858d051617545b1838b0cca36ca005c0071692000c0ae8005164600245a681530192035a004c15d0002000c0748b5505622d5c1568b5305662d9c1578b51015e02ac0038b49000a2c8c0048b5b00161cf47df84cb029613645b081b116c5002e00180051646001c5a480c902d9002600082b116ae0ab45a982b316ce0abc5a880af0156001c5a48003019202e40028b2315d617bc61f831b137205642658f971f7e1cf2000c0071692000c06480051646000405680210012004c74740098002001400f800301de00245ae8b4d00162d6c0038b49016e2c8c0088b51009e1244030802d16cd00260038b49000a114c228800880232d3c0038b49000a2c8c0a9801f16aa005c00180c9016e003c71e873d0e8a1e443d1802916a63cfc0088b5680531d143d1873d0f86007c5aa80170002002c5ad8003019230e461f85d516ce2d9434982dd10aa0a445ab8a3f18ce1c1430b86588043007c7d88b54803f000405680071692000c0648005164603b45af801380263ed200bc001015a001c5a48003019202e405b800516460c3c00b8b51003e03a45a6815304161e3200fc001061e005c5a8801f08962d8c237800b16b602b40038b4900060324059800516462d5407782450bd61e342738e92803f001c5a48003000a2c8c5af8e8f01da2d344178b54802f0c3c0058b5b015a001c5a48003019200145918b4f00262d7c74780ed169a2d540a98251006633340338e850f4607d45b2801f16ce2e7400b804916c5007e001801316be03b45aa8e8f169a002c5ad869308b221545b18fb716ad004e0058b5b000a2c8c225844d16c62d9c2f780288017001c5a48003000a112422b845516be3a3c004cb67002e2d8a000c15d000e2d240028b2302b2001c5a4800900ca002401087450f461cf43c88007169206d45b181ad1696002c01d8b510002004c5aa8003002a3a3c5a7801f16a607d474f82fb03420aa200fc003019239e400f86170d1a1a5473f8b66802307c467d40098016000400880028003001c5a48003019202dc0028b23001e01cc03880a3000200245a98b4b00be0d4439e875b1b4e04ca01dc00716922cc45a781ef00761cf46548315042900ee5a78005164600c4598803a8043000c064800519a5004e0038b49000603a45a681a7002303240028b23009a322a005c0071692000c064800516462d5c0d9801116aa03a45a6815300162d441d885fa8017001c5a480051646000c0088b5501d22d340a9800b16ae)) (q (ReplayFast.packedGroup 6 0x1cb413982cb0cd619bc14e86bf001e00841158f730bce02b42ca81dd160a15bc10b41dd8d7e198c1ad8e27056a02a2010c00f03e20b2c337866b0dc209845828322801f0a740f8848f05a607c4028827305960a7400782bf18ae1cb4336866f091e077435f86630b3a02a40108c731a8612ac256842519de150a129c01d04a50afe0f882cb053a19b4337848f0cd61b8413082bf05a70d243808308857f123c3968cc906521354354426183e209cc14e86e106b6097c1bc82be84bf0ca45748f42801f19bc336848f04c2168c1698d73001e3dcc5d440ad891e097c056840b080601041ce8e8285a7123c130840b00de329a165c1f1091e0b2671783090539085e10b8324857f0c9c15bc14501f20c2a15ac539065d09ce24783e70a46102c201825f00de02b40208d7704e50ace35a85bb09860abe08f82ca853b014456442798d6a17a428242698e5a1cd2130c72d1e7203fe24a86a8815b1cb424480ff015a0a7204bc6f90d4501460f8809704520144084866f04c215ec06382770591098615586b5045204241f385a514ba098413b806904d105be1758d62812f07c41148109055e025c2478a130dc221ac135806b1571042633683e50bed025e159809703e20ad40b78109140905be11486e118ae0c9c0b7832282131b04114890d1406237c5008561021225740e88c8113be203440483670fee30ec13c42b5856a0ace18181f10dc208a468f8a230c6e220a084c6e1057e042475742798452052c2b0864910e20f3c5d4812d09c1025e0f882af04f208a415a82b31406025c50242b594220ace62b82b284f30c0c13c416f838e328c1c5816f0cde284c1fb8870855f0ad415b8c87070609dc0b7427984521b9c19d8a8f1242025c48f41f1855e17fc3038a87055e07c415786071112283462b8278812f126c2b0850f0dc20b4c008832706ce04b404b42d38d821b8458185f5079e192426e87f91e090b3e11482b704d50b3616382688597045c01542c980d605ba15fc6bd093e225c2ac83c107720ecc0158e810b7202fa15ec06904d50aee32b8d32855f0abc15ccc5714450ade15a82290dc201ac19183270702373a157ca7f0c1a267c15782798dc208a4159832307020e0c13c82b587ca19f443842b384521b841918327038e328c133418781f2061a157ca7f0c0629ea156cab715ad0aae1148934813b02744494273894e09ca151c0fb0245065e28f8196853f15b40db429d8e5a12242a985a8852b19dc77384631c010a3e25d8e5285172fcc38d42898db209d435b42819ece055a13fc0b90186078213ecae901b909e6133875304d5026606f809880ab01547ae41f580aa07d2019c0550065042602a81088193015406440ad80aa02b213bc0550e3d027602a809c83bb01540ee427580aa286a139c0551439028602a80a080b7015402d400f80aa003a138c0550d4d098e02a8e2a84c301541f4425f80aa38fa0efc05503bd097602a8aa080bf015402f412180aa0482099c0550265096e02a839e84b30154763425380aa2daa128c0551d35093602a8d4c84930154629424780aa3152063c055018d090e02a847e80570154015421d80aa128a055c0ab064907e645c80cf95d20c92066c49b0a161fba038c0550e4a199420f8071043a07e4067827d1a9a31e406641f98cca107c0388f0103f21ac41658064843b015406280b901860872120c6650e4a345c38c86b30d621b742a08e6f17f508fe37d83088107015436e8ee31b7e1c6203ac0551b5e060471b841f06a201d43178c53091a020c748423b84760d446d7423b883e005431785b91b6508d671b8e7b0d6a153420f80151c8e150a119c6b7045f01542df421d8842033208cc5b90cea18b2089c0550232044a079c72d01e5086e1158a26843303e40a24217956605120e0c1c111b62efa10ac49b09bd084e2a58e4880b30d9404882a880ab016402a826b00e62232105c31306222f020dec1bd181d08261288b3c840f0efc2958c710df2396a0fec6b11c610626086818882ef0e0c2c14037886200dc1c981770f8a0eb20f8c6e70c0e07c2019c96f1cf900b6019802c83eb1adc25684ab005507ce4c6899306d226a20f8ca7f1522182c4d241e981f233cc0a241e784aa3c8a0dfc5a9037e16820f1c929067628320edc15902a22caa0b0cb8702c22cba0ecc06b04dd075e37d8e2f0d4603b467c41d383020a220e0c31517e906f618a8bca8377015401f8eb2837305f42bd8e5c808301041e641b7894a13fa088c04911da044448940d7893e12b409140d581ae03520dac72d0aa61224354843f01be06c20d9c725182906c621f8d2b087506be0d78a9b0c8e27a20d7c6450c86276a0d6c9e90c762b1a0d5c6450c86270205bc6fb016d06a620f8e0081470ee405140b785d63d2c35183650df6174c3548895016d069e5198643145506963c1820683471bec35441a185d6174c35188951e961aa405bc0e1016d053e1c582c5029d067e6fc82a2833718d431c8a1483331b8c64a8e42832f12747314193913628120c1cc6f030503de0f2807b01ee18dc0c9892281ef049450580f711d62e3a0c9c12510f22e3c0e8896a83230df44ae418b82e618f40b44173934a283419b8928816337cc72140258dc6129438086ff0df615e4697818b0e3a02c41c1853f1be60ea444386230306391401285e50f6a) (ReplayFast.packedGroup 6 0x9c05f41d38fda12dc34d41c380be174409f810e83771aec03641b7827e01b20dac231154a227a0c7c5b70462004206fcd4b01be2bd20c6cf0d001d003600688bc825f08ac0fa41138d62098c07c813d16ea0c2c37d81130022322414a814e82272a940eb410f8d6204061938325112a2b2a033c10f0b090186246847d018d003e0f8810100ce1cb400786dd0ae605fc13b8061022604ba0c4cc6d14ad05fe36e83830aea1c720b2c92506762822007c1f100ce04040b7811302ca07c4033800f0226288c3968b96801f044c0f88067020205bc00781650096107c0da4165938e191c527404b8e5a09a4244804b0369054e2428557121e0ee479481399bf60632033c1f100ce028c0898725020229f431c87b11e52293a097c92306760c24503406183460184249827081471b74392866500ca023c350406782ca019c08989230146063c5568a0681470cec50388190f62271c53e86470a96028c52740cd949e248c19d8a071032191c4e34067822629bc0898a830226054c5108139001e07c434686e7124622c44568a5b14c60cec2b0849b140e206403389c7148203344b583631ce21fbc083880d10b239942c98591025e191c1b6836b03aa0aea066c18918f63202033c49b0ac21b0c5ba835b020e033473588590fd6052c3fa806682a7054c0b2c1130571054e08986f7022629bc09c811315061b0c08081f112460cec5038ddd1032271c491896b03a212940a9855d13be1ec4323836714fa293c7218df31b5d054e25286bf15e21b8c0b28e43064e06dc722822507ea32bc78b81530d5639720b2cdf30d3e0c2209cc113001e29ea089c5ff001e24942ff800f0676282440c86451391042612686a88203003c0808a7b0c0a267a080c5ff0c16268206bcbe908ca02ae24f854b012f055c07d854480a302d44c040138cc61a82007c29d001e1b8404b800f00a2004a047c38307020102028c6e100a21ad406b83fb1c99004e00786e100a202ac009829d001e07c4080866b011d040635a85bb0b72035c1e083b904ea2564719854b0a8a27f40c08c7c8157003c3708051001e1ad406b83b90155035e2a584c68157003c35a80130b7216ec4ac86e10a9615140558e4c80270a7400786e10026025e08f811704ea0142009c00f03e23b7400986bd0dc2127c5f481370a96014426381c313fa16e41e083b904b62ba47b381d3192d004e00786e100a20a7400785bd0b760abc0f880130f66179c047ce2f0615004e00786e10026014635e849f0d6d004e00985e70021004e14e800f0dc2023c115801307ea0fec2f986b50b760abc04b84c6802707c4370800f053a023c1158051002617cc2dd82b3055e025e380830a80271b84047822d008208ac1f083ef0bd20abc03784c900262b9c04b408f8bea17dc35a85bd0b760abc3a683ef098901be35e821d1d0101062408493018d00862598856801f01440f8800f090219b471783091591003e00786e7011e14bc020822b00a21b840f8802101ae29b435f81008043003c0478041045a008437081f1092601bc06381c90649023e028808f042e2b22047c08f008207c42f382c8811f010411680210dc207c424980c70282072c19240418042003c0f88041011e046c00f408f990e29342c2406f803e072c1c080c6808307c437083e70bee2c0c337857b018e124c19383e7027e13a403782748043003c02886e103e21b9c010852f0082120433683e50212035c2f94041801e1b9c010852f03e20144370808f053a1afc020822b01ae04060808f7300de07d2080c6bf0dc207c42f98e2f07c20c2c52b81bb0056011c206404183e2003c3738021053a0404028852f011e1afc02086e1055901063378edd0d6a16ec2f2840b080601bc6c4804104ea329c07286a90df210fc101818115d232bc5d4410183e21b8468f829d011e0144010800f0dce14bc2fa8e2f0d4a040419385bd056e2b9c09e826104e9040637085f50d6a1a947178d1f0d7e097c1bc83770ea6093420689d7030209d4023830a81af17a42f3840b00de1ff4352408f80a21b840f88493053a1afc04785b915ee198c55d8d1f0d6e04e410d853302ca07d46218361061637040bf408f853a07c42498485001e1b9c010852f1dba014437081dd04f208b411580c7056a023c7b98113195e253406b810082271afc19281f515d20074080c1eb06121c042a140d7803a09ca047c22b045a1afc0f88edd00a21b842f986b707c2023c0808caf057e2e6c130811301ad0afe17880970a85040637085f3011e0f8435f81f10d6e08ac116805118820c94080802b0a8609841788096856b02b47b04273873a09ca13cc1dd03e2124c37085f50cde2af20eec29d03e2124c242800f0dce00842978edd00a21b842de81dd052a17a42f3827904ea09840eb8308852b004419381c71b0e328c57982b684f300646bb8273994e1022130c3610616010c17241dd8dc202b47a8825f1ec204e20bfc043055102b61bb80ac82cb388c0bf837903ae0d52056c379018d00860f880510dc20f9c2d28021015a12041f5866d02120a5471786a50b7a13ec13c827515c21a8437c816501160b92056c0ad03e20a740ee85e7042f1afc57841dd87ce08b405e86b514ba031c2498e2f061102b60f8805100420f9c76e86e10bee2c0c33786b514ba2c32010cc571591003e02886e103e2)))) (q (q (q (ReplayFast.packedGroup 6 0x70a047c607011d02f61f380bd043b001c20341eb843a07aa136c22f0cc629da134c07f121218ec4a74163978e05545ef415982b2058c0aa8b2e82b32ed40ac8b3284c32f44472425f929627dc48b4157804e152c211815684b7030405a82f681ff03fc4b84245979605545f24209884602aa001c2870005080e470854084030804320863f0c7a2752100c20113ce191c54c42018c8619144ec41ff8b6205120cfcbf102aa2f320cbc5570881000e001862c831308bc3164127824e2cb459c82451801049e605820917ed0316023812e803b009c00e8122803f072c00f80c5071d0476247872d0ebe06fc6f140d3893e034c1cd854481af1b0c3628a64817f3c3405f40d3893e2afc5f4407f81ae049c48a812701a61464516811d01a6146c28981270a0e28bc51881971b7a0ecc03f411d81a6146428981270a0e28bc516811d05d9049e19a819f024d034e0c489150312034c19e898c8313034c1998af8826708044c481ff1365034e0698a3701a6067c31d89ba81a7034c10141118312048a069c19f01a625fa06fc97317e1034e09982ed01a6174c1d5810f01be1b1c45280110dd6210c31d87ed138623fc2fc895480930444024893c826704cc069425191fe0cec4d940d385da2064069424d858608da0f3c89914dd05fe2448c4e828700c40f3413b8a9a050a075c0eb027504ae393817e815f153405740c9894a0322042c4a5010901ee0b88637113201ea08ec11d1e31035e4938335146d030e0558425018604ac06b422385c6099a10dc0470799043e40c810e840b057432289be83d707ac2a84203866a249a0f5c3c107660abc10e8e3281c7088c133826b03f60b0403582f680ff15b46f580e300fe10920eec335147107366118b451862301c5c08c25006217645f141c3870e07940e641bb8bee1d342fa83ef1489008e175827a8023004440c802281170d94045820483433c343da80be833f2064176419b91b209b2099c05f003204cc176418d95c603ca06ec00f01ba17fc4fd40dd801e037451a4139890a36f42ab83b90272243a0b6cdfb115d008e01187b501a5049e31d88fe821f3c3406940ff866a2592069c0d30f6229f2077c9a30c76260a06fc9d105d6342a06ec335124902fe17580b70ba60684154872501bd023e51c833512510046176800f801e22940078f4b0022003c184830d1bba311c023812301f6174435a87010f6a376203fc27f0b45004603f808f002203fc0c681bb03d5020e09e8324807b02e417b4011802200f400780538ba216d405f805e80230634041803d001e174c2e8807f00220dec1c087f10dce0e0c029802d0a5e023c0f2805f0dda03bc1748d4b021e1b7406e832681df067c13740dd8d6a0ba407780c70df61c042be816d0e3100f63da800e8023003c2e985d1011e2254093808300a61b9c016852f031a01fc36e8b0900222ba41128ef105161be437d80dd03ca1ed4077826f054200f44f140ef9ade03bc6a58f4681df02e407680ee824f003c2e885d3024e2c22041c08f00fe1c94041867103360e0c0ef82770745066e03f800f0ba2023c39286dd0e3a020c1d28b090392077a07fc72702fe1b740e3857301fe031a0c6c07f059e023e0c6808e825f295c091408f811e04ba0c7c19b1415023e03f8ac9001e020c33881c70e4a12d402986e7031e0e0c04787170d521d4c12882d301dd020e39286a101061a8a0c7c07f001e12d42e881c7031d014e03f80530612315c6ee802480a7014c0e1821b03d5070e0e1820300fd03a60ee80e8843701fc36e800f0d7616c41f386191e0608ac12c8eca80a7086c02981bb86762494301892882031ad40364053843601fc36e800f0e4a05dc09a81c7018e010477082ef01ca06ec1e181010d7604fc131889d09e2014a0ddc5cf081a101c35a84ed0375086e00785b105560ce2101c72502ee04d40e383a5018d03fe13b80fe838f0e043398baa80ff003c452807e822b087426040e1878a045402f407f801e3d2c007807f061a0c242e8870100be1ed407d8d3880ff071c03f86030406282203fc00f01c201fc62b830d1bba0c242e88e390e021ad46238047024603ec07c8b09064e089410bcb050a8101fe03f8a0d038f0cec10b81c70406180c49242179e96003a101c0e100fe003c3708229090e3c0c2358e4f10d603820f8c5230dc6017c09f829e83d728343018a0883bb18d432089ea838f01fc444412f825e071a02bc05703e9038603f80e1025e01fc07081c783ba26920a2c6b10d6a1aec03680f9028a03040e3818e83bb180c4d040ef8a5e03ba097c60d0c0a2a1a074cacd0c7627b2070c00f00fe03842d886e10d760ab400786e10b621aec07483c3025d03a6765800e81c316c437083e71e0608ac2e7825901c203a42d2406f8b620f2c03741d791162802089c3bd0c72220a03fc00f1e96003c02f80270f6a02fc03f40e18d7616cc30c407f831a01fc00787b50226174c1758f4b016e0aa406fc0e101bd044e007805f0f6a044c2e88f4b06120c3435a870101f63762089c00f0f6a044a0c3cd8715e5043e087819082271b9c48d81130c8e26ca089c33b164d01fe0078f4b00fd043e574818680ff2b2462b8ac9001e174c1e181330f6a22540c6810f17360d84172807f01bd043e007818d1592070c2e983c3112a1744089810e8387003c0c681c283ab) (ReplayFast.packedGroup 6 0x1fc00386e30612377462b830d01ba00f435f80970e022bc404286230081025e6ee83271a1202a2020c701094a089471780e31c860504020400780fe0374003830d022e047c11783090e02377462b849f02ae0abc11081fb0506038c5608321039237cc5f4400780fe0c243808ddd18ae0c3406e803d0036007404b821b000e006401f826b044a026c07f862d0d6a038c5848df31f0e150204dc6fb1c5e172c04f400780fe0c346ee812301f203f462b801b012e026c18487010df6037401e800f1cea0454003862d00b71ac45848327044a038a003c6e7016603ac2ae8649000e0e94004805b071215bc4e280de822b01fc1848701061a37740918e7501f21bec62b80dd007a045419081cb029d04561868ddd02460c243808e75003a374410d801b0df600f404fc407013e1aa207fc00704dd025e6218c6915da025c19040e3995e085a06ec03d014601fe01e801306121c0403f82410afe15f413b81b281530c8c1868c57194602a2064c13b0b862bc2050c01901fa04fc0508e4303322c12054c327012f31441324093845e3b62047c02b076e0e9c0cb8d5d1c29021e2d685e280d302bc1864025804a0c2201ec03d0c82191453f403d939a18f44e3403b8ab6107c04380c8806f2a04018c645139d004e186801300760c241ad838706c20d8c38086fb006e011c07183a5012600c44528f4b0ba22254151812300fe02f412680f914760fcc01e8501022900c61848363006e011c1b086fb00760e9404980e300260d6c1c387010062007400d82a302460f3405e824d01f20ff46cc803d036238bc0f28205041e03fc0e1802c80630c241b18037008e0d8437d803b074a024c071801306b60e1c38084bf077205740f2820500620ff403480dd035d01a65f28b83185e30ac0b3858f125e239a018c30906b60d8c1b08013006e038c1dc87010076057410281e5076612f425f80470df60e9404983870d7e0c0c11c826b049a09bc61c8c8303ee087c0f686e50062023c24083ef0d3a18b4212826900d20732047c40b1c5e0f8c1a5805b0d1500c65a38be5181230740a180311d7a069439f406982ce3de201bc309002600ec1ad836106c61c0435f8189003600dc37a8d6301e6093408e83c700d2148c0bf81230dca03f40978887012d00de18483630312006c00e803b0ba6041c009835b06c21c04126873b00d23144151812301fa00dc0548d6b0802110c0474037849a1cec37d83a503ca174c1c38701035a1bbc6b583f90802218c2218237050e0814122803704f209ca01bc1e502c606ac0f281e717b62db45ea8bdd0bba00da0d6c73b03ca0e1c10281ad005a14bc07f41ad8e021bec0dd81ad07ee140439981b9008106b638081ac83771c0420081ad9c5e06e402d4189861200ec2e983610312228c05441898612047c1b0803b022e004c38086bf119206240dd88a3035906ee37d86a108022dc20d6c8c916e212ec136418984de09ac1178c390c6206246fd821c833f048c07e808e80270c3418486fb18ea004c01d836106c60d6c00d8f0d0152198c57b8aed15e505766b185290239004e18486fb0e020d6c1b0803b002622fc63a80a980fe06b2009c5b90cc62bdc0098c43037500f603583ff07fa02a201dc03b061200f418680e38df631342958c7506c6006c05ec3ff049900f6184803d00fe0d84453403d861200ec01e8f4b061a0d6c1b18047003a02bc1e6403d80760c241b083b9077e080201dc30906c200f41ad803b0df6313429586f10d660d8c63a8701061a007400d824d0e7601a420084430246023e73a8959012d00f601d83090df6313429586f10d620d8c1b08c7506b600f4035808e813b02740af8155170d02765c581511769023e05e830d0036057201ec03d0c5a310c135403b861a023c1848c4706c20d8c04e873b00760802054c1bf03c216a204ec309013a0d8c0ed8f53011d0276184809d06c2311c03b409d8612023c18685b906c20d8c1ad86bf01c602740cf806900d6048c0ec80bd01fa02a4133419f8b7209ac13782271886096c121862d0bde101a04ec11f03d5023e1848c4706c201dc1868309188e0d6c1c3836106c602740cf8205011e077439d8069054604560f2802d01ff09845e880fe811f0c241b18361188e067c04e870103ba1cec628808f0a020fdc08a408f86120d8c0ee819f003601ac1ad8361011e057405e41dd833e0c24047836303b7006c126419f96e20276184808f188e0d841b18701013a006c126873b080204562218200817b07643168c4304cd027635f8521023e045c25d86e50465023e1868309188e0d8403b8309188e0d841b1835b0e021afc2dc80e3017a04540cf8c5103ca01a404e802d011d076657782f6833f1034137840904b62bbc41b4115823e045205ec30906c216e407186bf033e02f4034809d0a5d02f62dc826f017a14ba0cfc30906c216e4071836306b60824157419b818e09dc0ec416183b605820aec19b153a099a047c38702ba002c047892a82bb0e1c0cf815d04be2f220aeca3b02ba181c0ee408f811e30ba122c245183a09ec75e890084f72e0c6158431184106b64f881ac84bf05545f0419b858e0bda01ec03d05a20b3201ec689007a066a04ac095054106b603f81ac849b09bc126826a811f023c12f42798c8a24c2139c90b1206241c732890484e3037461e41c38af6)) (q (ReplayFast.packedGroup 6 0x246c31e8a91090a00d41d584031bf601dc217806c806b01ec17f8a0e8023001c01a80070022022401c80330c86246c4878485077237ec203806b012612144878419015a2e9c0328138806b36f404b4011811200e403380110046024a008c03300ce1b7404481c70b8a028c35e8007093e00d4020801100ea01440be8182806b03c424f80350335019e01c80070c6e190c5468067123500ce01c80890066024e31b8a8c811300e4042c63d15210086010814a80f7126c366883880ab152c03d40518a96127c0788280802b38dc78080151b5e01440e2805480f7127c101403980f6001c01c8085067a021e3228982810b191447f404b8096217a03dc0390c8a094203bc3ab18c901862e281328073206403b80390dce29b4030822905562ebc09f82bd04e901860c9800f0dce059403d81d70c86145448d8edb1092205404486c300721b8c3738a6d001e0bac0308485151e1a943248c3d1a3a021a03dc0391b7a01ea01cc03900ef1b9c536816f011100e601c86e714da08a404486e714da0bac133403982ca003c0498edb1092205442187ed102616b406b86e714da0a442e280770a5e075c321891b01120bac7948485183e1be439286a5186e03640428a8f0c920eac13880870b9a12dc15881ef007101de3738a6d011201dc79487250c6e019c02340978c86246a049c8d303250216042843a80c305dc0e381350e4a01840844091844a088a047c151042902362e2863d118d022631e81e28107031c1c1808280cb0d7c0468065076e1074217408181220d942ad8c45033a03ec580406580ca0482033ce590a52019a032c28506a5005e20f8017174e1ad40324067883e127c6de83b9026e36bc0e2806680f7007403d80cc80ff267c19e892280f7190c03b800712fa265a03bc6430dce246a03ac54b01a501c60fe820680db12bc07b406580ea08ec11a404d8d9603d2023c883141500762e983c31e96011c2e888950d621aec0ea801c808f00240268f4b0dce01940c780471111019605f8a6c809b3d2c00486e70226246a023c18f067618d431f893280830044109403783922fa2008c04d0185002640c8ddd1e1a315c2e9807b00ca2294373800500220f0c1dd8ec5006e141c0238041112a0a34004830d0142048a004c005000e2784016818d0011011e03d88a5006e1aec02389dc806f0eec1da83c3075601ec03288a50dce001400380111e9601042e8806d006e3b3c42181d3020e098c185813f0df61c040b5807f0aee2182036c07b000e17440a2830c80cb3d2c00380ee808f1b8c055830c80830cf404040378dce001400389a90dce001419e892c80233d2c00840258126269a002cddd0009007613181f4800b315c04b8025012e1b74002837b06b607e2002c09700ee071c18680070082006c002811b04610016186809700ee1b740028c87070600da002c819061a010404b80770dba1afc00e84850f6a01c408880470086001200ec0970dba0c34020801b011e02cc03b80070d7e022400e806517f60e0c35a821900d90076186801d043614bc04b81c70dba001c35f8111007e03c405489b905e203b42024089861a025c36e80070d7e07fc1564077813e01041868097000e030405c822d015e24ec03b8361011101de35f80970dba0c34020809f018202ec05780768167025c059830c8183206405c809f1886046437640b9903202e205dc5b1018a173a05cc097013e0c34020801b0dba001c179808f017214bc05481e910bd02e6095821910bd023e1438c69011d02ce36e812b006d023e0478328815716cc0628dc8813f025c186804100361b74003809f04622b2c06082190649027e1868007012e1b7435f809f01fa03e4036409f8176025a047c0c10431010640c86bf012e0c3402082530dba023c35a82af04560ab2047c041061a047c08b86bf0511010604b808f061a047c08b86bf013e3214020409f823e025c36e84a1097a027a047c6bf012e0c3425d811f022e010436e811f022e1afc18480bb1906023a020c6dd00821b7411940a9805a0794093895113062f4c5eb829317b1027e6ce80070d7e329c05c80e7139502266c282a701120be204dcafd14cd024e0498a90812f001c533807b92f601ea049c2d7139d02166fd840280ff0a94212407b800e2bea025c0f915ad004e4e786411521001e003801318c6001e40c8006806f086419340238cca1c2a003c007006e1ed46ee80230096004e0098069847e10da025c04b10323d2c00380368007088411280028097001c40c85aa8083030c1d380aa8047318c0208007009616ac1b080228097001c54f404198c63d2c0038a810c862952003c819000d00d62bf8174800f001c3da8007188e0c340238ddd006a0c243808c57008200740cf4041877e001a01acf4b000f00f4003810f0236004c019c6e10452347a003cc57007a00d40198ddd008200d4003807f0d7e0c3400d80c8808300f401a803313ba00f401a800700fe01043968d6301e60bbc0348b97009501a609581de8083001c03f800f0dce14bc6ee81e500f62fc201ac007006900ce5568138800f00f403f800700d236f46ee8309061a1afc020848500361b8c38080850c4600cc06287f280d3001c18486fb1bba00f40a980071bba315c03440858e021bec21f83c71b3101062428e2e800f01fc18680070082047c08b80928083) (ReplayFast.packedGroup 6 0xcac4864017841606f2008c0070021003e00780118002026a007c1cf0002059c0af8011194e00fc04e800f173d00460aa80011b12073c05a80e501ce00441ff800f02c62efc5b48bc3178a0a6412784310a5a25444c18059132d0046000815502ce057c5e48c9f173d003e2938149028e02d46e5400d80021722004c5090ac2126c0a58a2510ae21743f6880f029a3aea002c8ff05ae24a2001c98d0262266a000c0011e1a003a000c001001e206400186e3000e0c2400486fb1cc2001444a81b5006500260008003001e206400382f3061a0c2462b8ddd00121c040088005139e00947af801b001a37242e7828d01aa1a0400e8c051832010c14b8b7e8023257c001400f80060004003801112be003a009cc630009000e0098001002e000c02586e10b621afc1158056802f004400080030dc2001c016800e800700046ee80130002000c00b80071c7200a200bc007077e00e2009c30d0001000e00080070022000c007c07f1501000e00386bf0dae01041868017022e2b5c18481f70df60a3c35b400180060004007400d80320962001c00100063984536400380062254001800114da00d436b800d1d960eac63186f300a2141c037802312be0fc400986d30c920082006c001006a05cc53686d700061aec006895f00e2004c0118c630936142402885610c9e2894010812d075604042e7401d8d761ad42da86e3036e00aa00cc13f004e06641184003800200440b440018002007417580030062022c00c85d10ba6098c13783ff07e62c3a018c001003a00647a581a0803300747308018803b00c400e80650063000c018803712be3d2c54f40378f6a00c60088a8112be000a013c6e314a1000e001801d00ca000e0138003000217442db85d305d602dc15480450b6a00ac7a587b503aa02fa013c0031cc200f200ec7b50039000e00186f5004e1ed47a5801d153d009e00186f5003300440ad4003800600c47a587b500a5000e008815b0062000400884371186274c5378a7f0e46141c00c8003039e11bc2388a4f01023a8a001c0110dce29bc531802714fe2a0c2b0804d006e0d9c0014031800200ec018801d0ba63d2c02f83bf024a2a7c2e886b10d6a02442e983c31e961aec21b89d30df60ffc04a826b091601840528351020900ee3da80318022288c5378a6303ce009c00c8c6302b5009e283851113a6252a00cc01114c62a0c3658a6f0ac229fc4ef859306ce202461d8969000721ac53d4001800209443738055000200443da8a228003000400780028027266c5018337123d003e3958a6c801b00ec4d040018002000c0f8800e8003003c00980030e5a0064395805f1ac6123c1d280f300020034769824704920724585400d84ba05e2000c00d0001004e001872b0025000648d89cf032204944ab800080332294007c00300221bd4540400d8eea0032000c07900021cec04c826e801b120c08183bb02da313a001c00d000629b2006c049032600340188725038e1b7402d8066801b0124007800300ce00343718f0d1e96017c09f8e43064e0d9c1068a8f02ca011c068865310b500360018a8f0092019c018800d00be01a40138019112a003c501850f0ac222ec42988450c920a6c1b3846f184e036c71782871a0e2c2a006c003151e0124033805f001a01a635d86e1045216c455b400d801e01a40068129108621043fa86c10676059448e891f0792126c2b088bb060a13742ef883480d30cec1df8165123e372445d8653008d00c60338f4b0061019e02480658022288a02dc3a500be042c0414049800601244e7805b1b9218ec546405b87760156323891a8093000c01ec011150100de2c88e670e5d000e6318002804701544cc400392be398400180230dae10dc02f8f4b02f600dc1928c7d02f100de37d86f904fa04f410c403192fe22aa011ce610079000e01e8f0d000605cc32080371305000e4af80030dae00f421b86fb00c20de437c805f095a0604101400392be00f444a81e50dae1ae4011812500be0064018804900b616cc00182ac80b725fc0b84049972607d42d9868101d222145ca868f0ca62a2a018c8e30c820122011c4370df200c435a802300b500c64e980310b9d01860678354809f1a045ca403983fe173a018c6d70d7212e435b401180222064018403398ae0c241918327009e2b940c381a2806300cc01c803080971b84025401180660044536405594020cdc48e40338066206436b80110b8a397c0c540519352294c508403b924a0cdc504403380661b5c72f8069007501066ee8029061900ee00882f302e6021c01b860905ae300a01bc821136500d64ce8a05066e2482019c6d700220184016cf5b061100a600d8017802e2b2c2fe8ad6802f0c941918029043100460088e61002e0232011cae9006e015200bc01118c600444af80110dea008c0088e61000e005c4e98507005a00cc31e8a930d9229d45348a0d0936158477f87eb0fda1fd44058bb0806718f4543402d8c7a24a2011c0111cc2274c295863d14bd005e36b86b9045216e4156401180720044044816f006100460088039012600e400386431236191400b89ce802300e404980390022001c321891b00460212008c039012600e40198011005a021401a848501b612942a6803b1b5e038c0584035800e025a016c0071512292453085ad0b8a29ac016852f0c86))) (q (q (ReplayFast.packedGroup 5 0xc00e8019000e009c0078bb51ab639c40f24027801a007400c800502c2056459781e5030a0d8c0ca8b69005e032c031873f069a1d2c013863f00f900760008013000e315c00e40299b560c32013c007134900860048928803f247c00280270011007600281f2802f005c004891c802f001c00289988017318c006400580620c2401883610472000400b8dff0062007c00d8f510042007400a8331001623fc0028bff182609545bc8d8916810086018801d047200ac184401f802a0cc401480131219005e00a8017062208f4125801d04722e240398c09058a3cda00bc01700ba2cda00bc015066200a44868013003e2cfc00a83310472000400b8d6d16ea0e1c0058c0e802f004c00f80150002006c00b401f966e003400a8331005224346318257003a005411c800118ae2e241c380e505e607041b0882b06150076006801506620084491837f124a18040188013125a1ca40008019003a313437886d5123e158462b801e80430084006403180520024486402b86c20bca014c2390055008639480208023002400840219c721bc2004c00d005235ac2958021002a0cb400680291cbe1b4450886d5140615843948a0109360024357803080530054196800d141a00cc6318a1100521924326864f141606a4504402980420054196800d18c628444af8a030ac204c40148033144a002424c8ed5140100ce00a832d141a18fc4ff40318a221b3a00fc00711e208447608c11003e029c00b402b80020caa014c507002a0cb400688b5004214445018331004f001c4cd40258a560032011c7290019008600c8001119e007400c8a04803b00644908007002a00644f2401580320004518801d004200ac0068023003a006400080250e521bc435986b109961c140d38637002a28da012c0010c7a28e2011c00d18c6009a00ec01d000200346318023004e00940708ddd145a27e428b802d145e15843658f5700621fb40aa8eac804f000451e4025804a00045154025801a0074000802502aa059c0138029000227e400685610d9600c40388a2c806326d47ab402780022064013402d92be0032012c02500570034000802992be28ba012c00d003a000428885610d96164c405880d0fda1fdc0388a2d011e3aea011c00d00e2009400c81e5001a318c00e8001145628b44b2810d03a2009c40c812500461742013c647137500960068001004a27e440c83010d6216cc3788a370e522312012c00d18c6000400e896503a22294516810d0032079418181250602008e0008a3d0d6216c42d98e5f152e013a010c00114650076000891480331bd4006401180020062006c0110019006e62b83868033) (ReplayFast.packedGroup 2 0x940064005800a002a003c0030012001c01089288017002c496401180060042006c00d0036004e00180090025008631e8922803b0024491401b9c72006a006cd6b0019006e379800c8027248c31e8020801f1b243658a64800f0dfc00640058012000e000800d12be004c00d8029000a001c4788005000e)) (q (ReplayFast.packedGroup 1 0x2f42e94003805a000c00480190016001c002801500062434006800f0a0e0bf4009801b124a16b4011801f1242005c24d883510d9006e001801c8017) (ReplayFast.packedGroup 0 0x100063c34008800d112a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29495 : (runProg 6 (evenMask 217) (s29495,get4 s29495 0) p29495).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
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
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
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
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h28 h32 h54 h64 h69 h76 h82 h89 h96 h100 h109 h116
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s29495 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3754,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z879,(R (R Z5342 u32 32) u96 96),Z879,Z879⟩,⟨(R u100 Z1862 100),(R Z7518 u82 82),(R u100 Z1862 100),(R u100 Z1862 100)⟩,Z2670⟩,⟨⟨Z272,Z4058,Z272,Z272⟩,⟨Z1058,(R (R Z5641 u32 32) u96 96),Z1058,Z1058⟩,(R u100 Z2062 100),Z2872⟩,⟨⟨(R u65 Z428 65),(R Z4773 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1248 57),Z6134,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2239,(R u126 Z3209 126)⟩,⟨⟨(R u109 Z644 109),Z5051,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1597,Z7005,Z1597,Z1597⟩,Z2444,Z3475⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3806,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z945,Z5405,Z945,Z945⟩,⟨(R u109 Z1911 109),(R Z7774 u116 116),(R u109 Z1911 109),(R u109 Z1911 109)⟩,(R Z2745 u61 61)⟩,⟨⟨(R u7 Z306 7),Z4359,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1124 u82 82) u118 118),Z5750,(R (R Z1124 u82 82) u118 118),(R (R Z1124 u82 82) u118 118)⟩,(R u121 Z2117 121),(R (R Z2925 u116 116) u118 118)⟩,⟨⟨(R Z487 u76 76),(R (R (R Z4831 u32 32) u76 76) u96 96),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R Z1388 u89 89) u92 92),Z6690,(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,(R u100 Z2270 100),(R Z3263 u125 125)⟩,⟨⟨Z704,(R (R Z5122 u32 32) u96 96),Z704,Z704⟩,⟨(R u65 Z1698 65),(R Z7143 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2501,Z3548⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3858,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z974,(R (R Z5515 u32 32) u96 96),Z974,Z974⟩,(R Z1975 u118 118),(R u62 (R u54 Z2787 54) 62)⟩,⟨⟨(R u71 Z330 71),Z4541,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1158 71),Z5840,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2183,(R u57 Z3019 57)⟩,⟨⟨Z538,(R Z4869 u76 76),Z538,Z538⟩,⟨(R (R u28 Z1419 28) u32 32),Z6830,(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,(R (R u109 Z2344 109) u125 125),Z3353⟩,⟨⟨(R u71 Z742 71),(R (R Z5236 u32 32) u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1753 100),(R Z7225 u116 116),(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u121 Z2551 121),Z3613⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3911,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u28 Z990 28),(R (R Z5615 u32 32) u96 96),(R u28 Z990 28),(R u28 Z990 28)⟩,(R u71 Z2013 71),Z2851⟩,⟨⟨(R u71 Z364 71),Z4726,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1208 u32 32),Z5962,(R Z1208 u32 32),(R Z1208 u32 32)⟩,Z2214,(R u121 Z3059 121)⟩,⟨⟨(R u28 Z560 28),Z4949,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u126 Z1544 126),Z6897,(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2407,Z3427⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z5275,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R u100 Z1794 100),Z7457,(R u100 Z1794 100),(R u100 Z1794 100)⟩,Z2632,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3758,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z887,(R (R Z5347 u32 32) u96 96),Z887,Z887⟩,⟨(R (R u100 Z1868 100) u116 116),(R (R Z7537 u82 82) u116 116),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,Z2679⟩,⟨⟨Z289,Z4110,Z289,Z289⟩,⟨(R Z1072 u69 69),(R (R Z5645 u32 32) u96 96),(R Z1072 u69 69),(R Z1072 u69 69)⟩,Z2070,Z2876⟩,⟨⟨Z450,(R Z4782 u76 76),Z450,Z450⟩,⟨(R (R (R Z1336 u82 82) u89 89) u92 92),Z6158,(R (R (R Z1336 u82 82) u89 89) u92 92),(R (R (R Z1336 u82 82) u89 89) u92 92)⟩,Z2243,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z654,(R (R Z5075 u32 32) u96 96),Z654,Z654⟩,⟨(R Z1602 u96 96),Z7064,(R Z1602 u96 96),(R Z1602 u96 96)⟩,Z2459,Z3501⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3822,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z952,Z5427,Z952,Z952⟩,⟨Z1925,Z7788,Z1925,Z1925⟩,Z2764⟩,⟨⟨(R u7 Z312 7),(R (R Z4441 u32 32) u96 96),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R Z1128 u82 82) u118 118),Z5772,(R (R Z1128 u82 82) u118 118),(R (R Z1128 u82 82) u118 118)⟩,(R u121 Z2125 121),(R (R Z2930 u116 116) u118 118)⟩,⟨⟨Z491,(R (R (R Z4835 u32 32) u76 76) u96 96),Z491,Z491⟩,⟨(R Z1393 u89 89),(R Z6734 u82 82),(R Z1393 u89 89),(R Z1393 u89 89)⟩,(R u100 Z2279 100),(R u126 Z3301 126)⟩,⟨⟨(R u7 Z713 7),(R (R Z5126 u32 32) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1704 65),Z7164,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2506,Z3583⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3862,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u28 Z978 28),(R (R Z5519 u32 32) u96 96),(R u28 Z978 28),(R u28 Z978 28)⟩,(R u7 Z1984 7),Z2825⟩,⟨⟨Z334,Z4610,Z334,Z334⟩,⟨(R u71 Z1167 71),Z5859,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2188,(R u57 Z3029 57)⟩,⟨⟨(R Z544 u76 76),(R Z4891 u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6884,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u126 (R u109 Z2377 109) 126),Z3372⟩,⟨⟨(R u71 Z749 71),(R (R Z5242 u32 32) u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1757,Z7261,Z1757,Z1757⟩,(R u54 Z2573 54),Z3635⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3951,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R (R Z1019 u82 82) u116 116),(R (R Z5622 u32 32) u96 96),(R (R Z1019 u82 82) u116 116),(R (R Z1019 u82 82) u116 116)⟩,(R u71 Z2021 71),Z2855⟩,⟨⟨(R u71 Z368 71),(R Z4745 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1220,Z6018,Z1220,Z1220⟩,Z2222,(R u28 Z3091 28)⟩,⟨⟨(R u28 Z566 28),(R (R Z4980 u32 32) u96 96),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1566,Z6908,Z1566,Z1566⟩,Z2426,Z3443⟩,⟨⟨(R (R Z809 u76 76) u96 96),Z5301,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1805,Z7464,Z1805,Z1805⟩,Z2655,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3763,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z926,(R (R Z5351 u32 32) u96 96),Z926,Z926⟩,⟨Z1894,(R Z7630 u116 116),Z1894,Z1894⟩,(R Z2690 u36 36)⟩,⟨⟨Z293,Z4179,Z293,Z293⟩,⟨Z1076,(R (R Z5650 u32 32) u96 96),Z1076,Z1076⟩,(R u100 Z2074 100),Z2884⟩,⟨⟨Z459,(R Z4793 u76 76),Z459,Z459⟩,⟨(R u28 Z1346 28),Z6298,(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2249,Z3254⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5100,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1659,Z7079,Z1659,Z1659⟩,(R (R Z2475 u46 46) u64 64),Z3517⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3830,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z966,(R (R Z5436 u32 32) u96 96),Z966,Z966⟩,⟨Z1937,Z7793,Z1937,Z1937⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨(R u7 Z317 7),(R (R Z4447 u32 32) u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1137 7),Z5783,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2151,(R u121 Z2955 121)⟩,⟨⟨Z503,(R Z4853 u76 76),Z503,Z503⟩,⟨(R u28 Z1402 28),Z6760,(R u28 Z1402 28),(R u28 Z1402 28)⟩,(R u109 Z2323 109),Z3318⟩,⟨⟨(R u7 Z720 7),Z5190,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1738 u36 36),Z7171,(R Z1738 u36 36),(R Z1738 u36 36)⟩,(R u121 Z2535 121),Z3594⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3875,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z982,(R (R Z5603 u32 32) u96 96),Z982,Z982⟩,(R u7 Z1992 7),Z2833⟩,⟨⟨(R u7 Z340 7),Z4658,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1174 71),Z5866,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2198,(R u121 Z3045 121)⟩,⟨⟨(R u28 Z549 28),(R (R Z4908 u32 32) u96 96),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1487,Z6888,Z1487,Z1487⟩,(R u126 Z2386 126),Z3384⟩,⟨⟨Z771,(R (R Z5246 u32 32) u96 96),Z771,Z771⟩,⟨Z1779,Z7366,Z1779,Z1779⟩,(R (R (R Z2608 u82 82) u116 116) u118 118),Z3647⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3986 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1023,(R (R Z5633 u32 32) u96 96),Z1023,Z1023⟩,Z2044,Z2859⟩,⟨⟨Z387,(R (R (R Z4755 u32 32) u76 76) u96 96),Z387,Z387⟩,⟨(R Z1229 u96 96),Z6050,(R Z1229 u96 96),(R Z1229 u96 96)⟩,Z2230,(R (R Z3119 u92 92) u116 116)⟩,⟨⟨(R Z621 u45 45),(R (R Z4989 u32 32) u96 96),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R Z1576 u32 32),(R Z6955 u82 82),(R Z1576 u32 32),(R Z1576 u32 32)⟩,Z2433,Z3451⟩,⟨⟨(R u1 Z817 1),Z5308,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1846 100),(R Z7484 u116 116),(R u100 Z1846 100),(R u100 Z1846 100)⟩,Z2659,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3794,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z941,Z5379,Z941,Z941⟩,⟨Z1900,Z7642,Z1900,Z1900⟩,(R u54 Z2720 54)⟩,⟨⟨(R Z297 u69 69),Z4290,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1088,Z5740,Z1088,Z1088⟩,Z2083,Z2897⟩,⟨⟨Z483,(R (R (R Z4813 u32 32) u76 76) u96 96),Z483,Z483⟩,⟨Z1384,Z6338,Z1384,Z1384⟩,Z2258,(R Z3258 u125 125)⟩,⟨⟨Z700,(R (R Z5117 u32 32) u96 96),Z700,Z700⟩,⟨(R u65 Z1689 65),(R (R Z7093 u82 82) u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2487,Z3524⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3839,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z970,(R (R Z5440 u32 32) u96 96),Z970,Z970⟩,Z1963,(R u62 (R u54 Z2780 54) 62)⟩,⟨⟨(R u71 Z322 71),(R (R Z4458 u32 32) u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1145 7),Z5805,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2164,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z518,(R Z4862 u76 76),Z518,Z518⟩,⟨(R u28 Z1409 28),(R Z6802 u82 82),(R u28 Z1409 28),(R u28 Z1409 28)⟩,(R u109 Z2334 109),Z3326⟩,⟨⟨(R u71 Z733 71),Z5204,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1749 100),Z7198,(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u121 Z2544 121),Z3609⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3883,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z986,(R (R Z5608 u32 32) u96 96),Z986,Z986⟩,(R u7 Z1997 7),Z2847⟩,⟨⟨(R u7 Z344 7),Z4678,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1203 u32 32),Z5871,(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2207,(R u121 Z3055 121)⟩,⟨⟨(R u28 Z554 28),Z4937,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R (R Z1499 u89 89) u125 125),Z6893,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,(R u126 Z2393 126),Z3390⟩,⟨⟨Z780,Z5265,Z780,Z780⟩,⟨(R Z1789 u36 36),Z7440,(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2619,Z3665⟩⟩,⟨⟨⟨Z267,(R Z4010 u76 76),Z267,Z267⟩,⟨Z1049,(R (R Z5637 u32 32) u96 96),Z1049,Z1049⟩,(R Z2056 u36 36),Z2864⟩,⟨⟨(R u65 Z415 65),(R Z4765 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1233 u96 96),Z6090,(R Z1233 u96 96),(R Z1233 u96 96)⟩,Z2235,(R u126 Z3202 126)⟩,⟨⟨(R u109 Z632 109),Z5018,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1591,Z6983,Z1591,Z1591⟩,(R u109 Z2439 109),Z3469⟩,⟨⟨(R u65 Z856 65),(R (R Z5314 u32 32) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1853 100),(R (R Z7499 u82 82) u116 116),(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R Z2663 u116 116),Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3755,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z881,(R (R Z5343 u32 32) u96 96),Z881,Z881⟩,⟨(R (R u100 Z1865 100) u116 116),(R (R Z7520 u82 82) u116 116),(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,Z2671⟩,⟨⟨Z286,Z4062,Z286,Z286⟩,⟨Z1062,(R (R Z5642 u32 32) u96 96),Z1062,Z1062⟩,(R u100 Z2067 100),Z2873⟩,⟨⟨(R u65 Z431 65),(R Z4774 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1288,Z6138,Z1288,Z1288⟩,Z2240,(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,⟨⟨(R Z646 u69 69),(R (R Z5060 u32 32) u96 96),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1598,(R Z7007 u116 116),Z1598,Z1598⟩,Z2446,Z3489⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3809,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z947,Z5409,Z947,Z947⟩,⟨(R u109 Z1914 109),Z7778,(R u109 Z1914 109),(R u109 Z1914 109)⟩,Z2757⟩,⟨⟨(R u7 Z308 7),(R (R Z4371 u32 32) u96 96),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1125 u82 82) u118 118),Z5754,(R (R Z1125 u82 82) u118 118),(R (R Z1125 u82 82) u118 118)⟩,(R u121 Z2119 121),(R (R Z2926 u116 116) u118 118)⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4832 u32 32) u76 76) u96 96),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1389 u89 89) u92 92),Z6713,(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,(R u100 Z2273 100),(R u126 Z3291 126)⟩,⟨⟨Z705,(R (R Z5123 u32 32) u96 96),Z705,Z705⟩,⟨(R u65 Z1700 65),Z7157,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2502,Z3550⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3859,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u28 Z975 28),(R (R Z5516 u32 32) u96 96),(R u28 Z975 28),(R u28 Z975 28)⟩,(R Z1976 u118 118),(R u62 (R u54 Z2789 54) 62)⟩,⟨⟨(R u71 Z331 71),Z4574,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1161 71),Z5844,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2185,(R u57 Z3020 57)⟩,⟨⟨(R Z540 u76 76),(R Z4870 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1447,Z6835,Z1447,Z1447⟩,(R (R u109 Z2345 109) u125 125),Z3355⟩,⟨⟨(R u71 Z745 71),(R (R Z5237 u32 32) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1754 100),Z7239,(R u100 Z1754 100),(R u100 Z1754 100)⟩,Z2556,Z3620⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3935,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1002,(R (R Z5619 u32 32) u96 96),Z1002,Z1002⟩,(R u71 Z2016 71),Z2852⟩,⟨⟨(R u71 Z365 71),(R Z4734 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1209,Z5978,Z1209,Z1209⟩,Z2217,(R u121 Z3060 121)⟩,⟨⟨(R u28 Z563 28),Z4951,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u126 Z1545 126),Z6898,(R u126 Z1545 126),(R u126 Z1545 126)⟩,Z2411,Z3428⟩,⟨⟨(R Z806 u76 76),Z5283,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u100 Z1796 100),Z7458,(R u100 Z1796 100),(R u100 Z1796 100)⟩,Z2635,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3759,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z888,(R (R Z5348 u32 32) u96 96),Z888,Z888⟩,⟨(R (R u100 Z1869 100) u116 116),Z7584,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,Z2681⟩,⟨⟨Z290,Z4114,Z290,Z290⟩,⟨(R Z1073 u69 69),(R (R Z5647 u32 32) u96 96),(R Z1073 u69 69),(R Z1073 u69 69)⟩,Z2071,Z2877⟩,⟨⟨Z452,(R Z4783 u76 76),Z452,Z452⟩,⟨(R (R Z1337 u89 89) u92 92),Z6166,(R (R Z1337 u89 89) u92 92),(R (R Z1337 u89 89) u92 92)⟩,Z2245,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z657,Z5082,Z657,Z657⟩,⟨(R Z1603 u96 96),Z7073,(R Z1603 u96 96),(R Z1603 u96 96)⟩,Z2461,Z3503⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3823,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z958,(R (R Z5432 u32 32) u96 96),Z958,Z958⟩,⟨(R u54 Z1927 54),(R Z7789 u116 116),(R u54 Z1927 54),(R u54 Z1927 54)⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨(R u7 Z314 7),(R (R Z4442 u32 32) u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1129,Z5775,Z1129,Z1129⟩,(R u121 (R u109 Z2126 109) 121),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R Z492 u76 76),(R (R (R Z4836 u32 32) u76 76) u96 96),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u28 Z1396 28),Z6739,(R u28 Z1396 28),(R u28 Z1396 28)⟩,(R u100 Z2282 100),(R u126 Z3302 126)⟩,⟨⟨(R u7 Z714 7),Z5164,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1712,Z7166,Z1712,Z1712⟩,Z2507,Z3585⟩⟩,⟨⟨⟨Z88,Z3863,Z88,Z88⟩,⟨(R u28 Z979 28),Z5580,(R u28 Z979 28),(R u28 Z979 28)⟩,(R u7 Z1986 7),Z2826⟩,⟨⟨(R u7 Z335 7),Z4614,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1169 71),Z5861,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2189,(R u57 Z3030 57)⟩,⟨⟨Z545,(R Z4892 u76 76),Z545,Z545⟩,⟨(R (R Z1470 u30 30) u61 61),Z6885,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u126 (R u109 Z2380 109) 126),Z3373⟩,⟨⟨(R u71 Z751 71),(R (R Z5243 u32 32) u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1758,(R Z7263 u116 116),Z1758,Z1758⟩,Z2576,Z3642⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3959,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R (R (R Z1020 u82 82) u92 92) u116 116),(R (R Z5623 u32 32) u96 96),(R (R (R Z1020 u82 82) u92 92) u116 116),(R (R (R Z1020 u82 82) u92 92) u116 116)⟩,(R u71 Z2022 71),Z2856⟩,⟨⟨(R u71 Z369 71),(R Z4747 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1221,Z6030,Z1221,Z1221⟩,Z2223,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨Z599,(R (R Z4985 u32 32) u96 96),Z599,Z599⟩,⟨Z1568,Z6928,Z1568,Z1568⟩,(R Z2427 u45 45),Z3445⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z5303,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1808,Z7465,Z1808,Z1808⟩,Z2656,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3776,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z935,Z5369,Z935,Z935⟩,⟨(R Z1895 u45 45),Z7634,(R Z1895 u45 45),(R Z1895 u45 45)⟩,(R Z2691 u36 36)⟩,⟨⟨(R Z294 u69 69),(R (R Z4262 u32 32) u96 96),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1077,(R (R Z5651 u32 32) u96 96),Z1077,Z1077⟩,(R u100 Z2075 100),Z2885⟩,⟨⟨Z472,(R Z4796 u76 76),Z472,Z472⟩,⟨(R u28 Z1347 28),Z6314,(R u28 Z1347 28),(R u28 Z1347 28)⟩,Z2252,Z3255⟩,⟨⟨Z681,(R (R Z5102 u32 32) u96 96),Z681,Z681⟩,⟨(R u1 Z1663 1),(R Z7080 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2477 u46 46) u64 64),Z3519⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3833,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z967,(R (R Z5437 u32 32) u96 96),Z967,Z967⟩,⟨Z1951,Z7809,Z1951,Z1951⟩,(R Z2771 u125 125)⟩,⟨⟨(R u71 Z319 71),(R (R Z4451 u32 32) u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1139 7),Z5796,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R Z2157 u46 46) u58 58),(R u121 Z2956 121)⟩,⟨⟨Z514,(R Z4855 u76 76),Z514,Z514⟩,⟨(R u28 Z1403 28),Z6784,(R u28 Z1403 28),(R u28 Z1403 28)⟩,(R u109 Z2326 109),Z3319⟩,⟨⟨(R u7 Z722 7),(R (R Z5195 u32 32) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1740 100),(R Z7172 u116 116),(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R u121 Z2538 121),Z3595⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3880,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z983,(R (R Z5604 u32 32) u96 96),Z983,Z983⟩,(R u7 Z1993 7),Z2836⟩,⟨⟨(R u7 Z341 7),Z4659,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1175 71),Z5868,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2200,(R u121 Z3046 121)⟩,⟨⟨Z551,Z4921,Z551,Z551⟩,⟨(R (R Z1495 u89 89) u125 125),Z6889,(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,(R u126 Z2388 126),Z3385⟩,⟨⟨Z773,Z5258,Z773,Z773⟩,⟨Z1782,(R Z7407 u82 82),Z1782,Z1782⟩,(R (R (R Z2612 u82 82) u116 116) u118 118),Z3649⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z3990 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1032,(R (R Z5634 u32 32) u96 96),Z1032,Z1032⟩,(R Z2052 u36 36),Z2860⟩,⟨⟨(R u1 Z389 1),(R Z4759 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1230 u96 96),Z6066,(R Z1230 u96 96),(R Z1230 u96 96)⟩,Z2232,(R (R Z3121 u92 92) u116 116)⟩,⟨⟨(R Z625 u45 45),(R (R Z4990 u32 32) u96 96),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R Z1578 u32 32),(R (R Z6957 u82 82) u116 116),(R Z1578 u32 32),(R Z1578 u32 32)⟩,Z2435,Z3454⟩,⟨⟨(R u1 Z823 1),Z5309,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1848 100),(R Z7490 u82 82),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R Z2660 u116 116),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3795,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z942,Z5397,Z942,Z942⟩,⟨(R u109 Z1902 109),Z7656,(R u109 Z1902 109),(R u109 Z1902 109)⟩,(R u54 Z2729 54)⟩,⟨⟨(R Z298 u69 69),Z4298,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1104,Z5741,Z1104,Z1104⟩,(R u57 Z2086 57),Z2913⟩,⟨⟨Z484,(R (R (R Z4827 u32 32) u76 76) u96 96),Z484,Z484⟩,⟨Z1385,Z6430,Z1385,Z1385⟩,Z2261,(R Z3259 u125 125)⟩,⟨⟨Z701,(R (R Z5118 u32 32) u96 96),Z701,Z701⟩,⟨(R u65 Z1692 65),(R Z7094 u82 82),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2489,Z3545⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3840,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z971,(R (R Z5441 u32 32) u96 96),Z971,Z971⟩,(R Z1971 u118 118),(R u62 (R u54 Z2781 54) 62)⟩,⟨⟨(R u71 Z327 71),(R (R Z4462 u32 32) u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1146 7),Z5809,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2166,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z519,(R Z4864 u76 76),Z519,Z519⟩,⟨(R u28 Z1410 28),(R (R Z6804 u82 82) u116 116),(R u28 Z1410 28),(R u28 Z1410 28)⟩,(R u109 Z2336 109),Z3328⟩,⟨⟨(R u71 Z736 71),(R (R Z5209 u32 32) u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1750 100),Z7199,(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u121 Z2547 121),Z3610⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3884,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u28 Z987 28),(R (R Z5611 u32 32) u96 96),(R u28 Z987 28),(R u28 Z987 28)⟩,(R u71 Z2007 71),Z2848⟩,⟨⟨(R u71 Z361 71),Z4682,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1204 u32 32),Z5872,(R Z1204 u32 32),(R Z1204 u32 32)⟩,Z2209,(R u121 Z3056 121)⟩,⟨⟨Z555,Z4938,Z555,Z555⟩,⟨(R u126 Z1533 126),Z6894,(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R u126 Z2394 126),Z3422⟩,⟨⟨(R Z783 u32 32),Z5266,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R Z1790 u36 36),Z7453,(R Z1790 u36 36),(R Z1790 u36 36)⟩,Z2620,Z3666⟩⟩,⟨⟨⟨Z268,(R Z4021 u76 76),Z268,Z268⟩,⟨Z1051,(R (R Z5638 u32 32) u96 96),Z1051,Z1051⟩,(R u100 Z2057 100),Z2865⟩,⟨⟨(R u65 Z418 65),(R Z4766 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1234 u96 96),Z6098,(R Z1234 u96 96),(R Z1234 u96 96)⟩,Z2236,(R u126 Z3203 126)⟩,⟨⟨(R u109 Z635 109),Z5019,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1592,Z6988,Z1592,Z1592⟩,(R u109 Z2440 109),Z3471⟩,⟨⟨(R (R Z859 u82 82) u89 89),Z5324,(R (R Z859 u82 82) u89 89),(R (R Z859 u82 82) u89 89)⟩,⟨(R u100 Z1855 100),(R Z7508 u82 82),(R u100 Z1855 100),(R u100 Z1855 100)⟩,(R Z2664 u116 116),Z3729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3756,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z882,(R (R Z5345 u32 32) u96 96),Z882,Z882⟩,⟨(R u100 Z1866 100),(R Z7521 u82 82),(R u100 Z1866 100),(R u100 Z1866 100)⟩,Z2675⟩,⟨⟨Z287,(R (R Z4071 u32 32) u96 96),Z287,Z287⟩,⟨Z1067,(R (R Z5643 u32 32) u96 96),Z1067,Z1067⟩,(R u100 Z2068 100),Z2874⟩,⟨⟨(R Z436 u89 89),(R Z4775 u76 76),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u28 Z1291 28),Z6142,(R u28 Z1291 28),(R u28 Z1291 28)⟩,Z2241,Z3211⟩,⟨⟨Z652,Z5067,Z652,Z652⟩,⟨(R Z1600 u96 96),Z7038,(R Z1600 u96 96),(R Z1600 u96 96)⟩,Z2452,Z3498⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3818,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z948,Z5412,Z948,Z948⟩,⟨(R Z1920 u69 69),Z7783,(R Z1920 u69 69),(R Z1920 u69 69)⟩,Z2758⟩,⟨⟨(R u7 Z309 7),(R (R Z4430 u32 32) u96 96),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1126 u118 118),Z5755,(R Z1126 u118 118),(R Z1126 u118 118)⟩,(R u121 (R u109 Z2121 109) 121),(R (R Z2927 u116 116) u118 118)⟩,⟨⟨(R Z489 u76 76),(R (R (R Z4833 u32 32) u76 76) u96 96),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R Z1390 u89 89) u92 92),Z6731,(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,Z2274,(R u126 Z3292 126)⟩,⟨⟨(R u7 Z707 7),(R (R Z5124 u32 32) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1701 65),Z7158,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2504,Z3551⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3860,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z976,(R (R Z5517 u32 32) u96 96),Z976,Z976⟩,Z1977,(R u62 (R u54 Z2790 54) 62)⟩,⟨⟨(R u71 Z332 71),Z4578,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1163 71),Z5857,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2186,(R u57 Z3021 57)⟩,⟨⟨(R Z541 u76 76),(R Z4874 u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1458,Z6852,Z1458,Z1458⟩,(R (R u109 Z2346 109) u125 125),Z3357⟩,⟨⟨(R u71 Z746 71),(R (R Z5238 u32 32) u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1755,Z7257,Z1755,Z1755⟩,Z2560,Z3632⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3939,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R (R Z1017 u82 82) u92 92),(R (R Z5620 u32 32) u96 96),(R (R Z1017 u82 82) u92 92),(R (R Z1017 u82 82) u92 92)⟩,(R u71 Z2018 71),Z2853⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4738 u32 32) u76 76) u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1212,Z5994,Z1212,Z1212⟩,Z2219,Z3069⟩,⟨⟨Z564,(R (R Z4953 u32 32) u96 96),Z564,Z564⟩,⟨(R u126 Z1546 126),(R Z6899 u116 116),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R Z2423 u45 45),Z3430⟩,⟨⟨(R (R Z807 u76 76) u96 96),Z5299,(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R u100 Z1797 100),(R Z7459 u116 116),(R u100 Z1797 100),(R u100 Z1797 100)⟩,Z2651,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3760,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z917,(R (R Z5349 u32 32) u96 96),Z917,Z917⟩,⟨(R (R u100 Z1870 100) u116 116),(R Z7586 u116 116),(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,Z2684⟩,⟨⟨Z291,(R (R Z4138 u32 32) u96 96),Z291,Z291⟩,⟨(R Z1074 u69 69),(R (R Z5648 u32 32) u96 96),(R Z1074 u69 69),(R Z1074 u69 69)⟩,Z2072,Z2878⟩,⟨⟨Z453,(R (R (R Z4786 u32 32) u76 76) u96 96),Z453,Z453⟩,⟨(R (R (R Z1338 u82 82) u89 89) u92 92),Z6174,(R (R (R Z1338 u82 82) u89 89) u92 92),(R (R (R Z1338 u82 82) u89 89) u92 92)⟩,Z2246,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z663,(R (R Z5089 u32 32) u96 96),Z663,Z663⟩,⟨(R Z1604 u96 96),Z7077,(R Z1604 u96 96),(R Z1604 u96 96)⟩,Z2463,Z3505⟩⟩,⟨⟨⟨Z35,Z3824,Z35,Z35⟩,⟨Z961,(R (R Z5433 u32 32) u96 96),Z961,Z961⟩,⟨Z1928,Z7791,Z1928,Z1928⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨(R u7 Z315 7),(R (R Z4445 u32 32) u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1132 7),Z5776,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u121 (R u109 Z2128 109) 121),(R u121 Z2949 121)⟩,⟨⟨Z493,(R (R (R Z4837 u32 32) u76 76) u96 96),Z493,Z493⟩,⟨(R u28 Z1397 28),Z6749,(R u28 Z1397 28),(R u28 Z1397 28)⟩,(R u100 Z2285 100),(R u126 Z3304 126)⟩,⟨⟨(R u7 Z716 7),Z5181,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1735 u36 36),Z7167,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u57 Z2509 57),Z3586⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3866,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z980,Z5581,Z980,Z980⟩,(R u7 Z1987 7),Z2827⟩,⟨⟨(R u7 Z338 7),Z4619,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1171 71),Z5863,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2194,(R u57 Z3032 57)⟩,⟨⟨Z547,(R Z4896 u76 76),Z547,Z547⟩,⟨(R (R Z1472 u30 30) u61 61),Z6886,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u126 (R u109 Z2382 109) 126),Z3375⟩,⟨⟨Z754,(R (R Z5244 u32 32) u96 96),Z754,Z754⟩,⟨Z1763,(R Z7288 u116 116),Z1763,Z1763⟩,(R Z2584 u58 58),Z3644⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z3974 u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R (R Z1021 u92 92) u116 116),(R (R Z5624 u32 32) u96 96),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,(R u71 Z2023 71),Z2857⟩,⟨⟨(R u71 Z370 71),(R Z4748 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1224,Z6034,Z1224,Z1224⟩,Z2224,Z3103⟩,⟨⟨Z602,(R (R Z4987 u32 32) u96 96),Z602,Z602⟩,⟨Z1569,Z6937,Z1569,Z1569⟩,(R u109 Z2428 109),Z3446⟩,⟨⟨Z811,Z5304,Z811,Z811⟩,⟨Z1817,Z7479,Z1817,Z1817⟩,Z2657,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3789,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z938,Z5370,Z938,Z938⟩,⟨(R Z1897 u45 45),Z7639,(R Z1897 u45 45),(R Z1897 u45 45)⟩,(R Z2692 u36 36)⟩,⟨⟨(R Z295 u69 69),(R (R Z4263 u32 32) u96 96),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1079,(R (R Z5652 u32 32) u96 96),Z1079,Z1079⟩,Z2076,Z2888⟩,⟨⟨Z473,(R (R (R Z4800 u32 32) u76 76) u96 96),Z473,Z473⟩,⟨(R u28 Z1349 28),Z6330,(R u28 Z1349 28),(R u28 Z1349 28)⟩,Z2254,Z3256⟩,⟨⟨Z689,Z5111,Z689,Z689⟩,⟨(R u1 Z1666 1),Z7081,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2481,Z3521⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3835,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z968,(R (R Z5438 u32 32) u96 96),Z968,Z968⟩,⟨Z1954,Z7812,Z1954,Z1954⟩,(R u62 (R u54 Z2774 54) 62)⟩,⟨⟨(R u71 Z320 71),(R (R Z4454 u32 32) u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1141 7),Z5800,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R Z2159 u46 46) u58 58),(R u121 Z2961 121)⟩,⟨⟨Z515,(R Z4859 u76 76),Z515,Z515⟩,⟨(R u28 Z1404 28),Z6789,(R u28 Z1404 28),(R u28 Z1404 28)⟩,(R u109 Z2330 109),Z3321⟩,⟨⟨(R u7 Z723 7),Z5197,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1741 100),Z7193,(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R u121 Z2541 121),Z3596⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3881,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u28 Z984 28),(R (R Z5606 u32 32) u96 96),(R u28 Z984 28),(R u28 Z984 28)⟩,(R u7 Z1995 7),Z2839⟩,⟨⟨(R u7 Z342 7),Z4662,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1182,Z5869,Z1182,Z1182⟩,Z2204,(R u121 Z3047 121)⟩,⟨⟨(R u28 Z552 28),(R (R Z4924 u32 32) u96 96),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R (R Z1496 u89 89) u125 125),Z6890,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,(R u126 Z2390 126),Z3386⟩,⟨⟨Z776,Z5262,Z776,Z776⟩,⟨(R Z1787 u36 36),Z7414,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2613,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z3997 u32 32) u76 76) u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1044,(R (R Z5635 u32 32) u96 96),Z1044,Z1044⟩,(R Z2053 u36 36),Z2862⟩,⟨⟨(R u1 Z398 1),(R Z4761 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1231,Z6074,Z1231,Z1231⟩,Z2233,(R (R Z3123 u92 92) u116 116)⟩,⟨⟨(R u109 Z629 109),Z5015,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1579,Z6978,Z1579,Z1579⟩,Z2437,Z3456⟩,⟨⟨(R u65 Z849 65),Z5310,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1849 100),(R Z7492 u82 82),(R u100 Z1849 100),(R u100 Z1849 100)⟩,(R Z2661 u116 116),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3799,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z943,Z5399,Z943,Z943⟩,⟨Z1903,(R Z7658 u116 116),Z1903,Z1903⟩,Z2735⟩,⟨⟨(R u7 Z304 7),Z4302,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1105,Z5747,Z1105,Z1105⟩,(R u121 Z2112 121),Z2914⟩,⟨⟨Z485,(R (R (R Z4828 u32 32) u76 76) u96 96),Z485,Z485⟩,⟨Z1386,Z6582,Z1386,Z1386⟩,(R Z2267 u36 36),(R Z3260 u125 125)⟩,⟨⟨Z702,(R (R Z5120 u32 32) u96 96),Z702,Z702⟩,⟨(R u65 Z1694 65),Z7106,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2493,Z3546⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3841,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u28 Z972 28),(R (R Z5442 u32 32) u96 96),(R u28 Z972 28),(R u28 Z972 28)⟩,(R Z1973 u118 118),(R u62 (R u54 Z2783 54) 62)⟩,⟨⟨(R u71 Z328 71),(R (R Z4467 u32 32) u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1148 7),Z5811,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2171,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z531,(R Z4865 u76 76),Z531,Z531⟩,⟨(R u28 Z1414 28),Z6814,(R u28 Z1414 28),(R u28 Z1414 28)⟩,(R u109 Z2339 109),Z3351⟩,⟨⟨(R u71 Z739 71),Z5219,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1751 100),(R Z7202 u82 82),(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R u121 Z2548 121),Z3611⟩⟩,⟨⟨⟨Z141,Z3885,Z141,Z141⟩,⟨(R u28 Z988 28),(R (R Z5613 u32 32) u96 96),(R u28 Z988 28),(R u28 Z988 28)⟩,(R u71 Z2010 71),Z2849⟩,⟨⟨(R u71 Z362 71),Z4698,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1205,Z5954,Z1205,Z1205⟩,Z2210,(R u121 Z3057 121)⟩,⟨⟨(R u28 Z556 28),(R (R Z4939 u32 32) u96 96),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u126 Z1535 126),Z6895,(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2401,Z3424⟩,⟨⟨Z788,Z5268,Z788,Z788⟩,⟨Z1791,Z7454,Z1791,Z1791⟩,Z2623,Z3670⟩⟩,⟨⟨⟨Z269,(R Z4023 u76 76),Z269,Z269⟩,⟨Z1053,(R (R Z5639 u32 32) u96 96),Z1053,Z1053⟩,Z2059,Z2868⟩,⟨⟨(R u65 Z422 65),(R Z4768 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1239 57),Z6110,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2237,(R u126 Z3205 126)⟩,⟨⟨(R u109 Z638 109),Z5043,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1594,(R Z6990 u116 116),Z1594,Z1594⟩,(R u109 Z2441 109),Z3472⟩,⟨⟨Z869,Z5337,Z869,Z869⟩,⟨(R u100 Z1857 100),(R (R Z7510 u82 82) u116 116),(R u100 Z1857 100),(R u100 Z1857 100)⟩,Z2665,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3757,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z885,(R (R Z5346 u32 32) u96 96),Z885,Z885⟩,⟨(R (R u100 Z1867 100) u116 116),(R Z7535 u82 82),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,Z2677⟩,⟨⟨Z288,Z4082,Z288,Z288⟩,⟨(R Z1070 u69 69),(R (R Z5644 u32 32) u96 96),(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u100 Z2069 100),Z2875⟩,⟨⟨Z440,(R Z4777 u76 76),Z440,Z440⟩,⟨(R u28 Z1302 28),Z6150,(R u28 Z1302 28),(R u28 Z1302 28)⟩,Z2242,Z3231⟩,⟨⟨Z653,Z5068,Z653,Z653⟩,⟨(R Z1601 u96 96),Z7044,(R Z1601 u96 96),(R Z1601 u96 96)⟩,Z2454,Z3500⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3821,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z950,Z5416,Z950,Z950⟩,⟨Z1924,Z7787,Z1924,Z1924⟩,Z2761⟩,⟨⟨(R u7 Z310 7),(R (R Z4431 u32 32) u96 96),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1127 u82 82) u118 118),Z5759,(R (R Z1127 u82 82) u118 118),(R (R Z1127 u82 82) u118 118)⟩,(R u121 Z2123 121),(R Z2928 u118 118)⟩,⟨⟨(R Z490 u76 76),(R (R (R Z4834 u32 32) u76 76) u96 96),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R Z1391 u89 89) u92 92),Z6733,(R (R Z1391 u89 89) u92 92),(R (R Z1391 u89 89) u92 92)⟩,(R u100 Z2276 100),(R u126 Z3293 126)⟩,⟨⟨(R u7 Z710 7),(R (R Z5125 u32 32) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1703 65),Z7163,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2505,Z3581⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3861,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z977,(R (R Z5518 u32 32) u96 96),Z977,Z977⟩,(R u7 Z1981 7),(R u62 (R u54 Z2792 54) 62)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4582,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z1165 71),Z5858,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2187,(R u57 Z3022 57)⟩,⟨⟨(R Z543 u76 76),(R Z4887 u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1461,(R Z6854 u116 116),Z1461,Z1461⟩,(R (R u109 Z2347 109) u125 125),Z3359⟩,⟨⟨(R u71 Z748 71),(R (R Z5241 u32 32) u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1756,Z7260,Z1756,Z1756⟩,Z2564,Z3633⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3947,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R (R (R Z1018 u82 82) u92 92) u116 116),(R (R Z5621 u32 32) u96 96),(R (R (R Z1018 u82 82) u92 92) u116 116),(R (R (R Z1018 u82 82) u92 92) u116 116)⟩,(R u71 Z2019 71),Z2854⟩,⟨⟨(R u71 Z367 71),(R Z4744 u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1215,Z6002,Z1215,Z1215⟩,Z2220,Z3071⟩,⟨⟨(R u28 Z565 28),Z4956,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1553,Z6900,Z1553,Z1553⟩,(R Z2425 u45 45),Z3441⟩,⟨⟨(R Z808 u96 96),Z5300,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u100 Z1799 100),Z7463,(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z2652,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3762,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z924,(R (R Z5350 u32 32) u96 96),Z924,Z924⟩,⟨Z1871,(R Z7603 u116 116),Z1871,Z1871⟩,(R Z2689 u36 36)⟩,⟨⟨Z292,Z4177,Z292,Z292⟩,⟨(R Z1075 u69 69),(R (R Z5649 u32 32) u96 96),(R Z1075 u69 69),(R Z1075 u69 69)⟩,(R u100 Z2073 100),(R u54 Z2879 54)⟩,⟨⟨Z456,(R Z4790 u76 76),Z456,Z456⟩,⟨Z1341,Z6214,Z1341,Z1341⟩,Z2248,Z3242⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5093,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1605,Z7078,Z1605,Z1605⟩,Z2472,Z3506⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3825,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z964,(R (R Z5434 u32 32) u96 96),Z964,Z964⟩,⟨Z1931,(R Z7792 u116 116),Z1931,Z1931⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨(R u7 Z316 7),(R (R Z4446 u32 32) u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1135 7),Z5781,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2136,(R u121 Z2952 121)⟩,⟨⟨Z500,(R Z4852 u76 76),Z500,Z500⟩,⟨(R u28 Z1398 28),Z6755,(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R Z2291 u76 76),(R Z3315 u96 96)⟩,⟨⟨(R u7 Z719 7),Z5185,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1736 u36 36),(R Z7170 u116 116),(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u57 Z2518 57),Z3589⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3868,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u28 Z981 28),(R (R Z5602 u32 32) u96 96),(R u28 Z981 28),(R u28 Z981 28)⟩,(R u7 Z1990 7),Z2830⟩,⟨⟨(R u7 Z339 7),Z4650,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1172 71),Z5864,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2196,(R u57 Z3034 57)⟩,⟨⟨Z548,(R Z4899 u76 76),Z548,Z548⟩,⟨Z1475,(R Z6887 u82 82),Z1475,Z1475⟩,(R u126 (R u109 Z2384 109) 126),Z3382⟩,⟨⟨Z758,(R (R Z5245 u32 32) u96 96),Z758,Z758⟩,⟨Z1765,Z7303,Z1765,Z1765⟩,(R (R Z2607 u116 116) u118 118),Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3979 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1022 u82 82) u92 92) u116 116),(R (R Z5632 u32 32) u96 96),(R (R (R Z1022 u82 82) u92 92) u116 116),(R (R (R Z1022 u82 82) u92 92) u116 116)⟩,Z2030,Z2858⟩,⟨⟨Z386,(R Z4754 u76 76),Z386,Z386⟩,⟨Z1227,Z6042,Z1227,Z1227⟩,Z2226,(R Z3118 u116 116)⟩,⟨⟨Z605,(R (R Z4988 u32 32) u96 96),Z605,Z605⟩,⟨(R Z1574 u32 32),Z6942,(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R u109 Z2431 109),Z3449⟩,⟨⟨(R u1 Z814 1),Z5307,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1845 100),Z7483,(R u100 Z1845 100),(R u100 Z1845 100)⟩,Z2658,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3793,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z940,Z5376,Z940,Z940⟩,⟨(R u109 Z1899 109),(R Z7641 u116 116),(R u109 Z1899 109),(R u109 Z1899 109)⟩,Z2719⟩,⟨⟨(R Z296 u69 69),Z4274,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1082,Z5713,Z1082,Z1082⟩,Z2080,(R u54 Z2890 54)⟩,⟨⟨Z476,(R Z4807 u76 76),Z476,Z476⟩,⟨Z1358,Z6334,Z1358,Z1358⟩,Z2255,Z3257⟩,⟨⟨Z699,(R (R Z5116 u32 32) u96 96),Z699,Z699⟩,⟨(R u1 Z1672 1),(R Z7084 u82 82),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2485,Z3522⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3837,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z969,(R (R Z5439 u32 32) u96 96),Z969,Z969⟩,⟨Z1957,(R Z7844 u116 116),Z1957,Z1957⟩,(R u62 (R u54 Z2777 54) 62)⟩,⟨⟨(R u71 Z321 71),(R (R Z4457 u32 32) u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1143 7),Z5804,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R Z2162 u46 46) u58 58),(R (R u121 (R Z2964 u89 89) 121) u125 125)⟩,⟨⟨Z517,(R Z4861 u76 76),Z517,Z517⟩,⟨(R u28 Z1408 28),(R Z6793 u82 82),(R u28 Z1408 28),(R u28 Z1408 28)⟩,(R u109 Z2332 109),Z3322⟩,⟨⟨(R u7 Z725 7),Z5198,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1743,Z7197,Z1743,Z1743⟩,(R u121 Z2542 121),Z3606⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3882,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u28 Z985 28),(R (R Z5607 u32 32) u96 96),(R u28 Z985 28),(R u28 Z985 28)⟩,(R u7 Z1996 7),Z2842⟩,⟨⟨(R u7 Z343 7),Z4667,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1195,Z5870,Z1195,Z1195⟩,Z2206,(R u121 Z3048 121)⟩,⟨⟨Z553,Z4927,Z553,Z553⟩,⟨(R (R Z1498 u89 89) u125 125),Z6892,(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,(R u126 Z2391 126),Z3388⟩,⟨⟨(R Z779 u32 32),Z5264,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z1788 u36 36),Z7430,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2616,Z3663⟩⟩,⟨⟨⟨Z247,(R (R (R Z3999 u32 32) u76 76) u96 96),Z247,Z247⟩,⟨Z1046,(R (R Z5636 u32 32) u96 96),Z1046,Z1046⟩,(R Z2055 u36 36),Z2863⟩,⟨⟨(R u1 Z401 1),(R Z4762 u76 76),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1232 u96 96),Z6082,(R Z1232 u96 96),(R Z1232 u96 96)⟩,Z2234,(R u126 Z3200 126)⟩,⟨⟨Z631,Z5017,Z631,Z631⟩,⟨Z1590,(R Z6980 u116 116),Z1590,Z1590⟩,(R u109 Z2438 109),Z3458⟩,⟨⟨(R u65 Z853 65),Z5311,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1851 100),(R Z7497 u82 82),(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R Z2662 u116 116),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3800,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z944,Z5404,Z944,Z944⟩,⟨(R u109 Z1905 109),(R Z7728 u116 116),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2738⟩,⟨⟨(R u7 Z305 7),Z4330,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1110,Z5748,Z1110,Z1110⟩,(R u121 (R u109 Z2115 109) 121),Z2924⟩,⟨⟨Z486,(R (R (R Z4829 u32 32) u76 76) u96 96),Z486,Z486⟩,⟨Z1387,Z6590,Z1387,Z1387⟩,Z2269,(R Z3261 u125 125)⟩,⟨⟨Z703,(R (R Z5121 u32 32) u96 96),Z703,Z703⟩,⟨(R u65 Z1695 65),Z7141,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2498,Z3547⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z973,Z5503,Z973,Z973⟩,(R Z1974 u118 118),(R u62 (R u54 Z2786 54) 62)⟩,⟨⟨(R u71 Z329 71),Z4514,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1149 7),Z5814,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2177,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z535,(R Z4866 u76 76),Z535,Z535⟩,⟨(R (R u28 Z1415 28) u32 32),(R Z6816 u116 116),(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,(R (R u109 Z2342 109) u125 125),Z3352⟩,⟨⟨(R u71 Z740 71),(R (R Z5222 u32 32) u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u100 Z1752 100),(R Z7206 u82 82),(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u121 Z2550 121),Z3612⟩⟩,⟨⟨⟨Z162,Z3899,Z162,Z162⟩,⟨Z989,(R (R Z5614 u32 32) u96 96),Z989,Z989⟩,(R u71 Z2012 71),Z2850⟩,⟨⟨(R u71 Z363 71),Z4710,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1207 u32 32),Z5958,(R Z1207 u32 32),(R Z1207 u32 32)⟩,Z2212,(R u121 Z3058 121)⟩,⟨⟨(R u28 Z558 28),Z4946,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u126 Z1536 126),Z6896,(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2406,Z3425⟩,⟨⟨Z799,Z5273,Z799,Z799⟩,⟨(R u100 Z1793 100),Z7456,(R u100 Z1793 100),(R u100 Z1793 100)⟩,Z2625,Z3689⟩⟩,⟨⟨⟨Z270,(R Z4030 u76 76),Z270,Z270⟩,⟨Z1054,(R (R Z5640 u32 32) u96 96),Z1054,Z1054⟩,(R u100 Z2061 100),Z2869⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4771 u32 32) u76 76) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1242 57),Z6118,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2238,(R u126 Z3206 126)⟩,⟨⟨(R u109 Z641 109),Z5044,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1595,Z6991,Z1595,Z1595⟩,(R u109 Z2443 109),Z3473⟩,⟨⟨Z877,(R (R Z5341 u32 32) u96 96),Z877,Z877⟩,⟨(R u100 Z1859 100),(R Z7513 u82 82),(R u100 Z1859 100),(R u100 Z1859 100)⟩,Z2668,Z3750⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29495 ok29495)
