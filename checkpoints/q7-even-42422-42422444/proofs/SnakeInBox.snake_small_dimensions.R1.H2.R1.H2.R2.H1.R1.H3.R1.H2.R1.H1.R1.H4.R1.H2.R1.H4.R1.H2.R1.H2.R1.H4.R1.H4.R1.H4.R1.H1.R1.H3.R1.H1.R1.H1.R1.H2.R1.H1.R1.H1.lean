import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s40766 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326251) (lf 6125012663782550487052) (lf 57349)) (node (lf 1319056) (lf 125351036977176) (lf 1319056) (lf 1319056)) (node (lf 125907840311429) (lf 8043618185729653817398) (lf 125907840311429) (lf 125907840311429)) (node (lf 53332690018385) (lf 1130485979774369812) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1400971) (lf 3408225) (lf 765693307493105684) (lf 1400971)) (node (lf 97318390292645) (lf 918820090991345692) (lf 97318390292645) (lf 97318390292645)) (node (lf 42336231399437) (lf 1026930672914726976) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407411962027) (lf 1103483074513403936) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 14161191059) (lf 14228217940) (lf 7674755344256643710998) (lf 14161191059)) (node (lf 9002857885867424759972) (lf 12482773050) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5839167571) (lf 1080973869248675912) (lf 5839167571) (lf 5839167571)) (node (lf 811059) (lf 1130525564072607792) (lf 811059) (lf 811059))) (node (node (lf 50029725442067) (lf 119856096346202) (lf 7969786164642314584102) (lf 50029725442067)) (node (lf 9224218816401005428890) (lf 9150395803058917769260) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 66526426767385) (lf 1144046255204073568) (lf 66526426767385) (lf 66526426767385)) (node (lf 794689) (lf 7674512142180183867400) (lf 794689) (lf 794689)))) (node (node (node (lf 1204363) (lf 3408183) (lf 7010555458514021908492) (lf 1204363)) (node (lf 55528894341157) (lf 1144026463994478616) (lf 55528894341157) (lf 55528894341157)) (node (lf 126457663258818) (lf 8412670160794827784246) (lf 126457663258818) (lf 126457663258818)) (node (lf 15369789603) (lf 1130517865612050452) (lf 15369789603) (lf 15369789603))) (node (node (lf 6346382602072256233604) (lf 3162479) (lf 8191048005539336503318) (lf 6346382602072256233604)) (node (lf 3288719399) (lf 9150539909450900865052) (lf 3288719399) (lf 3288719399)) (node (lf 8117504253868195217548) (lf 116554675683392) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906676909) (lf 1130496975964553252) (lf 15906676909) (lf 15906676909))) (node (node (lf 117110136283283) (lf 1116987274916986924) (lf 7674584209669826576410) (lf 117110136283283)) (node (lf 105015777091735) (lf 112163608428616) (lf 105015777091735) (lf 105015777091735)) (node (lf 1531272257522515988) (lf 9372026965513663807564) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2007221) (lf 1103503967247908926) (lf 2007221) (lf 2007221))) (node (node (lf 981886983751221386) (lf 85766202163224) (lf 7969822195638356869162) (lf 981886983751221386)) (node (lf 96111964126363120197550110) (lf 9150485875051465343020) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1558297154224275530) (lf 1103469878763061256) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244301) (lf 7231844327605877866504) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9463472261) (lf 3342667) (lf 6272568606372032331796) (lf 9463472261)) (node (lf 10846928735012479320070) (lf 139646433230872) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14027399365) (lf 1026922976333267002) (lf 14027399365) (lf 14027399365)) (node (lf 1099004218327990436) (lf 1103489670912180246) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1695883) (lf 85771235328024) (lf 7674584207470803320854) (lf 1695883)) (node (lf 11216124835161333678096) (lf 9150638988642703196188) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1695947) (lf 1053962166686400576) (lf 1695947) (lf 1695947)) (node (lf 140203907735787) (lf 1130500274633703462) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 84023517438318590189256710) (lf 981884783653765174) (lf 7969822190140798730272) (lf 84023517438318590189256710)) (node (lf 66524816023607) (lf 14227865684) (lf 66524816023607) (lf 66524816023607)) (node (lf 52232775720983) (lf 1035945568885276758) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056427) (lf 1103512764146368586) (lf 2056427) (lf 2056427))) (node (node (lf 121506572181645) (lf 13690830872) (lf 7969930285327948841008) (lf 121506572181645)) (node (lf 4362477601) (lf 900818886352961588) (lf 4362477601) (lf 4362477601)) (node (lf 9224371956382669815962) (lf 1130525561388253192) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326231) (lf 7969930263337716285448) (lf 3326231) (lf 3326231)))) (node (node (node (lf 79791760533807327459983364) (lf 3359063) (lf 6272613642368306118676) (lf 79791760533807327459983364)) (node (lf 90068884532267569981440010) (lf 9371720694350722990108) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99739700883462732043010058) (lf 8634058113476532584506) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129454227529) (lf 1130500273828397082) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 14026940557) (lf 837755301926486044) (lf 7453277321781414592534) (lf 14026940557)) (node (lf 12282388643) (lf 100067638165556) (lf 12282388643) (lf 12282388643)) (node (lf 101553901350691461298454544) (lf 1080990361923141696) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 62129856913489) (lf 1130514568553513002) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 31337759301641) (lf 117657073008704) (lf 7969786163542802956324) (lf 31337759301641)) (node (lf 1414164371814629418) (lf 15301640288) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 66526426882133) (lf 9371981937213971415130) (lf 66526426882133) (lf 66526426882133)) (node (lf 8523604031) (lf 138004682096744) (lf 8523604031) (lf 8523604031))) (node (node (lf 6375858207) (lf 98962489376792) (lf 7969903271426765963326) (lf 6375858207)) (node (lf 55530505183301) (lf 9150503893848021368884) (lf 55530505183301) (lf 55530505183301)) (node (lf 69825364451407) (lf 1130500272888872972) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244321) (lf 8191020978444014092300) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 548869) (lf 3211569) (lf 6051252709085342334988) (lf 548869)) (node (lf 2886000675) (lf 139646432968728) (lf 2886000675) (lf 2886000675)) (node (lf 8412634141899923931268) (lf 900819985864589366) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6510338081) (lf 1103472078591655956) (lf 6510338081) (lf 6510338081))) (node (node (lf 42334217805837) (lf 3424613) (lf 855765300040679444) (lf 42334217805837)) (node (lf 95119232770189) (lf 85768349941788) (lf 95119232770189) (lf 95119232770189)) (node (lf 1495239061920055308) (lf 1144024264971190336) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 9224444023324234498218) (lf 1103492970118201376) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 12013756563) (lf 1138784) (lf 8191291199919214952470) (lf 12013756563)) (node (lf 1499191) (lf 13422362688) (lf 1499191) (lf 1499191)) (node (lf 14698586323) (lf 8855473093253559795784) (lf 14698586323) (lf 14698586323)) (node (lf 2007251) (lf 1103489673193881656) (lf 2007251) (lf 2007251))) (node (node (lf 85232590831888008332066826) (lf 125351037239307) (lf 7674674288259443916838) (lf 85232590831888008332066826)) (node (lf 12685107357) (lf 7527109346167288709164) (lf 12685107357) (lf 12685107357)) (node (lf 136903762043093) (lf 9372026978707803340900) (lf 136903762043093) (lf 136903762043093)) (node (lf 3252619) (lf 6493929528659879837704) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597587) (lf 3522875) (lf 7969822179145682452492) (lf 1597587)) (node (lf 125906229436579) (lf 1117009263874179096) (lf 125906229436579) (lf 125906229436579)) (node (lf 1646665) (lf 9371927874227233570870) (lf 1646665) (lf 1646665)) (node (lf 15772442819) (lf 137998642249748) (lf 15772442819) (lf 15772442819))) (node (node (lf 7527046286980775231620) (lf 3342703) (lf 6789122477532624715798) (lf 7527046286980775231620)) (node (lf 4228243499) (lf 1026906483659112476) (lf 4228243499) (lf 4228243499)) (node (lf 8707854109071898083468) (lf 1117009263874179136) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129856929895) (lf 1130507971080994852) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 117110136283269) (lf 98965375156276) (lf 7969786158045244817434) (lf 117110136283269)) (node (lf 100617327796375) (lf 126457259802696) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311307530437) (lf 9150548947436481200212) (lf 119311307530437) (lf 119311307530437)) (node (lf 8523800631) (lf 1130534361105285182) (lf 8523800631) (lf 8523800631))) (node (node (lf 15944730714125) (lf 963856087935844376) (lf 7969876238833885413418) (lf 15944730714125)) (node (lf 96114251522628260181950494) (lf 8412670155297269645356) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 122610379350219) (lf 1130494775062216712) (lf 122610379350219) (lf 122610379350219)) (node (lf 3162383) (lf 6272631650169745866760) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10000375941) (lf 3539277) (lf 7453160227091591118868) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 1144050653250650136) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027399305) (lf 1144016568389730362) (lf 14027399305) (lf 14027399305)) (node (lf 61029942616103) (lf 1130517865746268182) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 2214731789) (lf 100064886702104) (lf 7674593214670058078230) (lf 2214731789)) (node (lf 131953275011216) (lf 9372062967922403770396) (lf 131953275011216) (lf 131953275011216)) (node (lf 1958095) (lf 125351037239360) (lf 1958095) (lf 1958095)) (node (lf 140203907735759) (lf 1130507971215212582) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 118209782145171) (lf 102263910039610) (lf 7674728328156437577760) (lf 118209782145171)) (node (lf 66524279119897) (lf 136353669906516) (lf 66524279119897) (lf 66524279119897)) (node (lf 119311441748119) (lf 1144031961552781398) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056413) (lf 134704133898320) (lf 2056413) (lf 2056413))) (node (node (lf 8117414157133615939724) (lf 15301640216) (lf 8191210153817619808312) (lf 8117414157133615939724)) (node (lf 5570601027) (lf 981883680853590068) (lf 5570601027) (lf 5570601027)) (node (lf 14832804045) (lf 1130484879725854732) (lf 14832804045) (lf 14832804045)) (node (lf 3162395) (lf 5682263784414951669772) (lf 3162395) (lf 3162395)))) (node (node (node (lf 9664798852) (lf 3342681) (lf 7231844334202947633172) (lf 9664798852)) (node (lf 837764100167843978) (lf 9150395794262824747036) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 120410416455883) (lf 1080966172667281466) (lf 120410416455883) (lf 120410416455883)) (node (lf 13282196226605860044872) (lf 1130514567479771162) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 11879587985) (lf 963856091493089308) (lf 8781442895090918227990) (lf 11879587985)) (node (lf 1482805) (lf 117659824472116) (lf 1482805) (lf 1482805)) (node (lf 132505178595529) (lf 1117021358502264896) (lf 132505178595529) (lf 132505178595529)) (node (lf 7584161841) (lf 1130525563669954602) (lf 7584161841) (lf 7584161841))) (node (node (lf 31338296188949) (lf 136348770959424) (lf 7969822192339821985828) (lf 31338296188949)) (node (lf 105016045559979) (lf 16643981408) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332287348761) (lf 9372063002007264231514) (lf 53332287348761) (lf 53332287348761)) (node (lf 140204511707326) (lf 6493884492663606050824) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 53328528777241) (lf 918834384642424856) (lf 936856481612562500) (lf 53328528777241)) (node (lf 117111478853827) (lf 9150539922645040398388) (lf 117111478853827) (lf 117111478853827)) (node (lf 105785658228184424664121374) (lf 1103489670241091596) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3195173) (lf 5903633720499123699724) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 286739) (lf 3326257) (lf 7969714092754625363980) (lf 286739)) (node (lf 15235063971) (lf 109957605818392) (lf 15235063971) (lf 15235063971)) (node (lf 15503794371) (lf 1026920777310011446) (lf 15503794371) (lf 15503794371)) (node (lf 12986944728738332016672) (lf 1103478675661520916) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 81000834017453136398098442) (lf 3228009) (lf 7969903248337021779988) (lf 81000834017453136398098442)) (node (lf 97318390243469) (lf 1144000075715313692) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082829) (lf 112156629106752) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175177963) (lf 1103500666699710496) (lf 16175177963) (lf 16175177963))) (node (node (lf 46732801122323) (lf 16644137080) (lf 8781623039076013375510) (lf 46732801122323)) (node (lf 34638307680295) (lf 14630469696) (lf 34638307680295) (lf 34638307680295)) (node (lf 14430134467) (lf 8412670172889455689804) (lf 14430134467) (lf 14430134467)) (node (lf 2056371) (lf 1103503966845255736) (lf 2056371) (lf 2056371))) (node (node (lf 102814874558611) (lf 136347495694343) (lf 8781478932684030279718) (lf 102814874558611)) (node (lf 851282596235411612) (lf 918828887084367916) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 119311374647496) (lf 9372063014101892137072) (lf 119311374647496) (lf 119311374647496)) (node (lf 3178761) (lf 675614717875765256) (lf 3178761) (lf 3178761)))) (node (node (node (lf 872488965) (lf 3309887) (lf 8781532961585907662860) (lf 872488965)) (node (lf 810742502000967812) (lf 1117010363385823256) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 57730333745221) (lf 1116992771199860790) (lf 57730333745221) (lf 57730333745221)) (node (lf 57731139018789) (lf 1103469879702585366) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 253963) (lf 3506547) (lf 7674566193072293806102) (lf 253963)) (node (lf 7449600047) (lf 1144000075715575836) (lf 7449600047) (lf 7449600047)) (node (lf 7449747535) (lf 1026938369496236096) (lf 7449747535) (lf 7449747535)) (node (lf 69826438324327) (lf 1103496268921569316) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 954862087049461892) (lf 981883684142137396) (lf 6125057710773940551712) (lf 954862087049461892)) (node (lf 828762948696850582) (lf 117661435084876) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 121510599237781) (lf 1117009263874277460) (lf 121510599237781) (lf 121510599237781)) (node (lf 2039929) (lf 1103503967650562116) (lf 2039929) (lf 2039929))) (node (node (lf 1279038238836817932) (lf 1116978477548142616) (lf 8781623050071129653290) (lf 1279038238836817932)) (node (lf 17047216314) (lf 1116987273641721900) (lf 17047216314) (lf 17047216314)) (node (lf 122610245066955) (lf 1103483072902791176) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293455) (lf 6494019600652427411464) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13221666949) (lf 3260753) (lf 8781325800401094754324) (lf 13221666949)) (node (lf 126456052375714) (lf 109961632350236) (lf 126456052375714) (lf 126456052375714)) (node (lf 119310502109321) (lf 8043699252721969889338) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911015) (lf 134700241584150) (lf 16040911015) (lf 16040911015))) (node (node (lf 3288473609) (lf 112159514787864) (lf 6494019608349008805910) (lf 3288473609)) (node (lf 3691421747) (lf 116559775957036) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192783) (lf 136347495694400) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203773452495) (lf 1130525563401519142) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14362787991) (lf 981886982677020730) (lf 7969903254934091546656) (lf 14362787991)) (node (lf 136351858475188) (lf 128657222615126) (lf 136351858475188) (lf 136351858475188)) (node (lf 14967038163) (lf 9372062999808240975958) (lf 14967038163) (lf 14967038163)) (node (lf 2007229) (lf 1130525566756962392) (lf 2007229) (lf 2007229))) (node (node (lf 2214846487) (lf 819749693805658136) (lf 7969903268128231079992) (lf 2214846487)) (node (lf 15235326147) (lf 1080962874132135988) (lf 15235326147) (lf 15235326147)) (node (lf 1826911) (lf 1130488178260787212) (lf 1826911) (lf 1826911)) (node (lf 3293467) (lf 6272559594774731063308) (lf 3293467) (lf 3293467)))) (node (node (node (lf 13422952585) (lf 3473755) (lf 720657311219318804) (lf 13422952585)) (node (lf 1053944578863022218) (lf 8633895967397272535068) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8043708269824413548682) (lf 8855491099955487916090) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1630363545429098570) (lf 137999044902938) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1204243) (lf 1053928081825431563) (lf 8191183113528157863958) (lf 1204243)) (node (lf 1387139475112755220) (lf 131953475846196) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 132505178546321) (lf 1144050653250650176) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507057660081) (lf 1103489672657010736) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 48932092846101) (lf 112159514951756) (lf 7969903257133114802212) (lf 48932092846101)) (node (lf 103916399583387) (lf 136354743648356) (lf 103916399583387) (lf 103916399583387)) (node (lf 66526963769429) (lf 1144039658134208608) (lf 66526963769429) (lf 66526963769429)) (node (lf 1040497) (lf 5534689829625983565832) (lf 1040497) (lf 1040497))) (node (node (lf 87045020344130017658339344) (lf 102258876825624) (lf 8781587038866296668234) (lf 87045020344130017658339344)) (node (lf 117111747322053) (lf 1053941275965521972) (lf 117111747322053) (lf 117111747322053)) (node (lf 140202699612375) (lf 1130517865075179532) (lf 140202699612375) (lf 140202699612375)) (node (lf 3260711) (lf 6493929530858903093260) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1138821) (lf 3473717) (lf 6789149493632830849036) (lf 1138821)) (node (lf 12013887651) (lf 112156629106712) (lf 12013887651) (lf 12013887651)) (node (lf 15503843523) (lf 1144014369366474806) (lf 15503843523) (lf 15503843523)) (node (lf 7181492323) (lf 1130507970007253012) (lf 7181492323) (lf 7181492323))) (node (node (lf 112711552868493) (lf 3441003) (lf 1071938082557460500) (lf 112711552868493)) (node (lf 8707709976289488486540) (lf 918820092333621276) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306155323589) (lf 1117004865827602496) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175177957) (lf 137999447556128) (lf 16175177957) (lf 16175177957))) (node (node (lf 46732801187861) (lf 94567328645164) (lf 6125039693076896153626) (lf 46732801187861)) (node (lf 105015777091763) (lf 15704342592) (lf 105015777091763) (lf 105015777091763)) (node (lf 8043744303020015894674) (lf 1080976068271931468) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1126034062429536434) (lf 1130511271360757822) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 837755303000948874) (lf 1117021359777448042) (lf 8781623047872106397734) (lf 837755303000948874)) (node (lf 35738356211759) (lf 1053936877918748716) (lf 35738356211759) (lf 35738356211759)) (node (lf 136354006204616) (lf 1130484879457419272) (lf 136354006204616) (lf 136354006204616)) (node (lf 3293449) (lf 6051252706886319079432) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409392645) (lf 3195205) (lf 8781623033578455236620) (lf 1409392645)) (node (lf 8412526040113556504708) (lf 125351037239320) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933703852041) (lf 954865381221597242) (lf 48933703852041) (lf 48933703852041)) (node (lf 130307497681061) (lf 1130496975025029142) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 647215) (lf 3187075) (lf 6272631657866327261206) (lf 647215)) (node (lf 62126769446957) (lf 9150611967044938924060) (lf 62126769446957) (lf 62126769446957)) (node (lf 14027448523) (lf 1144031961552699456) (lf 14027448523) (lf 14027448523)) (node (lf 110621361578709332567638062) (lf 1130525563267301412) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 30238650343447) (lf 837769590141796359) (lf 6789149504627947126816) (lf 30238650343447)) (node (lf 35737953558581) (lf 131955086458956) (lf 35737953558581) (lf 35737953558581)) (node (lf 9002984002601856041108) (lf 9372062998708729348180) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16712106200) (lf 1130517869235929162) (lf 16712106200) (lf 16712106200))) (node (node (lf 121506840682651) (lf 12214255640) (lf 7969849220534656024624) (lf 121506840682651)) (node (lf 35738356162593) (lf 9372062976718496792620) (lf 35738356162593) (lf 35738356162593)) (node (lf 9224371956933029675210) (lf 1130514566271811592) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211543) (lf 7674728314962298044424) (lf 3211543) (lf 3211543)))) (node (node (node (lf 188423) (lf 3424597) (lf 6272586620770541846548) (lf 188423)) (node (lf 58826892337187) (lf 774704902110019612) (lf 58826892337187) (lf 58826892337187)) (node (lf 50032947060803) (lf 954865382027067450) (lf 50032947060803) (lf 50032947060803)) (node (lf 57731273498697) (lf 1103472078994309146) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 5436219409) (lf 10470121500) (lf 7674611229068567592982) (lf 5436219409)) (node (lf 12550840499) (lf 125355869110316) (lf 12550840499) (lf 12550840499)) (node (lf 62128917192777) (lf 1080989262411497536) (lf 62128917192777) (lf 62128917192777)) (node (lf 1144046262788374734) (lf 1130500274902138922) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 31337759301653) (lf 1053944576715079738) (lf 8781623044573571514400) (lf 31337759301653)) (node (lf 16644513972) (lf 126458467762266) (lf 16644513972) (lf 16644513972)) (node (lf 999917878962176150) (lf 1080983764853325914) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 1126034063100707004) (lf 134705073422430) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 4228112411) (lf 1116987273641295896) (lf 936849884542795832) (lf 4228112411)) (node (lf 14161633475) (lf 900818887963639860) (lf 14161633475) (lf 14161633475)) (node (lf 69825498701911) (lf 1130493675819008012) (lf 69825498701911) (lf 69825498701911)) (node (lf 3490077) (lf 7231790286609372577804) (lf 3490077) (lf 3490077)))) (node (node (node (lf 352267) (lf 3277151) (lf 738671709728833556) (lf 352267)) (node (lf 24741897609229) (lf 8043618171436002656284) (lf 24741897609229) (lf 24741897609229)) (node (lf 8634058124478159274122) (lf 918844280247222336) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407546245323) (lf 1130494776672829472) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 5570256915) (lf 12214951990) (lf 7453367393773962166294) (lf 5570256915)) (node (lf 99517816152213) (lf 116560447045686) (lf 99517816152213) (lf 99517816152213)) (node (lf 1080978823360118928) (lf 963880277863219272) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 132507124760752) (lf 1130517867491098672) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 48932092846089) (lf 1026937269984591883) (lf 6789167522324991524902) (lf 48932092846089)) (node (lf 102816351084699) (lf 139653681234026) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526426865689) (lf 1080992560946430048) (lf 66526426865689) (lf 66526426865689)) (node (lf 991329) (lf 6493920521460625080328) (lf 991329) (lf 991329))) (node (node (lf 10805805200) (lf 116553870213144) (lf 8781623070961850581072) (lf 10805805200)) (node (lf 117111478853765) (lf 9371999930721760002100) (lf 117111478853765) (lf 117111478853765)) (node (lf 139652943790294) (lf 134699570495500) (lf 139652943790294) (lf 139652943790294)) (node (lf 3195179) (lf 7674521151578461880332) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 90117) (lf 3375405) (lf 6272586616372495335436) (lf 90117)) (node (lf 1335331) (lf 128649974513688) (lf 1335331) (lf 1335331)) (node (lf 125908377182341) (lf 8633913996089433210934) (lf 125908377182341) (lf 125908377182341)) (node (lf 53332690018337) (lf 1130488178797658132) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1663115) (lf 3440993) (lf 7674638249566820237332) (lf 1663115)) (node (lf 103915728511147) (lf 954848888547180572) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535388872717) (lf 1053952271081603136) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407411765419) (lf 1103486373048336416) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 10403111059) (lf 14630871130) (lf 7969903249436533407766) (lf 10403111059)) (node (lf 9002857885867424759956) (lf 119859250413626) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6107603027) (lf 1117002666804510792) (lf 6107603027) (lf 6107603027)) (node (lf 679987) (lf 134701986414640) (lf 679987) (lf 679987))) (node (node (lf 50031738724379) (lf 1053962168901124186) (lf 7010591501604692099110) (lf 50031738724379)) (node (lf 9224227823600260169882) (lf 7822239236948668891180) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 103971162662587912732344344) (lf 1144050653250650208) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3187075) (lf 8191020976244990836744) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335435) (lf 3359035) (lf 7969786150348663422988) (lf 1335435)) (node (lf 10773132750418740527108) (lf 963886874261880856) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 126458200129730) (lf 9150539923744552026166) (lf 126458200129730) (lf 126458200129730)) (node (lf 15772475619) (lf 1103500665894404116) (lf 15772475619) (lf 15772475619))) (node (node (lf 7526974222789667537028) (lf 3244399) (lf 6125039690877872898070) (lf 7526974222789667537028)) (node (lf 4228259887) (lf 9371909845535072895004) (lf 4228259887) (lf 4228259887)) (node (lf 8707800064226900869260) (lf 1026937269984591936) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906480301) (lf 1130500274499485732) (lf 15906480301) (lf 15906480301))) (node (node (lf 99516339626117) (lf 819754097556504628) (lf 738675008263716890) (lf 99516339626117)) (node (lf 101717107859607) (lf 116561655005256) (lf 101717107859607) (lf 101717107859607)) (node (lf 12544182333624451366932) (lf 9372062994310682837068) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 8121147479) (lf 1130525565012131902) (lf 8121147479) (lf 8121147479))) (node (node (lf 1286173) (lf 900805692213133336) (lf 828755796904312874) (lf 1286173)) (node (lf 96114251527134608856891422) (lf 8043699245025388494892) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 1558297154224275482) (lf 1130491476527284232) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260685) (lf 7674566185375712411656) (lf 3260685) (lf 3260685)))) (node (node (node (lf 10000343173) (lf 3440973) (lf 6493929535256949604372) (lf 10000343173)) (node (lf 10847144907794593103878) (lf 1144039658134208536) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14564270277) (lf 1053944574500143162) (lf 14564270277) (lf 14564270277)) (node (lf 9003074083391570215076) (lf 1103492969447112726) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 13825605770) (lf 196619) (lf 7969732112650693017622) (lf 13825605770)) (node (lf 132503030833297) (lf 9371999917527620468764) (lf 132503030833297) (lf 132503030833297)) (node (lf 14966972619) (lf 1080983764853276736) (lf 14966972619) (lf 14966972619)) (node (lf 132507192090831) (lf 1103483074916057126) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 84023517546404981246148614) (lf 100064887046198) (lf 8191183119025716002848) (lf 84023517546404981246148614)) (node (lf 66524279136281) (lf 125358553464916) (lf 66524279136281) (lf 66524279136281)) (node (lf 12618104422856315822162) (lf 1053959967663194198) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 2056411) (lf 1130534361910591562) (lf 2056411) (lf 2056411))) (node (node (lf 6936696433977169445004) (lf 14227767320) (lf 972874283515314224) (lf 6936696433977169445004)) (node (lf 11806208975238511067168) (lf 918833285130879028) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 14832853205) (lf 134699302060040) (lf 14832853205) (lf 14832853205)) (node (lf 3408153) (lf 936823496263729160) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9740205138888510980100) (lf 3424599) (lf 6493974571253223391252) (lf 9740205138888510980100)) (node (lf 102815948431523) (lf 810733699129049116) (lf 102815948431523) (lf 102815948431523)) (node (lf 99740291179273090748661770) (lf 8855419042361449857082) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66527500738633) (lf 1103483074110750746) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10805715081) (lf 85771235622940) (lf 7674638250666331865110) (lf 10805715081)) (node (lf 12282388627) (lf 12080119860) (lf 12282388627) (lf 12282388627)) (node (lf 101553901350691461164236816) (lf 1117019159478976576) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 62129856913457) (lf 1130517867088445482) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 48929945346057) (lf 119856096297024) (lf 792723701350400036) (lf 48929945346057)) (node (lf 1414164371814629402) (lf 15435874400) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 48934106603545) (lf 8855491117547673960538) (lf 48934106603545) (lf 48934106603545)) (node (lf 69826438225983) (lf 5460866824533992112136) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1318945) (lf 1116991671687872536) (lf 7969930293024530235454) (lf 1318945)) (node (lf 55531042054213) (lf 9371864822732938641460) (lf 55531042054213) (lf 55531042054213)) (node (lf 105785658228184424664186958) (lf 1103483073171226636) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3277089) (lf 666609717644263436) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 548871) (lf 3244337) (lf 6272613637970259607564) (lf 548871)) (node (lf 11208532131) (lf 918844280247222296) (lf 11208532131) (lf 11208532131)) (node (lf 8412670170696942895236) (lf 918834384642506806) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6510288977) (lf 1103473178103300116) (lf 6510288977) (lf 6510288977))) (node (node (lf 80999653353768227677749252) (lf 3457381) (lf 7453367392674450538516) (lf 80999653353768227677749252)) (node (lf 130303739125925) (lf 1026906483658850332) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912724082885) (lf 954875276826345536) (lf 114912724082885) (lf 114912724082885)) (node (lf 9224444023324234301610) (lf 1130514567882424352) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 14161240211) (lf 16107044871) (lf 936831192845123606) (lf 14161240211)) (node (lf 34638441930791) (lf 13690830912) (lf 34638441930791) (lf 34638441930791)) (node (lf 14295916739) (lf 9150620998433449492552) (lf 14295916739) (lf 14295916739)) (node (lf 2007219) (lf 1103492971728814136) (lf 2007219) (lf 2007219))) (node (node (lf 85232590957989897477251082) (lf 128649974775819) (lf 7969822193439333613606) (lf 85232590957989897477251082)) (node (lf 12685058221) (lf 8043618180232095678508) (lf 12685058221) (lf 12685058221)) (node (lf 136903762043081) (lf 9371999958209550696550) (lf 136903762043081) (lf 136903762043081)) (node (lf 3260675) (lf 6789077433839769534472) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597603) (lf 3162431) (lf 7969849200743446724620) (lf 1597603)) (node (lf 125906229502117) (lf 1144030862041055256) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933703852101) (lf 1026920777310273590) (lf 48933703852101) (lf 48933703852101)) (node (lf 15772442787) (lf 1103512760522489876) (lf 15772442787) (lf 15772442787))) (node (node (lf 253969) (lf 3482023) (lf 7010483406417541988374) (lf 253969)) (node (lf 7449468971) (lf 1053928081825988636) (lf 7449468971) (lf 7449468971)) (node (lf 1695823) (lf 1144030862041055296) (lf 1695823) (lf 1695823)) (node (lf 69826572574827) (lf 1103489671851704356) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 810733704834072708) (lf 918833289358835764) (lf 8191210137324945391642) (lf 810733704834072708)) (node (lf 105015642742935) (lf 131954818023496) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311307530389) (lf 1035944469373648980) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986798679) (lf 1130514570298343492) (lf 7986798679) (lf 7986798679))) (node (node (lf 18143888187405) (lf 85768349646872) (lf 7969903260431649685546) (lf 18143888187405)) (node (lf 140200551866551) (lf 8486457131592242069548) (lf 140200551866551) (lf 140200551866551)) (node (lf 122610379350171) (lf 1130496974085505032) (lf 122610379350171) (lf 122610379350171)) (node (lf 3211535) (lf 6493992579054663139336) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11074117765) (lf 3178833) (lf 7674521155976508391444) (lf 11074117765)) (node (lf 127005875298467) (lf 98966515908636) (lf 127005875298467) (lf 127005875298467)) (node (lf 14564270217) (lf 8043681238323460374586) (lf 14564270217) (lf 14564270217)) (node (lf 16040911075) (lf 1103500666028621846) (lf 16040911075) (lf 16040911075))) (node (node (lf 3288473613) (lf 102263909990424) (lf 7969741119849947774998) (lf 3288473613)) (node (lf 131953275011216) (lf 102266124582956) (lf 131953275011216) (lf 131953275011216)) (node (lf 16040845519) (lf 126450683084864) (lf 16040845519) (lf 16040845519)) (node (lf 140203773485287) (lf 1130514568285077542) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 12215050386) (lf 918836587893719098) (lf 8191237162221244547104) (lf 12215050386)) (node (lf 66524816023577) (lf 119861129461846) (lf 66524816023577) (lf 66524816023577)) (node (lf 14967054551) (lf 9150611998930776129622) (lf 14967054551) (lf 14967054551)) (node (lf 2056381) (lf 1103512764549021776) (lf 2056381) (lf 2056381))) (node (node (lf 8117414155484147122316) (lf 15704342552) (lf 7453367412465659838520) (lf 8117414155484147122316)) (node (lf 1614019) (lf 98962489475124) (lf 1614019) (lf 1614019)) (node (lf 14832803997) (lf 1103464381473275916) (lf 14832803997) (lf 14832803997)) (node (lf 3195163) (lf 5903624713299868942348) (lf 3195163) (lf 3195163)))) (node (node (node (lf 109960827576452) (lf 3359067) (lf 7453205263087864905748) (lf 109960827576452)) (node (lf 1053936882281627786) (lf 819740898383806492) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 120410282221763) (lf 1116994970223116346) (lf 120410282221763) (lf 120410282221763)) (node (lf 13282196226605860028488) (lf 1130517866014703642) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 14027071633) (lf 981870490002604060) (lf 7453313350578433622038) (lf 14027071633)) (node (lf 1387139475112869924) (lf 119858847760436) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 132505178579145) (lf 1144042956669141056) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129454063665) (lf 138000118644778) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 48930482233365) (lf 139646432968715) (lf 8191183121224739258404) (lf 48930482233365)) (node (lf 105016045559963) (lf 17046683744) (lf 105016045559963) (lf 105016045559963)) (node (lf 66526426882121) (lf 1035953265466703968) (lf 66526426882121) (lf 66526426882121)) (node (lf 140204511576254) (lf 7231754255613330292744) (lf 140204511576254) (lf 140204511576254))) (node (node (lf 53330676293661) (lf 100062001020952) (lf 972885278631592004) (lf 53330676293661)) (node (lf 125907571876035) (lf 8043744285419708792884) (lf 125907571876035) (lf 125907571876035)) (node (lf 105785658228184424395685918) (lf 1103492968776024076) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3162407) (lf 6051207673089068548108) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 548883) (lf 3375413) (lf 720652913172807692) (lf 548883)) (node (lf 11476983971) (lf 1080973869248479256) (lf 11476983971) (lf 11476983971)) (node (lf 15503843529) (lf 1053942375476887606) (lf 15503843529) (lf 15503843529)) (node (lf 1859683) (lf 1130500273425743892) (lf 1859683) (lf 1859683))) (node (node (lf 112709673787525) (lf 3309929) (lf 909808495569223700) (lf 112709673787525)) (node (lf 6936768500368374268044) (lf 900805693824106524) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121509793849541) (lf 1026932871938015296) (lf 121509793849541) (lf 121509793849541)) (node (lf 15906726117) (lf 1103503965234642976) (lf 15906726117) (lf 15906726117))) (node (node (lf 29139004497941) (lf 17046790270) (lf 8781650060673777647638) (lf 29139004497941)) (node (lf 34638307581975) (lf 786496) (lf 34638307581975) (lf 34638307581975)) (node (lf 14430134419) (lf 9150548943038434689100) (lf 14430134419) (lf 14430134419)) (node (lf 1859795) (lf 134702523285560) (lf 1859795) (lf 1859795))) (node (node (lf 120407060603027) (lf 136347495694347) (lf 8191210143922015158310) (lf 120407060603027)) (node (lf 1564735) (lf 954857684640202796) (lf 1564735) (lf 1564735)) (node (lf 136354006221012) (lf 1103458883646619656) (lf 136354006221012) (lf 136354006221012)) (node (lf 3211529) (lf 8781325793804024987656) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1409359877) (lf 3350935) (lf 7969903243938975268876) (lf 1409359877)) (node (lf 1026919682631049378) (lf 1144031961552699416) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 48933166948361) (lf 1144014369366736950) (lf 48933166948361) (lf 48933166948361)) (node (lf 1603338648727339076) (lf 1130491477466808342) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 647179) (lf 3539315) (lf 7969714098252183502870) (lf 647179)) (node (lf 1450033) (lf 8486529180390187106332) (lf 1450033) (lf 1450033)) (node (lf 6375989323) (lf 1053959967663112256) (lf 6375989323) (lf 6375989323)) (node (lf 69826438324303) (lf 1130517866685792292) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7822230220957683957892) (lf 98965375418420) (lf 6272631663363885400096) (lf 7822230220957683957892)) (node (lf 855785096552431766) (lf 119860458373196) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 119311307415701) (lf 1144030862041153620) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121032793) (lf 134703328591940) (lf 8121032793) (lf 8121032793))) (node (node (lf 1279039888305586188) (lf 1144000075715018776) (lf 7453313364872084783152) (lf 1279039888305586188)) (node (lf 17047216310) (lf 1144008871808598060) (lf 17047216310) (lf 17047216310)) (node (lf 122610245066907) (lf 1130504670667014152) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326223) (lf 7969822176946659196936) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13221798021) (lf 3293521) (lf 5903651739295679725588) (lf 13221798021)) (node (lf 15436529831) (lf 116558702215196) (lf 15436529831) (lf 15436529831)) (node (lf 119311039013001) (lf 8855355991966666555450) (lf 119311039013001) (lf 119311039013001)) (node (lf 130857387704486) (lf 1103512760656707606) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 5435957257) (lf 116557561364504) (lf 6789167513528898502678) (lf 5435957257)) (node (lf 3959857203) (lf 117659287601196) (lf 3959857203) (lf 3959857203)) (node (lf 53331750395977) (lf 139646433230912) (lf 53331750395977) (lf 53331750395977)) (node (lf 9372026984762366017742) (lf 134701315325990) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 117659959222418) (lf 102261024309259) (lf 909815092638990368) (lf 117659959222418)) (node (lf 136351858475188) (lf 136353804124246) (lf 136351858475188) (lf 136351858475188)) (node (lf 122609976631447) (lf 1026940568519573594) (lf 122609976631447) (lf 122609976631447)) (node (lf 1941725) (lf 134704670769240) (lf 1941725) (lf 1941725))) (node (node (lf 4228128799) (lf 94562295316504) (lf 909828286778523704) (lf 4228128799)) (node (lf 1663171) (lf 1116991671687970868) (lf 1663171) (lf 1663171)) (node (lf 53332690034775) (lf 1103469879031496716) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326235) (lf 6493920523659648335884) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1138699) (lf 3162463) (lf 6493992585651732906004) (lf 1138699)) (node (lf 1417261) (lf 9150404801462079504412) (lf 1417261) (lf 1417261)) (node (lf 8634004080183119200394) (lf 9371999934020294885434) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1630363545429098538) (lf 1130534358689366042) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1543675923) (lf 11543863340) (lf 8781478923887937257494) (lf 1543675923)) (node (lf 103916265447603) (lf 136351522422836) (lf 103916265447603) (lf 103916265447603)) (node (lf 1080978823360118984) (lf 8855355999663247949896) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 132507124990160) (lf 1130511270421233712) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 31338296188937) (lf 1026932874555457612) (lf 8191264186018032074788) (lf 31338296188937)) (node (lf 105015911276715) (lf 131956831289446) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332287332377) (lf 1053968763756265568) (lf 53332287332377) (lf 53332287332377)) (node (lf 1040481) (lf 5682263782215928414216) (lf 1040481) (lf 1040481))) (node (node (lf 87046200935750735069642768) (lf 1144016568389681176) (lf 8191327257303536304202) (lf 87046200935750735069642768)) (node (lf 125907840344261) (lf 1080962874132398132) (lf 125907840344261) (lf 125907840344261)) (node (lf 140202699612367) (lf 1103500665357533196) (lf 140202699612367) (lf 140202699612367)) (node (lf 3309863) (lf 6789077436038792790028) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204357) (lf 3506485) (lf 7231889365801174908940) (lf 1204357)) (node (lf 15235113123) (lf 1026932871938015256) (lf 15235113123) (lf 15235113123)) (node (lf 15503909059) (lf 9371846809433940754486) (lf 15503909059) (lf 15503909059)) (node (lf 15504023779) (lf 1103489670777962516) (lf 15504023779) (lf 15504023779))) (node (node (lf 112710479093893) (lf 3457387) (lf 5903651740395191353366) (lf 112710479093893)) (node (lf 8707709974640019669132) (lf 8633995046589074866204) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724033677) (lf 1144026463994478656) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175177933) (lf 1130534359092019232) (lf 16175177933) (lf 16175177933))) (node (node (lf 83418980732527781374738436) (lf 918828891312324652) (lf 6272613645666841002010) (lf 83418980732527781374738436)) (node (lf 101717107957927) (lf 16107044928) (lf 101717107957927) (lf 101717107957927)) (node (lf 1744981) (lf 1117004865827766348) (lf 1744981) (lf 1744981)) (node (lf 2040053) (lf 1103492972131467326) (lf 2040053) (lf 2040053))) (node (node (lf 981870491076804746) (lf 10469212184) (lf 7969786166841337839658) (lf 981870491076804746)) (node (lf 69823350956087) (lf 1116987273641459756) (lf 69823350956087) (lf 69823350956087)) (node (lf 1794139) (lf 1103464381204840456) (lf 1794139) (lf 1794139)) (node (lf 3326217) (lf 6493974564656153624584) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483134469) (lf 3490121) (lf 5682272796012252938260) (lf 2483134469)) (node (lf 1026919682631049348) (lf 128649974775832) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 57729796874249) (lf 963872580610555962) (lf 57729796874249) (lf 57729796874249)) (node (lf 125909316706469) (lf 1130500273559961622) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 81605370723245044590002182) (lf 3219847) (lf 6493992586751244533782) (lf 81605370723245044590002182)) (node (lf 11215908654132681342992) (lf 9371972895929856196636) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1712335) (lf 119853210615872) (lf 1712335) (lf 1712335)) (node (lf 110621361578709332299202606) (lf 1103512761596231716) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 47832447000599) (lf 837769595577647158) (lf 7674593220167616217120) (lf 47832447000599)) (node (lf 31339772813337) (lf 136353133035596) (lf 31339772813337) (lf 31339772813337)) (node (lf 9003002017000365523092) (lf 981902372954128470) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712106168) (lf 1130522267282505802) (lf 16712106168) (lf 16712106168))) (node (node (lf 86322065875085) (lf 12482723864) (lf 8191210149419573297200) (lf 86322065875085)) (node (lf 4362592305) (lf 837768491032854580) (lf 4362592305) (lf 4362592305)) (node (lf 9224371956933029675162) (lf 1130517864806744072) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227927) (lf 7969876220142187741192) (lf 3227927) (lf 3227927)))) (node (node (node (lf 319495) (lf 3473749) (lf 7010456383720266088468) (lf 319495)) (node (lf 58827831877675) (lf 7527046286976412385308) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829979623499) (lf 8043744288718243676218) (lf 58829979623499) (lf 58829979623499)) (node (lf 66528037642343) (lf 1130493676758532122) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9731940489) (lf 810733698323546123) (lf 7969759134248457289750) (lf 9731940489)) (node (lf 12148170915) (lf 131952938975276) (lf 12148170915) (lf 12148170915)) (node (lf 101553310987325458780586000) (lf 1117018059967332416) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1144046262788341966) (lf 1103483075184492586) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 18143619768329) (lf 1144016569262653498) (lf 6789149506826970382372) (lf 18143619768329)) (node (lf 1531963) (lf 128657491050586) (lf 1531963) (lf 1531963)) (node (lf 1777753) (lf 1117012562409160794) (lf 1777753) (lf 1777753)) (node (lf 2089087) (lf 138003608305758) (lf 2089087) (lf 2089087))) (node (node (lf 6375596059) (lf 819754091852234776) (lf 8781587028970692018232) (lf 6375596059)) (node (lf 15235375299) (lf 9150485879449511854132) (lf 15235375299) (lf 15235375299)) (node (lf 69825498701903) (lf 1130494775330652172) (lf 69825498701903) (lf 69825498701903)) (node (lf 3522845) (lf 7453151215494289850380) (lf 3522845) (lf 3522845)))) (node (node (node (lf 614411) (lf 3318163) (lf 6789149498030877360148) (lf 614411)) (node (lf 26941055082509) (lf 837755299040804892) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679437) (lf 963880277192015936) (lf 1679437) (lf 1679437)) (node (lf 131407546245291) (lf 1130496975696117792) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 10134659219) (lf 12483387450) (lf 7674728322658879438870) (lf 10134659219)) (node (lf 103916265447589) (lf 12214599734) (lf 103916265447589) (lf 103916265447589)) (node (lf 1080978823360086160) (lf 9150548940839411433544) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 132506990543024) (lf 1103500667773452336) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 84628054252200188107210772) (lf 1053958868151468043) (lf 7453250308979743342630) (lf 84628054252200188107210772)) (node (lf 9224227824150620029098) (lf 136355548954736) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 66526963769417) (lf 1117021358502264928) (lf 66526963769417) (lf 66526963769417)) (node (lf 991297) (lf 6789068426640514777096) (lf 991297) (lf 991297))) (node (node (lf 10805805200) (lf 117653516058648) (lf 1071975465952804952) (lf 10805805200)) (node (lf 125907571875973) (lf 9372062981116543303732) (lf 125907571875973) (lf 125907571875973)) (node (lf 139652943790286) (lf 137998105378828) (lf 139652943790286) (lf 139652943790286)) (node (lf 3244331) (lf 7969669056758351577100) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 155653) (lf 3457325) (lf 7010456379322219577356) (lf 155653)) (node (lf 2617548835) (lf 131948912050200) (lf 2617548835) (lf 2617548835)) (node (lf 8412670172896167502018) (lf 9150422830154240180278) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6510338129) (lf 1103469879568367636) (lf 6510338129) (lf 6510338129))) (node (node (lf 1155085) (lf 3514795) (lf 7969786154746709934100) (lf 1155085)) (node (lf 97318390292621) (lf 963856087936139292) (lf 97318390292621) (lf 97318390292621)) (node (lf 1495239061920104516) (lf 1080973869248479296) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 129207851638955) (lf 1130507970812559392) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 12013723795) (lf 786439) (lf 909809595080851478) (lf 12013723795)) (node (lf 9002857884217955877012) (lf 12483035194) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6107619411) (lf 1144024264971386952) (lf 6107619411) (lf 6107619411)) (node (lf 1666396739890462770) (lf 1130534360165761072) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 50031738740763) (lf 1080983766665396314) (lf 7231952430489609371686) (lf 50031738740763)) (node (lf 12685107381) (lf 837764092986343468) (lf 12685107381) (lf 12685107381)) (node (lf 103972048137830297584074776) (lf 9150639028225121796196) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3195139) (lf 666607518621007880) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597579) (lf 3391803) (lf 792710507210866700) (lf 1597579)) (node (lf 99517413499043) (lf 116554675683352) (lf 99517413499043) (lf 99517413499043)) (node (lf 126458200178888) (lf 963870382258569270) (lf 126458200178888) (lf 126458200178888)) (node (lf 15504007363) (lf 1103503964429336596) (lf 15504007363) (lf 15504007363))) (node (node (lf 7527046280383705464964) (lf 3285391) (lf 6272613643467817746454) (lf 7527046280383705464964)) (node (lf 7449485359) (lf 8634058096983858167836) (lf 7449485359) (lf 7449485359)) (node (lf 8707854109071898132620) (lf 1053958868151468096) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8855504637150434525356) (lf 1103483074781839396) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 117108525670533) (lf 837768490630152203) (lf 6789149501329412243482) (lf 117108525670533)) (node (lf 105015642841255) (lf 13422559304) (lf 105015642841255) (lf 105015642841255)) (node (lf 1531270608053633044) (lf 963886874932985940) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8121147447) (lf 134702925938750) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143888236565) (lf 918820090991050776) (lf 7453340383171314171946) (lf 18143888236565)) (node (lf 96114251527134608856825886) (lf 918828888426643500) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1558297154224209946) (lf 1103472077786349576) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3293453) (lf 7969714090555602108424) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11074084997) (lf 3457357) (lf 6789077440436839301140) (lf 11074084997)) (node (lf 10847144912192639614982) (lf 1144040757645852696) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13490495625) (lf 1080966172667019322) (lf 13490495625) (lf 13490495625)) (node (lf 1099008066820014244) (lf 1130514567211335702) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1187857) (lf 1138712) (lf 6494001593950499291158) (lf 1187857)) (node (lf 11879678096) (lf 9150666010240467468316) (lf 11879678096) (lf 11879678096)) (node (lf 16040714443) (lf 1117012562409111616) (lf 16040714443) (lf 16040714443)) (node (lf 140203907735783) (lf 1130504672680280102) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 84023517546408279848181766) (lf 1053942377691824182) (lf 7231979448788838760480) (lf 84023517546408279848181766)) (node (lf 35737953542169) (lf 126458065109076) (lf 35737953542169) (lf 35737953542169)) (node (lf 103367511432038939215151126) (lf 1080981565830070358) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056379) (lf 1103500669920936016) (lf 2056379) (lf 2056379))) (node (node (lf 8117288054694580748428) (lf 14630469656) (lf 8781623053369664536624) (lf 8117288054694580748428)) (node (lf 1597507) (lf 954862082686713908) (lf 1597507) (lf 1597507)) (node (lf 14832853197) (lf 1130534357481406472) (lf 14832853197) (lf 14832853197)) (node (lf 3424537) (lf 972852293282758664) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9740205143286557491204) (lf 3490135) (lf 6789122476433113088020) (lf 9740205143286557491204)) (node (lf 129205167038635) (lf 810733701276532764) (lf 129205167038635) (lf 129205167038635)) (node (lf 99740291233317385855918090) (lf 9371927876426256826426) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 66528037642313) (lf 1130507970409906202) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11879456905) (lf 918820095219302428) (lf 7969786155846221561878) (lf 11879456905)) (node (lf 12550824099) (lf 109963242962996) (lf 12550824099) (lf 12550824099)) (node (lf 114912858317001) (lf 1144040757645852736) (lf 114912858317001) (lf 114912858317001)) (node (lf 7584210993) (lf 1103500667370799146) (lf 7584210993) (lf 7584210993))) (node (node (lf 48932092846103) (lf 9328918592) (lf 7453313358275015016484) (lf 48932092846103)) (node (lf 1414164371814563866) (lf 15704342624) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 53332287348809) (lf 9371999951612480929882) (lf 53332287348809) (lf 53332287348809)) (node (lf 140203773386943) (lf 6051162634893771505672) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 35736342749213) (lf 837769590141796376) (lf 8191291221909447508030) (lf 35736342749213)) (node (lf 55531042086981) (lf 8043735278220454035508) (lf 55531042086981) (lf 55531042086981)) (node (lf 105784551419033653416149022) (lf 1103486371706159116) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326241) (lf 8781316788803793485836) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 155659) (lf 3260721) (lf 7010483400919983849484) (lf 155659)) (node (lf 11476967587) (lf 954873077803057176) (lf 11476967587) (lf 11476967587)) (node (lf 8412670172895966150788) (lf 981884780365217846) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 53332287299617) (lf 1130494775867523092) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 81000833945388945089052676) (lf 3506533) (lf 7674728321559367811092) (lf 81000833945388945089052676)) (node (lf 103915460059277) (lf 1053928081825726492) (lf 103915460059277) (lf 103915460059277)) (node (lf 121510062301387) (lf 963882476215304256) (lf 121510062301387) (lf 121510062301387)) (node (lf 9224435015574619766954) (lf 1103496268653133856) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 7748434236364146507923) (lf 16107044875) (lf 8781587010278994346006) (lf 7748434236364146507923)) (node (lf 34638441930775) (lf 14227767360) (lf 34638441930775) (lf 34638441930775)) (node (lf 14295916691) (lf 9371999941716876279880) (lf 14295916691) (lf 14295916691)) (node (lf 2056419) (lf 1103496270263746616) (lf 2056419) (lf 2056419))) (node (node (lf 85232590957988797898440714) (lf 128652189450336) (lf 8191183122324250886182) (lf 85232590957988797898440714)) (node (lf 12685058205) (lf 8633913990591875072044) (lf 12685058205) (lf 12685058205)) (node (lf 136903762026697) (lf 9372026979807314968678) (lf 136903762026697) (lf 136903762026697)) (node (lf 3318163) (lf 7674521149379438624776) (lf 3318163) (lf 3318163)))) (node (node (node (lf 873787397950750852) (lf 3244351) (lf 7453367388276404027404) (lf 873787397950750852)) (node (lf 125905692565637) (lf 981902372551442456) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729796874309) (lf 1053942375477149750) (lf 57729796874309) (lf 57729796874309)) (node (lf 8634112179769926238370) (lf 1130534358286712852) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 385041) (lf 3359091) (lf 7231844335302459260950) (lf 385041)) (node (lf 4228243495) (lf 1080949679992864796) (lf 4228243495) (lf 4228243495)) (node (lf 5436465227) (lf 981902372551442496) (lf 5436465227) (lf 5436465227)) (node (lf 69826572574823) (lf 1103492970386636836) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 954848892909928580) (lf 954862086377865268) (lf 7969930273233320935450) (lf 954848892909928580)) (node (lf 855785096552530086) (lf 136352864600136) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 117112149942421) (lf 1053958868151566420) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986798647) (lf 1103496271069052996) (lf 7986798647) (lf 7986798647))) (node (node (lf 1279039888305635348) (lf 1026906483658555416) (lf 7969930282029413957674) (lf 1279039888305635348)) (node (lf 12819316918) (lf 9150539918246993887276) (lf 12819316918) (lf 12819316918)) (node (lf 121510733439179) (lf 1103478674856214536) (lf 121510733439179) (lf 121510733439179)) (node (lf 3244303) (lf 6789140484234552836104) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221601413) (lf 3211601) (lf 7969669061156398088212) (lf 13221601413)) (node (lf 12215181474) (lf 102265050841116) (lf 12215181474) (lf 12215181474)) (node (lf 119311039013061) (lf 900822186498523194) (lf 119311039013061) (lf 119311039013061)) (node (lf 131407143526567) (lf 1130522263792844822) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 5435957261) (lf 4295163911) (lf 8191102048734865047574) (lf 5435957261)) (node (lf 16107577488) (lf 11543248940) (lf 16107577488) (lf 16107577488)) (node (lf 1712209) (lf 128649974775872) (lf 1712209) (lf 1712209)) (node (lf 131407411994831) (lf 1130517866820010022) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14362534034) (lf 954865381221548043) (lf 882793494874718240) (lf 14362534034)) (node (lf 136901614297269) (lf 14362083414) (lf 136901614297269) (lf 136901614297269)) (node (lf 122610110881943) (lf 9371999949413457674326) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007277) (lf 1130534362313244752) (lf 2007277) (lf 2007277))) (node (node (lf 8117414157133615890572) (lf 16107044888) (lf 7674728341350577111096) (lf 8117414157133615890572)) (node (lf 13624713411) (lf 1026919677798383668) (lf 13624713411) (lf 13624713411)) (node (lf 14832738461) (lf 1130485979237498892) (lf 14832738461) (lf 14832738461)) (node (lf 3244315) (lf 6051198665889813790732) (lf 3244315) (lf 3244315)))) (node (node (node (lf 109960827576452) (lf 3391835) (lf 7674566191972782178324) (lf 109960827576452)) (node (lf 1053944578930204810) (lf 819740900531290140) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 129207314784459) (lf 1144016568389992506) (lf 129207314784459) (lf 129207314784459)) (node (lf 1925227) (lf 1130522264061280282) (lf 1925227) (lf 1925227))) (node (node (lf 14027202705) (lf 85771235885084) (lf 7674674279463350894614) (lf 14027202705)) (node (lf 1387139475112869908) (lf 12080382004) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 114912724066449) (lf 1117024657037197376) (lf 114912724066449) (lf 114912724066449)) (node (lf 132507192107185) (lf 1130534359763107882) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 31337759285257) (lf 963882479772155980) (lf 7453367401470543560740) (lf 31337759285257)) (node (lf 103916399648939) (lf 126459138850916) (lf 103916399648939) (lf 103916399648939)) (node (lf 66526426882073) (lf 1053967664244621408) (lf 66526426882073) (lf 66526426882073)) (node (lf 1148555359906676926) (lf 7453115184498247565320) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 35736342700049) (lf 1116992771199516696) (lf 8781623064364780814404) (lf 35736342700049)) (node (lf 125907840311491) (lf 981883681256456244) (lf 125907840311491) (lf 125907840311491)) (node (lf 105785658223678075989245982) (lf 1130514566540247052) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3211559) (lf 6124994649384040972300) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 548899) (lf 3391797) (lf 7969732107153134878732) (lf 548899)) (node (lf 12013854883) (lf 1117002666804314136) (lf 12013854883) (lf 12013854883)) (node (lf 15503909065) (lf 1080963973643763766) (lf 15503909065) (lf 15503909065)) (node (lf 6913040483) (lf 1103483073708097556) (lf 6913040483) (lf 6913040483))) (node (node (lf 95118293082253) (lf 3342697) (lf 7969930269934786052116) (lf 95118293082253)) (node (lf 8707709976289488486564) (lf 8633977032190565351452) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 112713566560397) (lf 1053954470104891456) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726093) (lf 1130525562998865952) (lf 15906726093) (lf 15906726093))) (node (node (lf 46731190542357) (lf 837764092583575559) (lf 1071939182069088278) (lf 46731190542357)) (node (lf 65425170161703) (lf 15301640256) (lf 65425170161703) (lf 65425170161703)) (node (lf 14698569923) (lf 9371927886321861476428) (lf 14698569923) (lf 14698569923)) (node (lf 1859763) (lf 1103512762938409016) (lf 1859763) (lf 1859763))) (node (node (lf 120409073885339) (lf 136348770959456) (lf 7969930279830390702118) (lf 120409073885339)) (node (lf 35738356244535) (lf 981879282807078956) (lf 35738356244535) (lf 35738356244535)) (node (lf 1117012018962530504) (lf 1130480481410842632) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3227913) (lf 5903651732698609958920) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483101701) (lf 3506497) (lf 7969930265536739541004) (lf 2483101701)) (node (lf 1026915284114751620) (lf 119853210615832) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729259970569) (lf 9372062982216054931510) (lf 57729259970569) (lf 57729259970569)) (node (lf 1603338648727339044) (lf 1130493676490096662) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 385055) (lf 3252619) (lf 720658410730946582) (lf 385055)) (node (lf 35737416622125) (lf 8634103132980131954716) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449731147) (lf 1080981565829988416) (lf 7449731147) (lf 7449731147)) (node (lf 110621361578709332567834670) (lf 1103500666968145956) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 954862087519248516) (lf 1026919677798285323) (lf 6789140497428692369440) (lf 954862087519248516)) (node (lf 855784546461073558) (lf 13690994764) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9003002018649834406084) (lf 8486529211176512684116) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8120901689) (lf 1130534361507938372) (lf 8120901689) (lf 8120901689))) (node (node (lf 88521223397525) (lf 11543085080) (lf 7674674293757002055728) (lf 88521223397525)) (node (lf 139650796044470) (lf 9150611975841031946284) (lf 139650796044470) (lf 139650796044470)) (node (lf 122610245001371) (lf 1130507969201946632) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195157) (lf 855758702970912776) (lf 3195157) (lf 3195157)))) (node (node (node (lf 7231862348606289805445) (lf 3342673) (lf 6051225691885624573972) (lf 7231862348606289805445)) (node (lf 126456052375714) (lf 117658213859356) (lf 126456052375714) (lf 126456052375714)) (node (lf 972891882211803272) (lf 9371864826031473524794) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 62129454243941) (lf 1130534358420930582) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 3288604689) (lf 119856096296984) (lf 7231889371298733047830) (lf 3288604689)) (node (lf 3959873587) (lf 119858310889516) (lf 3959873587) (lf 3959873587)) (node (lf 62127843418185) (lf 1035953265466703936) (lf 62127843418185) (lf 62127843418185)) (node (lf 1144046262788374758) (lf 137999850209318) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 18143619768341) (lf 102263910301754) (lf 7969930276531855818784) (lf 18143619768341)) (node (lf 136351858475188) (lf 139652339056726) (lf 136351858475188) (lf 136351858475188)) (node (lf 14430134423) (lf 1035947767908532314) (lf 14430134423) (lf 14430134423)) (node (lf 1941693) (lf 1103512765085892696) (lf 1941693) (lf 1941693))) (node (node (lf 6375612447) (lf 954857684640038936) (lf 8781560007372927746104) (lf 6375612447)) (node (lf 1728707) (lf 1144013269854847028) (lf 1728707) (lf 1728707)) (node (lf 69825498701915) (lf 1130491476795719692) (lf 69825498701915) (lf 69825498701915)) (node (lf 3375389) (lf 6789068428839538032652) (lf 3375389) (lf 3375389)))) (node (node (node (lf 106507) (lf 3211615) (lf 7453223277486374420500) (lf 106507)) (node (lf 26941055131685) (lf 837755296893321244) (lf 26941055131685) (lf 26941055131685)) (node (lf 8634058124478226456714) (lf 9372026955618059157562) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1630363545428901930) (lf 1103472079396962336) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1812111379) (lf 12080734260) (lf 7674701301061115166742) (lf 1812111379)) (node (lf 101716973740197) (lf 102266795671606) (lf 101716973740197) (lf 101716973740197)) (node (lf 941365585509941392) (lf 954873078608461896) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 132507124990128) (lf 1103492971191943216) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 48930482233353) (lf 1144026464867303500) (lf 7969930278730879074340) (lf 48930482233353)) (node (lf 105015911276699) (lf 136354877866086) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526426865737) (lf 1117019159478976608) (lf 66526426865737) (lf 66526426865737)) (node (lf 1040449) (lf 5903624711100845686792) (lf 1040449) (lf 1040449))) (node (node (lf 87046201075363972919820304) (lf 109955995140120) (lf 8781623067663315697738) (lf 87046201075363972919820304)) (node (lf 112713432342661) (lf 1116991671688233012) (lf 112713432342661) (lf 112713432342661)) (node (lf 140202699579599) (lf 1103503963892465676) (lf 140202699579599) (lf 140202699579599)) (node (lf 3326247) (lf 7231799293808627335180) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1335429) (lf 3522869) (lf 7969759128750899150860) (lf 1335429)) (node (lf 8338730055520019054755) (lf 1080976068271767576) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15503909071) (lf 9150503894947532996662) (lf 15503909071) (lf 15503909071)) (node (lf 15772459235) (lf 1130514567077117972) (lf 15772459235) (lf 15772459235))) (node (node (lf 112711552835717) (lf 3506539) (lf 7010456384819777716246) (lf 112711552835717)) (node (lf 8707709976289488437388) (lf 9371864809538799108124) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121510062301325) (lf 963886874261880896) (lf 121510062301325) (lf 121510062301325)) (node (lf 16175177901) (lf 1130494776941264932) (lf 16175177901) (lf 16175177901))) (node (node (lf 99516339626131) (lf 94567328907308) (lf 7010483408616565243930) (lf 99516339626131)) (node (lf 101717107957911) (lf 16643981376) (lf 101717107957911) (lf 101717107957911)) (node (lf 48933972254741) (lf 1144026463994642508) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007269) (lf 1130514569895690302) (lf 2007269) (lf 2007269))) (node (node (lf 981886983818403978) (lf 774704900767711256) (lf 792726999885283370) (lf 981886983818403978)) (node (lf 69823216705591) (lf 1144008871808335916) (lf 69823216705591) (lf 69823216705591)) (node (lf 52232909840411) (lf 1130485978969063432) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178765) (lf 6789122469836043321352) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630618117) (lf 3162443) (lf 5903633724897170210836) (lf 4630618117)) (node (lf 1368103) (lf 131948912312344) (lf 1368103) (lf 1368103)) (node (lf 57730333745161) (lf 981886979388473402) (lf 57730333745161) (lf 57730333745161)) (node (lf 1099008066820260036) (lf 1103483073842315286) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 1187979) (lf 3416479) (lf 6789140491931134230550) (lf 1187979)) (node (lf 11216124826914795126800) (lf 8634112140179386712092) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14966989007) (lf 1026940568519524416) (lf 14966989007) (lf 14966989007)) (node (lf 110621361574202983892762670) (lf 1130534359360454692) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 47832446984211) (lf 100064886784054) (lf 7969786161343779700768) (lf 47832446984211)) (node (lf 66524279136309) (lf 139651667968076) (lf 66524279136309) (lf 66524279136309)) (node (lf 9003002018649834291348) (lf 9150566962934502342742) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 136905573990584) (lf 1130525565817438282) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 121506572230805) (lf 524312) (lf 7969876242132420296752) (lf 121506572230805)) (node (lf 4362592289) (lf 837768493180338228) (lf 4362592289) (lf 4362592289)) (node (lf 9224371956933029609626) (lf 1103500665089097736) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3277079) (lf 882780300735184904) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1122313) (lf 3490133) (lf 693635713455046676) (lf 1122313)) (node (lf 90067113590792198824411146) (lf 774704904257503260) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 58829979639883) (lf 963872581281824826) (lf 58829979639883) (lf 58829979639883)) (node (lf 66527500755017) (lf 1130494776270176282) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10805715085) (lf 810733704162213916) (lf 765694407004733462) (lf 10805715085)) (node (lf 12148170899) (lf 136350985551916) (lf 12148170899) (lf 12148170899)) (node (lf 101553901283135817486237712) (lf 1144039658134208576) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1144045712696983758) (lf 1130507971483648042) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 31338296188951) (lf 112159514787904) (lf 7969759141945038684196) (lf 31338296188951)) (node (lf 34638576050203) (lf 136354072559706) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287348821) (lf 1144034160576036954) (lf 53332287348821) (lf 53332287348821)) (node (lf 8523735135) (lf 1130534363252768862) (lf 8523735135) (lf 8523735135))) (node (node (lf 4228112407) (lf 98960341893144) (lf 8781623057767711047736) (lf 4228112407)) (node (lf 1613893) (lf 8043699249423435006004) (lf 1613893) (lf 1613893)) (node (lf 69825498701855) (lf 1130496974353940492) (lf 69825498701855) (lf 69825498701855)) (node (lf 3178785) (lf 7674512144379207122956) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1155211) (lf 3342687) (lf 7674611227969055965204) (lf 1155211)) (node (lf 1351106279510458404) (lf 8633913981795782049820) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 44535388921925) (lf 981894675969933376) (lf 44535388921925) (lf 44535388921925)) (node (lf 130307900137643) (lf 1103478676466827296) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 10403094675) (lf 524299) (lf 7969876227838769135638) (lf 10403094675)) (node (lf 103916265447573) (lf 125356540198966) (lf 103916265447573) (lf 103916265447573)) (node (lf 1080978823225868432) (lf 981894676372734024) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 974947) (lf 1130522265537675312) (lf 974947) (lf 974947))) (node (node (lf 1269787) (lf 981902375839809622) (lf 6789194543922755797030) (lf 1269787)) (node (lf 9224227824150620029082) (lf 139654083887216) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332287234073) (lf 1144042956669141088) (lf 53332287234073) (lf 53332287234073)) (node (lf 925793) (lf 7010429355525432049672) (lf 925793) (lf 925793))) (node (node (lf 1319068) (lf 119852807749656) (lf 1319068) (lf 1319068)) (node (lf 125908377247941) (lf 7379535399074901999670) (lf 125908377247941) (lf 125908377247941)) (node (lf 139652943757518) (lf 1103512759985618956) (lf 139652943757518) (lf 139652943757518)) (node (lf 3260715) (lf 675616916899020812) (lf 3260715) (lf 3260715)))))) (node (node (node (node (node (lf 286725) (lf 3178801) (lf 7969687071156861091852) (lf 286725)) (node (lf 2885984291) (lf 136347495432216) (lf 2885984291) (lf 2885984291)) (node (lf 7822338331541218279556) (lf 9371783759039157452854) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 53332689952801) (lf 1130491477332590612) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 24740152582149) (lf 3375461) (lf 8191183112428646236180) (lf 24740152582149)) (node (lf 103915460059301) (lf 981870486714056732) (lf 103915460059301) (lf 103915460059301)) (node (lf 1495237412451287052) (lf 1117002666804314176) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 9224444023324234498250) (lf 1103489671583268896) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 14161207443) (lf 786443) (lf 7969930271034297679894) (lf 14161207443)) (node (lf 9002857885867424645268) (lf 136351925076026) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430150867) (lf 9150611991234194735176) (lf 14430150867) (lf 14430150867)) (node (lf 2007267) (lf 1103486374658949176) (lf 2007267) (lf 2007267))) (node (node (lf 85231410240267290920763402) (lf 1144034161448697946) (lf 7453313359374526644262) (lf 85231410240267290920763402)) (node (lf 12685107373) (lf 7379535393577343860780) (lf 12685107373) (lf 12685107373)) (node (lf 119311441764553) (lf 9371999957110039068772) (lf 119311441764553) (lf 119311441764553)) (node (lf 3227907) (lf 5903633718300100444168) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335443) (lf 3473723) (lf 7674674273965792755724) (lf 1335443)) (node (lf 125905692565667) (lf 1026937269984591896) (lf 125905692565667) (lf 125905692565667)) (node (lf 126458200178882) (lf 981884780768084022) (lf 126458200178882) (lf 126458200178882)) (node (lf 15504007331) (lf 134700107366420) (lf 15504007331) (lf 15504007331))) (node (node (lf 7527046286980976582794) (lf 3309935) (lf 6493974572352735019030) (lf 7527046286980976582794)) (node (lf 3154468903) (lf 9371927859933582409756) (lf 3154468903) (lf 3154468903)) (node (lf 8707854107422429315212) (lf 1080980466318344256) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1957999) (lf 1103486373316771876) (lf 1957999) (lf 1957999))) (node (node (lf 117110136348821) (lf 98960341893131) (lf 7969759136447480545306) (lf 117110136348821)) (node (lf 105015642841239) (lf 125357748158536) (lf 105015642841239) (lf 105015642841239)) (node (lf 1531272257522401300) (lf 8412679184486756958292) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 8523800663) (lf 138001460822078) (lf 8523800663) (lf 8523800663))) (node (node (lf 18143888236557) (lf 954848888546885656) (lf 8781505956480817807402) (lf 18143888236557)) (node (lf 96114251527134608588390430) (lf 954857685445673004) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1558295504352788506) (lf 1130493675550572552) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326221) (lf 720650714149552136) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221568645) (lf 3490125) (lf 7010438369321756573716) (lf 13221568645)) (node (lf 10847144912193109417990) (lf 1144042956669141016) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14564335817) (lf 1116994970222854202) (lf 14564335817) (lf 14564335817)) (node (lf 1892455) (lf 1103496267982045206) (lf 1892455) (lf 1892455))) (node (node (lf 1140957193) (lf 98965375057944) (lf 6789149499130388987926) (lf 1140957193)) (node (lf 16107577516) (lf 9372026939125384740892) (lf 16107577516) (lf 16107577516)) (node (lf 1827023) (lf 1144034160575987776) (lf 1827023) (lf 1827023)) (node (lf 132507192058063) (lf 1103486373450989606) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 84023517546408279781031942) (lf 1080963973643681803) (lf 855771897110446112) (lf 84023517546408279781031942)) (node (lf 66524816023605) (lf 128657088397396) (lf 66524816023605) (lf 66524816023605)) (node (lf 14564384979) (lf 1117010363385905238) (lf 14564384979) (lf 14564384979)) (node (lf 2056429) (lf 1130525566220091472) (lf 2056429) (lf 2056429))) (node (node (lf 8117414157133615939732) (lf 786456) (lf 7453340390867895566392) (lf 8117414157133615939732)) (node (lf 5033730115) (lf 963869282075672628) (lf 5033730115) (lf 5033730115)) (node (lf 14832853149) (lf 1103463281961631756) (lf 14832853149) (lf 14832853149)) (node (lf 3522841) (lf 5534689831825006821388) (lf 3522841) (lf 3522841)))) (node (node (node (lf 9740205143287027277830) (lf 3227993) (lf 7010483405318030360596) (lf 9740205143287027277830)) (node (lf 129205167022243) (lf 8633886960198017777692) (lf 129205167022243) (lf 129205167022243)) (node (lf 99740291233317385788735498) (lf 1053944574500405306) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13282160193960349040712) (lf 1130511268944838682) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 14026940553) (lf 954848892238331932) (lf 792716004769005590) (lf 14026940553)) (node (lf 12550824083) (lf 116560312827956) (lf 12550824083) (lf 12550824083)) (node (lf 132505178595533) (lf 1080992560946430016) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856716849) (lf 1130522265135022122) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 18143619751945) (lf 131950724382784) (lf 7674674287159932289060) (lf 18143619751945)) (node (lf 1414162721943142426) (lf 16107044960) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 66526963769431) (lf 9372026973210245202010) (lf 66526963769431) (lf 66526963769431)) (node (lf 140204511707358) (lf 6272523563778688778248) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 35736342732825) (lf 100059853537304) (lf 7969930296323065118788) (lf 35736342732825)) (node (lf 97926681079912863791333380) (lf 954862083492184116) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 105785658228184424664186910) (lf 1130507969470382092) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 3178789) (lf 5682272791614206427148) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 286731) (lf 3309873) (lf 7453205258689818394636) (lf 286731)) (node (lf 12013838499) (lf 963880277192015896) (lf 12013838499) (lf 12013838499)) (node (lf 8412670172896167501956) (lf 100062001102902) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 6510223393) (lf 1130496974890811412) (lf 6510223393) (lf 6510223393))) (node (node (lf 81000834017446539126980612) (lf 3539301) (lf 7674755343157132083220) (lf 81000834017446539126980612)) (node (lf 103915728511141) (lf 1116978477548437532) (lf 103915728511141) (lf 103915728511141)) (node (lf 130306155323595) (lf 981896874993221696) (lf 130306155323595) (lf 130306155323595)) (node (lf 9224444022773874507946) (lf 1130517866417356832) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 1220629) (lf 16107266160) (lf 972859989864153110) (lf 1220629)) (node (lf 31339772698647) (lf 14362001472) (lf 31339772698647) (lf 31339772698647)) (node (lf 14698602707) (lf 9372026963314640552008) (lf 14698602707) (lf 14698602707)) (node (lf 2056403) (lf 1103500668310323256) (lf 2056403) (lf 2056403))) (node (node (lf 85232590957989897410068490) (lf 131950724382816) (lf 828753597881057318) (lf 85232590957989897410068490)) (node (lf 12684992669) (lf 9371783753541599313964) (lf 12684992669) (lf 12684992669)) (node (lf 1117012018962530504) (lf 9372063010803357253738) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3350935) (lf 7969669054559328321544) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 3277119) (lf 7969876222341210996748) (lf 1089541)) (node (lf 125906229436549) (lf 117654187327512) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120437257) (lf 1080963973644025910) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876069) (lf 1130488178931875862) (lf 1876069) (lf 1876069))) (node (node (lf 647185) (lf 3424627) (lf 7453205264187376533526) (lf 647185)) (node (lf 7449468967) (lf 1116978477548699676) (lf 7449468967) (lf 7449468967)) (node (lf 6376005711) (lf 117654187327552) (lf 6376005711) (lf 6376005711)) (node (lf 69826572574767) (lf 1130514568150859812) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 954862087519248530) (lf 963869285632622644) (lf 8781623041275036631066) (lf 954862087519248530)) (node (lf 855785096552530070) (lf 116561923440716) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 121510599237829) (lf 1080980466318442580) (lf 121510599237829) (lf 121510599237829)) (node (lf 7986667575) (lf 1103500669115629636) (lf 7986667575) (lf 7986667575))) (node (node (lf 1279039888305635340) (lf 1053928081825431576) (lf 972870984980430890) (lf 1279039888305635340)) (node (lf 139650796044470) (lf 981879283209945132) (lf 139650796044470) (lf 139650796044470)) (node (lf 121510733373595) (lf 1130500272620437512) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260687) (lf 6789149491433807593480) (lf 3260687) (lf 3260687)))) (node (node (node (lf 11074183301) (lf 3244369) (lf 675621314945531924) (lf 11074183301)) (node (lf 15436406946) (lf 10469507100) (lf 15436406946) (lf 15436406946)) (node (lf 114912455598217) (lf 9371846811632964010042) (lf 114912455598217) (lf 114912455598217)) (node (lf 15504007335) (lf 1130525562327777302) (lf 15504007335) (lf 15504007335))) (node (node (lf 2214731785) (lf 9328656408) (lf 8781397859094644441110) (lf 2214731785)) (node (lf 1466419) (lf 112161729380396) (lf 1466419) (lf 1466419)) (node (lf 44535523156041) (lf 131948912312384) (lf 44535523156041) (lf 44535523156041)) (node (lf 140203773485263) (lf 1130522264866586662) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 117659959222418) (lf 963872584167505978) (lf 7674755349754201849888) (lf 117659959222418)) (node (lf 12416630964) (lf 125358687682646) (lf 12416630964) (lf 12416630964)) (node (lf 14564384919) (lf 9372026971011221946454) (lf 14564384919) (lf 14564384919)) (node (lf 2007261) (lf 1103503968992739416) (lf 2007261) (lf 2007261))) (node (node (lf 2214846491) (lf 16643981336) (lf 7674755362948341383224) (lf 2214846491)) (node (lf 14161584323) (lf 1053941275965259828) (lf 14161584323) (lf 14161584323)) (node (lf 995415378645057692) (lf 1103466580496564236) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 3277083) (lf 6124985642184786214924) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13422895236) (lf 3440987) (lf 8191075026037589147668) (lf 13422895236)) (node (lf 8633913990596238000266) (lf 8412535038512355262492) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 129207314768067) (lf 9150611983537613340730) (lf 129207314768067) (lf 129207314768067)) (node (lf 61030076604459) (lf 1130525562596212762) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 7674638256168252833928) (lf 1026906486276390940) (lf 7969822184643240591382) (lf 7674638256168252833928)) (node (lf 1387137825643986964) (lf 125356405981236) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 132505178579089) (lf 1144046255204073536) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507191877809) (lf 1130507971886301232) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 48929945329673) (lf 981896878281670732) (lf 882795693897973796) (lf 48929945329673)) (node (lf 103916399648923) (lf 131956697071716) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332287332425) (lf 1117018059967332448) (lf 53332287332425) (lf 53332287332425)) (node (lf 1040505) (lf 7674476113383164837896) (lf 1040505) (lf 1040505))) (node (node (lf 53330676293657) (lf 1144014369366392856) (lf 7969930299621600002122) (lf 53330676293657)) (node (lf 125908377182403) (lf 1026919677798645812) (lf 125908377182403) (lf 125908377182403)) (node (lf 122610245099727) (lf 1103496267310956556) (lf 122610245099727) (lf 122610245099727)) (node (lf 3227943) (lf 6272568601973985820684) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424565) (lf 738667311682322444) (lf 77978150488493595035746308)) (node (lf 15235080355) (lf 954875276826345496) (lf 15235080355) (lf 15235080355)) (node (lf 14430101699) (lf 1116992771199598646) (lf 14430101699) (lf 14430101699)) (node (lf 7181475939) (lf 1103486372243030036) (lf 7181475939) (lf 7181475939))) (node (node (lf 112710479126669) (lf 3359083) (lf 8781623037976501747732) (lf 112710479126669)) (node (lf 8707655931444491223180) (lf 9371846795140289593372) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121510062301381) (lf 1080976068271767616) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906726061) (lf 134700912672800) (lf 15906726061) (lf 15906726061))) (node (node (lf 46732801155093) (lf 837764098019508268) (lf 6051252716781923729434) (lf 46732801155093)) (node (lf 93696104730989123407855638) (lf 15435874368) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14698569875) (lf 1053954470105055308) (lf 14698569875) (lf 14698569875)) (node (lf 1728691) (lf 1103489673596534846) (lf 1728691) (lf 1728691))) (node (node (lf 120409073868947) (lf 139647305891936) (lf 936839988938145830) (lf 120409073868947)) (node (lf 69823350956091) (lf 94564442964012) (lf 69823350956091) (lf 69823350956091)) (node (lf 136354006221000) (lf 1103463281693196296) (lf 136354006221000) (lf 136354006221000)) (node (lf 3260681) (lf 6051225685288554807304) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630585349) (lf 3547567) (lf 972854492306014220) (lf 4630585349)) (node (lf 1026919682161262724) (lf 1144034160575987736) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57730333810761) (lf 900822184887844922) (lf 57730333810761) (lf 57730333810761)) (node (lf 1603336999258325028) (lf 1130494776001740822) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 647199) (lf 3449251) (lf 8781370837496880168982) (lf 647199)) (node (lf 62126769446959) (lf 8855464061865049227292) (lf 62126769446959) (lf 62126769446959)) (node (lf 7449862223) (lf 1117010363385823296) (lf 7449862223) (lf 7449862223)) (node (lf 110620845065368920025317422) (lf 1103503965503078436) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1237015) (lf 1053941275965161483) (lf 738678306798600224) (lf 1237015)) (node (lf 1515577) (lf 125358016593996) (lf 1515577) (lf 1515577)) (node (lf 9003002018649834406036) (lf 9150611997831264501844) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 66527500640313) (lf 1103496271471706186) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 88521223397517) (lf 12080021528) (lf 7969822198936891752496) (lf 88521223397517)) (node (lf 35738356228129) (lf 9371999926323713490988) (lf 35738356228129) (lf 35738356228129)) (node (lf 120410684874907) (lf 1103489669972656136) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162391) (lf 7453367386077380771848) (lf 3162391) (lf 3162391)))) (node (node (node (lf 73735) (lf 3375445) (lf 6125012668180596998164) (lf 73735)) (node (lf 1400875) (lf 10469769244) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 8043735281518988918842) (lf 1663051) (lf 1663051)) (node (lf 66527500755045) (lf 1130491477735243802) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5436088337) (lf 9328918552) (lf 7453250300183650320406) (lf 5436088337)) (node (lf 12282405043) (lf 11543511084) (lf 12282405043) (lf 12282405043)) (node (lf 62128917192781) (lf 1053967664244621376) (lf 62128917192781) (lf 62128917192781)) (node (lf 1080995317913796814) (lf 1130534359494672422) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 13745439023113) (lf 1053944574500093963) (lf 936836690403262496) (lf 13745439023113)) (node (lf 16644513974) (lf 14630518874) (lf 16644513974) (lf 16644513974)) (node (lf 14967038103) (lf 1053962166686449754) (lf 14967038103) (lf 14967038103)) (node (lf 1810621) (lf 1130534362850115672) (lf 1810621) (lf 1810621))) (node (node (lf 2080595991) (lf 94564442800152) (lf 7969930289725995352120) (lf 2080595991)) (node (lf 1859779) (lf 7822320306140008218676) (lf 1859779) (lf 1859779)) (node (lf 53332690001999) (lf 1103472078054785036) (lf 53332690001999) (lf 53332690001999)) (node (lf 3440925) (lf 7010429357724455305228) (lf 3440925) (lf 3440925)))) (node (node (node (lf 221195) (lf 3244383) (lf 7674584206371291693076) (lf 221195)) (node (lf 26941055131661) (lf 7527109337371195686940) (lf 26941055131661) (lf 26941055131661)) (node (lf 8634058123378647646346) (lf 9372062984415078187066) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1630361895557480490) (lf 1103473178908606496) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1812127763) (lf 12214255627) (lf 8191210135125922136086) (lf 1812127763)) (node (lf 101716973740181) (lf 12214337590) (lf 101716973740181) (lf 101716973740181)) (node (lf 8855378520966094717072) (lf 9150539933640156676168) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1085498367919390896) (lf 1130514568956166192) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 48932092911641) (lf 116557561462868) (lf 8781623046772594769956) (lf 48932092911641)) (node (lf 105015911211163) (lf 136355146301546) (lf 105015911211163) (lf 105015911211163)) (node (lf 48933972287513) (lf 1144040757645852768) (lf 48933972287513) (lf 48933972287513)) (node (lf 991345) (lf 6051198663690790535176) (lf 991345) (lf 991345))) (node (node (lf 87046201075363972919787536) (lf 112155286831128) (lf 972891875701358672) (lf 87046201075363972919787536)) (node (lf 125908377215173) (lf 1144013269855109172) (lf 125908377215173) (lf 125908377215173)) (node (lf 122610177982670) (lf 1130525561656688652) (lf 122610177982670) (lf 122610177982670)) (node (lf 3162411) (lf 7453160222693544607756) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1597573) (lf 3359031) (lf 765688909446594572) (lf 1597573)) (node (lf 1351717) (lf 1117004865827602456) (lf 1351717) (lf 1351717)) (node (lf 117661570236610) (lf 9371864823832450269238) (lf 117661570236610) (lf 117661570236610)) (node (lf 15369789635) (lf 1103496267847827476) (lf 15369789635) (lf 15369789635))) (node (node (lf 112711552966797) (lf 3539307) (lf 7674539171474529533974) (lf 112711552966797)) (node (lf 3288719403) (lf 954848889352650780) (lf 3288719403) (lf 3288719403)) (node (lf 8707854109071898132676) (lf 981901273039798336) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906676941) (lf 1103475378200330276) (lf 15906676941) (lf 15906676941))) (node (node (lf 117108525670547) (lf 1026915282369413164) (lf 6789140494130157486106) (lf 117108525670547)) (node (lf 105015777091751) (lf 17046683712) (lf 105015777091751) (lf 105015777091751)) (node (lf 1531272257522516036) (lf 9371999943915899535436) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2007253) (lf 1130517868430622782) (lf 2007253) (lf 2007253))) (node (node (lf 8043618171440365453450) (lf 819740897712504856) (lf 7674674290458467172394) (lf 8043618171440365453450)) (node (lf 69823216705567) (lf 900814489917128748) (lf 69823216705567) (lf 69823216705567)) (node (lf 50033349713947) (lf 1130488177992351752) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195149) (lf 7010483398720960593928) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630814725) (lf 3195211) (lf 6051207677487115059220) (lf 4630814725)) (node (lf 56628540203047) (lf 136347495694360) (lf 56628540203047) (lf 56628540203047)) (node (lf 12101532535098593321028) (lf 102261024358458) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1099008066820260004) (lf 1130507970141470742) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1695889) (lf 3383707) (lf 7453223278585886048278) (lf 1695889)) (node (lf 91882494649641645491191824) (lf 9371981903129110954012) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 16040730831) (lf 1035947767908483136) (lf 16040730831) (lf 16040730831)) (node (lf 132507192090855) (lf 1130496976098770982) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 84022336846697872777953286) (lf 918834388870463542) (lf 7453313356075991760928) (lf 84022336846697872777953286)) (node (lf 35737953558553) (lf 117661971955796) (lf 35737953558553) (lf 35737953558553)) (node (lf 1761367) (lf 1026938369496318038) (lf 1761367) (lf 1761367)) (node (lf 2089211) (lf 138002266128458) (lf 2089211) (lf 2089211))) (node (node (lf 88521223348365) (lf 13422362648) (lf 7969903263730184568880) (lf 88521223348365)) (node (lf 35737953509409) (lf 9150422829054728552500) (lf 35737953509409) (lf 35737953509409)) (node (lf 9224362949183415074970) (lf 1130522262853320712) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293463) (lf 7674755336560062316552) (lf 3293463) (lf 3293463)))) (node (node (node (lf 9739988966106397196292) (lf 3539285) (lf 6051252713483388846100) (lf 9739988966106397196292)) (node (lf 90068884478223274941366282) (lf 8633850931400998748188) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 58829979607107) (lf 981886979791339578) (lf 58829979607107) (lf 58829979607107)) (node (lf 66528037642341) (lf 1130496975293464602) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11879456909) (lf 819740903416971292) (lf 7231916392896497319958) (lf 11879456909)) (node (lf 12550856883) (lf 139649520484396) (lf 12550856883) (lf 12550856883)) (node (lf 101553901350691461298487312) (lf 1053968763756265536) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1974385) (lf 1130511270018580522) (lf 1974385) (lf 1974385))) (node (node (lf 48930482233367) (lf 116557561364544) (lf 765702103586127908) (lf 48930482233367)) (node (lf 32439015923739) (lf 139652607492186) (lf 32439015923739) (lf 32439015923739)) (node (lf 48934106603593) (lf 8855473103149164445786) (lf 48934106603593) (lf 48934106603593)) (node (lf 8523735103) (lf 134706147213416) (lf 8523735103) (lf 8523735103))) (node (node (lf 6375596055) (lf 918833285130780696) (lf 1071957873766760504) (lf 6375596055)) (node (lf 46734412161093) (lf 8412634130898297126964) (lf 46734412161093) (lf 46734412161093)) (node (lf 69825364451415) (lf 1103478675124649996) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211553) (lf 7969660049559096819724) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1269899) (lf 3375457) (lf 7969759133148945661972) (lf 1269899)) (node (lf 1351106279510409228) (lf 900805692213428252) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 44535388921869) (lf 109957605818432) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407411962059) (lf 1130500274231050272) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 12013707411) (lf 1138752) (lf 8781532967083465801750) (lf 12013707411)) (node (lf 101716973625493) (lf 136351656640566) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728595) (lf 9371927884122838220872) (lf 1728595) (lf 1728595)) (node (lf 811091) (lf 1103503966308384816) (lf 811091) (lf 811091))) (node (node (lf 50029859676187) (lf 117657073090646) (lf 7674638259462424887334) (lf 50029859676187)) (node (lf 9224227824150619963546) (lf 139654620758136) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 66526963769369) (lf 1117024657037197408) (lf 66526963769369) (lf 66526963769369)) (node (lf 925761) (lf 7453151213295266594824) (lf 925761) (lf 925761))) (node (node (lf 10805805200) (lf 6442975256) (lf 10805805200) (lf 10805805200)) (node (lf 117111747289221) (lf 7527109351664846848054) (lf 117111747289221) (lf 117111747289221)) (node (lf 1144036915530088654) (lf 1130534357749841932) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3309867) (lf 6051225687487578062860) (lf 3309867) (lf 3309867)))))))
set_option maxRecDepth 524288 in
private def p40766 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b1c3a39398833b01fc3a587490e861d1416280df033a4eb695680fd039938060b781631c014e6625d86f2976f2edc3ba8b9897f31d2c3a387410e8a09c414d48bda7322fe2412c8bd10494eae02b80cf03a207c409f931f0fc14ea60219230a74f215441987a6a74b037c14882c4a68f01f406f8291268d4e8e07482008f1f1e3c42a53a1808e01ba9cfc01b00824e760e6819ea7371bbc36c53998ee62fc2436c8bd10d94e5e3a0873f27234e445bc53958f6202ea9c9ce65258e38fa9c8c77316c9495616982ec86c70b4c1b147f78fee495415d4c718dce31c29c7c2c10dbe1b4a9c6c2d305d54e2e97d8f1ca7133c7425a8f28a70f01fc3a0874504d94e16101826ea70710d401b8062a7031dec6c7537d80fe1d0c3a2937ca6ff01fc3a18745006200cc6f38e1926fb03f40dd819ea57f037495f47b58f6a22ec3c9537b9cbe19bc7345221a442367a9bcc4bf01854dde26585fa9c0f03f49564e039c0e380c6e481a51ba1380e0d581a71c05381e7038e57035237529bac6fb0db14d5e1699356a5eb02ec97a87f89d4322e43fb4dd99d4237646ee537381ce4dc62248070a6df1d0c3a092591dc14db63378b5aa6d722d43f753699c72383c6d5936782ae04fa9b2c0d101963652750c27b04ee3a829b1c7e10f2b22d43ca53618e861d0492c8db8a69f016c9a7535f8cde3b2a9aec15b03e14d6e02c80bb263a051a9acc0d901754d5e175928f06c5208e45f8822a6ab03ac100535381aa03446d1535199d21dbc67548098ff2202415e4dd984ea37629a7c03300bd4d3645d879ea5874b0c15e475d8eba35929a5c6ad0d5235929a4c0e1268f012c050534591761fe298dd31b0fdd4d0e02d9334a667131c9995341839e069c05d808d267f1ea445c879ca67b01f402080a0a67701ac99cc74b0e92010402181caa5af12e496b478f81761e3c3d953378f5a02ea99ac20904854b5e03e87430e824b5a999c7430e7e4caa998d2ad265f009c138532da60e39fa995c5570bfd4ca692c8ef6a58f01fc96352dda4b239a23c4c0e325b91e0e02c80d102c202ec3d487ad0f061e243c887bb264f017c002813e901322ec4045325808601a2991c083264312e40615319a63202ea98fc8b50f7533863a0873f19de339c3588ce0a63b1eec98dc8b50f594c663d7924f027d203e224806c8f1b1e34407531780ee01e472f531581b203446dd52bf80fa06fc95f531391721eda988c059006a033c0ad92c180be02ec9608790a61f0c7c12647cf914a1f3a986c7450e82084c138530b808201b296fc4ab01851fae96f87eaa613075c09f5307836e4bb2982c8b90fd54c0e45d87caa6030a7497ec08125f94bfe14e92fd841a09c297dc7430e82496297cc0bb25ef1f2c97ac8bb0f554bce3c192f18fba07ca977d2c10fb94bb63a2874325d701fc0ce52e981b601a2973c0fb02954b963de88a50fe14b8e09f805f25c31edc96fc8b90f214b760228068a5b71d143a092d9810209b296bc49108e949160419244a5ab1e343f952d3808201a2968c32102954b3e3f980bb0f1a1ec2963c7450e864b1a11dc7430e7e17ea119c233003a08ea966c45100dd4b2e03f92c6a593082412052c782060682962c2bb258702ec40392c191721ea295fc04901414af63a1874109664aee92c8f42a573082c12652b78416093a95ac04700d94ace00f92b1805608c2957c047089d4ab63a28743255701fc0d052a9898e17ea953c4c70bfd4a963a2873f07611da63628768a5471c7c1f885c90a694a3e94788228e7b1c7c2c4873ca543085410b8718a53f1c6c2c68738a53b025c254529b830606b240ac8bd10294a563909294a53303ac0ff52978e56150a94ac2d706054a4e924802ca5231c6c2838589024e14da40fc8bf103d4a3e45f8812a51b140c290431782760c5a457c8af0e094a2e3eb8859916e2162944c73f0ed14a1e08487188e771c6c39d528590ae21ae45f886aa50703a416252818e361ce293fc70510de22dc457527d8a8649ee42b8861917e218293cc74506fa0dfc172826aa4ef49cc38c52758fae205e45b8816a4e7009c014862ca4e3086c135526f8e5e15a409d854489fb1a542e2846d093d13ce27980bf09f949b62af926b8a02147a934c01b0052101a933c20f041a494a932d25324c70204106826aa4c308341438268a4bf155c2a8810ca4bb0394034525b85f203fc095522387a6488a92cc08309820f4c23c5257857a1fac92ac8b9100d0e063a283870701494e3a28380905722e44155251817e07ea927c8a50f7949361c282d90601492e060802ca493083c1088718a48f130420f5245898611e2921c2ff02554906075923f88a601aa91ec6f32477132c06152398202146291bc7130ab148d625684dea467038c0fd523181c601a2917c0e308a201aa439c8b910e548b65ce8387189148ae5cd8387188d48a638d873ca44f039403652259172212a911c083098211c2910cdb90b3a370290bc083079a485a90fc4bb088248761e58420a43712f42fd521989761124210444f81ce113c0355217891612e42385215845e08a401652138d461c3c38492118b9a0e3c3ac520f8b9a1d62906c21304d1482e22d85a6a413194490052078216066a902c50b0a1a00b2901c2d5072a0d82900c21304a947fe2e985050b4110fe2b284d3087d47f626a84d91a35) (ReplayFast.packedGroup 6 0xd743b1940f12b60e9474580c301d20eec77b540980ae1d043a28081261a09c4765802b040608341578eaf017600d4a0449178b3a3ce4069817f0e7e1d1405f81851dc2245c1d89440922f16747a18f390e8e0d743b186f30e7e1d1463a86e7059a3bda0c2c0c102fe16747a192bd03b601dc02b873f0e821d1498682711d96009c10182af01761eb445a87ef04820c240a583b5288e0c4c78e417f8e861d0492c817f097e245c79e818500ee1cfc3a087450db21bbc78094651dd251740e78e9501d623ec061545d853e034439f87410dba191c02b93e51da2082499a92cf0fde117445a87fb04c15066a3387a8949b201ca31417f922e3cf47a384ad0e7e1d14264817f1dd229340ec947c949b1cfc3a086dd0c8e245c79e84ad01a601dc02b93e51da20a9ca0c417f8e821cfc36c86df122e3d1c069818500ee015c3a587470e8a0204986826d04e23b44139820d01860b0c780829d05424b0c04a817f14993ae602b87410e8a4c341388ed1041a0ab4a2e8eb8a8ff03440638de0a8b7516c05d547790961372a33c8b90da6201c36f946387760b0248bc59d0e7e1d043a2891728c612fc36c946728e9518e3a487430e7e1d1c3a084c90db251dc041847528c611e2a3bc73f122e51daa34c60712a9518e1e694690185245e2ce81850e961cfc3a387410e8a518c25f86d90dde5194a338ee11dee51ec061807d1bda0a6413b8916a8f73bdc770874b0e8e1d1407580e11d1651ae6f68299170b09dc5c254678e861d04a3d54658e961d1c3a08745010209b413880c3041a519aa31c7490e861cfc3a3874128c60aa4a328083098a11d423c80c30db20f34a34d46f095151962ce81db00ee015c39f87411e72034c25780bb0f5a22d43f784c90dba191c9f293351d95518e2ce81db00ee518ca32936ea8c71d043a28ee101024c34138820328c506160c2946b0e7e1d14a34947d87623c8aa38c6df058151aea3884bf0e861cfc3a086d928d651ee041946d08e951de2ce9476a8e31d1c3a0946b01061d0c26284750e9211e41e69471095151aea35859d28f31cfca3bc74528eb0ec478e546980ee1d2c39f87470e821d141ae8ee901024c34136946504e23b4479e8203041a0ab4a3a94691e8d51d602b873f0e82034c25692cf28e7191c26486dca8e31cfc36c80c328df037c37d546d89de030aa35c59d030a01dc3a5873f0e8e1d043a2835d287e0204986826d04e2080c106946528c651a625d86d901861bbca33c0e1053951963a280810e8209c40158743098a11e2a31c0570e7e1d0479c8ecb0992034c25782ad28c31b74a2fc647259d517605d803528b71eb43ca8062a8b3316c2ec8c5ea8af3c8ca2ac75d1e39514672a94511e51514e3c08cc6a8a303dc1ae818ea89f38fc722944da84e50caa25c7af114a21e43d588bb107e3b749b78e7b1dd23bb4230876308f617a430386031dc63b9c22384f4a7df1d8c9f754498e861cfc76e8e7b1dd23bb43b185e903d228da3d9c7b3017531ce1ae873f0e821d1463954479c9e167472254459eba167495d5443a8860aa415593e51e51510e9e18edd27ca4faaa1ed3eb28794aee3a18741257551063a187411e4649642ce8f1ca87f4dbc2ce8ee8a87b3b741558f28a87714cc2cc54399cf60694707543780ae056c0a05435a72e4dec73954338cde119aa18c39503e150be3a1873f0ec6167455353eb85524faaa16c309049950ae3039224a8531e544274c738cde1d7c639542785520d740098015031e117c13053f18e861d049f8542584ea2e3a9d5c15b2755508e3d480ba970b0ee41ae8b84a8434fd41518edca83f02ec96187a91172201c9f48edd04ea3aa2a0ed259095a3cf2a0dd3171cbe506610492cea5bb1d0c3a084b325b9505e1ae8c5ea82b505415782b11d91505676b82ad1e51504e25a93f0a8230ee46635409a59e1ea432388b90f225022a07c76306ba0ef41d2540d8cde3182967d2cf04851d76337875ca81719bc76e5409884210a40314af5872e2bd29f0c7430e7e1d149f0839507363192a03c7430e7e1d146068cc7073a30f2921c04f24854fee02b93faa80b0d741d054038f2a202aa00c3cb083d4ffe06793fd80ae019a9fdc03500bd4fe60ad80cf05424b8a9fbceed277a3af29fac2a9053e3bba9f9c78103e54fc692c8f3ca7df19bc79e537d806200cc6ed937d1c194fb602b8037086a01829f5c2b11dd94fa61dc82c0a7cf496478e53e58e7e1d0432886dca7c7181c27052e380ae4c9c43d87f30482004400392e2a64f015c3cc87bf264d4af625b92bca6374c6c12353e18e861cfc3a28c29072e30029efc8a5105d4bbe05d92ef03ed4f7613982c4a7b712cc05d538b89664e2a9ecceef062638ea9ebc7b104ba1ffe43d87fea7a74f4c73953bd841a4ef29eac54d02994f4e1ae8eec8fa3076403b87d0a7a3083414c53cf81f64b429e6c07d0e821d14142826c8fa30e840c3883110f61f429e5d33f01754f261068230a78f1eac05d52f786ba02ec97b8186a44b02ec27092250f514f1676c835d1ddd4f0e040930ca783037c16253bf87d648529dec7410e8a0204140826ea7774d8c0f8530f84164c3a9dcc057018e022c03093b78f2a1e829dac0f7027d4ece1ac832ea76314142e985a2a73303a49568027258e01fc38892a527320cd29d7c07904b94e6616680c3049e)) (q (ReplayFast.packedGroup 6 0x1f9e0ec875d02fe01dc02b87430e7e1d043a280c10992505405d87a911721e743c887e709763d1c7a6876318ca0d74771948b277a09c413680311d660074013820304e64fec111808b05d2044c0d1812b1c413b561ae87618ec23192625c8bb107d1d763ae87430e7e312c2fd4eb98102030a67fc08308e9312e263875d82fe01dc02b87430e821d7462d8c4b1e463b240ed92591e3a3ae4a0a891701761ea43d588b911761e4441f8f51078a0054a50842919fd3ae639f87410db21b74a5986471e4e3b7421d82a7295d316e3a18741095e5072625c1d90eba05fc03b80570e861cfc625941501761ebc452887918b63b4476b8763130e17a43038e791bf703a40614c5b8e821d0c92c807703b2015c05d87ab117620fc0bf873f0e8a316c21c8eb91daa0d746328dfb03b201dc0bf87ab11761f2c1ae818f01e251447ab8edf8a9e053276ac7af114a21e43d588bb107e07640bf807729524fda75cc42900ee076402b83c5002a33fea2f842098b71d043a192590f5622ec41f87cb03b205fc03b873f0e8a528c62d835d18ca062c0d18cff1bf750cca554cffa95a505a62dc7410e8649643d788a510f21eac45d883f03b205fc03b873f27ee52743b185e919fe180462d94092966118426b8d6698b74dbc7738461088611f476f4c4b83b205fc03b80570e861cfc3a087450db21b7492c86df0c8e52cc75c8dfb1da23b5475f843b05520d7405d8c6518961ea420a88b918b6212c2ec84e09bf707640bf807700ae1d0c3a282ad01761eac45d883f295e10ec79f8eeb08c211fc1ae8dfb12a2037c06154af80ae02ec3d488b90f22018c00392ce9d73076403b805700263ae47688ed508763afca5782a9017552ce3a08745010209b4a58c2c3018552be0bf80770f521eac45c88bb10961f2c9f181891cf2068ca56c0e903f53ae600a81d900ee015c15692ce8ebb05fc03b80570e861cfc3a080c109563ae479181db24b2132478e9415122e02ec3d487ab117222ec3ce883f1ea20024a56875d1db952b63a08745279a09b46f3827308fe023a7a8d43308c23b7423f93cd1bcd3ae6255817f00ee015c3a1873f0e821d140ec84c9282a02ec3d587af1176229441f887924b23ae4a538f5129520d74a198c6529571d8c79e54a9899a1d243a1873f0e8e52743b185e909a6118468a936f279a1292a4ecf3d1dd211849e6847f1bed3d4602b817f099212ac03b81d9282a02eca5387ab11761f2c3d788a510f21d0ca548eb9087210a43d8887b114e1eb445a87ef0e7e0f140098015031e0d747a8853f0846191c124839d0d7613646ae4f5183b212ac06087410e8a0614a528e4f1dd23d44138854f2939529e3d588bb0ff21f2c0ec807725764fdca1394a6a95307642558ed10c0a3b5a75cc7410e8649643d788a510f21eac45d883f03b212ac0bf94a3294e3ae4302c7630c0a17a275cc1d9095603040bf80771d71529e3d588bb107e1f2c0ec84ab017e03040bf807725764fdc230835d08f611f423f818b1e6a37fc0d1804d01453ae675c8f3d28663ba2a52c7630bd9528e3d488b90f22528602b800900c5505e0bf87430e8a3d7474d93f70c0e505aa4fcde7279a3b72a4ec0270299526e05f8200a87305340ec80c100ee1d043a2802701e203ec138818f03120d74a1c549981764c740a053758e7e1d1c3a09374a92f1d0c39f921b1e3d52563a187412927020c23c5491862619bc601548f8e861cfc90d8ef8a91b1d0c39f921b291737c49e68ee2a9133bb49e68dfea90f1cfc3a38741099a12c49ba92baa90b10bc26d54838772310aa40c7430e7e12ac2fd406780ce51f69b181f6a8f31d0c39f84c70bfe14fc02b94790a9603dc0a081631ead51ee02b945ea8f34ccc72a418583b201dc0c2546180ae1cfc3a09460a8eb02fc1625467897a132c7a64ecf80ae1d0c39f9333098e38dc2ff80f70a7e152c0a081631d9d4f6602b93d91dfa38ec0b1814482ff05fc954c7430e7e4aa2a31c2b100ee07643a1873f1d7e4ccc2638e390bfe03dc189853f26b54fde3d688b50fde3bb4040930d1dae0e4ca0a80570e821d149fb820504e2090401383090626052c72a4a4d86264b8a3c2c2a3055a3b02372c73f0e8e1d0436c94650df511663a1873f26ed061607b831326b505fe3a1874124b206140bf80c5018e034c6fb8f4700fa060625d80c282ff061479e817f254a3c8a0bfc17f030a3d740c093c318e63ba20c0c17f030a3d7425a807703b2015c15880bb0f5622ec3fc8ed103023ba4337835d041209820c0c18502fe3d7425a807703b2015c15880bb03023c0437282b101761ea445c8a4c830302043d588bb0f0a1ea445c879d030a01dc02b87410e8a4f3413682711bee09cc1018031105e022c22c8181002d3ca60418f28a8bb0f3406f84a89e5312e44adc0ed0185245e9528f28830b1d043a19259030920be018808e87771674765876306ba076c3d788a5105e21e41d483a506120c4ca2387810bd614fc0a84185877605fc2ce8f43030a245ca3c8ee10e7e1d141ae876312b6030c076947a922f12ec1dd418582fe16747a192bd03b601dc48b81852811245e06880c71dee4f346f643bb8b3a3ce4069817f1e864af40ed807700ae245ca048ee1055602ec3d788a5105e0eeaa07cf390e7e1d14745860718d90eee39f874528ea0aac0ed873f0e8a) (q (ReplayFast.packedGroup 6 0x191c9f28ec104760a9c78081db26351d8626b86b31df205fc03b80571dde07643b08f05056202ec3d587ad117622d43e587f9107e1eec3028d632786513476c4d6389763bbc78281d902fe1d1c76093d91e0235863b186f50e861cfc3a08d650e1a359c35486531ac11d8635984d71df212fc9f284d70d663be425f8eef03b205fc03b80570e861cfc3a287851d8202ec3d688b50f761b949ec93c50ec23c0226bd3ef09ad318e1ae8313180118163a187412651135e95284cd0d661d1ca5686f702fe01dc02b87430e7e1d1426b86051ac64f0ca1e942703b202ec3d688b50f763d5c373930d18c650341ae8ee70bfd3d5ea568d63278650f403b805702fe133435987470dee135ca1381d901761eac45d883f0ff21f2c3d488b90f2205f43a1874527ed358e30287430e7e4caca56941509ae133435987470dee05fc03b80570e821d146b189171d92509c37394570102191c96192cf04e64e126b1d4ad282a01dc02b80bb0f5222e440384d7099a1acc3a386f702fe1d0c39f87451ac61b9c6b38c631e6b0e5c1604d639ac60204a56941500ee015c05d87a911721e4426b860525763b5ca0b8063085210e42178f571e6a0f2c20f853f0a9e061472a541780ee015c05d87ab117620fc3e5817f005e00240028007006211840c4941d1bfe11ec0d182730151358ea56941500ee015c05d87ad116a1eec3d588bb107e1fe43e587410e8605fc26b92590c0a1cfca0b85ff1d9e51e4a3185570a7e0614a27460589ae13343598747295a1bdc0bf8d63278650f4a1381d90c09509e3a18741122e3b7437392592885181603b805701761ebc45288790f5622ec41f87f90f961ea445c8791278613343598747295a1bdc0bf817d0e861d14263940d0c0a4fda6b1c4c728261d043a1817f295a133435987470dee135c92c9415018201dc02b8745284e245c78e86e71ac64b0c337827304da3b72a13c17f295a133435987470dee131c06087410e8a505c138826d040609cca0e8ed7261a3b42a0ec07700ae02ec3d688b50fde05fc962824106124f82a0bc07700ae02ec3d588bb107e1fe43e587a911721e4426686b30e8e52b437b817f02fa1d0c3a2940d261a4fde95d8eed27a6509ca0b8c6309aa1182986c7430e7e1b9c3b18d6689af13343598747295a1bdc0bf807700ae1d0c39f87411dde3c149fb81d924b20ac4040930d1dee02ec76087ad116a1eeca5b93d91e021d8ca5a84d6a7b31d0c39f85ff0aae14fc2a593d889af076403b8057056202ec3d8887b114e1ebc45288790f5622ec41f94ad02fe52943b1853f0bd21aec26b941d08c152de3598081261a3b0415881d902fe01dc02b87430e7e1d043a284c704e23c041018763259e52d66b286a91acd4cae0ec81d7265552b626686b30e8e1beca55c73f09921d0436c54578dce1d72a21cf1d0cde358aa0bc17f00ee015c0c7800500c54fde3a1873f0e821d149e28f0518c231946afc6ab18c51d763a1873f0e82359c6b186b11abd1ace0bf87430e7e1d043ae93c327ee12ac9f793e5257a505c48b940b01da030c4c386b31305505e95e817f29025032a05c7430e7e17ec7a353f78e7e1d141d894170eba4f0c0bf94a927ca502ca21945727ed502e78f891701da3ca4a0554578e861d141ae94a712a2515a9fbc7430e7e3bb476e93f71dc552a626384c92942528c7a8940d294f1d0c39f874506ba1d8c63254a3899212ec7a654a189763b8aa2bc0c301da3d32a0bc7430e7e515ca0b81d903ae4a94995d413265638faa0bd2a528ae1d74a0b93e528864aa47915443a78605fc3a1873f0bf65032773c53f00ae155c2a58e391dce03dc0b18140a81b1d0c3a087451dd23d7492c835d281a3cf2a0bc07700ae515c3ae944301764f0c0bf87430e7e1d04a5094171dba245c92c9454a943515c9f2875ca82f515c3ae93c302fe05f43a1873f0e8a505c07480c312a2261c3b193d2a82f1ebc45288790ba21d749e1817f0e861cfc3a294170ec631942f4835d0c0e39ea4b7c47f12dd515e39f87450762515aa2cc7430e7e1d14a2c8c64a8af515c2639412a8af1d749e184c902fe1d0c39f874129423b7448b9259098e515aa50c75d27861324a1e807700ae02ec3d788a510f213340bf87430e7e1d1c3a08745294e1814a2f835d18c2319435586f318c5517e2638ee8a82707640ed8f228ebb1cfc3a283b10eb94fbe255823b18b54c6e98d80ba8fcf0a9c964475d8eba1f9c78f80ed02fe1d0c3a093ef2736245c92c940b9e3a030ca04c7430e820204a058982a7371cfc3a0939aa7df1d743f38f5189763c7a3f3c75d0e861cfc3f384ab0bf61d0c3a08f51257a504c7ae4f5189561d0c39f87410db249643778f4709663ce23f3d2a903b21d740bf80770e861cfc3f38f5127de3b447668ed727ef1d8c076898701854fbe0ec80770eba1f9c7a8941502fe1d0c39f87410e8a49649fb940906ba31849f78c64a8131d043a1925903b201dca4e945f28124dbaa4ecf471dd251860768eb8a8bf05fc3a1873f0ec6261c061817d0e961d2407680df01d2522c74781c9285f069ca17541d8e1a0f143298426a7ef076403b805701761eac45d883f0ff21f2c0bf87430e8a3d349fb92bb01da0d74104942708c225440c5825d08f602240d18273014e37fa7a8c73f0e821b6437794b31d9a3b8c156820928c1) (ReplayFast.packedGroup 6 0x343a74ec17f098e062c1cf941501a603043a187410e8a393c96381a1004e03c407e827124b21ab6255939700ae1ab403c80bb0f5a22d43dd8e990cde3b2c7228b031c393a6602b8e551c5a2c0c76b46ad8956030402b805d0d5a3afc71c807b062602ec98e93689c9f034c25580c102fe4e5c02b87430e821d14739925926f639a49de93cd04da01ec72d8dd104e602ec01a847f267e023a710c1dd1caa391462dc66f1c712c0e1899366873f05fc3a587490e861d1462d8d5f02fe1d2c3a487430e8a132458184c927ca4fbc3a0873f09921b6436e8647073e357c6f8817f00ae1c4495494b303161d7419a92c71cba0ab4a0d4d678e921d0c3a3807f00fa020c6e884a512de39a26b0c2ad1d7d0e7e0bf874b0e921d0c3a2839f18b7359c732439f9abe05fc3a587490e861d14264839f160739ac4bac07f25da068407e8d60873f13249f287410e7e357c6f884c90dba191c58182a904ae05fc9cb80570e921d0c3a3874524b2316c03f807d1cba39a425284ad08b6252c4ba839f2835316e3a087431abe37c426492590e7e1b6436e864716060aa403c817f00ae4aa4061818b18b603a405d87a91172212c7108ecb1e7e10eca574e218dbe357c6f8939708b648d426e843b1eb6181c74c4df182fe033c06380d31d1e37c49838e6a9607357c0bf874b0e921d0c3a28b032786397c6b3c07f25da068407e84c91ac3030c06f80e90399357e25f939a847705fc3a187410e8a399476e807f04752c0e581817f0e7e1d0426486dd0db2191ca59936f1dc63afc775807b095a0ab421d92a9031652ba581c0c701a6522a356c17f0e861d043a28e691dc208ee99781a0831707740f08e4f258e39ba0bfd2a51abe05fc0c580d1018e034c11d86ad0e861cfc3a08b03292e379c48b8f2325ae5152581c7450e8605fc5818d5f82fe062c06880d304761d0c39f8d5f291e3bbc7828d611e01357e0c580c7293e062c06380d3291a08eca44817f0e861cfc6af949d1ac31d8c5af4d5f82fe062c06880c701a608ec25d86ad8e861d043a28ef91e3e3d34a45835d294e31847a3866f1e72130ca05423b8d5a12fc9cd818b01a21d143a1817f01a608ec5818eee8d5b062c06980c701a205fc3a187451df23c7c581948a83174a940c544d7877230f20c5c18b09ae1ab49c594971e452c0e1ae8b028d5b1ab41ae874502fe1d0c58146b384ee2e2a356c18b0d5a4af43598761096a52049f84c658772501a3b0c7430e7e486c7ae46b383164af426b94811e8d1ab60c586b30c0a4dbc25984591dd1181625586e484773be4a328ed883174a9411d84d70d6605fc03b80570e861d0474e86052786508405d87ab11761f2c3fc883f0d5a1d840c58f1f122e496478e94090cde50cc2328013002a11ec0c4825f034609cc13b8de701c2029a0c5d4211d3a01dc3a1874506ba25440c7818b18ca004407a80f703460974139827704ea4bec6af944f294e4ccca064d5f9c5a37fc75e804f1ead319639f87450e8631943a08c610e8e1bdc6af8f4c8ec31ab426b8e9d00ee015c11d86b30c0a4f0ca1080bb0f5e229443c87ad116a1eec0bf87430e7e1d1c7768edd29521d842ff940d0ec61bd477586e31acd1d86776817f0a7e3b9ca52940c8ebb4f84a0346ad89ae3a7403b805704761acc30293c3284202ec3d588bb0ff21f2c3ae87610d5a3c7a3b0c4d70d6605fc03b87430e8a0d744a8818f0316004407a81a304ba09cc13b82750d5a38846f88eb326ea013c05f80a08ebb4f0c77186ad897e4f92302c4d71d3a08ec0bf807700ae1d0c3a08761282a02ec3d487ab0f5a22e445d88b5100e1f2c41f87ef0c0a1ab478f8ec9122e496478e93352866191c1e3921f1e311ab60bf94150e861d043a2835d18c24bec356935f1dad1ab626b8e9d00ee05fc1ae818f01e21d143a1873f18ca015c964933506121ab40a594508c0b135c35986051e3e3d44a328edc8c0b135c74e807700ae1d84a0a80bb0f5a22d43dd86b302fe1d1c3028ed71d9e3584768460589ae3a7403b80570ec2505411d86b302fe1d7430292ba8d5b1d0c3a087450d621ab479a8c60a5771d8411d84d702fe1d0c39f8eed2952518ca068763130e030c07594111cf51d763a1873f0e8e1d0477186f71e9a4aec323934b0eb94aee04080bb0f5222e440387410e8a4c6c967830904064f84137827305751816040823b0e821d143024f5781c202826b1c26f04e64b0a302c2710c0a09b23b0c4d71d3a1acc03b80570ec24fd405d87a911721e447ab8d631d920824a3d921f1e324e0c7934d6380ee015c05d87ab11761fe43e584c9047605fc3a1873f0e8a0d746328951031e062c00881a304ba09cc13b82751ac6015c05d87ad116a1fbc3d488b9100e1cfc3a092c928f60e6c9c74f5789ae3a7403b80570d661d849fa80bb0f5a22d43f787a91172201c264823b02fe1cfc3a08ecd1e3e0824964947b06121b4c9f094708ec3132435987610dca3b723b0c76109ae3a74264823b0d6601dc02b82a301761ea445c88070dca52ac36f93e926aa39ea74ec1d9292e504a6b1cddb26923a723b0c23b09ae1d043a28ecd1dc63c7c156808104e209b40ec8605840609cca0e423b89ae1acc0bf87430e823be411d8f050c0a12eca32936d1db108ee3b084d70d663be403b80570e7e1d043a284bf28ca0ed436e8ed90612)))) (q (q (ReplayFast.packedGroup 6 0xd7499980e50e861d1474d944516fa112499d876114f2343e0d38dfe96fb2df47ae4c61a67201a25becb7d1e99316e25d8c5b1e3a3cf47a1835d0ec6503a62dcc5b1e4631cc7ae4c5b8e861d042ce94a916fa3a1448b86070cde355a5bec7430e8a0d74a538c5f0c0e3a6a581c17f0e861d043a28db51b7237141ae866f18c24ccc91047b7a7461eda565c14b003648c24b8c59d02fe1d0c39f87451daa36d23dbcd5f02fe1d243a387b7272e39a46cf8e6b1cae039426480c3266601f46b38e6f094a116c30389708f6f004c0bf84c926661edc6e080e5018600640bf80691b811ede6af933302fe1d143db922128821674072835d1e723a2ca3480c28f6f357c0bf87430f6e0d746da8f1f1d0a0394303898101851ede6af817f0e861d144a88c5f28b2030c2a780e51b7e18046dd46ad82fe368c06b8dba8027004c0bf8dab031748c499c923280273b843568eed096a3afc02d817f1b56039472f823b262e39ec0c58013017603249698ddc8ec301049134013a6661ebc45288790f5622ec3e58eed096a05fc6d580e51dd21674a2481890026512a0c5ce7b1dc23bb425a8ebf00b608ec0c580bb01ae52820c5ceed28be1ebc45288790f5622ec3e584b51dba1d8c2ce818b0bd91ab60bf8dab01ca1cfc3a084c90dba030c00c802100d610540a6447580824ba211dc23b05520a9c764423b9ac23b720c5c53f287105fe95287430e82062c9f3817f03164e4c73287430e8a01fc0d080fd1c32055c0788027047611d49cb873f00f61ab476493c31dba0e7c33789170f6e1d840ef8f230996486c9ba476180ae1d8405d47b789564f92356c07b02fe062c9c98e650e861d1403f81a101fa38640ab92ed034608ec23a937f269e1e4c45d879f0d5a077c0e88f231d0a525c9838de708fe0232356c23b03163bbc0bf93931cca1d0c3a2807f034203f470c815708ea4d3c3c888b90f6e1ea4150807b01e2015c39f80bb028212ac259853f0bfe3c8a23cc6e709b9062e3a0874324b24e5c356818b2786343c9638e210d5a062c9e18d0f0e861d1403f81a101fa03c4013823b08ea4b1c9f580570e7e11e47228e1d1dc2055c03c8761017612aca4392bd1e72486c79e476180ae1eb445a87bb285a04fa23cc6ad03164f0c68787430e8a01fc0d080fd01e2009c11d8475258e4fac02b873f00f611e405d84b3096a12b47ae921b1e9911e69cb93c312ea015c02e87ad116a1eec23c866f285a4da223cc7a911721e4402b8e2d0066358a0c5c6ad047605fc3a487430e7e1d1c3a29415159601fc96381a101fa11e40ee81d3031638ec72a8e451c66131c2ff921b260e152c37b8e49094a373472686e708fe380450e447984761ab4a0a8acb0e861d1403f81a101fa11d496384790d5a505411d8acb258e1c4419a8b7d160612cc25a84ad0ec23d32581d38700f61d0c3a2807f034203f40788475258e015c05d87a90f5a22e445a87910f763a645818c5b26fa38dc7068d6382ae017a62dc07b00ae02ec3d688b50fde1ea445c88070f3a09cc9cb82bd258a1aa49f092cf048e116c00382050626023c71a82891b992c0e02b8e3b1c262c0c7604b7d8e861d1403f81a101fa03c49638dd11c1d2b2e0bf8e731a1e39847348e5d00f612d45658adf83ba062c9998e2e95970344040817f272e015c3a0874501761ea43d687af117222d445287910fde21e45658e2f06264c6c12086a90406358a565c0d1010205fc3a08745266639bc3b1932f010205fc02b8acb27f6017c72d802f006e083401683cb1ccd2b2e0bf93331cde015c0a5814d061214fc2a782410bd639b4003857d00c525d662d8e548d5b13249f286ac8dcb2b34565839715bd1ab611d84c90dca01fc97687430e8a068407e873f0e8e1d0436c80c30df61d2c3a486ac8dcb1e140bf87430e7e39847348e5d01a21b942ff85570a9638bc73681dd0626058c97146e582fe1b9472f820900f6398406880570e7e1d040c58e6f25ba02eca3d94188d5b03ac07081cc88f33b2c7228e1d0626055c9714475819e0344996947e873f4fd4a108ed884774e5c3a18741073e11d448b823b0cde4f9a11dc23b08eb0e7c3a487430e8e1d043568b7d278625d46f88d0f099a020c23a847928ba030a5bec7430e8249641cf94150d5a25d45be4e0f80ae39547768ed703ba0c4c74c87bd114a1fc49644dd18e861d1403f81a101fa03c4963939700ae01ec25a866f1d7e383c71c8157062604fc3de88a50f5e02ec06780c71cf64c1c6ee4b7d82fe4e5c02b873f1ce639747348d0f00f612d49de93cd29664aa472d8dd1031639bc10280c70ec64b3c3548b7c92eb1d2c3a487430e8a25d2687c17f28691ab69cb87430e82343c35693c329465284337925909763ce26f8c17f272e39ac7398f2926f51ab60bf8d0f1c9e062c060839f0e861d043a294151d3a4b1c0d0802701e203f413892590d5a12ec6f84e9d897639aa727c0c102fe4e5c3a187410e8a12f4a3384c31cd63ce40d0866f004e09c47714d0f81820e7c0bf87430e821d14263818b1d3a4f0c9f58e4f258e068401380fd049e496432393c327d605fc0c580d309564e5c02b84131a1e01e405d87a90f6222e443d8791114e3acc33793f11e7e1d8c37086ba9d67034c02b8e551c5a3d84019815708760182687c747099a1bcc39f8eed1dd23bac3b186e10876) (q (ReplayFast.packedGroup 6 0x133c7658ef71d16016c1dc80d50c0a4b12267c01304761d1c3a5874101021d141368271041a0a7400e82730f0a076403b817f0c0a133c26580c301b617846d744cf8f0a076403b84cf25d217860bf8da91b464d4c02d83b92589133e0bf87430e7e1d146d78e7f1e02036c2ce80c3097e3be43038cbb18be0e5c6ae423b80261e140ec807702fe08ec6dc8ecb1dc2016c104835d0d66301c7708ef702fe36e43a587490e861cfc3a38745053237b413b80cb171609745c787f911761eac05d85e11e7a486c79c84a51712133c2418b87088a3caa359cee106ba3bdc3a1873f1d160ee49bb84598e861d1461e873f18923cf42ea8c3e889f3b8477b874b0e8e1d14a35423b80261d0c39f8459150e486c11d844f0d66301c3a1873f243605fc4b88dc08d670d74009878503b201dc3a587430e8e1d043a282990d66300413b80cb171624545c6859d08ba3b4405d820927ad1ace0bf87430e8a48843598d94889f0d7407587430e7e486c0bf874b0e8e1d143878daf1e0216744a88789052a3a8c5c582791bc2010405292bf00d6113c92092a31c263bcc77e851d18ad08ee0bf8dab01d608ea543c459097e1d0c39f85fb09ad1fce0bf84751b5d1e2e3d780ba89af004c26b84750e961d243a38745053207243c5835d0fe62a1c2ce8e95170a37da543c7430e8a30f45c583b904ee37523f9c7430e8a39fc6f08f01034e167453c478b8e863b646ee8e7b1dd2069c1dc859d150d135e0bf87430e8a36ac6d78da324420d7426b445980261e2c22c8ebf06ba1fcc6038ec11d7e3b343a587490e8e1d1414c84a51bb611fc13b8b888fe7116475f835d00263b043a1873f0e8a39e41dc8c3d0b3a4ddc768445980261e2c3f98459174530a6256935897472e8c603c0412461300e07a818697471d2c3a487430e8e1d1414c84a517460d746008c031df23d1c13b859d171530063a5874705321d0c3a28de11bee16746008b8a98071d0c3a2847f1712314413b859d1e012e8e3a5874705321d0c76c8ddd1dd23b8c2ce847f174630063c48dd88fe7004c3c587850e861cfc3f9937700b6076403b8bff06ba082460187ab11761fe412e82731801300e6018ef91d1e3d1c06a93da980712b405d80d901ae39fa600c04101b601f43a48747267a029499d8445093d2ffe3a18ed91cf63ba477183b90b3a181c65d47f38e96004c3a487430e7e1d1c25281c926ee1d2c3a382990e861d145ff835d0fe6167453c8c5118be30f45c5808903d637525ffced91bba39ec7748ee308fe0ee43038c908f171e140ec807702fe36a46dd8dab1b5e016c06c84ad06ba082405d87ab11761f2c3fc825d04e609dc13a8d951b4e01f4025878b257e03746cc80a101ea068c0c3478b86ba1d0c39f93770f152a6e78f8f1d0e961d243a387411bce12940e4847f034e2a6a5bec04524b92c0e020925c954b1d0c3a28aa506ba2c0ca0694a714f2343c74d4b038e821d142ce94451d2a37dc33781a714f92b7e3379444954b3bb46ee8e7b285e3ba24bac17f0e961d246e292211b82368ca538dab279a0724a178d9492df1674a538b7c92b3105403847f38e8a37dc74a8f47034e11fc53b478b82fe1d0c3a292211b8236ec6d1860718bd117e3a187410e8a300c600845b17fd004e009817f0fe6367a009c01302fe1fcc6da401380ee1e2c3a280130e8202041368273279a4ef40ec89450fe605fc22f8db8928b03b40c047f3802602043a287410fe609c222fc17f1b8a12d46d4805b08bd25060768939897a030a3f9c0e50ec11e2e00984c90e821cfca5986d88ec30074034445f82fe36a46dd8da71b2a0ab401d847f019a0eee9e5808e8027004c1dd8adf1cc90eee0ec81d72826021e9998e3e80274c5c0bf87430e7e004c1dd94350ec2021c6da8f1d122e0394337845f0f1617ec3dec17f1b6a1d0c3a094411ac21124036804300824ce47018aa48f17131c62d445f81ca08ee63081f8810f1c4419a823b0e861cfc3a0874506ba021c7658e451e86016c10480f70626301c60187630d623cf412484c70bfe1fcc29f887b0f7e051a043c711066a08ec1ae894101ca021c4a2831318e63952043c35d0e861cfc3a08745127224ec6008c0308ba16744ba866f08be03dc76b8f5d098e08242ff853f030a051c3de87bb114a22d43c587fd0f9a005c12e8187005e021c13981a3014237fa4a2cc731dad25060bf87410e8a36a46ce94911b891d861dd94350e22004c19a8edd1d7e38e4776831325521d823dbc44500d91d863a1873f1dd250fc3b18c2887771c44009833502fe1d243a38d5f0ec24e5c7328e691b3e39747178e6b01ca0c4c26480c300fa0eec6b3476180261d8426492a91abe1c4419a87490e861d1c3db80e5018601f425289411e3a510478f896f1bcd25063a187410e8a0d7449d895112b2252ca23845b06263b2a3dbc711066a05fc3a187451b5236746da922118c51d866af8711066a05fc3a487430e8e1d046d58edd1dc23afc71c80e506261324061807d128a25041ddc4a508b624fa009c0130f6e50d458180e50402004c3db943526662c0c072823b0e861d041dd8f1d1d0a510448b866f1ac2112499d8761154a069c6f34d619e463a143a187411e3e181c6ab43bba66650d498b835d1ac231cc7658e8b27e2016c95e8763294e503c1dd844901761d840648dec9ac3) (ReplayFast.packedGroup 6 0xc8c0a54087810e004c9e1825d02fe36bc6dc87430e7e1d1c6e28b8924361bdc3f9426d894e06a42408a5a810f08ec00993c30e961d1c074826d089e133c3c480872505133e0bf8db918e63712227c23b01d2004c9e1817f1b564b4c009823b02fe4f0c6d5878901d21d2c3a3844e88bb4b4c07493c30e961d1c3c4844f85360b1211dc013278605fc3a587470e8208ec2278db51e3a3bbc76e825d122e19bc22e80e7099e01b4021804500824ce414a8dd91c06297a267c17f089236d222ec44f1e3a004c9e18edd04ba245c3378e8502fe36d423a8a9a88b335743ba8cba889f08ec00993c302fe1cfc3a387410e8a11746dc8ef71d163b8422783b906ba31246218459099e3d0c35586f51889133e02084cb099e4dd222ec0130476117413684d70da60d7430284ce8e1f082c11a46d381ce4f0c76c8eed1cf60ee4224930b1cf61d2c3a4873f039224546ee44d7802608ec22e93c304da1b4c1ae860509ae01a43a1873f0dcb02fc2fd46d38e8e1bdc39f8ed91dda39ec77183b90dce1d7c67744d797fe25bc1ae8f011d2a0ee426b46058e921d0c3a387410e8a010c0209339008e380c2538a7914fa116c53b44cf81ce01a222ed3c302fe36bc12e8604847705fc22e84cf1b6a1b94267801304da05fc11d8db4899f11740bf84cf1b721b94267817f1b72004c136823a899f004c22e826d099e1b4c372c4bd01ca1d243a3844900da010402384a709e91b4e009826d099e08ee3a386f30475133e9e1817f1b8a31cc6d5445d80264f0c0bf845d1b6a3c7476e80e504ba245c33787bc88bb004c9e1845d1e7a3b841ae84cf1e861d8c00993c31dc23a2c0bf8db90e961d2439f874716062df46f681c905363abc0d3827914c1133e0bf8db901ca3cf474587451abe3ce430380690086010499c8e0314f51176009826d12ea4f0c3a587491606072455242c9a5ea0982136c01304bb13249f2423b8e962df407293c30e8e0b24043d2d30535004e11d808700263994730817f1b3e1d2c39f87470e8a1e245438e5b1cbe0a5413a86e48477021c72e805b1cd201ec0098e650f0a39849cb87410e8a395c0e983b901aa08ec12e94351ce6020425a80bb0f5222e440392c527d209cc354826f04064b3a12ece651cba4e5c388825d08ba3194999833484bb01ec26786df04da097473544cf81aa074c02d80bb0f5222e440393e884db1bac738423b8026021c7328e5d0f0a398472b80d51cd201ec0e9805b1cde4b7405d87a91172201c1dc823b27d21b7c12e8e730dc639c212ec73f0e8212fc36c423b9cde395c0bf8d9f1cd24e5c3a487430e8e39ac3038cbb08b6324423a84a4810f004c03b823b1e3a3b24777825d099e245c9c4826d292e036437386d303ae021a369c17f1b6a1e2475482a100b64b0c13a8a871db9133e3a1873f26ee09b6791859d02fe36d43c48a871dde3aa43a587430e8e3b7414a827515a9097611d80131e3a3a1412e89171dde1c343a386f50ca63c9c37183c119c10976764825d04da1d0c39f921a84db132c9ba425d9d0a073c0bf8db500ee1d043a28f2309660974073826d010209c4224806b803a01aa136c17f1b6a039c25f8eef01aa016c15080bb0f5a22d43f78edd04da507c022880e84db0a8402d873f0e821b7c3698647266909767428eef1e4616743a18f1f0c0e0f0465d423b82fe09b411d8b851b7108ee03b81d900261e1411d826d0e861cfc387921b0e8e1bdc12e84b5099e25c43e5818b0e861cfc90d817f1b761b9c5c3817f1b761d2439f87470e8a3654252847f18a60e5c69047cb950e2e2a22fc73f08be0e5c60f44cf802608ec136870f099e1d0c39f921b0e8e1bdc12e818b0fe509763c281d900ee3c1476b8f4d00b612b406c80bb0f5622ec3e587f904ba05fc5438dc484bb05fc6e280e303b201dc77693d30412097413982771bfe4cf495f81a3180638b25c5c17f1b524c546dd805b15bf02ec37387a91172201c16047f382fe1d043a28dab1b760d743378c708e1f09b411d801302fe1c3c6dc8f431e7a1d8c543817f1b721e2456f470f84da004c38787f2950f038c04087410e8a1e2454380688e1f1c3c5c3c0dd04011fce009823b04da2e1c3f98b8982fe36ac91094a71b812e1e0bf8dc5170b038c1004adf9d5e3bdc3a5873f0e8e1d14770829506ba50924b8c08102fe1d043a28daf01c61e244b88a87803a01045fc826e92e305fc0348dae8fe74d545d144d78e861d043a28c3d15be310a136c01304761e140ec80770e861cfc26b8ecb1dee3a2c02d83b901aa1fcc4b88f3d0bf612ac136497182fe36e47458f4303b201dc3a587490e861cfc3a292bd0ec602ec6638c490f52060c45c8a910fba4ce40e481f501b6181c3018f39247e3cea3f9cef71d160ee40bf8db91e861cfc3a387410e8a3b84227835d00fa036c6218c4908b2030c35584bd0dee311226bc01309ae1fcc954897084db016c04087410e8a09b413992c492e3004c11d870f08ea05fc3a1873f1b8a368c9108dc107721d8c6634915834e1d7c54847f38fe61c3e040874b0e8e1d043a292ff04d9135e95484d68d671dcc548460582fe1d043a28dc51b56368c337835d2905133e76c8c731e0908ee3a3874b00261d0411d80810e8a09b4138820d053a133c06e85e18992030a267c23b0e8a1d04040826d04e6004c3c281d900ee))) (q (ReplayFast.packedGroup 6 0xa623d8c07904ea081c3d843d187a20f3c38c4a7983b6221253bc05f25c2245a530c6e70962137252dc0eb09e925d607d924292e34dac3f3496f82b6245a033c05700cd1ec614f87b0877701d41dd48bf80b64b3a45dc05b263522e60649340916f074498848b581a65212459c4af27c522c615193e8915f12dca524185855a0612455c0752771021e0e8808691530744a1b48a783a24fe2417c075105d22960bf922080c7015c031405f80ae017a032c05700c9018602b8060830f01dc0c3424180b60902047c075011d097e03c825e831301dc0c4418f80ee063a045c0750115118e03d8462848b016c122424980b60922121c05b0485091e02d8246828f01640a3414180b205020a1c0590285051602c8144827f016409f446180f61182232c07b08c9023603a808c812301d4048426180f20982233c07b08cd063603b818c8e731c6c39c445d8e7e1172450c8b7115d218e45b88628f8b22dc3e24889916e222200bc8b5002d224645a889090cf22d443348859172508a41ec8b9114120de45c883c905320dc414481d906e20723edc8370fb51f1e41b87c690cb2214432485d910a2172423c885108d20ee442883a8fb322143ec489b9156226a422c8ab1089222e455888a8f0f22fc3c34897917e225a419c83311512256419889490fb20cc43e4869906621a242ac83310a921ee43d88a6912721ec4494879914a21e23f1c8a50fc520e645d88388fd322ec3f4470591661c12456c8b10e091e1e4568704802f1e1c00b47ad819e015c3d647e780b61f9a48bc0f700b24c223d5c1cf0f5524562e592908ed31cfc3b44841810249c241fc04f24b520c6040926088e3020c23840a980fa02a2052c07d014918fe38e863e860b1c841824473810611ca23bc08308ed1a263a0868884e302041384269810209a2135c08104d5203e040920c84df0204137476d8e7e1db21bec74506f91d9e39f87668ed71cfc3b545378e3e14da2ddc7430b751a363a0868c8b7b1d0c2de45bf8e8616fa2dcc7430b71028e03e80a2814301f405040a780fa029a31ec71d0c79191638e86448c831c7432046438e3a190a29ec71f0a7914e638f85388a6b1c7c29a453b8e3e14ea345c7410d151a3e3a0868e8d0f1d0434343038e420c0a183c721060d0c06390830087071d141c1437f8e8a0dfa1bdc74506f5201603f9206833701fc0cd419980fe06620cfc07f033d17063a185c08ff305fc9b047f78e4249323f9c3d3248d1fbe02292268f97011c91747c982fe37023dec17f1b651eee0bf8d988f631fdc12f47af82ea07ca3d6d3bb00bd1eae03b80f5034a061a033c60d0872019a3d4c62900591e7e34a87588f0b20643afc8ab10091d7634886fa838b1a7c3ac41c3838a1d5c0e147398b161ce2369c6d3034e06947ed46d3a01e06a483546ad854603541dc82ba8c0b076402d83132769135e22384fa88bf17ec2fe850f0b7d1176360876c873f4c9c136c87b10610976068816125c507b6156805b03b2501496487ef116a20b20d0c83310810676952801283171e7405dc8b90f91005603a80cb04f600ec0454013802a004c03f817f0e861d140c581a1003648c46dc8db500f64bb40da81a3260e4b1c0bf87430e7e36bc6ce93651b2a3664151805903ba00e40ce808b0f3e22ec3d58c29017636ec259921b1b8106760bf827304ee4e1c6d5418b802605fc12e801302fe07b400a818b27860e7c009819d258e05fc6d793531b3a368c0ee83b91c0e3664079815502fe4b1c6ce805900f61d0c39f92ed034607c43f087e3116a22943dd87af028202ec29f84ab096617fc6e0418b802605fc0c5825d833a36d211dc0d500f630a430692f30f5107b60ce8db88317004c9638711066a00540c5819d9c0e117c3a5874925d211720c5d2c702fe36a46d78d9d1b460c4c1dc8af6810f03cc0aa813e802b021c009807f0e861d1400a81a1004e4e641264015802605fc26b8087002600540c5824c802b004c11d8309010e4f0c00992c702fe1cfc3a08db91b4636746d5807b03a60164154825d1b8a12d4337801501da09b46e08763033a0b3467582730dbe1ae445188a7115222d443d88330f761ec440080bb04be07b4008813e84db01fc4a0401582fe4f0c6d5866f096a0aa49638d9d00b2368c0e9807b1b761ab405d87ab11761fe441f819d04e6097c00a820708c6369c23f93a51b29021e009807f0e861d140d08027010e1d043a28270810f1d0c3a2801300fe021c0d0801b01d24b1c388833502fe09b40348db484db1d0c3a2807f0342006c9839397258e03a4034875d02fe1d243a38da91b7236746d5831308b619bc1368dc51abe1292043c013010e05fc26bc23b1b69133e3bf81f688bf010c03f874b0e921d0c3a2939e88bb07349764087810e004a136c45f1815021e043823b81ca01fc3a587490e861d1403492d30036010c9ce4087a72e4b1c03f817f0e821d146d48db91b46367415681d30626021c6e2866f266236aa0c5c0272559021e03d805b02fe1d043a28d5f1b761ab425680bb0f5a22d43f780870492080c10482711b55021e39f874128e5004e00993c3010e0974a1a4087810e004c11d818b1dde05fc6da80e327863b7478e874b0e921d1c3c480691d520a5402180412672011c13a8e191bce09b478c418b82fe36d4071845c810f08ec0c58086889f) (q (ReplayFast.packedGroup 6 0x45c290911b85da446640e885e9c6f01f4010801900fe38dc0e150018a1216fa7f3d001062640ec84d81ab1fcd415e018805ea00301f403f911920ae06ac80050599d3a0a6a413c89b104d400e03e808100fe400c88d81ab20b14c76041807f223b143c2f885c09bcf020c0408de6a01b01f403f9005a00a209698e906703524032410c82510414016802911c92cb1de44b25331810601fc997c50f0b7d4cb60188061276e20ba995c9690f0226524aac78112a94ca636086f6a00b416c0d59004a63b06940d38fd6a637084c1275317886a18c45934b2fa5c204fa37ecb43165e0f8459145438dfa1bfc2a153158432086c38c53118e32086c929530d80f20a7c9ca530b81ee4902984c47329261714810530780f612cc4424223840a088a97fc55507aa109a97dc16302894bde30085eaa5eb0ddc0cc52f389921092978c28125d308341344d098cc6197c6844d919b221dc43ba8cec9b2336443bf8cf0a5bb143c77e52d78c2e18da969ceb9018601fc92952cf88fe11f47ec52c99fbe058c7e352c78d1e1a5423852c589921d9a95fc0eb01ba3f7295ec54b07ae1d9c3258420a5770c241d682d9069d399e3378e66900320cc40052ad809e04c2948c65104a949c63e787a3011949860eb80f7030d4976a1484dc923324643c0891ca4b74edc0455257a4b2488c28ec6950d11046e219851d02360182926c10906ea4aac2f883ae8f6b03cc07b8fc882371ed408d524782124aaa920c059293148fe029802ca46b081c13c93aea46702fc3b286d8a45f026414c5227853e081c13a825e80d701ac12752218a9e040c0a9521d8a96486e26384249eb713047ad520d86ee0eb2903c37704d147ce06f80a4a34f096c35591a6a257173404f81cc95e32bc4579865f15dd428630a8634a13b14042ae8520a043143c2dd413581fa0662097c135003604ba807c5090a693d8634887589ebb038427c4f5b87a610827abc6331ea3222444c4f4d8d321bea207c621044e18fa202c405003e103a7a3c0e101493d0e02684951e7f0f342034f3d903a0baa79dc5c30a1214da79cc7010c653cd616c92529e57142429d4f2784560c12791c195039514e61fb85070a710f3e389863f0c7a014c1e784069e3f141c29b4803912e200a78ed28f24a93c6630e86869e0b171423685b89e03171c77ec1950b753be6310802c9def049429d4ef38c42187c0164eef8a1216e2776c3870eb13bae0938304836304640d84ee986d61d623eac8230fa93b9e13286889dc7187431f4ee1908a21c21b3c2d306cd3b7603d80791db3185c33b45a78a06169a76bc37707693b5603d84b511093b4603e80dd01853b3e00d82309d9b1d543ab849e9d9717142df4ec98796110c20f4ec1809a028a75fc35d07513af675f81d71d793afe75f909d03be44aa75fc1dd03b207848504ebd83b6076487b4eb3854a0ac48104eaf898e15442d985f69d5303ac49c4087807201640648ea3010e4c4c3ce4ea38356022a1d0c2a307720e8274ec7210e3a08da74dc03701a23a6621a80629d2b188c3434e8f85460ee49ca826d07413a2e0658481007a023a2f7c5ef1d0b143c2dc4e7f8206066273dc6a3094d39e62d988049b83022c6e081f29ce7042416c81989ce31c64924802d0c3e08e2737c233071a08cc11a82db060536a61e585571b5139b6066803d0906023a735c4370e6e19a26dac6931b6939a60cc92eb021616e2733c275040e202214bc2a704120d7418982969ccb114c0384e618a9e111c0a78e4d1b29397e37784fa8f5318ac3d44e5d8c961c6272dc62d0e31395e3aa86f29c9f172c3ac4e4d863a39261eb83d50e31391603c82a925ed0c061c68300859301e4154835d059138fe3f582428c0b0c4c30292e50481318e63183609c770f442034e398976108271bc1310b96072271ac447084938ce43785a0852f0a5c1304e2f8d921d9a716c20527f638863f582409c3b131c2134e19895e2212709c0210295383e2a78d949c1b00c421784831c0f01849db808c9c071a543464e018eca17f26ffd31325e137de00c80689be3187431e4ded8d22379e360868a9bb70ec41d983891bb52e26153820900f2016c99b939526d61ffc5c446f18de21d626f0c59b031d37761ae82a901763a846ee801104c137761ae81d9030d376e16f92529bb30e3c34e829a9bab188c3464dd18d86030a6e6c69b0eb137160a68029083d37069a687de9b7f0f442054dbb861e245a6d1c4cb1b4536e615086490dc61ada6dac61d0d1936ce97282469b5f1a443464daba6c607ca6d4c4c7083d369e8fa84b723e5368e3b286da9b3f0b4c1b04d9d890602326ccc3090759365625d841e9acf4fcc0f84d638c1a07ca6b0c4bb09e9357e07081c1093a028a690c3cb080d343e924823499c31c6c3ac4c73854219243719257048531c644292f098cb2214a3b4c6390521c12630c0270471317e933823098b70f2c2134c5784124c147508b8984822e241304c518c8e109a614c35b030d301e2e487589807018c600c7eb0fcd2ffe3ca806297f3132490e4a6181a210e453049718e421c6c1a947fb8f0e204a14bc9710ff50a4e14b875505252e8e27586fa90130a7c404825e971f08c4108868c971b212c26d4b8b8eca0eca5c4c30916070d6c1d64aa5839e069401987ac9537038424d80a4950f0f2c2054a7d8d2e) (ReplayFast.packedGroup 6 0x17f297bc4af25ed3afe1548ebe8c0b0ab4302425d85420972a62c715298952b603e94aca8bb00eca2e53f183b64fc29ebc34b27ad4e2e2e2938aa73f1c7c9cf4223806a088a684c6571a1136760668d9ca4f7140493d4ea380723a8a5d1c69b174538360668e0c954b059c55248b381ae22ca458c0d5116122be0f088ae915700c445554638b8e5372a24c5c3299d11862568460a6df00e4a31533f8b9a512296ec1031dbd3c662e392dc9dc7040c0a54d5f8d323b8a417c0c7105d262e3498f1893130e2c9b749798092357a420c681108125363a2933e904f25ec4bc88271299254e4c489531316209ea6b88271db953a6a6994e30149539e67f84730a1253961e6853a9dfb33fc239802b07b23bf413754e3803a09aaa70c4c108e5537e3cb87e30c1207caa6ec1950b79536e3aa875329b306542dd871724a55356a6a80a5015202fca678cfea9af01dc03c8366a9ab007c0248f2b08ed534e05f826b005611caa68c4c70a963b22a67c1952949533639d92810ca60c7c263854b1d924ae432054cb85be0cb2a64c1172669531e013801b046d53161be8383070e2102a61c61d0d2618fa963d2c70d11530616c838506f952fe07080a68d5b09d435654bd898a1a0c36b54bb89961d942fd53e384124f8aa5cc5f12041477e0278132a347474c8ef866f2345268e1f292d68ccb269c4d18575136119863308664a96f494c1409264a96b155c19854b3964e19963328b7096430f941f18b209a171954330865f1a150f9e01883e6a54f154495353f782164fdaa56c0db247552ae21c860d09c14b969728144a95308141568240a94f083411a54a58a1216eaa51c627005952861e58d9488c30f1c23e8460a93f1a0c984525b842609aa1f3c0c724b6017a01fc03f085a18c41f3549d8ece0ec2a4cc10325a1525e162869d0599524607d831d0295523ea478ca10ac23342a47c55d0ace32a2a46c20b04a948963759224a917013405054898ac615a42b68d30a90f01c403780bf003e107aa34c1ab28d1521638f871b0b31520e2e4853aa903140c28f5419840a5062a3fc5b5033520c61b48830a8f708c43215479a75e1ffc986547786124832a39c5190e3151c638b8334a8d73cec203546984f6022aa33c1dd289551962e284a4a8c706ac064808ca8bf0c4c453545d84f6023a3c7c6992711137e3c784dea407096c90154598712066aa2bc85f103a0bc2a2ac0d1054222149208791000a017aa28c209117d4d0e15393429f7f057c0e881f69edf3efc2408f6ea89f36ac9fd544d8c3618fa907c721241d22e603b88b8a8970ab452654498d46027c254544787120ec2985c1d72615511634d869108e5148e397850110c2148aa21c47b0819510634c863ca87f00dc030943d87ce20e43c954398d421d62a1bd3fb0f2208fc44254358ff60baa79ecf3d214150cea0182bc82cb3e1c0b28f9ca85f05747b8542d82aa3e2a81ed03d02e6056c0b39044a07b50b48328161207950b60ab816d21513e3612492e5028d3e067c681551f0144ae1c7912aa2af056c0b3904aa293452421a9156a84f0e143ac520f871a483aa12c2810589508e2e38758a843045c92a881b10ba4cd2a0fd11924a94ce60899338a83b045c84e50598ea24162a0dc01d04990e860e983a0a8330a8445f54178e261c5c10e5415870e0df2a09c5c70399504610282af0485503e26d93d997fe213a020c04127b14b3602392cca81b492c210540b89921082347c6230d1d502624a9407879a11c2a02c0f5035206229fcc2a501964cda9fbc5b325554fd6950824ca7e70e2490753f18b3a063a9f7c05903be4e529f5c0dd036e02829f4c3db0e314f9e05e83cd00a200b29f2c5b524454f8e1538248a7c3041c2aa8152a7b707740a345ef8b8a11a42f753d981b601b29ebc34515e54f4e38c93cd898a19fc1ed8472a797226c33853c5913621c29e1c89710254ef60a68334a777093c9dcc023018527464e88089133d4ed63628766a73f141c38c539d808601ba951c58d25454e6e1f193998c2e18ca9cbc50f1eb616e29c9c3e10cc618ca9c7c7550ea607240e3804901494e2e23684a6a713186c31e4f57908e223279fc63f0c7a014c79f4f39902e222479c82ec8d571aac30b8f570ce14e1616e812106094e0e35486190ce14dfe1f583fb00594df602680a89bab020c0408dd4a6f718d479ecf3d111d4dd601883baa6df01f404086a104560a6a71fce3f00c5218642b88610a894db609d9192a6d3045499a536787264a228e4c58b2451464e8c98ff908fa3fd28c9c47f090243ea87bd1c921ee0c3c8c94987a6ce26042ec8986a6cf174c2ef8996a6cb008c1264de78d22379a9b0c8ad10ba147a9afc6990eb14d662e684a4a01b400c806835d1fcd4d4e4458818a69f0b44176534b896a1aec43d9394a693417c0d38fcc9bef02f46fb4fe780fa01fc7f3900ca6831b1437a500b8c2e18d2801c0812006402c0d381a920c1402e801807d01023f440d2900aa67f020c39f83b500254cf630b825b0ce54cee22d85a0a003162494048e7810601fc2e1900091a7239c99d88c70232234a99dc115022624b2473c8c111ba045c4735339a0763f1c0d3903c862f1cbc18b53358a02158c290527b8e5e04ec2b181150a8a49ec29051a580420064096517b84b6116c8d290d7062645ea999c5030ae6))))) (q (q (q (ReplayFast.packedGroup 6 0x7c0984da1803e08da6cfc4ed01853636288802c9b130d647524d7987b6524a6b9c3ab0ed935c642e888c9a9f13146774d2da92634ae1ed83cd0c793426138821b041a18fa677c2710056524a672c3f327113376081819a98eb47fc942909c98d303ac27d4c658e361d1438c4c5d8232045c4d94c59805a0b9c622c5130e3130e628185a7250a147a5e3c76f1521268608c8117134121fe06c8c648e4f1844435887e8ceb131437b406580ca0d9e04f8727071e4c0462c846b08d2171404f872718ba05f4622838f0e86095c22b8eb904e203a4076801d225612a408783dd18c61d6438e840b02221dac3b383930d4e52f433a8899113e21644148367187214942808415178d31761c781cb0b76145c62e4c67841a013c0164c5d84e200740984c59955a311604184690e4e027c1c78c4504e1312662487750f0235c2624ccdd0ee6332261fcc490ee630fa626c367251e4e32622c20d17e752c414e47278b8a065490985ba80cb01943938f2508ae2fcc621cc430eea1e046994c4399421dcc6554bf384ae1dac3b383930d4e2f4461c8bf298771e046954c398cea227c4148d9f18b21e0461c4bf3978a1e045f34bd19a5a1e04652472780ca3c946c885c50b76145c389870909fe4084234846b0e86020c22b8c43050e29d45e886d90e4e382c016820d0c860fcc20f472784ae09cc3ac87270efe1dd463a8d4f1b120b4c32986171b1a19dc3958d408e4f2fcc3b88c45196a336416987270c2e228444c867697e733749168cb90c2e0b4c33b86531132339439588a082232fcc3bf878102212fce5f987730ee2333a5f9ccef0efa334a5e8c5c508d61d0c0418bd11c1600b410687590506319a5e8c7430b8a11a4235875905060a3468484eb083d29ee65c8773195d29d66d08bf70eea2f2a143cf25050e115c3a185c5204216ec27f870914f6095c3b5876707261a9c33a8899113e21644148d9f178e29d43bf878118d129ee12b87590ed61d9c14183930d4e19d444c889f10b220a46cf8bc714ea1e0453d81190a422e8c2af8c4c94eb30fc53a811921392f1e61d878118b90a1e22b874308d2171481085bb09fe1c243898287155b2ab43bf878117e52ab65e5877d17a10a1e9da87590ece0a0c143828d0d4e18fc12b86751132222442c8bc70f022fbc5568ba317b12f1e44c885917962f1c2ae851f07ba12a46a1c4ef1d71310e0328f250b8a16ec8108c432721319e37d848b0c85310e5f887130e1213fc2e2874304ae1d643b58767050e0e4c6218c6398c61e043bf8d7898c733343be8ce698871b1431f8c430f02350c6338d7318c635b2621cc431966335c66f8c6385a61cac30a8c629a1312a45d18d0908152fc65e7878117e13c962e28eb38b761c243a18eec9c570ce49a74e2580a612a270bc33d269d382e200822d0c852bc604c8af100593506450889895e313bc16184a900a60a72032c06519f52ade698877b19412ab61f1939b24da19646a046ab9a061dec63f46658ef63332088cd810eea333a032c0650b8a1d0c1c383770eb21c6c3b594f70e3a1c6c1318377032e0e1ca7a846908d6095c041845708f609cc35580c3005a031407680eb01ce13b4277802f053a1b6410f804f0222199455b8af08d571c7438d826306ee0de40cb838700ca53d42e2846908d6020c22b847b04e612a41ee80c3005a4f9c0178053008e0fd414e82c30db2385c71586ab049a107c9d9854f155a2b1608b811913552ab670f8e231c4a389c6cb84af086e503a355c71d0e0e1c6c3298e0b02322aa45588aad158a1aaa705cdc71c16016c9ba4e2b9af61ddc6bc4e1797de2fc45fb8bf315e21aaa683c56f0ae2341a708c1e91401381619e8349137137e6a2b85269bcb1e043bc8ca89bbf1dbc654406580ca33ea6d0c7810ee62f526cdd31504e1364610982709a171de46c84d09803a09c267dc271004e0662560c0fd0265288e2b785710aba33ea1f3c56714450196a7a85c508d211ac3a182570106115c23d8273070e065c1bb82630eb21c6c38e876b018600b4062802f00ca03b4075848b01ce13b4277829d0db2087c027811115e2199455b83e7011e1e843ca8ac10356294a560ce871cfa3a6c6d043e79bca364c6fa8dfd1bbe3acc0f0805707cd2ade08c8ac1156e185c33b8899111218dc1f18a508ccb389470b8d971c5638440f0805705620f9e25b86e32585044674b8f251eb237e47818dc31ebe07541518057096e0eea032c02f018a1c7438d847b04e612a40288053008e0fd414e80e905861b64a7c8af129f6023c3d08795263e38140888a53022606ac7468da108760192088c71b29f21c1c08b811902222adc5628653049a107c184853f0cca050c1f38d9a8ccb1c6c2a794ef0cca3d1255bc71d0e3652cc55b4ac59a12342c5624ac18e3a1c6c55a8a950cc62b02702ce251c3e181c70254fb9bde37d43038dd2a9f33a5c7ac86071e914dd67128e1f1c2e382c6cb84af019a07841569374a9eb11a404c94f4a9ef34c43b78d32a9eb020c06154efa9de18043068e92a9e71c743ac54f18a420cdc38182eca9df3a443038f4ea9db15bc2b88bdaa9d71dbc5ea540f81a6503a6e0c0c91b8139160ec8e4485930764164406781a6019aa55c0d32955527e262949ea8d30354a3450598e9a4162a6ec0e300e14fe603a93f88f5f033c3d754cf897a) (q (ReplayFast.packedGroup 6 0x2a2c30c872d05a21dec3388ab911321dac67094d9114129b611094e314d9249e5448367104e4ed4032845729fa04644938c2b185a2e6466f8c130442185439682d105de2064409888b0f0e428428086590cae32cc641873919d130b608c88270b8a1d143c086650ed633841b585bb09fe30b4715881b10ba4a3a615ccd70f0235b2493c1190b8a1d9c3538827276a1d14493876b19c20dac2dd84ff185635ac66a8c110c321cb41688e179a8219c2615c119104e1e046158d6b8c2e19c444c8859251d30ae08c93b5185638ac40c889b0ce218646b54af185a224d63968786924f04649da89271c2e185c3388899102e24d45cd8af1182d385e66d8cd5182218649e58e16924f4ed43bd8926a9fb2b8ca7dc78115d90d0e1a189dc9df3191431f84011df12a265448c42a9f34d4c17854f7871217144788469032a48bc2dd87130e2e4994321840113263ae25dcc5c50e8a2ee2936c71524c92a26041874500ca0d9c2e288f115122ee438e87450eb249b4a7ace71260149b6287902106de1c6430d8f5a9ce316449404bb987e613ac31e87150e3a0fcc254863d0c8a1c4c0258e7095130d9c2e28bb91a2e1ace93686b3151149b63ba926c84ff13ac5d184a90566021413f54e1986253845d84d178e8a0e240ca8d16a45b185c96b83dd09521bcc37d80850d4e0acc338880304fd264e04b899297734e44032836714ea17149ba8c490232115ca7a8bb904424c04a7b86171032226c33886a711164b5c1f1922d0ee6539463f54f7a7d20bc2916ccd31032206c445885d25ae42741f18a7b0e7232225dcc74506b62ee4670922d0ee62e5aa7ac7750f022daaa78d11b29911f1e42f87c702f553be13c8ed8a9d7079c4f054e589d61bcaa71c2d106720baaa70c2d1067208841754f57890e3d5c31b54d989fe5362421c3e50112210a9e5d3cb103153661b585baa9af226ca6b4935a76a24d25f7cbcd0f022fbaa6bc6a70ce151ee7ab9398a7d30cdc39d53c3809602a2936c781156148be2e3838929b13ce61ec93e897732ee43b98bb09e4b326c3c08d1c90931e045d948438232121c421884910b21f6c29281b109fe05f42dd4eb38ae234fa6a5c4c50de50d96015801f06c919d605f86748d6318643588670959303b416248299052538ca748ac89a2f16ec685c7090eb1342656187731555319626686fa978f345c3b98d1e95e3088416882ee95930e240ca89938262072a33ac2c50ce920a6013826a86cb0f6c1e6947a80cb0e1c3a2808300ca0d9467085af06fe494c16f83b31c5e52c4061882905310d969c0866506ca115c98088272426264c53fc97b0ef21dec5444993a76a24d44938b1c92d74d4c177492782321e046ba8c310c320ce4493934e926b04643bc877b181e332c70b8619124f206444d89258ce2227e3538766913b249c3bd8bc68e071c0c1774847852a0a6402580a31053038437d47038e061492032c065070e211c9c088291885211e131806506ca0e1c4928829113e4e4412b845714ea312476c8899113a2164423893512d62ac43ba8a8892d7115c12b8c491db2226442c881702324a0439d855b29e1255e16f8c6492a70f6c31649358f021dcc5488c9b02320f944a949258cca24d40328263124a0d9422b82572602484c413895712f6046458e87811aea30c430c82d1067225ac33b49578ef21dec6658a89181e186408c8e17278619da49ac25700ca0d9422b9301276a209c49a8665a4da1de43324935a42624d449b8957023225ee5578781151d255e4ab8cd1186235bc16883391db225ae9e182ec92af1e0466d8ed907ca226444e8859108e254e293860b8c16121249bcc990f02346a49ac77b0ef2484c6648a89181e332c6488ed907ca046419e86571e722262493cac90ee62aba44fc925113e0a0431f83db279a11cc25c86f2924b2494a268029050219d423949258c3618fc31e822d079a492c2394675897219d2478c517032e16ea46dc4b908e5227e37d86f509721b72414c7450e361dac670876706e616b49e9482787561daa3eacd6f0aba352a3bbc3e524d50d9e1e994e086cb171c0ca8eb2835f2a2c1f18a7e80cb01941c38469010606ba143ccc723fe32e20d7d4b1245e030a032d25906ce01941b28d0880cb06bc0888065050e0d960d792590b8a01947928eed06ee1c6c3b587771a161dbc4c941af91e2342403288f10faa095c0d7836512a61e043b9896a86cb0194478828784ae1f540d7882724b233ec14341af80ee01d446d8935124a3b7444f87db105206bc1b283bd124d23c692c85c508d211ac041838704c63c940cb8af101851f5603b8075126e23c44bd895703621f54a6b4eed8e8a3bb2a07c73f0e3133be05f8cee8cbb19745b653e783d6079c51c4ef7810600b409594e49c23384454549af83d626ba1ffc5c907fe3bda032c06524b14ece3ac871b26014e6e59287811611377e9cd87751bbd4e6e655877b1a714e066f28ab69b031ddc3b8876f1afd1dde6858d810eee360a676cced0efe1dec3c08d7e99db33b43bc8777199d33b6676877d19a14d469a8877527014c0698093758ef21dec3b78cd2a6034c043ba87811b054c06678877319a14a3e29092858ab64a02936cce90f0235ea5fdcbfb0ef653aa5fdcbfb0eea2f4a909d2130ef21dec5e5521397ea1e045e9512b81ce01b27afc0291c17) (ReplayFast.packedGroup 6 0xce46684ab58e8a0e242e58eed1e4a2ad487585350a76047c9ea8bd1242e446c6175217956a172c87585350a76043c1c48eed023e4f545e88cdb0e8a3c946318ced185e162494f82d105da204c40f90a109e60e4c6a285f70986485a875cab50e8a0e242e58eed1e4a0ba4285850d0a0e3d5c66d84770bee054c25e8c6319da30bc94f90ea956b1d141c485cb1dda3c9438e922b0a6a14ec6b9810f023e336c617911b18c633b4617876b0ece162494f82d10726053c27982ed1026207c6a28ab5242d35166a28317147948ae3a283890b963bb479282e90a161434283882718c633b466d929f08ee053c2798c2f21d7485c667833921d5485e3bf89ff1976324463f8caf08b6135409d9100a1d71434283814f1a3235646a28a3d08b604ec1a790ea985f30bc3bf8c0ea2370ce45894d41869e48a2612c6191a811c8e391872518492f4616f83ab17a20cd2850c5f709964a227abc50d0e2e0e241d5837b24b64ef26b9c74505be35cc1d58f5186f63cf642087189e4b1c749af4efd879a11ca77bc71d0e8a0b9431087189ddb172c1c4871d0e8a1d6434c81109dd31a646704e2b8a524a0270bc17d241535b631e926d0c8935ae28385890a6934d619e8347181d34263298ce58992107a66fc69f19c9336e38e869f14bd33569248230994b0b7c1c4837b06fa496c0c893bc99070b7c1d5837c9053095c3afc2df07560dea33ac5c7245e20a434f94f68c6b21bc431926e86d7218c437406586d601943af8cff1c5e4e42032c36b0cea01921b5c0650e3e170c1b586350ebe4e421b5cc8300ca170c28485bb0ebe1d1434d8ce106d61dac9c84c838ebe199261dc69d1dd92eae25c8d2b08e52ea63a28baa8ebf1d7c92c46758e3e1a6c2e48a5f0cea524c0158029003e0f6477b475f8ebe0d9a33aceed0ce91d7e032875f0a124a8c94085890fe51ac63ba86b11995223e1108ad68ebf223c3af8ba8926b53846684927963a1e045b4489f9ab61dcc6b4475fa426223c03293010ebe142c71794928ebf223c49a806526021a6c38f87450b921d64776836508ae209c54a835b18761d7c3c0922b113e249a3afc69b19a22ec461882210ebd31766ad8781198930ee44780650d361c7c52f85c90972485ca49853b185b00a400f812a9857012406f80a09843177c2ea8d46926b24d49094bd1a4b60dea5e3c26b24a52ee616f8c1895ab088456a4bab85be4e7a49ac88f175201942e4869b126a185c38f9301276a209c776877b0ef2332c5cb8c0f0cae0884168833d26f524d64478935175333fc7179300926b019438f869b0b923bb449a4b938e2a0dea49ac36514dd0bbe40b888905de2eac31b488f80ca24d4447497b8f022aba49ac5c30d3214242dd871f26021d14774876a911f01945d4888f24262ee44bd85c3172624d45cd4b938b861e045d8893588d21a6c041845726021d9c353893492f70194a24888f12f6019428485c3289223c45dc86171752223c9098457178e32646688b9b011208847ab83dd29aa14ec0fe8a07025607a45c94bc780ca14242e1944911e22ee430b8ba9111e484c22b87811762346c11080891eae0f74a6a853b03fa28fc09581e717272e4c8044bb9911e2a525dbd4f925ad223e5d492130ef629bc9808779276a209c5cb8ccb111e303a5d5c3dd021e14ea5d4c69d00ca170c38f8eec9733360c3588d749727170c28480531707013c29d4b478d321bca3afc75f24592af616f838295730b44a1a43658d320d9255ac4c519fd2ace1108acc952b35bc3c08cda9513173494e4a718ef615846574a6f8ef21dec6644a6d908a226c4d194ef090d0196032925894cf514c6ae4a5f8e8a4fca45ec05308150d961b28675292506be1a38b1480cb01943a687530d3618d40d7488f8442195c168833d1e7906be0d78c429087044c512475fa6a6538a381c75329b63bf42628766835f06bc03287530e9a1a6c31ac7450ed638bc3b38473279a0f642dd83750e3113fe12b8ed8835f019434d869d08ae06bc27f8d090d361d4c45e86350e06210c5e347038d32361c3b98d6c8c6b1a745db44ff80ca1a7434d81af14ea13fc31a875f04420f944d1888d111e217440e870318ba1dcc5624849a236149a3afc0650d32312231ac0650c6a1dcc3ba869b192118d634d8f2489ff019427f87730eea1a745cb44ff80ca1a745ce869d109106be3a9882929b501961b3846b0b8a23c454487670d4e06bc31a806517a22c349da882715f230ec04184570c3219c444c881729c6087c77c406586ce17145448635035e1d9c353846900ca020c22b84ff1946329449a8b9289ff0d9c5448635035e01945a385c50ece1a9c41393b508d21d1404184570ebe1dac670836b0b7613fc52f82d114da030c27789271a6a18645334a6d97522eac30b8a678e5a385a52fc08308ae2e0c6108935a8da249a3afc08308ae1d7ca3689270ef634da493c617044219c47a8922c8ebf1dec5d6463595ce06be54483670b8a4ed44788065010606bc5dc8f5a84ff186449a41af86ce17145448d17104e4ed40328927035e299c52f8ab5151a2af453882210c2a538c40c888b0ebe18d431b865907ba09fc54a41af8b8a1d9c3538d17104e115c5258a6f0c2e19c444c8817111229b452c8221245a4b5c27581ae94db1e045368a5c94df1d9c3538d17104e4ed43a28ab314de))) (q (ReplayFast.packedGroup 6 0x333c5cb8c0f13fe32bc66594f902761aa4874496987120b640ca9253178e171c38e87450eb227ac69a820112d23bde05f85fc93d7171c2de94e929a627aa33ac389032a171c40f86751dee542c38b82e70b7e130ca8a4cf78ae615744fd47038b8e065438185bc8afb15f467b551787120b64a76819126a61d142439516a9db1a64a7654cd8c365332a6ac6a70ba21d9a9dfc107029d1446288940e890f0e2416c93532a32535434c8487288218fc0c893be9733144438c455f88b60f7ca818c3910e215d42af889b1732186c38e87190a225472a6cc38905b2546440f950d03224d4ca6c951b2a3b101c90a8640aa37144438e874529b21c62a8cc123045e0c12a8bc71d1dd21a640de83cf060a1c6430f9214aa2b11cc00f951382620292a88c86f10b25202a83c1950b8e0e24a83550f8ba649ba37fc45b2416169437f87349def06541c4827f0b8e207ca3682df1dee255aa86d46d178e499400e802b080e1902a7fd37f0c7947f630d881f0712255ca7f950d032247f2a86c61b12ae207c94085470b2124963a283891dd2173434c881f124a543436e80bf09d20b1437d550d8d320f3c4ab861f2815542e1d9837ca8a700740139452a9e3045ca7855078e2e3bde28b8bc7003a514a6b6c389242e0654a36881f0e3a1d1438c8ef705ce4dfc55a92ad0c8132961c482df07562f443af8827251232944208553281d0d0e6b683430c7d53fea3682df24ca2f1c320801d0056288c39c8406a9f30ae458951fda71247f41f58518a3fb10541e749258d322d1c56486f484ff09fc4928cec9a6b0e243a281c9271e01f405f92791bb653a422f4c25876649e24b4c50f1ded24962e383890e8a3c92422c4c308e519d60ca85c70cea16f23b8c50f1a1109fe13f92128e6b1744492427f84fe182e62e83658ef21dec65d427f99b609fc1b2930118be2da43c0881f0712379467689370cca305c4b48503090e116c168817d241621c4422873507ba182c61c47358d321e3c3b8872d19c5121e34c94ed1ada0b94173937e86cb121c39a87330ef24c043328c5f19b61dec6768c9106ca116c1a891d2890f4c043328c5f19b63094281877b0ef20e246768c0f1a6a324434c82d10e4a116c3b883dd090d35fe36484e90de5317e1c4871d29f130963bd8779103e32823b8cd6d0c7a05f4309927f24151ca630d86408a3f1a64a26433d8d32191213fd21319b6541c13f877918ba1de440f833d1a66140c3c0877916ee116c28f8c86867b1de449b427faa0e336ca7f881f067a30c468d8d032892356c6bd82d107be1ca413f8d33290109fe68d845b10b6215c422886b090a16848fe85d11afe4ed413f8d748e53346c22d8d830e521dc46bf8699184a1e3ca268053079e3bdc1184c259aea30945cc434380a6317a19ec77b19761dec6488c0f05a20cf41a1877b0cca116c243950987be31fa243c389290230e442d885f02fa211440e946d090e0bb41758085021e087c0e587530c7d541e40f8de5103e2adaa82c50308b615bc28fc3df09a6147c242884510b5071e28185a2814b071c0e580dd0149540e281920aaa0300740158406a9ff0e2438e930129f32f443af8ced29ef0eac16f8745104e4a2436488410bee154c38c54ef98fa0f7c64754eda8da499431f54e18e3a186c38c54db9a3a0f7c6824f198be23c62699cd3327e52b862b883438aea15e4508434195c20d041a14d338ae615dc6814a2b9a6615fc51554d980fe5356310861f223551b638a8621178d514e0988b86a893356c2818d3097b714946984bd797ae2f6c5fa856f17d12f5ea2494ed0af62f5aa24cbd90aea2f9aa1ac34713794fce51f8a150ade28a24edd2a313b627741a089e2a7970d1c5865383868e2da29bdc4c30bf94d7e69a90ea9a4b01fc1bf4a23804e146477b456b985e0dea2afc55f1446283c51494891a51157e2b5935f0abd15ae6928d310ad633d29afc5610aea33e29a9c07f00462f1a951ce0513db27b458e455f9a06157c6a3528f829a0cca40fc3890b964a3c1f78403103e0b640938ba9060a08a488d529d9266446a947c5cb07124a3c40fc5cb0e8a0e24792881f15594a3e16c81270a762ea4182926d8a1648b62869214970f0e2455a481f903e100c1f783890b962e1c9408e2b0a663bdc5d4911a86ff0df41bf8081185d48ae03f808106fd283e2bf85670af6283a90bc0bd040238da88dc389185e00b4884c191178d3bb61c48c8303223bb27abcf570ada160467c4f57942215ac5174eed871205345e84d45817e17da617c2e505ce00b25d4c07f00fa072a10ec6210439207e2e5881f0a1206542df8cdb06cd27ae10081c8903f1d141c485cb1e4a207c6b58cec903f207c26385f6903f3bb44f5881f0e8a0e242e58f25185e14d429d811f19b62e1c2c4929f029e2ea24f6c34706720d144f64c2f9dda27ac40f87450712172c792850d0a0e336c0a78b87253e2ea627987810efa330c60a8c85196a281464b813b0ba6134c8844b8787121d142e58f2519d92ad60e38b87039527ae1c4871d0e8a0b7c1d5837b04d6188498a8ba91ead207e3a283890b963bb47928ab50a12239ca2481950be617c429d85bf1906043c22b8cdb08e600ac1ed8bc7059e27ac17688191026318c44d881f24f230bc676839317163514a66877f2706332a4f5d11b13d60d1460750eb9862) (q (ReplayFast.packedGroup 6 0x8846638a7b0bf2174c032823322e50a1e6638915050d121677084848dff1cbc282927e86871c6c6528f510f022c643c083ff0cea4a7c5c381951622146c1a18b0a87ff19d42e587810efa1c6c1c48745266a04446318967194a185c60a86ff20022ab465a82d10e5e0ffc66185d30a0a22b4432926f14090ffe2e581950a12367c2df83ff1c151bfe5c38915140a05f40ca8cb50c6a330a33ac6750d6235b46b587810ee60e2437f8cc717aa28246558c3917711bfe33a86b11ada1e0438d8ca50dfe304c5018bcf1872330237fc71b194a19d43588d6d1ad61e0437f881f102a21245e089eb2a0a27d461c8c08909330344fe8bc90676212237fcd6d1ad61ac433a871b194a1bfc1c490a10f021cec19b889f18320dd4998489f9a6a2f0a37fc781191e30346568b9513fa2f241f2855d113d19d63588d6d1ad61e043b9871b04fe0e2416c8cab194a19d458c87810e72205458884ff161519d638d848702fa19d464a8cb31982157437f4675a50a2c4428184ff0cea27da358cd6b1aba1ac46b586a98e361aa46ae4d6d8f022c32354cc250d5135ae3be87810e8a0e242e69335163533ae1a68cea9abb30946b64ca988b632a2446c81f111930ce3c588790bc92ece6b58e328ff735743fd8bb297ef0e2401391088ff7185c6198d490ff62fda9e2cca1195e4dec2b189fe8ff7088416885050e5e1feca7153b18a3632ec648929f06854286850876aa7331cbc16887faa6f732ec27f8c90970f172c0938b86a6631c6c1c4848705b243a2612c3890e36143c0ca931105be3c642e39331184935ae168872f114122362e585070b1235ac29b80510796102241dc83b111949fe93f91fe98c3013c63053518b9a4cd267bc34d0e7533ae0938302983333dc27f428785b20e2464d8cb919d62824655845b0a0a174c0938287060621bc1a6886324de3062655cc9b198e33ac5048cab0ae613fa5dbc5891ad63c7c1ee810f176d18de1ee8636945b17542ec8a2ca66b1a6c67051fd8c2e19ca6b6d1fd0e2e14246b653118e8a4c445e351fd8b8e065478091c9a6f616fa6b6c5c7032a0e249328d6d0fee0d34a854e0b88d630ba40ac56f0ae627d23e1c8150f85377e94484cb0ed5367e2e68d8107121d149a98bc724a600740139315018614244c94d818be611a42de4d6d8712514c5e34d418a0a174c9d88d2f86d6151268cc4c30bed13962728d9e9953169c9e28670994f00ac28c4c7f8a4a35c49cc4c3985a20cec9994b0999263204a828cd693d731e44fb8b91181615bc1f1889f822e0cec44f4969994632f42e18127124b06545c343438c2e0b641c48b0d0b96049c1828b87043e05f41a188870c6e0f8458444ff88b60f94a408c3910b605f444d84ff24a514f62e581270a7a0c1402983d108111ac61c481950b8e541c3588f010b7e2f1c2f982e708e6382c55a489f844237e240fc34f239118d628286348dff335c65983e52a224ec2243c745178e494c01384868d530e2416c8745032a53045e392530436496c4f585f30eca194c2af46759816323431ac5d30c6a4ec22afce49084d121e015851926290d0e43588970dfd09fe1c48745103e336c33a86a9068609fc9a882d912d24d4ca8c892502fa06446c08487113e377c63f876f1a36157c6814c7f9a3a157c682489f9aba1dbc44f4925a9da33b2358c01d004e544a1a1c6a90cea336c40f83890e8a4e440888c431dd2171c22c850318ea116c492834302fa482c438889b0d624a1461c46b182220f74a6d878f0d610d0e63f86a902221a641c4946d068531fe4928cdb103e536473849258d52044449284871ea131d664887751a3924963a283890d52044477485c70d32336c8fe892498bf0fec11846a987121aa413f82d90e8a33b479294ed0b8e06f462f83570605218649b87038ef63242354c6750d52207c650877f1a5e336c38e8ca52a2e3d42354cca70e061aa433a8cdb103e0e24a8b82d918c6218463f8c7507be116c940950d0ab605f461c47038e3a329439d8703069d288e02481308e07207c35487390e06288a63fcd190efe3242511c38905b254649a9871d0e8a392488d486199761dfc6ac47038056288a354c71d194a207c0ca85c729721aa4381886098eb31fc3bf8d0090c316446a047038d52171c40f95071ad91aa666d87450e3a0e242e387590e06329433a8f2518c60654a5c94c102a21d94a6686a90efe2d9a33ac81f1952310c4308cdb195219d413f87810ee629d49c88a671936116ca828c890e7229ec63a8117141143a66528f51869e1cea69ac9f718160b449994849981a2f244fe94ef05a2045c4244ce78c7a333e029823097832f04a828bc299971cac28093609953218413f8ca78e761c74652834e992f1d147a84861903e325c6218c9710c21e043b98cdb272204445338c9b2a0a121c6444c978f021df43bc8cdb103e325c6549517194d325e64b88610f021de466d866519da317449b9505090e321a64bc389103e336c16c8861199605f43c0877d0e3a3294a8b8ce7192e28146618c152a0a540c2818c8510de1ce4431950f1969332e3c0877d178e53b40158ced19ce325c6618ca72a0a288c39c8c8490c30e2416c95190f021df466d881f0e3a1d140ca85c712d253b40528759190652e40878703182a329c65a8a050ba21cbc09d93350aba140443046a9858e) (ReplayFast.packedGroup 6 0xbbc44c82df05b20b9c172828704fe0d6c0ca85bf08ae054c76c82592546172c30b82ef11323b740d182eb1032204c445878725ae0f241ee853b0a6a04942cb83530472447c85e80f900b249843e68017006e112c7d645a58aca0b643fb4565850e199416887350cee1c142e5871f050e0e2430b85650ef64c046768b9719761514110886108b6158c283863726224d7c2d245638ef632ec2b18caf0a0a1c922b2c61705a21cd433b87050b961c7c1438389176208846ad930119da151468d845b0aca141c31b931121d616960be85a48acb356c30b8d470ac614142b2481f8c4a528a40bc579148120560ca837c8cef19dc38287018ef62c4a33bc705050e2fd4980828707120b4409383030e3e19dc1ab46378e8a4e7c28385cb0e3e0e249a9875f17a219dc6b9821b0a9a049429a83d12235169631b886f1132169231bc889102e0bc4175810f0e0218dc29d4563a602158c67646b184421ac23fbc28724251cf695189db27ae2f4a39ac19507121c7c28493108b4b1cd42d246778b960e245e88eed0a0e3c7c2a68d728ce7525c37c42d1850e0b4498044ff8d3612a2168c2d104fe29bc168827f050e2a52168c2d10e0a1ccc38286770ce60b4427f8f19050e0e243328ced0ef6484c30b8cbb0442140c39282df17a21d7c4138bf713fe53dc2a681170af23ad49568e228e4b303c9af872515711cce3bd8b968cef19cc16884ff1e321c1433b472da74e136a33bc2d90e420a1c1c4866519da1dec30b8545197621849bd850307ca1ccc63f8633021e221c182886b1c2e4992339c705050e2ada168c4ff1e321c141438d311ab6512416882871af6185c4ca83890cee2fd4944876b0d4e174493c817d0b4621bc4388817113624d441486728cef1c84a60817d19da4a242a286a719522182168c705050e35ec30b8d3109fe3c64a248bb1132a0eac618867717ea088449a82d11032204c3c3888b0e5a268c6768d751a361a6c37f46778e0a0a1c6bd86171a6213fc78c8d5b17620e243908ced0a8a218422d83e50cee05f42d3886f10e22224536467785b251246bd925324ca095c1828677021e226442c8bda8e0b1de438246758d3619d2382c2870f022c7237fc6c5276a1bd44a086f28d631e045cd46a9853e51e2352c0d90dce0a9496145438cae2d8a27fc28709fe150c3328ced156e484c30b86a526be1aa43bd8723172e32bc60782210a022ae2354cd470a021592352c389190606542b1456598624e6449a454389fe0a1c2b2866519da1de43c092130c2e32dc5cd948f0a0208842a18563182e0b443978705103a27b417545438a020e240ca85431906326460b83e505a21cbc9b046758d8a53922b2c2871bc9158e1d5882725121b242fb45438a8a1c2c0ca85c71b020e249a98bf7178e00744c980c289ff0a1c1c4872105b2150c2b2866519da15144308ab70cea1dec6ad8d4709fe158c51f4675999a32bca47937a8acb150c16c8721050e0e246768de50ef21e042a28cc5196e33a464c948f09fd151634d8a5e8a870b641c48287032a499464183570fed14f639782d11159121e22d86fe87ff0b4419d94f0868735c44d1428784fe0a1c5b0871b04fe0a1c6248ca507121d143be878119b24d441a18487184a22341ff448784fe0a1c38d8c49194a1e046088343179a0b443a283890efa33649a88c9319ae32c4243929f1902159429e8cbd08b6174c8ff86ff10de218c2a1453d8f020a1c13f877d19b2121c3a2838926a2172c0ca850906ce16fa243c27f0f020a1c1a18bcd0e3631246528c1119461ac465e8c3914010d0e3a28389050e09fc3be878119b24d441a18c25122a0ffe39c8cbd1612328a1a1c28704fe1e04500871b189232946088cb10ad21cbc09d83430a362e1c4b4817d1a810d0e13f82870e363124652878118222804658813b0e5e15a41c482d90e8a1df466c9351194614043548cbd090e174c0be8814850f09fc143834307fe1514612853d2722116453a8739111e19d42e5873c8ceb31d408893911886101428183e508b64b5c443886b0b42174403283e508b608cc8b6454587fe0d0c143871b04fe0e243a285450b961d64352853d1aba4e4463a84590bf229d422d8065046619d43fdc77516d519d66578cd31566177c8b9454587fe0d0c14383890a7a35749c88c4318ea1164281845b0cea0b7c2a246758c2e29d422c86750eea32bc60785df176519d63fd8cd28a7b0ffc38d90e887ff0ffc48a8c2506860a1c1c48b6505b21ce45ab89c7166a2d04592857709fd0ffe1438b6507fe1dd41438b6b07120b6433a834304fe1d1438d8b87032a05f4143929f0a7a156c4e38849103e2d32424c38905b233ac57d481f8e5e185c09d8b570a0a205459a85d12416116c3b394d710e119d61438b6507120a1c16c83430cea2d049428b5709fe2cd240acd2f0b4519d61a186a887ff0b641a182870712333464883ff184a245465d8ca10a8b4a1427f43ff850e27fc1a18c91199a0b641c48caf07fe2e1c675817d032a303c65d872f0276141490593b110de334c43185df250a15121ffc2870686333416c83890d524f121a1c28706861dfc3a283890b9a4cd45b3434396260a1e38d827f07121d143b987810cea172c3ac83ff0d4a0d0c6ae8cc719364e445ce845b050e2f5411088150e7b1cf419b8bb6902b1dcc3c08b9d17aa)))) (q (q (ReplayFast.packedGroup 6 0x16fc1ed8844974f1d0c2e38ce093ab130c238457f8afe275c2b889d493b32eb45d8857313b115fe2bf8579174d3e2631186529ef7481429a4b9580a62e527aec4911eb919de2f886769eaf12cc25784b723e13bb603f80eb264111e606c84789dcf015ca2d4ee1810201f414988f29dbb08c45d982689db300cc07a81a5019e06246128060807f11f401f493981ce24e2767c4411b513afe07a81cf0311381e21984811c0d3a8e30181d50f5d3a3e081947e823700cc08d4e7b82ce056c8214e338c3a1a2270bc6c10de9382e2e194a49c0b49546f2d1192139367e06880629b3b1e5c0304d81a4ea06b2492c5c7124935ee1c4837c9ae71a0c2394d71819e07c49b18060861b0fdca20430b861a0c2c8664d6b82ae05547d3478785a61e1a295c71f0e3214ac1824d5d8d2e3b9a6a7c3f72711351e328824e9a8300e4a344d3d83b23afa12ec30f04b9335e0aa8cd698231a4460846ab813e1aaa1e4c5c7079134d61c695189a671cfc7924d2f8d06353a065c0cb28b9349634a938a99eb032475141938b8e064a207c6a1081d2ece1c28bb299e3170c8074ceb80b650da674c07b2695339e02c931899b3074c7474c57854e315a251c0cf289d128625187530941335e0e880f2998f10bc01b8060998b1fc43cb805f000e090a65ac077261532ce02292929963189420f4cab8d321bfa654c11924a932961c58758994701442034ca181d64de264ac6c90185324e28181150a424a2c94d4c878dba1bca36cc0bf0db1320603e8083094d31fe03f80830b7d31de0a48ab70ab131d60a4833098c722b46224c4d80fe01f405e867092a30d742ce8950988f0e2403f80811bb6349261cc61f07de18f25c1cb830c8930d605e888a9863059c0aa8f88984b4c0c3c949e5872e2792610c4b909e921c620188709833364432986bf04e1305e1c786990b9a53ca607c05102612ae617192aa90c330844308d5a955b2ab46784733805a06441bf472584e20a6a31bc733157218dc3924a2f845e28ba08ec38d039a072408e8c0e84fb096c13e4c15a07a3e74a168f7a98270fbc285c50b0a75304635f8688981f01fc0164c0580fe02049294bfda34246dc13b9028972b020c5ca4bf58e862fd25fbcbf72336408c13c916097ef2fdc13a827b20392fde80a827722b92fd64568bda8ac702f416241938326158a5edc50f0e31117e22f85bc86c3096c1b04bd9923a1bd25eac91d1115265630e863f173a26525e9c0532562101a5e8c91d05892f3e34c863e978300f46ce4bb9841a09ba5dbc715041e339a5d9c2d906052e8612d8c4c973f009c7674b9d80a618f25cdd3ad03912e561e6802c970f0504006888481e703cc0a04b83880e187c31f496b81be25aa584d49500252bd61ec847084b30aa412c4a2f871a28ba55cc63715c509661ae8258956f131c2104aad98ee0e5461a49eb8c3a1a64346820d13d52a6e235849e94f738e4a0586f894db1dcc5924a5f8baa2d72517d215132628ba432c8ad0e311c8e391886494674f0437d4a2f823a0c0a516c39717f9226644c8af515ed283e34c89eb04dd28365078f5693eb4f2c57349f3820e1c624f6d1b722d209d48d049eb84d21a324edc63f0e2a187c31083051347047401649958c3a1a349e4863e93270b6c16e802c90e30e341f78870915b0b84456496b923a1bda4b4c04d1535259e18e87188adf2e845d8856f175924d62a48718923b02fc36e46778a1e19da456c2e30059227e25e84f49117222c37d489987360e74580488d911a28342bf8cf4911b15e42b88a10911713d425f86f49113016ca2a4871824e2162432cc47073a305a430c5d91a7915f669993f30afa34c242cd385060a0b6c01645658aca2bb2424c127060d20a622692808fef027c9ac47d18e2e0cb239ec39513e5177e5168a350bbe28ba39aca370ba628ca399cb1d27ae273a392d3d7136d1c8e1cd839718091c1607f81010e311ac6171832c8d57173473d46778b8e16e2338c201038518de1a494348b4b0d144e34565a7062c4a164c2090591158e28b85ba86831cf47028340890f215426e43c9832a16fa1a9c3cb08450bbe30b867085d7198c32f8b2a85cb140c2808cac85a340e413d917684ff312c42640f9817e17fa00bc01704fe1c141438a6f1add005e143866501f2159417382e5059e1c5c16885cb0792005c2ad85370a6a043c09283dd05d60bbc48e89d7005a16041f48b9e85d70b442b287170b96005c2ad8537024a14d41e480f905b20b944f0929d0b020fa45ec4017850e4c041e4877b0b4a005c168861701f2159416f82d90e160b3c143935f19da2e5c65d854504422184175856308b6206492c888b06a64e4c8e885870d55005e1e482d101f2159416f8f190e46169400b873287930a1c98080f9050e0f246ad856505b22fd45d8822105a2172c16f82e50e161c5c13f90eb126a33b440c85451116346c92c835325ae116c8b283dd170608e21e4c28701f2159416c8bf517620b7c61882d11e32351c397801681f303e4143866485df08844b592d684b303d43e840f98ef20b4407c856505be1c2c1678717050e169495186b10b960bac40c888b25ae0f7429a85870f0233b4643854507c224da07cc2d10c2e159416f870b059e0a1c2d2878119da32dc5cd8c170a8a1cbc49b8017090e317200bc5650e2e172c16786170442) (q (ReplayFast.packedGroup 6 0x4c40e188d311ca0ce4176881b0f02217446b8977299225fa19cc78112650a1e20a871b017a01f40128021003201fc3a28f350d1e166c46882870c964a042c68519040204c44ab871903860b3c463833911ca1dd43c088d50d8a265a463c92f12662374463892d1246174c93d48e59252258446794f112bd23563bf8781131d1a3e34788d19e6a24647b48f508d1f3cd420a80c1017a020c03e80210032008c03f8273050e192c94084470b1a3b2410081310942070c469868f288208e44778b9112e6257446888e51256088499c468f80fa01fc79a92810b1a00640108131038609cc05e8083004a02041658f671f56494c1bf871707661d942e0893112c623ac46a898505724d22143c2731e6a02f4347828703fe24fc16594f91ecf09cc20a80c100420064011875525024a7c2258ec902660534469938904723d9ca77904720e709e413b9072a9f30204011807f1f5653e4929493f9e6a1054060808300fa008400c802325024a7c2238ec90256234c5a38e57094208e47d5893f172223baa7cc71529f148463519210a9f30934329468f8106020434754f7806219ac94588950f3540ee02e903b02ae059c84d54f3919e24a405e8021003201fc09581f911c6044c81dd03b20a524ee1cb839b12752096823835d1049411e040900320c253cc820482580fa2094833904729e7056c46051bb80fa02048dd8298a693079c0899062a0ab4d2482a5117a012445c0d4905ea673079c089905ea37701f400c808100461a8411b8292a34f02f40fc490f8182239c2c485f68bab02f416688ff122623ec47985d5121d25b679a807d00320204011829312da08da3c2c78504f93eae16f8c049c6f0e3c71b4f69810201fc16f838092db01f404086a112d93d9e03e8081131b3d9c4c68f6504ea3da24c6c27704f23eaa4c1c6990de917561cb80810572469c8dd898d0baa260a83ac69d12db0e1c14c493f80320084095814b00fa01fc49f896d11ca2344495813b267123be03e807f0386020c83a908b0c6223bc7ed4b9180fa4b3c5c854ef80fa02047e88fcd04ea3f4aa76cfcd0c623f625c8c08300fa12840408b9086730ce449e833b119d0ce619c834511912e4683b907d1fba2e4484654e9810201fca71c3ab15793ec60d381f29f5314cc2054f35810201fc1c28f349ecf3d9c7d4827b1f61536628785c09df31a7c77c54d789d61d5c3aa83f3095219149a38ba2a99b1ce421354a58d3e18f2a51c69d19c1523e30e802904ca0b9c6ae8db5070213140cb8470a8f302040418db4a8db0a6ca2ec0df01454ede2f88766995f1de46574b85a76e20ba2cac71b0e3e1652122c2050489223e4478b6082e351740b7816b02e21c6c39083591d022e146d8545da8ba1c6c4e7546986b23c4aa2ed45d0e3e1de4512545d8ae227fa27bc49101c212e427b545b892a1032760c49b1d8151562ab8cd2a8a7110479940f383ba03ca676c71b19d935be0698cc69a0f08345ca4bd78bea38ba2b7c7210e361c7c5eb871d0ade088469b8d071add2a1e38e871f150d2a8626486f294d32a8408b8a689aeb1e046ba544fa7621bca2bccb3f0af22d4a572cae50232294239acc7f0bed177e2ef873514812b7e06c8adea89315642c3940aa87b1a443609435a86a1bcaa1bc699168e50d69b086f4a85f0de473c8c96a85b025414e54038e3e0e3c72753f38a961fca1ecc3d90b62524a9ebd31504d54d9e3539366a797012405449ff8ef627fa9e2c6a10c7d318e631802ca763132c6fd53ad88da518a9ccc6cb0ca54e4e2878af4a23f0344375911ea723181c0fa538b80ae034414f878aa7070e2492982f705ce04c29bdc7530eaa07228b4d16927f54d9638f87430b861d629b0c9410ecd4d7e3a9875705313dee2e58f7aa6b3012c7a3535396120f34009453580a214d293ed26b0a0249f299dc505267530463118c10a6a31e04270534b8d3e1912998c49100923d1a990c0fd020216ea98cc5cb0a754c4635f8e94a617020465052d7855a091a958c20325471a0c135529d806e0f1c240943d25152e4613c848117214a2e063806296db12ec212463387c218ca48fc01f00d9196e0148d948cab196c5b88b7b0caa2dd232fcb7115e6088456e465b8cbe2dbc32d8b6c8cbf195c32f8b7291df23bc48f827920053ece9b280c29f1f00d40304f8b8fc620320aed28b1f16057c0ae8fb29f174a2c7c581771f1d4a2e0ba817302b643ba93fd2a1049d49e6018808aa4cb03dc0a052618e0a04aa905c0f7031147c698a8268a343130c2da94069cd30ddc73451738986501a8b6c15b209d45a6a0182baa2cb0a8c9775161888252827bcc03100c13bf625c8efc9cf7006c8b0416982d24592618ce7b18623de281dd03b02b63dca8b2c1e3207a50bc60a4adf854a2b7a8b0c02908110a5e7eb8fc71f923f3c14b8fd0a2bb05540ae8fd4a23f0a7c1604e6581ce399288dc045046e08c488cc6a10c79358e06b8d62a213084c12650eb81ca0b32874c10302994336021813099a713041e9842695231924a0887f5112a199a4d9c9b319a628240f48a90936726cc55881e7148126ce0f781eb136542765d685bf0b761904814c3cd108938ce3498e32a02b12dc35e500f8eaa1bea7d6c46d1d953e9e068943300c53e7625684dc9763092c1184ba5870a0c125c8cb910f022e925d6c7130b76) (ReplayFast.packedGroup 6 0x253445581a303563824197c05102650a1604e871d0e3e0a44755804d050a0f34a2d4285813a0a447558e75129a06fc38f87210dbe3ab4142806100660cba142c4ad0f36215445994ab1d6e534475a409d92761b7c1ee803712861a241488eb1085e253403087950f36213c04e894f1d590276148894d00c21e4405d8eb1050a3a7c0df871f0e421b7c42a88b31d6e252c911847b267e027426e813328fe12c47048e591d761eaca5d835d1d4d252e2cd85b5129639624a6c71b0e4225324a5c1cf0e3e1c8476c8a231c111a2649d8943006e0f740df874f0ea21c7c390869d0dbe12a44a58def1bae10bc1408949120201843cd8855116637d434484cb129e37ac238859b0b6a373c0e481cf1db2477c6e3494f88fa3e72344c7071bfa1a24258884509ba11f46f5494b837e09cc46880370e361c844a58eb11cda1e843ca8061129b05cc6c4494b806e1c7c390894900c222ac3c981a303564d348ef8e6d1c3d252638f872102ce4ab449549438e361c8449fc3590c6e3a0249ec447290924ee25d891892632dd43bd8b16925b0abca5749198e3a1d4439082c30d3a52c475c860580fa0ce414d438197fe1e82197cc0f1c1106fe38d872106b21c8438d8637125a246400d8021058652c419780d3019e031c7868e811bc6139c0df80a2865f0084a5884ab125a03ec71e80fd1cc6075c03b89190e421c74a638ea501e2009c3a7870b0ea21c7c16182011d02056c197812f03920a141c08edb1bb60eb436483091e2a0aac673432f9c7a1c2c1978f07049a3b0c1028604925b008416180c312321c8438d863706b224ac38e94c71d4a24b4787893112671c8438d863706b22344789893302ce4d5474049338e3a27244df8631089a3c22498c69d154124be38d872106a20d04787492d82e224ae38d872106b218dc70a4929936e270c08c899a9247034c21c84e12852018248cc01b05862422489c71b0e420d441a08db0921301a448148f395ca2c8a468c8f311a201cc161869d0bc21bca479c8d100e62512468c8f311a210a47998f49150e00644a248f38e361c841ac88f3086a1c6c39086371e2523ce47989038e361c841ac86371b612406015801f20b123e6063905691e710a4161807091a310a4479842d085e23446e148f3885223cc02088f51e6610ec6db48f5809a2a1a479c69d099a1bcc214874f0e3a1d4438f82c311ea101447984a50536131475c48f588523ccc21d80711b6d23ce3a7871d0e3e101402984a5079a102a477c71f0e4204bc0fc83590c6e3a040b38e1491db1afc7c4430b866e0c2c87b416982d24a042a5859091d727944f348e9976e08ca472c8e511d207bc0f48a4e91d32c4c0f38a568ff71fec3c08773163d23964e389bd03d6266a471c5fb023a030a470c2fb069d237e08481988ff71fec58948dd873628b246acae315662c520b4c8d7118e12f446a928082b340f460a81691eea05647c348d994da32243c08d04830f056c0678031034e061c9ee808a830f03dc3d0879d0f464c7c05d87e3122e50c40c348d78d221bcc35f921d250123562c485fc91a3039403848cf9e7e1012463cde728792096093838d0b962ea23ddc083010236ba369c98712f9175634f85d480e701cc347c77b12c917562e483fd1901117e03e80811bb10ce600c8023046d01ce039932a85db1a6c37942878d36539208ec7430182020c03f845e80e7030401280210032008c03994cd281901ce39d8287017a01cc00c80c1004a107c100807d004601fc0e1802125021624098811d0b9a358467b894d071a020c2a3854b0b824dec6ea871b01024e0c17b82ff075a1c6414d876b0ba901ce0608025050e107c800807319ee4a040398f35075a0064010812d050e02f40ff80c1004a107c2a5876b067101ce39d8019004204b446986d3050e02f403681ff0182009420f808300fa01cc03f834f06120bb416682c525023da42a785470a964ed42e083b11d7a1eec41280cf0d1e3f1c7ed8fe11fae1ed40ad84b30552339a412c08300fe419c837905312a241aa347c3b1017a07fc03f89b30d1e416ca79903b072e232a347c8250d1d1eee041807d00fe3dfc7b98f751ec63dc47c18f7d096603240d3805901ee3912176c3370032008409688d30da60a1c05e806d0f760304012841f010601f4040802300fe231c118823726be4cbc940854729c20b3c17648c780fa020414988f320e653ba369c0bd03fe020480190611182238c0f788ec85db23d448488c512024ccc4814287882a1c6c06080bd00fa00940408023050e0bb494084470b1a3b2446387530e921d5c6ea873b069a0eb412686d3189a171c91c82ff05ee17dc850829b0e321756162864b0df61752369c3ad004202f41008019025a233c369893d0f02250a369c08300fa1284010814d1fce4034369894f11964db44a548cf875a00840a680bd0402230447188e911c223b446f81ef072a04ec85548c7882a0a1c176873b25020064010858d017a080403e8023004a0474096814d069a0eb412688d911f6403447c435f869a253405e82c5292e0e2c6704339875a01f403f88ff11b2244c49d900485db4a7c143841527d20ce405e820100320084098807d00fe070c46982ed12aa0b4c49988dd03d6400c1af90528d1f069c470433992522584467895f28422522176c0bd040201f403f80190042))) (q (ReplayFast.packedGroup 6 0xa8402d8203001e001c1048fd104d609c41398377057a3f24405879500c63d8c3528fe1096e076c4af46a5898e24e475c8fdd01c612c435281cf1f951dbe371864905421ad43ad876f048e0c241d9476f8fea22543b7866892c31b8c32482a112be01e403b800f1fa23f24639824306ee09cc3fa92d9106619b435b495f8542016c45f939528324b0c101820910f63f341398fd10d6e20c490382690cda0dcc5e3492d8c920a5c4964955816e3f744af896112aa3f5a4b0c1e103b23f842da8fc892bf0f4c26086e32446524c23d866d09ba36e44aec87b10a525567ee83d30dc6192405b8073054237246e389551f92075c0ed8fc71fc2155c2d885a919a605340a8801b0612219412386230fea2eb442a847b08f1255632486a7016e16d42db8fe103be3f1c081895525ea3f449a187f510aa20cc27085dd0d752556780949c8f6f03bc91d42978006003c71f425d8c8e131c3288fcf1fc60a840398ea901863f740718f6308760fc47ed829704b90fc603d84ad295d0a5e7f18fdd01c63d8c21d86511f9e191c6e48dc707e23f5c3db8fc7052e0c4c7ec92d70fd63a6a3dbc411082a01cc325864712960c2496b93050f22018c017814d020e21921f8c415098e380212ec4c71fc601cc06180e31ec619447e782a11b92371c9f987f30aae15447e389492592397412e92e31fae4aec7ea4297879619443258fc71b92371c1f8884527ca19b434187b7052d0fc63288fcf1fc601cc9d88fd30542192c6e48dc708f6122c7ee80d90dd61edc7eb81dd07e11ede3b283b307620b7c38c85b1254d0fc604186511f9e53442618dc91b8e3f5c3db8fc927ca0fc44a480c301c63d8a3dbcfd70ca23f3ca6883cd1b92371c0be87b70aae0fc44a588450d7e1a0c7e88abd06ba314a3dbc9491ec6011c07187b687e336a432583cd01060fd41f884151296219408385b10a31252e0a993e1020a39724a4cfc72592293249dc75b0bf924be8848fd0911b01cc37086e31fba25147e945819e3a0d8a2bec38f012a07322bdc69b271d0d2e2be888d15c20d262c0857b14490d061a0834b06920d1464c434b97860d2c5f049198a0e5122489ca3f0f02281a484c77913fd24065378a9491e7151c38c48ef8aa24a82404c0d910111cf6475873d141123ae47589ee82cb05947d2914102c242ca0b2c16502c605e485447238e462ab2468ceb11d56120c6eb46c7819e4d722bfc57f04f209d47f8457f9fd609dc85d43478afe27621a0ca1f13be0d1c4fb4285a59e42320dfc1bf211e12047ee41bf890611f47ed415581a64f644a7409d82b60512043c09d12061c6c390835902aa021c3a7871d0e3e1c8434e83811d0238545be8ea5037e3c3c3e58e6508ea252c4a48f131e1a12a431884831a22286c08b8bde837f05541c081711c2905560df8900810f02740df871f0e42021c1848913219a0274043830912261c8438d834106a2078c3a787511c2a1b1c0e6815511a2112447941558e421c6c043830906820d4470a82730d8e378c04e8913037e1a747868155050a38f20aaccf50f461f8c3d0931f03561c6c38f81d102aa335c6b1853f125e112c2c746c7810e0c2404e88ee810f021c49d809d05861a74484801d049e1bcc363891892a313246a386510056109a043c09d1206021c0df82c30d3a4c94142c2850e361c841ac8637125605c4787428583c61d3c3a8871b0e424f5414286371cca11d4966892b12923c446f18f0d039a12a40d584830c0e2a62480c71f0e424332043c9010e361c841ac80869267007c2104087813a06fc385871b0e3e1c8413983310682244c6f18e3d010e433470a4901813a1c2c142833111df11d448942858e421c6c1ac409d8e361c841ac82c304020a1404e81bf0e361c7c39086df07023a040678a231256059c0b88f0f0b3224cc2148f0d1f1e23bc3cd931310aa24044598f1092031c6c38f859327aa14fc66b8e3c91df033c01a879111de3c3c0ba84391f1d23be4258791019e1c6c38f85930b3210a403088b302b63c442a68e3c87031c6c3908636850b252c4688381058609cc45581a30e361c7c39083590c6e04bc142892a8703240406988d1013a00d41618273129623bc1c0808a91df1c6c0d188ee9203234404e80350e361c7c390827312020d6431b894b1e1a031c9458793269a022c0d1812f125624cc0b78f0e9203234438d871f0e420b0c13983590c6e252c45581a3120204bc49549019bc622ac0d18285835607ec740409d91a20a1404e894a881b014c206409d813a0a144a1828112021c743908339058609cc36f895512a2120c4a4c71b0e4225224a8c0d312a12556069871d0e3e014c206847b12a320bc3d3885525be13724a6c0c72659027604e871b0e420d6431b93551e19252e38d872106b218dc6f1494986b218dc78449438e361c841ac86371d490a16142809d0d3a133437984c91da124fe024813291e71c7c39088f28d1321346258462850b0a44758807d1289027604e80cf018e39d49d28dd2813b234404e893b037e1c7438f8273050a3ac47968e8d274a0a0402989491bde2404a21932c850b02740df871f0e4209cc1428689127e3a1c6f489491156068c0d591df1c3524fe38d8721127e014c14081bf12921c7438f8901081a11ec4a1884f0f2a4ff24a1c6df09ba12ac48c46898e3e1c8473a8eab1bae) (q (ReplayFast.packedGroup 6 0x2b847e9423b956e191c263841f0a7e155c7e381d11db63f5c069898f196a3f4411d8fc886ab3af47ee87371f96131c20f85571f8e07442a8854b0a7e2adc3238dc91b8e02e42588fe51cba3b6c7eb87651b660c2418783b51faa0b6494083549db70c4c97292d69d7b131c75dc0e71d6f37a47f14eb188763f8a756c15f1fbd034e06980d71cc53aae106828104d53a9e97093fc925b0abc4964ea58c461a0c3294de184e2524c1ad8de09d3f10d47ec8651243d39d606a80d11cc73f2c39b8f62876f3f5c1918fd5076e26f272cd24f0f2e4ff471fc43d1fc5386e58287811601385601a8fcc9bfb180c4e34df5838623926f7c4b7096212d47f08fdd1fb6111c9f94deb9ec63f5c1dc82a3019e4ae47e6916904ea48247e843a7a21201e47e8439f819e0ee41cf83a69bd301cc06145dd855e12ac26384bb09821aec7f08fdd1fb610ec06983f10bba13826f1c0d31dcd376e3288dd98992109a6e9c2ab1fca0a7c7e9865104292b2e15182b115952d5614f82ab15973f4c7f28a9181da4de23e5c0e5049e01a47e38fe3008a011ca7687290f961cdc072807108963f747e58fdf0c1a057c51c47cb81ca4dc23c4c6e11fc500fe01f8fe28e6f1cdc9d18fd28e6f0acc3e5878915960c8c7ea87891fc6038c6ec923100e23f7c00e84490e6e48a46a38fdd0df23f943708b7a8f973f8c07187cb1fc201cc26380c28f97374c3e549598892247c90c47cb9fca1e243e58fd70ec617447e38dd91fbe15043c487cb01c61d84127876d12b22d523c4cfcf1fc6038c6e98fe50f123f4c5be807100d23f34214804729da2a4437084491fb91e267f186e301c601c43c48429088a3f34a768a909ba73f8c0718cf31fa6374c7e880710f1211142248fcd29da0a4c7ee827513ce1bac322869915b53766071844b00e133ce7f1807309922b823e5cfe319e61f2c7ea4cf3863e506c91847cb81c601cc06184bb1fba13247f286e109823f6c2638fe1095637647e986f901b2376c7ef87cb08963f6425092cf085a33ca6edc737086e1804270884f112219ac7358647256e53b42228d009bb3038c03980c3099212eca4b86f321d536ce6d981449baf39242104dd38992038c75c4dcf8bfa3f826e1c35d031d36e60ee8059062636dc99b935b26d600441244db7801a003c7c6487f8dce21fa6c4c1d103a634467e3832b1fad252e08289f2916f03947b1803501da3f740628dc91b8e02e425684af09623f6c7f08fe507a6155c6728cd30852252c32883091f9e090410bc7eb00c508560728f6301d23f2c0768fdd018a22dc7e782151a0a093a10ac0c501ca3d8c0768fdd01d23f2c45b8fcf049e03140728f6301da3f740748fcb116e3f3c10a82170056056c0e88057017e37246e38421084e23cc214853f11de3f7c7c78fe10c1a1e443ca931310e62a540a285eb1fae0c243ad83b29a0b37246e384ad095e3f6c7f088ef19a522de03c815b03a20a9c71688b728960c2425784b11fae3f845c58fe499f7056c677c14b1f8d2c0e14f827516064eba326cdc91b8e042438c80270c9a093a64cd31324120c24195831f1f8e3f540b0814498e710f4068879110964ff40ba8fcb257e12bc30089d8939f3f7c7ea922902f21cdc4e741779fc61bac15980c5099a10a40f180ef1722112c7e38fdf0c1a31cc7ea8177138d31ce1909499221205447e48fcf00ee073c02d82a1182a314e2ab8fe0982b12bca154bff885203147ee92bf01ce111c7e58f631fbe2f860ba93fc97bf0ddc9fb83ad1b92371c5ef423b86ee4fdc2638eb9018a37246e3823b1fa603949788f631f9a056c5f08fcf1b3238b25f0d10917bf4c6c1928ba98c9e1c625c8c0e31f96039c7ee844b1fbe057c30689c684770ddc9fb84c71d7237246e3823b1fb616d467792ab0d0a4a1a11dcb9106ee4fdc2638eb9018a01646e48dc700f612b43d981a104763f7ca68854b1fb24b3c20f83c708c600ac3368270847701641bb808102be08ec0d192f519f6483400d80290c4621925c8c0591eb62adc90e8fdb00523f7c97a815f034608ea5c3c6491fc52c8e008824295cb213c425931f170d2b8607280c295b30c2418f832b1f8e457448b43a38eb60c241ad83ab1fae0edc1d14ab386b62ab60d181989543074c1518884952b01e4154933684bb02bc05b84ad095e12c47ed8fe11fca020c66993b104ba3f4a543c2a1054e3f4ca308fd094df12fc7004a6d815e02dc95f80e9095a12bc2588fd31fb63f847f2825d19a529361e8923e945b37246e393fb00be3f34017820b006e00b41e88fd894373f541918fc694131bac7f149ff86563f3a4fbc3bf03ed27be2588fe48ec3082c7e689e50ec1279e7e88fcd1fa60a4c13a8ad893cb371c6e4801d0056085c10a89e50426087c07180e701ca3f4c14982131fa209d47ef8fdd1f96183456b49e5889623cc20f80bf00d9277e069806293b3036437584e0936709d415e499ba5723f32400c4290fe5097e155825f10021ada4cbc4c307b11b3e1b9875b017e20c414094b7059619b436786df0d6a3f924c7c07928a1261e7e8920d1f91261608192f492ff122c77e497d81aa07544b04977a47625ce0398fe2912b22547e893430fea20cc35b866d0cde3f6c4b2c5b524b122562638dc91b8e3ae41bb80e327ee3f2c0e88fc7259639fc2d5857d23e11a96371864900e6) (ReplayFast.packedGroup 6 0x3f6c71c84e524451e260818fc900ee00240ec80ad1f9e016c327939510f64b543c48fe1170e1d8c1c980ad1f9e04140818009004e405433682b11fa24f8c18481508f1300a470e464f820a040c25b84b51fc23f6c92f8cd2890f191c7f281031f9207641c980ad1f9e016c08381050012009c6e48dc70e32188c1588fd104120d7424382610cde3f6c4c7864d820a040c0148021095612dc25884731fc23f74272925f1b29121e03b800901e21ff49a287cf278e063c25a859b24b23f6a158c271282a09aa056c105020e37246e38719004e193c12740098fa600246e48dc70c9a3f6c1558fe5056202b47eb42ab8052009c94886510cfe0b8c56c40ad8012009c1268021054a3f4c4a28fdd0c9a3f6c2608dfb0fa60aac7e886851d7a002405c80b5015a03c40148dc91b8e0c24171832b063e311438c8fc702b2107c28b813f0852488c3e0878908f6121a326c7d30012009c22b8acb05c62d547eb832b0f7219347f282ab1fa209a434b8e95049d193601486511bb2144c326810c96ab0b8c3e98009005237246e382b105523f947e886510d022b666228dd88f730d6c5658309001202d4078832b063e3f1c56c8f630e6e3f2c8ae813f0f724c0c5aa84c9098e3f947f082ab27e23f441bb8fc896ab0024014802101863af45c88fe50ca2108256ccacb00120c7c7ea832b1f8e0b8c18480b501e200a40108161027e493c3cb8ad91fba2d5425d8fd101860ddc5ff810d0a26107a56cc0b5159600241958fc7061203c418f8fd502c204fc92787971766115c0138ad91b23351c7f24ad98fa6006c01386a70556262c7e8826515b608e470a4acb8012245e013824c8fa70024013824d00121f4c7f282ab1fa236441588fd706ee3f240148021003630bc1ad80f106120cac18f83ab1f8e04347ea8517254e49647f08fdb27e21f3498f891715b2058473147d38012009c6a34369a82a496c1c14009815a03c4014801b0042009c7e782af055a0a841538fe51fae3f4c7e88acb1bf6030c5708fcb1ec63a7c1ad8c2f06ee0da47e4800904d652dca588fcd24661b5c7f087d3020e145c7e3949302b63f6c9fd8c2527e11f4e6e48dc71cb900267e782a71fa20ab47eb8e9f0052008400d8acb055e3f940138dc91b8e1a040048fe118b23802004cfcf054e3f441578fe50d063f6c33682ad1fae3a7c1bb8fc906b60a847e9802115962b847b18dfb1f962a1c7ee80b9016a03c401486070b3a4fc43e687d30f2a068443e846708ca179400492cf0a7e3b246728fdf08523aea74fcfcf055a3f5c1538fd1055e3f9401480271b92371c1388681075a0ec41718c450d963762565cfcf055e13247f24a87855e3f9425f8a8690eb1a0438c4801898a19fc98446db80ae12bc2e880d31fbe4b240bc817510023f547e58fc906424b4403b8151005203c429f820101d20ecc1d68fd30eb60d6c97b887510f24c0c3c5938b27e20a947e88fdb293e3f922f1cf63087218047f180d327fa130425780d30f221e6c439885509c2136c36f86e108f63f9491186db0b361d6c2f1480182f252647ea4689896213347ed81bf101a19bc1e386888bbb192415782430fea215441985dc8c4f009c67784b101a6189c32386a7005637246e3805915963a7c7e7821327ea3f447f1807905561b849ca888510f6212c35b866d0cde3f6c260925708e6143c23d880109b93a7e56580d30406008c1578e9f00f201ec7e88fdb041a13047e68ae101863d8c0748fcb0486056c982879127f53a7e15780590962034c1019337272a4dac3ff887b04920c4c7eb83ad07660d6c3ad86bb0dbe0b1c1398263275e3f42565c02303be07447f08fcb098e37ea4ffc05900b627fc7e343a3896212d47ee8f291fb50e7e3ad8fcb03a20c2406280bd1fa601740ad80ef07463f5418f8fd715960e7a1d1c15b03a20c241df932704da0e8c556813f249e1e5c9fe8e9f1fc52ab60ad81d101e200143da8aad0f59279e0ee805901a6056c4f38adb0f221e54989809d027e14fc006889112a23f9256dc0d313e73ac403049e783ba01640698003000a00d409f8fcd263e4adc3288fe5112312c4158933690730b8c4f947b7885218343db8fe1095e20264ec8fe28f6f0f4c214860d0ab6034c2668dc91b8e3f8c22a86eb13b2138c258847b1fca0d9c9e692230f6e19b434186791be216c47e68fd1008a20246ec8e5d2492264c88d4809808a1bac6e48dc717ea32cc924871925220b7411c8fcf04e60824404480d81a613347ed81bf095a136a3dbcfe300e61edc7f186eb00e6087c21482b3088a3f64a76880d1fae48ec0bb89e71fa20a4c19e827515b52036375860d01a613341dc88b11016203440888910fc621543338fbf09c6191c7e39455037d1ede0f184cd05661eda3f8c97315c100fe15080d503a2081412187ed0fe24b5441c8879007e3f8425793ef0c0e263c03d8fd11fb61a0c3f992590a7e166c2f2403f8992152c9f994d1083e3f6c7ec83c5007d3aee0678a0b82ea018248fc0e700e108ee7f1823b07a60f2c7ec891f1fba12840df842d1415247e11d80e7123d08ee26387371f962adc20f853f0a96155c7ef8fc704763f3c3288fe51fc601cc75e83551d763f721aac4b106a93af61528db286ab074402c80d30c1a1b8421b8ae509c108ee7f183551d7a3f7426387371f9601cc11d82a11b67)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x922352c7370476057c7e5461380520a5c20f85ed1fc2152c7ef80ad0286493c96484390f2e184a2f6c0d300520a5c2108647083e144c29f80ad1f8e00240788dc91b8e077c257935b00ee36dc7e48fcf02122ea214bc0ad08520a5c92787970d4a3d8c2f68fcf0b3e3f4c30992c908861ade1d28fd88c2739d49fe43d9888e11049648fe327da3f62155c0ad004e37246e384b1095e3f947f0929105560b8c4b283d90219167e013859f0c2517b63528f63052e493c3cb87bf25aa10a4004864f0bda3f4c05786128d4b0a5c3e088550852008439b8449088a112c7e58fdd1fb23f7c306880d0f6e3f4c3098cf313dd17b621480090bda018a327cd9f0bdb001c1204297815a3f1c14b80b703be07440eb8fe11f963f2439b810902163d8c2f68fcf0286193c95f8eb6828702b47e380f10a7e152c96481428c9f184c7e98009005237246e384270c8e39741238fe50fea1b9c419893b0d750a5e3278fd7085202b47e3800901e200a40108147027e14fc32684271ec6191c964815b02c23b242238fcb1faa3f647ee8fe31bf600dc069825d1fa60a5c3758fcf1dce194418f86f9128d193e21480ad1f8e0024078802903ba4f6c09f853f084e191c3268f632592056c76484471f963f647ee8fe304ba00dc0698613052e3f4c7e786eb0ca23b9c37c890c852f0a5c45d464d8e6e112c7568fca8c2702b47e3800901e20084061894515c203140748fdd1ec63f2c0ad81d1027e339c92780030f2e27ca2f6c0ad1f8e009c6e48dc703be075c7f08fc91d5e04245d4824e8b3f0e8c6c8448781d23f2c0ad92e288cf131c2608fe10b3a3f6a232cf63074b3a6c7f1431586260902188c43d1fbd0b264968fe2836710a4a5741a192c23f8a056c1031f9200a401080ad1f9e068406180c505923f941888fdb062a3f2c0758dfb1fa606cc0ed8fe10aae107c21489551fc506ce01081a101860c547e592bf05923f946fd8fd30dce12c406281b31fae02b47e781031f9201dc1d2895e862b0c447ed82c91fca02b418a84b70962193c3268fe11fba188c2ab9399299d0c560818fc9039e0e941888fdb05923f9401081a1018603140568fcf00b601dc00480f10052009c3c593950f9e21ec18a898f0d7a3f443368de0874b0b247f280ad170e3f3a18ac1031f92073c0568fcf05923f943ad8b87015a3f3c02d81031f9201dc00480210342030c062939510f61e2c3e783111fb60b247f281b31fae03c401488bb06120ed41ad818f0b36524c33686b7111a3f8a188c3110eb60b247f284b50042068406180c503663f5c0568fcf00b6040c7e48107020a00240148dc91b8e0c54213841f0c8e10a438c86231fc6223467486bb039e228c7e5936b1bf6090c3528fd2862b0c443ad82c91fca12d401081a1018603140568fcf00b6040c7e48077020a002429f925f1fc2076c2ce878b10f217b2188c2c91fca12d401081a1018603140d98fd7015a3f3c02d81031f9201dc082800901e20c440a4925f076a3f841ad81db25f24fc2188c2c91fca12d401081a1018603140d98fd7015a3f3c0818fc9001203c401484270c8e0c546e742c983663f5c0838105005237246e38311074a1c641d9814905910f1e0838e5c874b0c440d08107020a37246e38e5d0db90c5602d807703b622ec3c583090f9e0ed41ad93f0862300840d080c3018a06cc7eb80ad1f9e016c0818fc900ee041c082800901e200a40138dc91b8e1d6c3b287191fc2076c1588fdb096616743c593950f9e21e496a93f10bda0d6c29f82c904e23f446cc87e68593188c6ec42b18cfe2b2a0d0c0ad1f9e0b241588fd103663f5c0818fc9020e131c26084c91fc217047ed8fe503b6167433781a116b50b2606987888563040c7e482b103b60b22158c4c102063f2403b8009095602b47e7805b0f161f3c26481b31fae03c40138fdb034209c41ad93f1059106867ed84ab00ee002402d87b303424cdc3ca866d13160ac42ce82c9898e3f82158c4ab0052006c2338465078e11ec7ec84c7097610247f08fdd085211142218f630db64ff20d9c4870992121c08381051b92371c72e87d30f9e121c3dc81031f9207641c980ad1f9e041c08280f10052009c400887503663f6c45782b1248a3f442cd8dc2836700a424387b902063f2400481d9015a3f3c02d8105020e20043e993df0f9e0e4c07880271b92371c16482b10dba3f443ad835d1c8a34f438c818f074a0c5418886130b3e22843eb83bd03650b2602d8dc91b8e19b438c8681059121d624387b902063f240568fcf0052041408388010fa61f3c1c980f1004e37246e38fe115b23f6c9f8835d1fa221d41584ad99f9222bc565d49308e617142dd48af80b619b434182c985923f42400cdc91b8e1ff47f084b31fb6376440087188ffb155c6ec47d3890e1ee40818fc903b202b47e7805b00ee041c0828009005200846e48dc70f2e1e2c25580c30ffa3f843e984ad1fb6155c72e8cd28fa700a40828107090e1e5c0818fc903b201dc00480ad1f9e016c3dc878b004212ac0618dc91b8e1f4a3fecdc91b8e12bc3e9ce5d17fe502a3dcc021018a034c06184bf1fb9121e0108487018a034c061878989763f72243cfe502063f240ec80ad1f9e016c03b8009090e193c3c588790f1214fc0818fc903b200a401085570a9e3f847ef8763115e4bdc2cd859d1fba) (ReplayFast.packedGroup 6 0x3a47e580ed1fba015c0628d8900be1e54127931b1a0a3f4454a82151a2109561848323063e3f1c4f38fd6849315242ad80091fa6167c7ea8249089e4b22124c0090492113c7e342498f223a842f68fd7256e3f343cc878d262602fc6e48dc703ba0924184831b028a14fc2af4249818a092412a92011a0a3f4495f86ad1f9517b695b8fcd063e0954900820316063f422cfc55b066e273a2a4c5490acf4adc7e64549806a031403144e5a5a23f521cfc2a11cea00243ca936b27fa193c964830902950d567e381dd12910c4630e8642855705340a5854912cd0a5e7b180cf1f96034c9aa8fdc8493015c900948d1fa23f3403c82a9006a4b0211dc24d06563f1c18f8fd5064a093c1848647001237246e38d471c922ea47f28fe30f960e8c039888d1ec6251401681611fba00bc069843b15b629dc3cc879b1f92224c42a8e6b0cce13747ef862f08f608ec7ec81bf098216dc238423b888614a420241b383aa4c1a0d0c4411fb200dc7f18073085212ec26680c3128a139406292bf1fa60d9c0318fcb0dc619b43c88799107a1e343b788b11fad051e7f18073096e3f945488fd309663f6c05784411fb200dc21480630f2e1f8c3c880b7088e3f7c65084e51f960d9c0ba86030cda1a0c0fb8fd10772315c7eb414381f23f842598fdb1f963d8c0ad8143088e13cc7f1848b1fb210d44df41439f963d8c0ad8dfd1fbd03e64b989411f963d8c7e984ab018603e47e7814703420e7c0a141a19ec6056c6f54143895637246e38142828f3f2c7b180f91f9e12ac6e48dc70eca050e2fe8651028323bc12740f9914e517c1848250815b1d9c76b40ab8eca03e2004c23b1ec6051c3238143061202b47e38009005209247e783131fae050405581df03ae04e47f08fc9098e48347e8820904864c143c893fd0852107c2a583111fc505061248fcf0052008400d80ad1f8e050c1898fd70012051c323814104763d8c18481a11fa60eb461789451fba034c1d98059131e3f449068fc9021a01dc28988bf295e4e54102842910f63f34367841e8343051c0d0864b0992002473a81410c8e08ec7b1898f1fa202b47e3814306263f5c1848029003600840138dc91b8e0eb49068c591f92107c03b81b2834339d40a080ad1f8e050c1898fd703423f92124c1430612245a11dc23b015a3f1c0a3802108262e44061423b803601ba0a0c0ad1f8e006c0a08f63049205047b184ab015a3f1c01080c31722039c11d8fdd095e3f82124c64d00dd0506255814702860c240568fc70052006c01080271b92371c0a092c902b637bc7e58fe52522192c7e783131fae030c1d68c5914d9050612480af016e12ac0a38647015a3f1c00480f100524ff4214841f0a7e05049278cc51f9e19447f28fe31bde0c42124c4ab02860c240568fc704923f7425684b1095e3f6c7f28fe105563f3c189825197163f5a124c029095603c405b80ad1f8e1e4498981410a7e107c2238fdf0a823f842fb8f3b2502271c2ae85671451051e0568fc701e200a40a38427084214fc1288fdd088e11247b192c9049202dc057814125c20f62124c2511fba051c010824912b63f4a124c029028e10841288fdd08923d8c7f180ad1f8e39d412481d11f964afc6f442518052051c210842702860c240568fc7004209447f0854b052e3d8c9648355016e07440ee81d71f963f5c7e48dfb1fa648342cf8fd08bb300dc069815509ba3f6c23d93e48b3f3d8c06984291fc64ff437587990f361e3442a9351223d0d560148147084e09447f0854b015a0a5c7b192c901a61084214853f1f8e03c4164cea702810a5e0148147084e09447f0854b1fbe1084214853f015a3f1c00480f100421cdc222864d1f963f8c7ec81d10c1a0d540a08fe50f8233cc42a8fd30f6e2032128c0d30052051c21084270a2602b47e385d103be12bc1248f6308961562124c029028e108421484270a7e02b47e3800901e209240a09241249e000c6ce42498052051c2108429084e144c0a18309015a3f1c00492c902c2110c7ea8fd9006e09247e783131fae3b9c95d8079075a04341bb8fd08493009c128414782860c240568fc7001203c400d8027017e12ac26384c10976132412a8fe11fb63f747f28fcf03be01ec06981472482092403682011ec6056c7e542499f8e10a432682c91ec5051e25d8fdd01a602b47e380590956131c7f081df001213047ed807b110a1e440a180290a7e04ec2a084231fbe110c2258fd9198e3d8a0a1c0ad1f8e016400480f10052050c25584c7098212ec2648fe11fb63f747f281df00f6034c3d9935b10aa14fc2a08fdf028e108c21484431fb23f8c370894e828f050c2638fe1015a3f1c25581df09763f7406980f1001213047ed807b26b601643d98855272a21ec2648fe5017e006c323841300da3d8c7f1843b0dc213842ec86ba8287006c14b82491fba050c8958f628287167c7e982491fba00a414b841f0a2614fc21080ad1f8e03c40a1854b1fc2077c0a3924f0bda056c9aa8fca8bdb39d432380ad1f8e00246e48dc7198a3f3c5d4865102123f947e484b71969050e2cf8fd31cea00a414b841f0a2602b47ef8559259239640a1459f84923f740108944849300a414b84210c8e107c0568fc70012034c2f68fe10a963f7c3528f630c26050c96484391fa61efc927859f25aa1e5c7e78061000e)) (q (ReplayFast.packedGroup 6 0x3d8c02b84c11fb6131c7f09307100e09547ee84c91fca1b9c458949b1f95106612a8fdd0582016c1258fcf054200fc7b18e7500ae01e4104898f261a4cdc32387ff10f61e541df8fd907960fc47ad940b1fb63f9433786e715be098435c839717123f5a1f8c03f1ec6016c1258fcf04aa3f743ca83bf1fb210a4221839e877f00dc21789de82ef0b0402d824b1f9e0a8473a800911760c240bb42c1877e0b047ee43bf877e3f8425884ad1fca3f6c041923a85830fc47f284b505810fc61df89771fc10efe25784b31fba0b069918fda82730c24004813919dd0a5e6088f5a84bf0f2c016424b84963f7412ac4bb1d6d092e02d82b31fc601cc0618255007e3d8c7f1843b00b61bac26682b30ca2104c10ac6f91655016e7e9805b1fc505de1898cee82ab19bc12f40d3806e10bc0aa40b399f63f2a02dc03f1ec601cc02d864702ee016c03986490bc23f92035c245006a085a02dc05b1fca01cc059806b1f9d02ce059805b1fca01cc06184ab00e600244a284c7083210742098fdd1fc2034c017924b0496189a069c03f1ec601cc4a28fdd08761b8406989df0f321e6c44988550cd2138439886010b2e3f7a059c073007e3d8c05981779f9e251410a8fdc8167016c7f2807300d7030c1578073007e3d8c0358945098e13047ee8fe11fb61b8421d83f10bba076c0f082091f923f5c7e8837725e208147e6406b807e0a5a02dc0730bc100fe035803f01663f3402d84491f9d016e7f1805b1fca33cc7e9806b01ce3f7437580b31f9a1cdc7e582c110a61e344588fd7109e4dac01f8e750992371c150820513660af41208fd104e60c240bb884107660eb4212842106e61442059c03f1fc6016c7f28cf31fa601ac0738fdd0dd6011495b8fcf05420b04429878d0166159c7e342c1807e3f8c02d8fe519e63f4c03580e71fba1bac73a84c90e6e3f2c05684211bb210a45c888b318a63f1a01fcfe300b63f946798fd300d6039c7ee86eb1cea01cc00486470ca23f3c150803f101620449b588550486080c1028fcd008a00b4056c3cb07a63f647ed842d129d00fe2eb8fd100b63f946798fd31fc619447e782a10c8e01ac0738fdd0dd639d403987371f9600246e48dc711620b0405982bd1fae0efc7e3827302ee3f542f68fcd007e3f7c30680ac8bdb011410693c9005a0bd472445d780b63f946798fd31fc619447e782a10c8e01ac0738fdd0dd639d49a1936b101626cc0598fcd1f8e01142b3cb9100dd01ae02d8fe509923ada02dcfe300b6191c3248fcf0ace3f8c02d86491f9e191c035844993ca093a035cfe300b6191c2248fdd0c923f3c98d8fd100e61cdc7e5806b085211142258fd91fbe183434484e58982030a224c0e712b1016e02d84491fa61cdc7e584c71fc212ec7ee860716c613047ed84bb1fba02fc7f184130fde4ad4a7684a1259e1ca459b444980b613047ed807b0e6e3f2c2638fe103aa12ec7ee86071fc61b8406984ab017e1a9c15982a50df22dcc485841309be4ad4967405b9fc601cc6d9805b1f9e1d8439b8fcb08923f842728fd703a60ee49b98fdd09623f8c37182b30d4e3f7437c890d12162b7a272cfe30dc60acc35380730e6e3f2c49c824d1fba1be46c4831f13fe12c427244499fc61b8c15980731d7a1a9c39b8fcb096e07542248fd701860934073831f13fe3f7437c84e59faa24341df8ade889312dc3b188b10d7620f4403405b9fc601cc75e87371f9613947f081d50bae3f5c2248fd31cea1b8c02d88b0889313947f085d71fae1d8c39b8fcb03aa12dc7f180731d7a039475c8fd12686263c3fa80d310663f7435d84490dbe13ea2ebc4b71fc601cc39b8fcb12fa36ca272cfe300e63af439b8fcb09ca02dc0e981cf1fae3f24446889489cb3f8c0398ebd0e6e3f2c3f88fd31cea1b8c02d88b101663f5c7e38961096237bc7ee8fdf08921a9202dc05b1fc601cc004880b100e4dac76a824328223f6c1018fcd07a60114016417382e60662059ce750e6e3f2c00482c111620efc2728fd6815b02b439b8fcb03a20a8402d8fe30dd639d40398437182a3f843528b91016612c491d8fe481670a8402d9224815b1cdc7e581d10542016c73a8fe300f602cc0078fdb07a613040568fdf086e057c4ec884f15ca4dac29f8c51048502b603d8fdb07a601dc7e480791fa202cc39b8fcb03a20a8473a8fe300e600246e48dc708964fcc3f98f5b0a7e151c3238cb31b6e36e47e683091fae00fc056459f9cea27da2a4c00902990e86022806e84ab3f4c3758e75099213047f28fdb049e082c1098fcd1cce3f4210ac1411fc212bc0698dc91b8e4adc7e68035042a13242608fe51fb63f8c21d86e100c605543cd8fd910aa0f2c27086011fbe110c211854724fd085610a93ba8283131c6e48dc704aa050421342558056093a0b9c35b074105167e881731b120c247e98e75001205147eb83b90b3e152412a832306363f1c5168aad165d09560b982548b3f3f5c7e8807f1f922af41ae88fa828b0a7c03c81731b120c2473a800906560c7c1928fc71faa1e0c1df8145118a28b20a2c4ab06121e443cb93130fc604fc0a281f7155a14fc2eb83ab1b9d15260b983091cea00241ad82df074220b43ca8a2c84ab3f4c7ea83bf137905ce0ad81731435085600480ed01d23f747e5821519f605cc12a8fd4842b094c95b8fcd006a) (q (ReplayFast.packedGroup 6 0x4401f8f63028e3f1c11f815b1f96016c0628057001237246e39305001e221409c81d704821f9c7e482031fa24bd4903883103720a2c3ac400f80f201dc0078fd11f9251dc120423f82ee3f4c0088185047e09b43cd885500b6051c7e381d11f964afc0ef8fe103ae3f2405e803f1ec600246e48dc71d5e095418a8fd91412176218ac05307964a4a12ac05b028e3f1c0e88fcb257e077c7f0803f1ec610bc12a426d80b6051c7e381d11f964afc0ef8fe1018a00fc7b18cc727fa09567ec843929a23f7a11fc1771fa6051c7e3805b018a02fc01f8f6300ae221499b92c111121e449b580070a7e4ff412184290c8e10920c2c1471f8e016c062803f1ec601e403b80b11fa23f24a3b92e282ef00440a38fc700b6031401f8f6301d23f2c0e892e3061205cc03c8077130d05ce0a38fc700b603a47e581d101da3f7406280bf007e3d8c02b888525821e44002803702ee49047ec826d1fbd004602d80c5007e3d8c02b81471f8e3f5c0ee8185266e4dac98f88850f2205cc05f80b31fb208fc7e7831311760c54323801127b614fc62d423f82e600fc7b1823f006a266a11fc173028e3f1c7eb81dd007e3d8c02b805b018a0614442879100124b0467d8fcb04aa4afa059c03f1ec600dc02d80c5007e3d8c00483bf00be4afc059418582e6051c7e38fd7030a3f3c18988f6830b0e9c0b9c1471f8e3f5c0ee805b018a00fc7b18009061206147e7823f00f201ec0068fd11fb6084c0b98fd9172a3f3419492bf1f96056c1254329801201e47e8821300f63f6c02d8b951f9a00340018309028e3f1c0ee80c5017e00fc7b1824b259209543c8931327b609b629f8ec884ab00fc7b1805b018a3ac4031424b827e4b849fd4173847e00340018309028e3f1c0ee805b018a00fc7b181731fa603b40748fdd1f9610bc0ad8b2f00c105ce11f80771f9201ec7ed80791fa2003418481471f8e077402d803f1ec6002412592bf1f96056c1dc813f27561efc0d1826d02e5092e1598309028e3f1c02d80c5017e00fc7b18dc91b8e133421780ef04964c4c09f81611faa0c6c12a87990f361e3442a8fe30dd6137415e847b04e607f4a69880f124a1a1457a871884ab00fc232424b807e3d8c3c883a4847f0c240a38fc703ba016c062803f1ec6015c44293370f221f7498f8255047e092c35b8fd284ab051c7e381dd00b6031401f8f6300ae00247ee92bf01da3f2c7e9896f077233647e48ab30d8d092e0a38fc703ba00fc7b1805b018a0c2405e80091b92371c11f8fd30f063f5418d82491f9a00d47588ee68493082c526423f80b600fc7b181471f8e0c240d9c0e913ce3f2a0c2c1471f8e3f5c0ee805b018a00fc7b1944b0612051c7e38fd703ba016c06280bf007e3d8c964815b1f964afc0c281b31d923f620d9c037077e10bc7738791001e4c141204185807e3d8c02d81471f8e4b2411e83331fae0314004853f030a36e419a8fc90c8e0b7c16b81992556171c2a593970b160d620a3c05b007e3d8c2a4814701d23f2c0d98175049106ce11f8fcf03660c2412a93051056016c0a380e91f9603b47ee80c5007e3d8c02b824b11861f9c3ca8fd106520d6c1958fd703a64b5c15688910752191c4428fe50eb6247425686831fb50cae02d814701d23f2c1bb8df4865308fc7e78255260a06cc18487e71fa221cc02d814701d23f2c0768fdd0a9214fc062803f1ec64bc47e682051c5a52a445b80b5055e3f5c7f283b10eca1d6c7f086070bd50b063288fe4847f016c0a380e91f9606cc19583b6836706cc1608fce8367016c0a380e91f9615240768fdd0a9e3f7c306803f1ec610e40d98b63082a2c920d9c05b028e03a47e580ed1fba15242a78fdf0c1a155c7f082550a7e031401f8f6300ae191c2f18fdb036608fc57d42c18a9237246e3855527e909563c8824b80b6051c0748fcb01da3f742a480c5007e3d8c0bb82498a9e3f7a0bbc43917c1051e2a4805b007e3d8c7e9854f0aae3f7c7f0814718e63f8a0a3c5490a9e3f7c01f8f631c7e15242ab8fe10a9e3f7c01f8f631fa605dc7e7839f0fc2213c0a38fdd095e1804404414790e615242ab8fe10a9e3f7c7e981771f9e0a8401f8f630a7e016c062805701d63f2c0ba81d50c0606cc2cf81f71fb63f541dc8fd706420ecc3ad85eb0bce12dc0a3859b1fca3d6c365925882ef00fc7b1800902960ca42a4805b017e37246e3854f0aaa39247ef8ba9084210a41248fe280b700240bb8eb7098e3f840ef8fc7029a05dc75b84c71fc2077c7e382551fba0b041258fcf00b600fc7b1854f0aae3f7c7f084390c020e7c427880882ef09547ee82c100b6092c7e782a1007e3d8c73a84191fa205dc7ec8037085e3b9c03d8fdb09823ae20bbc4191fa20204160805b04963f3c150803f1ec639d402b83cb02ee4cdc03d84e51fb505de20c8fd10102030c1f8936b04aa3f74160805b04963f3c73a84c909823f947ed86e700f61074211864702ee257c7eb441d807e3d8c02b805b1cea0b041258fcf054213047ed807b278e4c0c20c8fd1083a3f5c224875b07660ec4184835b06ee09047e4801108ce063a224c53f00b6092c7e782a11cea00fc7b18057058213047ed807b0f6620cc43e82551fba13247f286e7258609cc2638fe108323f446e48dc725ee1ae47ef866d0a8e4f5a20ec05b04963f3c1508e75007e) (ReplayFast.packedGroup 6 0x2a9c22d8ab10a5e156c2c68589152e2a8c26985050ba647fc0b2877d10de0f84563886315761e3c94b8abe864b1c844c98b090e310c564308d82861f11b46f642cb8c56050a160c03d0192069c9388188857b1a742bd42af804e006c11a42a7a4b23a94608428b8d22357c0298df085071b04944426d8e823d8212fc6410c8a1c543aa830484bb0e2c79342558d460a4c14e8757070e34bc2524251895212941e69492849751641bd4245a91215e202dc05b204a405c13a901e847f08fc51f8a290aba28c2120c2df157108fe11f8a71144908fe2b883e68477285c50c8571143d088e38e9438842718a45cc416588b6121499d415d82ba05920dcc119283e149a0d9c7430b8a06863908ca4830b1a843214177871a3baa0b9d4c32139051e9578b7d0df5051634b82650d19050e2368e028143028407084fd04d5050607080a0827f0e243a2871f1c9d04e635187f6816712bc0f088848163012c9f540ad91d61cf41cd839d13e1016e02d919d04f2458a02dc27b04ee457a01fc6ef059500462488f47003e236a007c0d71c31003624880a68013002418480b11f9e051c7e3800d00b64ae47e68dd3125d002600880b11f9e00340a38fc700b604e47eb80091fa2374c007400982723f5c0588fcf028e3f1c01f8f63015a3f2c0ad805b018a002410980b31f9229dc01780351f9a4c3c1408edc8273016c0768fdd01623f3c0a38fc7007e06cc7b140b386ee4bd490392ab0b8e15f2058c1471f8e00fc7b180ad1f96056c00680b500b6031400482a1150e0abc15682a71fa63f747f28fd71fa202c47ea830f264e4b540598fc906ee4bd495592f10346171c7e684a30afa091430392d90c8e3f841d886c11b4502ce0a38fc701623f54006805b150e3f7401f8f63015a3f2c0ad80c51b76493c3cb8eb127f902c605981471f8e00fc7b180ad1f96056c02d80c501623f349fd87930fd200d400682ad1fae0a847e982a71fa2002416382730506088c174834f061229dc7e4837725ea03e6a0992aa8167051c7e3803f1ec602b47e5815b00b603140588fcd27f61e6c42a800d054e3f441568fd7055e3f945438fdd05423f4c05f8dc91b8e1b7c1618fe3108210ec4598fe117161d94a5d85fd06322f6a058c00d055a3f5c1508fd3054e3f441578fe500b62a1c7ee81471f8e00fc7b180ad1f96056c06292f1050208341bb82c704d63f243608fe3076610ec18493fd25c225ba056c05b01d200467e9800d05463f5c14f8fd1054a3f941508fcf016a051c7e3805b018a02fc05e803f1ec600246e48dc70ca2482418f83251faa157c0b0853f145a32643c8400d828e016c062803f1ec6003400880ad257e097425784b101f23f847f28fcf0a960d5412840ad801a00fc09c805b01de02c47ed8fcb028e3f1c7b180ad1f9e02cc3c89313260a04fc27881a102863f9209fc7f31eb614fc3238b23115102c60a38fc7007e12d425980b081673f2c0568fcf028e3f1c01f8f6302b604e402d80ef0022031402f80b307b200147ec921f2942191c29f8cc5249e22a2056c0111336051c7e3803f1ec6056c09c8fd30022016c06293fb0f221e64750878d027e3f4435680ad1fad04fe3cc878d0f2220f409c8fd30022016c06292012412191c7f28fe30dc60af445882731fae0ecc92d875b0cda1ad209cc011001a02dc0a38fc700b6031401f8f6301da03a41d18fdd1f963f9425780f902b63f847e78b8b28963f5a008c00d016e051c7e3805b018a00fc7b1830900223f3c243800d061200447e78139095e3f8426680b7028e3f1c02d80c5007e3d8c077825d25c6152c9644139828e3f1c02d803f1ec63f7495f80ed1f96229c7e94011861202dc0a38fc700b6031401f8f6300223f3407c8fdd257e03b47e5815b04964c9c0a287b50f1a084c7f18d9100b603e47ee80ed1fa64afc7e586e3096e22c47f08bdf1fad03e625784b11fc23f9432881408023016c7f1820b028e00fc7b1824f00223f4c3288fe509621b8c6f78fdd1fbe4b2421e89cd09e226fa058cfe501f23f82008c3a30581003e7e6820b047500360078fcf0022051c7e3803f1ec600340b08fd5063e4c3c1d6834f00f70b645d2400d80f600440078fcf001a0c940a38fc703be3f840eb8fc91b92371c0a08eaf1751003603d826d0f223a840a38fc703ae3f24008800f1f9e00340b98fd3241a3f444cd80ad840e2c0a03dc011001e3f3c00681471f8e016c062803f1ec6015c9608005006a339c7e68309257100360a38fc700b6031401f8f6300f201dc0588003001a3f447e4805f06ee1e449898d99027d003e01f8f6300f63f34102805b018a00440568791260a0904184800f1d4205dc7e98b031fa2090c0a38fc7030a483467581d71f91003e03d8fcd040a02b43c893050482004402d80c5007e3d8c02b8139001e2212056c07b1f9a00fc7b18035028e3f1c02d80c500be018c0ad8fcb1d624afa03dc1471f8e016c01f8f63001208fc0ad8fcb257e06e43c883bf1fb202b496a825500f201ec7e88d071fb5095601f8f6300b6051c7e3815b1f964afc1df8fd9259203149f794d11fc102b602d81471f8e00fc7b1823f02b63f2c95f81b90f220efc7ec805304aa212c0748fd300224b2406282430482191c09c8fe312c21bac056844328163f9212ac03f1ec60efc7ec805b017a0024101825e8373)))) (q (q (ReplayFast.packedGroup 6 0x2d5c8008b0503622a7c56289ab068a149c2bb8739152506c60c181b1108628941a283de8363060c29f8503023216943248ca903ca204c40d886b10461f6442e85a70b460e5c0d885250966120401e828d0bd621cc3ce41c7838e2c4a304d2810ab61acc39d41c7838e06e458841c7838e1c0458e41c7838e400458641c78eea0e3c1c38783149e0464946885710be21ac3ed8b0103064a6c30481c68f07156c94085730e02281a3bac38f07161dd43c18bcb29d629923c1c86303d207bc53147758f0606e41c5838f070e4a04800855b0eea1e045de8a6510b22fb23baca630eea2eea431c78113b921665f38c9313c109463ab875504a1214e3c08cfc90771e045ab48338f0228d2418c781149d20b61e585f508411c063bc87009057237462747838716484a313c7830c4d2036406863c902300a400f8132901f05240864649830632a493a8648901b3bcc11686449017103ca7f480981aa0aec7c581f68eeb2f244ee8c9317891ace19b8527a83e4a321efd25503ce3602156c2ad14d204540898be8855b28a44d8811913c506e61c3838f055a06e4980428d8192023a0dcc38f070e0ab41c3838b071e0a348008c4314ea1acc40581190e7206e439d833724aa206c42e83df250a149a1efc8d907be20243b98c9a83731ce43ba878129b606e41a28a4083734a140dc4809aa123242146c38f07160e1c3aa873920021cec94083370ab60a346218a7511b2202435981b9101730fc3ba878118d920261ee83e327123122146c73925020a343ab85ef0a1e31fc3aa8111100f52c436e86f4900341c46b590b489fb237c93b8198851b16242f7850f0eae31fc1c783870ea21d2c3aa8fad08da237c0cc8719003618746df8d2509fa0a3404c868b1ba213ea156c50f0eae1d442f893b72972200415685b9098a0f6c9e6867f0332009c95e864b0c5a535c36b42ad8a1e17c4a5c8e7f0ab10aa615682a922f11a5e34b8ccd1556079c51d48018a1e52e446f940e872f0e5c1b147ff8e161ffa2fac5f52589054e08281528fff1c4438b8d9a8fef06642df41658ba6134c0b247f590c235a2367c1cf0d9d0ca62e583288af7073c2bd43a7806e0e9a04ec1d101391fc603c938a8fd303449fe4479896211e23b0c7130ec11f4e2238686806b10ec01a46a58e0e1a92315c0ed0c5506ce35181b2807f03b401f47cb8c464e623e1c0c71ef11efe018928a8f7312e47ae47b7834a3afa29cc5870a711cde01287368f6b170c77747b3836a0caa3c5c6931be11e2634893108f0703847604771871a276a399c3890e651dbe34e87248ec314543b8473d8e962e6a033c17500cd1cde00c8c468e63171454d47298e862f6a331c5c71a2d1976331865c8a170f2c28546878976296a2f0c5e10d0d1c9e2208d608dfb3d6c3f985471752194a371c5b51a311b6e02792928d9f03247d841d783ae4992363c27724f11af6027802d02564ab411c83ef1ef5084e040820d01f6013c016826924c60dcc109814c8d6f01341e68495081100d601a89de8d6b16d492246ad8d06498a352c7150e1a0e7a34bc69703d207bc5464697935e280a21fc83b087d0cfe34e940285ab0cfc1ca82d48d1317c49cb4667849e4adc310863e8c9f17cc717431798b6115216ac2d5062d19361fe878e8a4f04642934649823206b231ac8d7190d18ae25f8e5e8c531c6c9c987188c4f0a74149838704e1184e1f994408c23513c37d457f80a23ea2243c4870afe3fba2fcc7690d8a1cec18f86528bdb44e4863815b1f5d179e2f8850f1e09178e0a187131f5915762ae87768bbb08cc11b869d27a117663d48dae8b3f153487445978eca165c2cf83b1032a52ea2ebc1d103e5167ea2381c88b2f171ca5d457d8dda1d622bdc1671db115e621a863129ed159e2a681508a931c5417182e109cb4dfca2044c98226045c5414311985a18b4939801d0255028630e81430d3e0c44692820d00960a2405044a387e64d2a244cfb908fe3eda224d19321f10fc61f88449166d121e042857f217209ec86844859c92107a233c01d004e04b2232c0270056540477c840a88931bf41f883df164d10760288dbe88330bfc95643f196421bf21f3c1191bf10f6625485c5292612821dbc3ad0ed50e761ca839d19110ea625c8470874f10cc75193631d75046e07a811a8737013c02581ca820304046c6436b87c21964a3d848886ab0e2c11588588677404c240914c865703f40cd4329a6ea2dfc19485891a921e0465c4329a6ea0ca429885c90b861d5c3a9855b0a7e17e41958d151a46347428285d3144207a41aa8c1f0c6a04ec937817d03060cec4318c5517c6220c16c807b0c2252dc632811086ab347451081e90eae0e8c5f1811303fa41ba195c32b2602163446c432b86560ca42e1855b06aa0dac1cd8a668677044c19d817b0f864d3a1d2d25114b50e8e1a6929487370e6c2e98b6a873f3924211439b8a0a4cec437886d10c6220494b8d7709a607a4308436b8ab614fc51b85df148a141499d836b252d0d5629f832b065214bc2e1875306aa29042699389146e177c52183e102c90d562ad8b6b09a607a45af845b0ba61c9c8ff432ba6ea0ca429785c90b861d4c2ad8d7d1a3e35946c7858d0b12343452385f91a9a134c0f485d30a0a18444418863252e362c9c48d8703fa0f848a54329958622742e48a9d0b86) (q (ReplayFast.packedGroup 6 0x29949f38e11199111960638464913b17d495e45a58c36169242cc745127516862d0889c81b3036442c482d905a0d4a363c0c70d8d0f6e01183da85631c4c15840d781ae29a253bca2d1df121c64388a63904a298a180c825060114de41285369273171c49c4925870e249246cc5cb11b11cf63a4873c945b187c51641d986e61ffa0a9c32702a5061e0ec818694eb0ddca174a7180ae4b02536c74518b1084e96d82128ae70a942b94465807a381a1edc01d08c9046e0b7811a81ab0354550400f83aa003a158c3db056129a60ea9390830303ac0c049958d262652517d479128115ae915856a824728bc0914a65951626b40f78aa890e32094438452d8e320f442968ca290930e3442445058a0a3272531c12711d649b498c49e7852247ca1fbc3f706790a861508fa69337069c45548978e8a225a32bc99b16c1055625a81548ae301942de45438be20eda1fcc71505b60b7427243e9962a195c58b430393ce15c42a18b608603049c1c688a306060fe41f4899282470e3418083070246264a4f4c90b06091aee06c86ba93a327444f4496185b62582527cd33260114de2e581271826236491685368d471a8c2d34a478c36285a522c5132429290e8b086f29483289c7a381cc946f189c7a64a0d8e3a18ec5064a319bb238743b34a2d87da5292514c7050259289e025804f0399289630d83cb1a1128865278b0103062c4250fc6c90de5286e2898c7693bf0fbc4ef4a1787fa529250ac5f11d09202e350880a93bf186c20189de86ab15b41aa4627881e1914a61862694271b0ca034a119bb21bca506c5290e3128262018ef293ef1c544fb49ff80e600b477983ed288127de5db863e93e727c437d45a58c3e16924f8c4ef09ce030a2b0c5611d66349a2fdc5fb26ee27be25e86f2831f03d40c74245848a17020d7c1af15dd15c62b88b4293cf195c2a1857116891976015801f04690c4618892608b4319742d0865d164d27963bc888893c72b5457549e18d221afc37949df8e3e481443244e989d213c40614519855e14624eec7550de9276e3a686fa8adb04a42b649cf8ca6131c6584237852a08dc14c49cd8de602fca4b45358a6a14da4d9c7530de926be25d84848adb048401645618ada158451349ab8e26194a059c2a30165268e07d833093371e0458a498f81fa04b246ec69b241d20ae88486528d9b1b34061439d90563024415839d186d20ae415839511ba306a11bc04b046d262e98a826e930f337419a490fa5024ed448786fe92fb17dc1db497b9d52184244bc33f0e3e172c44b48c58be21daa44bc3891189221e443889723f925de17a8a4c92e739ec526496f9fe642f413c90d2891312247b7847d09063db24a4c9491425072e95581ca902b0e2416f83ab102a42824b3c0df05992586233830492bf066c19582af00f52576a5886fa92b31a7437f4345a9920d14a2b49558e420e34136494f8ac61bd24a5c6c10de525263be8a10922f32143c08d0090a7214c63e486b81be072242dd2fd0531168632b8b288a071b0437989171bce4d82177c45b07ca140c940855b2902216c42b889b10d60bbca6a85a0928f009c65340a18e3a02824a2cfad032e3c14236869106ee1764345923b09de024ca32492584ca2e4c0a2436d86da0ddc7d6436d8d2a11b40a1868b0c46368a133cf05275a1c4c1b640a18d2624eca3c861d124a099c050493b8712508a1b6c5c508da050c73485bc84cf050c200826706da145a331d4630cc619f4917493987123c8a497c7a90e3124b617382d9025524962e2879e922f1a4470b490d86ee4baa485c123134523ee07d814c91ef252c0a6448989123daa477c69b0b4d22ee45d830491d7049c0bb87172631236609381770e2e14da46bd13522d6181c8b348c584da005a461c5c31e5522fe07b859b031122ee38b853a916f1a84a0148af871e0a52453c6a30539228e093838d26321c5c18141a18d3a0682450c71906f247c244ecb2d16e219645ba489589ce13bc47148918e3e1c1429686da911f1884105863e911b11fc4174889911e2bb2441d055222e06ac0d28ffe8cc302f403642eb8cc20baca598b6e8cc32dec3308b2c898313049c987f29103102c203869f289921fe2d884c315e90906120887b84964aaa35dc85912ba12c415286e70d7521e639d859290eb0e1c1bd433b8676454a437c4ad08fe136c9d3808e90db2e6463145058a0a327a431c1a328fd145e3a18719048b145c28a802c847f091411f4449a32611247fb8483220108ee122823a90b312c437384e0865f477c1978642908705142628d5c903714cc097480d8f6e309402f47db88863d6a164c16305911e0e1c3826514f9092e12583828eeb13146b946b3810248ea324c07714f118ce1ba88de8bd70344a198e9a8b4f1c7c60345a5956e48da2d1c00920fe09dc842457795ae1de456e4573896221fa2b4cd390ae6360a2b2c62311e503e607c81c280bf00cc067816700bd149e03c829f266d127e29f8a0d1a0615a450a43df8df6129406f828c872f1a84406840f26fd0d8e38a8652851b1294a45849e838f1314a0341b98cb2185431941b1871e1c040e381b112f61c040dc81b1038e1dd41c58387051a31ac2b28363022628fa1b1cd5b03064954409881b10461f641b183bd25350a363c081c68363071c3c081b9071e0e1c0e3877504e6) (ReplayFast.packedGroup 6 0xbd43908225242225ca088ca4f02210dae472836b22923e8a531cb2f0f022bec09d8b4c830b0d4c0c28a630893164412e4185873e0614527825d0f16097c17d822f05ea0444a2087131de616444618151021a1124975439f85ee0e7a12ed28106ad061612e822b0e2a0612597caf702762c3a596d06d1f46055c8584b2b9062295a4d1c9bd0f02271a4bbc72112ed2296616812b115a268a3e4c2e324ed1b4e1fe934a8bff030439f87430bfe020c03f87c9114a1b4a0d7c1af16e127d636b876690db27d45a4480f915a00b443692ed101d2ca63808314964f103c016822d14ed203e171880e941f1e3c28f8a2500a62ec2340c9f1094909be96c868104de283a506c8ad14192c8e35283530c792826504811e964318f431f805310d92c0e4f884fe95eb0fb420088ac95df4fa45474a2b8d2228aa575d3e90c6d2b9604c80ee95bf1e045714adb8f022c6256cc78111112b564e083e5138526de4db89b48a4b0b8c63a443f91ee49cc0a643e1868614920dcc3e1087e06e20a0c04b028126de11089b68a3b1b3428e480f8a26203a563c019004a102c6404ac593e22a7a53ac3ab299528ae6e886f28137173404d8e24943708e41068b8e87131a542e687410712342c50d475d8eba28aa50dc46d079124960158da08e4b20dc5c6426788da0514492871304cd1c0e38187248a4b0f942924345822e0d12509c71b1731257e0148a1a8563131415844fda5da13f24a2c37114e9189e35086269143257c97540a18e8202821b6d3871141099e4a2836d04cd0b060e782c090870514421847090df1a7437a47f580fe020c2de41bd85b206f23c3c74311ce142443247799a8a1aca066c0cd10dd1c0e02487f48d271de4381468d8c3a1a4c3468a131c65072e2808786823f1c4c08f9318824b172c00d812503950cbe382832e9587106c01647338bfa533c26586f68a6b141c78f8535185a31dc09546b18d624a3a1fdc3fb07d61cca3b7c38f0edd2afe25f86dc95772e1447c480985460ee440442238b9e088a55cc75705392ace190801295631b74a5886f88feb09c43fa4987930e50524f4c38d0e2a187c31089e8955f1afc4ee8ac913c124be3a0892e955b158c553c08100e601f4553468f8d1e4caa2d0c5a100b6297656b878115991f463e88a5d06692aae3aa86c50dfe158c4ee4aa98b8a221a553c05b1dc12a8e3908d0e873f1c841cf49099212249a4a7c6c50d32253c65545198cba1462550c47516fa0a624f3c80519ba1562443c73f1b9907162e281c490e3221c805439ba492396a052c39b01491cbe397927c8a6f012c4f3445f8d3a117a091c871024614dc53182f514192a7e3489328953b1cfc6cd435584560d5254dc78116cd1f563ea8d3689cb08a42724a9781da13d2308d2990c21139677984e4951f1c04493481f9a620f9468d452b903e14aa465c50f281d23261d6828290c321846c248c19192230480688ca9363119c4d845678ace0eda546d1571f010ea61d486f2931335d467141c193121a740e0829c94bb144c2a992d10ed50406016810101f61562524cc3120c63e6c0ab90a68adb0fbc2b64a3d87a251ca503c025010602f4640828d09d6102a3ddca070f751766016846f0bb11dc60f78770940f1c4c63f477183ce2972244c771091207bc55749b186562f1a244ca070ee22a3a224d26306f70ecc1bd41bf837e12240ab84488bbf177c4d84431886228f47c24a459f6a451c0b39088947f4bcc5b686f292ab451421a8f9e92934f8472e486198de096c5da481787aa3972400c1950b8e145423785be84df1a0c13747f5a8da0a523cfc5bb0b821d4c1898d4b15951dc60f481e719a1177e51f81eb140d05e63a0879e815b02b42ef894902f247923aec779102d174e8e485ba8ad315a4524431590c20c543fa85d31aa11d1e1d0939d060914463a487430e8e1d04009935315190a5e14b836689b308ac3b841bd802e35ec0de895489ab1d7400b44d384ba08ac38a93c488b7116c5bb44319002059c8b6442f8e42503c2888a44885710ac217843d086210dc7dc4439850a055c004908304ee41f2142cff921b209dc87141bf837e0a14845442b885e10e4219842b1f8510e67de843923d10dae1b584d309b22ce21b5cb6709aa2cd2044c08906d510be54b8a9b085a10bc7e24a9b9f8210d48fb4a3d9ad63e42415c6bf1056304250ec8ef0811286634c86210c8505e60bc8a3d09aa28620bcc4d309b228720b0c1612316058c863416182f2058486540c79bc63b9c0639026952f47ac8f3843b1f752a56028840a952712346104a9181924bba189c48d11b50c2e18590f721e20c4c8c64a8d895233fa545c029003e04b2543c051131d2a0e80d902d0cde40c253ec0cf03ed293e90d92f30ecd116e59d845b16b90cc612783308edf1d0c52745439e32150a051ca7901461dba451c38f11450a6e040807d0535181634e80810c09293e350871d284514163a1942288bf117ca58942d01850b9617285049343013ca5347318d3e0fb4398484982462122451c5cd149d20960f48b968247228c41283ef024513264d084c913f1047e092811f1de5212642481271146014c7374a798d3a0b0c3ff829491bb1cfc46e4a6980f61ffc18249898e7e06823b8c9890d4218fc38a8d350ee1299639f833e86ab26243508c39081e191420183549277))) (q (ReplayFast.packedGroup 6 0x1d40759139231605d434f8da9218e1a8c25a91871f1225fa351c1d1018a29c234fc0e71f5e03ac89c918b02ea14fc076917d054a015c070901900ea03148c68603096e07546388c330346069c2cd89e72249198689c8faf0bda059c31ad2e720f518a64f48bce8c4b38a471387588bdf27c4a3245e78f0a4e322ecc5e70bde17c44fa43898712005a2e6c69f0e361d0c9c48cdf0c36100457a87190a2e223c3b0411394a62b9c08989c28b5b055c55d41398e861d0492c819c813f1c7404f81390e7a484209cc5cd071e1c740bc85d9293604e438e9211145a525209cc13901d616b22ecc5cd071e1a8445194a3174e4a9451680132936524a2d6c1390d560fcc27d457d832e17622b4c48b09e5154e6ea86cc8a8b2b44a7889b488572fe4215453b94e60464611453794761e0450145318b6a2752295c533181d144634e88ae89bb1cfc47980ac89ab42dc0b39050898b52b42cb44b98dc2137223ec78b294d115ea3286e480db007c3a2873f08ae1cfc3a2804100da02fc07383b50a2111c630d92b91a1111761a680a288931cec547443998f61e0467c44118e3a1d144ef82df1c750fee30d8a2d148e52942008d09176222021edc7f30f110dae56c88d4864b0064330417381061a641b58d2b02e611dc23880bf145505ce1b581731e99089e1168227005905ce19281730b6e1d0c1b5871d07b6395c9e683a328810f6e0b985af0e863c92192c69906d62f3c9e686f282e71a641ed863f07b61a64695836b064a1d5c72b8173098a408423989e119a50f6e34c8d2b0e261874422879e86531d742b443258652131404194b106521a6469584c50e861c742be85ad2882014c04183db064a2e7a1edc0530e86020c38e929287ab05345fa814a86531a641b586f282e71d0c2da887f0b5205cc34c836b1e4a1bcc9e68083098651041e68053064a0ca21c1cc2f07050ca614784c306521a642fe88e90c524c021d4c39111d20e0a1b5c69917561e2c220869917561e2c25c871d0e821874a619407119e14241b58e0b07471c649248109172905660ac89a286d70dac194816926010dae04184e886531a64194845d0d821bcc51786f486531a646958473108a13143b643078d3218d212dc70116d107260e681c901fa4332112c54f029d01a602a8069138e0e2c555877d0f022812034c07b151e1cec940805507162aac13f805507160b1c547838d00f64a040fe856708620dac5244055951e01ec18383050e2a0b7416d814b044a01a4940825b0ca61b14368827f13460ca4a68805512ce3b442188a490d8a0dae374835f96ce1e0458d432980f60eda17ec77f153509fe22580a30a960eda12dd291166d01a616d82dd1326492c05e8073189a07e40348fb3075a2302112c4110836028a0f7c1ef111105de03e80830949026e1068177044a1a6c275809b294e184c30e826a844b05dc12d94a7009e012c9748185003e24e4463869101024c0439c82250f1209f62748a1084df53c4500425b82ee02042748177030a1e2c106808104b60fec978826f0df1096e0c281770d320204106878b07d6014c90386f30d861bec29b8dfb0386242c1184235a81638e43794185802e2ee20bbc17725d2061400b42258d221a0c1d44185918e4c020bbc0810e3605dc34c92e90e8a151400b813f0c3a1e2c14583cf12ae3cfc203878925660b6450981850e7505de11994a7009e007c1c683a3221205dc11280bf24c623b42104225841a509426a826882ef529c027838d0746442400f926311da38e20aec25b04fa200c8fe412d8aa64922094c12504fe1182093c15d137d0496256847d1169048e1ba9246819f00dc0308d6f019e44ea088c947249102b67248a30814f2cc459f8b4f16a20bbc5a540a381461d1439f83af0fe6004a051c111024e028c05681230c36029c09440ad824e028c62681110892049403d80ac824b313417a812500a6089411a870f042204b2092d3190e26029a056c38d02ee23ac46c938505b60f2ca68802d0fe61ed402681248147044405182fb014e1c4c30d8625089202b402984090d462a8a056c1270222028c05384490c4a1c4c17a83a10e4214eca418753135e339437980ad2735029e17a92b90259028ea43844906ae097409381110e42029c38b871505e6028c1e593f51a11028e16e814f05b61c5c03d88bb29064e6c05184f3015b07f41b540a38ea6230c38b94830fe61c54487882b18320ca405183af03fa093447289b91132255421840a3814629e414a801f1ac21d1a053c07b0e420c143aa87570716029c29483d10e32188c4c587f3090a26bc67294d1017e51d472b949d0f6a1d9c146815127364df4056425f934629745318486814f0c141c5875700f61c84461853b27361c4c1ea93bf025a44243f98485135e339405f84c728ea3b3472b8b37293a029c056c439015904a612f8a2507b60932093c129024e1122096c7210e320f54684412985fe0d5c0948019004204b4940853106be2a9a094c2fd05fe0bdc088825d0b224e14094852a8ff32c3458a8b0b16320bbc5884747883e33944e6411182221c443a587470e8a1cfc22bc3af0026115c3fc48c18862230221cca5d00b6263421d84388a171bbc9b0439f9e72236a088c44902220e7c2118a3f0ea6142a4dcc9b5137626e44e089c522f6272a59bc3ad251125ce30b8cca844b) (q (ReplayFast.packedGroup 6 0x181c89c80e31da203a47d7901922fa118c232c127002a4624062918f0f7e1bac92e4463800602fc00a9189231a181c89c8ed1203218048c58ec31d8a11ec23f8483230e46141b38ec90aca1f6a1dfc127105e04b43d0421388f6120c3ba83cd23090356375918e806b14fc8744003802a46248c684af000600d48c383d301aa406406d80df1f5e45f4152829f087246448bc884f0eea1e5424a83bf230903568c68015231212bc09380d50f421e9c3ca8855087245f407480e522723ebc3e1806102ce41ea06ad18d000600d48c383d3017a03547d780e501c645f489c82a5053e46448bc87750d0611ec92c80cb26de17148ad907b2642319a06ac0b5002a46242578127018a084c8be80e92272035483d8167035636ac3e14213824e10e4427812d8f2a1efa06ac035230e02d400a9189095e049c06280bf1d863b1489c80610f221e5c3cd88730fc6215426d84e108f6120c91191850b3617942f4853f0d5e334c76491911cba462c2db8ea3034e4492030d1390062017409380d50f8500d600a9189095e049c030884f109a1e54625934d006a45f406f80e901ca406489c8faf08fe4dbc01887c320f6035675d85ed01aa462a01ac127002a46247618ec505460a9414f9183232245e401a901908fe032c8ad820d0426461402987bf1f5e038c09686a32271084e2308bc10b3616740d1890d224904b605f80bd0796111401684210c961c1201ad179024e00548c48ec301b603747d79139231e1fa401a805f0bda456c83d82890425018609380152312031426d847f2032037c096917c800700548c4918d095e049c005901901b6037c06e917d025a3ebc02b9139002a46242578127018a212c001864902ea17b489292dd2315000e02b884f10961e54007800300c110e60938015025a462221bc53f0a823b248c5400b802a46248c684af024e031405f80bd001644e40718dfb1f5e45f401880630f360dde42a812d93b2463a005c075002a46248c684af024e04b429f8377106e003c02b800100163ebc072917d086e461c23f80cd08c609cc13d82770cda456c9319178886f015c7d787f3089648a4380899086ef049c00a9189018a02fc3c8884b09b6120c23f9185230e3b243f9918b088a3ebc0188a0a825b46340ea8075002a46242578127018a24144428c331096166c26d847b08fe04b2093c0152312049c8c58437231d0aee02c90c683cb41ec0e7c49f230d049e2148015231202fc05e8ec31d8a463c21d842d1f5e461407280db01c6011c1e58ec929a245f480c9139084214fc2a78547231a1bac30381d5218e01640e782a3054a0a7c8c1919122f2192c72e837310ca049a0e7c015231212bc03a80c509be30cc23d847f0b3604b69119186824f0a8c14f918322f20ed436587fe81cf06ac6ff8cd6802b038407390191f5e0aec47c82bb002a46440738faf01d644e40709019018a02f47618ec5024e10a409681cf2316119483d83770a66487c1e5916100a2192c440854703c90dde8c28435231d073e21e918e825b07540e88377231a431c8c584331d9e4612093c793269a1e4475080152322039c7d780e1203200c4075913901da45f40628ec31d8a049c05a81d503a6073c0e8918d2306449486385971cfe26140818e8f06b645e43559187246a12048ad812d2309049e3cb87e30f264d343c880bb0576039c7d780eb2272038480c80ed22fa0314093907b0356350467a81f10d8e456c13983b922f24ba4106918306b6481c3d59124824f049c21c449f8346069c89280fd28fd049e25a80e701d6127c09387f2893f0f4c3c9934d002a46440738faf01d644e4070901901da45f4276877522f21b1c0d188e488731e4c9a680e71f5e038480c80ed22fa461c21c8441230a1204745929d019609cc13b862f22b626848bc4439896a462c07380eb0872049e8c59139024e2c942ab8603231910e621c9229093d12d615d8447137d11963cb87e30356359a1bbc1d503a607448c69183218e153453742bb81ce3ebc0759139023705d42f68167231641ec06ac54f11f5005600a918b0576463434f918501da45f415280e71f5e015c0709019006203ac89c854b088e046c3f99187096a120445c912501aa23e215dc69f230a03b48be80e71f5e015c070901901d644e425b81d527f21e5474d918e8237039c07580bf0bda153c6e240158d3e4614076917d054a039c7d7805701c24064018807501d644e406284331d761e4400a918d096e07544424015818a03b407380e1203203ac89c869f230a3ebc01884331d7600543c9934d02ea45f406a9125034e1194363808b0236461c8bc827320f6498c02786850cfa18f4a5340d58f264d343c8869f230a03b48be82a501ce3ebc02b80e1203200c403a80eb2272031415d80d5110a460c0e890c702061aac24091870b6a3a3c96581a30d8e0ddc8bc46ab811e023413b81a325ea45e215dc4b5230e4f944b285b509da1b943e58f5a83cb1c1436d40158f321e343c9934d0f2a45f41528faf00ae456c6a080cb002a09ec83d84810346069c15d9187224a079407e93f928fe12dc8c6412d820602f40a590e9064e04b452646a3a6de41ea34fc0ed22fa0a940738faf01c24064018807501d644e406291610d3e53442a7918d0bda12dc0ea8a708d3f4584220921f01da45f415286a701ce3ebc07090190062) (ReplayFast.packedGroup 6 0x41ea069c0bd017e37ec8be8ed12032038c7d780030e2e049c00a9189018a3b0c762848301a6449406c8e0d129a06a4139827b20f6456c07f804f0db6343c1e2862f287d036605f8ed12032038c7d780bd1bf645f400280030e2a1c5c7618ec511ee431c0ab907b1a8a03fc06c827304f609dc8ad9179041e1b6c41f82691002061206cc0152312120c1df40d3817e3b4480c80152312120c05e8dfb22fa038c7d7800500b220bc3ce88371a8a1b8c04ec59b01cd016600187150e2e3b0c139827701e100160018015231214fc002918501a601647d78d6f0f221e5c3cd9313106e1f8c42a854b0aae462c863809d03ae460c89280f303ba042483d80d922721ecc2cd85b501cf11848c340d98c1a1ebc09281a328fe461a02cc0d3000a461429f8003024e00548c480c501ca036c071917d203244e403a84830a96155c8c590c70c1a01640e880e70ae641ec8c8804301b21e843d1931f10ce1f8c0eb85830bae449428d81a31ce62b0206cc01523123b0c5e08e6d0346069c1398277224a45e44a2813481a7034c07191390a96155c8c5815f218d034e7d7854b0aae0582002c53f002a462400280b9016e12b48c394d10aae463c8c590c701a60ccc0ba8faf02c203620bad1830796000c0938015231202f407280e3008e11148be9139185e2adc1dc86eb073a1da464240d9a31e000c38a8717024e00548c480c5017e02f47618faf01b244e47688dfb203245f401886eb05923e9c07b827304ee4494078c36d22f103667d780152312183406a87910f2e4c4c3f188a903ae1ebc0788863224903567d7812727fd034e00a91890aae431ca68918b0a7e049c06c8faf02c2034c04e91390f82183443487010b090016002854b2315001600280030ab603647d780d502c205bc193863481b3000c0938015231202f407280e3008e45f489c860d0796111461788ad156e0ed4323875b0eca1aec8c840d5800a000c7d780d500ce431a06ac0152312034c89c860d018a074404e87c1263e21543f084cf2955027606991390a7e000c04e81d70612493489240d38a7e000c09380bf1da240643e187912626034c86381d7224a0dd409185f10761034e0018067864e0186082814a800b02fc05e918300c24064002913901c637ec8be82a300ce077406940679f5e00c403a8127018a3b9a002d183000a3ebc03392cd2315019e0028faf01ca45f41dc82a303a6018480c801523121834033815f01a7155c863406780ea2334548400583a6018480c80750a7e000c09380152312031402b80310a96462c3068175000a3aec3c88797262622143f182a907321b3c3d792fb224a068c86383791cfd018600a918901b6037c06e8faf22fa44e41dc81d30a96019c8c540058c1a05d4a3e8eba800700548c4800301a6406406c9185039e00147618ec5096212b48c891870aa212549e9400581a64064030918b042a3ebc06e913902ea00548c4860d01be45f400280d51245001600281cf0a7e034c80c80dd227208547d780612316000c09380c50aae431c0e882c8839f03648c28061231608547d780d32032037489c8175002a462406f917d0006049c1e58e1d0c8e463c37587e90f32224c09e40d980c2462c10a8faf01a6406406e913902ea00548c4860d01be45f4001812707ba033c3cb879b0fc6215406c81252322461c21c80b714fa0ee48c18765076652d422a87f281a7073c05e80bf01a644e46fd917d042a3ebc030918b024e00548c481e50f8625343cd827304f609dc42a915b22f2298493191910d061194256918683cb000c10a8faf00c2462c0b0816f20f6155c47d41cf817a02fc00180d3227237ec8be82151f5e00c4030918b024e00548c4847b08fe120c8c39185079a40a48b9866d03ca464425882a50dce073c3e18791107a1ae43b98922839f08547d78061231602f4761816102de41ec02881cf01f61ea20f2c47b000600548c4847f230e21fc7618ec527a5073e05e805101f60f52069c2151f5e00c4030918b0006049c00a91890c1a3aec0ba87930f2e1e6c9a687e310aa1b3c89281e5230a073c23d847f01a5073e0938015231203149b7808d09b641ec25681ce83cb08547d78061231600c40938ebb0f3621543c9934d002a4624306800309062f04092936f03c90cae24f907a842b01848c58003024e00548c480c501b6038c80c91390c1a08548c2848308c6068c0d581a720f6449424f832b230e166c256872508c1118e06d9019002a462410a9185090601848c580e322721834072917d024e03145e087a710aa0354271421581ca45f40018127002a462405f8ec31d8a0f2c2228ab7083e15448c78e5d0dd60852196c32b2249034e8d0918680c3000c0938015231253442a59185231e018480c80db01be3ebc8be8e9b0dd61e640698893230e334c160c647027b1c0433440619d8a3b0c05f8003231e53448c2854b024e00548c480c50906118c8be80e901ca44e47d780610582464409e855e858312c425c413da30a00548c48483010a000c7618ec51cba12042508ef71a8a1cec3b2859b0b661c0419691251a264efc60e82c1027a431a030d139109e21343ca934d00c21a8a240c5b11a89118e00194d1230a00548c484831d8a3b0c05f918f0a961bac242844b1f5e11942fb80d30962461c8c88cd30b623972001c015231202fc8c684af0006))))) (q (q (q (ReplayFast.packedGroup 6 0xf601a907b017e3b4480c80e31f5e000c09387950f86055c0b78097218d00d60058005231a1ecc89281db000600d410780bf1da2406403a80e31f5e00c4074917d002a4624002918d095e049c3df80c70f260a8c152829f269a460c8c8917903b20dcc134868304e622348c34035817e3b4480c807501c63ebc01880e922fa00548c48005231a12bc09380c522b61efc063827b0f260a9414f934d232245e4446808f0426461a005c00500061c5c00a91890b36002c01a91250b761d4c3ab85c5007a40640d381a9227241ec074917d0086013c028915b053a461413d8483159d010e001859b001600d4892803d203206a483d80051c16068c38a8ec31d8a28a201ec00500061c5c2cd80350b7617143ab87531c161704892800b034602f406e9139034a41ec07f8049279624fc17c82d913260b6c2378702806b002c0d18015231200148c684af00060424319819923060de416f81e122f200d480c80db01be03747d7917d22721fc430383b90fc6198453e40358006002c0d1810903320de48bc80790c66460c1548005231a078401a8faf01c644e40d5804320f500d600a9189000a463425781270062378a005c015231200148c68003024e031401a901900ea00f489c80e301d23ebc8be80570062002c300918b00ce02ac86380cb2416449402c80b50116460c059879c819704b43e640b581d245f40718faf0006049c3198059036a22ac0ab907a8157041476f4067800a463400a91890c02462c00181db03be078489290c723060c9c910400b806a40640028067016a002a033c0c5002a46240938005231a12bc01a9019007a44e40718faf00ce02748c280030bca14fc05590c7020a0532033c12d10ed00f601a9019002a4624002918d095e000c09380c503c6181c0ea803d2306019c863809d230a02ac2f2887710fa4c7c3f28cd703e641ec2f6815f019a462a055c005231a02fc21b409d89061cb45e0403d800a46340ea80152312181c0f180352032000c062803d03e6035c1dc917d01ca3ebc2f68ea3012f04140a6854f231500f6002918d03aa00548c48607095e049c06287dd0fca21cc42a85e91166136c3ad87630dbe11fc8c886d9230e1a0c154800a806b00548c48005231a12bc00180c501b6037c06e8faf22fa44e402b860703aa001c033918307720a8c06b87dd10e619242f280352249001e00a9189000a463406e91390c0e036c06290c70bda175c3f0879501a900160018127002a462400280cb227204d4003918501563ebc06980cf006e1e443c980bb269a0274892803d178235c404b9018807b00146a280d92032032c89c809d224a069483d8049000603fc00391850156034c09380151f5e033c3c88837007a462405e859b08c2461c1e98993025502760039185024e005406580ab01a63ebc0678791106e00f400191890212066ca3f809c81b3001c8c28127002a032c05580d31f5e033c3c88837007a44e40019189034e039c89291870212066c2cd8460815700f406591390006036c80c80ab034e06ac892907b11be010e021892c8157001c8c280152312036c80c848301ca45f401e8003000a032c89c8135024e2f043ce87a70176215423c919101b2054c31980ab218e22fc89240d9802a462406d9019000e46145e087a30fc603948be803d000600140659139026a1c540628ec31d8a460c1dc8a8503e223dc35890c7027629aa01ec007230a000c00280cb227204d40938015231203140d1803d01b2039406d917d20324dec2418bc115121e8c3d387e310aa11e48c884c523060ee40fa8c790c1a112c8c540d9807a44940d18007230a000c00280cb227204d4093801523123ebc06980cf006e38343c88d71203202ec04bc0df22fa0ee46a291830b36054c0c480f7218d00f60d18007230a000c00280cb227204d438a8717024e00548c480c51d8600f47d780d300ae033c70687952032037c04a809722fa0db49f29179230e12b4293403d8346001c8c28003000a032c89c81350e2a049c00a9189018a3b0c76280e501b645f480c803d09062f0402c87a30f4a1e9c3f1878d10aa11e48c884c523060ee415181f5057e134447b82bb0775001e00394d123150336228939c800f03c47d780db203203948be8003000a032c89c8135024e00548c480c50c1a03640d181a701ce44948c3805911be12b4066835b06f2000400386a922f103660788faf01b20f2c09240d9802a462407980cb2272000c00281351ac61f7c9a6860d01e23ebc06d901901ca45f40628dc1011a036423f83cd230d04d60e981d12306054c863412581b640640018717017a3b0c762803b0072456c83d80ff196503ce0659139000a000c38a8ec31d8a057c47b90c681e3017406994d124522422073c1ab0655034e065800500061c547618ec511ee17b2065c00500061c547618ec501c63ebc0699185019623dc863816102ae41ec29988788197034c8c280bd017e37ec8be8ed12032038c7d780030e2e049c00a91891d863b143e187911d42032c23d847f230e0f342988845224a19b406c88ab035241ec07f8051005a1b6c10c915b244e45e206cc003017a09cc13d827722b645e41078053185e09a2065c1270f861e4c9a6803100061c5c06280bd1d863b144a680cb011a09cc13b805922b6068c8bc9125041e014c6878269035230bc1f782d91022) (q (ReplayFast.packedGroup 6 0x28941a940c58b8a1d0c02380cd0d36035c1c48233018a033c7a693470949033e02380cd0e86171434d80d7071208cc79280c50126014c118802309ce13bc0678c95286d033e119871d019e143c2fe40cf8e864922049c0931d9903162e28743008e033434d80d7071208cc79280a12566020c23486b5132e08cc4749263075203141d5876501ce1bca062d4e1190e00ec06240938282129a023c0470142011c06980470126171434d874301ae15c434d8bcf0c8a1c4c0678ecb12fe2d1a067cb8b2989024e2e2869b008e1d0c2518cdb0a3e035c0668093019e03641fe80db01aa285453a8e7106b1036e02380cf01b21004398869b0b8a05dc3a1871d0a3e035c066846900ca1ad44cb8c8705be0eac9448f3d0705036602387310d3617140bb87431e4a147c06b80cd1d9a286427f846900ca1ad4061896b04d6538a067c093008e0cf416f85c50e86011c792897f07da10040678c7f1d960dc40cb821d0059033e2e28743008e3c944bf83ed0802036427784e7019a16cc9dc826b019d03663fa88f10b7a16e40168371282d024e2e2869b008e1d0c28f80d72636024c06780d3832e01fc53b40cf808e336c28f80cd0b8a16f455e83ab112a0352049c71d00ca265c93f40478d3617143a180d7019a0dac34d85c50e86033c04980db01ae019423586b501a6265c23480cd002e036402382df157a0eac06184ef0de639746434047819e024c066801701b227c402340e7971603164a086f4808f039c2e2869b019e024c06d874301ae019423586b5019a005c06c835b0b3611ec27f82ed17160e0c01783f500a2011c308923d1106031407880ff01e641dc07b8f7681ff44847cb80f788762942079c0f5031a1f3c3d1808d201220347b240f1a0f244dc89190170f6e062c9b740e781b6124434d85c50e86033c04980d700ca11ac35a80d30eb211a4066801701b2030c06f900e81b703340678093002e036c06cc69b0b8a036206dc9f101b5038e4db89c881b7033c049869b019a005c2e283de81271a6c2e2846d0f76178c165830f1c061a2c2be87131ba227c42dc809308ad036600c88e7140d035634d84a512d60a32069c7510e16494a067c5c50d36033c23680d501a5035e390942681ab1d0c1b885b50eb21c8403240d38d360334067846d04d6086c10c846b0102171406a899701a61a6c3a189f10de61d941be87510e31034e06680cf08da171434d846b01aa265c135846901a61bec64380d7082a174a06bc21b043200742e287431d7217f406f939f110213fa06ac7430f3e01943849426819f1714066869b019e21643a1875906e216f49978ecb0a2a1a6c263841f09d60f7a067c69b019e034ca3240cf819e034e2738d42819f1c241e480cd0b8a1a6ca37828c819b1a6c2e28743070e033c79281b30eb2181404380cd053a0a5404c86b313e21bda066c0cd0d3617141c387430eb23c940d98605019e034c14485ee81a7021c38583870c0a1a6c14c809924761bdc27392d2819b033c1c3869b0b8a1d0c2da846901a61d641c3870b010e494c75c809909de0332069c0cf08d216d404183870d360b9c9298eb92962026414e85c50e863c940d994c6819f17143fa80cf0b8a1d0c1c3869b1a1616e2067c26703660192066c3870d360a6414e84ff04c62e52065d4d90b9d031e50b83fd0baa047a05ac0bf0182525c91e82cc816701040e440ab87560b7c125409d8d3251041eb8a10812f1e045a0409180a610242c6840c80174abc005408fa8ea3ae2045ca1d117901e69c4944d00a6348203bc2d51042480a03ac4e929623d32038c6ff04a5019e56e8b77160e197c5d08af280b308cc5138aa280af279432f404398021efa01ec739151d00ee26587650db900e62a79160806b1a0c96c400180021cec484401589223082007c3cd28d6488a005cf4d0fde2f3a003cad5139100166b68b4080070af46704001800644e400082008007000c7d7800520f605ac8c5844b000201c2002c0031f5e0004992400380ba078c08d4001817a000c01a91390002406406d8faf000e068c00281670cc241ec16b804911490016000901901b63ebc02b80df22fa00148c680352272075400a91890c0e002c2578003024e031401c9179001e09cc9ff88090f221e5c3cd91830fc6215409181f71166449415b86488073015c0ea84af0a4e1e549ff400f8002406406d8faf00ae037c8be8005231a00d489c81d5002a462430384af00061c5438b80c51d860864134836d06e644948c1807707724592003c0012032037c8be8005231a00d489c80152312181c2578127000e0ddc3f240078002406400380df22fa036c002918d006a44e40ea80152312181c00180c501ae07cc1dc9183064e1982000c005231a00d489c80152312181c2578127018a01d401e84db109a212c428934d0fc600e406b808d000200ec018800f22b63ebc5be917d056a024201cc03920f600d489c800b0346069c196403d802a4624241803d230900e600a9189000a463401a91390c0e12bc09380c5007206ac04e9185007a1cb4046403d801600548c480bf08f611fca039186806b00148c68003017e3b44074901922fa00d483d803d0f9a010c139827700b245e489281db043209a40d480f51851010e01e87a1017e3b4480c80e31f5e00c4005801523120314736888d011e46148c3847b280d) (ReplayFast.packedGroup 6 0x1c34c8645069a2f3c310871500d2357c13580710ac601dca6883b6814f26744e981eb13ad022e3b8882514b101de1c2807b24a615b45434071800e1a6432286fb0a3e487a034c007011601a4556862880d301c40458a8f08920d3439f8691250201dc00b806880ef03dc0b54069951e01a403b873903b501de1c68007060a043c46e873f151e4a042ad8691011611241a6872100ee17449da80ac80ef268c52e8077162a2cbc5858b0f15ee2c341f2852281232a3c224834d014d01a65478449069a001c17b806905ba0b3c940855b0d221d4c045838d11ba2ad404880a4814f1bb459b40a59346297403b8b1516322c2c5878b17161a0f944b940778f022d345828afb00ee2d92048c543255501c61c68a8f174e231c39f88dd0e421d642e5807081170e34003869d0536022c0c5850b0586001c34e829b192a1bca045ca8f000e0e3434e829b0c521cfc224834d174e2374a01807b119201c63fc81df0f022a3c5a08b5716c20bbc5b2405987e2078a003c44905ea076c547844905fe001c62688dd05ea0bec1a687210e7e231c048807101de1d4c34e80170cba02941db93f70736016436293a30df101c600388dd08920bfc17d84f1040201c43a9869d148101c60488a8f0e7211241a69281000e03dc17a82fb0e421cfc5d380a70e32022c03882730a31029e003844905f62a3c5d388c705fe3134390834d250203dc39f873902221bfc048862d0cba09cc038808b934613c4547844905fe001c626850b069a0bec5d382012502114c048873902a2231c07b88dd14920f043fc407189e22a3c22482ff000e3134285834d00e20bec5d382012502114c048873902a2231c07b84290116237436f89a30ff2029c52481e303be032c09d8af907ca2bf2065cf87214600dc150409188920bfc0038c4d0d3203ba045c00711ba112417a82fb151e0d34390873f07a2032c9408739118e11340488b470d3208ac3648ba7002e25f2003c44905ea0bec547834d0e421cfc00383d100a6039c4438497022a028c045822b1e9a18ec2b1842e822b2a3c00384432501039e029872105ea0f4417d80cb25024a7c2268091045608a431d8ee90ea61bec2e785630a2d032e0298141080d001e0fe8007268e01f40ee8ba301de1a749e14007819601fc0ee84e9019601fc0ee80ef0d3a1a641578199151e032c0ee88c700fe03bc34e926301ce11241a680470c9e065c0ba865d08e6166c94f92810ab61ce477182f505fe1c8439f80ad08964ed42e88007022a05944d4899f0e5e269a08ad3b50ba21b14940855b118e1ce494f81150a6e271c541878113a227e439789fa822b06fc0f181e703d23242003d3b50ba24a7c39c81e5000e06fc08a8b410f02322a08ac11503e2079c3c08f7520da04a483541f1981649ec6464007a53e001a0f2c165135a269c1f289a482cb06fc5408781153103be547873908920bd4390873f0dfe02b2073ca8f118e4a7c975819b0052039c0628d7f07b2173a073c6990d3a2282065c1e501de2a3c79a89f108920beca6082f5069a494c933816501461c8439f88c702822f1c1cf869d0342039c06540ef88920bec17a8a8f069a3cd4929926702ca028c5eb92d3074203bc46394b682cb1cfc463826b02ca06820f2c44905ea2a3c1a687210e7e077439c80ad0d8a2cda0f1d0ad1f42055c83441df8f022cd20eec44905ea076e5478449069a028c5eb87210e7e392421092810a964ed20eccc2d0841075e516892483a73b440db925083a3008c00c8230839f2f5c06141b9a5120eb438d8c3b0ea650d20b2c75309d235fc4ae41138226045408b8a4a81e71df41af409d86be1a643b98165013a2bbc0dc81cf0f0223fc58f84c9161a1bfc7028b010cce03ca0e7c1b90f022bbc29f8b1f137a2c3440a9421160106e667b8ade813b0d7c0b2853f037202742c841c18a0249ac30c885d0a79027639d811b0d3214fc091871b069e0e3426c8ba7013a113437986fb038e4f042b19283033a18a41fc81750c760bfc38c810b0385027634c834f0a7e191404e82ff189a13a2091c78f0886048a0dcc35f02ca2394418855b0e760cdc6b6853f0f0226f459781b882cb163429f86990ee62c8c9cd8699187214fc3c7861b121e193409183db07ba100c59e8b79030a05945af41b9a6d204543e341b58cb206e20d9c693126d0036070800c81b3041406c41a781d6227a0d2c6911295063638b87d083170e3c0e041858e3e1e1a0bbc38f08bd05d611784e482df186c38e86a1081e035c20d8a6c82d7245419f80a3109105061a690010145048e34c81410f1e048c1f7807882c32f544d9415f85021bd455f86fa8283147c5168470826b046c1cb801b081e4a0438d8d5f0c3a1e2c28b844d0d1a0a047a6411b8e72046a096c3ab05be325c73c8c8282574cf49b38360824f10c41908a44824b28b4593412388e2513208fc3451681046e1f98cdf09d6027207fc359066103de2c68357060103ce41383ab05be03c419a861d0b3e5312078c95707560b7c3e89471020e4ef206dc509079d036618e814e81af2e7431f40d585be261a069cac90de5033e06692b31c71033671c921f014103163a280d68143187c321409381821b72024c049009601ea023c0cd0d3617143a180d7008e0e241198b9f0e3a3c9405094d7018a1fd403285710b72024c1b7850f0492))) (q (ReplayFast.packedGroup 6 0x7a61908153129101c63258f450aaa397418e8070827b191c0bf854f0ca2192c76487f3085207a401b80630f221e649828893027a07ac8da91d905720b0209ec309027a091c15c917e83d725c4054413d8612091c09e919683d33cb447b41dd84e6438c88391010572442c0ee86470ca243240f393050f2207a474d8ec921f507a6325910b21c605fc2a3841503ca43ec0f490c104f60d7c7fc851f0d6d07a672382730d5a0e8c1428f431c1650220f3c2432686081486c86ad2181079674d84350f32245c44981de83bb442c72390e302fe09cc3ed8f5b19a643ec21485471d361e6438088930cd618bc31890c10d5a343c025828483b705fc25984af015e02e42558273007e07740ed90ed2202391c0f4854703ce1f6c7ad927f21f610a42c590c9006e0d5c0f28063061238820f3c03f03d2151c1e9910b1c8e05fc02e86470ca2105472e90c9273610d487d81e7260a1e440f590c127f60b1c941851f0afe04ea0f5c2f52492333a0f2c20903c907a61e98ec91bb61fcc66990fb219210a4323803700c61e4498281e784864d0c0f2c20521b243043418eaa83b709cc01f84b3095e02bc25581db239e153c3f98cd31d9210a48e691d9006e018c3cc889303be0b1a0edc27303b5078e2a78cd3084e3cdc0148e4d0449077e36f82c083b700fc0bf84b3095e4a0c4d181df02ce3a340ed914e83bf12cc25785d10a9e23ec8748151029a423c70f82b110710776139803f095e441c139803f095e475c2e881dd06421c043b5928116fe176c5b441dd84e600fc257825d23ad076e2a780d9029a0f1c66941d5888e153c3f98ce523663bd40148e6083a30f4c2238e0e8357153c3f940c9819206ac0ea94df00bd072677190e9063a1ca20dcd0e321c2111c0d6c29709e5068687083d30ee9066623e9262831717cc6fd416d9bca0bc207bc3ab2141025e04b8c9e81e703cc88680f721fe10b488a40f781e6443421493a11f2610ec88a40f39caa10a425d891f1f2603cc87f83cb243e500488a8073087a4444a688547222605b457790f306ae1c0448980f709aa03ac3e984fb039e125c2458b6916fe16e452f40f780a215fc07b94e082db12eca008547222a01cc90f8e531caa16240c590cf175205b402980f727e905b625d94010a8e487c7298e55079616240c590cf1752247c7c9888100a2268c82884d502da1f4c87984970932338418d82f3069d062e48f8f931ca6395411e865306c6268c30d841d26aa1352079c429123e3e4c21a911481df04bc0fe80ef01e505ee61c884282eb16a4032416b990616ac413414b829623f20b2d1c7227e0ee48d9414b8f02241a0a4c4911e8d050638f859906963c3a09dca8d165904a60d8869d17ae2fca090d3d1053904568008a8e82030b8416f82d70362073c13882c3046d03de17082e3158503ce156906480df01bc014801b0042009c38e863b101d01be01e806e81df12242ef406f805203bc54a8e7b0afe048438f85c90a6a006c03780f320020d62079c51305c62bbc29287bd175103be00d806f0a260b8c577871d01de14943de94e124fd03be38e801b02920b8c0148021004e03bc097881b07fa04042d292a90a5903be00d851305c600a4010802701de04044af92a929c103be1a6943a8197032c6558bd7007a20b4210861f2881032e01e80070e7e008c04080190042009404180bd00e651e406585d501de305c0ff813311a641c484990810d2e19bca0686c5213103be05e800703a20b1455340cb817a00f434c888b0d1e4c7405e80070e7e400410085631c6e06c411140a9a77e036438c40a78e36029639f80ac812304bc23a93a9039101ee3be8b56809b1014205804d114d01c60a58105188901b6a63841880d3006c00f84730fed01660368b0880ab0e1c1d5875f104e1de49444007800e03cc589800705f901262fa8dd6800f01243628a8f250211241a6806901de001c0658aab12c21da4126805505ee076c22386f905662a2c8d286ff276a131ca2287530a9617dc32987130b7e05f408783930ab60cdc4d188e500b206b43eb87d90f8a20d40bd83c3165d01660348b2a8093112402482f30e421cfc54780f70e7202b2024ca8f08924a0407780cb118e01a40038961012201c402c82d900f62f1c024898e80e32a3c06580690e7201c49e08ba280e302a400f8a3080b30454547928108920d342b3847501de032c03880690e421cfc052875900b21274519405988ea0162052ca8f250211241a6856701de01c4034869b00b102465478449069a4a0407780690196231c03880070e7e029499a809101461a240538567022a09fc02cc40503fa268c4728058822b112417b81da814f0b644d8807a81231cfc54780a50e421d6439c8115012204a2045c08b014d04a654788c701964b64224834d02a2001c12f40a5951e11241a680f70e7204a405283ad214102960658a8f118e001c224928101de03dc094834d0e72156c03885c502760c1416780a482772a3c07b84490e721c8439f82f7015904a654787390e421cfc08ac2d9015903de07b82d903b503de5478449069a4a0490e83b681df0d3494f85890145032e54788c7000e11241a6873f07161a740d0829b03721b24a58869d07161bec14e829512f229a2038c069000e1a640388a3700e20e2c0038699053650dc03bc6c9296101c654784492502) (q (ReplayFast.packedGroup 6 0x3fe413d827921c643640748eb881bb020c34186cd01d2037424340a98e2a1c5c88580831c8e334c7ad87db0b1603cc34180a881e749641b385af294a195402384ff036e13f2054d10b0f1619546e88ed101d20a12035c71707a6427c565868321b201ac0548cd280d7194403590c906120c640f690f481531a0c86c83d31eb624642c5835706120c6416b870121ea0ab40d1825880d719b432386510d96432410493430fda4d14130835d076643d2000c17f096612bc25b82730ba200048eb91f923de3d141e9806b0aaa03cc84a80a908523d6c0308e5c81e7020c7a280fb0db645d407994910e3103ce1398841056246b413a8279238240d40dd8c2a815312bc7a284b323de12dc8fc817f015e174401980610e32210415891ad02063b8c227830918064652035c4af096647bc1e98f45096e47e48eb817f015e1fcc66981e91bb610a4323864b23c646547a2817f21d202a4896830903da01ac8d686ad22e900060bf84b3095e12ac13980010a9e06ac212841f1eae473c79b864b1c9a02a206cc68327ad00060798429096612bc05780b90a9e110c06c91cf239a0f4c66980371bb6191c00080630f224c141219343040a467c356916681b312ac25784b302fe078c325854f01b21c2447b40d98a9e036425584af0966078c72e871f0e36164a079c17f096612bc25b84ab0ba23d2c08291da801f05fc25984af096e12ac2e8800f01e63d2c88691db23f204167ab81e30a9e0f4c87480d9020a2b2c5d48f88820b1c4c9df83230ca503ce007817f096612dc05c827301e606e48fa91dd07a6076c3f98555020a425c0f2817f07a63d6c3f98555020a425c8bb81dd04e646c413c90390022304427b41dd8aaa3d540bf931503ba0c8c12641dda2ee191c8cc820504864c143c8805f03b904160418f5504e603ec99886db020a40e20edc4b70372477425991f5095609cc22081db01f64cc481c81eb020b45dc13d8279238a04148d841eb87a6020c17f92ad0d7a33c41068211258e49620edc1b9096e12cc8fa8273212e076c0f2c08d207203240eed35522b1076e25b81b9015e10a422091ed006e018c3cc889323f645dc31881db238a0ae43bd866a83b712dc25991f5010612ac4ad41b9888e05fc25984b7035647547a081a18a9e196c730410581da023a079c00f096e4444038c44701e64e6a007c4b3095e09cc0ed8071001e04148729103057204f486d819384ee09d47fd808d218504160578273020a43842238f5b0c8e194487390c503261ab48689343260a1e440d090df006e3a620d0d0e1091606e20c9d0e721c209cc9cd843521be25a424581a1090d0416255827305720414029c05303263fda0ead0bf21f2190498b9104832725a487c8447220a063e21a939a80a7111c721827304f609dc85f90d7041a02044208269031e014c0a9418fa20a43e40cc81e51265054e1e58a6d22c1041615c844707a638e432881050d0623b427b818f03ca15a40a9410587a60ae4139801112fe0d9c189810506bd063e86e82771ff9054e7fa827721a904160418b02801f01c40ed817f0966003c082818f26aa059478584470a9e05245b68153102d063e1e98149888e153c672410584e646dc8e882b9027a2ff44f6808d80960522007c07103b612cc2558105001e46fc04691ab0102030c07580e122a240cc1dc80c923c24f3c848408d84ee0216819807d0109003e041800f010b03849bc400f801e3bec0bf84ab04e617448118031031e0214341867f0cf2466c5fb81930346023484280c9227a03ac030855303a74bfc38c408d9df6020c05780b901f64f3c17f86bd083246e4101820b2302074c3ce808d08f6488c0e48e0a83a73a849828261072a1f9a0c9c975210a4a6489e80c982ce0322042c0852385063e8e1866d010b25fc8de84350f7e1e64449877f0e020d9c0e99258801f09cc2e882b9001e0214008897f24b20d9c81b902f0e020752042c085092207ac81583b926aa4042042c67f04e60f4c15c813d010602dc91181dd04ea02145fb8df3031e07ac81583b9202203ac0fc819307a907ae190825c831f40dc00d8053009e40bc0048e9b0f2202ec6f9859b03924b44803902b06ba063a042c27302924d6400d8eb501090776772901d0292006c042c0610e520532007c27307a604f4041817f015e02dc042827717ee46bc0ee867f0cf2050c91181a90882014c4678891001d06a60428bf704ee46a46788e9b0f2202ec0d485a301f610620d4c59b1dca50140e49126828702145fb8277006211ec245814323523a6c3c9934d011a068c66e8975224e06a42d141dda35e25fc92c83670e0246a40eac4351d361e6444981d38cd2191c6698f5b09d6176436a413d87a61a0c3ba803524b2011c1af410580e2076c08284470c96153c3524105a6aa05fc2598105088e153c3f980d91d1226ba082c17f0966041422381d50a9e33941dc81eb0fe63c6c7264105864205449688971020a24d2038c1db096612bc05c84ab0ba20774038817f25fe04f4669854f23ae47047a281d322aa0ee48f193cf06420eb484a835b00be1e4405d87ab225a0dd438c93cd0cfe35e402386d683a73d1413980610e32210415891ad03a609dc81a4061863a018209ed1cf03c647ba038c17f015e02e4255807123de3cdc2a7864b11ed01c60bf813d23ae3d14325807111ed) (ReplayFast.packedGroup 6 0x34ec5a08a35023e0ffc0068221184e2c1402a8bae801f214c62e8007001e53ec5e4401d9aae1e04660400f801e20cc4fe400fa53e025c39d83370e7200743c0800d1a762c141ff800f184d007665683ff284230340078c3c802b258c3c08980801f0eac34c80cb0ed635fc2fb400d8f02508469d400184e6003c0008015003a00fc259800d03a200a401c84472396063c8e9402982fe0046223854f029200a42ca8e60801b12cc00691bf00220214139827b04ee45c493191aa802312cc00691bf02fe09cc0088081005a40cc13d9171041a4c2c8a8802f0192424407d86bc805f474417f80c9212100b633d8841010203842f0401184e636d48d5827704ea40cc8b8804b26b21a547018a1b0e262a8a006c0af016e09cc0068efb002219b43418ee50f6209dc75a808d1be500467a98efb1e1e1c1c1399259002225fc6f9827b03521ab475a400d801a00b41b380831eb613b49bc402d86ce123c139801102fe00bc38b80d9005900be325817f0e32041c2aa814c805b2ff45fb82f511d1003633c867f0d0605fc25585d1001a2ff401883d3010600bc01640318cfe1a0c04180eb0066374427c402da336408c5fb8bfd227a03242d180fb279e013c8dc802d0416083c8c08031039221ea018d12903da0c2412e400d8cfe1a0c139800d0922023491189ed0392171c8108cd318221ee2017c66d02fe02dc25585d117fa00c481b802f091611b48178e9b0f2200cc8088035200e040ca4c82411dc500d680e8bf7154a168c9e789752056068c6ee4033810603ac030851d03a500be81b8bf704e6488c2cd81c9200e382c017902f0f163a6c03587910b4602ec55280f5031240440d19298806302bc05b85d104ee46bc0a19223039206a4705802f8882233a00ec0150002003c0bf84b3096e02bc25585d1006600c400e803503a247148ee8083005e456407580c2805f00bc08180fb225e2a9484b402f80a60c24191831d233200bc389865325fd00be041817f0e3224bc3118685005e3d6c8d884291805014e1e9808302fe09cc771814f225e1554552909726621b6c1684035803a12dc00080150ba212cc0bf8033001e09cc0e891dd058e074425b803109564a0402991fb29861b7c076817f006a01743788aaf07d22c7202ed22322ee171c393800d0e0247b42bc903880a70744076817f006a488c2cd80530b5e171c54b912f03f625d421491590af6425a029c0ed0de20bec0478e33046500d624684eb02f22abc7ad401d896e000400a85d1096605fc0198273002225fc00e83d303a247b48d8903904ee47141638035086a47ea01ac4ab08e613ac9cd401d8ba212ac25b84b302fe00cc00e83671eb613b475c40339b4e47547a084470341007600e803183a23d5200ec27324b626ac0bf931504e609aa00ac4b7002a44440388000802b00042598273002a440c223803f21c2007413984ab096600fc870803109ae1b7c0294031896609cc01f90e1220a01cc72180eb01c242bc7fb80c904ee412486b804f1082083413481530331007685f827b04ea3fdc86b89691082075200ac00104e600547ad8447007e439400e90db297a1b7c09e401d84e6064a00ac00102fe02bc05c82730ba2191c32880150066007488790cb006201740318791260a00d202ec429086a130424590fc806b4d0c12192b121b500c6725817f0ab21fcc21480630f224c149a180d921b5007632880010956174422387f30a8e00740758c6915260a9c77685ba803b09cc00780010ba205fc00a86510c8e02dc00e8031216900760198001001e05fc05b8273006238c4851801d01b2429200ec0af04e64d0c982879100c610d485689691fd2007413b90a68063059c019817f00be03243d6879103464c140068dcb1fda4d0c06c8fee802b192c1e9808304e600548778e3d208a111c38293310fe6151c36d80d912dd00561398015209a4cc47fd801d21ca09dc13d90db0d5a430a00ec273007d0056223801d0c56410c018800901c20052018c27304ee09ec82086ad207d007622387f30a8e192c1e9808304e64cc400e871f0e0a1b6c31580d9090d00761399331088e1fcc1e9801d00625294035805d0d0600d4a4f9259015209aa035c41905fe318202ec273007e121a018c44707a61dd40d6401d8916328a000c00f02fe12cc25784b7015e02e425582730ba200048769107220244341e9805d209600740358031006e3fe487d8495088614cc651401d87a6020c723827319a63d6c3ed85470b0e162c058870511e61b6c17b90c1144604c47fc801d04f24a8c86c40b1a1f6442c0418e4710824f3433f82b11af2436438080fd0db643049a5863112a62184054c19508cd01ae8858e4702fe191c32586510e0a43240f393050f22018c21484350fe643ec47982f70a55017625784b7221a12cc880910b1c8e05fc05780b9095609cc2e8803300ba01ac85880a90c8e192c32888f321921fcc0f38429042d02a61e98cd31eb61f6c479858b279a19fc1588d790b8a02a4251863901620f62054c9530caa00749f584fe80d744040b380dc80bb043c25784b7221a12cc880805d015e02e425582730ba201ac05490b10276037606e8cd31eb6162c48440dd8c8e1944864805f0fd6079a054c7150e2e00cc8858e4702fe09cc05486470ca243240f393050f22018c21a90fb0746430406e8367092a)))) (q (q (ReplayFast.packedGroup 6 0x1a840b7806b097a201a035c387003a006c01c803d02de2ac42658b46807b0e1c00e801b00721a8477b94cf247900e60408019004a3eac01c403b8e7208d200dc6a1003600ec01e8f690e3a103c16f87451642186c03540858c3e29ea01dc01b0d4200ec28f803d278a01ae30f82348077006c00e803b12da05bc350815f003625b40b7822d003a0e1c3a286a106f600e417381d7072e05849d9403b845a0e1c140837b0e2a44641e58039876615aa00dc01b223200e401d8a25007201963508b228077103c127840f049a1a8431f80d722321d14207871d15de3da416f870129c2277c2088a4d0216027c1b4930f00d500e600d9119007200ec029c4131d924a0201cc01b22320fac35080d70c7e00741c380390e6e0e5c617819102be494a01cc01b003a00e41d9801b061a184c35080d700ca103c7b4839700a602a401d4053832e091201dc01d260100e688c83eb0d42035c1c387450e3a48ac1bf8397185e042c38c401b803a1a8438a861b003621d40af801b00721d1438e861b0e261c5401d927f0e0250541c38c05072e065c06a80fd020600741fb84a3015218dc18a835117f60c2c29d90868077187c30d842280731c5400d9415070e301400e8191072e2824a7a401b870e1c54602801d0072225c01d801b072e53d201dc01d0072225c3a28c170c360e1c38a8c050c3e1a84779819124a6057c13e8b828073019400e8039076600ec05f82010e3a30ec577805306b22394594914280a7014c03ad29f0236173a029c61b0c3e1a8411a403b870e1c54602861b0e26103c35093650b82065c87483971ce203fa01cc7150c361d1438e855e803b0e1c350801d0e2a187c30d8c0500c201d411a401d803a00e438086a1070e00ec1a78bd70e762bac696808500a652ec915807529623d3401881a70161014e39d943500e6014a042c039069e1cec5eb86a1081e035c88c83870e8a1c743b58911012e52c45368f4d07a203841b9829880770074350803b00c217da01dd3b522321a840308c5a803b1c7461d8175007602e400e403b8e3a30ec38a803b282a16ac3b5403b8d420e1c38a8c05286a193c30d861f0e261dbc01d94b10f3e3d340cb82270c4d00763509119003a1b14521401da2320f743508039070e4d9400e809880e3156c038808507ce023c52a40858dbe021457640998e02027404c40b9918a232c1ba911c816f2bb49c68b0481632c7422d8164812751e4049404f94ca013a057c6a10c3a523c1328db510163cfa014c69900523d6c11a84171b6a28b454b8c868073032c01c40a9870e1d142e794a2814b188c3c48c110d7e1d0438d92810e7623b44f091090636111c37e40a18e02001c1a7873b124d02762ad9281047d02664c48b5315fe2d245bb81c115e5025e03080c2811f1b7c04e8a56811b032c003869913ee1c744a780a4810b0274574407b81a61bd2038cb410dbe027459f406d8c6e0d64077406b8e7603ba027c06b0e024004995804f0d3201b403883ef014101c60358cab009e2f5c210406d995601ac5eb800725661082027c06b0a0e1c7429c804f07ed01ae34c8c3900d6353c518406b8d32018461c841e80c31b244f78e2e809f013c003873f19a9017e3808b0680bb1c74197405582963b9a029c08123462662024c22b0c8900fe9528b0880730e1c699816b00a900a62128b6d25e628fc05f8672802b299c3b98458801b18bc3ad8007001a003c2148015046600cc4f180288067001c3b4873b00660c7c7a84033a5024ed42a5803880531d6c00680290852293c4169001006645ba017c73f0e3601245274015802a00ba019c3e3012d00a632c8028805f1d6c007802f0d3a0034214862f0066139c50f4033800e52c40198ac529621a744f880c315ca1bdc04c825504a201142ee4033a9621a74003873f1da227c4562825111de0a7449288bd07b100be01790a10eb6003c0068429000e1cec1a7831f006600e69da86c5139d00ce3ad800d16962d5c59981b516b100be00780330e7e04540d894a30b9e003c0d88bd70eb6003c34e80070c5e181437f80c3296205dc04a8a9f256e2494090829925fa18b4078802e80671d6c007869d001a10a4317803f006a02f407680e10dfe00e40d881290532014c97e873b005e00cc1414053807e1cfc3ad800f001a10a431780350d3a02f437f803901c204a407680070e361e0c39d802f256e00cc0808925031a0e6a025cd9b128e09c201fc75b001a003c214869d121e04545b64033863210a439f871b006626ba01cc42916d900d627a889f1c5d00ce1d5869d000e1cfc5eb81b114b6528c27a8a970b9e038414e94c700da03e2018c69b13e500be00e8a66805335543c08cbe803b001c7a8400f80f6003a006c07b001a003e6ac87811985003653388c714ce0d94007939b00521a6c34e8c5d001a354c3c08cbc801b007400389e3253e1ce4003800d17d62f94576802d17b9003694f873b066e1ce40068cbb195a327c647802d86861572014ca6706ca003c9cd8c5d253e1cec19b801d0e72001c0168029253e4a042ad873b066e1ce40038bc912c632b464789fd193e0b9465e86ff0eee508430b802f197d00363c0800c805b4a7c39d8337003a1ce414386c5000e00b45e48cbb197e32b44fe8c9f05ca1864a0e9421005f215c61e8af101ee3032016c00700531e04576800d9aa6) (q (ReplayFast.packedGroup 6 0x1d603a806f1ea501d63a787510e3e1d343908603074e2d0457681a3023201c4037862480e31c7c390812e80d70164676803f0e9a0e0403584f10dea3c4c037c07326f101ae1c0871b0281019613d85ac80bb1c24032806b1b7a156402e406b927a0162032c71b0e3e01946de854f0b25019601f8dad0ea21c6c38f874d0e4205c46cb80fb14464ab46c9829d1b4a09ec1a3405d8e361c7c11f405999da00fc4ed4029a7361c7c014856e80a71c7438d871f0e4206bc43683e50681014621e84331e65013e79784351ea501262b087d4807f1c0438d80490e3a1c8401f804f0cbd00fe024803f009f021c166403f8e361c8401f871d0e3e08cc11f85931d69012607480e50e361c8431b803f13461c6c39083591d02240c0b3804911f624aa026c71b167501260248e3c807f2bbc01f808725061c7439082330e360d644a18e8111aa07bc071403f95de00fc38e871b0e4210541759468807f0e0401f871d0e361c8432a9468809336c40ad8e80808f197c704403f8e36021c38e87210466015c4a1403b95b62d9201cc5c7031621aa014c5750691007e34e838f039e2f5c161809510b605da00dc8bd0099004e33b911d11be2274465400b8016004c08d8cf700361a6451682348027002c67b801b000e004c00f8b47099600a439c85fc803f002c67b801b000e004ca6784bd0e7200a200dc013003e152c940400b8036004c7a8803900161a644fb808d0e3a00ec3a181c5008e17141c8811d018e173473887290c42026200dcf51250200e4005869913ee023400d803b28ea1d0c06d94e1005100e6005808d00261a6439c80388077004c34c85fa8053004c18381690d3213d454b8bd88027002c01d869928ea00a467b928113ee01242c58013046a1c7430d803f11e501260148cf700161a640248667111e283c9c48c5f0a3d01260148cf700161a640248a0f00a64e22024c0292502002c34c8cf713ee00ec577808d0e3a012410f8b9f2566053419a82c5076201ec48e87450c3a1e2c145809d147a0f74331807080934a0401d800b28ea023434c8d5f009e321c73886d3152d00a601d800b011a51d434c80490f1e1e2c6439281088e1a64024878b0076002c046878f0c8a498c01440498076002c04683b328ea4d4c02e921f0076002c04683b328ea4d4c02e8563168e2f4402494c3051601644ca89eb00a208a40de856d131d017638e801f2502147c30d873b069e0bd447940498076002c2b19475168e02341d9935317a21874a61828b00b226544f5822917660124073871d07e628b4536845c80b305cc249873b11c23c92028d4c300162654a6089ea809f1a646af8645089a321a024c09b1b6a005a01dd2810016023434c86fb0dea12fc01d844d0f1e012201dc699001600ec37d804f0036033c005869913ee1c741fd93890c36122c0ce88f28037002c34c801b141e4e2428f858917a5006e34c86fb0016004c4fb808d0dea12fc38e801b0dba4a94a61878b0516027471d404f9ea200ee34c86fb1cca33dc01d804f00a21134051859107fa14cc343815102b1014634c86450c7a1c3479282fb0e75013e34c803b018a1bd467b86fb0016023425f858b0e760ebc02c8f2505f6147c066403b8d321bd437d800b011a00ec2c585890e76013c03c84972711013e3a486990126013c24b816124d254044bb94c2809f1a64042863c8077002c04686990dea33dc00f86fb097e00ec22680498f161b7201dccf716da007e09192808037002c04686990df61bd425f8173132a1b72009c01f256630e45168b828017002c30d92810c3e1a8401d806500a21642005c0130d4218fc005828f223206c43a5822b00363d4406b871d1ce21c6461c8a17186a22b200dce2b1ce1004e350863f00160a3c37d88292231002e350863f0456035c88c840f0e3a09cc009800b00361d0c0e280490e764a0402e814703fa02a42c88429089a3d34a2e804f00fe008403988d3055610c4035404f8e3a152428b40498d4218fc1158f5080371a8431f822b1ea2002c00986a122324a0400d8e710236113403a8b4719c2071c0ce401b80261cec0fe800b0d4218fc115812f2232051c940801b01ae103c38e806f0152032c4ff819f0272049403e80bd2376234c1d882ab0012413c8388f852112061c82e400b80261a8431f822b22321c7461c9001253e285c715936500160124670826d25021cec38885ff25da11dc299834f044e2acc0864049a23214bc940401b8d4218fc115871d1876012400d85c90b8605ea009c6a1002604fc02440138d422e9c04f80af1872013c45b874108ee0ec400940af8d4218fc1159217174e3d4404f80a90d4218fc88c871d1ce24a041f583970a92113409a8f4d08ee0b0c148819d0e321c14085867081531a8488c80d70e723482052c72b039501466ec8447168d00ee30d861f00750126350871d070e30ec05287150c3a301400d8007045633dc31484d3009201444c783b329810296350863f223208ac00d9479015e124c0a24065a53e40043508c3906aa1c747a8873b2502019430d80a50f1e289432680d7030a14a418d831f08ee004c38c4065a0024a7c032409d8e8251e45064039807217f204cd2810e76093c2a6834f07620cd2047c34f089101ae0048f8520ba266c838403d80c21cd404b4039897a02d4399401b80360e1c01e801d0072) (ReplayFast.packedGroup 6 0x2a3a00ac64f2961003e00a800f0d3a016c37980770df5005e00186c90039003e003808f002a0694001873f07560b7c413800f004e005c92d8369005216cc05540178756209c015928905be000c3fe8334801f0eac6ef8015034a209ca749289002e013c80780c301ca0b7c04680030e7e093c1358335157a167c00788c5003b0c5c215939a802b000c003803909d227c49cd88c7006a1a7400e80150a16222c37a80e10d4e41d402c8257043e015403189310cca240432c887080c7000c940921d0ed5015634e888b01c241d40018a8f06e600ba01ac03913e2005ca5f84e9074a018c01a80bf00aa005c59540558016005c001806b001a293c2108f5b07ae0152035c0070e7e166c119806b001e0764441400f83362014084800e80d7001c1b54063802e00e4274939b13e2133400189310cca0234480857714fe02240d9403980b600e202ed28108a60c9202dcde7000e00741c3860480732b2400c8023000e2a9c11c800b0d1d00ce34b893b0026022a007d273001d006e39c8003000e3d7c508401384424e3440c88131136208c169812a8013018c00940038d8a00244c1886f00121b1437c80070066008c00c823900e6030405e808300fa020403f800900361b1439f84f51366277402d891b00d64a049aa8003089a022c19d403380121b1437c84e90065002600d876907264ed4362800700662a3c00592810e721cec94f88c70ab60cdc9d180091282256437f8e5704661d4c01d8039025e525c7a88d45075617e45d6817d00ba01d43c0806c80eb2c3458785010a42217c40e88d5016e41dc307905e80731d4c0038393002e525c9e08d45007207340be810f00da1e0458688d5161e14040b68bcd07c22f0a036caed0b022c12004c6c500662a3c94f800b0c8e001c36f80810032008403e808300e60ce40988c4d11a641e484990992102002413c820702a900ce0198a8e803701e403a86750d364ed4003873f006601ec00d806d0d361d5c14781b10a3e021406084c30d01021634d94b10bee239c563407b8d8a1a6c03d406d8b4e01b203cc69b268101d634d86c500fa50d2031c22127021854052881300c64e32038c00706b10106286804080db1c0403640678e02019a037c701177d01ae380892080cb1c045c0406385d218da02ec113125101663a98ab8802732bc65b40018002004a02ac0010171014e0008aa880970004025405180020c42027c0010259013600084dc809300040884047800202b2022c001073d010600087c8807f000421f403d80022a7201bc0010a0900a6000927e803700049084015800230ea007c0010e31003641d800f0c16002c65e800d00290006000871d0ea21d34390801b008a08cc74e820d1541006e0148701000200fc3a7871d0ea21c6c3a687210036114c2288475053a12a432f88d10099006e00d81710e02000401f871d0ea21c6c3a687211d6a197c23a829c803700043a787510e3e1c84048874d007e1d4400d829d0e021c7438d8721008d00a60148701000200fc3a7871d0ea21c6c38f874d0e420e8402080b3053a0ab4038804680535374000401b88ea00064818001098e006c2148ced0dbe00fc3a7874d00520164278844708821bd401e804f006e3c5c7788e4128a603440b1807327fa1e643c6897b11623a1a01bc0370036016401f8f0300e613a46764037806e1d3c00084c719da006c02c84f1007e1d3437a804f085203440248062809f1d9447140498f3200a402c801b088e00f40248ced007e1d3400d86f50ca213c400084c7277501263c68ced007e1d3437a801b09e2000436f870b0e360cd40248ed31d8e01cc15188b10bd639dc139804e80931c2c19a8037003633b427584290dbe00fc38e8721054209cc02980510092008c00c8239154d01460b189711c7901263c68ced0dbe0344139870b066a00fc3a686f5003613c4000871b009222c4a338e31009f184464a8dd1002e1c0439140498e361c841a88f06807b33b401f874d0dea006c27880011ea601cc91d402999da00fc4ed80010aae006c676803f0e9e1d3438484f1007a1cca00dc049003652146de401b800200fc38e871f0052006c77d8f2f080a23d41e58da908f637cc54a88bd1c96388c0328eb48037006c0004029a73610d40008f5300371c6c38f854b0b1d000602a80012736017400d802880931c6c38f834a80530144027401b80aa0124000805d00b200fc3a7871d0ea21c7c3a6840509360f2c5638a95117a006c03580291be6388c06481811d2101ae75a81711c11015600094848093000438d871f009216647a7404980024e6c02e843d1eb1000602c844700b233b4000804900aa514a024c7090ab213ac38e871b0e3e01547a98f590092394202ac07309d101262a0804904760f943808d28800333b401f874d00b21bd422084f100d6017436f805500023bfc7988f591e423a6c3cc878d1162080474940558642384c9bc400199da016402e84f1007e1d3437a806f0ed600041008e82800333b436f805900ba01ac278803f0e9a1bd4037813708520cdc0f08075006e01e477d80d105463e9c000805480f333b402c84f100f2080474b407980ba33b401f805909d613c42148079040239f203cc03703c21b7c06882a31d3601543cc889303be1c7438d871f06520c0c2ed881f0cd501d622082011d0d01be03a806f28a5))) (q (ReplayFast.packedGroup 5 0x414c0ab8011213500360068a210f022c140c18a568007001434e86fb002a2a3c940806100060a540d88e34802b003c5479281118e000c3ff827104360132004c00f151e001434e86fb26aa002c4638001000e1cfc1c78e3714ca007c2888049046d001600286990016023403082c30d1e030a002c8c7000200340078aef0012005c00a8019003600144d18117003a1824582401da6661e041698c40803700ec4d18e1b05a6004c568933315ad006600394fc802b005c480800f118e19940038aef0029005e1618019002e2a3a00cc007036218140e740178d3a0184a58800100120284161873b0402001c71b8df721420e4c00c4009951e000c00d4001801e2bbc00180070002239ca1e8009003a005c15982c3004a01c400dd281253e162452740178002045400780a10002239ca1e873f0006010401885c30a12193c0038017067e1fdc034805129cd005e00085090006170c00b8cd30b7d005e00780010006239c003943d15de05f400b8359253e293a00bc73b00cd00060008a8e802b017c2bb80132425000605080010ea6000c39f873b002a0c6400b80470e724e5a00bc0a10e76005418c80030e7e17c4023401580021a7434c800f01421a4434d80030e7e4a24462803f12a2001c5778335059e00540028bef002e09bc58740178f02222469f811f14710056003801515da2fc43c08b0f11aa2c340168bc2802b00ec00a80131c3500562a28ad28013193c0614001803a002405080070002005c00a8605071e469c00d86ef25120e4c347805d0e76006600c8021026601cc09389a28037001c03e808106720a4a00bc00f0a064edc0d8850f0dde014c01b803d108d0006004800f0142140c00180070e7e4b6400b93b7263a231437789f109d2025c07082330b424a0439d80010632011200bc015000e08cc55640158012000c2748b6c80131bcc01485f112a200a42f886f30df6003c00a8503000e023415986a70006005c49886651202096c02b800900de057403240098f02017c0048576802f003c05085030df6005404680230c9e00a457085f10de6005c04b80df1bf6000c39f8591007e10a400d800715de08cc96c830918b6334c0158889004e44c47cc9009008644ca013c007160a2bb401981c302fa009c1de8b12805712844d181bf0f022c2a014c0a10c9e1bec0118dfb000e00540468aef00061dac0148319151e029c39c802e805308cc39d825b00ae235a013caed160a22249ab40258e76017c33280572426179c2bb40238c9e000c012931d084d005637d86f30142000c003801500fe008c0108083263a093c01385bd0b7e1d9438b93bc804f1d5c302801d8016) (q (ReplayFast.packedGroup 2 0x2c4a000c8c700760004547800b0cad00060078aef0002001c0018781159a2b8c0098b008007001c5768b0500262b5a000c00f000a231c00080070e7e1a7437d9355000638dc532801f00960022001c00f151e1cec94080050d3a1bec9aa8e650dea002c00080070e7e4bac00194c7248623944d1800d1f2a) (ReplayFast.packedGroup 0 0xff600041af877d0efe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40766 : (runProg 6 (evenMask 217) (s40766,get4 s40766 0) p40766).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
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
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h64 h76 h79 h84 h87 h96 h99 h112 h116 h123
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u35 := (R u99 Z1765 99)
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
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s40766 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3525,Z6919,(R u1 Z3 1)⟩,⟨(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112),(R (R Z4832 u76 76) u96 96),(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112),(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112)⟩,⟨Z1757,Z5423,Z1757,Z1757⟩,⟨Z2459,Z6104,Z2459,Z2459⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3759,(R Z7116 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1103,(R Z4980 u96 96),Z1103,Z1103⟩,⟨Z1931,(R Z5592 u96 96),Z1931,Z1931⟩,⟨Z2758,Z6310,Z2758,Z2758⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4152 u20 20) u84 84),Z7278,(R u65 Z422 65)⟩,⟨Z1336,(R (R (R Z5102 u20 20) u84 84) u96 96),Z1336,Z1336⟩,⟨(R u57 Z2086 57),(R Z5690 u112 112),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2946 57),Z6524,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z606,(R Z4624 u112 112),Z7584,Z606⟩,⟨Z1498,Z5206,Z1498,Z1498⟩,⟨Z2262,(R Z5851 u112 112),Z2262,Z2262⟩,⟨(R u64 (R u62 Z3280 62) 64),Z6743,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3574,Z6983,(R u65 Z28 65)⟩,⟨Z882,(R Z4858 u76 76),Z882,Z882⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5467,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u121 Z2542 121),Z6152,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z294,Z3818,Z7185,Z294⟩,⟨(R u7 Z1135 7),Z5019,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1972,(R (R Z5610 u96 96) u112 112),Z1972,Z1972⟩,⟨(R u126 Z2816 126),Z6356,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z476,Z4248,Z7315,Z476⟩,⟨Z1373,(R (R Z5127 u20 20) u84 84),Z1373,Z1373⟩,⟨(R (R Z2159 u46 46) u58 58),Z5751,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6590,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4738 u76 76) u96 96),Z7648,(R Z651 u79 79)⟩,⟨Z1574,Z5256,Z1574,Z1574⟩,⟨(R (R Z2316 u46 46) u61 61),Z5970,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3375,Z6785,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3670,Z7041,(R u65 Z62 65)⟩,⟨(R Z938 u20 20),(R (R Z4888 u76 76) u112 112),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u99 Z1845 99),(R Z5515 u96 96),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R Z2610 u116 116),Z6202,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u71 Z326 71),(R Z3976 u76 76),Z7210,(R u71 Z326 71)⟩,⟨(R Z1207 u20 20),Z5052,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z5628 u96 96),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨Z2853,Z6408,Z2853,Z2853⟩⟩,⟨⟨Z515,Z4340,Z7449,Z515⟩,⟨Z1401,(R (R (R Z5150 u20 20) u84 84) u112 112),Z1401,Z1401⟩,⟨Z2196,(R Z5797 u112 112),Z2196,Z2196⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6670,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z696,(R (R (R Z4757 u20 20) u76 76) u84 84),Z7723,Z696⟩,⟨(R u64 Z1626 64),(R Z5340 u96 96),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2347,Z6020,Z2347,Z2347⟩,⟨Z3430,Z6874,Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z163,Z3716,Z7070,Z163⟩,⟨Z1049,Z4936,Z1049,Z1049⟩,⟨Z1893,Z5562,Z1893,Z1893⟩,⟨Z2678,Z6252,Z2678,Z2678⟩⟩,⟨⟨(R u71 Z364 71),Z4068,Z7242,(R u71 Z364 71)⟩,⟨(R u121 Z1276 121),(R (R Z5073 u20 20) u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2055,(R Z5644 u96 96),Z2055,Z2055⟩,⟨Z2884,Z6472,Z2884,Z2884⟩⟩,⟨⟨Z554,(R Z4436 u96 96),Z7518,Z554⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z5172 u20 20) u84 84) u112 112),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2245,Z5831,Z2245,Z2245⟩,⟨(R u64 Z3221 64),(R Z6712 u116 116),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4792 u76 76) u112 112),Z7783,(R u7 Z725 7)⟩,⟨Z1724,Z5371,Z1724,Z1724⟩,⟨Z2415,Z6060,Z2415,Z2415⟩,⟨Z3471,Z6898,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3546,Z6932,(R u1 Z7 1)⟩,⟨(R u1 Z823 1),(R (R Z4837 u76 76) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1761,(R Z5431 u96 96),Z1761,Z1761⟩,⟨(R u64 Z2464 64),Z6114,(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨Z267,Z3778,(R Z7143 u116 116),Z267⟩,⟨Z1108,(R (R Z4984 u96 96) u112 112),Z1108,Z1108⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5597 u96 96),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2767,Z6326,Z2767,Z2767⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4164 u20 20) u84 84) u112 112),Z7284,(R u65 Z430 65)⟩,⟨Z1341,(R (R (R Z5115 u20 20) u84 84) u96 96),Z1341,Z1341⟩,⟨(R u121 Z2115 121),Z5699,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2952 121),Z6538,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z621,(R Z4651 u112 112),Z7592,Z621⟩,⟨(R u126 Z1536 126),Z5224,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2271,Z5861,Z2271,Z2271⟩,⟨Z3322,Z6753,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3596,Z6997,(R u65 Z32 65)⟩,⟨Z899,(R Z4866 u76 76),Z899,Z899⟩,⟨Z1818,Z5487,Z1818,Z1818⟩,⟨(R u121 Z2550 121),(R Z6164 u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z298,Z3825,Z7192,Z298⟩,⟨(R u7 Z1143 7),(R Z5036 u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1976,(R Z5615 u96 96),Z1976,Z1976⟩,⟨Z2826,Z6368,Z2826,Z2826⟩⟩,⟨⟨Z486,(R Z4264 u96 96),Z7349,Z486⟩,⟨Z1381,(R (R Z5133 u20 20) u84 84),Z1381,Z1381⟩,⟨Z2164,Z5759,Z2164,Z2164⟩,⟨(R u57 Z3031 57),Z6600,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z657,(R Z4742 u76 76),Z7663,Z657⟩,⟨Z1579,Z5271,Z1579,Z1579⟩,⟨Z2323,Z5980,Z2323,Z2323⟩,⟨Z3382,Z6794,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3679,Z7047,(R u65 Z66 65)⟩,⟨Z943,(R Z4903 u76 76),Z943,Z943⟩,⟨(R u99 Z1851 99),(R Z5520 u96 96),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2620,Z6216,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z336 7),(R Z3992 u76 76),Z7222,(R u7 Z336 7)⟩,⟨(R (R Z1231 u84 84) u87 87),Z5056,(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R (R Z5632 u96 96) u112 112),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨Z2859,Z6416,Z2859,Z2859⟩⟩,⟨⟨Z535,(R Z4372 u96 96),Z7463,Z535⟩,⟨Z1410,(R (R Z5155 u20 20) u84 84),Z1410,Z1410⟩,⟨Z2219,(R Z5801 u112 112),Z2219,Z2219⟩,⟨(R u126 Z3198 126),(R Z6682 u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z702,(R (R (R Z4762 u20 20) u76 76) u84 84),Z7738,Z702⟩,⟨(R u1 Z1668 1),(R Z5344 u96 96),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u126 Z2391 126),Z6032,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3441,Z6885,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z3732,Z7074,(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R Z1070 u87 87),Z4950,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1899,(R Z5569 u112 112),Z1899,Z1899⟩,⟨(R Z2691 u20 20),Z6272,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u71 Z368 71),Z4088,Z7247,(R u71 Z368 71)⟩,⟨Z1288,(R (R Z5079 u20 20) u84 84),Z1288,Z1288⟩,⟨Z2062,(R Z5648 u96 96),Z2062,Z2062⟩,⟨(R u64 Z2896 64),Z6484,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨Z558,(R Z4464 u96 96),Z7527,Z558⟩,⟨Z1475,(R (R (R Z5176 u20 20) u84 84) u112 112),Z1475,Z1475⟩,⟨Z2249,Z5837,Z2249,Z2249⟩,⟨(R (R Z3259 u123 123) u128 128),Z6720,(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨Z771,(R Z4802 u76 76),(R Z7810 u116 116),Z771⟩,⟨Z1740,Z5380,Z1740,Z1740⟩,⟨Z2425,Z6070,Z2425,Z2425⟩,⟨Z3489,Z6902,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3551,Z6942,(R u1 Z15 1)⟩,⟨(R u65 Z847 65),(R (R Z4842 u76 76) u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u99 Z1794 99),(R Z5437 u96 96),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R Z2476 u46 46),Z6126,(R Z2476 u46 46),(R Z2476 u46 46)⟩⟩,⟨⟨Z271,Z3795,Z7159,Z271⟩,⟨Z1114,(R Z4990 u96 96),Z1114,Z1114⟩,⟨Z1954,(R (R Z5601 u96 96) u112 112),Z1954,Z1954⟩,⟨(R u126 Z2800 126),Z6334,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z450,(R (R Z4184 u20 20) u84 84),Z7289,Z450⟩,⟨Z1352,(R (R (R Z5119 u20 20) u84 84) u96 96),Z1352,Z1352⟩,⟨(R u121 Z2123 121),Z5711,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2960 121),Z6558,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z631,(R Z4665 u112 112),Z7596,Z631⟩,⟨(R Z1547 u96 96),(R Z5236 u96 96),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R (R Z2290 u76 76) u112 112),Z5872,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3351,(R Z6762 u116 116),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3611,Z7015,(R u1 Z36 1)⟩,⟨(R Z911 u84 84),(R Z4874 u76 76),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1832,(R Z5492 u112 112),Z1832,Z1832⟩,⟨Z2576,Z6174,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z308 7),Z3840,Z7197,(R u7 Z308 7)⟩,⟨(R u7 Z1149 7),(R Z5041 u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1987 7),(R Z5619 u96 96),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2836,Z6382,Z2836,Z2836⟩⟩,⟨⟨(R Z490 u76 76),Z4284,Z7398,(R Z490 u76 76)⟩,⟨(R Z1391 u123 123),(R (R Z5139 u20 20) u84 84),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2175,(R Z5772 u112 112),Z2175,Z2175⟩,⟨Z3071,Z6618,Z3071,Z3071⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4749 u76 76),Z7684,(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),(R Z5296 u112 112),(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨Z2332,Z5990,Z2332,Z2332⟩,⟨Z3388,Z6818,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3692,Z7052,(R u65 Z70 65)⟩,⟨(R (R Z967 u67 67) u84 84),(R (R Z4909 u20 20) u84 84),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1859,Z5534,Z1859,Z1859⟩,⟨(R u99 Z2658 99),(R Z6226 u116 116),(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4008 u76 76),Z7227,(R u7 Z340 7)⟩,⟨(R u57 Z1239 57),(R (R Z5063 u20 20) u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2038,(R (R Z5636 u96 96) u112 112),Z2038,Z2038⟩,⟨Z2868,Z6440,Z2868,Z2868⟩⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),Z4392,Z7475,(R (R (R Z544 u67 67) u76 76) u79 79)⟩,⟨(R (R Z1442 u84 84) u96 96),(R (R Z5161 u20 20) u84 84),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u99 Z2226 99),Z5816,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R u126 Z3206 126),Z6692,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4769 u76 76),Z7755,(R u7 Z710 7)⟩,⟨(R u65 Z1695 65),(R Z5349 u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2401,Z6040,Z2401,Z2401⟩,⟨Z3447,Z6889,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z3738,(R Z7080 u116 116),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R Z1075 u87 87),Z4962,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z1919,Z5581,Z1919,Z1919⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6288 u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z387,Z4107,Z7254,Z387⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5085 u20 20) u84 84),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2075,(R Z5652 u96 96),Z2075,Z2075⟩,⟨Z2920,Z6502,Z2920,Z2920⟩⟩,⟨⟨Z562,(R Z4528 u112 112),Z7553,Z562⟩,⟨Z1481,(R (R Z5181 u20 20) u84 84),Z1481,Z1481⟩,⟨Z2254,(R Z5842 u112 112),Z2254,Z2254⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6731,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z779,(R (R Z4813 u76 76) u96 96),Z7836,Z779⟩,⟨Z1749,(R Z5399 u112 112),Z1749,Z1749⟩,⟨Z2439,Z6084,Z2439,Z2439⟩,⟨Z3503,Z6906,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3568,Z6961,(R u65 Z20 65)⟩,⟨(R u65 Z854 65),(R (R Z4852 u76 76) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u99 Z1803 99),(R Z5442 u96 96),(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨(R u57 Z2518 57),Z6136,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z289,Z3805,(R Z7172 u116 116),Z289⟩,⟨Z1126,(R Z5005 u112 112),Z1126,Z1126⟩,⟨Z1962,(R Z5606 u96 96),Z1962,Z1962⟩,⟨(R u126 Z2809 126),(R Z6344 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z459,(R Z4204 u96 96),Z7294,Z459⟩,⟨Z1368,(R (R (R Z5123 u20 20) u84 84) u96 96),Z1368,Z1368⟩,⟨Z2131,(R Z5735 u112 112),Z2131,Z2131⟩,⟨(R (R u121 Z2964 121) u123 123),Z6572,(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩⟩,⟨⟨(R Z646 u79 79),Z4716,Z7629,(R Z646 u79 79)⟩,⟨Z1558,(R Z5243 u96 96),Z1558,Z1558⟩,⟨(R (R Z2294 u76 76) u112 112),Z5960,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3357,Z6779,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3633,Z7033,(R u1 Z40 1)⟩,⟨Z915,(R (R Z4883 u76 76) u112 112),Z915,Z915⟩,⟨Z1836,(R Z5511 u96 96),Z1836,Z1836⟩,⟨Z2593,Z6188,Z2593,Z2593⟩⟩,⟨⟨(R u7 Z316 7),Z3866,Z7203,(R u7 Z316 7)⟩,⟨Z1197,Z5045,Z1197,Z1197⟩,⟨(R u71 Z2007 71),(R Z5624 u96 96),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2849,Z6392,Z2849,Z2849⟩⟩,⟨⟨Z499,Z4313,Z7413,Z499⟩,⟨Z1395,(R (R Z5145 u20 20) u84 84),Z1395,Z1395⟩,⟨Z2186,Z5788,Z2186,Z2186⟩,⟨(R (R (R Z3118 u116 116) u123 123) u128 128),Z6656,(R (R (R Z3118 u116 116) u123 123) u128 128),(R (R (R Z3118 u116 116) u123 123) u128 128)⟩⟩,⟨⟨Z682,(R (R (R Z4753 u20 20) u76 76) u84 84),Z7701,Z682⟩,⟨Z1614,Z5312,Z1614,Z1614⟩,⟨Z2342,Z6008,Z2342,Z2342⟩,⟨Z3424,Z6858,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3710,Z7056,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1030,(R Z4924 u96 96),Z1030,Z1030⟩,⟨Z1876,(R Z5544 u112 112),Z1876,Z1876⟩,⟨Z2669,Z6238,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4052 u20 20) u84 84),Z7233,(R u7 Z344 7)⟩,⟨(R u121 Z1268 121),(R (R Z5067 u20 20) u84 84),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2047,(R Z5640 u96 96),Z2047,Z2047⟩,⟨(R Z2875 u87 87),Z6452,(R Z2875 u87 87),(R Z2875 u87 87)⟩⟩,⟨⟨Z549,Z4408,Z7485,Z549⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R Z5167 u20 20) u84 84),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R Z2238 u123 123),(R Z5820 u112 112),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z6702 u116 116),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4782 u76 76),(R Z7761 u116 116),(R u7 Z719 7)⟩,⟨(R u65 Z1703 65),(R Z5356 u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2407,Z6048,Z2407,Z2407⟩,⟨Z3456,Z6893,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3754,(R Z7093 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,Z4971,Z1082,Z1082⟩,⟨Z1923,(R Z5587 u96 96),Z1923,Z1923⟩,⟨Z2748,Z6300,Z2748,Z2748⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4132 u20 20) u84 84),Z7266,(R u1 Z405 1)⟩,⟨Z1322,(R (R Z5092 u20 20) u84 84),Z1322,Z1322⟩,⟨(R Z2080 u112 112),(R Z5673 u112 112),(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R (R Z2929 u116 116) u128 128),Z6516,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z566,Z4567,Z7568,Z566⟩,⟨Z1490,(R (R Z5189 u20 20) u84 84),Z1490,Z1490⟩,⟨Z2258,(R Z5847 u112 112),Z2258,Z2258⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6737,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R (R (R Z805 u76 76) u79 79) u96 96),(R (R Z4828 u76 76) u96 96),Z7845,(R (R (R Z805 u76 76) u79 79) u96 96)⟩,⟨Z1753,Z5414,Z1753,Z1753⟩,⟨(R (R Z2450 u79 79) u112 112),(R Z6094 u116 116),(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3519,Z6912,Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3527,Z6920,(R u1 Z4 1)⟩,⟨Z811,(R (R Z4834 u76 76) u96 96),Z811,Z811⟩,⟨Z1758,Z5427,Z1758,Z1758⟩,⟨Z2461,Z6108,Z2461,Z2461⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3760,Z7123,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1104,(R Z4981 u96 96),Z1104,Z1104⟩,⟨Z1937,(R Z5594 u96 96),Z1937,Z1937⟩,⟨Z2761,Z6314,Z2761,Z2761⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4160 u20 20) u84 84),Z7279,(R u65 Z424 65)⟩,⟨Z1337,(R (R Z5107 u20 20) u84 84),Z1337,Z1337⟩,⟨(R u57 Z2089 57),(R Z5691 u112 112),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2947 57),(R Z6526 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z609,Z4636,Z7588,Z609⟩,⟨Z1499,Z5212,Z1499,Z1499⟩,⟨Z2264,(R Z5852 u112 112),Z2264,Z2264⟩,⟨Z3318,Z6745,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3589,Z6988,(R u65 Z29 65)⟩,⟨(R Z885 u20 20),(R Z4859 u76 76),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u99 (R Z1815 u67 67) 99),Z5471,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R u121 Z2544 121),Z6154,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z295,Z3821,Z7189,Z295⟩,⟨(R u7 Z1137 7),Z5028,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1973,(R Z5611 u96 96),Z1973,Z1973⟩,⟨(R u126 Z2818 126),Z6360,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z483,Z4256,(R Z7318 u116 116),Z483⟩,⟨Z1375,(R (R Z5128 u20 20) u84 84),Z1375,Z1375⟩,⟨(R Z2160 u58 58),Z5752,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u57 Z3021 57),Z6592,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z652,(R Z4739 u76 76),(R Z7650 u116 116),Z652⟩,⟨Z1576,Z5260,Z1576,Z1576⟩,⟨(R (R Z2318 u46 46) u61 61),Z5972,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3376,Z6788,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3674,Z7042,(R u65 Z63 65)⟩,⟨(R Z940 u20 20),(R Z4893 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u99 Z1846 99),(R Z5517 u96 96),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2611,Z6210,Z2611,Z2611⟩⟩,⟨⟨(R (R (R u71 (R Z333 u67 67) 71) u79 79) u87 87),(R (R (R Z3979 u20 20) u76 76) u84 84),Z7211,(R (R (R u71 (R Z333 u67 67) 71) u79 79) u87 87)⟩,⟨Z1224,Z5053,Z1224,Z1224⟩,⟨(R u71 Z2018 71),(R Z5629 u96 96),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2854,Z6410,Z2854,Z2854⟩⟩,⟨⟨Z517,(R Z4344 u112 112),Z7450,Z517⟩,⟨Z1404,(R (R Z5151 u20 20) u84 84),Z1404,Z1404⟩,⟨(R Z2210 u35 35),(R Z5798 u112 112),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6672,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z699,(R (R (R Z4758 u20 20) u76 76) u84 84),(R Z7728 u116 116),Z699⟩,⟨(R Z1627 u30 30),(R Z5341 u96 96),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u126 Z2380 126),(R Z6022 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3433,(R Z6876 u116 116),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3719,Z7071,(R Z164 u20 20)⟩,⟨Z1054,(R Z4939 u96 96),Z1054,Z1054⟩,⟨Z1894,Z5563,Z1894,Z1894⟩,⟨Z2680,Z6254,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z365 71),(R Z4072 u96 96),Z7243,(R u71 Z365 71)⟩,⟨(R u121 Z1277 121),(R (R (R Z5075 u20 20) u84 84) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2056,(R Z5645 u96 96),Z2056,Z2056⟩,⟨Z2885,Z6476,Z2885,Z2885⟩⟩,⟨⟨Z555,(R Z4440 u96 96),(R Z7520 u116 116),Z555⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R Z5173 u20 20) u84 84) u112 112),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2246,Z5832,Z2246,Z2246⟩,⟨Z3231,Z6713,Z3231,Z3231⟩⟩,⟨⟨Z758,(R Z4797 u76 76),Z7787,Z758⟩,⟨Z1726,Z5372,Z1726,Z1726⟩,⟨Z2422,Z6062,Z2422,Z2422⟩,⟨Z3472,(R Z6899 u116 116),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3547,Z6934,(R u1 Z11 1)⟩,⟨(R u65 Z840 65),(R Z4838 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1762,(R Z5432 u96 96),Z1762,Z1762⟩,⟨(R u64 Z2471 64),Z6118,(R u64 Z2471 64),(R u64 Z2471 64)⟩⟩,⟨⟨Z268,Z3780,Z7146,Z268⟩,⟨Z1109,(R Z4985 u96 96),Z1109,Z1109⟩,⟨Z1951,(R Z5598 u96 96),Z1951,Z1951⟩,⟨Z2769,Z6328,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4177 u20 20) u84 84),(R Z7285 u116 116),(R u65 Z431 65)⟩,⟨Z1346,(R (R (R Z5116 u20 20) u84 84) u96 96),Z1346,Z1346⟩,⟨(R u121 Z2117 121),Z5700,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2953 121),Z6546,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z623,(R Z4659 u112 112),Z7593,Z623⟩,⟨(R u126 Z1544 126),Z5227,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2276,Z5865,Z2276,Z2276⟩,⟨Z3323,Z6754,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3606,Z7005,(R u65 Z33 65)⟩,⟨Z908,(R Z4867 u76 76),Z908,Z908⟩,⟨Z1829,(R Z5488 u112 112),Z1829,Z1829⟩,⟨(R u121 Z2551 121),Z6166,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z304 7),Z3830,Z7193,(R u7 Z304 7)⟩,⟨(R u7 Z1145 7),(R Z5038 u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1977,(R Z5616 u96 96),Z1977,Z1977⟩,⟨Z2827,Z6370,Z2827,Z2827⟩⟩,⟨⟨(R Z487 u76 76),Z4272,Z7367,(R Z487 u76 76)⟩,⟨Z1384,(R (R Z5135 u20 20) u84 84),Z1384,Z1384⟩,⟨Z2166,(R Z5769 u112 112),Z2166,Z2166⟩,⟨(R u57 Z3032 57),Z6608,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z663,(R (R Z4744 u76 76) u112 112),Z7674,Z663⟩,⟨Z1592,Z5272,Z1592,Z1592⟩,⟨Z2325,Z5984,Z2325,Z2325⟩,⟨Z3384,Z6795,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3689,Z7048,(R u65 Z67 65)⟩,⟨Z958,(R (R Z4905 u20 20) u84 84),Z958,Z958⟩,⟨(R u99 Z1853 99),Z5524,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u99 Z2651 99),Z6218,(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨(R u7 Z337 7),(R Z3996 u76 76),Z7223,(R u7 Z337 7)⟩,⟨(R (R Z1232 u87 87) u96 96),(R (R Z5059 u20 20) u84 84),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨(R u71 Z2023 71),(R (R Z5633 u96 96) u112 112),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2862,Z6428,Z2862,Z2862⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),Z4380,Z7465,(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨Z1413,(R (R Z5157 u20 20) u84 84),Z1413,Z1413⟩,⟨(R u99 Z2220 99),Z5805,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨(R u126 Z3199 126),Z6686,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z703,(R (R (R Z4764 u20 20) u76 76) u84 84),Z7742,Z703⟩,⟨(R u99 (R u65 Z1689 65) 99),(R (R Z5345 u96 96) u112 112),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u126 Z2393 126),Z6034,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3443,Z6886,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z3733,Z7076,(R (R Z189 u67 67) u76 76)⟩,⟨(R Z1072 u87 87),(R Z4953 u96 96),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨Z1902,(R Z5570 u112 112),Z1902,Z1902⟩,⟨(R Z2692 u20 20),Z6276,(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨(R u71 Z369 71),Z4092,Z7251,(R u71 Z369 71)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5080 u20 20) u84 84),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2068,(R Z5649 u96 96),Z2068,Z2068⟩,⟨Z2897,(R Z6488 u116 116),Z2897,Z2897⟩⟩,⟨⟨Z559,(R Z4467 u96 96),Z7528,Z559⟩,⟨Z1476,(R (R (R Z5177 u20 20) u84 84) u112 112),Z1476,Z1476⟩,⟨Z2250,(R Z5838 u112 112),Z2250,Z2250⟩,⟨(R (R Z3260 u123 123) u128 128),Z6723,(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩⟩,⟨⟨Z774,(R (R Z4806 u76 76) u112 112),(R Z7813 u116 116),Z774⟩,⟨Z1741,Z5382,Z1741,Z1741⟩,⟨Z2426,Z6078,Z2426,Z2426⟩,⟨Z3498,Z6903,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3563,(R Z6944 u116 116),(R u1 Z16 1)⟩,⟨(R u65 Z849 65),(R Z4846 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u99 Z1797 99),(R Z5439 u96 96),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2507,Z6128,Z2507,Z2507⟩⟩,⟨⟨Z286,Z3799,(R Z7161 u116 116),Z286⟩,⟨Z1123,(R Z4995 u112 112),Z1123,Z1123⟩,⟨Z1955,(R Z5602 u96 96),Z1955,Z1955⟩,⟨(R u126 Z2803 126),Z6338,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z452,(R (R Z4188 u20 20) u84 84),Z7291,Z452⟩,⟨Z1358,(R (R (R (R Z5120 u20 20) u84 84) u96 96) u112 112),Z1358,Z1358⟩,⟨(R u121 Z2125 121),Z5723,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2961 121),(R Z6562 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z632,(R Z4667 u112 112),Z7602,Z632⟩,⟨Z1553,(R Z5237 u96 96),Z1553,Z1553⟩,⟨(R (R Z2291 u76 76) u112 112),Z5954,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3352,Z6763,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3613,Z7023,(R u1 Z37 1)⟩,⟨(R Z912 u84 84),(R Z4875 u76 76),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1833,(R Z5493 u112 112),Z1833,Z1833⟩,⟨(R (R Z2581 u54 54) u58 58),Z6176,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z310 7),Z3841,Z7198,(R u7 Z310 7)⟩,⟨Z1182,Z5042,Z1182,Z1182⟩,⟨(R u7 Z1992 7),(R Z5621 u96 96),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2839,Z6384,Z2839,Z2839⟩⟩,⟨⟨Z491,(R Z4288 u112 112),Z7399,Z491⟩,⟨(R Z1392 u123 123),(R (R Z5140 u20 20) u84 84),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2177,(R Z5773 u112 112),Z2177,Z2177⟩,⟨(R u64 Z3088 64),(R Z6622 u116 116),(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4750 u76 76),Z7691,(R (R Z678 u30 30) u46 46)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),(R Z5297 u112 112),(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨Z2334,Z5992,Z2334,Z2334⟩,⟨Z3390,Z6844,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3694,Z7053,(R u65 Z71 65)⟩,⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R (R Z4911 u20 20) u84 84),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z1862,Z5539,Z1862,Z1862⟩,⟨(R (R Z2661 u116 116) u123 123),Z6230,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4012 u76 76),Z7228,(R u7 Z341 7)⟩,⟨(R u57 Z1242 57),(R (R Z5064 u20 20) u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2041,(R (R Z5637 u96 96) u112 112),Z2041,Z2041⟩,⟨Z2872,(R Z6442 u116 116),Z2872,Z2872⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R Z4395 u112 112),(R Z7477 u116 116),(R (R Z545 u67 67) u79 79)⟩,⟨(R (R Z1443 u76 76) u96 96),(R (R Z5163 u20 20) u84 84),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨Z2228,(R Z5817 u112 112),Z2228,Z2228⟩,⟨(R u126 Z3207 126),(R Z6694 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4771 u76 76) u96 96),(R Z7757 u116 116),(R u7 Z713 7)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5350 u96 96),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2402,Z6042,Z2402,Z2402⟩,⟨Z3449,Z6890,Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z194,Z3750,Z7084,Z194⟩,⟨Z1076,Z4964,Z1076,Z1076⟩,⟨Z1920,Z5583,Z1920,Z1920⟩,⟨(R (R Z2741 u54 54) u61 61),Z6292,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4124 u20 20) u84 84),Z7256,(R u1 Z389 1)⟩,⟨Z1315,(R (R Z5086 u20 20) u84 84),Z1315,Z1315⟩,⟨(R Z2077 u112 112),Z5660,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R (R Z2925 u116 116) u128 128),Z6504,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨Z563,Z4532,Z7554,Z563⟩,⟨Z1484,(R (R Z5184 u20 20) u84 84),Z1484,Z1484⟩,⟨Z2255,(R Z5843 u112 112),Z2255,Z2255⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6732,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z780,(R Z4825 u76 76),Z7837,Z780⟩,⟨Z1750,(R Z5400 u112 112),Z1750,Z1750⟩,⟨Z2441,Z6086,Z2441,Z2441⟩,⟨Z3505,Z6907,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3569,Z6974,(R u65 Z21 65)⟩,⟨(R u65 Z856 65),(R Z4853 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u99 Z1805 99),Z5453,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u121 Z2535 121),Z6138,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z291,Z3806,Z7173,Z291⟩,⟨Z1127,Z5008,Z1127,Z1127⟩,⟨Z1963,(R Z5607 u96 96),Z1963,Z1963⟩,⟨(R u126 Z2812 126),Z6348,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z462,Z4212,Z7295,Z462⟩,⟨Z1369,(R (R (R Z5124 u20 20) u84 84) u96 96),Z1369,Z1369⟩,⟨Z2136,(R Z5736 u112 112),Z2136,Z2136⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6578,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z647 u79 79),(R (R (R Z4733 u20 20) u76 76) u84 84),Z7639,(R Z647 u79 79)⟩,⟨Z1560,(R Z5245 u96 96),Z1560,Z1560⟩,⟨Z2295,Z5962,Z2295,Z2295⟩,⟨Z3359,Z6782,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3658,Z7037,(R u1 Z41 1)⟩,⟨(R Z916 u84 84),(R (R Z4885 u76 76) u112 112),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1837,(R Z5512 u96 96),Z1837,Z1837⟩,⟨Z2596,Z6192,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z317 7),Z3868,Z7204,(R u7 Z317 7)⟩,⟨(R Z1203 u20 20),Z5046,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u99 (R u71 Z2010 71) 99),(R (R Z5625 u96 96) u112 112),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨Z2850,Z6398,Z2850,Z2850⟩⟩,⟨⟨Z503,Z4316,Z7418,Z503⟩,⟨Z1397,(R (R Z5146 u20 20) u84 84),Z1397,Z1397⟩,⟨Z2187,(R Z5789 u112 112),Z2187,Z2187⟩,⟨(R (R (R Z3119 u116 116) u123 123) u128 128),Z6660,(R (R (R Z3119 u116 116) u123 123) u128 128),(R (R (R Z3119 u116 116) u123 123) u128 128)⟩⟩,⟨⟨Z683,(R (R (R Z4754 u20 20) u76 76) u84 84),Z7702,Z683⟩,⟨(R u64 Z1615 64),(R Z5327 u96 96),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2344,Z6012,Z2344,Z2344⟩,⟨Z3425,Z6859,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3712,Z7059,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1032,Z4926,Z1032,Z1032⟩,⟨Z1879,Z5551,Z1879,Z1879⟩,⟨Z2671,Z6240,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z361 71),Z4059,Z7234,(R u71 Z361 71)⟩,⟨(R u121 Z1270 121),(R (R Z5070 u20 20) u84 84),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2052,(R Z5641 u96 96),Z2052,Z2052⟩,⟨(R Z2876 u87 87),Z6454,(R Z2876 u87 87),(R Z2876 u87 87)⟩⟩,⟨⟨Z551,Z4420,Z7491,Z551⟩,⟨Z1447,(R (R Z5168 u20 20) u84 84),Z1447,Z1447⟩,⟨Z2242,(R Z5821 u112 112),Z2242,Z2242⟩,⟨Z3211,(R Z6704 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u7 Z720 7),(R Z4784 u76 76),Z7762,(R u7 Z720 7)⟩,⟨(R u65 Z1704 65),Z5361,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2409,Z6052,Z2409,Z2409⟩,⟨Z3458,Z6895,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3756,Z7097,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,(R Z4972 u112 112),Z1088,Z1088⟩,⟨Z1924,(R Z5589 u96 96),Z1924,Z1924⟩,⟨Z2749,Z6304,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4136 u20 20) u84 84),Z7267,(R u65 Z415 65)⟩,⟨Z1325,(R (R (R Z5095 u20 20) u84 84) u112 112),Z1325,Z1325⟩,⟨(R Z2081 u112 112),Z5678,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R (R Z2930 u116 116) u128 128),Z6518,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨Z569,Z4575,Z7572,Z569⟩,⟨Z1495,(R (R Z5190 u20 20) u84 84),Z1495,Z1495⟩,⟨Z2259,(R Z5848 u112 112),Z2259,Z2259⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6738,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R (R (R Z806 u76 76) u79 79) u112 112),(R (R Z4829 u76 76) u96 96),(R Z7851 u116 116),(R (R (R Z806 u76 76) u79 79) u112 112)⟩,⟨Z1754,Z5417,Z1754,Z1754⟩,⟨(R (R Z2451 u79 79) u112 112),(R Z6096 u116 116),(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,⟨Z3521,Z6913,Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3531,Z6923,(R u1 Z5 1)⟩,⟨(R u1 Z814 1),(R (R Z4835 u76 76) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1759,Z5429,Z1759,Z1759⟩,⟨(R u64 Z2462 64),Z6110,(R u64 Z2462 64),(R u64 Z2462 64)⟩⟩,⟨⟨Z247,Z3763,Z7124,Z247⟩,⟨Z1105,(R Z4982 u96 96),Z1105,Z1105⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5595 u96 96),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2764,Z6316,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4161 u20 20) u84 84) u112 112),(R Z7281 u116 116),(R u65 Z427 65)⟩,⟨Z1339,(R (R (R Z5108 u20 20) u84 84) u112 112),Z1339,Z1339⟩,⟨(R u57 Z2095 57),(R Z5692 u112 112),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6532,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z615,Z4640,Z7589,Z615⟩,⟨(R u126 Z1533 126),(R Z5222 u96 96),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2267,Z5858,Z2267,Z2267⟩,⟨Z3319,(R Z6746 u116 116),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3591,(R Z6990 u116 116),(R u65 Z30 65)⟩,⟨Z895,(R (R Z4861 u76 76) u112 112),Z895,Z895⟩,⟨(R u99 (R Z1816 u67 67) 99),(R Z5474 u112 112),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R u121 Z2547 121),Z6158,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z296,Z3823,Z7190,Z296⟩,⟨(R u7 Z1139 7),Z5032,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1974,(R Z5613 u96 96),Z1974,Z1974⟩,⟨Z2821,Z6362,Z2821,Z2821⟩⟩,⟨⟨Z484,Z4259,Z7322,Z484⟩,⟨Z1378,(R (R (R Z5131 u20 20) u84 84) u112 112),Z1378,Z1378⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5754 u112 112),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3022 57),(R Z6594 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z653,(R Z4740 u76 76),Z7654,Z653⟩,⟨Z1577,(R Z5261 u112 112),Z1577,Z1577⟩,⟨(R (R Z2319 u46 46) u61 61),Z5974,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3378,Z6789,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3675,Z7043,(R u65 Z64 65)⟩,⟨(R Z941 u20 20),(R Z4897 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u99 Z1848 99),(R Z5518 u96 96),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R Z2612 u116 116),Z6212,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨Z334,(R (R (R Z3980 u20 20) u76 76) u84 84),Z7216,Z334⟩,⟨(R (R (R Z1229 u84 84) u87 87) u96 96),Z5054,(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96)⟩,⟨(R u71 Z2019 71),(R Z5630 u96 96),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2856,Z6412,Z2856,Z2856⟩⟩,⟨⟨Z518,Z4356,Z7453,Z518⟩,⟨Z1406,(R (R Z5152 u20 20) u84 84),Z1406,Z1406⟩,⟨Z2212,(R Z5799 u112 112),Z2212,Z2212⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6674,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z700,(R (R (R Z4760 u20 20) u76 76) u84 84),Z7729,Z700⟩,⟨Z1659,(R Z5342 u96 96),Z1659,Z1659⟩,⟨(R u126 Z2382 126),Z6028,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3434,(R Z6879 u116 116),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3722,Z7072,(R Z165 u20 20)⟩,⟨Z1058,(R Z4945 u112 112),Z1058,Z1058⟩,⟨Z1895,Z5565,Z1895,Z1895⟩,⟨Z2683,Z6260,Z2683,Z2683⟩⟩,⟨⟨(R u71 Z366 71),Z4080,Z7244,(R u71 Z366 71)⟩,⟨(R u121 Z1279 121),(R (R Z5076 u20 20) u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2057,(R Z5646 u96 96),Z2057,Z2057⟩,⟨(R u64 Z2887 64),Z6478,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z556,(R (R Z4444 u96 96) u112 112),Z7525,Z556⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R (R Z5174 u20 20) u84 84) u112 112),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2247,Z5834,Z2247,Z2247⟩,⟨Z3257,Z6717,Z3257,Z3257⟩⟩,⟨⟨Z761,(R Z4799 u76 76),Z7788,Z761⟩,⟨Z1729,Z5374,Z1729,Z1729⟩,⟨Z2423,Z6066,Z2423,Z2423⟩,⟨Z3475,Z6900,Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3548,Z6937,(R u1 Z12 1)⟩,⟨(R u65 Z843 65),(R Z4839 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1763,(R Z5435 u96 96),Z1763,Z1763⟩,⟨Z2472,Z6120,Z2472,Z2472⟩⟩,⟨⟨Z269,Z3782,Z7147,Z269⟩,⟨Z1110,(R Z4987 u96 96),Z1110,Z1110⟩,⟨Z1952,(R Z5599 u96 96),Z1952,Z1952⟩,⟨Z2770,Z6330,Z2770,Z2770⟩⟩,⟨⟨Z436,(R (R Z4179 u20 20) u84 84),Z7286,Z436⟩,⟨Z1347,(R (R (R Z5117 u20 20) u84 84) u96 96),Z1347,Z1347⟩,⟨(R u121 Z2119 121),Z5704,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2958 121),Z6550,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z624,(R Z4660 u112 112),Z7594,Z624⟩,⟨(R u126 Z1545 126),Z5231,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2282,Z5867,Z2282,Z2282⟩,⟨Z3326,Z6759,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3609,Z7010,(R (R u65 Z34 65) u67 67)⟩,⟨Z909,(R Z4868 u76 76),Z909,Z909⟩,⟨Z1830,(R Z5490 u112 112),Z1830,Z1830⟩,⟨Z2556,Z6168,Z2556,Z2556⟩⟩,⟨⟨(R u7 Z305 7),Z3833,Z7194,(R u7 Z305 7)⟩,⟨(R u7 Z1146 7),(R Z5039 u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1981 7),(R Z5617 u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2830,Z6378,Z2830,Z2830⟩⟩,⟨⟨(R Z488 u76 76),Z4276,Z7388,(R Z488 u76 76)⟩,⟨(R Z1389 u123 123),(R (R Z5136 u20 20) u84 84),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2171,(R Z5770 u112 112),Z2171,Z2171⟩,⟨(R u57 Z3033 57),Z6610,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4745 u76 76),Z7678,(R (R Z675 u30 30) u46 46)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),Z5275,(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨Z2326,Z5986,Z2326,Z2326⟩,⟨Z3385,Z6796,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3690,Z7049,(R u65 Z68 65)⟩,⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R (R Z4907 u20 20) u84 84),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z1855,(R Z5525 u112 112),Z1855,Z1855⟩,⟨Z2652,Z6220,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z3997 u76 76) u96 96),Z7224,(R u7 Z338 7)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u96 96),(R (R (R Z5060 u20 20) u84 84) u96 96),(R (R (R Z1233 u84 84) u87 87) u96 96),(R (R (R Z1233 u84 84) u87 87) u96 96)⟩,⟨Z2030,(R (R Z5634 u96 96) u112 112),Z2030,Z2030⟩,⟨Z2863,Z6432,Z2863,Z2863⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),Z4383,(R Z7466 u116 116),(R (R (R Z541 u67 67) u76 76) u79 79)⟩,⟨Z1424,(R (R (R Z5158 u20 20) u84 84) u112 112),Z1424,Z1424⟩,⟨Z2222,Z5813,Z2222,Z2222⟩,⟨(R u126 Z3204 126),Z6688,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z704,(R (R (R Z4765 u20 20) u76 76) u84 84),Z7743,Z704⟩,⟨(R u65 Z1692 65),(R Z5346 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2394 126),Z6036,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3445,Z6887,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z3735,Z7077,(R (R Z190 u67 67) u84 84)⟩,⟨(R Z1073 u87 87),(R Z4959 u112 112),(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨Z1905,(R Z5571 u112 112),Z1905,Z1905⟩,⟨Z2719,Z6280,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z370 71),(R Z4096 u112 112),Z7252,(R u71 Z370 71)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R (R Z5081 u20 20) u84 84) u112 112),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2069,(R Z5650 u96 96),Z2069,Z2069⟩,⟨Z2908,Z6492,Z2908,Z2908⟩⟩,⟨⟨Z560,Z4520,Z7540,Z560⟩,⟨Z1478,(R (R Z5178 u20 20) u84 84),Z1478,Z1478⟩,⟨Z2252,(R Z5839 u112 112),Z2252,Z2252⟩,⟨(R Z3261 u128 128),Z6725,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z775,(R Z4811 u76 76),Z7814,Z775⟩,⟨Z1744,(R Z5390 u112 112),Z1744,Z1744⟩,⟨Z2427,Z6080,Z2427,Z2427⟩,⟨Z3500,Z6904,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3564,Z6955,(R u1 Z17 1)⟩,⟨(R u65 Z851 65),(R Z4847 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u99 Z1799 99),(R Z5440 u96 96),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u57 Z2509 57),Z6130,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z287,Z3800,Z7163,Z287⟩,⟨Z1124,Z4998,Z1124,Z1124⟩,⟨Z1957,(R Z5604 u96 96),Z1957,Z1957⟩,⟨(R u126 Z2806 126),Z6340,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z453,Z4197,(R Z7292 u116 116),Z453⟩,⟨Z1359,(R (R (R Z5121 u20 20) u84 84) u96 96),Z1359,Z1359⟩,⟨(R u121 Z2126 121),Z5731,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2962 121),Z6566,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z635,(R Z4668 u112 112),Z7623,Z635⟩,⟨Z1554,(R Z5239 u96 96),Z1554,Z1554⟩,⟨(R Z2292 u76 76),Z5956,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3353,Z6764,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3618,Z7027,(R u1 Z38 1)⟩,⟨(R Z913 u84 84),(R (R Z4876 u76 76) u112 112),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1834,Z5508,Z1834,Z1834⟩,⟨(R (R Z2582 u54 54) u58 58),Z6180,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z314 7),Z3854,(R Z7200 u116 116),(R u7 Z314 7)⟩,⟨Z1184,Z5043,Z1184,Z1184⟩,⟨(R u7 Z1993 7),(R Z5622 u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2847,Z6386,Z2847,Z2847⟩⟩,⟨⟨(R Z492 u76 76),Z4291,Z7401,(R Z492 u76 76)⟩,⟨(R Z1393 u123 123),(R (R (R Z5141 u20 20) u84 84) u112 112),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2183,Z5774,Z2183,Z2183⟩,⟨(R u64 Z3090 64),Z6628,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨Z679,(R (R (R Z4751 u20 20) u76 76) u84 84),Z7692,Z679⟩,⟨(R (R Z1605 u79 79) u87 87),Z5301,(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨Z2336,Z5996,Z2336,Z2336⟩,⟨Z3413,(R Z6854 u116 116),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z87,Z3696,Z7054,Z87⟩,⟨(R (R Z969 u67 67) u87 87),(R (R Z4912 u20 20) u84 84),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R Z1870 u116 116),Z5541,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2667,Z6232,Z2667,Z2667⟩⟩,⟨⟨(R u7 Z342 7),(R Z4020 u76 76),Z7230,(R u7 Z342 7)⟩,⟨(R u57 Z1248 57),(R (R Z5065 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2042,(R Z5638 u96 96),Z2042,Z2042⟩,⟨(R Z2873 u87 87),(R Z6444 u116 116),(R Z2873 u87 87),(R Z2873 u87 87)⟩⟩,⟨⟨Z547,(R Z4396 u112 112),Z7479,Z547⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z5164 u20 20) u84 84),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u99 Z2230 99),(R Z5818 u112 112),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u126 Z3208 126),Z6698,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4774 u76 76),Z7758,(R u7 Z714 7)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5351 u96 96),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2404,Z6044,Z2404,Z2404⟩,⟨Z3451,Z6891,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3752,Z7089,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1077,(R Z4966 u96 96),Z1077,Z1077⟩,⟨Z1921,Z5585,Z1921,Z1921⟩,⟨(R (R Z2743 u54 54) u61 61),Z6294,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4128 u20 20) u84 84),Z7260,(R u1 Z392 1)⟩,⟨Z1316,(R (R Z5088 u20 20) u84 84),Z1316,Z1316⟩,⟨(R Z2078 u112 112),(R Z5665 u112 112),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6510,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z564,Z4552,Z7557,Z564⟩,⟨Z1485,(R (R Z5185 u20 20) u84 84),Z1485,Z1485⟩,⟨Z2256,(R Z5845 u112 112),Z2256,Z2256⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6733,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z782,(R (R Z4826 u76 76) u96 96),Z7839,Z782⟩,⟨Z1751,(R Z5401 u112 112),Z1751,Z1751⟩,⟨Z2444,Z6090,Z2444,Z2444⟩,⟨Z3506,Z6909,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3570,Z6978,(R u65 Z22 65)⟩,⟨Z859,(R Z4856 u76 76),Z859,Z859⟩,⟨(R u99 Z1808 99),Z5462,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u121 Z2538 121),Z6148,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z292,Z3808,Z7179,Z292⟩,⟨Z1128,Z5011,Z1128,Z1128⟩,⟨Z1965,(R Z5608 u96 96),Z1965,Z1965⟩,⟨(R u126 Z2813 126),Z6352,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z472,(R Z4228 u112 112),Z7298,Z472⟩,⟨Z1370,(R (R (R Z5125 u20 20) u84 84) u96 96),Z1370,Z1370⟩,⟨Z2151,(R Z5737 u112 112),Z2151,Z2151⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6580,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z649 u79 79),(R Z4734 u76 76),(R Z7641 u116 116),(R Z649 u79 79)⟩,⟨Z1566,(R Z5246 u96 96),Z1566,Z1566⟩,⟨Z2310,Z5964,Z2310,Z2310⟩,⟨Z3372,Z6783,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3661,Z7038,(R u1 Z42 1)⟩,⟨Z917,(R (R Z4886 u76 76) u112 112),Z917,Z917⟩,⟨Z1838,(R Z5513 u96 96),Z1838,Z1838⟩,⟨(R Z2607 u116 116),Z6194,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u71 Z318 71),Z3875,Z7205,(R u71 Z318 71)⟩,⟨(R Z1205 u20 20),Z5047,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2012 71),(R Z5626 u96 96),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2851,Z6400,Z2851,Z2851⟩⟩,⟨⟨Z509,(R Z4320 u96 96),Z7440,Z509⟩,⟨Z1398,(R (R Z5147 u20 20) u84 84),Z1398,Z1398⟩,⟨Z2188,Z5794,Z2188,Z2188⟩,⟨(R (R Z3120 u123 123) u128 128),Z6664,(R (R Z3120 u123 123) u128 128),(R (R Z3120 u123 123) u128 128)⟩⟩,⟨⟨Z685,(R (R (R (R Z4755 u20 20) u76 76) u84 84) u96 96),Z7708,Z685⟩,⟨(R u64 Z1616 64),(R Z5333 u112 112),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2345,Z6014,Z2345,Z2345⟩,⟨Z3427,(R Z6861 u116 116),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z141,Z3713,(R Z7066 u116 116),Z141⟩,⟨Z1044,(R Z4930 u112 112),Z1044,Z1044⟩,⟨Z1885,(R Z5552 u112 112),Z1885,Z1885⟩,⟨Z2674,Z6244,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z362 71),Z4060,(R Z7236 u116 116),(R u71 Z362 71)⟩,⟨(R u121 Z1271 121),(R (R Z5071 u20 20) u84 84),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2053,(R Z5642 u96 96),Z2053,Z2053⟩,⟨(R Z2877 u87 87),Z6460,(R Z2877 u87 87),(R Z2877 u87 87)⟩⟩,⟨⟨Z552,(R Z4428 u96 96),Z7508,Z552⟩,⟨Z1461,(R (R Z5170 u20 20) u84 84),Z1461,Z1461⟩,⟨Z2243,(R Z5822 u112 112),Z2243,Z2243⟩,⟨(R u64 Z3219 64),Z6708,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4786 u76 76) u96 96),Z7765,(R u7 Z722 7)⟩,⟨Z1712,Z5365,Z1712,Z1712⟩,⟨Z2411,Z6056,Z2411,Z2411⟩,⟨Z3469,Z6896,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3757,Z7113,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4975,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1925,(R Z5590 u96 96),Z1925,Z1925⟩,⟨Z2755,Z6306,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4139 u20 20) u84 84) u96 96),Z7268,(R u65 Z418 65)⟩,⟨Z1326,(R (R Z5096 u20 20) u84 84),Z1326,Z1326⟩,⟨(R Z2082 u112 112),(R Z5680 u112 112),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u57 Z2939 57),Z6520,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z599,Z4592,Z7578,Z599⟩,⟨Z1496,(R (R Z5191 u20 20) u84 84),Z1496,Z1496⟩,⟨Z2260,(R Z5849 u112 112),Z2260,Z2260⟩,⟨(R u64 (R u62 Z3278 62) 64),Z6739,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112),(R (R Z4830 u76 76) u96 96),(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112),(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112)⟩,⟨Z1755,Z5419,Z1755,Z1755⟩,⟨(R (R Z2452 u79 79) u112 112),Z6098,(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,⟨Z3522,(R Z6915 u116 116),Z3522,Z3522⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3545,Z6928,(R u1 Z6 1)⟩,⟨(R u1 Z817 1),(R (R Z4836 u76 76) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1760,Z5430,Z1760,Z1760⟩,⟨Z2463,Z6112,Z2463,Z2463⟩⟩,⟨⟨Z259,Z3775,Z7134,Z259⟩,⟨Z1107,(R Z4983 u96 96),Z1107,Z1107⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5596 u96 96),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2766,Z6318,Z2766,Z2766⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4163 u20 20) u84 84) u112 112),Z7283,(R u65 Z428 65)⟩,⟨Z1340,(R (R Z5113 u20 20) u84 84),Z1340,Z1340⟩,⟨(R u121 Z2112 121),Z5696,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2951 121),Z6534,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z620,Z4648,Z7591,Z620⟩,⟨(R u126 Z1535 126),Z5223,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2270,Z5859,Z2270,Z2270⟩,⟨Z3321,Z6749,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3594,Z6996,(R u65 Z31 65)⟩,⟨Z897,(R Z4862 u76 76),Z897,Z897⟩,⟨(R u99 (R Z1817 u67 67) 99),(R Z5481 u112 112),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R u121 Z2548 121),(R Z6162 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z297,Z3824,Z7191,Z297⟩,⟨(R u7 Z1141 7),Z5035,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1975,(R Z5614 u96 96),Z1975,Z1975⟩,⟨Z2825,Z6366,Z2825,Z2825⟩⟩,⟨⟨Z485,(R Z4263 u96 96),Z7339,Z485⟩,⟨Z1379,(R (R Z5132 u20 20) u84 84),Z1379,Z1379⟩,⟨(R (R Z2162 u46 46) u58 58),Z5755,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z3030 57),(R Z6596 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z654,(R Z4741 u76 76),Z7659,Z654⟩,⟨Z1578,(R Z5270 u112 112),Z1578,Z1578⟩,⟨(R (R Z2320 u46 46) u61 61),Z5976,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3380,(R Z6791 u116 116),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3677,Z7044,(R u65 Z65 65)⟩,⟨(R Z942 u20 20),(R Z4900 u76 76),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u99 Z1849 99),(R Z5519 u96 96),(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨Z2613,Z6214,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z335 7),(R Z3988 u76 76),Z7217,(R u7 Z335 7)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u96 96),Z5055,(R (R (R Z1230 u84 84) u87 87) u96 96),(R (R (R Z1230 u84 84) u87 87) u96 96)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z5631 u96 96),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨Z2857,Z6414,Z2857,Z2857⟩⟩,⟨⟨Z519,Z4359,(R Z7459 u116 116),Z519⟩,⟨Z1407,(R (R Z5153 u20 20) u84 84),Z1407,Z1407⟩,⟨(R u99 Z2217 99),(R Z5800 u112 112),(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R u126 Z3197 126),Z6680,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z701,(R (R (R (R Z4761 u20 20) u76 76) u84 84) u112 112),Z7735,Z701⟩,⟨(R u1 Z1666 1),(R Z5343 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2384 126),Z6030,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3439,Z6884,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3727,Z7073,(R Z166 u20 20)⟩,⟨Z1067,Z4948,Z1067,Z1067⟩,⟨Z1897,(R Z5568 u112 112),Z1897,Z1897⟩,⟨(R Z2689 u20 20),Z6264,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u71 Z367 71),Z4084,(R Z7246 u116 116),(R u71 Z367 71)⟩,⟨(R u121 Z1280 121),(R (R Z5078 u20 20) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2059,(R Z5647 u96 96),Z2059,Z2059⟩,⟨Z2888,Z6480,Z2888,Z2888⟩⟩,⟨⟨Z557,(R Z4460 u96 96),Z7526,Z557⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R Z5175 u20 20) u84 84) u112 112),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2248,Z5836,Z2248,Z2248⟩,⟨(R (R Z3258 u123 123) u128 128),Z6719,(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨Z770,(R (R Z4800 u76 76) u96 96),Z7808,Z770⟩,⟨Z1735,(R Z5375 u112 112),Z1735,Z1735⟩,⟨Z2424,Z6068,Z2424,Z2424⟩,⟨Z3488,Z6901,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3550,Z6940,(R u1 Z13 1)⟩,⟨(R u65 Z845 65),(R Z4840 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1764,(R (R Z5436 u96 96) u112 112),Z1764,Z1764⟩,⟨(R u64 Z2474 64),Z6124,(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨Z270,Z3783,Z7158,Z270⟩,⟨Z1113,(R Z4989 u96 96),Z1113,Z1113⟩,⟨Z1953,(R Z5600 u96 96),Z1953,Z1953⟩,⟨Z2771,Z6332,Z2771,Z2771⟩⟩,⟨⟨Z440,(R (R Z4180 u20 20) u84 84),(R Z7288 u116 116),Z440⟩,⟨Z1349,(R (R (R Z5118 u20 20) u84 84) u96 96),Z1349,Z1349⟩,⟨(R u121 Z2121 121),Z5706,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2959 121),Z6554,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z625,(R Z4664 u112 112),(R Z7595 u116 116),Z625⟩,⟨(R u126 Z1546 126),Z5234,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2289 u112 112),Z5871,(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3328,Z6760,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z35,Z3610,Z7012,Z35⟩,⟨Z910,(R (R Z4869 u76 76) u112 112),Z910,Z910⟩,⟨Z1831,(R Z5491 u112 112),Z1831,Z1831⟩,⟨Z2560,Z6172,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z306 7),Z3837,Z7196,(R u7 Z306 7)⟩,⟨(R u7 Z1148 7),(R Z5040 u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1986 7),(R (R Z5618 u96 96) u112 112),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2834,Z6380,Z2834,Z2834⟩⟩,⟨⟨(R Z489 u76 76),Z4280,Z7394,(R Z489 u76 76)⟩,⟨(R Z1390 u123 123),(R (R Z5138 u20 20) u84 84),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2173,(R Z5771 u112 112),Z2173,Z2173⟩,⟨(R u57 Z3034 57),Z6614,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4747 u76 76),(R Z7683 u116 116),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1601 u87 87) u96 96),(R Z5285 u112 112),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2330,Z5988,Z2330,Z2330⟩,⟨Z3386,Z6808,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3691,(R Z7051 u116 116),(R u65 Z69 65)⟩,⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z4908 u20 20) u84 84) u96 96),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z1857,Z5531,Z1857,Z1857⟩,⟨(R u99 Z2655 99),Z6224,(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4000 u76 76) u96 96),Z7226,(R u7 Z339 7)⟩,⟨Z1235,(R (R Z5062 u20 20) u84 84),Z1235,Z1235⟩,⟨Z2031,(R (R Z5635 u96 96) u112 112),Z2031,Z2031⟩,⟨Z2865,Z6436,Z2865,Z2865⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z4388,Z7474,(R (R Z543 u67 67) u76 76)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R Z5159 u20 20) u84 84),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u99 Z2224 99),Z5815,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R u126 Z3205 126),Z6690,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4766 u20 20) u76 76) u84 84),Z7754,(R u7 Z707 7)⟩,⟨(R u65 Z1694 65),(R Z5348 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2396 u112 112),Z6038,(R Z2396 u112 112),(R Z2396 u112 112)⟩,⟨Z3446,Z6888,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z3737,Z7079,(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1074,Z4960,Z1074,Z1074⟩,⟨Z1914,Z5575,Z1914,Z1914⟩,⟨Z2735,Z6284,Z2735,Z2735⟩⟩,⟨⟨Z386,Z4100,Z7253,Z386⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5082 u20 20) u84 84),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2072,(R Z5651 u96 96),Z2072,Z2072⟩,⟨Z2914,Z6500,Z2914,Z2914⟩⟩,⟨⟨Z561,Z4524,(R Z7544 u116 116),Z561⟩,⟨Z1479,(R (R Z5180 u20 20) u84 84),Z1479,Z1479⟩,⟨Z2253,(R Z5841 u112 112),Z2253,Z2253⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6726,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z777,(R Z4812 u76 76),Z7833,Z777⟩,⟨Z1746,(R Z5397 u112 112),Z1746,Z1746⟩,⟨Z2438,Z6082,Z2438,Z2438⟩,⟨Z3501,Z6905,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3566,(R Z6957 u116 116),(R u1 Z18 1)⟩,⟨(R u65 Z853 65),(R Z4849 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u99 Z1802 99),(R Z5441 u96 96),(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨(R u57 Z2512 57),Z6134,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z288,Z3801,Z7169,Z288⟩,⟨Z1125,Z5001,Z1125,Z1125⟩,⟨Z1961,(R Z5605 u96 96),Z1961,Z1961⟩,⟨(R u126 Z2807 126),(R Z6342 u116 116),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z456,Z4200,Z7293,Z456⟩,⟨Z1364,(R (R (R Z5122 u20 20) u84 84) u96 96),Z1364,Z1364⟩,⟨(R u121 Z2128 121),(R Z5734 u112 112),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2963 121),Z6570,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z644,(R Z4672 u112 112),(R Z7625 u116 116),Z644⟩,⟨Z1557,(R (R Z5240 u96 96) u112 112),Z1557,Z1557⟩,⟨(R (R Z2293 u76 76) u112 112),Z5958,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3355,Z6765,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3620,(R Z7032 u116 116),(R u1 Z39 1)⟩,⟨(R Z914 u84 84),(R Z4882 u76 76),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1835,(R Z5509 u96 96),Z1835,Z1835⟩,⟨(R (R Z2585 u54 54) u58 58),Z6184,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z315 7),Z3861,Z7201,(R u7 Z315 7)⟩,⟨Z1191,Z5044,Z1191,Z1191⟩,⟨(R u7 Z1997 7),(R Z5623 u96 96),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2848,Z6390,Z2848,Z2848⟩⟩,⟨⟨Z493,Z4299,(R Z7409 u116 116),Z493⟩,⟨Z1394,(R (R Z5142 u20 20) u84 84),Z1394,Z1394⟩,⟨Z2185,Z5777,Z2185,Z2185⟩,⟨Z3091,Z6654,Z3091,Z3091⟩⟩,⟨⟨Z680,(R (R (R Z4752 u20 20) u76 76) u84 84),Z7693,Z680⟩,⟨Z1612,Z5309,Z1612,Z1612⟩,⟨Z2339,Z5998,Z2339,Z2339⟩,⟨Z3422,Z6857,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3707,Z7055,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1023,(R (R (R Z4914 u20 20) u84 84) u112 112),Z1023,Z1023⟩,⟨Z1871,Z5543,Z1871,Z1871⟩,⟨Z2668,Z6236,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4024 u76 76) u112 112),Z7232,(R u7 Z343 7)⟩,⟨(R u121 Z1265 121),(R (R (R Z5066 u20 20) u84 84) u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2044,(R Z5639 u96 96),Z2044,Z2044⟩,⟨(R Z2874 u87 87),Z6448,(R Z2874 u87 87),(R Z2874 u87 87)⟩⟩,⟨⟨Z548,Z4407,(R Z7481 u116 116),Z548⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z5165 u20 20) u84 84) u112 112),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u99 Z2233 99),(R Z5819 u112 112),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u126 Z3209 126),Z6700,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4777 u76 76) u112 112),Z7759,(R u7 Z716 7)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5353,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2406,Z6046,Z2406,Z2406⟩,⟨Z3454,Z6892,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3753,Z7090,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1079,Z4968,Z1079,Z1079⟩,⟨Z1922,Z5586,Z1922,Z1922⟩,⟨(R (R Z2744 u54 54) u61 61),Z6298,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4131 u20 20) u84 84),Z7262,(R u1 Z398 1)⟩,⟨Z1317,(R (R (R Z5089 u20 20) u84 84) u96 96),Z1317,Z1317⟩,⟨Z2079,Z5670,Z2079,Z2079⟩,⟨(R Z2928 u128 128),Z6512,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z565,(R Z4564 u112 112),Z7563,Z565⟩,⟨Z1487,(R (R Z5188 u20 20) u84 84),Z1487,Z1487⟩,⟨Z2257,(R Z5846 u112 112),Z2257,Z2257⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6734,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z783,(R (R Z4827 u76 76) u96 96),(R Z7844 u116 116),Z783⟩,⟨Z1752,(R Z5402 u112 112),Z1752,Z1752⟩,⟨(R (R Z2449 u79 79) u112 112),Z6092,(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,⟨Z3517,Z6911,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3572,(R Z6980 u116 116),(R u65 Z23 65)⟩,⟨Z864,(R Z4857 u76 76),Z864,Z864⟩,⟨(R u99 (R Z1813 u67 67) 99),Z5463,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R u121 Z2541 121),Z6150,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z293,Z3809,Z7183,Z293⟩,⟨(R u7 Z1132 7),(R Z5014 u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1971,(R Z5609 u96 96),Z1971,Z1971⟩,⟨(R u126 Z2815 126),Z6354,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z473,Z4232,Z7310,Z473⟩,⟨Z1372,(R (R (R Z5126 u20 20) u84 84) u96 96),Z1372,Z1372⟩,⟨(R (R Z2157 u46 46) u58 58),Z5749,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6584,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z650,(R Z4736 u76 76),Z7647,Z650⟩,⟨Z1569,(R Z5251 u112 112),Z1569,Z1569⟩,⟨Z2313,Z5968,Z2313,Z2313⟩,⟨Z3373,Z6784,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3663,Z7039,(R u1 Z45 1)⟩,⟨Z935,(R (R Z4887 u76 76) u112 112),Z935,Z935⟩,⟨(R Z1839 u35 35),(R (R Z5514 u96 96) u112 112),(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R Z2608 u116 116),Z6200,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u71 Z322 71),Z3881,Z7209,(R u71 Z322 71)⟩,⟨Z1206,Z5050,Z1206,Z1206⟩,⟨(R u71 Z2013 71),(R Z5627 u96 96),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2852,Z6404,Z2852,Z2852⟩⟩,⟨⟨Z514,Z4328,Z7447,Z514⟩,⟨Z1400,(R (R Z5148 u20 20) u84 84),Z1400,Z1400⟩,⟨Z2189,(R Z5796 u112 112),Z2189,Z2189⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6668 u116 116),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z689,(R (R (R Z4756 u20 20) u76 76) u84 84),Z7719,Z689⟩,⟨Z1623,Z5338,Z1623,Z1623⟩,⟨Z2346,Z6016,Z2346,Z2346⟩,⟨Z3428,Z6869,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3715,Z7068,(R Z162 u20 20)⟩,⟨Z1046,Z4933,Z1046,Z1046⟩,⟨Z1888,(R Z5559 u112 112),Z1888,Z1888⟩,⟨Z2677,Z6248,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z363 71),Z4064,Z7240,(R u71 Z363 71)⟩,⟨(R u121 Z1274 121),(R (R Z5072 u20 20) u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2054,(R Z5643 u96 96),Z2054,Z2054⟩,⟨Z2878,Z6464,Z2878,Z2878⟩⟩,⟨⟨Z553,(R Z4432 u96 96),(R Z7510 u116 116),Z553⟩,⟨Z1464,(R (R Z5171 u20 20) u84 84),Z1464,Z1464⟩,⟨Z2244,Z5829,Z2244,Z2244⟩,⟨(R u64 Z3220 64),(R Z6710 u116 116),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4788 u76 76),(R Z7768 u116 116),(R u7 Z723 7)⟩,⟨Z1723,Z5367,Z1723,Z1723⟩,⟨Z2413,Z6058,Z2413,Z2413⟩,⟨Z3470,Z6897,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3758,Z7114,(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4979 u96 96),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1928,(R (R Z5591 u96 96) u112 112),Z1928,Z1928⟩,⟨Z2757,Z6308,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4140 u20 20) u84 84) u96 96),Z7271,(R u65 Z421 65)⟩,⟨Z1328,(R (R Z5100 u20 20) u84 84),Z1328,Z1328⟩,⟨Z2083,Z5686,Z2083,Z2083⟩,⟨(R u57 Z2945 57),Z6522,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z603,(R Z4596 u112 112),Z7583,Z603⟩,⟨Z1497,(R (R Z5192 u20 20) u84 84),Z1497,Z1497⟩,⟨Z2261,(R Z5850 u112 112),Z2261,Z2261⟩,⟨(R u64 (R u62 Z3279 62) 64),Z6742,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R (R (R Z808 u79 79) u96 96) u112 112),(R (R (R Z4831 u76 76) u96 96) u112 112),(R (R (R Z808 u79 79) u96 96) u112 112),(R (R (R Z808 u79 79) u96 96) u112 112)⟩,⟨Z1756,Z5420,Z1756,Z1756⟩,⟨(R Z2453 u79 79),Z6100,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3524,Z6918,Z3524,Z3524⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40766 ok40766)
