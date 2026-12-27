import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1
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
private def s36037 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457383) (lf 96768163708966) (lf 90117)) (node (lf 720662262378037388) (lf 119855223881735) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5570601027) (lf 94565516869676) (lf 5570601027) (lf 5570601027)) (node (lf 15369789635) (lf 8486529212276024311894) (lf 15369789635) (lf 15369789635))) (node (node (lf 13490069641) (lf 83571944390680) (lf 114362363281476) (lf 13490069641)) (node (lf 10773348923200854310916) (lf 819738699360550936) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12101460469257547055112) (lf 8486466143189543338036) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 62129856897071) (lf 7674521149379438624776) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14026940553) (lf 981883684142137396) (lf 14026940553) (lf 14026940553)) (node (lf 26941055082509) (lf 6715389547731715719196) (lf 26941055082509) (lf 26941055082509)) (node (lf 1513271052884049936) (lf 8486529194683838267446) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 3293443) (lf 118756651761676) (lf 3293443) (lf 3293443))) (node (node (lf 118209782145171) (lf 8456241163) (lf 118209782145171) (lf 118209782145171)) (node (lf 169328347856932) (lf 8634040082585348653084) (lf 169328347856932) (lf 169328347856932)) (node (lf 48933972287513) (lf 109959216529480) (lf 48933972287513) (lf 48933972287513)) (node (lf 3260721) (lf 8191210135125922136086) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1204359) (lf 3539315) (lf 7305703380186586021930) (lf 1204359)) (node (lf 10805829783) (lf 126452293746699) (lf 10805829783) (lf 10805829783)) (node (lf 46734143692867) (lf 8634103141776224976940) (lf 46734143692867) (lf 46734143692867)) (node (lf 15369781444) (lf 8634103167064992415834) (lf 15369781444) (lf 15369781444))) (node (node (lf 9887652997286160605194) (lf 900805692213133323) (lf 118761215164496) (lf 9887652997286160605194)) (node (lf 1368103) (lf 1035911484024553496) (lf 1368103) (lf 1368103)) (node (lf 972891882211803272) (lf 1035926877858742324) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 131407076245678) (lf 91268592222216) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 12013723795) (lf 900819985864507403) (lf 12013723795) (lf 12013723795)) (node (lf 4228259887) (lf 8043591149838238384156) (lf 4228259887) (lf 4228259887)) (node (lf 6107586579) (lf 963880277192015936) (lf 6107586579) (lf 6107586579)) (node (lf 3244301) (lf 8191102047635353419796) (lf 3244301) (lf 3244301))) (node (node (lf 10330573015638421454868) (lf 109960223457352) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 65424633159703) (lf 1035913683719208988) (lf 65424633159703) (lf 65424633159703)) (node (lf 122060489244826) (lf 8634103157169387765832) (lf 122060489244826) (lf 122060489244826)) (node (lf 3408193) (lf 12349292570) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483134469) (lf 3473791) (lf 118759067680816) (lf 2483134469)) (node (lf 10625612834976808763408) (lf 702645109048705048) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 56629748359235) (lf 8412535051706494795828) (lf 56629748359235) (lf 56629748359235)) (node (lf 127008828350631) (lf 1035953266674679908) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1187979) (lf 85769423388683) (lf 1187979) (lf 1187979)) (node (lf 12416589991) (lf 1053925882802634776) (lf 12416589991) (lf 12416589991)) (node (lf 13960298692) (lf 100063611715638) (lf 13960298692) (lf 13960298692)) (node (lf 1859763) (lf 107761266884616) (lf 1859763) (lf 1859763))) (node (node (lf 46731190509573) (lf 1053942375476805643) (lf 46731190509573) (lf 46731190509573)) (node (lf 16040583343) (lf 819740902141902876) (lf 16040583343) (lf 16040583343)) (node (lf 12544182333624451366932) (lf 981902372551442496) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3424537) (lf 8781623037976501747732) (lf 3424537) (lf 3424537))) (node (node (lf 119309428072601) (lf 126450682986507) (lf 119309428072601) (lf 119309428072601)) (node (lf 12416639129) (lf 810742499382820908) (lf 12416639129) (lf 12416639129)) (node (lf 12913288357382577569822) (lf 1035945568885194836) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3244363) (lf 7674638256163890004000) (lf 3244363) (lf 3244363)))) (node (node (node (lf 73735) (lf 819738704125280280) (lf 14899675230) (lf 73735)) (node (lf 12013838499) (lf 8412490000317058220056) (lf 12013838499) (lf 12013838499)) (node (lf 7896134315035445444742) (lf 7896107282434980642868) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1630363545428901930) (lf 76974940848136) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1140957193) (lf 1026915279751708683) (lf 1140957193) (lf 1140957193)) (node (lf 10994736874783047434250) (lf 981868290106933272) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14027448519) (lf 100063075008566) (lf 14027448519) (lf 14027448519)) (node (lf 16577650871) (lf 6493974566855176880140) (lf 16577650871) (lf 16577650871))) (node (node (lf 810733705035423876) (lf 119852807749639) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 3557187619) (lf 8486403079600620503068) (lf 3557187619) (lf 3557187619)) (node (lf 135804250415255) (lf 125352379449408) (lf 135804250415255) (lf 135804250415255)) (node (lf 3227943) (lf 91269531746326) (lf 3227943) (lf 3227943))) (node (node (lf 14698111123) (lf 1035945568885194763) (lf 14698111123) (lf 14698111123)) (node (lf 69823216672815) (lf 1053936877918748716) (lf 69823216672815) (lf 69823216672815)) (node (lf 1777873) (lf 1053968763756265556) (lf 1777873) (lf 1777873)) (node (lf 3178845) (lf 111061412429856) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 286731) (lf 3457387) (lf 972878685722574886) (lf 286731)) (node (lf 87971467526284) (lf 1035953265466703883) (lf 87971467526284) (lf 87971467526284)) (node (lf 5570650179) (lf 8412679162496524402732) (lf 5570650179) (lf 5570650179)) (node (lf 15504007331) (lf 1026938371241181270) (lf 15504007331) (lf 15504007331))) (node (node (lf 106507) (lf 774704907143184412) (lf 122058944790596) (lf 106507)) (node (lf 125905692565667) (lf 8043600154838469885976) (lf 125905692565667) (lf 125905692565667)) (node (lf 119310502125765) (lf 963869284760207412) (lf 119310502125765) (lf 119310502125765)) (node (lf 61030076833871) (lf 6125039683181291503624) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 7674638256168252833928) (lf 1053941275965161483) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1351104630041640972) (lf 7895981168451274506268) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1712329) (lf 1026920779055136822) (lf 1712329) (lf 1712329)) (node (lf 3482023) (lf 828744804740546580) (lf 3482023) (lf 3482023))) (node (node (lf 7896026205551489900678) (lf 963880280480464968) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101716973740197) (lf 8412697168098940895260) (lf 101716973740197) (lf 101716973740197)) (node (lf 14564384921) (lf 8486466154184659615816) (lf 14564384921) (lf 14564384921)) (node (lf 3424565) (lf 7674737329858134196246) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335435) (lf 3424633) (lf 7674737340853250474026) (lf 1335435)) (node (lf 14966579355) (lf 128651921129578) (lf 14966579355) (lf 14966579355)) (node (lf 55531042021381) (lf 1035922480349102124) (lf 55531042021381) (lf 55531042021381)) (node (lf 15369535652) (lf 8634112174264247173210) (lf 15369535652) (lf 15369535652))) (node (node (lf 10537279629) (lf 85767544340491) (lf 8781650096957661364312) (lf 10537279629)) (node (lf 10846928735012479320070) (lf 83571339952152) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14698537163) (lf 1053941277307781172) (lf 14698537163) (lf 14698537163)) (node (lf 1657386792661942320) (lf 855785093397463048) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 7748434236364146507923) (lf 100061195714571) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228243495) (lf 810733702350274588) (lf 4228243495) (lf 4228243495)) (node (lf 14430134419) (lf 1053952271081603136) (lf 14430134419) (lf 14430134419)) (node (lf 3244303) (lf 972878684514615316) (lf 3244303) (lf 3244303))) (node (node (lf 101715094462613) (lf 109959619084299) (lf 101715094462613) (lf 101715094462613)) (node (lf 11437512780695877238806) (lf 1053928082765594652) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 745557) (lf 8634112164368642523208) (lf 745557) (lf 745557)) (node (lf 3547567) (lf 108861986488346) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9463472261) (lf 85770966892555) (lf 972885284000301124) (lf 9463472261)) (node (lf 10805813393) (lf 8412417942723020161048) (lf 10805813393) (lf 10805813393)) (node (lf 56630687948871) (lf 819754096684089396) (lf 56630687948871) (lf 56630687948871)) (node (lf 135805189808295) (lf 1053967665586847844) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1695889) (lf 85769960259595) (lf 1695889) (lf 1695889)) (node (lf 12416491657) (lf 8043744270026546003992) (lf 12416491657) (lf 12416491657)) (node (lf 13960249484) (lf 8043681236124437119030) (lf 13960249484) (lf 13960249484)) (node (lf 8523817079) (lf 111059801817096) (lf 8523817079) (lf 8523817079))) (node (node (lf 83418980840616371454885892) (lf 100064014286855) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 62126769446959) (lf 963856087936139292) (lf 62126769446959) (lf 62126769446959)) (node (lf 48934106488855) (lf 117655261069376) (lf 48934106488855) (lf 48934106488855)) (node (lf 3391773) (lf 7674539171474529533974) (lf 3391773) (lf 3391773))) (node (node (lf 7969822186296669536392) (lf 7516880907) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12013887643) (lf 7896026213243641315372) (lf 12013887643) (lf 12013887643)) (node (lf 14967070879) (lf 117656200593492) (lf 14967070879) (lf 14967070879)) (node (lf 3244369) (lf 882806692772347936) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1122439) (lf 900803493189845003) (lf 7453376422963449479230) (lf 1122439)) (node (lf 15235113123) (lf 6715425574329711493144) (lf 15235113123) (lf 15235113123)) (node (lf 8486466157489704943750) (lf 900818889037381684) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 129207851638955) (lf 7305577260705321746440) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 2214731785) (lf 94566053412875) (lf 2214731785) (lf 2214731785)) (node (lf 11611234467) (lf 1026904285978066968) (lf 11611234467) (lf 11611234467)) (node (lf 16040714443) (lf 8412679167994082541622) (lf 16040714443) (lf 16040714443)) (node (lf 206716307161176) (lf 8781388846397831544844) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 30238650343447) (lf 125351036977163) (lf 30238650343447) (lf 30238650343447)) (node (lf 11289650596080848748562) (lf 900805695837372444) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 9076798002144061571222) (lf 126452293746752) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3162411) (lf 7969786155846221561878) (lf 3162411) (lf 3162411))) (node (node (lf 18143888236557) (lf 117656200593419) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819292335) (lf 7896107278036934131756) (lf 12819292335) (lf 12819292335)) (node (lf 122060287901856) (lf 128650377510996) (lf 122060287901856) (lf 122060287901856)) (node (lf 3277151) (lf 130852622024736) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 548899) (lf 3375473) (lf 8191246172719034187814) (lf 548899)) (node (lf 4228128799) (lf 125353386246244) (lf 4228128799) (lf 4228128799)) (node (lf 15235326147) (lf 963864886311043116) (lf 15235326147) (lf 15235326147)) (node (lf 1876069) (lf 1035945570495938646) (lf 1876069) (lf 1876069))) (node (node (lf 1155211) (lf 819740903148535836) (lf 111063962566726) (lf 1155211)) (node (lf 12148056197) (lf 819738702581776408) (lf 12148056197) (lf 12148056197)) (node (lf 114912455598217) (lf 981883682330198068) (lf 114912455598217) (lf 114912455598217)) (node (lf 69826438291535) (lf 7969714090555602108424) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 3422740499) (lf 98965375549492) (lf 3422740499) (lf 3422740499)) (node (lf 97318390243469) (lf 8633850931400998748188) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839167571) (lf 1035927978309894198) (lf 5839167571) (lf 5839167571)) (node (lf 3178761) (lf 8781325800401094754324) (lf 3178761) (lf 3178761))) (node (node (lf 13745439023113) (lf 1026930675263766600) (lf 13745439023113) (lf 13745439023113)) (node (lf 101167217918100) (lf 981870488727535644) (lf 101167217918100) (lf 101167217918100)) (node (lf 1794139) (lf 963880279876485192) (lf 1794139) (lf 1794139)) (node (lf 3408183) (lf 8191291199919214952470) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597603) (lf 3539321) (lf 972878686393663536) (lf 1597603)) (node (lf 1318945) (lf 9060679792) (lf 1318945) (lf 1318945)) (node (lf 15369543875) (lf 94566053969964) (lf 15369543875) (lf 15369543875)) (node (lf 61029808136231) (lf 1053962167089184858) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 11610988677) (lf 981870490002604060) (lf 11610988677) (lf 11610988677)) (node (lf 12282290339) (lf 8633977029991542095896) (lf 12282290339) (lf 12282290339)) (node (lf 15772377291) (lf 900819985864589366) (lf 15772377291) (lf 15772377291)) (node (lf 811091) (lf 972878683709308936) (lf 811091) (lf 811091))) (node (node (lf 29139004465171) (lf 981884780365135883) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879702695) (lf 7379517370382741323804) (lf 11879702695) (lf 11879702695)) (node (lf 48933972369429) (lf 117653516222528) (lf 48933972369429) (lf 48933972369429)) (node (lf 3195157) (lf 7969849205141493235732) (lf 3195157) (lf 3195157))) (node (node (lf 119307280507017) (lf 119852807913479) (lf 119307280507017) (lf 119307280507017)) (node (lf 7010591510958326464662) (lf 85770363666460) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826911) (lf 1053952271484534856) (lf 1826911) (lf 1826911)) (node (lf 3162439) (lf 828753601639006240) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10000375941) (lf 119855827861515) (lf 999907981276201030) (lf 10000375941)) (node (lf 2617548835) (lf 702645112806801432) (lf 2617548835) (lf 2617548835)) (node (lf 118210990497987) (lf 981883680853590068) (lf 118210990497987) (lf 118210990497987)) (node (lf 1108012517094375590) (lf 1053968764695822438) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1302663) (lf 85771236130844) (lf 1302663) (lf 1302663)) (node (lf 96768164659336) (lf 963853890657894424) (lf 96768164659336) (lf 96768164659336)) (node (lf 7449747535) (lf 900819988549009462) (lf 7449747535) (lf 7449747535)) (node (lf 8523800679) (lf 122054918258696) (lf 8523800679) (lf 8523800679))) (node (node (lf 86321931657349) (lf 109955995140103) (lf 86321931657349) (lf 86321931657349)) (node (lf 62126769446929) (lf 1053928081825726492) (lf 62126769446929) (lf 62126769446929)) (node (lf 103367511432038939215151174) (lf 1035947767908483136) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3277089) (lf 7305631311597431685142) (lf 3277089) (lf 3277089))) (node (node (lf 10404098780955983101962) (lf 8456404999) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 11946770586) (lf 8633895976193365557292) (lf 11946770586) (lf 11946770586)) (node (lf 122610245099679) (lf 119854284357716) (lf 122610245099679) (lf 122610245099679)) (node (lf 3342675) (lf 999900283084193824) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1122313) (lf 1026904284635267079) (lf 7969930293024530235454) (lf 1122313)) (node (lf 55528357404707) (lf 7896017195049270280216) (lf 55528357404707) (lf 55528357404707)) (node (lf 40136939708425) (lf 981883680853753908) (lf 40136939708425) (lf 40136939708425)) (node (lf 129207784521898) (lf 81372987424776) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 5436088337) (lf 900818886352863239) (lf 5436088337) (lf 5436088337)) (node (lf 129204361715875) (lf 1035911485232824344) (lf 129204361715875) (lf 129204361715875)) (node (lf 8781650092566125297862) (lf 963870383869182006) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1720444884563640382) (lf 93467883945996) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 84022336846697872777953286) (lf 128649974513671) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12148170899) (lf 1035913683047972892) (lf 12148170899) (lf 12148170899)) (node (lf 1777753) (lf 8053981248) (lf 1777753) (lf 1777753)) (node (lf 3309867) (lf 909828289865531414) (lf 3309867) (lf 3309867))) (node (node (lf 2214830101) (lf 1053962166686400523) (lf 2214830101) (lf 2214830101)) (node (lf 175926223028272) (lf 900814490990870572) (lf 175926223028272) (lf 175926223028272)) (node (lf 6778806307) (lf 8456634452) (lf 6778806307) (lf 6778806307)) (node (lf 3375461) (lf 12349374500) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 114360350015526) (lf 1204357)) (node (lf 4228112407) (lf 126451354222603) (lf 4228112407) (lf 4228112407)) (node (lf 14161633475) (lf 8634058105779951190060) (lf 14161633475) (lf 14161633475)) (node (lf 1603336999258325028) (lf 117655798153302) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1155085) (lf 85770967187484) (lf 122059079008326) (lf 1155085)) (node (lf 125906229502117) (lf 83568521379864) (lf 125906229502117) (lf 125906229502117)) (node (lf 7969930299079227113608) (lf 1026919678603984948) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 131407411994799) (lf 828753600028393480) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10403094675) (lf 100059853537287) (lf 10403094675) (lf 10403094675)) (node (lf 95119165653132) (lf 6715425576528734748700) (lf 95119165653132) (lf 95119165653132)) (node (lf 6107619411) (lf 100063612108854) (lf 6107619411) (lf 6107619411)) (node (lf 3293449) (lf 7969714097152671875092) (lf 3293449) (lf 3293449))) (node (node (lf 48929945346057) (lf 109958679560199) (lf 48929945346057) (lf 48929945346057)) (node (lf 1499191) (lf 1026906484464451612) (lf 1499191) (lf 1499191)) (node (lf 12765570287405265141786) (lf 981894677446475848) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3277119) (lf 122055857782806) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1409359877) (lf 3359103) (lf 107763951239216) (lf 1409359877)) (node (lf 35736342700049) (lf 8456699915) (lf 35736342700049) (lf 35736342700049)) (node (lf 15369543813) (lf 7379517383576880857140) (lf 15369543813) (lf 15369543813)) (node (lf 13208400238163494748198) (lf 119855224062042) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 385055) (lf 1035913683047514123) (lf 385055) (lf 385055)) (node (lf 8486322024707295297670) (lf 963853888913047576) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027415749) (lf 1026920777310011446) (lf 14027415749) (lf 14027415749)) (node (lf 2023651) (lf 7969849198544423469064) (lf 2023651) (lf 2023651))) (node (node (lf 29138736029701) (lf 1026920779927552054) (lf 29138736029701) (lf 29138736029701)) (node (lf 12819226795) (lf 8412535038512355262492) (lf 12819226795) (lf 12819226795)) (node (lf 5973385285) (lf 128649974677568) (lf 5973385285) (lf 5973385285)) (node (lf 3227927) (lf 7969930269934786052116) (lf 3227927) (lf 3227927))) (node (node (lf 119307280490633) (lf 125351037141003) (lf 119307280490633) (lf 119307280490633)) (node (lf 9076653869361651826838) (lf 810742496564248620) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825364451359) (lf 109959619412040) (lf 69825364451359) (lf 69825364451359)) (node (lf 3457353) (lf 8191102054232423186464) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13221666949) (lf 9060679691) (lf 13960151120) (lf 13221666949)) (node (lf 6644097059) (lf 774702703086764056) (lf 6644097059) (lf 6644097059)) (node (lf 127008023060679) (lf 98963563216948) (lf 127008023060679) (lf 127008023060679)) (node (lf 61030076801067) (lf 128650914431082) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1695903) (lf 94563637493771) (lf 1695903) (lf 1695903)) (node (lf 1400875) (lf 8486484142194890063896) (lf 1400875) (lf 1400875)) (node (lf 6375989319) (lf 981884780365381686) (lf 6375989319) (lf 6375989319)) (node (lf 7986798647) (lf 828744804203675660) (lf 7986798647) (lf 7986798647))) (node (node (lf 702645114753925252) (lf 9060384832) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11879686289) (lf 900805693018800156) (lf 11879686289) (lf 11879686289)) (node (lf 122610110881991) (lf 119855223881792) (lf 122610110881991) (lf 122610110881991)) (node (lf 3227941) (lf 90170020102166) (lf 3227941) (lf 3227941))) (node (node (lf 120407060603027) (lf 981902375571374166) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356211743) (lf 94563637657644) (lf 35738356211743) (lf 35738356211743)) (node (lf 14967054497) (lf 1053967664244621396) (lf 14967054497) (lf 14967054497)) (node (lf 3359063) (lf 107762877497376) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9731907717) (lf 1035911484024225803) (lf 130854635290686) (lf 9731907717)) (node (lf 55528357404677) (lf 8633886957998994522136) (lf 55528357404677) (lf 55528357404677)) (node (lf 48933703852101) (lf 98963563380788) (lf 48933703852101) (lf 48933703852101)) (node (lf 62129856929871) (lf 828744803935240200) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 11879456909) (lf 98961684070411) (lf 11879456909) (lf 11879456909)) (node (lf 1417261) (lf 1053925884144992280) (lf 1417261) (lf 1417261)) (node (lf 1513254010252492816) (lf 8634058111277509328950) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 3187075) (lf 107761535320076) (lf 3187075) (lf 3187075))) (node (node (lf 100615582834835) (lf 8053587975) (lf 100615582834835) (lf 100615582834835)) (node (lf 1466531) (lf 85770363371548) (lf 1466531) (lf 1466531)) (node (lf 66526426882121) (lf 1026930672914825288) (lf 66526426882121) (lf 66526426882121)) (node (lf 3457325) (lf 12349259798) (lf 3457325) (lf 3457325))) (node (node (lf 88521223397525) (lf 119856096477274) (lf 88521223397525) (lf 88521223397525)) (node (lf 175926222913568) (lf 981879282807242796) (lf 175926222913568) (lf 175926222913568)) (node (lf 7181459523) (lf 8634058128869695373398) (lf 7181459523) (lf 7181459523)) (node (lf 3506533) (lf 114360215797796) (lf 3506533) (lf 3506533)))))) (node (node (node (node (node (lf 155653) (lf 3359083) (lf 882806693175001126) (lf 155653)) (node (lf 87971467575444) (lf 119855828156506) (lf 87971467575444) (lf 87971467575444)) (node (lf 5033746499) (lf 94566053740588) (lf 5033746499) (lf 5033746499)) (node (lf 15369789603) (lf 8634103164865969160278) (lf 15369789603) (lf 15369789603))) (node (node (lf 13490135177) (lf 83571944439832) (lf 8191327254005001420868) (lf 13490135177)) (node (lf 11611185315) (lf 7379517368183718068248) (lf 11611185315) (lf 11611185315)) (node (lf 12101460473106039095304) (lf 8634040095779488186420) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 69826572574799) (lf 7969669054559328321544) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 11879587985) (lf 1026919677798285319) (lf 11879587985) (lf 11879587985)) (node (lf 11068262641749675245580) (lf 774704902110019612) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14027448521) (lf 8634103147273783115830) (lf 14027448521) (lf 14027448521)) (node (lf 3318163) (lf 122055186694156) (lf 3318163) (lf 3318163))) (node (node (lf 6715326495144419672198) (lf 109960223162440) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 169328347856916) (lf 963856089681149980) (lf 169328347856916) (lf 169328347856916)) (node (lf 66526426865689) (lf 109959619182664) (lf 66526426865689) (lf 66526426865689)) (node (lf 3195187) (lf 104463671476246) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1335431) (lf 3252619) (lf 96768432144426) (lf 1335431)) (node (lf 12819112095) (lf 128650377510919) (lf 12819112095) (lf 12819112095)) (node (lf 55531042021443) (lf 1026915281094344748) (lf 55531042021443) (lf 55531042021443)) (node (lf 15369781412) (lf 1026940569324912730) (lf 15369781412) (lf 15369781412))) (node (node (lf 9887652997285959254020) (lf 900805696709787676) (lf 122059750096976) (lf 9887652997285959254020)) (node (lf 30239724199971) (lf 1053925882802470936) (lf 30239724199971) (lf 30239724199971)) (node (lf 1663051) (lf 1035926878798266420) (lf 1663051) (lf 1663051)) (node (lf 62129856716849) (lf 7674638242969750470664) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14161207443) (lf 900819990360948790) (lf 14161207443) (lf 14161207443)) (node (lf 7449485359) (lf 8412526031313100505116) (lf 7449485359) (lf 7449485359)) (node (lf 102157552558725185994768402) (lf 981894675969933376) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 3293453) (lf 7969786154746709934100) (lf 3293453) (lf 3293453))) (node (node (lf 10330573011789929414664) (lf 109960491892808) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11437260579116744491030) (lf 1035913684256079900) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 122060489179290) (lf 1026930673720262728) (lf 122060489179290) (lf 122060489179290)) (node (lf 3440961) (lf 7305793443383040573466) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483200005) (lf 3506559) (lf 130853695766576) (lf 2483200005)) (node (lf 10805829789) (lf 7379400274593406222360) (lf 10805829789) (lf 10805829789)) (node (lf 47834058006599) (lf 8633895980591412068404) (lf 47834058006599) (lf 47834058006599)) (node (lf 135805726941383) (lf 1035953267077333092) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1187975) (lf 85771236016156) (lf 1187975) (lf 1187975)) (node (lf 12416508041) (lf 83570400591896) (lf 12416508041) (lf 12416508041)) (node (lf 114362766885004) (lf 100064014368822) (lf 114362766885004) (lf 114362766885004)) (node (lf 1728691) (lf 7674737322161552801800) (lf 1728691) (lf 1728691))) (node (node (lf 46732801187861) (lf 100064618741814) (lf 46732801187861) (lf 46732801187861)) (node (lf 1450033) (lf 819740902544556060) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 1026938369496236096) (lf 1761367) (lf 1761367)) (node (lf 3490073) (lf 122055723565076) (lf 3490073) (lf 3490073))) (node (node (lf 119309428007049) (lf 128649974677511) (lf 119309428007049) (lf 119309428007049)) (node (lf 12416622745) (lf 819749694476828716) (lf 12416622745) (lf 12416622745)) (node (lf 12913288357382309134366) (lf 1053959967663112276) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3260747) (lf 7969786161343779700768) (lf 3260747) (lf 3260747)))) (node (node (node (lf 188423) (lf 83567178874891) (lf 15973417070) (lf 188423)) (node (lf 15235063971) (lf 8633850929201975492632) (lf 15235063971) (lf 15235063971)) (node (lf 8486430125394151096454) (lf 8043681235024925491252) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1630361895557480490) (lf 5903624711100845686792) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 2214731789) (lf 1035922479140667403) (lf 2214731789) (lf 2214731789)) (node (lf 96218878664867) (lf 8486529178191163850776) (lf 96218878664867) (lf 96218878664867)) (node (lf 16040730831) (lf 100063611879478) (lf 16040730831) (lf 16040730831)) (node (lf 135805122822326) (lf 8191075021639542636556) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 1237015) (lf 119855827861568) (lf 1237015) (lf 1237015)) (node (lf 3557187603) (lf 8633977032190565351452) (lf 3557187603) (lf 3557187603)) (node (lf 118211661586583) (lf 125352782102592) (lf 118211661586583) (lf 118211661586583)) (node (lf 3260711) (lf 828755799991205910) (lf 3260711) (lf 3260711))) (node (node (lf 8043492070650799079562) (lf 117656804786262) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 69823216672799) (lf 94566053576748) (lf 69823216672799) (lf 69823216672799)) (node (lf 14564335777) (lf 126451354222676) (lf 14564335777) (lf 14564335777)) (node (lf 3277149) (lf 8191291205416773091360) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 548875) (lf 3539307) (lf 999900283486847014) (lf 548875)) (node (lf 1302559) (lf 1053967664244621323) (lf 1302559) (lf 1302559)) (node (lf 13356277955) (lf 8486466138791496826924) (lf 13356277955) (lf 13356277955)) (node (lf 15772442819) (lf 8634112172065223917654) (lf 15772442819) (lf 15772442819))) (node (node (lf 221195) (lf 810733698323546119) (lf 130855037943876) (lf 221195)) (node (lf 12148121765) (lf 8412535036313332006936) (lf 12148121765) (lf 12148121765)) (node (lf 110514274869385) (lf 8412697181293080428596) (lf 110514274869385) (lf 110514274869385)) (node (lf 61030076833839) (lf 828750301493461000) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1543675923) (lf 1053941278180196404) (lf 1543675923) (lf 1543675923)) (node (lf 1351106279510409228) (lf 8043555121041219354652) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1712273) (lf 8634112154473037873206) (lf 1712273) (lf 1712273)) (node (lf 3514795) (lf 7305586274501646270484) (lf 3514795) (lf 3514795))) (node (node (lf 7896026205551422750854) (lf 963880277192015883) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101716973740181) (lf 8486484144393913319452) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441666201) (lf 8634040106774604464200) (lf 119311441666201) (lf 119311441666201)) (node (lf 3473717) (lf 8191246163922941165590) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597579) (lf 3449251) (lf 108863060230186) (lf 1597579)) (node (lf 12819095703) (lf 128650914381835) (lf 12819095703) (lf 12819095703)) (node (lf 11953868501719538221060) (lf 1053936878321745964) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1892455) (lf 1035947768579670106) (lf 1892455) (lf 1892455))) (node (node (lf 11611021453) (lf 963856091224653852) (lf 130856380121176) (lf 11611021453)) (node (lf 10847144907794593103878) (lf 900803493995544600) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15772278987) (lf 98964100481076) (lf 15772278987) (lf 15772278987)) (node (lf 202317723467824) (lf 882806691161735176) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1220629) (lf 963870384875814966) (lf 1220629) (lf 1220629)) (node (lf 7449468967) (lf 810733702887145500) (lf 7449468967) (lf 7449468967)) (node (lf 14698569923) (lf 109958679560256) (lf 14698569923) (lf 14698569923)) (node (lf 3260687) (lf 999900282278887444) (lf 3260687) (lf 3260687))) (node (node (lf 88520954929289) (lf 117653516222471) (lf 88520954929289) (lf 88520954929289)) (node (lf 11437512784544503480342) (lf 1053928083168247836) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 745501) (lf 1035937872975020104) (lf 745501) (lf 745501)) (node (lf 3178821) (lf 118757591285786) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10000343173) (lf 100064618266635) (lf 13154844740) (lf 10000343173)) (node (lf 10805780625) (lf 8486204919017992585240) (lf 10805780625) (lf 10805780625)) (node (lf 98530627489893313900199942) (lf 900818886352961588) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1108016365720846534) (lf 125352379547748) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1302667) (lf 85770362912775) (lf 1302667) (lf 1302667)) (node (lf 12416589961) (lf 8412679151501408124952) (lf 12416589961) (lf 12416589961)) (node (lf 5436465227) (lf 8412616117599299239990) (lf 5436465227) (lf 5436465227)) (node (lf 8121147495) (lf 114358336749576) (lf 8121147495) (lf 8121147495))) (node (node (lf 86321931657363) (lf 100064618856502) (lf 86321931657363) (lf 86321931657363)) (node (lf 35737416605713) (lf 981870486714056732) (lf 35737416605713) (lf 35737416605713)) (node (lf 47834326425623) (lf 117655797940288) (lf 47834326425623) (lf 47834326425623)) (node (lf 3178785) (lf 6125039690877872898070) (lf 3178785) (lf 3178785))) (node (node (lf 7969822190145161576584) (lf 8053751815) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12752142506) (lf 8043600165833586163756) (lf 12752142506) (lf 12752142506)) (node (lf 14967038159) (lf 1026940568519524436) (lf 14967038159) (lf 14967038159)) (node (lf 3293521) (lf 891813892027105312) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1237127) (lf 83571944095768) (lf 7674737351848366751806) (lf 1237127)) (node (lf 8338730055520019054755) (lf 810731500105793560) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1646665) (lf 900818889574252596) (lf 1646665) (lf 1646665)) (node (lf 130857656139978) (lf 7674512142180183867400) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 3288473609) (lf 819754097288069172) (lf 3288473609) (lf 3288473609)) (node (lf 129204227498147) (lf 1026904286380720152) (lf 129204227498147) (lf 129204227498147)) (node (lf 14966972615) (lf 8486466144289054965814) (lf 14966972615) (lf 14966972615)) (node (lf 25233924184) (lf 7305658327697637818380) (lf 25233924184) (lf 25233924184))) (node (node (lf 47830836387863) (lf 126450682822663) (lf 47830836387863) (lf 47830836387863)) (node (lf 12282405043) (lf 963856087936303132) (lf 12282405043) (lf 12282405043)) (node (lf 9076770979996205891734) (lf 128650377510976) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3195179) (lf 855785094336987158) (lf 3195179) (lf 3195179))) (node (node (lf 15944730714125) (lf 1026940571136852058) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819292319) (lf 8043681230626878980140) (lf 12819292319) (lf 12819292319)) (node (lf 1859683) (lf 128650914381908) (lf 1859683) (lf 1859683)) (node (lf 3318163) (lf 93469494558756) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408241) (lf 108862791794726) (lf 77978150488493595035746308)) (node (lf 6375612447) (lf 125353654681700) (lf 6375612447) (lf 6375612447)) (node (lf 13624729795) (lf 963864886713696300) (lf 13624729795) (lf 13624729795)) (node (lf 55531981545509) (lf 1053959968065929302) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1269899) (lf 819740897712504843) (lf 114362497499206) (lf 1269899)) (node (lf 15369412773) (lf 819738703118647320) (lf 15369412773) (lf 15369412773)) (node (lf 119310502109321) (lf 981883682867068980) (lf 119310502109321) (lf 119310502109321)) (node (lf 69826438291503) (lf 87970057289736) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5570224147) (lf 98965107179572) (lf 5570224147) (lf 5570224147)) (node (lf 96768634470564) (lf 774704905331245084) (lf 96768634470564) (lf 96768634470564)) (node (lf 6107603027) (lf 1053942375879884854) (lf 6107603027) (lf 6107603027)) (node (lf 3211529) (lf 6125039689778361270292) (lf 3211529) (lf 3211529))) (node (node (lf 48929945346069) (lf 1035937874518523976) (lf 48929945346069) (lf 48929945346069)) (node (lf 828761849185206420) (lf 981870489130188828) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 6376087635) (lf 8412697192288196706376) (lf 6376087635) (lf 6376087635)) (node (lf 3424567) (lf 114359276273686) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 12349472816) (lf 7158066364012550996100)) (node (lf 35736342749209) (lf 8053981195) (lf 35736342749209) (lf 35736342749209)) (node (lf 15369576645) (lf 94566456623148) (lf 15369576645) (lf 15369576645)) (node (lf 65427854647335) (lf 1053962167626055770) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 11611119757) (lf 1026906483658555403) (lf 11611119757) (lf 11611119757)) (node (lf 15503515811) (lf 900803495874592792) (lf 15503515811) (lf 15503515811)) (node (lf 129207314800843) (lf 100061195796534) (lf 129207314800843) (lf 129207314800843)) (node (lf 811059) (lf 999900281473581064) (lf 811059) (lf 811059))) (node (node (lf 46732801122323) (lf 1026920777309929479) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819243183) (lf 819740899725983772) (lf 12819243183) (lf 12819243183)) (node (lf 5704933445) (lf 119852807913536) (lf 5704933445) (lf 5704933445)) (node (lf 3277077) (lf 7305793440084505690132) (lf 3277077) (lf 3277077))) (node (node (lf 101715631349909) (lf 119856096297044) (lf 101715631349909) (lf 101715631349909)) (node (lf 9076653869361651925158) (lf 6715425585324827770924) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232909938767) (lf 1053952272021405768) (lf 52232909938767) (lf 52232909938767)) (node (lf 3227975) (lf 7305658338692754096160) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074117765) (lf 126452897726475) (lf 13289062470) (lf 11074117765)) (node (lf 2885984291) (lf 702645113209454616) (lf 2885984291) (lf 2885984291)) (node (lf 127007083520195) (lf 1026919677798383668) (lf 127007083520195) (lf 127007083520195)) (node (lf 1108016365720617126) (lf 1053968765098475622) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1433735) (lf 94562295316491) (lf 1433735) (lf 1433735)) (node (lf 101166211170440) (lf 963853891194765336) (lf 101166211170440) (lf 101166211170440)) (node (lf 5302214727) (lf 900819989085880374) (lf 5302214727) (lf 5302214727)) (node (lf 8523800663) (lf 130851011411976) (lf 8523800663) (lf 8523800663))) (node (node (lf 99516339658901) (lf 109960223064128) (lf 99516339658901) (lf 99516339658901)) (node (lf 11215908654132681342992) (lf 85769423683612) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 103367511432038939215151126) (lf 1053962166686400576) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326241) (lf 7969714098252183502870) (lf 3326241) (lf 3326241))) (node (node (lf 10671595675) (lf 9060728916) (lf 10671595675) (lf 10671595675)) (node (lf 104465551409306) (lf 819749698234925100) (lf 104465551409306) (lf 104465551409306)) (node (lf 1004422578034032798) (lf 119854821228628) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3375445) (lf 12349341728) (lf 3375445) (lf 3375445)))) (node (node (node (lf 9739988966106397196292) (lf 1026904286984699928) (lf 114361960628286) (lf 9739988966106397196292)) (node (lf 55528894275619) (lf 8043591147639215128600) (lf 55528894275619) (lf 55528894275619)) (node (lf 48933703852103) (lf 1026919677798547508) (lf 48933703852103) (lf 48933703852103)) (node (lf 1957999) (lf 6124994647185017716744) (lf 1957999) (lf 1957999))) (node (node (lf 5436219409) (lf 900818890580885556) (lf 5436219409) (lf 5436219409)) (node (lf 15772016811) (lf 1035911485635477528) (lf 15772016811) (lf 15772016811)) (node (lf 1712209) (lf 963870384271835190) (lf 1712209) (lf 1712209)) (node (lf 1720444884563509310) (lf 96766418878476) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 84023517438318590189256710) (lf 128649974513675) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1499315) (lf 1053928081825890332) (lf 1499315) (lf 1499315)) (node (lf 48934106603593) (lf 8456699968) (lf 48934106603593) (lf 48934106603593)) (node (lf 3375405) (lf 936849887629803542) (lf 3375405) (lf 3375405))) (node (node (lf 2214830093) (lf 119854284357639) (lf 2214830093) (lf 2214830093)) (node (lf 175926223028256) (lf 900814491527741484) (lf 175926223028256) (lf 175926223028256)) (node (lf 7181492323) (lf 8456699988) (lf 7181492323) (lf 7181492323)) (node (lf 3391845) (lf 7674737337554715590692) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1335429) (lf 3359091) (lf 118758396592166) (lf 1335429)) (node (lf 6375596055) (lf 126452897874022) (lf 6375596055) (lf 6375596055)) (node (lf 15235375299) (lf 981879284283686956) (lf 15235375299) (lf 15235375299)) (node (lf 1603336999258325028) (lf 117656200806486) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 80999653353768227677749252) (lf 85766202163211) (lf 130855172161606) (lf 80999653353768227677749252)) (node (lf 125905692565637) (lf 963853888912883736) (lf 125905692565637) (lf 125905692565637)) (node (lf 936859236700815496) (lf 1026919679140855860) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 131407344877774) (lf 7305658325498614562824) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 12013707411) (lf 100059853537291) (lf 12013707411) (lf 12013707411)) (node (lf 96768634421388) (lf 810733699129049116) (lf 96768634421388) (lf 96768634421388)) (node (lf 5839151171) (lf 100064014762038) (lf 5839151171) (lf 5839151171)) (node (lf 3326217) (lf 87970862596116) (lf 3326217) (lf 3326217))) (node (node (lf 18143619751945) (lf 109960223391816) (lf 18143619751945) (lf 18143619751945)) (node (lf 34638307680295) (lf 1026906485001322524) (lf 34638307680295) (lf 34638307680295)) (node (lf 122610245066907) (lf 981894677983346760) (lf 122610245066907) (lf 122610245066907)) (node (lf 3309887) (lf 130851950936086) (lf 3309887) (lf 3309887)))) (node (node (node (lf 2483101701) (lf 3383707) (lf 7674737344151785357360) (lf 2483101701)) (node (lf 87045020344130017658339344) (lf 6346382606463792283672) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1026930679425286276) (lf 819754093865517108) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13208400242012120989734) (lf 119855224127578) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 647199) (lf 1035913685531148316) (lf 647199) (lf 647199)) (node (lf 11879637157) (lf 981868287690965016) (lf 11879637157) (lf 11879637157)) (node (lf 14027415693) (lf 1035927976698970166) (lf 14027415693) (lf 14027415693)) (node (lf 2023635) (lf 104462731952136) (lf 2023635) (lf 2023635))) (node (node (lf 46730922074117) (lf 1035927978913873974) (lf 46730922074117) (lf 46730922074117)) (node (lf 16040452267) (lf 8486322014807327686684) (lf 16040452267) (lf 16040452267)) (node (lf 5973385237) (lf 7516880960) (lf 5973385237) (lf 5973385237)) (node (lf 3277079) (lf 114359142055956) (lf 3277079) (lf 3277079))) (node (node (lf 119309428007061) (lf 125353654517844) (lf 119309428007061) (lf 119309428007061)) (node (lf 9076653868811560468630) (lf 8043591158634331406380) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825364418639) (lf 109959619477576) (lf 69825364418639) (lf 69825364418639)) (node (lf 3490121) (lf 91270202834976) (lf 3490121) (lf 3490121)))) (node (node (node (lf 13221798021) (lf 9060728843) (lf 999917876880851032) (lf 13221798021)) (node (lf 3422904355) (lf 7379472332187444281368) (lf 3422904355) (lf 3422904355)) (node (lf 127007486173379) (lf 98964100087860) (lf 127007486173379) (lf 127007486173379)) (node (lf 61030076604459) (lf 128651317084266) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695919) (lf 963864887317676076) (lf 1695919) (lf 1695919)) (node (lf 58827026571307) (lf 8634058094784834912280) (lf 58827026571307) (lf 58827026571307)) (node (lf 7449731143) (lf 1026920777310175286) (lf 7449731143) (lf 7449731143)) (node (lf 7986667575) (lf 82472767504396) (lf 7986667575) (lf 7986667575))) (node (node (lf 810733705035423890) (lf 5637668875) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 97318457409680) (lf 7896107269240841109532) (lf 97318457409680) (lf 97318457409680)) (node (lf 135804653084887) (lf 1035953265466703936) (lf 135804653084887) (lf 135804653084887)) (node (lf 3309861) (lf 828753600967917590) (lf 3309861) (lf 3309861))) (node (node (lf 14698127515) (lf 1026938371845161046) (lf 14698127515) (lf 14698127515)) (node (lf 69823350956087) (lf 963864884029161516) (lf 69823350956087) (lf 69823350956087)) (node (lf 1827025) (lf 125351842578516) (lf 1827025) (lf 1827025)) (node (lf 3490135) (lf 7969885240535582031904) (lf 3490135) (lf 3490135)))) (node (node (node (lf 10268778629) (lf 1053925882802143239) (lf 7969885260326791331908) (lf 10268778629)) (node (lf 55528894275589) (lf 810731503327019032) (lf 55528894275589) (lf 55528894275589)) (node (lf 44535120437257) (lf 98964100251700) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856929839) (lf 7010438362724686807048) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14026940557) (lf 963869285364187188) (lf 14026940557) (lf 14026940557)) (node (lf 26941055131685) (lf 83570937692184) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396716465226540187664) (lf 981884781841825846) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 3195139) (lf 7674737324360576057356) (lf 3195139) (lf 3195139))) (node (node (lf 118207768879251) (lf 9060679744) (lf 118207768879251) (lf 118207768879251)) (node (lf 1466515) (lf 8043744272225569259548) (lf 1466515) (lf 1466515)) (node (lf 48934106505241) (lf 1035937872303784008) (lf 48934106505241) (lf 48934106505241)) (node (lf 3522861) (lf 1071957876451164182) (lf 3522861) (lf 3522861))) (node (node (lf 88521223397517) (lf 119855828107354) (lf 88521223397517) (lf 88521223397517)) (node (lf 1597507) (lf 1026915279752036396) (lf 1597507) (lf 1597507)) (node (lf 7181459491) (lf 981902374027870294) (lf 7181459491) (lf 7181459491)) (node (lf 3539301) (lf 118758262374436) (lf 3539301) (lf 3539301)))))) (node (node (node (node (node (lf 286725) (lf 3391851) (lf 891813892429758502) (lf 286725)) (node (lf 87971467575436) (lf 119855223881739) (lf 87971467575436) (lf 87971467575436)) (node (lf 5570617411) (lf 94566456393772) (lf 5570617411) (lf 5570617411)) (node (lf 15772475619) (lf 1026938370301657174) (lf 15772475619) (lf 15772475619))) (node (node (lf 7379382255801213173892) (lf 83571339624459) (lf 118760409858116) (lf 7379382255801213173892)) (node (lf 12148056227) (lf 819738700702728216) (lf 12148056227) (lf 12148056227)) (node (lf 12101460473106039078920) (lf 963869283820683316) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 69826572574767) (lf 82472499068936) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14027071633) (lf 1053941275965161479) (lf 14027071633) (lf 14027071633)) (node (lf 1351106279510458404) (lf 7379472334386467536924) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1712335) (lf 1026920778115612726) (lf 1712335) (lf 1712335)) (node (lf 3326211) (lf 130851279847436) (lf 3326211) (lf 3326211))) (node (node (lf 7895918115861830975622) (lf 109960491597896) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1387137825643986964) (lf 963856090218020892) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526426767385) (lf 8043744296414825070664) (lf 66526426767385) (lf 66526426767385)) (node (lf 3375413) (lf 7305793441184017317910) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597575) (lf 3375481) (lf 12349423658) (lf 1597575)) (node (lf 10671579287) (lf 128650377510923) (lf 10671579287) (lf 10671579287)) (node (lf 55531042054213) (lf 1026915281496997932) (lf 55531042054213) (lf 55531042054213)) (node (lf 125909249589412) (lf 1026940569861783642) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 9731940485) (lf 85767544340487) (lf 130855843250256) (lf 9731940485)) (node (lf 56628540137507) (lf 83570400428056) (lf 56628540137507) (lf 56628540137507)) (node (lf 12175256455500754599946) (lf 1053941276368257076) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 202317723713616) (lf 7969786148149640167432) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 12013756563) (lf 100061195714567) (lf 12013756563) (lf 12013756563)) (node (lf 3154468903) (lf 8486313007608072929308) (lf 3154468903) (lf 3154468903)) (node (lf 14698602707) (lf 1026930672914726976) (lf 14698602707) (lf 14698602707)) (node (lf 3162383) (lf 891813891221798932) (lf 3162383) (lf 3162383))) (node (node (lf 10330573015638421454856) (lf 109959619084295) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 11437512784544503578662) (lf 1035913684658733084) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 120410617757850) (lf 1026930674257133640) (lf 120410617757850) (lf 120410617757850)) (node (lf 3473729) (lf 7674737332057157451802) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630683653) (lf 3539327) (lf 882809992917844030) (lf 4630683653)) (node (lf 10805829785) (lf 702645110390882328) (lf 10805829785) (lf 10805829785)) (node (lf 56630687899719) (lf 819754095744565300) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805726941351) (lf 1053967664647323748) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1302673) (lf 85769960259591) (lf 1302673) (lf 1302673)) (node (lf 12416589989) (lf 83570937462808) (lf 12416589989) (lf 12416589989)) (node (lf 13960298636) (lf 900819986669961270) (lf 13960298636) (lf 13960298636)) (node (lf 135255098540210) (lf 108860778528776) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 46732801122309) (lf 100064887177270) (lf 46732801122309) (lf 46732801122309)) (node (lf 35737416622125) (lf 900805692213428252) (lf 35737416622125) (lf 35737416622125)) (node (lf 52232775721031) (lf 1035945568885194816) (lf 52232775721031) (lf 52232775721031)) (node (lf 3522841) (lf 130851816718356) (lf 3522841) (lf 3522841))) (node (node (lf 6789122479188201341064) (lf 128649974677515) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 101717040857240) (lf 7379517379178834346028) (lf 101717040857240) (lf 101717040857240)) (node (lf 14967070935) (lf 117655261069396) (lf 14967070935) (lf 14967070935)) (node (lf 3178833) (lf 96767761055776) (lf 3178833) (lf 3178833)))) (node (node (node (lf 319495) (lf 900803493189844999) (lf 7305793463174249873470) (lf 319495)) (node (lf 11476983971) (lf 774702706844860440) (lf 11476983971) (lf 11476983971)) (node (lf 8486466154191170060422) (lf 8486403092794760036404) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407411962027) (lf 828743704423596040) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 3288473613) (lf 1053936877918584843) (lf 3288473613) (lf 3288473613)) (node (lf 11745468587) (lf 8634103130781108699160) (lf 11745468587) (lf 11745468587)) (node (lf 13893198023) (lf 100064014532662) (lf 13893198023) (lf 13893198023)) (node (lf 206716307161176) (lf 87970325725196) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 30238247673875) (lf 119852807749643) (lf 30238247673875) (lf 30238247673875)) (node (lf 3691405347) (lf 900805694897848348) (lf 3691405347) (lf 3691405347)) (node (lf 9076798002144061571270) (lf 1053968763756265536) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3309863) (lf 7305676347593705472022) (lf 3309863) (lf 3309863))) (node (node (lf 1286173) (lf 117656804851798) (lf 1286173) (lf 1286173)) (node (lf 11732417495893667069982) (lf 94566456229932) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1777825) (lf 126451891093588) (lf 1777825) (lf 1777825)) (node (lf 3162463) (lf 114359947362336) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 286739) (lf 3285391) (lf 12349390886) (lf 286739)) (node (lf 2214846491) (lf 125353386180708) (lf 2214846491) (lf 2214846491)) (node (lf 13624713411) (lf 8634040091381441675308) (lf 13624713411) (lf 13624713411)) (node (lf 15772442787) (lf 1035945569556414550) (lf 15772442787) (lf 15772442787))) (node (node (lf 352267) (lf 810733703893778460) (lf 7674755370644922777670) (lf 352267)) (node (lf 11611185285) (lf 8486322012608304431128) (lf 11611185285) (lf 11611185285)) (node (lf 114912455614601) (lf 8486484157588052852788) (lf 114912455614601) (lf 114912455614601)) (node (lf 69826438324303) (lf 7305631303900850290696) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 5570207763) (lf 98963563118599) (lf 5570207763) (lf 5570207763)) (node (lf 97318390292621) (lf 8412490002516081475612) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027399313) (lf 1035927977370370102) (lf 14027399313) (lf 14027399313)) (node (lf 3547567) (lf 7969669061156398088212) (lf 3547567) (lf 3547567))) (node (node (lf 1253401) (lf 981894678989979720) (lf 1253401) (lf 1253401)) (node (lf 101716973625493) (lf 8634058096983858167836) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564270233) (lf 963880278936961096) (lf 14564270233) (lf 14564270233)) (node (lf 3522869) (lf 108861718052886) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1335443) (lf 3473785) (lf 114360618450986) (lf 1335443)) (node (lf 14966579351) (lf 128652189565034) (lf 14966579351) (lf 14966579351)) (node (lf 13490495683) (lf 1053936878858616876) (lf 13490495683) (lf 13490495683)) (node (lf 61029808365607) (lf 1035947769116541018) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 95118293049477) (lf 981870486713761799) (lf 95118293049477) (lf 95118293049477)) (node (lf 10847144912193109417990) (lf 7896107267041817853976) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14698504387) (lf 98964503134260) (lf 14698504387) (lf 14698504387)) (node (lf 974947) (lf 891813890416492552) (lf 974947) (lf 974947))) (node (node (lf 29138736029715) (lf 981884780365135879) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449600047) (lf 810733703289798684) (lf 7449600047) (lf 7449600047)) (node (lf 14698569875) (lf 109959216431168) (lf 14698569875) (lf 14698569875)) (node (lf 3293455) (lf 12349243412) (lf 3293455) (lf 3293455))) (node (node (lf 101715631349911) (lf 117656804573268) (lf 101715631349911) (lf 101715631349911)) (node (lf 105015777091751) (lf 85769960947740) (lf 105015777091751) (lf 105015777091751)) (node (lf 696349) (lf 1035937873511891016) (lf 696349) (lf 696349)) (node (lf 3227973) (lf 6125057710773940551712) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074084997) (lf 9060384779) (lf 936857586492899398) (lf 11074084997)) (node (lf 725166411895472272) (lf 8633778871607937433624) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 98531217785703672605851654) (lf 98961684168756) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108016365720846502) (lf 125352782200932) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1433739) (lf 85770967695388) (lf 1433739) (lf 1433739)) (node (lf 828759099600830600) (lf 8486466127796380549144) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5436465223) (lf 8486403093894271664182) (lf 5436465223) (lf 5436465223)) (node (lf 8121147479) (lf 118756383326216) (lf 8121147479) (lf 8121147479))) (node (node (lf 99516071190675) (lf 100064014286859) (lf 99516071190675) (lf 99516071190675)) (node (lf 62126769446957) (lf 1026906483658850332) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232641372183) (lf 117656200593472) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211553) (lf 828750302432985110) (lf 3211553) (lf 3211553))) (node (node (lf 7969822190145161560200) (lf 9060679764) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12752142490) (lf 8412535047308448284716) (lf 12752142490) (lf 12752142490)) (node (lf 14967038111) (lf 1035947767908483156) (lf 14967038111) (lf 14967038111)) (node (lf 3342673) (lf 936849888300892192) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1368199) (lf 963853892201398296) (lf 7969885257028256448574) (lf 1368199)) (node (lf 1351717) (lf 7379508360984463310872) (lf 1351717) (lf 1351717)) (node (lf 44535120453701) (lf 900818889976905780) (lf 44535120453701) (lf 44535120453701)) (node (lf 130857656139946) (lf 7969660047360073564168) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 5435957257) (lf 98960341893131) (lf 5435957257) (lf 5435957257)) (node (lf 15772000427) (lf 8634112137980363456536) (lf 15772000427) (lf 15772000427)) (node (lf 16040714439) (lf 8634040096878999814198) (lf 16040714439) (lf 16040714439)) (node (lf 69826438225983) (lf 8191102043237306908684) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 47832447000599) (lf 126452897726528) (lf 47832447000599) (lf 47832447000599)) (node (lf 1482931) (lf 981870486714220572) (lf 1482931) (lf 1482931)) (node (lf 9076798002144061472918) (lf 128650914381888) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3244331) (lf 882806692101259286) (lf 3244331) (lf 3244331))) (node (node (lf 1946378261) (lf 1035947770123173978) (lf 1946378261) (lf 1946378261)) (node (lf 105015575691422) (lf 8412616112101741101100) (lf 105015575691422) (lf 105015575691422)) (node (lf 6913040483) (lf 128651317035092) (lf 6913040483) (lf 6913040483)) (node (lf 3342687) (lf 96768029491236) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 1106053) (lf 3441009) (lf 7969930279830390702118) (lf 1106053)) (node (lf 2080595991) (lf 125352782102539) (lf 2080595991) (lf 2080595991)) (node (lf 14161600707) (lf 8412697176895033917484) (lf 14161600707) (lf 14161600707)) (node (lf 195719848542276) (lf 1053959968602800214) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 1400971) (lf 819740903416971292) (lf 118760544075846) (lf 1400971)) (node (lf 15369281669) (lf 819738703521300504) (lf 15369281669) (lf 15369281669)) (node (lf 119311039013001) (lf 981883683269722164) (lf 119311039013001) (lf 119311039013001)) (node (lf 110621361578709332299202606) (lf 7674584199774221926408) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 3422773267) (lf 98964502642695) (lf 3422773267) (lf 3422773267)) (node (lf 792728653582860428) (lf 774704905868115996) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5704933443) (lf 1053942376416755766) (lf 5704933443) (lf 5704933443)) (node (lf 3227913) (lf 828750302298767380) (lf 3227913) (lf 3227913))) (node (node (lf 18143619768329) (lf 1035937872303685643) (lf 18143619768329) (lf 18143619768329)) (node (lf 99517749035156) (lf 8486529180390187106332) (lf 99517749035156) (lf 99517749035156)) (node (lf 6376087627) (lf 8486484168583169130568) (lf 6376087627) (lf 6376087627)) (node (lf 3522871) (lf 118757322850326) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1089541) (lf 3219847) (lf 7305766433879904206896) (lf 1089541)) (node (lf 35736342732825) (lf 8456699911) (lf 35736342732825) (lf 35736342732825)) (node (lf 13490495621) (lf 94566456688684) (lf 13490495621) (lf 13490495621)) (node (lf 13208400242012121219142) (lf 1053962168028708954) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 6346382602072256233604) (lf 1035913683047514119) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 15503581351) (lf 900803496411463704) (lf 15503581351) (lf 15503581351)) (node (lf 129207314768067) (lf 963870381587300406) (lf 129207314768067) (lf 129207314768067)) (node (lf 679987) (lf 12349145096) (lf 679987) (lf 679987))) (node (node (lf 29139004497941) (lf 1026920779659116598) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040468655) (lf 7896026204447548293148) (lf 16040468655) (lf 16040468655)) (node (lf 5704933397) (lf 125351037141056) (lf 5704933397) (lf 5704933397)) (node (lf 3162391) (lf 107762072190996) (lf 3162391) (lf 3162391))) (node (node (lf 119307817394325) (lf 125351037140999) (lf 119307817394325) (lf 119307817394325)) (node (lf 9076653869361651925142) (lf 810742495222071340) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825364451415) (lf 1053952272424058952) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260743) (lf 7674593220167616217120) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221601413) (lf 128651921014795) (lf 13557497930) (lf 13221601413)) (node (lf 2886000675) (lf 6641602569237720039448) (lf 2886000675) (lf 2886000675)) (node (lf 118211393167559) (lf 1035926877187342388) (lf 118211393167559) (lf 118211393167559)) (node (lf 9076870067985174806694) (lf 126451891175526) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1695879) (lf 900814492534374444) (lf 1695879) (lf 1695879)) (node (lf 101166882275464) (lf 963853891597418520) (lf 101166882275464) (lf 101166882275464)) (node (lf 6375989323) (lf 900819989488533558) (lf 6375989323) (lf 6375989323)) (node (lf 8523800631) (lf 81373255860236) (lf 8523800631) (lf 8523800631))) (node (node (lf 99516071190661) (lf 109955995140107) (lf 99516071190661) (lf 99516071190661)) (node (lf 11216124826914795126800) (lf 85769960554524) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 103367511405016791359471638) (lf 119854284357696) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3178789) (lf 87970996813846) (lf 3178789) (lf 3178789))) (node (node (lf 120407194837147) (lf 8456405003) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564735) (lf 819749698637578284) (lf 1564735) (lf 1564735)) (node (lf 14967054545) (lf 119855223881812) (lf 14967054545) (lf 14967054545)) (node (lf 3391829) (lf 1071957877122252832) (lf 3391829) (lf 3391829)))) (node (node (node (lf 79791760533807327459983364) (lf 1026904287253135384) (lf 118760007204926) (lf 79791760533807327459983364)) (node (lf 29140078338053) (lf 8412526029114077249560) (lf 29140078338053) (lf 29140078338053)) (node (lf 44535120453641) (lf 1035926877187506228) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129856929895) (lf 6272568599774962565128) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 9731940489) (lf 98961684070407) (lf 9731940489) (lf 9731940489)) (node (lf 15771984035) (lf 1053925883205468184) (lf 15771984035) (lf 15771984035)) (node (lf 62127843434569) (lf 8412697182392592056374) (lf 62127843434569) (lf 62127843434569)) (node (lf 1720444884026638398) (lf 972878683977744396) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 84023517546408279848181766) (lf 9060614208) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12282388643) (lf 85769423847452) (lf 12282388643) (lf 12282388643)) (node (lf 66526426882133) (lf 963880277192114248) (lf 66526426882133) (lf 66526426882133)) (node (lf 3391789) (lf 972878684648833046) (lf 3391789) (lf 3391789))) (node (node (lf 1946329101) (lf 119855828041818) (lf 1946329101) (lf 1946329101)) (node (lf 1441187619047604256) (lf 900814491930394668) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6913024067) (lf 8412697199984778100822) (lf 6913024067) (lf 6913024067)) (node (lf 3424613) (lf 8191246171619522560036) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1597573) (lf 3391859) (lf 122056931524646) (lf 1597573)) (node (lf 6375858207) (lf 126451891093515) (lf 6375858207) (lf 6375858207)) (node (lf 8338874188302428700867) (lf 981879284820557868) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 195719848296484) (lf 117656200872022) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 9887580933094851559428) (lf 85771235622940) (lf 8191291228506517274698) (lf 9887580933094851559428)) (node (lf 125906229436549) (lf 981868287690801176) (lf 125906229436549) (lf 125906229436549)) (node (lf 972888033719779464) (lf 1026919679543509044) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 131407344877742) (lf 7674593206973476683784) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14161191059) (lf 900819985864507399) (lf 14161191059) (lf 14161191059)) (node (lf 3288719403) (lf 7379508363183486566428) (lf 3288719403) (lf 3288719403)) (node (lf 5839151123) (lf 100064014827574) (lf 5839151123) (lf 5839151123)) (node (lf 3178765) (lf 828753600833699860) (lf 3178765) (lf 3178765))) (node (node (lf 48929945329673) (lf 109958679560203) (lf 48929945329673) (lf 48929945329673)) (node (lf 30239992635415) (lf 1026906485403975708) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610245001371) (lf 981894678385999944) (lf 122610245001371) (lf 122610245001371)) (node (lf 3350935) (lf 87971265249306) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3408255) (lf 108863462883376) (lf 4630585349)) (node (lf 10625473221738958618640) (lf 6641530511643681980440) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1630279) (lf 7896026217641687826484) (lf 1630279) (lf 1630279)) (node (lf 131407143526599) (lf 8634112179761805312100) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 647215) (lf 1053928081825431559) (lf 647215) (lf 647215)) (node (lf 12416508069) (lf 1026904284635758616) (lf 12416508069) (lf 12416508069)) (node (lf 13624713357) (lf 1053942375476887606) (lf 13624713357) (lf 13624713357)) (node (lf 2023603) (lf 7674728314962298044424) (lf 2023603) (lf 2023603))) (node (node (lf 46732801155093) (lf 1035927976698888203) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819226791) (lf 8633895967397272535068) (lf 12819226791) (lf 12819226791)) (node (lf 48933972254741) (lf 8053751872) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293463) (lf 8191327227616722354196) (lf 3293463) (lf 3293463))) (node (node (lf 101715631349897) (lf 126450682986503) (lf 101715631349897) (lf 101715631349897)) (node (lf 12416639157) (lf 8412526040109193527340) (lf 12416639157) (lf 12416639157)) (node (lf 69825364418591) (lf 981902372551442516) (lf 69825364418591) (lf 69825364418591)) (node (lf 3162443) (lf 93469226123296) (lf 3162443) (lf 3162443)))) (node (node (node (lf 7231862348606289805445) (lf 702645113813434392) (lf 14497022040) (lf 7231862348606289805445)) (node (lf 11208532131) (lf 774702704428941336) (lf 11208532131) (lf 11208532131)) (node (lf 127008023044291) (lf 98964502741044) (lf 127008023044291) (lf 127008023044291)) (node (lf 1630363545429098570) (lf 128651317149802) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 7600842271574581133446) (lf 981879282806915079) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 10994466657705893576714) (lf 981868289167409176) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7449862223) (lf 1035927976699134006) (lf 7449862223) (lf 7449862223)) (node (lf 16577781975) (lf 6272586616372495335436) (lf 16577781975) (lf 16577781975))) (node (node (lf 810731505810817156) (lf 9328820288) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1466419) (lf 8043681221830785957916) (lf 1466419) (lf 1466419)) (node (lf 135804250415303) (lf 1053967664244621376) (lf 135804250415303) (lf 135804250415303)) (node (lf 3162407) (lf 7305658333195195957270) (lf 3162407) (lf 3162407))) (node (node (lf 10671579283) (lf 1026938372113596502) (lf 10671579283) (lf 10671579283)) (node (lf 69823350956079) (lf 981879282807078956) (lf 69823350956079) (lf 69823350956079)) (node (lf 14966988961) (lf 125352379449428) (lf 14966988961) (lf 14966988961)) (node (lf 3539287) (lf 8191246169420499304480) (lf 3539287) (lf 3539287)))) (node (node (node (lf 13490004101) (lf 1053925884748972056) (lf 8191246189211708604484) (lf 13490004101)) (node (lf 10773132750418740527108) (lf 810731503863889944) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 48933166948361) (lf 98964502904884) (lf 48933166948361) (lf 48933166948361)) (node (lf 69826572574823) (lf 7231799291609604079624) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10805715081) (lf 981883683873701940) (lf 10805715081) (lf 10805715081)) (node (lf 26941055131661) (lf 83571340410904) (lf 26941055131661) (lf 26941055131661)) (node (lf 1513271052884099088) (lf 981884782378696758) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 3227907) (lf 108861046964236) (lf 3227907) (lf 3227907))) (node (node (lf 118208171548823) (lf 8053587979) (lf 118208171548823) (lf 118208171548823)) (node (lf 1482805) (lf 8412679153700431380508) (lf 1482805) (lf 1482805)) (node (lf 66526426882073) (lf 1053952271081701448) (lf 66526426882073) (lf 66526426882073)) (node (lf 3178801) (lf 7305766419586253045782) (lf 3178801) (lf 3178801))) (node (node (lf 86322065875085) (lf 119854821228555) (lf 86322065875085) (lf 86322065875085)) (node (lf 4765294659) (lf 1035922479140995116) (lf 4765294659) (lf 4765294659)) (node (lf 15504023779) (lf 981902374564741206) (lf 15504023779) (lf 15504023779)) (node (lf 3359079) (lf 130852890460196) (lf 3359079) (lf 3359079)))))) (node (node (node (node (node (lf 548869) (lf 3441003) (lf 936849888703545382) (lf 548869)) (node (lf 86321998758028) (lf 119856096591962) (lf 86321998758028) (lf 86321998758028)) (node (lf 6644359235) (lf 8043744281021662281772) (lf 6644359235) (lf 6644359235)) (node (lf 15504007363) (lf 1026938370838528086) (lf 15504007363) (lf 15504007363))) (node (node (lf 1138699) (lf 774704900767711243) (lf 8781623064364780814404) (lf 1138699)) (node (lf 15369281699) (lf 7896026202248525037592) (lf 15369281699) (lf 15369281699)) (node (lf 114912455614661) (lf 963869284357554228) (lf 114912455614661) (lf 114912455614661)) (node (lf 69826438324327) (lf 6493947543058389352456) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14027202705) (lf 1053941277911760948) (lf 14027202705) (lf 14027202705)) (node (lf 1351106279510458380) (lf 774704903452196892) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14027448521) (lf 1026920778652483638) (lf 14027448521) (lf 14027448521)) (node (lf 3449251) (lf 6493929535256949604372) (lf 3449251) (lf 3449251))) (node (node (lf 7896026202252887867526) (lf 963880277192015879) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 169328347742228) (lf 963856090620674076) (lf 169328347742228) (lf 169328347742228)) (node (lf 14564384969) (lf 8412679177889687191624) (lf 14564384969) (lf 14564384969)) (node (lf 3391797) (lf 107762206408726) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1204363) (lf 3408249) (lf 7453376411968333201450) (lf 1204363)) (node (lf 12819095707) (lf 128650914381831) (lf 12819095707) (lf 12819095707)) (node (lf 55530236715013) (lf 1035922479812231212) (lf 55530236715013) (lf 55530236715013)) (node (lf 125909249589412) (lf 1026940570264436826) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 95118293082253) (lf 85770967351324) (lf 122060286967896) (lf 95118293082253)) (node (lf 56628540203047) (lf 83570937298968) (lf 56628540203047) (lf 56628540203047)) (node (lf 12175328513094792527882) (lf 1053941276905127988) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 202317723713584) (lf 96766150443016) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 14161240211) (lf 100064618512438) (lf 14161240211) (lf 14161240211)) (node (lf 7449468971) (lf 8633886960198017777692) (lf 7449468971) (lf 7449468971)) (node (lf 14430134467) (lf 1035937872303685696) (lf 14430134467) (lf 14430134467)) (node (lf 3211535) (lf 936849887495585812) (lf 3211535) (lf 3211535))) (node (node (lf 10330573015638421438472) (lf 109960223506504) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 11437512784544503578646) (lf 1053928082228723740) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 999919527894007962) (lf 1026930674659786824) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3522881) (lf 7969885237237047148570) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630814725) (lf 83571943604235) (lf 972881985465417790) (lf 4630814725)) (node (lf 10805813401) (lf 8043483061248158040088) (lf 10805813401) (lf 10805813401)) (node (lf 56630687883331) (lf 819754096281436212) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407143297191) (lf 1053967665184194660) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1433745) (lf 85770967646236) (lf 1433745) (lf 1433745)) (node (lf 11879620745) (lf 83571340115992) (lf 11879620745) (lf 11879620745)) (node (lf 13557596300) (lf 7896107283534492270646) (lf 13557596300) (lf 13557596300)) (node (lf 2023543) (lf 8191264170624869285896) (lf 2023543) (lf 2023543))) (node (node (lf 83418980732527781374738436) (lf 100064618807350) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 62125695688749) (lf 85767544635420) (lf 62125695688749) (lf 62125695688749)) (node (lf 52232775720983) (lf 1053959967663112256) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162395) (lf 7305604289999667413014) (lf 3162395) (lf 3162395))) (node (node (lf 7969714099905612644488) (lf 9060614228) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12819194011) (lf 819749695819005996) (lf 12819194011) (lf 12819194011)) (node (lf 14967070927) (lf 117655797940308) (lf 14967070927) (lf 14967070927)) (node (lf 3211601) (lf 855785095008075808) (lf 3211601) (lf 3211601)))) (node (node (node (lf 581639) (lf 900803497418096664) (lf 7969876249829001691198) (lf 581639)) (node (lf 12013887651) (lf 774702707247513624) (lf 12013887651) (lf 12013887651)) (node (lf 8486466157489772093574) (lf 8633977045384704884788) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 131407411765419) (lf 7231790284410349322248) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 5435957261) (lf 94567060668460) (lf 5435957261) (lf 5435957261)) (node (lf 129204361732267) (lf 1026904285441196056) (lf 129204361732267) (lf 129204361732267)) (node (lf 14966972619) (lf 8043744286519220420662) (lf 14966972619) (lf 14966972619)) (node (lf 25233924214) (lf 90169349013516) (lf 25233924214) (lf 25233924214))) (node (node (lf 47830433718291) (lf 119856096297024) (lf 47830433718291) (lf 47830433718291)) (node (lf 3691405331) (lf 900805695434719260) (lf 3691405331) (lf 3691405331)) (node (lf 8191327264458147414166) (lf 126451891093568) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3326247) (lf 7305703369191469744150) (lf 3326247) (lf 3326247))) (node (node (lf 18143888236565) (lf 117656804900950) (lf 18143888236565) (lf 18143888236565)) (node (lf 11732696719070564040734) (lf 900814489111822380) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1712289) (lf 126452293746772) (lf 1712289) (lf 1712289)) (node (lf 3244383) (lf 118757993938976) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 548883) (lf 3309935) (lf 7674737338654227218470) (lf 548883)) (node (lf 2214846487) (lf 125351842578443) (lf 2214846487) (lf 2214846487)) (node (lf 14161584323) (lf 963864885774172204) (lf 14161584323) (lf 14161584323)) (node (lf 8634112179769926238370) (lf 1035945570093285462) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 614411) (lf 819740897712504839) (lf 8191264204709729747014) (lf 614411)) (node (lf 15369347237) (lf 8633895965198249279512) (lf 15369347237) (lf 15369347237)) (node (lf 119310502125705) (lf 8634058110177997701172) (lf 119310502125705) (lf 119310502125705)) (node (lf 69826438324271) (lf 7674566185375712411656) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1812127763) (lf 98963563118603) (lf 1812127763) (lf 1812127763)) (node (lf 95119232770189) (lf 8486276978811053899804) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 1035927977907241014) (lf 1728595) (lf 1728595)) (node (lf 3383707) (lf 82473304375316) (lf 3383707) (lf 3383707))) (node (node (lf 18143619768341) (lf 981894675969933323) (lf 18143619768341) (lf 18143619768341)) (node (lf 101167217918116) (lf 981870488190664732) (lf 101167217918116) (lf 101167217918116)) (node (lf 119311374549144) (lf 963880279473832008) (lf 119311374549144) (lf 119311374549144)) (node (lf 3359031) (lf 111060741341206) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597587) (lf 3506553) (lf 130853293113386) (lf 1597587)) (node (lf 14966841503) (lf 128651317035019) (lf 14966841503) (lf 14966841503)) (node (lf 125907571876035) (lf 1053936879261270060) (lf 125907571876035) (lf 125907571876035)) (node (lf 56631493189671) (lf 1035947769519194202) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 10537246853) (lf 981870486713761803) (lf 10537246853) (lf 10537246853)) (node (lf 11745419427) (lf 8043681219631762702360) (lf 11745419427) (lf 11745419427)) (node (lf 15772246211) (lf 98964503199796) (lf 15772246211) (lf 15772246211)) (node (lf 974899) (lf 936849886690279432) (lf 974899) (lf 974899))) (node (node (lf 46730922074131) (lf 981884783385329718) (lf 46730922074131) (lf 46730922074131)) (node (lf 11879702699) (lf 819740898383806492) (lf 11879702699) (lf 11879702699)) (node (lf 981902380672499858) (lf 109959619084352) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 3326223) (lf 1071957876316946452) (lf 3326223) (lf 3326223))) (node (node (lf 101715094462601) (lf 117653516222475) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015777091735) (lf 85770363600924) (lf 105015777091735) (lf 105015777091735)) (node (lf 191321063718940) (lf 1035937873914544200) (lf 191321063718940) (lf 191321063718940)) (node (lf 3342661) (lf 90170691190816) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221568645) (lf 117656804573195) (lf 972886383511928902) (lf 13221568645)) (node (lf 1335331) (lf 702645112269930520) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768159698950) (lf 963869282075672628) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1071983720075411622) (lf 125352782266468) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1695883) (lf 85770362912779) (lf 1695883) (lf 1695883)) (node (lf 101166882275492) (lf 8634040080386325397528) (lf 101166882275492) (lf 101166882275492)) (node (lf 6376005711) (lf 8633977046484216512566) (lf 6376005711) (lf 6376005711)) (node (lf 8121147447) (lf 8781623031379431981064) (lf 8121147447) (lf 8121147447))) (node (node (lf 99516339626131) (lf 100064887291958) (lf 99516339626131) (lf 99516339626131)) (node (lf 62125695672337) (lf 1035913683047809052) (lf 62125695672337) (lf 62125695672337)) (node (lf 65426780905495) (lf 1026940568519524416) (lf 65426780905495) (lf 65426780905495)) (node (lf 3244321) (lf 7010483406417541988374) (lf 3244321) (lf 3244321))) (node (node (lf 1269787) (lf 8053751819) (lf 1269787) (lf 1269787)) (node (lf 12752076954) (lf 8486322023603420708908) (lf 12752076954) (lf 12752076954)) (node (lf 122610245099727) (lf 1053962166686400596) (lf 122610245099727) (lf 122610245099727)) (node (lf 3277139) (lf 972878685319921696) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1630343) (lf 981868290710913048) (lf 108864402407486) (lf 1630343)) (node (lf 29140078338083) (lf 810731501447970840) (lf 29140078338083) (lf 29140078338083)) (node (lf 48933166964805) (lf 963869282075836468) (lf 48933166964805) (lf 48933166964805)) (node (lf 130857655943338) (lf 8191020976244990836744) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 3288604689) (lf 98965375156276) (lf 3288604689) (lf 3288604689)) (node (lf 11745452195) (lf 1035911484695953432) (lf 11745452195) (lf 11745452195)) (node (lf 16040845519) (lf 963870383332311094) (lf 16040845519) (lf 16040845519)) (node (lf 1720444884563640414) (lf 91268860657676) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 47832447049751) (lf 126450682822667) (lf 47832447049751) (lf 47832447049751)) (node (lf 12148170915) (lf 1026906483659014172) (lf 12148170915) (lf 12148170915)) (node (lf 9076798001593970114710) (lf 128651317035072) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260715) (lf 891813891356016662) (lf 3260715) (lf 3260715))) (node (node (lf 18143888187405) (lf 1035947767908483083) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356162593) (lf 8486403088396713525292) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181475939) (lf 8053981268) (lf 7181475939) (lf 7181475939)) (node (lf 3514795) (lf 972878685588357156) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138821) (lf 3457393) (lf 8191291208715307974694) (lf 1138821)) (node (lf 4228112411) (lf 1053968763756265483) (lf 4228112411) (lf 4228112411)) (node (lf 15235342531) (lf 8486484153190006341676) (lf 15235342531) (lf 15235342531)) (node (lf 195719848542244) (lf 1053959969005453398) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 1663115) (lf 85766202163207) (lf 8781623065464292442182) (lf 1663115)) (node (lf 99517413499013) (lf 900803493190172696) (lf 99517413499013) (lf 99517413499013)) (node (lf 972891882211819716) (lf 8634103146174271488052) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 131407411994831) (lf 90169080578056) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10134659219) (lf 98964502642699) (lf 10134659219) (lf 10134659219)) (node (lf 96768634470540) (lf 774704906270769180) (lf 96768634470540) (lf 96768634470540)) (node (lf 5704933395) (lf 1053942376819408950) (lf 5704933395) (lf 5704933395)) (node (lf 3260681) (lf 7305631310497920057364) (lf 3260681) (lf 3260681))) (node (node (lf 48930482233367) (lf 1053952273028038728) (lf 48930482233367) (lf 48930482233367)) (node (lf 101167217803412) (lf 8634103132980131954716) (lf 101167217803412) (lf 101167217803412)) (node (lf 6107586635) (lf 8634058121173113978952) (lf 6107586635) (lf 6107586635)) (node (lf 3244351) (lf 8781623039076013375510) (lf 3244351) (lf 3244351)))) (node (node (node (lf 872488965) (lf 3416479) (lf 7305793455477668479024) (lf 872488965)) (node (lf 35736342732817) (lf 9060728952) (lf 35736342732817) (lf 35736342732817)) (node (lf 125907571875973) (lf 819754092523339828) (lf 125907571875973) (lf 125907571875973)) (node (lf 13208400242012121219110) (lf 119854821408858) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 385035) (lf 1035913685262712860) (lf 385035) (lf 385035)) (node (lf 15503646887) (lf 900803496814116888) (lf 15503646887) (lf 15503646887)) (node (lf 8634058124478159274122) (lf 981884780365217846) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1666396739890462770) (lf 1071957875511640072) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 46731190542357) (lf 1026920777309929483) (lf 46731190542357) (lf 46731190542357)) (node (lf 11745452199) (lf 8043600157037493141532) (lf 11745452199) (lf 11745452199)) (node (lf 46734814781461) (lf 126450682986560) (lf 46734814781461) (lf 46734814781461)) (node (lf 3211543) (lf 108861583835156) (lf 3211543) (lf 3211543))) (node (node (lf 101715094446217) (lf 125353386082388) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076626847213796245654) (lf 7379508371979579588652) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825364451407) (lf 109959216758856) (lf 69825364451407) (lf 69825364451407)) (node (lf 3293511) (lf 7969741125347505913888) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11074183301) (lf 9060614155) (lf 972891881070067792) (lf 11074183301)) (node (lf 3422871587) (lf 6715389545532692463640) (lf 3422871587) (lf 3422871587)) (node (lf 127007486189767) (lf 1053941275965259828) (lf 127007486189767) (lf 127007486189767)) (node (lf 1925227) (lf 126452293894246) (lf 1925227) (lf 1925227))) (node (node (lf 1433759) (lf 94563637493767) (lf 1433759) (lf 1433759)) (node (lf 101166882259080) (lf 8412697165899917639704) (lf 101166882259080) (lf 101166882259080)) (node (lf 7449731147) (lf 963870381587464246) (lf 7449731147) (lf 7449731147)) (node (lf 7986798679) (lf 6051207673089068548108) (lf 7986798679) (lf 7986798679))) (node (node (lf 99516339626117) (lf 5637668871) (lf 99516339626117) (lf 99516339626117)) (node (lf 11879702701) (lf 85770363207708) (lf 11879702701) (lf 11879702701)) (node (lf 119311441748167) (lf 119854821228608) (lf 119311441748167) (lf 119311441748167)) (node (lf 3195173) (lf 7305649325995941199894) (lf 3195173) (lf 3195173))) (node (node (lf 10537361555) (lf 9329164372) (lf 10537361555) (lf 10537361555)) (node (lf 35738356211759) (lf 900814488306450476) (lf 35738356211759) (lf 35738356211759)) (node (lf 1827033) (lf 1035953265466703956) (lf 1827033) (lf 1827033)) (node (lf 3490133) (lf 104464342564896) (lf 3490133) (lf 3490133)))) (node (node (node (lf 9740205138888510980100) (lf 1035911486239457304) (lf 8781623061066245931070) (lf 9740205138888510980100)) (node (lf 55528894341157) (lf 8486313005409049673752) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933166964745) (lf 1053941275965423668) (lf 48933166964745) (lf 48933166964745)) (node (lf 69826572574827) (lf 6493929528659879837704) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10805715085) (lf 98965106884660) (lf 10805715085) (lf 10805715085)) (node (lf 8633859947400709554314) (lf 1053925883742339096) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 62127843385361) (lf 8486484158687564480566) (lf 62127843385361) (lf 62127843385361)) (node (lf 3162371) (lf 12349177868) (lf 3162371) (lf 3162371))) (node (node (lf 84023517546408279781031942) (lf 7516717067) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12282388627) (lf 85769960718364) (lf 12282388627) (lf 12282388627)) (node (lf 48934106603545) (lf 981894675970031688) (lf 48934106603545) (lf 48934106603545)) (node (lf 3440941) (lf 999900282413105174) (lf 3440941) (lf 3440941))) (node (node (lf 10477894764999764770828) (lf 119854284357643) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1441187619047604256) (lf 963864884029325356) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6913024035) (lf 8486484176279750525014) (lf 6913024035) (lf 6913024035)) (node (lf 3457381) (lf 108862657576996) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1138823) (lf 3424627) (lf 130853024677926) (lf 1138823)) (node (lf 10805829787) (lf 126452897923174) (lf 10805829787) (lf 10805829787)) (node (lf 1613893) (lf 981879285223211052) (lf 1613893) (lf 1613893)) (node (lf 125909316706469) (lf 8486529214475047567450) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 9887652990688889487364) (lf 900805696441352220) (lf 114362765934666) (lf 9887652990688889487364)) (node (lf 8412526040113556504708) (lf 1026904284635594776) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 972891882211819656) (lf 8634112153373526245428) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 131407344681134) (lf 8191102041038283653128) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 10403111059) (lf 900819990092513334) (lf 10403111059) (lf 10403111059)) (node (lf 3288719399) (lf 810733700471226396) (lf 3288719399) (lf 3288719399)) (node (lf 6107586627) (lf 109956800512064) (lf 6107586627) (lf 6107586627)) (node (lf 3195149) (lf 7305658332095684329492) (lf 3195149) (lf 3195149))) (node (node (lf 48930482233353) (lf 109960491827272) (lf 48930482233353) (lf 48930482233353)) (node (lf 34638307581975) (lf 8634112140179386712092) (lf 34638307581975) (lf 34638307581975)) (node (lf 122060489244874) (lf 8486529204579442917448) (lf 122060489244874) (lf 122060489244874)) (node (lf 3375425) (lf 972878684917268506) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1409392645) (lf 3441023) (lf 114361021104176) (lf 1409392645)) (node (lf 10625612834976808796176) (lf 6715317487938654404632) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 47833655337027) (lf 8043600170231632674868) (lf 47833655337027) (lf 47833655337027)) (node (lf 131407143526567) (lf 1035953266137808996) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 81605370723245044590002182) (lf 1053928081825431563) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11208532105) (lf 1035911484024717336) (lf 11208532105) (lf 11208532105)) (node (lf 14027366541) (lf 100063074844726) (lf 14027366541) (lf 14027366541)) (node (lf 1859795) (lf 8191237149027105013768) (lf 1859795) (lf 1859795))) (node (node (lf 29139004465157) (lf 1053942375476805639) (lf 29139004465157) (lf 29139004465157)) (node (lf 16040452263) (lf 819740901605031964) (lf 16040452263) (lf 16040452263)) (node (lf 5704818709) (lf 8456405056) (lf 5704818709) (lf 5704818709)) (node (lf 3326231) (lf 118757188632596) (lf 3326231) (lf 3326231))) (node (node (lf 119307817394313) (lf 126452897726548) (lf 119307817394313) (lf 119307817394313)) (node (lf 101717107974297) (lf 8633886968994110799916) (lf 101717107974297) (lf 101717107974297)) (node (lf 12913148743045081579550) (lf 1026938369496236116) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3195211) (lf 828759099197227040) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1105927) (lf 810731504870522904) (lf 1071975470918910040) (lf 1105927)) (node (lf 11476967587) (lf 7895981166252251250712) (lf 11476967587) (lf 11476967587)) (node (lf 127008023109831) (lf 900818887158333492) (lf 127008023109831) (lf 127008023109831)) (node (lf 1630363545429098538) (lf 8456700016) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1187857) (lf 981879282806915083) (lf 1187857) (lf 1187857)) (node (lf 90068884478223274941366282) (lf 981868289704280088) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027448523) (lf 1053942375477051446) (lf 14027448523) (lf 14027448523)) (node (lf 16577781943) (lf 7453178237092054122508) (lf 16577781943) (lf 16577781943))) (node (node (lf 810733704834072708) (lf 117656804573248) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3691421747) (lf 8412616103305648078876) (lf 3691421747) (lf 3691421747)) (node (lf 119311441649815) (lf 125351842578496) (lf 119311441649815) (lf 119311441649815)) (node (lf 3211559) (lf 7674593214670058078230) (lf 3211559) (lf 3211559))) (node (node (lf 14698143899) (lf 1035945571099918422) (lf 14698143899) (lf 14698143899)) (node (lf 69823350956063) (lf 1026915279751872556) (lf 69823350956063) (lf 69823350956063)) (node (lf 1826977) (lf 125352782102612) (lf 1826977) (lf 1826977)) (node (lf 3391835) (lf 108862389141536) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10268844169) (lf 1053925882802143243) (lf 108864805060676) (lf 10268844169)) (node (lf 10773348927599370608674) (lf 810731504266543128) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 48933703852041) (lf 8412679166894570913844) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129856897103) (lf 7305586267904576503816) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 11879456905) (lf 981883680853491723) (lf 11879456905) (lf 11879456905)) (node (lf 24741897609229) (lf 6641602571436743295004) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396716465226540187664) (lf 981884782781349942) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 3260675) (lf 114358605185036) (lf 3260675) (lf 3260675))) (node (node (lf 118209782161559) (lf 9060728896) (lf 118209782161559) (lf 118209782161559)) (node (lf 29140480991253) (lf 8486466129995403804700) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526426865737) (lf 109958679658568) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211569) (lf 7969849206241004863510) (lf 3211569) (lf 3211569))) (node (node (lf 88521223348365) (lf 119856096542810) (lf 88521223348365) (lf 88521223348365)) (node (lf 5033730115) (lf 1053936877918912556) (lf 5033730115) (lf 5033730115)) (node (lf 15772459235) (lf 981902374967394390) (lf 15772459235) (lf 15772459235)) (node (lf 3424615) (lf 93469628776486) (lf 3424615) (lf 3424615)))))))
set_option maxRecDepth 524288 in
private def p36037 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e743f647cd8f3a1f323d7c79d0f5d1f863f5880e8eb71fac3ad4783901a1e0a382c80d0e091f4640687e88ea320343a84369906a0da237dc8350df51d5e41a87568d6f208435b47cf90361ada2d7c7e10b5d1e0e3f185ae8a471f4429147058f9e148a1b4c78306d1004e38280128e031c0400946ff8dfe004a37ec6fd00251bee37d80128def1bdc009423b81d2018411d512b80ca44aa07ec22301f90cde04a8336857301b415c42f7812a0bda231c06f08c5060e0358182831301ac0c4418b80d6062a042c069010902d604880b4830f01ac0c3418580d6061285bc093216d078e04981e288cb01bc232446780de119a230c06f08c106f60d481bca1bb104c86e50af80da42ba8d4c06b044206b40c1423b847601ca8d3c60b0065453e18491158f161de640c87788ed703ac88a41ab80d608840d581828e7b0c8407783ef06a516ce8a7876a82ef16cc8b381770b6e1cf43cb83e68b6716d42d99153a2a60f9a234c06f08d11e6e29285a48f2f1fac3cd47618ec2208c3cb47d7843200323a3c71d10661d1a3b2c0130fae1d928d2c10b031e05c28d1c40b0875124602784908e5720343f485c08557019415540bf8e5602fa8d0c10709c20372399c80d0e65467e3d88710a33b1ea43d383f8a33710946ea519987820eca8cbc091012e13128a1d14304810ab615680bea2570c9489547bf906a1efa8cac095065e0372392c061017e1c94419871100ee00148965149817e45240b947b381221312394c0bf0e4a1ca441988230e221ecc8ca844a896f025c25b51918f8a13e210bc217011646428cac00700ed464e1cf800ca323043c1cf9166a31f00dc04f518d8cea2e928c5c7150ed91cbe39780bea31302fc39288330e2201da8c3c061032a05ca8c2c725017d44b689682aaa2a7461405f481d906e207435b513780c200ec0394c27832a03a418f800c8e330184893400d80c21c643f587650552003400291368e33018438c873d22a50ab661382aca30b1cac3ccc80d0f3144ee00980bf22761bea3b8c7eb0ee11eb641187aca307097c18b41bd822e06f2393c727017d434605f90d109f1460605f84ff21a34344392517fa2f60fe211dd169047545f638a872085bb023416e51438e721d3a391c7710fd61c8a188c09101f20c448a1517b90521e8a8bcd17714f231dc09b8b26a2ef45dc09a813d16e545de560814314991f5e3f587008e171c2c3eb48438d921b9a3efc8370fbd20a641588288e5b1cb405f47db8fb61fbc42147d5906e1f528bac18f070545ce67c85a919bd45c68898380a2df160c66f514181ee450241cc83b107244628b6c34305a91d7607a875c902f03140658816837b01ac11583af030503f60de80fd04991da64198768a2d7208c3b051698e9e1c564118714a22b019488a516780c602fc8a48176a2cb1034264516381120c0404f51618702457e88986e6a2bb1a8c6895115807201ca3bed1150dcd1c7e41a871e86ab1df41aa5147a1761fc28a1c0530169309e8a387608ebb024402480b48e0719dc61346f98eba1d9437c87030e221edc8a1515b8e5202fa8a1d14300ed456605f844d0e52455e41187b2a2ab1d943f587b6a2a701cc0018170a2a3026c1a9871f229f20d43bf514d89be03728a5d149017d45168a280be8e73208c39c51498e72451e4118728a28b1cac8728170a287001c2265141812207fc40b473590661cd289fc063007603a40ca912780e602fc8938710a26744cc3ae513d90661d723d8c8330f6144ee41a8726a2731d2c11e473b8e7620343b1513782e201cc89ac735226720cc38847318e9a20d439850db812e436a898c7030ec944be41e8805906e2012896c765017e1c0c396512b84aa0aa2894c3530efb02fc3be912790661c9240bc05101691c263848816a24b1b2438786f0a24716a460e512189e6130285fc6c9217d1e5660a85a917f51c3638687948e171c2c417470f8e1e20e288fc17f076d447605484c8a2371b2c37251198d921bca88bc6e9222b0e0c889c8270f0f20dc3c3470790521c1c3d183f08e1f1c3c41286e8a2230d0c1f8510f8dae11142a8510d86d60e42885c6c90dd1442636a86f28f1f20ec3c75107907220ec3c2510586be0e0a881c083093d44060b683a6903f207c35b47438e161d0a3ecc83b0fb143fe1e683cf06f20bda3c4c82b0f11183e016802f0c1d43f60548249040943ee0b68552a1f30d4411c83f8866f0cdc17b50f78a2614843d5c42b00261eac41986f6a1eb12c426050f3907220ec40850f18daa0f6c1d250ef879a0f44876c09504be0ce417b50eb812e139420984b6a1d311cc76250e780de118c36e8460a1cb203439d50e386da0e3a870c09507a1437e06780d50065098e13082630d89159e36e856700de139423150dd80de139423050db89ce12da86cc4ef01b9435e08e852ea1ab1ae435f85688fcb20cc3f250d389f21ec4868c8330f8915b62b686bb0acd433e1498628892301a408084910109433637386172197209c3f9c8370fe5432636186bb07820adc1db50c78d861aec112822707694316057850b0492132402c8208a18716dc2cc84d70ddd430608e81270405141e283850d01b942fe37386f1217b209485dc83b107142e6366857d0dd142de09381e2a16b1b3c37450b38dd21abc1c050b1869a1aaa857c265066e0ae2856c34d0609) (ReplayFast.packedGroup 6 0x37aa817d02f24be4984421882710621fcc3d3926307e6356a931c61d07e634dc2128d26a4c3379c2d48e2ea4bf1b2c92f86e7104e20c43f987a724260fcc6b1525f8d961b9c85f8827106219f43f987a724260fcc6af502fa05e497671685a91bc9495e36e86070c9940be92b9255205e19f42d48e36a05f410c7a28f051f363b4c81782fd0322299292bcdf3180634f46f7867d24ad20e641c8824a4b742ac80d8631212949662f790cca4af0d3482152558b5238ea929c5a91b35494630e9247a1961b9a1d5c3c506da088c1268587248e17741f680cd01a60ce41e881f903ae0e541d58291050a493c24f52478b0e088c92380db07d9491e1d18223248e48e406683d103f2075c1ca91a905220a142b6924f88a200ca1d1c06b074549361118836a49714948fc52498bde186a923d23901ba024c1e852458b52354a921c5a91c6549068ef865ea47f1a9c91ec709105948ee8f990b4a3a7474c22543ab85920e541e243a380de15b210ac3a30d5e0eaa087c215021d14f6022853ca473025419c80dca46f0dec01952358df61c4a919c7130e3e20028a4c0632291462e8c582dca463095416e522f8c0e48b636f86c48b670c741a985b305b9452e112811f031528262728a0882eb083c8a58174a457197c914c3d5244f0b641e552258b6e1a34377521b81660822909c5ed0c2d480e3ce87f0a3d3054c1c84a2185160e3a0b0c5250b41056e0b0801902b5287633b86f088ab115450e4a1986720fb250bc6150bd619aa504c41308c527be30a87ef100d2786359861a9383202c3bd90ac92df1e341c0493d8d82189a429c4b12399115622a88271086288222ac45514122014429921291c71acc30a48b986da0f42429c853138116662da859890a7115450485a913de12c4429841f084a486a429c4551412288436485a913de47344f085750dca209485d87f30c2a16b42f588b90cd619cc49e86f088ab11544138775100a2884047808d12de28643308a172446238c429808701160224046920305da22e48d785ab23d1488e044808d23dd488614c8394a43f02cc0ed8206932b1b242ff84b10b3e2654335521d8dc215ba1dac6e10769481e04181cc932b19cc2d886ee90f30d7c1ed83a688ab481c22a89950afe270222ad2070ae2214c0438509086613044e085750b06278443c84a1092e1884314804d08aa11442ff8603096e00cc2e2817b21a9486e4ca850921e948660ed92178962169290ac2470bd1484e8f08a16a4231b840bf83b4a41f0bb41e846618cee1982906c5ff0cd524f61ea8a2103b60f341b9893d07b625ba905c4b10b3d48263018032a40f442c510520588661322901c5ff01660bb433883191dba12bc14d828903ae00ca8fed1fd0705480620f8614a3ff180c3008032a3fb1abc37451fb811e023433051f983b616828fbc6cd23eb1ba48f9d17b07e547c6124824301b947be1a68306a3db0f541f951eb85da19b28f4c4b113dd479e0dd8202a3cb0bb41e551e384be0bda8f0c08f011a47728efc829100d47762f78662a3b701943db91572262456c00482aaa3b3024407b80dca2cb459425b519f889a467c03b51d78c0a19aa8eac72d0f2e0f928e9d19f00e906ae08f81aa8b9f173c292859e8b37166c85b51d18b1a17a28e7c219073e05c28e6c5250b8a167a8d6c71100ed469e0598204a13b1a848d6869ea11f18348d3508da11e133c26c908ca11f4274266908e8c7b18f432186c4a3970ccc1ad4417882e10543625133a2660aaa8e4c4e108c5471e1b5838ea38b13ac23451c3845a060a8e0c33506b546fe2ff8620a37b46e41f651bba26244aa0e8c0e1006e01ca087c10f03a146e61b983d0a1b308bc86c51b78d421a7c8dac6050ce146ce1fe844a8e9b08f404e871f0e9908ee41d843a83d300dc0f4823aa36313bc8c350d9868243628d7c5ff0ce146b63028650a35745a411e51a589d6118216fc2fd05bd46862708460a31f0e043c387a107e144e63de9138a30f0d043505185829e0a14019453d8a7a051a8aac14722a31ccc37f513f8ce217fc306829ea26b098c14f512d8e2a01da87bc7cf0f0943a6115811703051c8e38a807285bf026c39182dea1c344d40394c278f4e0fca41dc411081e1b1227dc6a309a213ea41bc34107d920d63c78784904703940208301104520ce1c683b980ae05721d8c3b10d7a0ee2415d155089905de10e8176904702248a8482180ca44b2156c0650559207e28f90f68df3019c37c481b841e44fa2b3c5670ad1085e19482169033024c870480f841e4692406c06f2341202610791869007083c61348018112463a3ffc47f21d101de030807680e70184039407580c201d20e8c08b03a10aa603282a8813f022404f40a38112028a16fc08d05bd1136033844c8137022404d44a7811e129a225c0670895113e033844e82e7018c0b9417580c605d20b8c06302e1129604784a4813b022404e40a181120282170c08d05c11ff6415881e8feb20ac3ff479390561e4a3a0c82b0e811fbe41587f48eeb20dc3ba4749906e1d2237ec8230df91d6641187588f7b20cc8c246f790661bda3d4c8330f791e9e3d487a68f1b1ea43c6477b8f521dea3a2c7a90e891eee3f787ba8fef206440447ed903220023dcc8190f711fae40c87f68f9f20ec3e747e99076200a3cec83b0ff9148e3ce85228fc7)) (q (ReplayFast.packedGroup 6 0x4bca7edc06f20a50e8636686e8801b4c840359319001a11dc7ca844f209a4c640068477074216c41d190412652179c0ca8fe6874301b480d400d80de01b4809806f00d63e34826806f207a4c64037800d033206542f38fda801b0c7c98c80eb089e086c98585b1074600348c9839907420e74836854710da0f0c4f2877d11f541b6037906d2657034c06883eca653136402f821b0a9a213c075831f0f7a4524388800300e54c2e985931980d23ad40348ecd089e16c41d193110bce4cb2988c06f00d23b12826c44f0b620e8c037806b00d24ca4826930b1d5a39e475885e703964c44745504d80de4c64826847708ea415a826d04f08fe4132994d32926414c76034931f26394ca606980c300d60b141ad85e705f24cac997932708ee12fc7f38f951ff64ca4780532f889e16c41d180691d9a4cb6227806b00d215144f289e71d263a144219311104e0f0c1e0878711f64414495532b80de01a4762806f212a12fc037806b1fbe3fdc7c68efd265303a40ca803b226e45f404f5095a0fe11f484a532788e211dc842531f88ee4c7a990c06f00d24c9c3ff932926423b0a994c4771d954c9e992931f26414c960348ecca63f11d48504ed184aa2082227c44f263e3b42991ca31069a25ea98fc06f263e4c842ed9098a64301bc8b3531f88ea11dc85385db21413b46227806f00d23b447628069263b3b3403484731d954c6e41c8842a63301bc0348ead1d6211cc7574ed18bb63b423bfc7570efd4146762846f1d813fd636789e3a2be441246dc9e312be0d3446d4ed180d23b42227c44f00d2175c7684fe380d23b2a7eec1db22591ac635886349f2311d4829444f889e175c0378f910bca17847ee4f919f2201bc0358021002a03a498c90511f1606ec107815d02b20e340f28fe31fe94c6623a85e121453f8e8d591369f2301bc03585e50bc2175c7ee81951f1611d47c84fdd9fc611d47ee416581de059298bc82725e31e1c8825167a12611fc84a4f438b5221ba227c44f00de3cda227d2f108ea11dc79f8f3b0baa3d0a12cc25904ae1f3a202c6310656456c8ab844f001e101c202916707420e7498ac6e526271f3c4125311832e1524436530f8bfa188a986c6bf0d7215aa319c7bb105d059618f805f0e4e1cb496986fb226218cc317811102260aa43e78165104a1b9444046538f0e0e1a327c6530d72193a985c06f20ba11dc8294fc99eda06547e45309a09611c48295307897e3bda982d2bd0dd54c0e36486eea60312c43354175873e0ca40ba52ff8166132297ec25125a54bee20184a4a5f31e1c1c052f78bda185297ac2770c394bce0348eb4a5e301a4738519f802200148cf52ef80d601a474252ed80d23a4a975c511221d3cce4c18143113d399e0378e6708ea11ec7994e6780de01a4734846d1ccd4b8e035806925c505960b4816522754ba623a8ed0a31f0d7c8c752e79d62065c73c52e39e2a4b8c732806b00d24b960c78e78a5c701ac78a80691d153c5678a819503363c2278acf1503223d327e8c1951fa14b861ed910925bf0fc496ec7a710894b6e0ed8202a5b31e1c1c152bf86860b42446c88d257d24ee0b6893a9f9701bc03580691ede3ab40ca8fca927b0a6449e838ea5af01b4035836b076d3f3603580691ee63abc0ca8fcca5ab01bc03687b58bfa1942003c7170f6a11d4225800700e94b4e18f88208df31be4155512d86e60f323e4c32b055503d627c912d0f91012602480f501091eb626584a508561eb43e052d187fa12f475e52cf8a4e4b3620d86c4a597030c060840d00b200ca964c4a90b9d4b1e8f986eaa58b16b467052c3a2ca1312960d2c12586292409e8b6ea58704d40a18abca58329d4591813718e54afe42e886b0286217a446d2bf111a04f445352bf826e04d447b52bd904e1fcc30a52bb8dc21b1295cc425256f17bc30a52b5877e4432959c5250b3e28242b74385a5661fac30b86ad0d661b9c8898384a5671e2c416838525631abc37352af844648e2956c4b1098d4aae2fe8620a5531b842b252a791c60e0a952c4ab098927be33b85ef13de1972951c677249217bc3f887e90cb94a8633a929f8be6197294ec0b3062d10de217843700654a6e1ed83f2a36b025c04a91b4a5331fbc40a52978bde185c4b7c96f0ff54a56048809505320c62949c28b06294a461458396a26744cc03b420d812e024c2d141e9841a07a2947c40322754a3685d86f0a507025c04a91af012200ac00b9282a51719cc37852898106162c22c849ca50f0a4c31152858b0604f488b5283898e1314284843aa5031b3c866527f8fd61e2a93ec35f026a0e0a93dc0910126081a93cc4d70d2a1f8439652778bde185a880c6db220149d63679274a4e749cc1d35275874e1ba4939c70d10611e6e04b80930f3548ce01b923300e949c60488093048e08120d6c091012606b40d482008ffb1ff441f46b18d5a1ac42a8426784ce09a4362526f8d8a09a41e8526d811a0c74396526b80ca094437b526982c212da933c329043a456a932c25104f9498e0aa8396a4c31b4437852578206493611180dca353412423d9056a1670fcc3d087a30f0e20a4859502f809a02121d5c223049a49341d582230bbe492c1e2836d07aa08c41f680cd01a60cf4199833907a207e40fd81d7072a46a413682c905220a1414582930066495c817525fa486) (q (ReplayFast.packedGroup 6 0x38c42887210e3e1ce405c8173017a10fc3194735801a00fc039817704aa07040c680e725da083c227444380e6110a2e1c20f01de45222a4c089088701a473040b98e6e02e4393431185ba1dc493641eb8e9e1d2c39c87bd0173110c0b9409f80e605dc2f0816480e705dc12a81c103ce11c40398311013e12fc7ec409f862205dc12a81c100da3eec18881e7001a00e40bb82550216027c0e0818d00be3b9407080b9058a3eba04fc31100e605dc12a81c103ce003404f80e101d63b8204fc1c1031a042c7e2876b0e221cd4391809f0baa3b8a04fc76b0e261c7c01c809f02161dac3888735239e1c4c38f8039013a0bf40f58f9d1fae0f1c7de431180e6079c238800d02ee083c0748039031a042c2ea8517089e0c443918f028883083c08584410e721d3c11e81ef1df1145e07484bf21c211063919088862303a4870407383ce00340bb807304a902e60448251017244dc21f92348173094404480e1226e1c4439a913d24d605cc22080b9055501ce2388475038201cc81f908108ea030c036801520323f9418881e503de3bfc25e80b5058a427c1868ff9011e134c40d902c80e703ac23a8039031a042c03987110e6a1c8c2eb90a282ef079c98e81e7001a145c0c88069025601ac0bb81c70a92176c74045498b6215341d1886c82ef00342ee83a30462079c28b84770322042c02f8e81043613642a687230a92213c4af873f0fc61bac2df85c310621e9c1f983f907b60f7407581769d03079c23b90a68a9315344f2451783ce4c7400693250326079c2a48e811d0e177412383a3115627942bf85170b562762743c06f00d621b42ee856c9d03064c2a4812b00de01ac03481c710da176c2b64255801a01a412a8fdb1d0206440c98eb09d033f6c0f3806b00d239e423b8f7484ab01a412a8eb48c6700fc044810b041e18cc07187210e3a1ce437e87bd054605c212ac1e700de11d412a80e126124c1c82c4255801a00e403981e708ea003401c80d300de01b4035805f00461c4438987a90e3e4c248068f7920b2042c25c84bf20aa3bdc2698403094e027c12a865705f20bdc8124723843615340b941e7a6221c8c0f34e7d8602094418f8e7d0e421d648b5926505520df41cc83c49cfb0c0404d4e6b843605c242ac34d07f11da683f847b21251c8e03785e50bce459a0f3c1e700de3f7a0f3d31103ce003407480391cd62152188c20f01d200e48d541e78e464c44006819b01d2030c037806d00d600540f281ef03ce39f48078f891df63e9410780b505f21da4188830d1fe640a489b8251064a462a3b4c06b00de3e24036900f20763a1c3b591930e2241ac3b483c7246240a273ec06f00d63e34037806d202600340f28e7d03de01bc77e80d10042078c988800d0186005405a8e8106220c3423d806f1d463af425e8e951fee40ac047881a9d7b11ec79a4ea380de133c2658e95097a167483e4e9580de4242740c20f033603a40378e871d463a5474084cb21213a8e743820f08f6066c074806f097a40dc401919307324cac8324e95811a023c81383c7232641a2743c06f063e0ca41929035078e4082740c20f033603a401c805f224d39f60f3806f1f51206e192881a9cd7083c8d54e67841e03a48d547238e46083c42ac06b00de3e32391d311001a066c074803910aa1c8c3a74855a62200340cd80e9047a01bc006931110aa07bc77e485583ce07940cd806f00d204ac068806b004212fc25d885503c647347338f850bb6178483e81c720f6151c4364e678186005425d80b5025601ac03485db0bc2167c0e386c3111a21ac1ca8425053221ca42ac06f1f46178423e8fa68c6707bc3194255811a095437d4851807e18ce071809c8a2f15c4037806b135a17142b6444f83de1d3210bc6e50c6612020b2c06f00d23b14760846d1d95003628b8855001a01bc03481651d8a01a47608069042e10162f18e92842f11b47f141658a2e01a475a851700de01a40b28ec4837701bc03686dd0ca10596227800d10aa145c2f081bb0a9a05920ddc06b00d239f42368e8082cb085c22788550a2e003498c85e1080a00840dd801502ba0e340ac84d9042615c406980c300d2132442884c125fe0d6c46d8ebd25a23a547518251008e059246dc46d1d81085e42a8517001a113c98c85e1080a136410989e713ca085c264440580d2399c735421792be213c2b880d3018601a402f81bb10da08d411c88ab080a4bfc0fe912506b6236c10b8e86a653057473853198a2e40f603680691d41145e00685e1207a11ec28b806f212546ae0ca906da35601ca81ec8550a2e3cd6037907e90af20b4375451788ea11c442a908108e2215442b800d08e221542f18517032a3f6228bc85500de4c24006885508e2145c0dd8f348a2f2154238844f001a136442b854d043615c4440886b0dd6209c3ea85410a2e144c0b9885b8b7e1f8c39f485780d63e1a42ad03d001a113c2d8846b004a008400a906d26312146046808f10b2215c426885b0dd616a44138851100a214c3308854a633003498c85e11e754c6698c806908ea39c298cc06f26323cda990c25105514c6681e800d089e16c4235802500420054836c1bb087605741c6858f20da188a985c67d0c694bce38586eaa0db01bc03586bf0d7215ba826c67d07b649827edc5e11fb540f67ed85e100193f6e82c8fdb08ea) (ReplayFast.packedGroup 6 0x1f3c2999248a63b1a3c346810b0b854c6613b9171a2e242d298bc6e9104e1fcc3c392490a7e0e1a988c6e102fe15a2985c23107f14c2619d83caa60f15fc85a52ed8dba11642b252d5856e4662968c6cb0dcd4b3613b92bd86be0e0295ac419259949b62f986870cb91d663ac827ca4cf077c2d052578dbe1cd2918c24702b9473e1a183129a9b1b346a651ab87aa0fc28d4c52d03c216828cfc6dd0c95464e1b9922ea0cb41946544c27984e21128c5ccd907b637528c2c5131a9d46061b983eb079545c61af91709fc73f8c374511383ae081a26fd1130dd512de25b84df099145fe06c83eca2cf201c3f792b6a2c700344d04953801a254a8a4c3db2475265e006899682fb05f42b65127805e00740ae51098d0e387a870c43325fd429e35f864aa12b149c0195089a2fe1ba283fc6d507b61bc283ec41f25fd01ce2f986cb00e5106e20d840d0c411a6e365869b254141ee8108f039e0620fa836c433255541ae2fe864aa0d319f4892506587b6310a81fc26d2077107c3135037a2e21baa81ac8270dcd40b63648737100d40ae96784b6a0532014813c8130d494086368867d0ddd404e8098de8a03335ac33e8d64a02719f46f0500d8f120e1a7fcc6770d0e36aa7fbc6770d0e378a7f9c143027a294a7f2c6770d0e32827f1c653104d3f7e019837b1fb714a43624fd9828604f45204fd781e646027e2d1a91d613ef633a8de6907320e43744fbb888a18d27d7c677016d10162028db09f5342ec77f4fa78866189a7d2c67722493e8e02d84c89f3b10d42644f998f1a0e0a7c6d31721693e1e33086771f0b1fdc42086f09e6b10e414d86269e0720a44214eff8cfa498277ec21f01b93bee21c84c891e700344794ef9a3be446a772c28f0c513b8e21292509dc31b248664ec7851e188a44fc00d113d3afe8ef86609d7b00344c14ea79d1e193a0e3c083038d3a8e08c815e9d2f0d6418d4e9599421a1c6564e8f86761a7a743c6c90d9e312207ac0ed01e93a06148918485bf039416f4e618da24c2a003c0ed000d1eb61ff87ac9b53019493344858d9a1212220c4f3088123fe020916291cf4c9c84a40e781ce0272437c33324ad166628c859890b70f6c8844851845e20da407c063101d2006070880090370db41e547ff82a64ad22cdc2290b351f26029829e8a2f18c428b476b83b6168a3b4c1db0b421b0c1e8475389de0cec06e473f84ee0c2239bc8290dcd1cd61b983b28e4723fc2d488f88e1f202c3bd83068df3204c353469d803200bc21d469ba3be1ba232dc5ff0c4518ce355923d0dd5153e07585168a931b0c1db453786da0f3228bd19f0df113f682a90630cb64092242c5750a22155223bca45148615fc528444f8dae1b343698e5688872aec2d58a44888311d43b4443f880a36bc33a8db4880b19f433b8da8866f0cdc76587ff1d990cde98f916685471874132d2990d4d09761288329055109563048032816f1b2405b41ef881646820f5c265066d079e30584af0cd505de12e82b882eb1a6c06d869c82cb0bb4189413f80aa02d205cc6cb0bda4af43734073a6261b9a022c6310f91003603581e7008a003497784771f29003602281e7001a01cc05c85d50bc601ac09f814104263e620a0c06b1ea904fe2f1806b1eaa11c4035813f1f0e01ac25f8eda827f066c074803903de41b205cc06b00d201147424073808a01cc977409f8e421d64140407383ce011403584751f2501160f3804508e211d404f908102ee178c00680450322079c2388039013e05dc08585d51fb203a428b8440808b05dc0068045031e01cc27980b880e7027c0b2404580e62204039817708d6163c039809f001a042c0f3886b008a11b426685a90a8601a443785c51d7e086c42d8722808b05dc2b880730dd620b43dc8825001a21ac423810b03ce01b4034805f090a0ff4022853711061b2409f85e11d3904fe85d82590dfe439439191cf0de502e603484051d95027e0bb80b9013e17842f28fe4817300340c7807308d6083c0bb810b03ce009400a88810876163c435854302e61cfc3f1813f017213642d485be827f1b1c36592d510ed02e6235807302ee00340c788810b1e150c423820f013e107c2b8810b03ce1ba441688250f7242ec44186f30dde136c196914901d2121205bc70f0ddd027e006809f031e01cc42380f1041e079c23a825500da01a405b8e611d4212f4764813f1d4e02e402182c51d2d04fe0c7831f028102e60f3840300d211d40368ea1001a063c10780f100e6211c08582551d4e0b1474b926b0e9604fa05bc03f089d027e0f3817708ea1794976407382ee01cc04f80b9016e026427984c4816f01cc03680691d4209540bb807303824bb40bb800d03ce01cc04f80b90b1213340c68571021601a40ba854d016e050404785d71d8d0506078820f0216017c0f5813f83e208f205bc1e7001a042c0bb8571031a095403980b9099a16240ba854f087e03c410781c100be02dc18f832b064a110c39f8753101e08f41518013028204fc1e188f68887079c07884cd001a1f3427e844302561a9c409877503e20c1c463921b11cd110e91f86e482eb03c4107805f109e27940b9873902ea45243a7831f048202f638386ea817317847f1409f82ee027c25c807304aa07040c6800d0216079c036806900be12f42a484430e6a3a74747820f03de)))) (q (q (ReplayFast.packedGroup 6 0x4dd69ba8032a907076c1e654798d92076c1e683d107aa0b64a3c47db8da605b442d87db0aa5520678193b2a8ff0b64402943a90731b2441c547d82c60ec242bc8570c2d51ee19080f3225151e6374938f904e209440290bb23ba446425185b10b4542ce859938f1fc517460ed85d1249543de13b835f21ed453e1af914e8ba3174450c5477850a0a4401954758dbe0adc30384530ca151ce5e0931517a951c61f68341067a193a98bc3d5262d51be22c8496a8db1dd43d0546b8a4e181c9b154698a4e48baa33c3bd21c5519633b93fb225e197aa31c277259a0d7c36a943f0f0a1f3c2d8850f23f150d6a1a90aca8c316a460c48578fd6215aa2fc15705220e52a2ed16728750c4618e8310a8b70c8c1aa5317877a4dc298ac6cf2629135e26b84a4a4ff4c5c29c853b24fd516636690cca8af0b6418250cb8dca432c93b5259a4b234e2081c35b01f2040c102545589464772946d28d10214cb61ed86772659514e05f87d10b7d4dc61b993710e694b7e1a692dea77f00b49df54238bde20f442087f30eea2014384924906161974a1186a8a1ef1b6c87b92bca8a31b6c1af90f6a89f02bc104544d83b612b4a189236a89738842d48dd8a8930d7c09e8382a88f451c93b54458946130aa21c26d071d46768ce86eea883107c30d54238132107c2519422a87f216c88392bca29f09dc8a74f859f0a50eaa1ec031005a14baa1dc5ef0cbd50e61a692e08e071a1c381543784ee0c24a1ac77b24ed3f967f28675194549be937936ea86707040dc82cca5eb09dc97a83090ef71dec3fd543182a202bc103542f9c4616a46ed542d9b2616a46bc542b86be50a613b9296a84f0d348589425a8360fc2a11c4f30985508601680310a5e099aa0fc203040a01440ae53db8d9a4f6aa0ed0eb0989506e38487a4a8330f5416c881aa243128c890541786da50561e191e8a8270a4c31254118a4e1b12a07c677274950360fe8394a817128c20f84c0a813209c412880521764eba9e0c36d27aa00cc9e080d307da206a14ec157053a0e52a03c49305a550166e8834d17f1500e02a8206a73b37445fc8d330cee4e72a00c67720fd28661e88a1907994ffe3688d88a3cf0d3435341c18382479a9fec34b068a02fa8ced19d108948ae19783ca8deb204c408880521761bbc37a86ad24554e4e4098811100a42ec330922927254fee33b86d50ddd43fe1f690fea7f319dc1a693a4a7ef0b6432f53f5a74648f488d53f388b2127a9f8c2b30ca14fbe2fe8624a33f11648cf53ed86be0e9a9f5c6df08b219429f4c6770d4948b62fe922ca7cf0d349aa53e58862189a920d2410dcd453e8a78380a6271b2c2f9931322354f8e21986209df702bc77d53e1803a02bc21c84b6a7bf17cc343865ea5e74bcc2a053dd86be1b3c1d2539f81964e7a9edc5f30cea4cd2433c00d10cd007e049801f27894f6691b83caa793008c13582ef01b94f069e493c0a7af118432753d5812600a49b753d394e616a453747d79eea402475890311e52411c194839f032203ac3eb53d18d921b3c3658d10a79f180c31053cd8be619d432f53cb8ca2192c15a869ea793034c17b53c78446080a9e2c3cd079e025491b53c3812602541e753c1a46e00cc9dfc1d726dd48de1bc9236a77b1b3c3668cb4a77739641a68c2ca7730d345e444b7896e131a9dbc34d07e11cc619782f6828f051c398823ca76b1b2488b53b38cee4c0a9d8c3790c061b129d7c5f30d0e48ac93053ad8dbe0adc2fe864ca5ab1b7c96a53aba5be1bc29d4c677104e209440290bb0cc2165498153a78b6a4c0a9d2d23f10854e8e33e86a4a44f0dcc91353a18ca219342768460a73f035c11790fea73b33641a6918b26594e6e17d86a6a73316d437753978eee1e8c1f883f907aa08c41e5820905b24e5604c8306a72719dc32e86ad0de10fd61a687770f4642b418582d901320f2c10483d504620fd29c8c7790f4a0fc29c7c12b0462080a1c2c277270214fc1c2538d8eba126a9c5c135070d4e2613b86c927054e1e36486cf1a2d4e167188d531832388467c918f869a09dc8c744df89be0e1a9c1c84325f3433441386b325f14e0613b925125ea25be357896ea6ff1dd4413537d830615ba4f0c41f13c14dee60e92cd19f94de60fe83cea6ef33f46ab83db1c754dd636f86090d894dce02880f901694dc60f583caa67f0dcc99f811907a14dbe1e883cd06720bda9b6c6c107954dae40387f50c694da686586e4a05b40b493653678c060a1c31153658be64cd29b1c6dd0d8949fe93f9248a6c30acc304826aa6bf0dcc1f483caa6bb03bc97e535b8b562dca9acc5ab18e14d5e343926d225e49829aac7070dcd487690e858ea6a70fb41e5535184ee4d3e1ed918ea14f429c2b25247a48e4ada985c34326153be677c926ca69b16b45a8534b8b52355a9a4c5ad16992e6e2d68b9aa68f04f47f149e193c20e029a2c05b08754d0e34386d10ddd4c561af9314a4af0adc92b53418b52325207bc0f701694cfe1b983d12302078a99ec13714fd4cee1f59238a66b11142bc9334a673477c32e5335a66a1ba299bc79d10494cd641693338fda18d28f6c23123d94cc62f686cb21994cbe2f986871f754826314862308724822888c3d5222149fe93f8386a65b4b7c83f53278dbe0eda992c0d704994c7e2f7835f0daa4af43c587850fd6) (ReplayFast.packedGroup 6 0x19742ca940482234efc9ea81110b5243ec4968e391c6227d44f98c1b13ee1b242f7941515ba1ba441388250fe6201485d92b9275e36647158a0519f60ef4a3a8c5ba8ee0e3a502c6c90dd220c43d388250fb21e3c85d882722920f6c42d907f126208e4119868f0d1a4ff439687d1226216fc288816d103a121410a8365008924b62d4892d293a3064885834d105a20c438487a70d4e19f4714893121ee33e2498c3db07e124b62d4892d1262307a496c5ef0b52281462d8cff0d9224b2502c34d0bde16a436794ad216a432c5008a05104e20b44188829248e18cc9cb827904e21c243d384230a66054c3538855103a2b8433c867b01e208cc1b3913aa1f735646a98d55126319dc892910b07aa209ca3f83ca925b24c4496834d0dca209c4168831282a1fcc38487a715124ae485886a710aa43e411986790cf643421d6c5130a223502088c3ad1bd234e45ff834d1bda442c41688310e121e9c353867d1bc2044466f90f78dbe4c5c1f8411187b604421d6c5ef075a2fe46008c051f5e19dc885859526710eb61d685ef18b53e7e33b8f49a47e442a62dc857144709b4a4f46139a6634ec69f93930d9219dc88590cb0c261a9a1d6c5ef14460eb46e88df119c242d41ed8827104a044440290bb10b616548ee82fb10ad0eb61a68c5b19b20eb46724c5b869a1b3c85a8111248e18cc413882907aa107c2798805272e0f341e581fd05b251542614a239a6634ec6598d3f27261b3c33b86a722164964309c2fb275106f628c90fa822b107c05c41118e0e42d205fc10f03b643bc1c783cd072a06f40a9812b07a20ce416c936f049e0f543ed94510416172412183eb23f21dac102850f094612ec04c80bf0dd6209c41288310faa201485d878f0f4e15048ee8429084604446178c2b17c230344728bd114c641fc77f86850d060fcc0b6823910420852088d3870eea0c241838613103a1e0c892911906461374511811502220d9c8ae8f489447316c5128a231ad6321e37d834b0e4d316e1a6834f12e625c489d47839cb60d346b740bf83b60f341e8833928a20fac10590ef072a054c1ea859103ca316c6f48ded1a7227144e18cdf158244948a482390d0a1a0c3c180be98b751e469f8df1180a099e1a6870e821f099c08787db06e60db43fec7fd18b616a46ab8c1d19fa38dc9bb918e98b716a464947fd980637ac63d8ce31a7a374c2f786b71be51d1e1b6837b0d86076c2d2944d283d043e1b9836d06ba1ff462380e71bfa17bc6168e151c66345472c8d6d1cba16d4a1c40e786e60db41bd86c303ca076c8fc85a50b92025c256818b21fe034ca269237078a507c01a80af0bb2177477a90571eea3e7c0738747021d311e6018deb19c634f487b8df30bde518a3fecc5b18f6329c6558c87188e32bc2f786770a221b4c3fe4dfd8b5237f4288937aa1ef371c6018deb19c643dc6e954b1992616a463d546f802e057493d53858cee4ae48a3907ea6a316a46a98e3519f20f6c9c2531f9a7237a46f68bff18ee337c1a69350a49316a464747fd8ffa41fa7ddc6751f7543de28c90f6a04f31f4a158ce48fb71714925426784ce1f6a806c7f3204d2b7e3f992b884cf099ca1f9243287e099c8918267287e52c41fad34b0b5250fc1338e3b192638dc13b834d0cee4c7c67e86e10546366c28483f48547109415143f5869a324c13b858707ea026418587770fde484c9248e2d083e51ba1facc93246252d412381f915be0fd409e900ca96b17a42e5902b098948c69df936f040a081c00d9230a96352c489154b38b6217a2a58d4b109e614249a586a98b5238ec71b8d9b069a19dc95c92990d5152c6a5294af8b521b849df93d513f60ef41c8838f21de51dc0fe92cf1076130aa52d34b0b5238ec9bb8cfd1c6e1b54a52543f84ce37cca1f8d3ca95b1b54a55c3db294950fe6f58dd3180652a46f746b784ee1b54966943f06be1e342c986b6a9530d341d6c67727261a9a134d3d5079a4dbc1e883ad04d24f22a53d3930d494e769ce8dd48757091c12481f907560e42a4fc3bd071d52560e9939ea84714249c8c0830b1a12823edc7db1bd635b42d48e33277630b40ed83cd26de0f441ea82ef05b25144121820501324e4418347dba93e1f6ca4a85a91383355c60e8dfd1c6e0d343698677294e324c13b94230de20f541e582d9138250eaa53cdfd0da630746ab93bf294a0f549bb83cd07961ffc0e981eb030a0ef41d854a58cee528e1a693aaa92b527c0ed83cd26de0f441ea82d903d60ce4134945101b217241f5869f23f21dac35d84a326ae47743fb8841292a1bc433b864d1ca9525636986d519e11f6e6e38c031a7a37bc369834d0e1e374ca4a85b5291209b413b8c7b282a0e3c56283bd0fb6338aa4fd49f1be552862739164a93f30d46b98e5f24ab0d3492a870f83b60f341e882d9067251442e482430ed6081425180990e1e4772a4ece350b5237b29c9c6770dea16549c9549b87b6309c83f549987d20faca2854978192174aa28d3d503b64dbc87e802301ba12a42e3876aa1ef17bc87b537b99fa51449bd54958a2614646e354938a12127aa48c50b0a0a0372133c1db0a4a17449b783d10dc2099aa47ccf926323062a46cbcb0b522f1a4b7c96f0c2d522e36e86c504ab181c12a54898cee0d34a1186eea90f451c9d953f18c124fc2a42c08305a5)) (q (ReplayFast.packedGroup 6 0x19dc921c3db217d1d1e0ed820526fe1d1a35bca67048e15c428491d10b621d1c92186b6a4b34ecc29c883d0fe64ada921d3930b5233fca158c948d6f17bc9ce9377204e490c1ae925918f21adc69d5259a70650a46265243a04e17bc92c86b7270631e2533d2430fb64ce49618a6727764efe537858518bd4eee2f782771dc2409a99cd31f270e160c53c915d15f1299e2b892430fb6142499c92c314cd4ce636186bd06f64c5ca37806f21d6114491b80af26714b0e96193938d924e1629c9246a587160c2d48ae094cf4efc3ed939d0bde1f6c53385e90b624ddc92c92c327070d34970902694cf1f6c1218a19030607ec2ef8a66a6ef32cc6708c3b19ca09dc3649488a58737c435b8c7894cf50742b643ab86da505496187fd017e296c1d58bff0b06298a52dca670afe160c52d4a6797ce161452e43aba5860db43fe80bf0ae214241d585e9292a28649bb85832706299a9bbd38318094b0e1b687fd017e4b0c3ed9385282a4ddc9bdd37b0afe160c558537b9afa16145605377a6ee15fc2c1937aa6ef0db49bb8585158e2a6456194a915754e1605f87fd25861f6c1b685710a120eac2f485b1292a2864a0a93852776160c57c8a8f27262a8a9ddcded1a72337c9c9c3db26354e1628493930b064e142d48a88a73f16a456e539b8b522a729c9c509272633949c1c6c927054e4e28493858d9e4e0e2f790cd248e09b420f839503fa132292cc6cf0bde34fc6998d3b24b251949c9867727354b0e1b68571258614246c2941527064e1455cc57f0b0a2ae29c2d38326ee160c55653838aea15e49bb5379804e51ba98cd24314bf4c642ba858314bd4c665fb857d14b9490e98c92430bde4a066e1857d1581490e9218c6f19ae09dc94053198aea160c5678a7128562a1a921c6cd0afa29bc87fc277219937f66fe857f0aea2fa26fecbf70af22f9a6c2cd850afe15d46c54d859afa15e46e14c479a3e15e46984bd397a615fc2ba8d8497a736f42bc8d76938334cc2bf8d228ffb02fc5e989c10fb61ff24e0c57113821d1c2f39382938327042f794b11bfa311a3a3c1db17c6286436191f92166177c04b90ff01a61d1a5f1d39f048617a25e9c0bf06da4c649bc943f248630b45f18c3518622f4c9c28bf2a4870db405f931926f250fc3ed924306da02fc98c9379287e1f6ca5253978dba19329c7cc050cee30029bcc36d282a4de29c1c1db040a4dfe2ed84bb0ed54de6608857b15a64de42c085771b154dee5598ab7150652b454b53798b0215dc6908d8d198e52b46c853779a3e35fc66294ad1b0515ee6e38ac50af63602569cab50ae62b4a98cc36d017e15c428492c3075617a4a1f85b1263234546b68e5d27764b8298cc7db294a448a1d5c50925860db49df8243186628641c8839507560b2498c881b05de517c9e08451093d4ce621a84c2a5870db496185e9292a28640ed85d301b6139c98c940d09894b0e1b68243186628641ca81db03f64c6406d92c2a6330fb48f1881a9823300c608857714c94c5e2b591c30ac949fe65e8aa302da351a918c471034548a636486cf1a35457613b9382a1f7003446a50f785b22b7a859c1db0b493d26a4894b49867090c0fc8a1898571b4470749c19a2a35b472e83db13812b7e2518662940b031c06283ec938330b46538d151cb2463c6b6446588161192496c2712876128c16c9379098509c62f7865c837b0b5481782ce8223270471d410f8b6a06f2081d3d10dc9039e56f8826817f043c05f836d06e609c407381110a4216a408145218b5231da28fcca519522efca1c8c4284e309c405f837306da0d74087851f125a16a4290492da85216a42f78bcb0d9e4c542999246903f16a467d45218bde30fc36790b5248e209c299881c8a3f039c05f427982da3dd2138c0bf021e0d741b68373140a039c49682711801039e3ed80e684e330aca1485ef18f223e447a8c3b069a1b3c85a90cb248e18cc413882d106209e4138881d0e121e9c28f8521103e1a9c1f886fb09ea13dc33d83d90e4d30be22c8587093930ae638931919b128166268bd9263232ca133c33307d90446a478c8e82072ffc98c8cde817f043c05f81030222099c3c188570c270e1413b85a924fe1b2471c42679be237a46008c790d9209dc86541118206043c05f8613140a099c08886eb0b52209c60f88050cee3e945f0d229287504462f78111069a3e7c9a04a05925a31dc5ff93891bd924b6502892d180928162f7892d022231f2309d0fb0b5234e43098bd890af16a471847838b52306a1c2c5a91921099e2d48c8f070a3062088c27710ad040e05f810f03b61f6c1e683d124620f5416c80990222040c133910b104e4e3c3ba8ca50e7e30aa133ccad1866396c70d82770d9a49fa081c10f017e076c3ed83cd07aa0f4416c9231013204449b781eb05de040c01190ef277e4f5450282670f06442c41290bb223216c43b584a9097647c4a0f85e92866080a3c1cc2f0f06385c366935484cf076c1e8936f05de0f341ea87db0bde3e941338c1328a214441f59472940b281462b8d6f17c21cfc9bf910a940b3e9462e943717c9044608890b3140a37c46008f4918f142ce63b8bff1bda3d2613b86c9216528167d28c7d286e3012088cc4d1a7250dc5ec40bf821e02fc08849f58cee0d347a4492da21620b43848827100a17bc7d786770d4e) (q (ReplayFast.packedGroup 6 0x4d488b54118b5a337a943c5fd250d5016041817f0b1607229ebcf291d6206447ba53d5818e032434f53c181ae036434f53bb8122025c26353a98126025c2d2539f91ce3b329ceca09239213029c7c18126194e0e0c0856b233a15a29bfc6df056e06041db537797c2409a8dec179076d032e35d86bd0251007e0498095019603348de801ea6a31b7c15b93a09c3b38746dd85731be54cee301828705620dd413553399ad217cc6b753238c060a1c98fc2b104d530ae3648c2a8c8b191436253198dbe1942974c6030512188a972c11d040d0ee6104820502320ee2961c05902b94aee2ae8416a52f00cc0eb93c4883b149c20e528186e62b2237ac6e12821113e22786f4a4e7088c50c525f86d648ba623cc470aea15fc69050838b8a058278acf151d164b947324fdb8dba3f6a833d08320cd3a0e04b8e82a4b308bc1e6508797c23d4a841d0830dda421a92ac64f272e437237cc1d90df13d4e29292ba9e334e5c9eb432f865e0cd43364225844a0612786c05b0c413a461b683908307089408f81829d0710340194e6d9d063c6473681951e1905ce08581729d073a44741819b1ea53a460c781911d21423626a908ca4930edc1d9822b030946ae06294969857113c615519d89d6118a401cfe71d9a41047ca8803203521e636a8878a2470dac95d505b895a1302823d04720b61bb482f4835a57a20d443c511f8d9249cc88550a38dbe2f843624123876e048c3625099a1324ba485150278dc23f6a781c6230d8218043018395181f053c0194be386de0dc40194be186ea0ddc01946139d0a153476243f587ea184a569c6e10a520ddc36245198a3216d48874ac98dc2447a533c0b30989288e0a98396938f16a46ac492d8a5a169208dc11b023a1b120dac205036a081a3fec22904091d1e2ff8ec68df314b42d046f58d96384235bc2ed01660a3c18c46a99e064c0a309d19d1a790fd6569857515a6160c54d43ab8ffa15d42c18ac884d32f8450e4111817e15c41d586b7022243fc05f83ab022209a41fa86130ae21adc37c92488c2715c41fa85830d6e1ffc2d48ada87eb37a46f68d390d920fd48ae8c7687eb0d344e189c50ffe2b042c28843274a20b441886830d0a1c243d390b110aa43e411990d084d302fc2b883ab0d6e497c088c3ab022202fc2b886b707ea09a430985710d6e299a309c5ef18022fe4602938f17b2235c364861324aa2ee42dc85b7108643349d2827327520d4418846138d9217bc1b987ff14b6142442190cd248e42fc413826d083e0f54402892d072909a62b886b706e609a435486130b0615fc37a86f90e8e52a492c8a7318c616c44e0c247204d1d1e9a086f98a724e0237ac5830ae24e6c2d482471382356428494b324b11aa62c185710d6e1ffc9cf858327360d3429c85a9256e2b843f986770df109a635b86a904d21bd46f8938918f11bd62f783730dea52a463e8277219a1abc94b46f5989a4e2469f46a98dc21adc1b993d50d52271c1de86f48d530dcc3548a23069a49dca1a87fb05b21e9c8d5881a8d531b8435b83731a7e34cc33b94a709e60ef41c7839121de07f40fc94b487eb0eac05f85710d6e0fd48918c0287eb1d1c05f83ab0d5204442b886b706e60fd23a3c3ab02220dcca1f4111817e15c41d586b70e8e044487f925f0e1e3614123850923a252542e984e70982107c5f1938124912f8e9c08c76822302fc1d587470ae21adc1b9811117c637f452f8509048e17a42d892550aea304ca408c0ea4ab3004a408c0497c72f8c2d48575272637fa5f1cbe3048e15c41349255250237142bc8d7f0a12474404194950ba613ac24f52818bde52a463e8dc904ee516292ac5ef189a34fc69d8d3104ee1b2433b85b50c2e451c37742699a6637446ea9405281d044605f83ab0ae21adc1b98269022216a46014269875609a405f47478ae21adc1b987ff0d52297c5f1870fa50215d42c18ace8d6f0dcc0ed86b721fa0f449b783cd0a0a008c99d42698ae209a41b987470e1e16a4088470f86e6076c38786b721fa0f441e693230a0a4cea134c57106e61ffc13486a917c72f8c2ba858315aa2b2456894a915352f8e3fe8ad317c652a46e28f498afa2b0a5f1cac70afa3722569cd310afa2a623fecabb0afa36f23a3cd3d1bde1d1c1a6870f02211d1e6f98c7b1a7a37bc6e382770da616d4a4446b783b60f449b78be305de5142354c5710d52300c13491228d5315c4134925f0ae21ffc1b986b70af650fc35487468deb0e3c1c8937121de0fac1f481f903fa3d22354c2690dea13cc35447479a5a1604553457b8af62b4c2c085771b1d09a61b981db0e8e14dc87e90ef0a0a0fac134838e8d6f15c41b986b7287e142437ac74706e652ba35bc5710a121d1c35b87ff06e6044470c86770ffa08c42f485b10dea16a48f38d3c9c3337bc57d85771c311ff633b85a90ff946766a58577154d1ff669e8dc7069a1b4c2da919c8e8f0dcc0ed853717c60fa4a2846b786e635cc72f92551be5147ea5084c487571ff405f83ab0a3e1adc3a390ffa8c22ffa3a3c74714cf4e4c2d48c1e8e8f30149c78bd924862f1a35bc5710fb61d1c12393188a3f0eac3fe80bf0ae2299c12387470d6e4c7c2bf93510a3e319c2d890278a12474228fc51f18ad1ade35b90270afe4e4c636942b19a9409e2f790270d9243fc63c8c4d1876) (ReplayFast.packedGroup 6 0x1b2457085850d9638bc3678cff0ce61bac41687090d4e0ef41a1846b056e06f2aa8c36b02fe16241df8ac92422191c86c856ca84b509435353d78516519a14bc2972a694a6612591d09e4f13cc2f44ef38b5a2d2a5aec5ad16b93b9e7738137027a2ca2773cb75026a31e2757ceaf16da04d46384eaf826e04f459042ff85fe3bcc77382fb1de1399628484c8833b3dcc79381911d5d06669eb81991e12067473c41998332064c7324f3b8bda4a623f0c3250fc13a2e79d8e8aa83b0d7ca0e43038606445688a8380aa9f19d4352554d8ce65272aa5d01b073e3e52aa4c0ef06a9551e20f84a3105555160a5921aaa8717bc98a554185da19c2a9fc4b10ce103ee05a80c701f643d417b553d8982131c926c0fb0169408e147930e9fdb133c10e87bc9fd70d049264301831a056c78a42ff8602408c17f8fec86030c0417e8feaaa7705d435084e90ce154e60489538800703a40015539815e4a5aa9bc4ab23ad54d61b68394aa6744f415455318676193a39ec5ff0c4d1c9639e8724aa5f0e7c15446458c821924362463f8c7e19123f1c7e30ecd54b623691b2a26703b48c444698c8e13b42344fd78d463f5a768c0ed00ed1f860468ed08f971f843e5473d80020024899423f8e7a0fbc108823eaa570e3c886805702b154a605a84c4948f16a4523455d8aba155c362417782ee0b5a745cfcf1d1606647a65527a16a3422a92cff3158d548e37085689f933f24a918b07027a2bfaa91c135026e2ee27e4ca5d1476050c52a4eab9f923aaa919c0e1246554861e882270795547e12285e8a67b292c5b8813d16493fce7f9933d165950ce0809432aa3b08d4a4d551b97ce16b458253ff8da64ffa46dc47511b5546633384c4aa27033406082d32a260b521e9c097012a024c1e986c30b49545e0798224a5cf4b9c42d55158122025418c551385160d6a8dbc6bd0d82192a7e3d1b70cdd3dae7e381951ed54a3e269928ea373025404991b8aa23025c04a8670aa1f0adc32886c1076522e604a80931171543604b80910a121312a85c28b14453e6695b92470ff61abc7cc550996a62d5c77f8b4eaa0f4da495b5505861a0ccc1e8822701b9540e33b86c90dca3e7c3fb882c93df1324262841f094627baa80d4ff05d24f62a7fc03303c24f12a7ec4a90b8e167aa7dc095012e46baa7cc28b062504c61b1813107051dee25584c08c370c2c3bd861aa2fb13a48c34801a2fa2002a7bc25104ae0e028afc6cf22be4af2a7ac6b30701148e2918012a9e7133c07a54f18d9e50a2a77c07d086a1282a76cb77027a2caaa02c3c1280953ae2c18acaa9d31b7c1dd5447a88e2872a73c6050cd949062f986752481539618991111035473e16c91ce8fef0d0c3fb54e384da438aa70c27712dd537e87194dd84da43329bbd3770065536e258876aa9b30b3c16880830789535e27784e723ad49661149258a9ab0d841c14fc181da03a47e054d387de0c8441154d18dc205fc2b541478216083c0a354cfa57215fc9b454cd8cee197aa65c4ef1ed103963af871f01c9532608c811d0b41531e8a38afc9c1f383c57885771bc9531636e93f1296200ca28bc4db0a2d1cbe10880f10e5d119e2708466a5cf4b7494d400789b6001a805d00b0d55027e0208301013e03927b4c3410d3d08fe11f87818ea21e0279dd2e7033e06547ba4ea59d4a067c0ca8f689d4b39dc0cb8ea485e31a64178866c9e6f3cec23a8f36a2871f3427c4487890e07ba76ec4a30b3d16ce046808b1db9089612982fb0b6505c6107914302e1047e08f8224a3b7012c0ae444d8312061c062801901090046272841308d1002e8ed844d0016004441054c380c601941d454c180920b320b9c7390dfa146c0b954bf835252f608b8186a97708ac0c454b9827a4b6297cc17f039525be97c86ad12dd4be697c86e68e17150438583a0a96f046c0ae54b597c600cc0a6839087ef1e9c1fb5435810650d2a59c293071d52c6303845d0ca152be36586870ddd52b636186bd0ad1304652f8c10a5331a9494c861484cb19f41329212a9530adca53c6df0c0a1932a3dc4cf043a51ea8eac347069e4752a52c4b50b3d528615b82cea28f3bfc8a39212a28b163490a512981e6133c89447f78bde1fac3fb91450c2d40a6814865ca93f016c74148358daa20d22a7c31f0a9d453610f8093020a45328c4c0612311100e269840308953a3e3338e8ea93b17fc336549781d601daa47c3d521c9522630291eaa8ff076c36183cc9fa30a9c31b4f7792be0f6c4954eb39eee3f44759547982864412a39c6bb23f151be31880b6a2d345a403a5465903a1e441d45463883e13cc24c546188e24202a2fc447089244ea91ec26d2425402e91e86e6a00b01bc03690050a9a402aa2cc5ff27c53a4e0c8818f1d255156036806b0d821ae41db5451807603d2a1fc0eb01d20fdaa1bc2931eb146b601d926b235949e626680f4a46b48d403b51d380de01a42a681951cd1000e2a68002a28b50ec13682d906254396037806d00d61b7c98c86c10775423636f92d69cfb01bc036864e8ecb47ac176936c84bb09443b2825c91ff16c4846482b8166131a072c0e511fd20260708e7c808b023c93c400f80c64512003c63110560112001c195000e11d48728809001e000c8e9543588b2162c24f543380960212a14d1f30dcd5046a088b3ca83b))))) (q (q (q (ReplayFast.packedGroup 6 0x1eea63bc1f9204d16ce04485b298cf0de49e4412386ee048a62bc0972899310e3669334821f1b4c08742df863a0b7a00fc017003d113e364844e8af72ab42bd41efa1ba07bc262417782ee0b52246c48d177f06dca194b2780c608643964a798b3a436a2a4c6bb0a912426284843309811a061a486810d4d241e33993ac920b0d0c27986aa8acb05b42b247b98d463f5239ac12b243d02860508ca68be3142426040a1814232a2290d23f0dcd120e277869e814302842d8931b07aa31dc2418c5706e64192241c5ad0b522c9ca418c8e85c71b7422c90a6855b19f485f40a19952329c3648c57194a2414484852105c6319c4838c970906161442193f50c66209c416882510620d341a483510fe61c243c787a70d4a1a0c3dc87270eae028415690f110424bf42f890cc855b1acc1b290cd0c2a109c13e40a1994e32a442188310f4e1ee464f8c43056e2efc6338ca70b0a315c48289090e4e0ab438f8735046a2c9c05080b31ddd1ee662b8ca904660f7c1f944838a420b8c4838c970906320c53c8ca71952315c65289051212210c416882510621c2485d87a727461aac3528c9f06920d443418dff1886216c3dc87bd28a61d2c94d85ab04791ee6109929a890729e46538c6719521b2462b8ca5121215e437293f5105a209464f87b90e1242ec3c786ab0d4a0d241a8868309063edc1cc83c1202a0ab41ef85bd1071405680385e120113ede6538ca90d9215e437288310f4e209485d8c57120a2424621906510b616f43de874b07e6559411e44838af232a4364890512120a8415b8c4320ca216c1d282150b7a1acc2a6915b219a120c38a913685c7142417147358e6a179c2f08fb68e6b3ed42f290148a4313cc1718907192e329463384f709ea329c6548c57108620b441887ed0f4e558c29086850d460fc464f8ca912120f7c83283db0dda0ab415b901c8a4332946538ca9108620b43f69563193e1c2427b84f518ae241448486a7217e1aa41a483d507be419415b86df0e6a0dcc1e083cd29d2047c2a1852128a5558e364867d0172242e2369562920f329c6548ca5120e408c1478c9f0cfa4e941a1831b0166559a483cca71952315c6528bbf069a210c9d288310ce619f43d38c9f126255c2171cca918ae329c65282e3177e0d34ab28b270222325c83694cb193d0446308811085c755d4483890b086a10b463b85ad0b522c9c647914514ce1be425480332586486c8f882e306ae4a72abad2ff2acd55ce2198ee4aae34eb462147598eb21c82ab7c7a7126155b609d80f484f315f413c47dd8aaa06943a287dcaad716242b65569867e0b52ab3cb272acb16b463b55638bda18d219ec33d215e0f2aab0c43b00aa13127bdcf7b1caa1a1c72c4f7b8cee19f47284f6b9cae397c33a8e5c9d533dac7544eb79faa3dec0ca8eb6aabf1b742b5555d8be61a1c31b555b8426084441c528d9b92160c56a500d8cee403495b4f3b8ce219ac19dc33b0d4135d694686a4957319f479d4aad955a15e455c4aad955a15f42c18d74955b2aac2ba8aacaab3016421d555787820ef40ad55558ad6045c98b555385ea09aaaa8c1db26dd543e7d88f5b032a3a6219ec33d057153d611383eca99719f49d2537584ee1fcc3c394f50c2d4a2e2f586ad251619b2954c06300c20692187c20f047903ee2ff953f0e7a4ab412f8053061e03ea927c4330c51458636591608f3b548c9548181249d1ac636b87d90f3a1ac29b4c059224e10ea99ec41708c14c9600d802d02b14c460639324a60b00b4018920908754a3e0ab814f04a94a0602c823aa4bf4cf492f8137028629da92fcabf026a31d28cdc055047545b633b943aa2670ca48995109840a01441015107811e4a3a84ac11d212937fe1e08dfea1b30dac92f9374a19304640f150278232087c0f14dff856e4a02511c671097a0c623fcd3690c391eee0dc94328c970f0c511462585da0c62240ce272212388214bc157052d0efe0ab953487274af4883907e837b2f8c1ca407b86d60efc0aa8392809f08d4963404d809e1b3436586cf0d921b1c5018dff19fe38bc50381bd15c205fc2c482b721920f04988856b15920ec42e5845d17c201ec02681cb10de0b320dec4810d921b2c71786cf19fe1b346ff81bd0c0f116415b864e837b1b240de8e270d5a36748cd93048acb1bac0d08743105d157e303845d0c95013602b804d039106f636486cf19fe1b2c9d68e2e809f1b240de8c950d9e33fc357804f07822b8424086eb104e1e1c1c1813d1ba9120636485831ba9039e2bf8dd4809f1b2471c86cb1c5e1b3c67f82b7009e389c3668dff0ce61b1c24086512a1e1afc30294cb1c6a4aa42b885870dd636740738dd489031b243658e2f0d9e33fc15b86cd1bfe013c71386ad087a11646ce8dd50afe109430a87f90fe61eec40984810d4e01c48b6404f8d921b2c71786cf19fe0adc50386cd1bfe280c36385fd0f6a52c42af8be1052a0b4c02786248abf1b243668dff0d9638bc22c8d9d0d9e33fc3638ac9076e2b842af858520b906f63648e390d9e1b2467f836b140e1b2c71786cd1bfe280c0de86050dea409c2b2947721c5159636786c9077a33fa0dec6cf0d9233fc1b58a070d9638bc3668dff14064f54aa881bd1b3a0ef436486cd1bfe161c3658e2f140e1b3c67f8a030d8e116415b83b30ca2436435f8564837b) (ReplayFast.packedGroup 6 0x3dc475b87bb1ec515de0c680d10186093474881f912f627342bb89e5210616a44fd457792f6273406880c3031a093474881ff04622264036806b0aee05b44a383b1211a0f5450d8a372a5a28c22bbc577004611ac037806b00d23dbc73c8f751db2178c01b92791ee525ee4bd839901a2030c0c6824d1d2207e406983ed0a6d25ee011897b0b0e177c1d1497b81a2030c0c6824d1d2207fc095823100462264036806b12f60ec496b83d50d8e47d44bfc5830afa26b24bdd0791256249c67886e90a22209c3ea82cd8a8206d620f8e6480470b340da8022913f0e7c91d41b59d7a25fc006806b00d2008400a81b510ce0564745858f0b521f6c4c641b5913e25fa011c2cd12fe04ac8b1800d01a601b403580690042005401188f31d7a05740af81cb0ae216a44c6858913121b3488b835d06be076c48f81b507a21524059921705ed1c2e3189124859b0b348b1889901a2030c8018867049a08c40068ebd0b061c2c48f90b510621e9c4bd90fb10aa266a4bdc41f0bce4bfa385c06d00d60ec4a2a83d5001a01bc03683f30f4620a498c86e90d96264a166c70b05990fde1238eae859b25ec16683f700d601b42a4916300de009400a88671d7a10ec2c18e7d209125ee16683f70e16219c035806d0a9201bc034897b033239f62ec921c92f70b343858021002a057414991c68e170b3480183f7a2c601ac034897f07ee072c75e8571025600342c489890a221c2a44fc153113d0fde4bf945500d601b42a480690042219c74583f72586448c2c743f780d601a475542cd801a01ac034897b132239f416681cb1d16219a166d163001a247c44c82311eda01ac034886703321b3c0368021002a3af40ae8583059a1ba47ba900910620e7c1fb4f6d848e003448f823100d601a40e491630d9e2264010801502be0b34844896d074616c497342cd80da01a41a18293059939f67b68e7d20073af4123889f8b5a227a7b6ce7d001a0344061824d0bb23af42c785a92496263273ecebd12fe04ac8b1800d123e1b3c44c85710dd2209c3ea80d301a201ac03485410a2226242c4886707da269c4c1c3db1d5125fe0358069038a3c54433497b8c22003448f80d301a201b40358025002a10ec8018f6d073e0fb482249758b5a231a4b6c96d0afe15e44d6496d931215d44c149638bda111430a92031cc1257e279900a92b301bc036925a913322644bf4953a6021afc905489992ea254c44c895f0b0e562a44cd23f12ea25ec36486e9104a42ecac6895912ea16b444c85b10b6a258c84b896d01aa034c037806d1cfa51cc84e509781aa034c035862b0cfa1a8484b854d1f35425e037909a9f2f425c2a68f96ab1b408437786731cfa25b291fc57112a601a4284923eab1701bc03583a3261a16c44bd81bb20f625b2a30c49b083e1502a01c6c31f7e4ec617a83d0a13f0164a01509385da483c1e786c106e608bc41b91eaa0f31b34367892a88831104765946121253b167b5907891b701a403581c88883110446d8ec4a12308e484480eb034d3f86136924e9f1f19e427a86a49d934ec47ef4e81805e0084a978e8128cd000e47f8ec9213e42447f080031f1d3bf60498efca6ef3664929c5a91afd431e9298d809dbf311c6a585731a791f2e044808f1dbd1a5604990c72b12432227dc4fb0f96134419186a30d2915ae370856b261a1b0c8ac4e8f8d9a3a3a8acc6f526ed136e03384db22b156263628fbf8a5a14ac01947b98f723efaac3d05f0d4640c294cd2991e7556163738827100a148417d865e844b1b2c33a92d124824cc4290882d044a1c2407986a4a4831b2c9205583aa8213a48f555818bfe52c2abfc60d05d619b2abec2ed062d3d262ba8f488ea7078429681288a2f02543a940e181c2145a85ed0b5217a41fa8efd11b23be4f328ced19d21a955ee109821b1ea908060a58200aaf315e42bf8bf68ad314942b45577991215d463e44b389665592abacee7149e050c53d4cf1aaea33c45498575150d33c62bb858319e155d65428cd70afa338aab8c52d02b13f5e2688fd6aacf48dc50c55658b8e168aab1c42d20b53dae7bd8f6aaabb0bb4a4e552f877a4432a96cc271dfd151e2a285471ef9549635e86c10c99542e262813f098153b620f94b1851e189a98fc2eb0c1a4c7aa26c4b123ad4fd63399300a5f316ac648458b8106162c97c43b582fe0f041da52d98d5e4b629e4c6f70eaa0a0280ed01d16594b9e006891f25ce269a5b4cd830b5a2da28bdc3f322f6210a86dd0db226f44dc5c950db8b5a436a7f9cff32a4a2de409a8c7c947b29bc2d68a3ca5f716a45c851fda3fa2cb2757c015004201a4757519da33a4c3294cc69923ad3bce2d48ef29a6716ac699523f80de127c4a94eaf82be07223c0c283051a00ca120c0ef06a61e041204abb9d5e2aec0a18a728c8f191c35051fd8b56325289bc5a916f1436e2d58dd4a14f16ac6e9506587e61e843d18787105247f2813cb210b522c7a80ec5ad18f9294652894ed026e04d463d4a51958a29440a18a7ca02b3c6c7498f549fab2eac2d68dec9f83377c7dbc5ad17393bbe26880f49d1f1b3c3648cf299531b44aae4ca7865254ba269c4d325f514362869298994b1334a96455f8dba157a64fc1072381325e1e1950a85e318241784c8f81d63f02641c6dd29611eee2748e8e803f00ac00f4495892a)) (q (ReplayFast.packedGroup 6 0x193c33981150ae222641d0882521761b340ce83d521ca0fdc0cf90bd0dde16c42da892f124e47e411e419f93a601d401183c50b5a14bc466419d80da01bc3278673022a15c444c83a110621e9c41287d90f1e1b343158075001a034c068806b00d24494441819d07da252c0b691011cf608547be86b50aa613642a783f0833b01b4037864f01aa034c36f909c822b0454036806f0c9e01d4006889901aa034c068806b00d2427436f86dd07da06744d08881146e251c4f2849f07b605b47bf8e7b0a8e067c7c085dd1e9d0676069806f00da193c06a909d0dba01d40ce854912fe21b22a4c0750afa15d4435419d8dba1b7c03a806b033a220c4a589e702da3e5224ec2930cb5067603780692926127208ac115001a06744c9449d80da01bc3278673001a226485e9125291e247a0ddc3db02da3e0a08ac1bb022a2844034806f001a268424f84f3093a107c5188ab9146d06ee03780690376458c08ac0750046003436581150a921b9c41887a7033a219c4c8870b058a0a3c38b90fa8e1701b4034865b05a21c2c4cb4717913201ac034834d1d4a2152385c34301751526006806f00d2266c50681bb8866127208ac1bb022908662be82350ac9045608a800d133601bc034849c83774b4441387f300da01a4909826d257e4b4441687090d9601d435382190ce6219c4ac85831d7901d601183c100e902ee365854880eb003403a89a1001a01d448f86cf017623cc1af81bb132253843be88d502563ccc2bbc247243506ee05d807511e600344cd891f113201bc0368577132617f40dd864f12da19cc85e89a68aef1b3c036806922be09b4168865b0686265c2a4c6750a41101e33991e687ef1afc35d806f00da19421d8c343074702cc18d421980de01a405c9463201502ee1e18022804b09b4a9a4023804a008c10c886a80eb16340ce4023804a008c03a80bb122622042c688db02a625d205dc075004a008c44c8021002a086442f80bb07aa3a441b6815929063d0a05dc0bb0b5a217205dc3a310da15d41d088310f4e209485d8199108e01b4035805f03ca0fdc4419119224a0ec42de85bb287e44e419580ba87ef16c441c88828747161c1d185b12636220a11ec5ad11210866011858d004606760378069292506662ba91f680eb0094011889900ea0662075c30d06b501d60998145028604ac235806d00d606742b8858d0b0e220443686cd0742144441887a7043216c41d880e900ea02ee8028f5a80eb01d438b8751108e01bc03583f70176136411e8f6f0a920fca074c0e901d642221fbc0750e2e1c543a88da907e6084c11e43b180de01ac0348e790a9a3ab210cc571074220c43d388250fb21b34423806d00d215442a9821907e60fc410780ef047a1d3c3a587150e7201d44078e9922e24c54203926a8433211c036806b00d2017c1ea82190a920ec474c900510c217642ea83d71f62401c07484cd22710676235806d00d6236c440819d10da0e8c2d8888326360f541ed83f68a9301b403583d5073e0fde1d88860833b01ac03486cd0aea0e847ba8eb110621e9c0ce820f01d245a411e419d80da01ac034908907e60d0c1ea87d683330df40128023004200540cc819d0a920fdc436815d0aea3ca21fbc06b00d20fda2a4c023004a06641be806b00d215220cec023004a06641be806b00d206742a4c3f7110106761d185b100de01ac986837d00d206741fbc3f703950676037806d004200540ae88831e4a3c740dd88770c621aa20ccc37d004200542c6815d1e590096011889900de01ac0348021002a0634012857702ba066478a85e30bb2161c0ce891313ca04f47848f250a9a3caa0cec06b00d200540c6802102ba06642c3819d0a9204f4796454980d201ac00a818d0042057478a823100da15220cec06b00d200540c6802102ba06740cc85870ae211ac03786cf216a209c41287870fb2512447d851102da154c7b78e791e121364ab64577804a0634011846b113201bc036806b00d2008400a89cd11ee057442681991e2a08c42f18587033a26b485c882710621e1c3d383f307aa0ec4493910502da0f6409c8f6f1cf23d6c26691328a9323ac47d83b121720f548f940259132034c068806d00d601a42bb8e8b2a1e3f2c2b887bf004a274c2a4892707da260a2a4c06d00d60ec484683d50e1626fa012c57700d201ac0128eb30f7e0634010801525c6056474585711f9601b4a87889901a603442a48ea910720fb48468a1f0c6246c475b454980da01ac1ea83b10a5e16a41ed84d3125d14be1ea85a91406134e1b69482804b1efc0c68021002a15dc971815900d601a42d887c712f615249958ea90b52009426991f91405134e03580690aee22643e3897b0a9216a49958ea91f9a008c2358f7707b6212c2698942804b01ac0348e8b0ae241e437488270faa4b8c09580d501a60094010850f0a5e150420f898921ea1a7a4c4c6bf0d763f2c035806d00d2543c03786551d6e1bb43188a1e92f7142401145498b62063401080150aee4b8c0ac8fcb00d601b4034950f01aa0ec42a4908d230e47e42d48eb70c6227b23e3c57700d601a4745858700451efe2bb89cd10b201ac0348e8b004611ac2c389e50b5214247e68a31146e134c2eb8eb289a73f2c266806b00da01a4a87805f0a9a16f473c8f4d01d213e43e387c50f7e1ef42698685064a) (q (ReplayFast.packedGroup 6 0x1b447d813d0b520e0c83289d906ba0f54a4140eb8332144419482590a820aa41fc803d227a1c44a4b40c393be0ef449d409b8dd20e8436589de80db001400080d5022a15c40118899077a227c4954037899a112a002c001022a01bc03680050bc6175481e81951f66026c7dc4005800200140ca903c80130d2405d4005822a0004002823d00ea008c006806d004200dc04d80c3032200247da8f13106651447d6400980da176480b8f2103fe002477640c380da01a474485d91d3d026e08a8001000a06ec2c380d5033a15c4006821b0a9a277c4d686cb0dd2209c3ea809b025604f447d953504da0a4c99889da813716a42df87e722ae46cc22585150a8100de037806d00d2403c74d8fb303223c7c0ff8eeb001300dc07a400580de01b40348005001213342678e9b202206542ec8fb2801301bc03680691d3a403c0ca84d91f6a176480b400580de01b42f185d5000a06547d984d91f710016037806d00d23a7c26c8e9a800301b40358f6101aa06ec0ce81150ae20004002858713be26fc1d086cd0a2220943ec848509b2154a002c001000a00240ce889901aa06ec08a8571001a161c4ef89bf07421b3441287d9090a153c8444077851654d2004c89901aa06ec0ce81150ae2003411c82330e4a161c194831f13be1c1c1d04005800203540dd819d022a15c4037806b00d239fc004858713be26fc1d086cd0a2220c441287450fb2068c2a9812b09b20012004c0d50376067408a8571034a1d1441885870742277a002c06b00d201bc73f8001047a003444c80d3018608c411c823300161f8418f8e751cee03ac104400180d601a474281150376226407682330472008c06a807500de01ac010819b0002002401d80051e1620cc7ab40058b0e15c40024009822a06ec2c380d50ae2003403b87130e361d5c3e68009000a01d4011806f00d6008400a8f0b106605747ab837d24c900260dd81150b0e03542b888990d961ba44168709001a01bc0358509000a3e2426891e70a01001626c844928de279a000c115004603542b888990d961ba441887a7047a079403a800d00d60004002800901363b6c044880923120ca41f8409b80d63d62004c023001a001403b87130e3e08f40f28075113201ac01088331daa0b14044809b1e0e0d148c4400580ea008c0358021007600dc76a88331dad000608a80d50ae2226436586e910621e9c41387d50fe604bc31780090002001401d803d0c3204ec08a857100ea008c006806b00be456c394916b05520e641e29437136e14442a04009822a06ec09786310b0e03542b888990d961ba441287d9001a01dc388913d0fca05048c48009109a213c2d482a90a2242f42e085528283045406a857111321b2c37488310f4e04ee194831f07e104be11e80750046003406980c300de01ac0108f0b106607f47ab8f470076022c8c4831f064a3d9c0758f6481db035408a85710d961ba44178743001a01bc03581a1034a00e407687171ea103b606a81150ae21b2c374882f0e8606840d28039001a01ac0a085e324f23e4a06ac899022a06ec011819d143601d444080d5139a04ec097813d12260ef44a3852f0db22164006806f00da01ac034805f0b0e2794288816d0e163d747a58e73088e178c7af80ed246a17dc1b294648e17008c08a819d0376286c03a8881139a035409e8913077a251c2c389e502da144444c813b025e14bc36c8571001a01bc035870b1ea21f7438bc5e30bb23e24a798f8a8e17008c08a819d0376286c03a8881139a035409e8913077a251c152816d113204ec097852f10b20034035805f088e1bec38992ef1da23d542f18f928a5f2164037806d00d601a402f819b031e08e41198e7f1ce60a94153858728be279206ac52f0376045403a802300d2008400a88810b0e279406a819502da251c1de932881ab06ec28489cd0376045403a858713ca144436b823d033a15c401180d501a601ac01080150e161f4c85d87d90aa628c451b86a10b6a19f493089fb1e220f540ae838b29051c2e0dd81150b0e2794288857100de01a4a30452f822a17940dd81150b0e279403a88810046008400a852f128e0ef40ae8f1a8a5f01ac38b423d837604542c3823d118e01d411e885d1156067445b80d101860934011806b21722094385888d0a5e0ef4448871782da3d52385c23d115601d442e90b9104e1f5408a88a70a2206ec2b8806f00d217762a08549883e151e284849a8a5f01d442e8899046608e445385110dae2124011806f00da01ac034805f027604bc446819b031e0ef473f8e73112211242238259054e44ea11ec075047a16b443543f784da0a4c9988872847b03440618075049a226403582350b5a27344d68f55113242e44178743033a26fc365884d00ea008400a815901a2030c12681150ae2008c006806f00da01a40b68167124e0ef447b888d1fc642447318f131e2e111c8d641bb822a008c006819d132606ec4d0857111320ef448f90b5104a42ec4cd904d134d06ee0ce8023001a045403a83c500d63af42c785a90dc226342e292b2833b06748b1806d00de067403a889901a60344035819f047a22044f28a290c0a28dc98c894707da06ea11ec65700da01bc32780d501a61a7a0cfc587022906760ce81150ae22264036806f0c9e19cc06a80d3213a1b7c36e892b217a279a0cec06d00de) (ReplayFast.packedGroup 6 0x241463694e1220a16a45fa812b243e3672482cd83003e0db42d48d9d11b7076c26989750ba22864489822f29b602fa1d8c9431996334466a88db07622f144829389187124160ed836d09a617441ea891312090ec666a86c9124625644ba8c3912de148413683b092eb076c1b684d301d625b61178a1892b319cc33e8677199a5224667494b91aa2d9a2b4c5c50ad1251e5a285ad1a3d250e59885ad198924ee25191cc926b16a4a2945678ada159c22e8a08925f050c3be492b90a60282482cfa520d244943398904924f19dc1384913922615ea48fc6052a7d112e2258d789227054c1238202920b333ca268ccc91fb19dc11e48fb89760822223ccc50b062a0a20cc419088d23de37388430d9e3352479cd831afe347c5f388eb869a24c246dccc50b52332246ac5ad1b01219e4338b58919b1a5c34c80dc918f10ec20684c4916f00ec73345518aa2475a3f8c7f10fd250ea455c34302c9229e11a8854913f0d5c1ac80dc849b032406c824c9133241497f4891a57a4414446c26d025621f2441c26d02561e9c43e48819d4a3f0a43ed21b26160e8a43bc3352ad121ce159803290df089c9e3486da64a0e52435d3690411219e5b3857516b5000600094028a2f000428b486180023bf22b5c0010ad51a56000869490bf00047df485d8002456242cc0011d911e060008780909f0004ab341bd800206f2426c0012609212e000909484ab000412a48498002522a423c001251d1e76000879c9067000486c480f800254e2404c001293d1fae0008fea8fcf0004a8247e5800254023f0c00121451f7600094fe8faf00048ff47d380023f7a3e6c00129891f1e00093d88f7f0004a5a475780024a5a3a7c0011e051d2e0008e828e8b0004843473980022f8a394c00129211c960008be08e37000462b4717800251da389c001246d1c2e00093c48e0f00049044437800210da358c001255d18c600091948c5f000491c4613800221ba2fbc00123b117d600091f081bb000406e45078002141a019c00100650676136819c8bbb0db41e18a208bb303d48f545d5846253c22e0d4e11639159625795588aa3437432a454f8f5a1a922a4c4f3216114be1d794ba8a2b0004059921b25fe20ac8a682068a030b6427fc3432539112e2d68b5e888f2d642d58d76883316a45ae43f784da192a1b4c7790fd642b430b82d90bd619b2192c099288909660598318847b1c243fb86a684030bb49b69540837751fc85941a78d8642ca0cfc32f01f20d6a0cec3c321c50666ab090f482d705ac1e3921682d712c4a9f866f0c0a46c20a0d20b0d7e05020b4c12b2a69059e40991e6828312c4a9f83c70b4504ee149953482734374835412f80023efca528032822b0d0c08440f58002423a076c14d01c103ae14b807481c3000462d40d580020a14a3b860b2b11034e42a941b23cd029e053957c81a30b64aa640c383ae080204dc2e90166026c2078419098d026e000929700660f1c972407580021da48fc82e91f7d01be108852120160cb426880f122a501b60008157181d01ae2f98fba80d30cac07040238afa1592010c169043a49d2006c1350ef9001642a946d2159000603a8023022a15c40ce81bb01aa000443b86cb0dd2209c41287f3100a42ec006886d004221ac2888005078a217c1b9888300d620741bf806910e651649d7887c80d301bc03485490c3101ae03a8001000a217c06a81150ae2067443b86cb0dd2209c3c386b30be617b41c0887d10e6017e136865a800b00840958004804301d4000886b000201d4006886d01aa04542b8819d10ee1b2c37488270faa06ec03780690a22177200ac67523cd00360cf81ba800b067403a800110ee03541b683f70729000611e81bb022a008c06980d10b0e00341188001135a16a44ec8005077a0db41f69482800b01d4010801502ba4b6a000c001001a06540c78115000a03540ce857100ea008c0378069004200540b6805f137e249c1de815d1cd2474ca3789d280bf008c000816d00d606740dd81150b0e08f42b8800d031e144406a809b104e1f542a0841f0b520ef402f892f0a124bfc87a80be80d7035428881150ae206740dd85870136209c3ea8001001a063c2a0841f032a01d40378069004200540ae91d31cde175424d405f877a433c49a400d804604542b8819d01aa06ec2c3809b105e1d0c4138787000201b40b6806b124e0ef447b800d0272069c01d8386801b001444c8023022a15c40ce80d50376161c04d88310f4e01ac000806d02da249c1de88f707e6209c3c394f7194e44f438887670f9a1d8c3cc875f07f20c7c42689bf02ce05ac36688250fb220b43f6800d00de01a402f94970df6146c22385f51d1a15442f18ec307ce03cc2678e6109fd01ae000806d02ce05b406a86cd004604542b8819d113206ec2c3809b10621e9c4178743104e1f544128005001a14440758191027a03b4061812f04b2329c3af836900de01ac034881d0c5a18bc07a412f833a06ec08a8587113215c406a91f3013503d630986b081db226408a857101aa06740dd8587013620c43d383f31132003408a857101aa00140ce81bb0b0e026c41288270faa20bc3a188310f4e01b4000816d01d604f41ea80ed0b5223f2076c07500460f147ee823c81d71b3407581a680db04542b8819d01aa22640dd85870136209c3c3823d135a)))) (q (q (ReplayFast.packedGroup 6 0x328e0508c552802328a1d8c3b107e11efe3df802d01c13e261b292d29f07391471f8e4d1f031a1c85e4e95944a4784507443783b2420a1b8ce9501410dbe360836f06e210dca09415d823205727bfc293249d3df65a985ad1a7503b61e180ed1d213dde59285ad18e93dce11885b123a127964f28b2884d70ba41354f718aea2df27b7c5250b8a4bb27b6c5ad19c250745614f499e9237142c18ad09ecf2ccc2ba8b349ecb376c2ba8e049ec737642d68b969ebf1b343678cee9ebb073408b81ca9eb72bac54583db153d3d66271869e9eaf089c41b4f4394f23d0a7aac4590f993d460eb80329e9f536485783128b4f077c2d34f4d83be3d2c2d186c324b13d2e0ef85a49e8f00bc00c87c70e160b940ee80dc9e87496450c4f3382f6071a744ce8919b53c1e3658f069e57377c2c18aea9e53379c2c18af29e4b1324008938c8ea70dec3a94f1d86da4eba1c8cf1d05220a141c84f21815e3e7278fc7132905192e3258f1f072a055c42595549e3f1b0c1b893169e3b0e3c1cb81570e710e46036873907213c6e5428a3f8b5a28fa78bc5ad15313c5659785ad19653c4e07984fa8b371b7422c93f126de060caaf859b0ad93c461b690e31e2253d48774f1186da438c8f183ca90db0dbc4364f0b978609dc65c4f098c5210e43a74f078d9a1b3c6754f0399ba16b459d4efd8526192a776c3c500920b5a775c6c90de13b761ed893125ba287276cc3db14393b5e2d884f324293b56136930e90b31b7442c4ec9903643bc11394709d870f6c7c24ebd8af215fc6df4eb78a22550a441c35f0d9e42d42d69171222e20c44418b98820b04144304eb3a16a20c43d390bd09ba452449882132a913abe367835f25093ab68828879031e4522755d0b30e361742754c5ad169a16a42698d4e9d4b1a34a294e9f87860db48718e91050a0a440a6825513213a7666d8e9b8b5a2ce274cc5850afe2af2746ccdb0b5a2ce43ed8e898b5233d208dc60102353a0e064835a823710c4310405782360562029c05300ae08223dac5fd0f6a102c9d04d7982fe55aa294c5291af139fe21994229cfb217c2cf4e7b8526519a73cc29321c539de1b993ae9ceb493c5594e73a61e39be9b38295006539a693685b11db9398e2198509121246fc87584969beb04749614d9980da54ba6cbc5ff15a5364e3668dc89af31b849c14c0f981e379a6bbceb11e52066c7e74ccf8c024672665cdbf0b5237d2632c9a718e5183e307811a939b2734a758dbe98c734d42d48d4e98b729242d68abc98af4d2469a4c27984e37042be8abe984f160c2ba8acc981f16b45d24bed8c1e2b4a5f1cdc10b5a2dfa4f3c9e71fb9169e42f85a697c3372c2d58b6e97af4b0413b8fc896c70fa41f580dc875f047c29b418586d60ebc0c2811707212d7e262859f014a217a5aec4c123361312538cd870aea35e2536c5830afe29b251bcb1b0b5a3132518ca3114de15f46374a318aea160c5384a299a7e16b45ab4a1fa51a15d42be8ac6943737242d68b869423138499e4a0d8b5a293a501d2db1c5527ee1188c270de127b637c941e93cf47b496d49e58b5a31e24efc5ad1b89276e12587ea8ad706042b549d9885a13024e9cb990b5a376a4e6c57d0aea2af24dfcb7d0b5a36fa4dbc6df056e0f041bb807b106526b62d685a9171114368d5850c934f16b4591437786ee46f24d0c11f077526761ea8fdc933705e40e44999824649224cbc2b727d5264e158828505a501ee148807a9323212c9b1498f85b253324c4c5271091260e62f85a918c5251e41290bb104e20148b694191439244e08c815891ef561c82b48db96c616b46be48a1aa2e1a921d8c3d509a508de1d888db12262da43678843104a20c485d878f0f4e251c450899d133234ac6348b6507b641fc42d915d10f24a6c1f884dd043608dca2d48a19086209c3c388a1168a312ca3c8d1e9143210c41887a7104a1e3c85d88270f0e1b3c1ed907f10b6413450e917b07e219cc26e88f70426457c88293dd03e222849ae49479b46260c692491391b6251c1d888db122626245b2898d8b5a35fa4c4c84310621e9c1ed90bf0ce619f433b917b12620d34a8d89890b5a08d42ee8aaa93132d84a448b6293070f6c42190bf106219cc33e86770f4e367c6d0893112f752241a68bec9227236c5b4490584da096247bc91311d62eda46dc8db120a23dc1d8897b03b61b3c4218827100a260c6958c4b27122f5c4c483d503760f3c25182d905da477469449899086209485d90bf1dfe28743398d27291234a24c1c8252176209c402878703b6007c42d85b123f21da43b586c305b2128ca418a1923ba088c4379109025600044bfd105014125ee0f28959108620943c790bb0d9e0f6c83f885b09ba25ec6cc8c63131e41348af935510f24f748bd8351041e4bf24bdd25312f616a462f497b908620941ed878f104e1e1c367896f26aa441443c917b04f60d442d48147831e051a489cc652912028246dc905003e0db446d88f70762244c4accd230b52347a489c84312b24dda14bc36d052e244a4acc825217641fc33983db10621e9c367904d143a25646ca8d97291223ac5f5495990621e9c49883430b5223cc14583a29227483c0eb85d8920b23dc1d88d251af20f6c6d185a91b261f6c6c38575217a20e433b85b129b6368247bc3b11b4e23dc41387871b06) (ReplayFast.packedGroup 6 0xdfc0218a4516d62ccc452812d0d9a0aaa5d9cc37188a2ecc53488a716312b6e58d8b291f162cb24afcc9d188232647c58c529093412c829846d20b1043e08785830afe2a5a087ca990b0a347a067d5211f65026e06785dd019e4f5c145837d11720db48719535021e0efc12c80b30746053c423809b05d20b0401988490d8a1b1c37388252176264c436858f1ff6406c12880a290db10b4732453781563a5a087c0cf051621b4a9a93d7204618ac08786dd06da22e429b895f003a02c402c84b692bf1b740ac8991005e046408b8a1901b2173481590d50b0e1784aac84c08a6f14942e2908312da1b140c180b100b2435426dc5e10991043e74786e7104a42ec4c987d92a6a04ac1b688b920123efc4af815912da04644fa810f0a6e3e2c1ea84db009e44da4afc0b100b20c6c264834312bd25b60ac802f023253244b687e4821f2b6c0878baa95b716ac56d8df919f2008c11a8d52821f293459e8b81021e2e327afc23525353c5ea9093528eb3422c84d84711da5028e17c81e501663c0402087590145308615a8357059d264e7478f49143e33c43878ed907e9166e42188fd1059033e94380ce86ef163c82e42159fce0fbc83a40cf819e0ddc10a40cf842a0f0c067859b1ebe264c37288270fe60db4871941504da3ed44e98f17046d264e7af83c31eca264c6f485ef29bd264e7af85750a72491c709459b9326085661080cf0c56166c9148f490dca209c4028e9510621e9c412878f201202fc7268e451a0a357c5738e05217a45241ed893102da1a34aad823922023e2410a5009a4523d2437288250fb21e3c4e98f7d136e16b45c18a4f174e2cfc5d7900902da42f48a483db090a0854346868f2ab608e400549b799c240145ba464b8bde491c29987ce8b37033c1b6859b0c961f6c11b89b7017e50ba2cdd22913a63df42cd8237136e40242d6900519c140265ba94cf174d40162d6900507b637c2803c047055540162d6804f15853c5e3fc9277084a37a24dbc57f0b0a2b0a067c0cf1e2e0dde1de90e311720ef4886828506d61b7c15b837700f61ffc4db82550d2a4dba567cacf1b2215d46c14f179842033a76ed46911720382754c79b0a4a21226dec57f0b0a2b1a610c36b0dbe0ef415b83b3076e08ac45c90e3030a2b2e1b586df077a0adc1db818128d21c5a067c0cf046e36f45658ea907863a3c45c836d01da438c7889415005e09b487780d703c614ac76e86e5105a2094418870921761e9c256859f0b624ecca0890051dc6308276ec5790afe311cabc8d852956335a754ce8f07860db4871941504da2b3c37288270fe63f5493b8fc0959f15e42bf8dc8959736f4067823715962b3c74786e51d5220c43d38edd197a2a3c6818bd1017e215411a8b3c9dbb20b43848677128e32e48f38bcc9843308478b8d5c959f08dc5658edc80df01bc1f84325a1620d3427983f107aa206c16c91dd064a0c1a565ce8f0af2161456a8acb159e251c4214e9f8b5633fa6dec993019e08dc74f8edd2216209c3f98ea91d1a02fc6de94109d53442c41887a70d923aa405f8947200a16b458888eb16a1401688588310f4e20b43848d3917fe3c5e78b90b09d53442c41887a71d5230844758d5c9dbb3b746728d090b5a02fc5a14edd8d9e1b9441388310fe61e9c1d880bf09b63f5495c8fdf1a7d0ec636786e510621e9c6ef8c250b5a0ec45ce4e9f8afe161452d937b158e2a64542834d0d923b726ded2b917bf40145e34b3796d616ac6de49f593ea16b42d48b3693eb33642d58b32932722e474f460786da08ec9408423852254d2067c4230dbe0adca3a83bd019e181c041807b06ee264ca8980328c0f0dac36f83bd056e0ecc1db822b0309033e1b586df077a0adc1d983b728ea06043038f69019e0382211c42313ea020c0a983c3282a1af4360927b0722114c21691b72796138c24d49f58846192c7478bdf19e202fc6848cb9179a27d46814bdfa00e297c05f8c2518423e2c5ef5007a00e1c3c05f86e51c923574418834d2add401e80380bf0dca20c43d383b11d533e947c583d51d5234d21d8cddf1ac616a41a683b11c4d192e1b688b908b2192c14890ef1d92075c0f587cca00f0fd4a558a1ea00b32cc9fc8ce4a00719dc29048a18d9e1b944168709104e201486585ef0cee3e7c45094cc9fd716b4526442388d618ac1b68fb50b363a3c37388310f4e3efc2118cf11e363eec42a834d046a2d0c7cf8b3c9f7f315c46785ad16a2251c5ab48cf9a72251c69f44238dce20c43d38fbf0846136c4988f8b069a298a26dcac70b5a294a211c6e710621e9c7df88250fb220b438490f9084624c47c583db069a013c58844239f7e3f047ef85ad17562c5c4678b872a0e21548f3816d084608cc33d84db09093f7e5bc88a718093c5e49886a32179290678b8a409f873f0c6984fb586da22e41e180ed21c6114c7da459b8b0e166a7e6cdc302da2b027e5c67723cd3f0e2d68b489f7f287c4758a5e9f772f1c2d68b008f7f0f0c39c87be9f7323ac5d54fb59e223b2415a95309f6751c41e5464b8b0e116436e93f10c9509ae159826a9107357c6ed888319313ec615a93c109064df27d6c12d05551d7e5728a9f28022baa37dcf8b1bbd0aae3c7816d22020ea4128832905561d7c37d85f90a361f3a7cec3c3240d3dbe2c38f6e9f272e747c5c6772179)) (q (ReplayFast.packedGroup 6 0x2974010c2d9068653e2005c36f0539001e032809b030e42d441287d908d605b401d85110b5a1214030802108aa2e84003836706ca09fc0058b95025604ea030c03b00ca11ac0108f7f030e026c22a827f216a209c36782211f16390a010c03b00ca11ac7bf8060801714440b690b5105e1d0c41387d50d9e15040d1803d1599001e367816d216a20943ec855309b21e3c4168709104e440440e83a900420f5c2fc85fb000e002c1a886a684ff144485a88270d9e17bca838429103a14fc1b38365159908864028e3f0293432c2f780e9aa0e2f5c05f40618d9e061c85a809b105a1fb441388051fa2008c74a8f830d9e05b485a88250fb214442a9848509b220bc3a19507085214fc11c403b830e019404d846b1efe00ec85a88270d9e018422a8dd706da432c2f7950704da2074023839506ce0d940958acc80c31b3c0b690b5104a1f642a9855509b220bc3a1882d0fda3f4401180731392376c1ae90cb2a0e09b40238395025608e201dc37d216a20943c786cf0d6a1474a61803b08aa375c86590072a0d00ee367816d216a20943c786b50752146c28e882f0e86008c15281491392376c7a390cb007603a403041498046376c367816d216a20943c786b507520a9441687ed0d1244041eb94c30a3614744178743104e2014865950723c2011c11c86ff0e660522032c18708d60f1403285110806088413f906d1f1629fc85a882521764c542f7875e84ff42d4413878714f64af498a826d0bde39d45734221a16a20b43f681a51f1604847bc8af30d9e17cc33a8073073a18da0d2caef14f60d7c0394065878a061c032812d03123de40b68ac31f162b1a0c4c189229652f4110820280cb061c85a882d0fda209c40287870d9e11ac0328abf158629bc2f98fd10cea4a8405d835f257a441498a86370c6a0d4412880430a3a152c7d683d924e9019685a88250f1e1b3c13f802308aa0aac63a402382da42d44178743105a1c243f686cf0be63f443448015248219d405d954f0c6e0d4403282a506220b74119876d0046069438a80391da109fe0b68c7910f237c20c3c1870b1e09fc1a98cb1196a4ef4372882d0fda32ec0358cbe84ff061c2c7827f06a7026c847427fa77a1b9441381870b1e20b438487ed0fe61d9c6908d311a8a4ae46a1835306fa0a4c6a4827f1ff51d9e9de86e5030e20943ec882d0fda1d9c54c8aa1152e14443bfc5f300e6111431c839d09091d9e0c3858f0e9f05b4265c27904b511369188540863b34dc69d806b1a3d09e67ca8189297e11341108f3f1d9a066c7f3425b9aee113413c4187a77a1b9441387d5030e32cc5408cb50a2216b4597825b013630dc09e8fe30a8209b420f93ef0a124bfc785425b830e32d4659851108d64ef4372882d0e121fb465d85f30d1201cc65f92410cea02ecaa7831d04b618dc07982a922861d9a14ec29d0e9d061e0c3809b0efe061c04d906d08062a645358eb7153d100e1e2816d02423de20c3c46b277a1b9441687090fda209c40281871a8a35242f98675254202ecaa786350996100c07990d2830f061c9de8f7f153634dc6ad85ad2a0e2d3c20f850925fe044254dc6e5104a1f644138805154a05b454d924125420b641128d350a2216b42a98b4d0b621da42ca8d4e953734ec6af85ad2a0e2d4c20f850925fe02fa0c3c3c502423de40c3877f9a620d4e54d8eaf189d061e0b6908c8243061c8a594bb02420f3213fc5f31fa2490433a80bb2a9e094cac280f306a61dfc13f4aa5954a089454f508f878a4172846ca9914d614441af9313154135de13c8189297a08846bb5087a80e417267cccf90dc941ae2f7906aa0f316ac65b4169a47a05a211cc16d0046068c119823923111a262f98689089218d27e8c5f30d163f420b4c16914992b36372882f0e8620943ec816d004615540d1823907fa0182022cc0b1a8a2dfc5668e01046a49dc42a8044a0d72f5c95b5045883e07b281ed1e7205719f468b50178e121fb4604806b1f05302660480151c0940467068f8b1c211406920850101750aae4138787104a4af41559104a01f0c4c18d90af2981402644880a09faf313c62a806b18b13efe0f888549f6b2e64589937516513ece59f8b3500d62cea022c235009e0fe48a492a907b20f5c1a582fb23ba0114a1d4f47846a013c1cf81a4862b17cc920867501760b6431b8343062a0a84a604f1f9a0a3404681806b19d105a60b48022921719d4485954e81db0db40764ccf804e3d1a3e5c3d31e3d0a5e2fe8cce81d722e414b4075841a01d2014c20d01d5006e014801a8e0f046c383417381161f2a089c11302e50976032825c80c3018491a4fad80ce441a707c36b2a55319e1918fd68fcf02443f34c278052319a426c6cf2839006e00d884c847f03bc11f47dd87a61f723f2cc271c1d1f1e9e187e48daf4f0c3e3406b8dae01aa7c4cd3929722a8a74bc6eb19f3209c40287f30bde4adc610d27717af107c13681ec86ff340ca708bd08557010c3c7835f29863eb20f6c25921ee20aa096c09b078a056c67c8f2d22f241b43758827100a1fcc41283c502b63cb431592c1256e49dc8f0826d06fe2f5c610853f025a07c40fa81ed1fa63bdc1558fa086ff1bac41387f3256e0f140ad8f2d0a7e2c7c0f881f503da3f4c77b837f1f4133e604d88a5878a0dda1bfd3110557093410f85f6825b) (q (ReplayFast.packedGroup 6 0x4ac10c40298012026c003802900d204847058d8b0172380a090c0070012026c01480690242096e5588aed15ca02e621280b8824300a42c7816d024101a62c78ac11f9a09e412d4029800e002404d8f070dca00a441290bb00d2382c11cce13209a385a034c0070012026c78386e50052209485d8069030f2bb457a904d15f101a6003800901360a2c78386e50052061c41287d9217616b40b6848500d204820c4c2310a1217a2090c1211f2901a60348b9f174e41345d5406988d602cc12c8e65215e04840ba84931ec23b6c7cd80691d09061e2358f070dca20bc3a1882d0e121fb441387f3051637644e28ac11b8637842f69535025637a434092f72426011c11c84490cfe18d2014c8250fb23c1c69c927f1a8e16b42888b510aa616c401492448013001c05081870012062466f8a8f19da16b409e86cd0a222cf48b9911725e60d7420f81db279e4dba0c4c3c503120dda12dc58f1582096c6e14189800e028436786e5104e1e1c95e826d249e061e00380a100120dfc05086cf06be1b944138787070645dc05f80239bb251245724009914a001c37588270faa02840048cdf151e33b42d6813d0a222cf42a0850920f9002600386eb10621e9c413878701420d7c7c49037220a09b4095887d22ed001e0c380070046002404d8f070dca20b438482ab014609fc78386e5105a1c240c482571a1a2f3c1a682b99f3e344212bc5110dca20943ec882d0fda17cc3448c43088a01cc88786870d1618e4242825704360aa43b185a90e550aae155800901363c1c372882d0fda209c4028023000e0ae405182930b5a068c7d942b9999a334405d802127990aae004809b1e0e1b9441687ed0046001c78382371e3e533c051427f999a2f1400a8cd08147331466b8cdd27b63382032cc3b19b653845e34023800e061c85a8827105a209440290bb00ca002404d80a3052609fc01182ab05723e2c8088709002a304a15cce0d06da4ebc70d42aba16a20bc3a188250fb220b43f688270faa1b3c14e82ab1f16303c28888b9077e54d4095814f0a821f5c81d42ab8a222bbc0b685552a6a04ac226429d8a221b3c3bf40238b5a008c45c836d077e54d4095814f0fae189c371841f0d8a143c979427f8012028c1498065216a209c3ea929501d2433c311841f0d7e1b0430085a9244204ac2a087070a2216b408c8b7b0b4a3d0c2d041a3a52a3c22011cb6516c2290c0118b5a81d34a541498f088147002404d8065030e1b3c003858f20ba08dca6780a301d22b8c0d18e0081d308dc85a90171059028e82e837d216a20b414580a301d209fc0d1c16d04f1028e7fd83a301460b04128901a80cb061c85a882d0e12001c2c78009013601943a7803a825b17cc0278c431fee37c2037d3110bed013e2f980150cea2f9c99a8bf680132294003c187000e002404d8f070dca20b4384804f00de04b42d68f031f76005459f412d80de013c004809b1e0e1b9441680071efe16b47818b3f04422ce2037c1870012026c003806f1efe3c1c372882d0e1202fc096418999de33ac00a8bc8825b34145e680151a0101be004809b1e0e1b944138805000e0a2c0058259008a0b6468293cd1a01013e0c3800901363c1c37288310f4e20b43848007150a33740278b33046a0fe41a18ce1002a49045e382d929f1013e66e8f070dca20b43848ce1002a14045e34009800e061c37588270faa20140048a87187a335c67785ad027a2cd42d492d9222e3f8c67386b30d6a0d7413685412906107c1ea81ed27724d52004c3c5000e0024027815b025a28fc2d68b3f16762c6433a813d02ea3cba027c6cd030e1bac4168709078a001c0278a69152201bc545806120da295c00a8a8c80df1bac4138805008a538452b404f878a013c82e81891ef241b4484801120a615342eb9060809f002428886cd030e1bac41887a7000e013c0888d05126e24cc0378bcc809f1bac41388050faa02cc0228c41027a0b32022d0cb0bde2f5ca8340098d9a061c37588310f4e20bc3a1882d0e121fb44138787000e33845428c3b125243e4022812d16663c0c09a8235009e1a2400480152482535416e81a10ee22c9a022c187000e30ec6708929124a1bac41887a7078a011466d8061178e01be42a834d1f3e01ba030d023051e3b9497490871e9e0cc415c40458dd6209c40290cb0bde541ca70826d083e07b45e34007800e01140c38ad11f162b52022c007030e42d4416870900c2026c03281a31efe026c85a88310f4e20bc3a1882d0e12209c40287f304fe01142d68b83002a2c2213fc5ad17062dfc5be82218cea08f20d1c187000e018404d8f7f0345002e14992950015068e85a882d0e1205247028e010a0230220a4d0b5104e20143678148827709f43ad87b680cb37146e08015248202ec0108bf680c3001c0c390b5104e1e1c0309449190a3e2c6444061800e42d441388050f0e31bc95e927d04da2dac030924f1b7d018613686cf0bde541ca70841f03da2fda003c187216a20b438480650136001c01d80611efe03a685a882d0e121b3c2d68a4f1496292400a92410176432c51d82d9068609b418940618a223dfc85a8827100a1b3c030814915c5018685a882d0e1201cc1ae806115ce005492080bb14c20b641a1828b252650341e840618be642d441388050d9e03a4865403b957e2b0c00a92410176) (ReplayFast.packedGroup 6 0x42ec4168709000e150c10c809b1aca34e46b790191dfe40849d193a507c20f8c07984cf126908660508eaf1a710696531944917fd0086307815880131b3c11281a501361b9441687090042002410c8f8b0556303c2d68015162d002636786e5104a42ec41687090fda209c40281a50136089400480070a863df47bf82330b5a08f2119c6cf168e225c44d8b4f168a2d5ca8485a92a9e3f447c793b307c613dca294021834a026c112823304323e2c60791df004202ea10cd005043108ce17c86cf0dca209485d882d0e121fb40d2809b044a001c7be82330b5a16a45a78b4b057724ec34d41a5844a00243678007078a1b94416870906220d4c0d285fd0dba056c79683271f92479c1a686732066193415d930e834b1b3c3728825217620b438488270f0e06947c582ab181e16b4166801515fd0d4e18886cf0dca20b43f688270f0e0f141128009051e408c1a98f8b181e55cc18a4353864e44144f24327aaea3b9c56143118d9e1b944138787044a0c4454c8c4d24fa2d1a188c5ad16363f64882425384da4af451b422580121b3c00386e5105a1c241128253013603a41888f8b055616a43ed8c1f002a38ba188c007044a094c04d82790fb616a471c8f811c55094e11286cf0dca209c3c38009000e094c18883271f160cc463e85a90fb63252193c6cf0dca20943c788270f0e001c19385a906621f6c64843319daa4af2193cc791be23ab456143118d9e1b9441290bb105a1c244138787034a3e2c15582cd194600545e042cd86be4414a24853500e62bca155cc05002a379a0d2c25b220a09e4a248535034909e66f88f811bc5094e1e282250d9e1b9441887a7104a42ec41687ed104e1e1c004828f2046018444886cf04a6096e1b8907f1959094e18a8ca2844b1b3c37288252176209c4028007044a026c11c823d9a7e3c7469b423986da1f6c2d48d51275e3562119c6cf1a7e34ec4ab895b1a6e3e7c7d293b307c63f44894954e844b001c1e286cf0dca209c3c381e520ba161c11283c50d9e1b9441387871a7e34ec6268f9f1f4a0d7c1c08343064209b44118eed1ded08963ed85a918a2512454e40298b523552004c6cf0052002411286e5105a1c24119825301364d242d689d3161a00545ca42338d9e1b9441887a7105a1c2441388050eea1fcc112800900524adc20f8233007616b456d809b04323e2c1928b168467089411c8028844b00240148233047a089404d8f831f160ec2112c6cf0dca209c3c3895f044a51247c58ae684a71b3c37288270f0e094a119c009017d089664e944915d500260148225001208cc04d8f831f1616b472185011739094e9609105134d08ce00490b5104a42ec41387870052220c4af94490ebd002611290b5105a00a42d6825b01360024119413b808e19d4920954f0c6a094c09d8ca484b700ec2d6800915b500ee85a88250d9e00ea112c029044a08f611e93490136356c36786e5104a42ec41687ed1ac61a1c654926107aa0e6c269918500e508f636786e5104e1e1c54f944918a508960148225047316b47be88a116ad0896112828b0bde1b3c11c42258052002436786e5104a16b458d803b86be192a014c0290136089413c8029013608f411290b510621e9c4168709017e00ec4db8f8b1fbd089669a8d37044a34ea11ec02904b60aac11e8abd16de08d48a48dde847b42d4416809b136e3e2c7de823c8557096c014809b0d9e34d469b8b470dca209c41687f30fda1c2495b82ab1a3e242c69d42ab904e1fcc93b92b7008e20b43848d3708d634ec34d954f0b561eb212dc0290136096c00482799bae3e046ef425b85161b3c69a85ef04731b9441387f3100a411495b423384323e2c8c6823c84332ebc7c08ba080531b3c00386e5104e209441887870f1e1e9c0148069043231cc55e91051bbe21e40c7929a84331b3c37288250f1e209c40287870fe6150c95b927702da29bc05f8b1f046a452463e416da59a02e2034cd3517b24b3462640298d9e1b9441887a7104e1e1c003802900d20be436786e510621e9c412878f104e20143c387f30a864adc93b8009017229bc0b4cb1f046a4a6c63e40b9808e47842f786cf06be441413993152986100408687010dfe1dc4382859704e2477419382dc80d331cc95e910504da04ac43e92c080531b3c3728827100a1e1c3f98d35189a2a642f792b724ee49f420f826d03da2d1a004c6cf19f1001e0038009013600a466f8cbd151e33b468590b90b5a20b459e870900d203a45e8903d1a2501a60048029000e337c2d68b3d0136342c7838d03017e0a2c1d183431a2640ac29040298012026c78380070dca209485d80291c1608e46a34029801200a404d8f07000e1b9441287d9217601a405c818702da3dfc2c784ca8173026c93f8d65090a11147bf8d2880d334e4033cde11bd241346f640298012026c78380070dca209c3f9802900d202e4033825b0b1e1d3c05cce03017e16b45c04067800e002404d8f0700521b9441387f300d2019c57280bf1fd5019e003800901363c1c37288270fe6209401480690a2211ac05c88310f4e1f6441687090b5a05b4242855300ce136410c8b97173e22fc5888169174e43e4119868121a242c210ccf070dca209485d80bf024338f4722904d1c9102e66ae85ad017e2d42034cdd9158234e46e18de1242609b405f953516e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x128c2ca91cd2315043e0058ce51086209c40287f30d92336c2f7924724ee09b482281a28207491c7cc86c91891002e367810f001604ec373882521760c442d68a531db2040a09dc00b021e2902005c10f0d9e001c09d86e7104e20943c38805217605a400583110afe14ec2d49105047a1f6c557423d8fb629cc1b6906d15c24ebc56c400b800e043c0b486cf0dce209c3f9800b0a7216a495b87db15ad002e005810f02222af209dc10f000e0fd454c87db2735043e00580070b0604ec08786cf0dce20c43d388252176064c1ed929b143a08d45ba41939fbe37c209dc0070b06161400586cf0dce20c43d388f3027605a400385710fb6398a0b4c0070d9e1b9c41290bb132504ee00386cf0016160c08786e710621e9c09d81111bbe23ac6ed413b82222fea087c0070b06002c367810f1a7e1b9c41388250f0e201485d8169027631347f092bc82d31b3c37388252176209c402878700d204ee1b693af0047026c69b400d989e2f6ca158d428017001c005800d0276008c0b4957308ed04ee006800b004604ec0b4c6cf0dce209485d85ad062104ee36786e7105a292452988fd0205008e0058a41001b003401180070b06161436786e7104a42ec09d809b2ae635ec6bf904d1b0504ee14c8007249e043a011c0070b06161400586cf0dce20c43d3802302762d647af8d828277001c01186cf0dce20c43d385830afa0034005813b046a4a6c6ef86cf0bde491c866841f04da16ac4eb8dd51cca0db4a9a80b112d904ee373882d0e121fb41be82f916de17bc92390cd01362dc409d8b748047001c2c1800d047a34d2006c00b000e00340118a3d0d9e1b9c41290bb104e1e1c1af915f220a09b400992c102d251e41884169948a4c3c29880731495004e36786e7104e1e1c882915f008620943c7835f298620142f791e1248e09cc18085ad103a04c42d584010dfe004c38287af0af210aa011c6cf14d62a641af8fd90ef900360058007001a160c36786e710621e9c0b485830d9e1b9c412878f104e1e1c1af877d24fa064c43c8b78801b160c3678c4d168e0d7c006400b8d9e001c01182b90dce209485d82e305760c44005857f15663b6455b42bb85c61b3c373882521760aec3af8ae686232b1c76c8ac285c70ae436786e7104a42ec00380230b0a160c171800b1afe3b646c142e38d9e0ae400385830dce209485d82bb1bb63b646ef42bb8d9e0b3215cc00700460aec0878aa90d9e210c41388050572002c54f42bb800e008c0878583047a002c69a423d8d9e1b9c4678d3a80471b3c003857100461b9c41290bb057608f45188a6f14da29fc42d907f0b6219cc34382e314ed08f611e80228603010c3738827100a17bc8f0924704e62074086840122a214f2166c6e7104e201415c42bb800e008c36786e7104a160c85d823d18fa3b6463c42b98bde491c5eb90cc847b1b3c37388310f4e209c3c388908047008c535835f0d9e001c54c83f50fb62a745548513108601cc4138aa1103a17bc8118a9e8047001c2c182f90d9e256c4ab8d3b1a7e1b9c33b882d274a1aa485f8709004508e6871881b04da515a0aec15d0409089642a81f1220908661f880f10cf619e40d2c3d92271061e4d291430e5d040e5068ac280c3075c437884e80134bfc3a58a66800f00240308007282102ee44c83a2800f001c00480610fb645ca033c41f02564a9a030c0bb0012018400389f50a4a1e6c8e684ad00ce1b742fe930f0d8a0a5438940678012019c03081028177002403380610176026c081c1030dd620b43848f031f760054090d2c5167d040e00480611e2902ee375882710621e9c5d98e9d26ea3eea033c00900ce026c003828b00c23c0c05d85ad19c20aec4fa40bb967e477c8e780ba80cf1bac41687ed00120184033828f20460f149e88f032ae60c540814067878a001c03080090dd6209c3f98787100a019c09086dd1d3a27d478d8537239a420c96484a3030647742b482d90b0e0c4c18c83570092218418041218dd6209c004880500c2001c78189f50d96473425192a1020731147b68b3e80cf09b41479277167231049c58a8a80c3002400380610136061c0818827105a209440287092176068c3ed8121291a16a467d806723cd068e5ef8ce0830f001c030809b00120a2c0d1810327a21f6c0c385a919f633d44a38cfe830f338466d894719c9048611c8cb281d30b6412c40618012001c03080e90dd620b438487db02422f7c2d48bcb1f9633fa090c81f19c103a665985a90fb632da033ccfb0cea33da030c3c500121bac413882d100a1fb4033828f20460184807834301d24f4418a82b881d3343468d82590be61a1c9fb4067800e002474b87db1d11008ea3d86a48013008c10c800900ce026c36786e5104a42ec09088310f4e3f5482680e8824337a42d68ba681d32e7c5768f5f1ca5019e01180090d9e1b944138787014245dc88240238432002436786e5104a42ec00380230136019c11e87db0b5238d48268e28804703a410c80090d9e1b9441290bb104e1e1c05081a5259a008c19880672892061a074c22501d20894145809b000e086400486cf0dca20c43d388252176209c3f9806702420e8c1a1823d201613cc97f841f25ee24c4729423d8fb6215a112c21900121b3c37288310f4e209c3c39008843300246b5897312e22a8c36786e5104a) (ReplayFast.packedGroup 6 0x1e3c1af94c3105a1fb45ba8dc51392378c600813103e205543448fd100e609bc844851b190d094e2c6906d086624242848e6500221d7424c41698d9e1b9c4138787220a457c17c8169204608f609980430d9e1b9c412878f06be530c3088535262a01cc2fc85fb08aa4f220d2c6cf0dce20943ec882d0fda2e0c5b2829d174105a673f90230d9e1b9c41687ed04f23e2c6078d8300d63722096c05d0d9e003437388310f4e20b43848007031a07940968e7f02d208f47c58bc1122a245c636885523ce0d348588f8f0cf60fc407881a4847b079436786e710621e9c41290bb121a32144878cad217a216c346868f229224c42de80ef227105a6006805d025a408c36786e7104a42ec12d8501194504b6003824700ba1844367800d0dce209c3c3818d06be457c882826d025a04cc29a85a9262a01cc2fc85fb261e1b3c37388270f0e4414095915f008620943c7835f2986079422a87010eb60a040a48a02825b001c36786e7104e1e1c882812b02d2457c136805d261e1b3c00686e7104e1e1c41887a7112207944168709000e0634096804f02922ff2096c6e7105a1c246e28d7f025a378a0a4c6cf0dce20943c7835f298620c43d3882d0e12209c3ba922310aa479c1a690b101e219ec33c81a526a9017600680070292017411e8c7f0aea31ca11ec6cf248e14e436786e7104a42ec10ccc7902db5004abb405d8d9e1b9c4138787031a004c882812b031205a402e94791ee1017636786e7104e1e1c882812b22be09b441887a716de14244e9816d0b5607c46e594f12ac60f543e38083016210d402e41899d7a29c20a4c00d000e052401d80b9817216b456d40b998f23e2c63e403b831a00ec36786e7104e1e1c88288310f4e02e44e98f8b1f6e05b65b78fbf17f502e6367818d00761b9c4138787220a457c02188250f1e0d7ca6182f913a61bec2d681330a6a22cc98a85f90bf64f2201dc6cf0dce209c3c3910522be010c412878f06be530c40285ef2a0e47840b6942b04e600ec98a81310b5607c405c851b258e1bf41eb876d0f820b74a1d84d723b905260c4814912bd062600386cf001a1b9c4138787220a04ac0b4818d03ca05b41af824710621e9c41687090eea08dc44882190b5214d498a92db0412388c0c48c1484331b3c37388250f1e530c41887a7105a1c244dc8dbf17f6376c0aa885523ce42c47c780f10cf644e20b6c6cf2196541c02386e7104e20148f085ef104a1e3c3c3835f220a09cc98a803b298605b428d851d22a9071e36786e710621e9c416870915fe222c42a91e7069a086485841898132479c1a68659060d05be97c8b2882ab0f640b783a6804720140f6400d80460034003813b878639e2087c3c3252a0624510893d02aa04ea006c023001a001c36786e7104e1e1c73f810f04a64c3a087c6cf0dce20943ec882d0fda209c3c3810f038e51e418e8d30838f3f5c62541b3976a2c0ca3c8bd8808b17bc3f9881d24ee0d74a214023804634d40069348804717bc022800d0d9e001c37390cd104e06cc0118fc304da1b3c288881d06ba0f0c1c740238d9e17bc8668d3b17b2561433a802283671b3c373882d036608dca6781a28367011436785ef219a09b43738827001a06cc1ca835d103a071c7e141b3801a3f0c00386cf008a1b9c41385ef219a09b42c69247083e071c40e835d071e06cc0db823d0a1213048758498847b001c923841f0a12558c2608f4323a1071e373882d0a22068e69d88fd1a7d011600686cf0dce209c3f987870572068c11e81c7008a31320e3cc470d9e071ca678d3b114234fa15ccc53169a51e469a423d88d61b3c3738827248e068c0e3853f1899071e36792470dce209c3f99277008e20148f085ef104a1e3c1af8273298620747e1864b021a146c3d541a3a5e228da0c4c3c32521043e5a28b49168e0a745a7400d800e003477e810e827710c439c410f800e003408782471cfe311c09d85770d9e1b944168709104e1e1c96d83ad0b5231446918d5517ba25944b08d411ab20d7c8828381028a04cc98a8f8f1f4a3ebc7cf85bd04de17e41f0834f227504ee36786e5104e1f543c3812b02a2052c8828c4f11de14443eb8541083e1882087cefd1a621b3c0878c4d188e1b9441691710fda09b4987831c821f1b3c0b4810f18990036003813b001a091c3678169188e1b9441387f3046e4ae42d492db1a9d003609581530019011695c8c4a801b1b3c37388270f0e0114882800d18a615d405f40458d9e1e1c402910518a6313c2ba80448277001c09d8189034615dc69a8c47017d068e123858d1f390626003813b02d2311c367813b0aee1b94413878700d105a6123858d038e452c101413b8d9e04ac0a989e31899002e77e8007800e002c09d916f151d04ee005813b15823fac005813b0d9e2a8c37388310f4e209485d887b10fe079457c83db20fe216c26e893129e203bc1918213227104ee00385830b0a002c2b88d391afa37b41ed931b0b620624a78410f8256278a005c0070016043c09d8a8b1e362a142bf8a8319e215c42d48a8921061714284920503f617a209dc10f0016001c54293931529043e00580070ae216142c1810f19e232cc22389f50b8a149467292ed02763372087c0070b0616140058cb319e2111c0878ce5027641b466e413b9086209485d8827100a1a1c9369343217e)) (q (ReplayFast.packedGroup 6 0xfcc342868306a2083ca7b8820805300340508013005101160a186cf0dce20c43d381f1253637b201dc0a100530d7c3678b51125e34e2009c00d0d9e001c37388270f0e15dc095815312fd0036003800d005200ec0098045031a04ec36786e7104a42ec413877500d201cca0085ad162e052491181c680e716b42a181b3165101a636786e710621e9c41290bb104e1e1c0349401060230141128c7c80d3150c1198b74808b001c0098efd001a001c0f2803b0052150c0c6829d0d9e1b9c41290bb008a01a4a0085a9183e052464a40698b521b3c37388310f4e209485d8c1b13ee38e44f983db126245ec83f885b0d1e0d2c0ce40458d9e1b9c41290bb008a500463e81491809011636786e710621e9c412878f2176272463c8c011be237441af915f126241fc42d8687244a16e4878834b25f9004e014803b000e01a436786e7104a42ec0398013104e06f49c2804480e7001c014803b00d2004c36786e7104a42ec416870900e6500404d82aa80e71b3c37388270fe604b44e9401383461b3c37388252176209c03994010602004c63e40739f6a274c2d68c7929c23002034c007282e00a401d80690b52001c0c6800d03ca0a740888c15191605247114069800e0634014803b03ca04445fd8c730292376a01dc0070076043c003818d001a00a401d80690d9e1b9c41290bb04f2209c3c3825b280216b459688d10b520d7c8828b930a7614d429291cd262a01cc25685eb174a3cd442c425b800e06340068029007601a436786e7104a42ec13c85430366408c12d41b38d9e1b9c41887a7104a1e3c85d88270f0e4414a3c813311822ebc1ed893122f641fc43c868f036509e636786e7104a42ec41388050a860c0411994010b5637548e684a32542408c6f342338d9e1b9c41887a7104a1e3c85d88270f0e27246f88c7907b624c48bd907f10f21a3c09881b38d1a170a034c03b000e06cc0a98068836700a4003800d053a1b3c37388310f4e209c3c38891104a42ec0d98c7d280231e20d9c38528024d0201dc007007617740d941bd8b5a06f20d9c1b30052068e36786e7104a42ec2d681a3037b274ca008b9c83471b3c37388250c964e141af8ada8077001c2ee81b3001a1b3c01486e7105a150c003818d0346004c6398c7911fa31f2009c6cf0dce20c43d388270f0e0634882803b03e2004c94d8dde836700a40038c970d9e1b9c41887a7104e1e1c44882cd104a42ec64c94011939068e36786e710621e9c412878f2176209c3c388a9163e2de488283db126245ec83f931d10f106761098ea480530674003813b005106761838c570d9e001c13c8028825b067493b406985320e5403486c127c901a614c9295072a06f43608f348053003400381a3005201a42a186cf0dce209c41688250f0e1fb438490bb1cfe04b42d6831516364af4136930f046504b62a1831080d31b3c37388270f0e06cc03482b90b5a4b3458d4029801a001c18e85890d9e1b9c41382dd0f0e00a40968c5d257a4414136853b0a6a4c54987933880531f6c014431d801a001c2c481a30d9e1b9c18e812d18ba2f94a708d62863b04446af41a3801a001c0d183070a861b3c3738827105a20943c387ed0e1242ec73f8311062a16b411985a916ae17f45a58a1d1e6a47341ea84ad0f8d0c5662c947916a50c4636786e7104a42ec4168709168e256c4ab8d3b1a7e347c33b93fb143a3e3c29086a507c60f842d580f328a50c1e003800d0b121b3c37382dd0fb61b3c3738029025a271a16ecd3b025a34fa0dad0231a6d068e0da86cf0dce209c41687870572491c0d193850b5a14fc7c68ada836b0034003858901661b3c373882d034606d46af812d1ac506d6a679247036a08da0d1c1a31a690aee2f78c21248d0a762928eaa834b0d7c497412d904a42ec41687090cee4fec030ced70d49013e1b685d0801b001c006804f00c206942ee8efd04a604b42bf85ad10cd04b605c86cf0dce209485d812c834b018436781a505ba003403086cf0dce209485d82bb0d9e00349238007009e018414e86e7105a1c2418380b9046e55e423c90b0860f1b3c37388252176142418383db10b63dcc8bd43078d9e491c20f86e710621e9c4168709104e20143ba82e3064a37c2180cb7528022de2171cc050aea304a15dc6cf05750a7664b86cf053a0b762ba85ad0a72491c5be429d8d9e1b9c41290bb053a0aee6ef83db143a3d9214ec6cf0dce20c43d38827100a20b42f79247219a107c13694e505b2477425184c10a122b3c47e80b884f317bc11ec19d219908666ef85751c11018600380610276013a030c1a5009e1b3c00686e7104e018402285ad0479011600395070a660f0c0224061801a013c0d2800704321b3c030426f8bba001a11ecf9313a5086637d89d2834b013c0b4d417000d01860ce90ca80bb1d5c0308032809f1b3c00686e7104a42ec027805d02d105b60b6857f0af231ba0b6cc610aea317a0b4c2190aea05b4642405d809e0174367800d0dce209485d88270f0e001c8828e7f0a7602e4096d401159d02e66e285791afd013e006812d017204b402e800d000e06348af826d02d2094c027930f0b5a1b3c37388270f0e44148af823d02920692027d15f04da4c3c36786e7104e1e1c88288310f4e20b4384826f009e2dc47df8bfc84df1b3c37388270f0e44148af8043104a) (q (ReplayFast.packedGroup 6 0x100a21bc509098510ae22185ad148d10a6a88885c880b182c18090df0d41100e2578670880338942d48ddc87ef212c3e686dd07363ec42af43d9974616b46f243bf8eba125424984c887633ad47e981951ef10ebe3c18c00875b4f443734397a05e02140258396875311b484543a7846e36dc6d68dbb228e369215cc2b906c90e7625791ae85730ae421d41b38afe06ca0cdd01503360654787427f84fe4e7a1cdc60506ed0dfe36e86050aba19421bbcfdb131200ca1b2c36506ee11f423c8eca86ef3b0423f908086e3300c2c08a6486df1304504844083d33b347ca8fe71e023eac0ca81e886cb4214850847b1d990d4e7498e84866341d4aa5880284a73a141cf8ea0838f094c0e34325812e12bc3df431d846e2ad218aca87152a16d45444311aa7619b2183c52f075d0c06336866f012e03d216ec05900ad0b366c28e151bd615cc6d942b988160cda155c02f003a056214ecf6b02ea42aa14cc41721be4cf2129c43f04a509fe473905084f319dc6ba426fa156410435190a084b73ad47c89058846708cc82442578da64cba129cff91b7108f67b5817520c508e611c85ad25f508e68538b7684673ac4238904e844b0164aac802f02b1083e5d485ad1bd5071e2028db4837b1b842c4817f0ad106ce2218585083106b66e885ab16e9068e99b86e6833b46ac2f4417b8be61a1c9a185450c6905a60ed90b32aca217c0a9c5f52211052681385ad26b104b66998b4682431fcc40292b7281609c2087c9ad17c1040e6128e4d114e2baa051c6c90cee5612034c5af0f521292032d22f04aa1f82009c6cd26c900361d1929d25fe299c12f809500b610343ab400b801a002ca088007801a002c0038d13270e345c0f2893f128232f40c68843105a20c438487a700262f448f3834d21622154342868300d1004e0058007001a45cc123810280170034009800b00ca27d42e291cd0f3612b425191a9029239cc3649035100a49b47814065800e002c090800d002601942c482470236043c421882d104a1c2485d80a3261e417415e82c50592200c0bd81ad1ce5043e4a78ce51ce616a421b8cfe80cb0194003800b0b120794090800d031a4f440ba86e7104e20b441887750e121e9c087812d215619dc3438d0c825b346c66181a317a9028e05180618cee01849d94065800e091c90d8151029649c403280128243004c73f8006821f028c087857f04fe32c2087ccb3178e005466e40a399c215fc66840658fae52c421892e90065011628490e08017001c0058013001a011408782531e2a01942d68f67166a2cc4366825702d101966708bc700ca0d347cf814880cb335c2bc8cc4801701140058012808b00340228f150026001c0c680a304a6048403285ad11263d9c59a888f16022cc4366834d0c661484844935509ea13dc33d803a814700340228013000e028c2d68f670dd620b473f90230fda3ecc4a140a39cfe408c051404580260034003804500ca3a3c373882d0e1204b465a8cf317923f2c677412d8dce20c43d38825217620b438488270faa1e1c3ba85a9000e091c0f28013001a06342ba8511025a054c0d1819d1795068e911834d23ce42c442a83f11f3e19ec33c80f10422252489c419d8dce209c3ea8007048e004c93881db25b650c4095814b0fae150420f862721de1b0c38d85a482a731144a28cfb03b64b6ca18812b02961f5c1c3903f0a8104b648c891b197e2f0c66193b3143a3e7c2de85bb23a901966598cd719c22f1c366834d0a4219dc6724045848e02cc90d82050256052c0a892710fae3a3c3738825217601942d480450aea1444a7692f280cb335c6708ce5276616d40ed8cd8802700340038065002616240968cdb1d1216b42e291cd16724854123815311f504b6003800d00ca004c096814913ea47342518843104e2014936816981363c0a0a4cce50b5a2d0a096cc970221004e00680131d3a17bc00380651d1e08f2009c007001a0194123815300264b6c74440138026019600680651d1a01940068c41000e33a436686e7104e20147448e9d048e4b6c0ed812b0efa1acc1ae8a1907a243dc7a641038166076c102406981e200ec9aa4065800e0034034810300ca16b458c94e11601040e08185ad167e2d0c9c99502820733942cd8ce080d3091c08882cd0166486c364812b19ca040c212841f1cca3352022c1db19cd004e00380130bde0fdc866403b842244e2014c26d12dd004e04d8f06801b001c014813b00260034367800701421b9c1af877d104e20c43c387a7007601a4022812d28f23ee45d3412d96e63efc6f4406986be1b3c3be812b0dce20c43d3824725b643fc03485a91c6a23ac71840699bd223ac6f6403b801a02841af86cf0efa04ac003803b1a72091c2d492db1aa50116588814317fd00ee006803a805300340348f630026003403480450052001c36786e710621e9c41387750fe601cc09685ad1bd20d341e183f107aa08e2096c09b07862e7c91e90e280e72c442d68bfe80d305a4022c6cf0dce209c3c38013001a001c050804500d22e5ca3c8dd880d31b3c37388270f0e5384588947917fd01161af86cf0efa04ac12392db0222512a014c00d1aba34e49a68111002709bc009800d0d9e02841af80290efa011445f86cf0dce20c43d388250f1e42ec413878706be2e9c5d5904d07b641fc498887921e2) (ReplayFast.packedGroup 6 0xdfc159928300d90dfe1688c9f272d0dc603c838b006a0d4c30283c30a5d0d4e11b8db71a5a36ec6698bf31b020d342d492e11b3616c4a6d43339ac2341c1ed8e4e86530c746db8b671a5a36ec6698db30cee5472129c2b32aa507a61b688b90c0a0a2c0b291eb05da0d64a9088cc820b0dc42c08def284e34f201ac03500f20f0c45c836d03d254d4142828b05220b1415e833306a643bc08291a30a0a3a9c76441058306252c12983290b1e15ec18a827f1cda116c988810486530ddc194825486a70ccc03c81e92a6a0af4148828b050a09b41b688b9078600d44a5837f0736078c2bd83070876079c2f386731cda1362199c079006a07a4a9a828b057a0a44142836d11720f0c4a582b90b1e0dfc1bb90ef04aa060c194c753047107a61b68079078600d44a582ab044a07a418a86dd12960aac11283150bc211dc28743158b1e468413f425386a62bec5538a65069a40e20f4c07907860db4992822505560e3401a894b06ca1104297858f08be155c322860505a20d942c7836d03d20f341e581190a3a1cc20f4c36508821564502833307da089c1ad92690fce130a01cc19b21320c54001821d11fe094c0478f370072323c38c83290642400201ac00b03d24a0c01a860500f208dc1e1836d2a6a181c1428291057a1b7421d91a306fe2ab4183840d08060cdc39485db0bce169c736842a83d300d4005823703c7181403c83c311720db4a9a852f050a0a4415e839b06fe09fc27090dd267a190c8eb41b385a2327c32741958c7a475a01ac0790716002c302823707860aac112852f006a0f541e6847708fe178411282ab04fe4684324856918ee06cc7ca8ecd1fce065421540358016181403c83c30556089411b838b03c609fc29784e121ce015c00b803508fd078e2f0852e806b002c23b82370c0a08942979325055609fc32291a1023a14941cd81e3006a01442f381b303d2089c83a41e983663b347ca8fe703d210ac11a8e668a5f0d94220855d0b1d11fe45c838b071a0f0c168847f066a0dfc13f8365101a327c176952086ff0dfc2c7447f8c0a3c648f5847e8a3b465c26480b10065111e2238e4a8a372bdc28d8f8515d1146e57b8afb0cee2bf2287c5690471114658a85ad1805113657b8afb15d22bf4806835395d21094562429d80160a720cdc19b06a639c221bd0c914310ec65be844517290e5e7988eb920ee41c401c8eee865f4b2c26240958c1a02520cec32f06b505de2d485ad16f504ee0058238812b03d40bb8095060101e603c819d11720db48718e910722288409d83970dc64ad441d83b121de07f421b43b180f222e41c8846f02750e5e03c813b11720e442288587089908ce1198a9315fa0f6c553413b833a0db48718e9100f247a423b8c33052609b4510813b000e3c4406383971ed60ec426c413b86da01e445c839123d2288409d81e688bb1714097413b8276067603c845d11720db48718e91072228848f494b3297a30cc0ce80071e22031c15a81f90c9e114c2bd858f205e02fc7458ae883f3036c7b49308833b01e445c839103ce117403c90e306da28848f494b31d2230cc45c8391081607e4136867308de52f42c784d91d160e5ca19819c89b32bec5748ac514ca2a9c28d831c83f301e445c839103ce438c1b694b300f247a445c83911d221174205846f0af607e2240c081119911be21684af0be107e634b8e8f297a09b42c7823703f22814817846e83f3163c1e582f3079a07e40e986970ba61ca42f4446f87aa19cc3f591251d162b1c7718aea88bb01e445c836d21c63a441c88291029e26221fbc02b08ba0fda205c1db0a5612d42d2440581b645fa09dc17d072e04ea111c46f1fee404a0e5c4810b52062e6eb8ddf0cfa376a0bec0c701921a820bbc17501ea19940668404827721dc3508e8302ed01e603c82231172177407684d90276102ca9e413b89b222e403c80ed005e0db40be850f03c6062c295859f29fa14740e580dd0a5e079c09d844d8a121132237cdf11f7a37b209dc00b21c609b409d88b901da0db429886e3074e3dac41d909b215611bc8454531856a193a297c8510a2e0f2a0e5c07f0496072a28ec4d9117201e4076802f06da143c0f1852b0bae167a287c07906da22e4076802f09b205f474890e304da00c409d85dd0446035c92c88170b4e3c440f3886d098a19cc2f0905d0a1e2b3c72f8d731c9e30d46dd8df30a370d34151450f88323b7c11c924313e905f62c491cd02fa078a201c2f3080505f692c817c89b322e403c80ed005e17741b68223064a12b478880d703c5135e92c951e874f12941d34265869a0992265cd3d07b6338a24acebb20e611d4837412d9de604b2111c29124c501e603c836d21c63a4423b829102b2244c24a83cd24b246a4215836d14423a4411188170a1239942f48493076108ce57d8af1298e2ba203cc233072e031403c849586da3a44230c913143108ce1b68e9108ee438c14882931172132c0ac82ab2ab2046450c83cd01b2496411185e9092a3a2c230857b04660c72265c36d1d22438c1488285144222e40ac858f023243bc50c839b01ae11e40bb44a5846e34b466983db1b751256a5690d50ada03847ed91c888ff036c741447981ae03141ad41e383c6286223bc18321d20f32226c42d092d11265cd8ddc888f393c33b8e4688872334327443f8c16)))) (q (q (ReplayFast.packedGroup 6 0x1dc0fc864f08a61c5c3a981d7027501de8f18f1680bb01f41684007800a0094001805d000e15c405f40258016111c1998e4b1846341c7278d6125be41fa003c36d2a6a30cc0038079004a020403b864f03f23d6424185e880ef22e4a9a884706da114c22b848d00da17a492c8c26804b0db4a9a8c33029e22e40ab8f5505a20d6c0128479093e17a426984570ba50176002836d000e01e41e1953500064c949b7891300fa0b4439880250795001e15a81eb1e2d00160018007000a00e645c9535050a0a44237805c800b07a403c860506da001ca9a829111720a1415e826d000600142f085d7007202d47ab83cb0f7654f4a858b5f083e122432886c7047249440874039800a01e41e1860506da001ca9a829111720a141bb85e5060e0b24980819b0855001603c83c30c0a0db40039535052222e41428377060e0af416282c904da000c03b8c1107ea142424f84a108a6115c38b80e50c9a475c33680cb097a0b6417981dd01ba04241188005007101de03c83c30c0a0db40039535052222e41428377060e0af416282c9000618ac2358509093e114c22b87170ea60394326866d04de01dc06582f303ba03742e980df01ee10ac0d685a9026e2e3a07bcf391e823c8c79e86ed09f5039631e8127016b28641e880c50f76542a03bc6050c9a0e5c33683c7019500d62fa8204800f001c03c838b071a181400191b508de094c03640078006142403c83c30006001c03e8159004e0b0c040838b006a124c245844312260f34025d25901fa17a201ac003000e01f404081e9016a3992003c0030a1200d402c841f03d222e403c838b071a181400183c305564c9416e891313221aec3638a19079a485c23c83d5000e0b4424f82a10ae208e43758827104a1fcc3c789f5021e238c1d240358006151c0018509006900e67a48e18806b000c2298c2f03d243d40034025940a472a003c07907160e3486b864505a211e421b400380f20f0c01a80390006001c0ba8f6b06da0094a9a8f4504da0b2414590ef046604147694025806a01e4001836d0072001c7b5817503ca0f0c1c68157186611dc7fe8fe91f3622dc7698049059602147829043140a534c7624003807201e401a83c300060b2416195350716055c04280c102fa055c0a780f52aa6079c03640038cae00e403c80350096009493d80772a6a0a1414883892346017407b83fb1076103419b86e30ac2156c2a1909911fe1794abd8003094e1f0c3e885950b7d01de01c804b24f601e401a8025078654d4142829107120174305852f00ee09fc2c785e311f6107203bc60b0629012e01c8079006a0e340ab814f00ee012caac801b082212bc0f386711e7605f485784e305a200248e04077846e268c1a980eb02ca0bb407a83352a75012e01c814f02ae01e41c580350786025429785e1062a09fa01cc079006a0f0c01c800b02ea3dac1b680771da6012416582c905863c1482195351ffa407c23b804b04a203947cd8085194e28147624077806a01e401c836d0786002c1948f6b02ea01dc84582252a6a3d14136828b21de08cc082c18303223e6a03bc00b1ed605d423e847108f60a7484d90a508ce4aec8e4403980f2041401c82c92a6900e6082807700f200d40828025032a0f0ca9a828505220b1415e803901ef00d428284b91e761ae43034039a34654d41c48025066e22e446384bd016a03dc06280c9140a175c50c8f3b092a2d7c0c186bf0d7215bc01c4025804a0e9a0cac10500ee065218aca0909c23cea0cac195020a00d41b784232499065601a807907860c5401a8194820b01e41e1838b063a012c082431d80f200d41e1832f058242bc18e805129f20c5405a924d02fa0dbc25e866e865f01e41c5838d05a20cbc9b9830d06cb0d5c78b432f80f200d41e1831d862a08940ca4315863a08dc2528db71a5a36ec6d68b67046a54b20cac4db098e282413f403580f20f0c01a82c90586065418a95350092012c5df808501824f54423864f24aa468c261431580920c54104839524f6090c12488cd2a490c56024804b177e053c042911d00360cba0cac079006a0b24a9a8079078600d4025838b020b02140628460806b04141459535020a0a2c0ca803502ae053caac803100560e8c059800906ae179c0f1c20503a61ca2082c105006a0c540ca8105006a01e41a981b30786181ca9a86dd0522163c15c41b3897e078a082c0350366001c03c83c302ae053c1c5838d032a006caac83f70b1e468c0828111066e36920d9c079078600d40ab814f07160e340ca801b2ab20fdc2c7840f23460d4c0f382b90c7e06ca0f1c5e7041106560ca828b2a6a00d403c819503d2001c0ab838b05160f0c45c8975108e09ac4c8858f218e09fc875882a832b00d40ca81e3062b49ec003807907860db4a9a8285052243bcaa8805d03ae26242bd80bf0801078e01a819500f20f0c1c58365020b13cc01a814f02ae01e41c5838d000e0f0c45c84771866078c423835b05a20414159831d132215ec18a435b820e472c915835a86cb053c0ab80071866078c1b285e91b6e34b46dd8cd317e616c4a1c4105800e113418a81050b02132c6f94315817e22047258d61069a308a0f1c0070ae2163c05f8ea90801065601a835303c601e401a835307860e2c1b8837f0b1e0c5413f8415082606521bfc38b071a181436e86c50a4e) (ReplayFast.packedGroup 6 0x74c87683e910764b3c20b80d709fa4dea06cd4e301b1001606780790ae2000c1b580390ffe01ec45c90e31d2203b4142800510be037c370841729a1037e067800306d600e4871828500f61ffc74880051172217c13680ed00f212b406f859f0312361456780b90b62521c93b40df885a54f205cc0b90aea15fc6c640d78a0e125a067c0790ae2000c1b580391172438c748826d050a0a4406780d701b21b84214884b0c1603d41c88181267e548c1db8669057e176c26291411d1610aa06cca1f139a0fd46088f4904ca1f9206bc0cf007201e48718e91050a0a4413680d71172102c1c840d78556244c3ee908307aa287c4e68f49228e1f92067c039000622e487182910ffe032e076860b064a079c79d817d09c654a203cc00306d600e403c87ff071e032c36f82b7264e0ecc115818511722b2a065c00306d600e403c838f050a09b4a978157029e22e46cc80cf017e5544065882d0e1250bc63187950396479a067c0f50816217422786e5104e20b438480cf285e318c3ca840703cd033e3f9861d083e12bc26085051e75032e885911b1c8501e603c800306d600e48718e911c1e0a1408e8119079a4dbc1ea9217025a00dc02790db018b1b249f340b5aa9e448434d407980060dac01c807b1172438c74880ed050a053403c86df23260adc92b809b04aa105c34a800107aa1954339912521b501e601c800300f63a44871828504da22e4076836b00f24cfc00282d90c16217422786e5104e1dd40968037215a013a040c4ef1e7501e6001807b117200e4871828510be09b4076836b037a113c37288270fe601e44e980812426378a03cc44f0dca209485d882d0e1202d462b84ad0b3e16c403c8b9d20422e5205ac6e5104e1fcc30e841f095a54f2040c5ad1742510c90940798b5a062c8f38bfa80db19f48f3405d8d4a01662798120809f06b42d685a9171d00de01b85ad0b562fe201cc3bd000500de58385a916150096302919e800f12e450b4005a6de432406b82f72a41000e0128003052654d41b68079000e002c0028d711cbe34641e18afb1cb205d47b58e5520fe17cc41e8805006e4fdc0404037a0fe21143d3883d100a0f6c72c8c310cbe526c16c83f1046a0f4417d82fd175a07f477440058006001414988b91e1100160028f7f0005001600280790786001c005803715fa2ec411a8e5d1a3a000c1499535025600946dd8f6b1cae17cc36c80d3186a020416c865f100e202c40287410fea1e9c40986370c6a0fccaa7839f08e6068201bc00500060a4ca9a836d000e01e41e18025007201640058913079a0f441ea82d9006e3bfc41e8845100a1e9c9e68d1515ee3d7c5d44039a19e000a01bc00b07b100160018293000e002c6b68d73004a359c00280371a7a330436a8039143a0f54269934a807320fc3fa85a900d6355c0278d4a800b001c005800516a900de9278d2c800b001c0058004804b4a1c0014007893a000a002c5ad1a79000e0028039001601e47b583c3004a020416c80031cb239547258d711a32397c3688ec2800701e41e18003000a00e4012808105b20be40058f6b08d60df40038e5d1cae28e47278a351ae634742f9943b28ba1b6440388050fde1e4c3fa881324263f4431a86372a9e1a9c02383fd099a09441a8827d0eaa1ec493587bd006e0d9c0aa400780f20f0c00180050072009404082e905b20a2ca9a82f906da22e40058f6b00da02d4062805d000e0f6c5a085ad19c5001e3688f850a36001ca9640c59a1e394436a8ec2816b391c7208d070be6500489794cc81030a2c1b68f1706ae0c4a036c00b1ada359c6b08cc112f225f4036883d10821fcc402870924264f34aa78077aa2e1a9a036d3af1dfe408440283e307c2204caa791290d4d00960058f6b004a01b457d8d711a32397ca4d823502222eb2036c02500163dac0368afd186a35cc069823502222ec2036c00b1ed601b4005811107b201dc5d48b41162a5004879801480ef16b46018ac5046a034a036c00b1a7a16b40888b5480af16c4339895280730204001806d0072015a036c08100ae0db445c800300f20e340ab814f01ea01dc237806c81030db414582ed06ca059203bd55305ea0abc78b405780f20f0c1b6807d000a01dca9a826d059202d411c93d101021b9c41887a700ae4cc460740b5aa6a0a44142807907860db403e88b90ea6035422e86e2810310ac09689f507b617540cd407d8306286411583cc80ef0db4002800300f20f0c992833d00f20e341b683c30a1201444898a19079a0f4406280d908f2496435882d1077e17a2028c05900a2399202bcb9d0206358a003c23517510016003828b000622e41b6953500ae001402ec06d009702cc436400580f20f0c003828b2a6a0db445c80050006012c06782e500ba193c161800b0a12126c02c896d047101769e08f591432244c03e80590935015e304826a8097001c145953500f20f0c02582c10c92190402b80510635012e03c83c30006115c003828b2a6a0db445c805d0096123c24482d1061a3992025c00308ae01e41e18007051622e41b6953500ba0b9403b807d010212340ac80dd0096333a03bc0790786000c002800705160db4a9a88b900ba002c168889f061a496411c8e65086a55c4933405d87a25484489889f00b9001e03c800707120af41c6800500060f0c45c90ef0306)) (q (ReplayFast.packedGroup 6 0x30c1328007001617a4a6b85b10006094c30291b50ba608a4101812b029605f426b867306ba02dc16940c38bc208b400385890c2208dc0c08021048e099400186110016094c30291b5083e10ec92881e7095e09b426280a9033e23340e981c101b2080a003c003000e48a4372882702124dd41d740078c2208b411b8021048e002c0f286eb104e20b43f98709018641747f3817109e6141431986a501de19cc0f38463028e107c003414784fe42140d78bbf084e10947ca81471e7d05c61238fe7031a17a485084f704ca0ae416182cb035e06dc80d826f20823e5479f84ef230e042c83a8215073e05c2061c5e10042002c1168611046e16240c086e30006094c941824704ca10ec11d860b0185060626090dd030108ee010800b0c22107c21d823b0ff2079c21f826d238242bc1e481c1059d08b60108247001614248a2928304ca08b4160c4b10b8e172426280a901ba4a6435f80f503b2485a116c021048e14248a280830b1a002c237800305821814a1a94d7220614342e9819d045e08b4163826f08d20cc2163c3af29c20422160c021048e1bac41387f304ca002c9418509228a020c2c6846f0582172c16382d581ea05f48c3811c85a71df49a0818a858f052c79942c1a38a126420f86150bd6020425584bd0ffa174a040c0810cd50afe2578032856b18140cf87c905660b52158c1d7060106fe77a92331d6106e60dc81bf243503f617c957d0c4a0b1416380fc855f0994148817c8557079c08e429d816603f675a80fd1ded0a5e37c812e80b319dc50e827900b220f2148c1d70296080a113c227045e081425e85a2851712ac27184c084fb0464961426ba24e4b0c25b418b831630120bec1e704d619b2061c0c7015205f418880c303ce09ae17a803284cb0544a2741fd8f920ee20eac4b1260207544668f3a83ab12c40ea85a282df076c8fc91090001047613e87568043000c0058265004253840b7915f04da03e408e416f8016099401086cf0dce538441887a7104e1e1c005915f1fea09b407c816f28f207c494d8bd881f30bb40b28625087e024405887130dae101407c416fa9c21b3c37388310f4e20943c790bb03fa2c0a010c6cf0dce20c43d3882521760a2c0b78cad18ba00845e0820123f90086373882d0e12209c3f991e704d642c433984b109e64c0401084c082df1b3c37388310f4e209485d816f05da16b4626893107b60d0c94594dd02c905be36786e710621e9c41290bb02de16b42d58c4d10b624c483f85b1069a19cc4a98bba82df316442d907f0b6219cc4a9816e85172c6c5968b29126241fc826834d0ce62c94a448afe84cb002c13294e105160a445ea82011d3d0a4613294e105160a440058843104e20c43c387a71f760a5c4b781f104da22ac1fc429787060e1c1ae829384da08aa148c00b1786080483c428ba9c2002c5978b0116862254176884312de10fc418826d0f4e0a2a132c265163107f658b8887162641340fe428b8c4a08ac058871280af41fc02b885a850b0bb478b427d85ea1b5a129c6c90d9e094c743426ba9c247f2132c5ad187504765ea8c05023a2c5a129d4e117a9094617280dc848319cca4442018962550410086bf028108f617694890d323c5a119c373045747948888164844b18143f041ff8c0a265a0fed15f06be490c43c893107b6216c878868304364d74a7841f9856e52120f5ca6d277d07a633e8c4283bb297c4e694e114610746639910519b5068619f81a0839b0f042c541cb8c1a554a0b5c60902d5070e0178528835b000ca6c411380c6044a060c0c116bd06960019134834313b4323416b86f209aa097c20d025d05060b581408337079455d40f981f21f9a0cac54f04e1064617691eb2a422334188418ba9c231f20c2c1891bfa2b3c9c4816c830311040e1884881ff528415b93ad05a603fc8e0417f8e9639f2034c59500d105661b989a1079904a61b981d7029605e4860812882af01ac5d2414f8562554a0a6c57f1b8104ee1e0905c826f057c0e6412788ca13c2091c17f0b120a5a090c2d92481047636781a482130e1463c410589625502081c2ed144503f640081d081ef0c841f7824081db12c49808f3b02fa138ca8540e59bc637142228d7e81c336f46c18583156d033e302855081971fc493b400585e60372001c005019622e41b68003077a1b7c15b9327221a519c08b828505222b2c92488330ffe033c11c40d983720b5a06bc43b2775032e00288b906da000c9eb8e7b28ce0a1414880d710ba032c74080f501b1037e39484c481af000ca338291050a0ef48868e7b27ae0db445c800501965054740839101ae036608895510801035e07a81e7095e11bc79d84ef09c6163c95281ff0bd1032e00183bd0196001411e40cb800600149eb946705220ef488688b901960564489811d242e08e206ac4390c4d033e45c885e8137371c6f284451b0101ee0598624800b00149eb800280f3483c0fe8624800b00141499467000a0a4c01cc65b001500862f59200800b01e4001836b0072001436f82b70136181409180211dba2662010c09b056e1b7c302812306d60ecc1ea9327045615c403d8ac91172438c38b80d528ea105c56780b90caa1b243398697119a46ac4ed8f271ae9001603c857100060dac01c80cf02ea001406c86e11172438c74890ef26e22fb407082910042) (q (ReplayFast.packedGroup 6 0x41210acacf1c39082e93983cc841329645358a9f27122aa20fec3271fe619f492f41efa5d200cc14d87068383091caa240c38d9a15e437288250fb220b43f6844520d219f42aa80c30c7503fe0e080fe83d7004423384650981077683681dc83c717fc07641dd8a1224242198f24839732a49e681cb0ec244aa0eac6e5105a1c2405a41cba79a0b6c1f241c1852a0adc641872526fe39ba0dbc5fd02364d420d7c7b5237d06b62ff930080b71884311805b10b906965ce81a5193906a621884390e4906960a18dde8343107c9564191a01a551c8144115822a479a061c3d50185029e1b991e5241e0fa40d0819106b2029a0d0c60b03ae03d43c080ad0c4905c61ba81708193032425585052a15067e12380b314ce48542ce8204833b0dcc8f2419997ea09dc6364185a1ba07bc26341838da63e120c0cb63199d05c6141931e82bb2bfc2d68bb8828f0adc99341158ce60da207ec6c91a9903661b9814e81af0bac14b40c3854251f202ec0b1086a3992015c67700b9005e00b802b01ad01fe9d494fd01b901f614188090f661e02034c4af13b1018e0578fa2800b008403180b3000a002c30880690092142411b858501f90126941800325fe299c255807d0486012203ec0b3243609f410240698016008403180b300f9018e0318003000a01fc28480050006018c034807f94b653840f54069804201a4124824300164a0c0318003000a18440ee807f01171814466919e80ff002c01092831e42090c2378713022a2862034c0210016036400285710bd211bc9418063000618440ee85cd00d218148cf848127e501a6308800503ba17342e5800b2506030c0104063800a18440318509046e142c0108247000615c4005865703ca0994034807f053e097c25c84bb049e1834130819d01160b2413f8a0905e23c5a045d02520963bdc819842705bd01a6010824704ca002c94180050c22018c28482370a16000c2b880690bb606140458209029606dc0d480f50ada06748d182d1098e12bc4398a088117002c12385db04ca4a0c28285710976022c16181af21aa52b479d81cb06ed022e25f84bb048e0994285829104fe03d40ce866b03420b42034c0050c22018c28482370afe0084123818d03ca3fc47e985db20c2084c0348ef700820206071874c80d312ec25f9055209613541ff806880c7008412380050ae2099493892150b62000c005861100c608dc2bf818b0d524c6c33983d50555018e010800b000a15c41239271242a0994237829101ea00cc031825f0cda214436b4063800a15c40058021048e09942379271242a0b040418291006603d49c8910309d6018c10282290ba650d416a4063833e12f416882b3010100160318021000a02cc001800b2506022c1e281470486179c9528048828f02cc0f2921b040a0ee47e7811923b6060c7f78eb1116e3dd2045c021000a02cc005807d831a03f2031c021000a02cc001800b0c224a0c031807d0772189203ec0b30b1a17840a340638486178c53384ab009317d444f82e72539001600180050042002c0318611046e057412986e9105a1c2402485e70bb605c4a6d82c6809300840058003000a0f1403e80630c2208dc0ae8605236a012412182490bbe23340ce94db11ee0b1a024c0210016001400183c500c6184411b807d0bd2051c024808b1f8a3dd434e91c2828f131426485650411022e0018005078a01f47e7861100c608dc010825303ca01247e28eb1083e22dc928407d8016008400280630c2208dc0ae8605236a01f4001861100c608dc010800b000a05742c782530dd220b43848853058e0f140b8808b0092051a0b8c605236a13cc352867323ae19b425d82f303c5057600183c520ba179400183c50c22178404580af00920dbc8d1825a811721ac2644063801600842848063096243d4262843501220b043b5407f853e097c89f40638a1211ac0018005078a002c010928300fe18ac302806320ae53bc0458243049223340ce802523ae19b482f903109561ac478985d3208d022e2848021001611bc2f494d70e26047492c947108b2174a031c00b00fe1814941802100c601f61218249119a475c33684ab05e617d2031c07f001618149418509004211bc2358003000a0f14308815d1cca1304057819f028e1c4c08e848f00fa51c410581d32a421eec7bc806320b240cc7d090630116319a0aec003086a124c0a3815d0411051e3028003033e0ad416b407f800600141e2807f20b90456284846f03f6075c73292a5086a0b5206cc051289d030e38982d503ae286203fc5e50b0e1b8c03f800b004200140018611018639941048435296d030e3718003015e067c061866d06220cfc0d6829f287a0692061d421215e000c0fe81ac8153131433586710152145a03fc00b25061424010846f0bd61b0430686eb104e1fcc30a841f1cca130405786690066001e0eb83d0800b002c0108611045a001425892830816001c282850b00fe18148eb81d50b92233203fc61100160084003850509623cec35f9218800f12c40cc4005800a002c0018007058e1bac416870909e61a94339860523ae12ec8da8021048e002c1328209029605f2002c0c30006184411680210016001c16382530c0a46d412385e929ae099406c85cd00fe079c336843b223a001203fd1b50ce6233429080a900fe045206cc021048e) (ReplayFast.packedGroup 6 0x42fc77f8a1d1a4a19cc6cf8da112f60fc218ed48328590c5e3738827105a1dd438480d1a15a03448f34315885e4aaa0f9c31504ee0d3418581f303ea0e1a0f9c7870f4207cc42a431584ee1ddc3bc87890f4a3efc1c340678176019c43e42d19fca1a9a037c1fb00dd0b3e267832101e601120ddca7f059e0b440dd42cf94fe0b3c53e41bb94d629f40dd82ce85a329f453582d1217e210c3398825291242ec53b8eff14f506ee52a93d30d9200940dd93e6860f1244817862885fb2d8c00542f78b5a374a178c00318d50bae786862284e30c6c18980b105d200ca0d3c1db0cee45b413882d90946069c1e842a185ca0a820c8c6770321089e21c843103b61c4c3e5824721fa0f4420282270c5d0b9e10e83e480ef19dc03b42df919a5222105cc79070a009616f8853190a12c417383a1104a42ec01281ad0ce632b498180a90b62082a173c02518f215fc484807a85bf00944f282dd803a002c16dc373021352647ee402598f232640128c850aea1b341d088270fe620144f2810901420b5e15d80be821327940548108804b326463c8005004a160c53d81bd0709009664c82d700f600946508cad0212473442984a31df2028216bcc790afe1bac41387f3257224ac08440259932161c63c802514f6160c82e845912220f144cb938f04aa1424a774025a512107c65686c910860b5441281ff004a42ec622867320fe316216ad24701410b4e285911c85a30f541ed819d14d10b3e05082cf14aa210c41387f314d6002c416870905a229d493b85ef014629ea168ca5505a229dc9d6867323ce29ea168c0a114aa005453d42cf81420b3c2f785f314ea408c53b42cf80160dcc4218827100a028416783d507960b64a668a7a859f210c41290bb0d92028450e8a7a83770f5425881bb14790b2e5c2844516cd068e36581a30c6d02b6056831684df0f6c9d5402d8d9609ba013c027005a15aa163c00302b506462f780b313de13cc0c842c38db20f6c33e93aa85833b548af42b983b60bb415c4249800631ca0ecc1d90a5a485a06bc31b062602b406b420ba35203ec2ff953f05ea10e409741ef869a4d3a0e1c11b1cde1c1a08cce69295d045e1ea9226810b15cc9754075864e294492f924122f101167f69190803b00748d38093243604641478706803b1d1c00e804501660a3ca8a81ef0296444a022c4310c0252c200ec045006200bc00e85e7001101162f382c10166131477d919700ea139427384e9008a092404290230e26075c10585e5040e070c08b857b066e071c0678f9721510b0605984c51df6465c03a825f21be0ba412c4075a2ca177c03a410d8d6e0432155c2ab07b10ae68498768856b0ba417a811085670dcc1da42ab855649741ea8d671fba343c1ed8e568557359c72a82ab18520d341f8879f2176395c6f285a91c5a02a43ed8e5118562872155ce5724ba359c05481db0fb63dec8d38c2b13f50a862838f21001109e62838a6680ef287442087091f0a511c03b827881d70a148f2834101d50a7e3698677273109fe8da88cc84df1b643688d1c849f3fb43e2423d80060282117d09b07524292112c22f0c5d01ee6dc8d2b131a2d9403d83d507b633447ee937680f701ec4c68b651b6e267c85f931b22f616c411882251b6205bc9bb42259b6e19cc32b8ff9275a002a03dcdb7131a2d9411b800300f504362ff8f3504020bb48f59541073a1b5c389917d241e548411e90b7044903a62ff81030e7901ee6dc86c90dce209c03d80e91b5501ee6dc86c90dce209c6d18c6927122fc44cf810d0c0a02cc03d826d0ca604ac0ce95832afa184c90d410d9b721b243738827100a1fcc6d18c6927122fc415d8db081d3368c6dc8c6927122fc4402862b0bda04340e38db11dc2197c13680e8821b368c2f68db918d24e245f887f300f609b48b086530c320d74095841f23ca0fa428a40cf84de34846c880cf1b12043433e8d8c821b04341c98cc71b1a363c1b980cf1b12210c85f882d07aa1c248f38be90796067416c92411b150436127826d021a361c0678d891b1a196c6c592411b1d093e06793ff05b2093c9d583d507b609fc663424f85b209b41a182fb06262fa2086cd21049e362c0678d891b221a1c9ff85ed1316261c14f8cc707b60d7c1c9907f26ae09cc13d883d0f0e207488285970a6a04342048522853f033c6c893ff1b120dcc6c794090dcd093e6c88d21019e36246c6867d02ce2fa414f8343049e1a9c0ce881107aa3ea20b3d37502cd0a7e0678d891b2219f40b2826d0726451c66383d5033909be0018c60819f09bc6c880cf0ce6363c11b82b70dbe42fc1ea829b86e60a2696a815884ff0dcc1e5426f836e09ba13ec26d22bd033e6c7800318c2033c5f4827d29c2361a13ed3ad04df000c6308cc706be09bc41387871daa0e02137cd8f10863642067d0231b1e09bc11b86df056e033a137c00318c2363c137827d1b0e4eb48af8cc684fb362c2f78ee11b2109be6c78d8b04da4c3c6c38d910d92491c6c7841f00160adc36f864f2a4a437450884c084c31b9c42186cb1b5d097e14d82890065042e0858e6a824b1b1413181251011096e18f932084a7097c001829e820b041407640a989624864a6d8f4d0d7e176c054424f85da0d5c18886c11e2d08ee2ff955d05da3cd421f86d70e260d04142422d8d4a448432e42298bfe))))) (q (q (q (ReplayFast.packedGroup 6 0x1cf47fa895b027a16b42d488631136089c4b2423b8486002c04382dd047625a216ec00504850b564218980859b0224046914e852f000c47c4251918216b44e4424d8b5a2712121c9cf052e093412187730fd2023c0468a39146619840548a2a8487090c474897d011202348f78a32848705cc1264241848211520b9c0b3010e076c87e91a702e616cc12184a904a10afe00188ec852f16b4464424d93fa16a44e742198006313206bc0d700a60a5a075c36d01d5067e8c1831a812f025c15f40558876015418d41958b5a317a0c4c003190105562128962829b31040a18b388173000c64440618006061a008c0b9002201842bd8a1f108620b41fa8709029a273400e906d1e92304411191e6829b02e4030814d143e210c41388050fe61b2415d8110829b1c3c030c011029a02e403082cd1bda14248a2800b0b62267498d40618ae202e40a6801103121b343738827100a01845678509228a002c2d887ff033e0934abb82e329c20862030c5710172053400881890d9a1b9c41290bb105a1c243f6857900c2055403d8de320da002c0ca8f648313370c6e48dc5108620b416a8824802315c42bf8575019e14240c48433002224220c4c1890aea15c405c8219139a380c421882d104a3d9416ac709217601820c4c571017215d42bf80cf0a12002c29c814d03121c3c70b87ff0d920b549c0819f1819062629d853927263e6450f87ff2aed053616e814d07562f4c73f8ccb0aea372a0a6c2dd0ae205344e68e630af5053619480b9065e062477e814c865f02e42d48509228a16c419788431b261b9a197c3290b52209c4128805217609347b293b304310936484906d09460934111929e865316a46ec82cd1cfe1c3a16ec0b900160b74166870f0ffe0284a7083290b522ffc05985090a3e4512194cdf90aea373a16ec2dd0a7216a4026924685bb17bc05c82dd06521b343739247219a209c20f802384da008a194cdc90322371216ec32900060b72194c00b017215f436686e7104e20943f990bb065206eca7087ff18e255dc14f818686530b8c600829f17f10b7663794e117ed02e605c82dd02ee15f42ba86cd0af210ac20c82c5248e107ca1142dd81720b740bbc177166d0b7605c857d0af210640878e7f08550b169ad8dce81730b1416682c505ba2b3c4218827105a1c2401580b885bb0b14001814d82da002c56780b90cee15ec1cc8843217e209c41283d5100a42ec1b992d500364ebc2bc814c858b0b14366857505ba287c6f6800b0dce209c41687f30e120ca46ef924724ee107c13681c71bda17bc4028ded1be2088c1164329900a24248368df109464a8460742dd858a0b742ba832908d60cbc19889b9136a01147b2433188d641b46f189bd08aa0112197c6870be61b3442186a9105a1514999432988d637644e189c520da0ca216ec2c50aea11ac01081951386271438782dd065337841678de885bb0084164896f04790b2613681c6832b210c41290bb105a1c243f68827100a1fcc366857508d61644923927702aa011c164867703290b261368f49038e378a162c46b058a26fc50d82dd27260b246e242dd970216b46e142c9a72626bc4d58044858b15c421989090a1200468368011092d0a0e4ef8b8284c349dc050424f800631d2126c2230d52379a0fdc1d7087e03d436b8f570cd901be03781fb049906ee93b800304ee06ea10fc6cf0e6d08361068ab1155616a42d68aaf0152290a106cab510d2219403d8ab7008b210c33b940f105a42fc35483210e12011435241f98d9e4fb2037c21f00dd009e05482dc8033006401341b7a0da06da0e3c3c103f1036630680d882d70a0c0b54187841632aa0bfc6972a6d05ee4d4818682ab1b440bd4127841a05fa04ac605012903b636d8154807b1b3c1ed93548037076418e80ed007a006c0e39023051e545429b8439086210643e3817507d20fac5b187290952173c2e38126838f071c45185ad1309071e20f894b087210c41b9807b083209843eb8e7300661d1499180cf05b2093c0e3426188320dcc0f0852d210648b4067824f16d1006e076843908620dcc00e814f050e006a0e3c3291b69053e40c8f5126dd00f618e81d9029e18a42fe80ed02ea071c147803d20c60b14821403d82ea071c03d906305920af410a826121163b4c80f8827007a525c18f87870e2253dca9942159a5a0d345f9414f8c420c72076c215237e53ec08685ff086210e46c0814f036e16a46cd80a901d9053ea7d85ff06e6365c42e8e6f029d0856a7d85ff06e6085406786e11b2e1bd4737814f0e7a10e43e94215a9f6043403d85430d9a06dc373882d10621c243d391bf083e093c4d48d2f17ea0854858834d10aa479c05e84d1065a061a127c6cd0dce20c43d38825217620b4384832f049e349c6bd88550aea16b428892f30b5208c45b0812b25b63652127d0210cfa3bfca6593a30b76479c190834f09f225544a8824e865f2f9c5f785ad0b523bfc582899d17d5061e0788186865349046d741d980f60c7466a8cd31246070c1948cc50b5233240ec800a8653210c41387871242247419482cf04da4c3c66642cf908620b4384867d217e41eca6582cf2745011607984cf00890ca659883870286331218ec31d046e369218ec31d1b490c9633994a8863b369c03d86c90dce20c43d3882521760dcc225831d07aa) (ReplayFast.packedGroup 6 0xafa03bcd3d0432002c0028d350bfe34ec03b8d3719661b643738825217625748af826d0e7a03542188d3f1dfe0f5408e8105025901de69e8077043234f41608cb280ef001469a40738ce6522469c40018dbe000415b8288800301cc1f483eb056e529c48f84b102824a0c13f83c701be0294000407387aa06dc00c88310f4e209c008949900ee01cc07e85ad180a3e9460040fd962e3e94589407780220b249db82cf01fa28a49ba8077014104260548108859f358c7d28d5c8593082ca7089d2823f0adc96a811f29d1097e6e786771ba102e6364834d062e503c050401980321b9c366884301721bac4218019143e2b3c37386cd0d96384412f8e09059225ba12fc6eb1086006456786e70d961b348368e1081c30844167401986121bac42180191bfe038200cc01910860c2c173401988b20b8437585711086275c19485fd1f4e006418a825e8653210c69f830b05c21b9c35786ad1bbe436c0598e65083e18543fd87a70f1a000c63e8383111a25ba170c6eb10860c24185803b0b5230146ff80e120da3caca7082e086171bac42181bd1ede0382184c6e70d961bac4218f291bce06f4173c5a900750b860018c7c859f03c419742bd8422134407883e703eb1e5c128408187f20fc41858211010100fe13682cf0eee205406894fb057a0b641828309068e0d3c04c82e709e600fc737841b098900fe13682cf107e365c07e86e7104e1e1c1c083870d660d840fa803f05c10b9e14a828704da0b3c40a86a50ce64eb4906809701320b3c40a8d9701fa1b9c4138787070e04ac0fa82e72746444c5ab42e7a2262d3a170cd9701fa1b9c41687ed01320e6427986a3013a1c8438e916b055218dca8c93ad1ad225ac77583290d510af613682cf0eee205406894fb073252748d786730d4e0d1c1a7841b1cde365c07e86e7104e1e1c1c0838706c20b8418481f5007e0274390916b0552409415e8ffe85c309b41678777102a03448d7949d0ce6106c353834729f6195c13682cf107e0e647378d9701fa1b9c413882d0f0e1fb41c086b306c20b843b6876f22d61e648958637066a3bac17386a8866b06dc6b442cf8f1220a49588380810f021c1674045810e0112199c0870f550cc60438eb2865f021c89c4329810e3fb217bc08728a5044e043811285c7021c9fe42dd810e4bf2007c087001d0b56043926a857f021c6d44297810e1bda145c0870e4d0976043915a84a3021c396424d810e0d52121c39900350906a7382aa84772e2c2d68dcc83ff16b46e541af9b9616b45c4419d9922306ca708e2281ff445485640e7869a013429040bd85ee2e42024cb210b5a31c201dce3b033a012471380bd00763f846ce40bd807636740248e27009a1b9c41387871baa0e1c09e8e7f15c1012602494e1183d012611d8e271baa00742d68b92807738ec71c80e70dd620b43848d59007638d40248e2f002a307c2808242809302f407386eb105a1c246ac823b1c4e408c9d68407183d00ee12080bd078235642358a070076012415b86df204603fc0d7403b9c5e090c07386eb10621e9c41687091ab209040c68a0103ca00ec60f801d00930124713403b810e00ea05ec003192a33fc00581ff22be017c713403b869a42c442a8681017a03c427a803a84872e4c2d68dd48483021c71d800315c232540738dd5027a35640248e2721b63abc026801d1fc61ba488b8e39183e09b441686b30d6a0d8c13a834d261e1fb4979900b017a38bc210846d04ba18e2073c0e71c7508ee0248d5883ff001471d4049800638ec71c8c9521b6021c4b7826d29c2307c0f28a01009a0e8c3738343104e20c480593550a421fcc40287a709e60cb426882bb07f238d407882110092063489c419d800632520b9cbad175219dc5d8408f933a4eaa044c38d02b5021e1218087104e022437386cb08aa1b343758843011e27a44ea857f03fe26a2044c087104e090c0448087104e090c421894c81131b3c3734087810e090c044884313a90236255828b0cd5021e047808702e60224046810d13710236044817310621e9c14b824300520672044c173011e022404685a9047616b417688af01663bc20cec08f04860674119800484770804047417382e6090411d824d011206743ba808d23de0a1c14a85a9011e021c4fb84b110be16b485988c084771dd40ce8089011a23648f789c882e71dd4044808d047605cc11d8775033a090c044808d049a1cfc8f78003004a1c8a126c5a911be023c2d680a9110d090632d808e84771dd40ce8089011a23848f78a0e82e7236439f8296811f023c121800b02e64784403882910861b9c375801113aa16a42c1804d037a22120b9ca25145e090c0ce808d1086209c044877523de239412688bf02e60902047c2bf0486023c403882910861b9c3758a150d961154121906d135215fc4ea408f8486002c047845504a208ec8fd890714290946507825113ee16a44e442518486009c128408f811e02342f98662859b04340ba42bf941627142d489f1048616b401388be848327c42d489c4833b0afc0ce88d3048653844b4895b0b5216b44b28027113508ee121808f011a3afc421419d847625dc121808f011a0b344138825100a42ec4c0866112e606741ea90bf1dfe0902166c2d5048508ee15f891b0486002c0438089011a08ec46982cd12d2087c3bb830904da)) (q (ReplayFast.packedGroup 6 0x64413882d0e120592026c02b009d00de043812d0032209485d882d0e121fb401d804d006e22b45c780b5171a4fa49d9940f143a03cc10e84cf06920f5473f83c105ee006c92b806b171502d601b80b5161622c408640b5806e2e3c05a820c806f08342d689b31ba200dc0868bf9016b00fc32d4037825a006401d85ad1ba2209485d882d0e12209c4028dcf04be479c01b90231cee3732043c12d035e00ec4fa804f007a0f6c1a682ad006e408c11d40498092085409a80b5017a013400d808717122db4484906d0b062e3c2518b8b1fc61a6c136865b1719021e09a80bd016a00ec00d85ad03fe26c48368dd1010e373209ac003029202f4010803b271204d4585801910621e9c4168709104e1e1c0968215070e0e0c136835d045605965c7802b171904d605e802100764e2400c88310f4e209c3c3812d046a16b409a83f9070e0d0c1368bf902ca37442cd8dce81f3059417680f92302227a05ac0030292063405a80030336075420f8239009a161401d93b5221621347f186b306c2209c41887f30e921e9c2d6807319b208d41fc83f307aa185404f81f7039e44b20eac239031a02d4001819b009a161401d93b522163f8c1ae8827105a20c413687a703aa16b49ba807317f208d411583f91b9e097c3fb41d58b0a063405a8003033601347f1826d03fe4c3c39e85ad1b9e37440ea8dcc816b000c5908b91009a161437488270faa02d410a8b6d1fc6445c13686b50a8210949878b88816b2e2c5c8804d00061614374882d0e122c8410a8b6d1fc61df413686b525e6107c2128b890e7a2e3c05a8b8c8093000c024423781de093210ac135027a2db20d7c021035d0836001814883e316a403940578732008402b8c56836b000c629405780ae0e640108fc0832b000c64e40578732002c01086cf032a000c3738825106242ec0c48b230b56015c645419580060f6c15686cf28520e640108b99030e07c47fa40c5979a32e41a681950006310406283d5079e0b641e6835d0d921b9c3be882702561dd49ca8206818b32e40628bcc8333000c620419583b63a220bdc0f9001505360c8811081db053466d40bf9a1219f4682408f8b5a01ca022c3db06be0e0c3c387a107e616b41ed87910f4220f4878910101da0fc442d907f065603bc2dd832e804744c4090401b811e006c0018045063a002c00c88270fe620140118c6d01421b2462f93930b5a0b5c58e407b802202fa011c08f0036011418e8023032a25bc088826d063a002c00c882d0e12209c0bd831d0016006441887a7105a1c2441387870fe601ec0338d28832b002c00c882d0e12209c46d817b805601ea011cb69063a002c00c88270fe636d495b841f0bde000c4b7802303310116047801b008a1844121800a808b01ec00188f10142011463640cf8cee09a200dc01b063a023c00180cf08320804a8d817b29c206520bdc5c11609033e00d808f046e0dcc00c88310f4e000c18e80cf00e6317ca70896f05262f9a067c373003220c43d3831d000616a405489831a4653844b7829317d5006e047800302f6033c03d8019105a1c2400d85ff13064c0433991e71895006e1cc86110035033e0bd83990c22006c00180ce82f7083403d8215011e000c0da834d0d9e1b9c290900b106213443d38855276e24c41eb817a842b023c001820d036a1b3c03d86e7104a20c485d80cf042a2fd4113d04d031108560478003036a03a4136828f22be2eda0dac611036908360478003042a209c3c38611036a53ec62592bd04da1cf40398eaf28f216a41068b45044e348a10ac5ff011e0bac3088003036a1b3c3749367043e20fc4ac94fb10a6217c4ca8ace834f0f5408e40cf8e8e2eda047c2f111aa2d9c696807b1b76023c18e80cf218e076c15c921f234e36cc0958231034e201c40587890f4e44141f9899d19a5033e047831d11aa2d9c08880a9218d023e46a8b671b7634b403d801d042a431c3ed80a9019e36cc369932d0cee023c6694269900e20fc13441fb86f24ec2049c09303ae03d431381fb08620bd41e38756859349c49bc42bf97ee31bca708dbe8513047c60b427f8006096e01b814929c2043a00bd50d002d094635c86bd02ca0bb4a909583113d04de7ae813680eb0b6403a42199bb6375c9e68dd880ab4d1402a4127a352049a0ecc019075906d60ec8c3881fb03f403b8e0081fb38345f18003190235140da82ab12de09b400c88310f4e20b438488270f0e1fcc03380fc836b00141554189a0fe216c26e83db06be1e9c3c6870d07e20fcc95e90f101de084c16e40fd8312302c03b8e0129c20aaa03bc2ab1b8216a42d68df7004e2dfa039c1f500e634d407e81b480e707d403b8d3d003220b438488271a7601cc69f802b025a080469c40738432107c039421983ea02cc03b8d3d0032209c3f9861d256e09b43128d3880e734ec03b8d3d003220b438488270fe607d407e8d3725fe02ec279826d0d4a49dc03941f583ea34d45ec8d3d29c208620fac0fd1a6e01dc4ae85fd036e0dcc0d1cad30dea39ca07ecd3b01fa19f469f40fd81fa34f2090c0f3099e094207ecd3f00ee0e6469d8957003242fc41683d50e120dcc06a8bd923ca0f2c0908d3881ab41ec10e94cb27460c841a784cf03ea0f92052c67d0bda0e6400c81a320f6532c99890bf105a096c3f6870922d639849d184cd01e6) (q (ReplayFast.packedGroup 6 0x23601e80350016006401b801300761b2441290bb105a1c24031d40f27d228741a184f307aa003201fcd4f1aa619dc1b98268802700d401e803f011a004c0318c190076024ca074063806a53846a780631c41004e009803b007a00fc01a80bb016a503a05dc0350016006441887a7104e1dd46a98c19276e045c85640b5806a1b2401e800b0032209c3c3808d007e209485d880501260d346a98381143a0dcc35983d5131e0f2a049c0350d92002c00c8825217620b43848827100a2f7446e8c1906920d4450e93e927660dcc1ea83df099e0bdc9d783cd0a860a22009c035007e00f40058019104a42ec4168709104e2014136803b0d92024c987924f003602d45ee88dd18321c0c60b834906a228749d98f8f00260f7c17b40b5869a0bec6a993df1aa1024e01a826d0076532ca07930f1c51023601f8035007a000c62880a11776018e1a6940f0075014e1308c8a807f00fc0018c90807f00d401e837d033a38c40058019104a42ec41687ed104e20141cc803f04da493c987801b007638ac12b902d27be1a1c654934309aa44ac85f821d0fc616fa01fc035007a38c40058019104a42ec41388050f0e0e041ae803f1c564ebc01d403f806a00f40058019104e1e1c1c0835d06fa06744fc85fd034606da01ec035000600f401f819d007e27e401b80a700a5017e136817a80a700fc01e8e23000a00d201fc03500a6001401b803500a6017ca70803f17ba259c053403f806a014c02f94e10076210c41290bb105a1c244188227007e2f2c46e80a5182e0dcc19290bf0d4a1aa435383d507ba0f7c07984cf079a0bdc2a1811e807f014c01a803b00be210c41887a7105a1c2441387870fe600fc033803680bf00d401d8843104a42ec0018c5100c6023461f9243209a19cc02f408d8076018c00189010119018e0018c51006a210c41887a7105a1c243648bbb069a01b49f391e7126232341ea8673187e181415b83730dbe1b1432a91990776158c0ac4053807600f44f58035006e210c41288312176018c053805280c700d442188310f4e20b43848d4f182a0d34073806d126219cc70f94a919e900fe136803f006a00ec01e8003006e07944218827105a20c43ba87870f4e018c049838712de372c60a813d028a02061a6808081271c2464581151775018e001803d00c64a0c046c0a7006d018e01a800519ea457c645403f806a00f40018d4f12de314201ec003006a00dc00e803d1aaa31445ee865b04da00fc8af8cb6807b196c01a803d00c633ec00c88270f0e00dc0018c910bfe0baca7d826d050e0e041c3835d10ba37ec6e8813d15ba0f042ba94fb20ba070c2f2812880c70234143826d006a00f4031803b0d920c5c0494095a8b2006a049c0350bfe0baca7d8037003a2f2c00c88270f0e0e041b986b310ba06dc6038c17055a07a41ea801b023a10bc8df408d806a17fc17594fb006e0074987873d086200ec0ec88310f4e023460b81a70559023601b81a7276d018e01b801d000630fc5dd8019104e20b43ba870901a2479c136930f191a19f401d403d80760e6401a85ff05d600dc00e800303ca0f6c03189f31922306c10f803d0f4620fc1a583f320fe216c11882130ce61374171920d0ea20234136873d012612f4102408d906a45c40cb830e80c700d401e803507b60ab401b801d00060d345dd82c1182d017ea448c8c80a700dc67a8d4f007603ac82681891915012638f828a806b38dc4ff8037006a389400e804927c2014c218871326ce053a029c049006e00d471293e1003a014c36086010c06053a029c0350c423892024c0351c4a17fc01b801d183a00ec4ff80490c4e02341368d5705a6013467e81ef00a501361b98b6307960f3417981d301b9012601b80351c4a10e44ff8431023a0f5402680490555013601a8e2500be014c01b80351c4a007460e8d57069a10e44ff8431023a0f5401d934f284a241c67e4049806e00d4712801d183a00ec33e86d12946355a01ac0350fe6018c026841f0c2a18742f5826d0092040c60e404d80c600dc01a87f313fe013460e80b325fe1894abe810704da179c90991a70556074c16f404d809a00d2043c5030ef5018e01b803b029a38ca026c00326ea324a024c27700a500d640989ff006e01240268035013202bc05984bd183a0444031843f0ce21c4c003809480c7107c16c92f500a7000c6494035809a018c01b803b13fe27bc2628e33010e4a9402982f301ba074c01a40538076013403189ef1c66189460e80530d4e0d0c17f4087895e27fc01b80c7010e0ad4306837926c20c42043d0c51ea243f2031c41f007613cc25c93e90d4a2ae4719867323ae0aaa026c037007602ec60e811100c60ad402686730cfa079c155817f010e13cc8588d56810f27fc01b84c9223a203c5b183d519fa000c6ab918f1925018e01d804d00a719cc33e8240809300dc02480630bce014a024c037102618444ff8049183a0444129843f0e260f440eb83010ce601368f38d56809300ec4ff80370166064471982ed2afa10fc1a187130d4e483c33982b0806f08e4024842b006e043c05e8087003200ec05a882d0e12209c2d6804d1b9d02f61068087025a0064001803710621e9c087896f04b609b411940b5816a00ec0438037171208349c48b0b116225bc1368b8f014a2e2c0bf80f8816b00ec04380371712) (ReplayFast.packedGroup 6 0x2cc00c88310f4e486c103921f00260294070c5a900f502960e981d701664a740cf82a080f708c41a183f900e500ae03d8509004201740028019104e1e1c03083830d66008430880170fe6185420f84c9098202ac070802b014a04b2070d0db014b12c4043402b8042001400c88270fe61e1c03083830d66185420f84c9015613041ae865304da184400b88310f4e20b4384822b010e004c02785ab0b5200ac5b94087a0b61f1c25482fc80f70084308801700c20df40028019105a1c2441383271fe60294015925f22f205fc4b7826d01f1018600180050032209c3f9806104c209b440280a1004217bc95b841f03da20b4384820b00564072030c00300c20084100814880c300140108025a372029a010c021022200840308025000a006441387f300061844370807b009b46e41b982d3009a141404380af89562d7203dc3732372107c30e861504da17ac06c8ad310ba4b0c05790c503664a9402640618042007c03d80050152000c0098019104a42ec03d86110b520afc0c593a70ce6079c03d83730032209485d85a90316038488c83d507960bcc30882bf104e1f7c03081cf03a61664251811d015e037a070c611057e16d40c5406186e60f341ea8019104a42ec30880e100c216d42d482be81c34464030c5a903150086010861104fd008607080210032209c40287f306e647347a984a30bd6214c30b812900c22c5c5888927162501860108019104e4dd4030823d014604d6001901c825300940108019104e1fcc2d6812914ba06ec56041298042006441385ad00e620c43d38805046a0fe4094813518024dd40304135869a249c5ff41298042006441887a7032503860708003028200841b985a9002600042d6813481c3000c0108019104e4dd41b986110416096c000901d014a3dda012c02501c2000c094814180420dcc308818b02825384105825b014a000463a41418042062c1b986111802029412d800117f904a60108611037a096a070c111000a007c0128247052201cc0f2818d00320dcc3ff882d10621c243d3818b01c22ee4600896f014a09b45fe826501b20adc36f8dff04aa071c14c865081c31b249c4818711ea479c42a93e721620cb434180e0804b000c094802106e60094a7085ad0b52004c0de8001026b008458b8b0f014a2c4a012c003025200841b985a9002606f401280010b5a40740528b24825302d40884113806e076c20581fb022503b6364877c817f0734045c08b07820dcc90883d5037a006441887a704620fcc0f88012811708c412382450496008402b89391972002c02f808b01da2f346808d05017e034a076c00b048e008402b8231000634243648c41197203b43be917b06ba0f548f24117880211243ed8e4f1c0e3584369811707aa0f6c7ee8d06822f076c50981170b621da48fc86c3079a0ce409484b30bea05ba094c76b09461da416c8e471f0e392a08bca1303b635840018c9b0de620f44228787100a1e9c1f98231040604ac88283831a0e1acc1ae8fdd07a20b6408b8b630966559456f8e46822f076c87e411583b627b2089d109006504360d08012820f0f4487e82248207006404640f7842203da079c0b305da1894abe80a7087e0a341ab8713050903be7ee801281d716a4013801281cf2e645ce9003172d03760ef83cc81af45c467040c5827a4b647f140bd851e023601c805f800a00ea029c35f07b6209c41288310f0e42ec3c787a7031241fc42d81f912620fcc348869322ea086c1a5832e8077006c02980030076015c74e403b807601cc05a800a80874b6c01b403b83ca063401d89031882327463983db0afe4c1c91d8839224a20c410984dd0f4e24c40778323065d00ee0c6800b00be023401d8825106242ec3c780431a1202ee0628d048087010c6ef80b5815200da021cf8d22e2010c1af86cf29861e9c8a490bd07b620e488f8189126243c426e8323042618b415280ef04ba044c98a408d8afe336c6ef8bfb0d9e0f6c9f38dda80bf02342bf8cdb00be457a046c2f90076209441890bb0f1e1e9c0338cdb136a377c1af8879031224c483f914910b6089c878821b054e1a4411b406780160ae401b405380363a6401e819500363a6401e819900363a6401e803b10621e9c02980671262000c5de834d030d019e00d8e99007a06d2029c01b1d3200f40da805700363a6401e803b10621e9c41290bb001624c483f914910b60d0c33982310b6255fc06b80130b52092201ec03b104a1e3c413878700160df401e803f00ce0be4046805319b63ab4039408d807620c43d388250f1e42ec54588711eb62a7c42d822727ba24c418f833080cf00fc1be803b104e1e1c01e81e510621e9c41290bb00ce2a2c4388f5b14c22a7c42d83f1224a48ec109834b068a13741974067807620c43d388250f1e209c3c3800b00a607d466d88792536063c88240538076209c3c3944901523a2201fcd0915d63abc6ef403da58207448828e9a8077442ca9340378b52004a01ac5ff05d653ec08d93670fba217c0a04013806e004c00e803b002600d401e800b0032209c40287f3006e000c050805320d6322a01dc037002600d401e800b0032209c40287f300761b2401f8e310576388a01fc03500761b2401b8013007a002c00c88310f4e20b438488270f0e1fcc414803f011a38844b7826d00cd024e15b86df0535)))) (q (q (ReplayFast.packedGroup 6 0x20b4384804304da4c3c39e81a901b221745fb807700da3712021c019104e1e1c00085ff05d653ec034838106ba00f403f885c807b00045fb83171b8900a60008ce1007200a45e3400f80d20e6413e8038800301a4002800117f6377c4da86c91a6a003c66d805703ca014c373400f803220b43848001000a34d46ef8bfb0006003c12d8ddb069a479c036940f0ce6375ca268dd8801f006441887a70002001469a8bfb001e4edc6ed400f80d200140008bfb0032209c3c3800f02560e1c13a83830d6a34d46ef88310f4e209485d837303ca20b438487df0eea1b244da83d507ba0f7c7ee83cd0796004c0e782d92186376c42a90b123de03c4024809c801f000400c80051a6a377c41887a717f60dcc41687091376376c1a693b710aa479c036940f07aa08c43398dd71bb2024ca2786051fb605f2000c00300020b24007805f00d20014005803d008600fa01ec001001e002c00182c9007a091c14881128087091c14889c10a12099403280f510a20aba01ec069000a003c00080bb06be00f429d80ec801f01a4000800f027a04ac00c88310f4e000c02182470412279c01b40438002003c0958042801f0064413878700d200041c1835d0b520424009400180a2003c00085ad00d200147c68b388003003c03c8069000a000c00c85ad104e20b45868b9d0f0e1c242d4838300260d740de800113a62e540368b4c801f01a40028143169a0014034814300a2000c0d2910b161a01e40958083003601f441287d90d9204cc1b9813b0b122df42888071001e058c2428553076216d40008012801f00145be851106e60f041cc910b104a1f64364818d038a051c1188b9507624224a1480850aaa0d2c19083df0b76003a038c00516fa0f0488588250fb220b43f686c900e21d740d88147172a0ec412b8519042e04345cb408380fa163409d407d800a015c59c405180f215fc00d807d000a015c0438e9b010615c400183c100a204da043c0790aea001404589be80fb01e402b857f003615d400285ad137e501459c4079800a01e42c18c5a80f301a400280032582043c7e085ad18b61b248858b0d268e4ed441686b30d6a1c249798b99083e028c5cb90f50a922d32034c003000a01a46328069000601e4811807d0bfe04140a4407d800601a403c820b2ae60a3c081882d0e12408c05082d106860c4c16c92411eed01e60018087014201f400c8825217620b438487ed104e20141cc80790d9201a40a4815d0b22082c33b940f290228749f491e7068e0d3c10e84cf039602342a182f711ea16b4445408d800606dc62a408780fa01a400185ff0292214c0d6953f019206dc19d407f85ea4cea03ec00b0bfe0bac03c80690006052442981ad01f65164339816d011a02dc14385b1024d01e6034813480df55cc05e4069800601bc03480eb18f901a6001820b00de00740348bb903ea0d34a65824f261e09b405c406f800a0924002819500d302d4001820b014219dc85f83d5001616a407740659e4201a408e40618a4a1b8413185c50b0e1e6c292879c80ab1714841858700de17a2025c0051ec500ae00c88250fb220b43f683990af2111488786350c72155419582a90e76042a014c26d062d008600c882d0e120e6406a82ac80131424025800900fa4bfa002c06500c200144b7826d005200ac00c88310f4e209c3c387f3004201e420f86150d660e0c095805500fe487c90d80e1002501fe002802b005201844b7826d00ca01e402a802106e646e430880870a6e0d5c03d95210632013c03f84bd0d762d7203dc37323720c3403d83eb01b901ee31884a901bd015601086110746015418d8313010e12b429580ab05ca3d2c03f407980420194030800512de09b41b991b9005200ac00d8019105a1c2403c82e905ca01ec1d1831b016202ac043885f29fa01fc17e80dc810f004c2d482c480f700841728343061a132427985e10a0a142c2ed8f590d560bf46f48e5b0afe1094833407986e646e400c88310f4e09641e583130632013c1ea834306b202c426083f1010e04b2032c061000a25bc1368373004200a4015801b003220c43d38827100a1fcc95b92b9083e01cc03283cb22220c4a032c37323720b648ee943b0946088c26084c70a0a142c058830d16c606041e6806504e2149c08f404f86e64d7ca908728805301840148021250600ac0028611009e0dcc12880af01f1013e01092830a0a03e2015c00500c201ec03c802b06fa008430880bf009e020caab818d08d60be4100801100ba1634a11815f1d4606fc25e892c809f004c010800500560064413806100f604ac329826d0c2201e405f878710621e9c41290bb07060d74027812d02ee436c2d485ab04560a7c5b9407b800a00ac03d80910042025c0588171014a11bc01940a581060f040bc858d0391025e015800507825014008858d20b901ee03d802b000a0f0401580050c2202fc041802b031a11ac01082f9002216340df407b8056001401081710782020c02e85090b1a13144cd809680f300ac0108577004201840028019104e00ac095814b02a2194c136800984b2091c05982050a12474402584c5001229e4333957e805701841be8005003220c43d38827004200ac059937906e60294095865304da01e412c83a305ca04a489691a707d6184c03d8279095200da094c1d703b609aa052c37d26f2) (ReplayFast.packedGroup 6 0x37aa023c0011cb1010e0008d14807f0004516403d8002289a01dc0011c2900e60008ce2806f00046014031800230b2017c0011be500ae0008cae805300045aa402780022ec2010c0011cb900660008b2a802b00045c2401180022d02007c00116ed00360008dee801700044e540098002083a002c5a100250006000800b051e0074002800d2a2a000c004815b204603a416682231e890036000800b003a01bc811828f0012000c7f981fd217e0f54074837300ea0f2a002c001001655cc00d800d0b0a0a3c081882d0fda209c3ea8787003a408c17c8069000a04f42d680c50b52004c114838329aa1ad41b18541008e10841408755052e0b5446588bd195222d2006c001001655cc1478103104a42ec4138805003a01bc8118009085608a400685ad14a6292c73b8a4c801b2b1c55f8e771581002e00480050016316c004800500162af40008067001200140058aeb0d9221d40008019014e20b44128ae50e1242ec0318ae6801700240008069000a002c6ef8f2b004204f42d4803f0026137c1368fdd0a6e09641d183e900f5002e0008069000a1b24006813d0b064d1c885826d104e20b441887d5100a1c243d3800b276a16b435986b506ba2d342a0822b083e2e5c0738b9927d21a8c116400b80d200342d480130b0604f400480010006001415c81db001644b41ea88390b6204541189065059e357a006c6c9001e0034000800513760064079800a801b01a40028ddb137601cc000882d104a20c438490bb044e336c05380151bb20f54a0793e9068613cc006400f800a000c039800900d24b0402b8b6f19b608d400c94290efa209c41883d506c21d243c387a7225a0e1c1fc81cf013e07da004c001001255cc037800f02463b1a007c001001255cc1478103104a42ec41687090fda209c402800f003616b403783c1003a408c2d48013045200445c380fd1cee2e02008c5a9002616b42bf851100222eac0ab8bae802305d400082f90052030c5cf8fa50cee503c9f4905f068608fc0154009804e00241e08001031a0be414e80270012003c008813b03720002008c001000a15fc2ba801b017e00444ee80a680130004013805f00ba070400440278002009c0028201021d009e0028fc10016003c02583c10d92006441290bb104e201400285ad13a628741ea92571cee2e52010c0051f81003e0108001001e0a3c081882d0fda007403790230036009c6f387471be237b403590db037a286a013c0730002003c14790230d92009c85f93550ce6088c1a1920d2b0212f418d40278d920084000800f051e040c41290bb105a1c24413880500de408c01383d5000201bc1e0828f2a2a408c0c682f901d20b34159801104461484352905f068603dc015c5e50f71009e6f18e7701d237a2007c021000a003c01d4021800a0004ab98ddf00d2003c66d805706be03b40958576801f00146ed801506e6003a00ac019104a42ec0028ddf0d92000450e90bf055a376433994891bad003e00c8827100a001400083d523ca4b541e582d9043100060078037000200842ff82eb29f600542d8802b004e00e48d48e6e805700c4017812e804f008400094db0bfe0baca7d8745036e041200ac015000200842ff93f50d51008600580151086209c3c3800f000201a41b9802704da0a1c14a8387028616a400995510056008400d806103b900ae421882d0e12149442f81b711762274444806d1185008600a8843104a42ec4138805000248b40148021161e04645884027801e0004927801b0b5a4c3c00a8843104a42ec41687ed104e20142d48013004e00a40108b0f1622095c08c8525161100a64218825217620b43f68827100a2e845d3825702321494141402180522d3c44b80208053210c416870900da0d34a078b9e802b003c0008029001600642d4882d00261c24015930f004e16b45d58b17174a2ebc00a8b568057000401480690016006441887a7104e1e1c3ba800f0b52004c1b9826d050e0e1caa885ad027a05145148b1701022eba014c001001e16a401a8012801f01a40078c05000237c44e881f5005200e413e8ce480530e6400c882d10621c243d391e7216221549db832d0579003e0398001001e002c4218827105a20944028709217600f435f85fd04461aa401580291bc637a408c8012807b002c000803d036e4eb415b93191906117c569869f019a39ca01ec843104a42ec41687090fda209c00586c90002088c3548029002600ac6f18de906e617cc7a9863527c60392015d0bf07be0f743548843105a1c243f68827100a002c1cc86c923ce148435288d717fa2ffc09085f3195246ec32f4029900a165401491e717fa4a845ff40299bc639dc6f4400f800253ec007802b04da00a439e81a90bfe0bac06c885d08624c3c021801b221620943ec882d0e121b2401e801300a2014c5fe93e70b560f5408e8b7080a719f428c91e717ed01466f185191b8900f60548104805700a4021801b221620c43d388250fb220b438488270f0e1dd400085ff05d653ec03486c900063f8c1c0812b0d661ad41ae836100a201fc42e81b7007a378c01585191dce279c00940518086006c00085ff05d653ec36480d100fe21740db803d03d22ff2014c00100d21b2401c826d22e2035c18b8bc6801f000400780290129010ea2c8000805300042ff82eb29f61b242bc80290032)) (q (ReplayFast.packedGroup 5 0xa400b80010086009c33b800f0022005401c86d507b6016200ac16b06e6006400a9083079a0f4402f83d505b2060a00cc52b232500560ef81e1004200cc06d84a90162037a008c02d006a003c0b58027008619dc0338029002e00042d6801b107a500400c80110da60dcc00a9083259251ac0f0803080371fcc40292b92876006c16c85092ac60174389803303c20f4200cc00f006a00b401380430cee019c01480170de2500437783d5002216c41b98093225a46a4964946b0061003e01a802d000217bc01380430cee00a403586d10442016442083d507b60f7c1ee9021001e16b4030801106e639dc1e580cf100a0b643fa8813019618dcaa786a700464c82007c027006a00b40148001008601ac368805907b60f5411088410f1617bc33b8019001e002c01c813106e639dc1e580cf100a0b643fa881301965174730827b04e6242c1fe8332806b0064016800100de010c01481f3006a01c40b34035803200b4000806f00ce010c01481f3001e0d3413b802710a612c40648015006a006c28490f52a16131420f80c701323f1c30d82d90d660c0a01ac2a302aa19cc8eb806a8033000c0228018805b019c021802d20da17f4987803f0c42046c9b382eb007a4d4401a81270b92171ca3893cb07a61af40e181e1079901162d680528053023c0144027805e16b40134043801a16b402b403f8bfa41b48118621261e046c9b3803d21ba061424391a5018204fa01ec5c5007900b6033806b007e010c023804b001205d4022802d03d6426a016c5f3239a06f4251802d26d64a82022c06b0be6006c033843d008a420c8e685c50a4a35e42c48567094640a4279847308ea17a40d58ece808b0114035404b8452078a023c673035a018a022c0690b5a01b2021ce7f007f019c01f84330a12399402a924f051e077201fc0670036046c01f80fb273a018c0ba8759045e0404183403f8086187c082806302ea418c044803e8087196c0318175058e00fe7a2800300c900f629281610dba04942cf403b8b52014a003c37b000d00c60ef80218f02227c13840098012008401e80430daa014401d803100ea004c0ed87db02220004023834d058609bc970806b0ce616c483691f90b461aec09c403d807601d416d8012807700fc02180750026000c050804b00a2008401e87db00761cd4022403f807e01d400981db06e63f741e883e905d205a425491a721fa1ac203ac5a900950006000811680e300040b9406f80021142036c001059501ae00082aa80d3000404d4067800208e2032c00114a1018e0008f6a80c30004462405f8002371a02bc0011759014e0008c7a80a300046b6404b8002) (q (ReplayFast.packedGroup 4 0xac3618107079900160088007002e0014a4a85df2212006c1e880210e25006e87e80210c5e1c2a00bc011000e1b0c1e890ef26de0bbc15a85f50002081425e86268023006c0144009802e008c0154007800e074c0eb8011078e00740048025003e099c41b8030803b001c00883c703a60074133929c803b000c016801107d200740008007078e00640e9801f0166096402780df04da16a426484a3005e107c95140118022479400380190b5200bc004801d000205340064011800e00641b983c90022144c01780730072164c27f92e0802300741b68011000e0f241b9835d0032000401a883f007600243b286730b5200bc039907f007100ee2f7825904da0e043c285a90f9e00bc36a8038806b0db4008800707920d743c489050701001e00f801d000202cc8d380030bce081c12391270992131420f909f2586128c3898007241e0b64004916723b900a60148012806302b42ec40138032004a016c02d0b520032016c0b30032081c8d382470bbe179c0028df525fd004e2d180128057169400940298952004a013c4b10025008e25a8012804312b4009401b8b8e004a00cc1db0025005e2958012802b14b40094011830e00540078009005600440c88000802b003c15c803b0025004600e800f80ce00d400782010011003e0338035005a) (ReplayFast.packedGroup 3 0x3c00285a9000e00dc017800300a60034004806b00e6002c000827703de00e41b986df00220f541e582d9215a03fc3bb86b30fde0444a20804c8023001c01b800104ee0d341f887a10fe61e1c08889e10099002e004806b00e600340018053005e001c01b801f0bfa4c3c136828703de00e41b9805b036d00260038037001a00bc005800503ca1b4433e8073069a0b0c9d5803907aa0f7c1ee837307960b6435380d3102620443ba90bb060a47bc810804101c602742db8048800b006400f8011000a07ec00480130d8600541e683d100660ce40a94013804e00aa002c007000a1afc36086b924dd001600880050026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36037 : (runProg 6 (evenMask 217) (s36037,get4 s36037 0) p36037).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4101 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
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
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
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
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h64 h84 h93 h102 h106 h112 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u127 := (R u128 (R u126 (R u112 Z3293 112) 126) 128)
  have u124 := (R u128 (R u126 (R u112 Z3302 112) 126) 128)
  have u120 := (R u128 (R u126 (R u112 Z3304 112) 126) 128)
  have u96 := (R u128 (R u126 (R u112 Z3306 112) 126) 128)
  have good : Claims4 f s36037 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3789,(R (R Z7586 u52 52) u116 116),(R u1 Z4 1)⟩,⟨(R Z700 u110 110),(R Z4645 u127 127),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u1 Z1668 1),(R (R Z5274 u106 106) u120 120),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2541 121),Z5802,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u84 Z186 84),(R Z4042 u124 124),(R (R Z7810 u52 52) u116 116),(R u84 Z186 84)⟩,⟨(R Z887 u20 20),(R Z4800 u96 96),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1842 u52 52),Z5385,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2832,Z6759,Z2832,Z2832⟩⟩,⟨⟨(R u71 Z367 71),Z4284,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1088,Z4922,Z1088,Z1088⟩,⟨(R (R Z2056 u38 38) u48 48),Z5494,(R (R Z2056 u38 38) u48 48),(R (R Z2056 u38 38) u48 48)⟩,⟨Z3325,(R (R Z7032 u52 52) u116 116),Z3325,Z3325⟩⟩,⟨⟨Z535,(R (R Z4467 u96 96) u127 127),Z535,Z535⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5025,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2257,(R (R Z5670 u106 106) u124 124),Z2257,Z2257⟩,⟨Z3548,Z7262,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3841,Z7636,(R u65 Z25 65)⟩,⟨(R u71 Z736 71),(R Z4707 u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1714,Z5299,Z1714,Z1714⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z5824,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R Z271 u38 38),Z4075,(R (R Z7844 u52 52) u116 116),(R Z271 u38 38)⟩,⟨Z917,(R Z4833 u96 96),Z917,Z917⟩,⟨(R Z1870 u116 116),(R Z5409 u120 120),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R Z6816 u52 52) u116 116),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z427 65),Z4323,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1137 7),Z4944,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2102 57),(R Z5589 u96 96),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3375,Z7104,Z3375,Z3375⟩⟩,⟨⟨(R Z569 u28 28),(R Z4506 u124 124),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1361,(R Z5048 u120 120),Z1361,Z1361⟩,⟨(R (R Z2344 u110 110) u125 125),Z5694,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3615,(R (R (R Z7360 u28 28) u52 52) u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3884,(R (R Z7728 u52 52) u116 116),(R u1 Z41 1)⟩,⟨(R Z783 u48 48),(R Z4738 u96 96),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1768,Z5321,Z1768,Z1768⟩,⟨Z2655,(R Z5855 u124 124),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z318 71),(R Z4111 u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1001 84),(R Z4864 u106 106),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R Z5441 u96 96) u124 124),(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118)⟩,⟨(R u121 Z2962 121),(R (R Z6861 u52 52) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z458,Z4355,Z458,Z458⟩,⟨(R u71 Z1175 71),(R Z4964 u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2160 u58 58),(R Z5617 u96 96),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3434,Z7169,Z3434,Z3434⟩⟩,⟨⟨Z591,(R Z4571 u106 106),Z591,Z591⟩,⟨(R u84 Z1428 84),(R Z5207 u127 127),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2425 u48 48),(R Z5756 u106 106),(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3665,Z7439,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3990,(R (R (R Z7766 u28 28) u52 52) u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z845 65),Z4778,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1813,Z5354,Z1813,Z1813⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z6729 u52 52) u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z335 7),Z4231,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1049 u29 29),(R Z4882 u127 127),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u71 Z2010 71),(R (R Z5470 u106 106) u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z3060 121),Z6935,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z492 u106 106),(R Z4437 u96 96),(R Z492 u106 106),(R Z492 u106 106)⟩,⟨(R u57 Z1244 57),Z4997,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2225,(R (R Z5641 u96 96) u124 124),Z2225,Z2225⟩,⟨Z3501,(R (R Z7225 u52 52) u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u93 Z644 93),Z4603,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1571,(R Z5243 u96 96),Z1571,Z1571⟩,⟨(R u128 (R u112 Z2497 112) 128),(R Z5779 u106 106),(R u128 (R u112 Z2497 112) 128),(R u128 (R u112 Z2497 112) 128)⟩,⟨Z3742,(R (R Z7477 u52 52) u116 116),Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3806,(R Z7593 u28 28),(R u1 Z13 1)⟩,⟨(R (R Z704 u94 94) u110 110),Z4675,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u1 Z1677 1),Z5279,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 Z2548 121),(R Z5806 u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4056,(R (R Z7815 u52 52) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z897,Z4805,Z897,Z897⟩,⟨Z1846,(R Z5389 u127 127),Z1846,Z1846⟩,⟨Z2837,Z6780,Z2837,Z2837⟩⟩,⟨⟨Z386,Z4299,Z386,Z386⟩,⟨(R (R Z1101 u30 30) u54 54),Z4928,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u112 (R u102 Z2067 102) 112),(R Z5498 u127 127),(R u112 (R u102 Z2067 102) 112),(R u112 (R u102 Z2067 102) 112)⟩,⟨Z3335,(R Z7043 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z544,Z4478,Z544,Z544⟩,⟨Z1316,Z5030,Z1316,Z1316⟩,⟨(R u112 Z2275 112),Z5675,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3566,Z7273,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3860,Z7668,(R u65 Z29 65)⟩,⟨(R u71 Z746 71),(R Z4714 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1732,(R Z5305 u124 124),Z1732,Z1732⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z5828,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4083 u106 106),Z7850,(R u102 Z288 102)⟩,⟨(R Z938 u20 20),(R (R Z4837 u96 96) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u102 Z1899 102),(R Z5414 u127 127),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6839 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z436,(R Z4331 u106 106),Z436,Z436⟩,⟨(R u7 Z1146 7),(R Z4949 u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2125 121),(R Z5594 u96 96),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3385,(R Z7133 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z575,(R Z4511 u127 127),Z575,Z575⟩,⟨(R Z1365 u28 28),(R Z5052 u124 124),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z5698,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3620,(R (R Z7381 u52 52) u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3899,(R Z7744 u28 28),(R u65 Z62 65)⟩,⟨(R u112 Z799 112),Z4745,(R u112 Z799 112),(R u112 Z799 112)⟩,⟨Z1782,(R Z5326 u127 127),Z1782,Z1782⟩,⟨Z2659,(R Z5859 u127 127),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z322 71),(R Z4115 u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1010 84),Z4868,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R (R u102 Z1976 102) u110 110) u118 118),Z5446,(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R (R u102 Z1976 102) u110 110) u118 118)⟩,⟨(R u57 Z3019 57),(R (R Z6872 u52 52) u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z465,(R Z4365 u127 127),Z465,Z465⟩,⟨Z1191,(R Z4982 u96 96),Z1191,Z1191⟩,⟨Z2198,(R (R Z5622 u96 96) u120 120),Z2198,Z2198⟩,⟨Z3452,Z7183,Z3452,Z3452⟩⟩,⟨⟨Z596,(R (R Z4579 u106 106) u120 120),Z596,Z596⟩,⟨(R u93 Z1490 93),Z5213,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u112 Z2431 112),(R (R Z5760 u106 106) u127 127),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3691,(R Z7445 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4003,Z7776,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z856 65),Z4784,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1817,(R Z5360 u120 120),Z1817,Z1817⟩,⟨Z2764,Z6741,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z339 7),(R Z4247 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u93 Z1054 93),(R Z4892 u124 124),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u71 Z2019 71),Z5475,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6958,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z499,(R Z4447 u96 96),Z499,Z499⟩,⟨(R Z1256 u29 29),(R Z5001 u127 127),(R Z1256 u29 29),(R Z1256 u29 29)⟩,⟨Z2238,(R (R Z5646 u96 96) u127 127),Z2238,Z2238⟩,⟨Z3517,Z7244,Z3517,Z3517⟩⟩,⟨⟨Z654,(R Z4619 u127 127),Z654,Z654⟩,⟨(R u93 Z1590 93),Z5249,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u112 (R Z2502 u110 110) 112),(R (R Z5783 u106 106) u120 120),(R u112 (R Z2502 u110 110) 112),(R u112 (R Z2502 u110 110) 112)⟩,⟨Z3754,(R (R Z7488 u52 52) u116 116),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3826,Z7615,(R u1 Z17 1)⟩,⟨(R u7 Z713 7),(R Z4686 u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1695 65),(R Z5283 u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2560,(R Z5810 u127 127),Z2560,Z2560⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4062,(R (R Z7821 u52 52) u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z904 84),(R Z4810 u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1857,(R Z5394 u120 120),Z1857,Z1857⟩,⟨Z2842,Z6789,Z2842,Z2842⟩⟩,⟨⟨(R u1 Z401 1),(R Z4304 u120 120),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1114,Z4933,Z1114,Z1114⟩,⟨(R u57 Z2086 57),(R Z5502 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3351,Z7052,Z3351,Z3351⟩⟩,⟨⟨Z548,Z4490,Z548,Z548⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5034 u124 124),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2295,(R Z5679 u127 127),Z2295,Z2295⟩,⟨Z3574,Z7284,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3864,(R Z7693 u28 28),(R u65 Z33 65)⟩,⟨Z758,(R (R Z4722 u120 120) u124 124),Z758,Z758⟩,⟨(R u102 Z1744 102),(R (R Z5310 u120 120) u124 124),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2632,(R Z5832 u120 120),Z2632,Z2632⟩⟩,⟨⟨(R u102 Z292 102),Z4092,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u84 Z945 84),Z4845,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u102 Z1905 102),(R Z5431 u96 96),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u57 Z2945 57),(R Z6844 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z446,Z4339,Z446,Z446⟩,⟨(R u71 Z1161 71),Z4954,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2140,(R (R Z5608 u96 96) u106 106),Z2140,Z2140⟩,⟨Z3413,Z7141,Z3413,Z3413⟩⟩,⟨⟨Z581,(R Z4557 u106 106),Z581,Z581⟩,⟨Z1388,(R (R Z5056 u124 124) u127 127),Z1388,Z1388⟩,⟨Z2401,(R Z5702 u120 120),Z2401,Z2401⟩,⟨Z3642,(R Z7413 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3943,(R Z7751 u28 28),(R u65 Z66 65)⟩,⟨(R u1 Z814 1),(R Z4749 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1793,(R Z5344 u96 96),Z1793,Z1793⟩,⟨(R Z2663 u116 116),(R Z5864 u124 124),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4120 u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4873 u120 120),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1987 7),(R Z5451 u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3029 57),(R (R Z6881 u52 52) u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z477,(R Z4421 u96 96),Z477,Z477⟩,⟨Z1202,(R Z4987 u96 96),Z1202,Z1202⟩,⟨Z2210,(R Z5627 u96 96),Z2210,Z2210⟩,⟨Z3472,Z7195,Z3472,Z3472⟩⟩,⟨⟨(R Z620 u29 29),(R (R Z4585 u106 106) u127 127),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5218,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2440,(R (R Z5765 u106 106) u120 120),Z2440,Z2440⟩,⟨Z3706,(R Z7450 u28 28),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z141,Z4025,Z7787,Z141⟩,⟨Z871,Z4790,Z871,Z871⟩,⟨Z1822,(R Z5374 u106 106),Z1822,Z1822⟩,⟨(R (R Z2770 u118 118) u125 125),(R (R Z6746 u52 52) u116 116),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z343 7),Z4265,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1062,(R Z4896 u124 124),Z1062,Z1062⟩,⟨Z2024,(R Z5479 u124 124),Z2024,Z2024⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z6980 u52 52) u116 116),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z514,(R Z4453 u96 96),Z514,Z514⟩,⟨(R u121 Z1271 121),(R Z5016 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2242,(R (R (R Z5650 u96 96) u120 120) u124 124),Z2242,Z2242⟩,⟨Z3524,(R Z7251 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u46 Z665 46),Z4635,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5255 u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2516 57),(R (R (R Z5787 u106 106) u120 120) u127 127),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3775,(R (R (R Z7529 u28 28) u52 52) u116 116),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R (R Z7625 u52 52) u116 116),(R u65 Z21 65)⟩,⟨(R u7 Z722 7),(R Z4699 u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1703 65),Z5288,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2584 u52 52) u58 58),(R (R Z5814 u120 120) u124 124),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨Z247,(R Z4070 u96 96),(R (R Z7830 u52 52) u116 116),Z247⟩,⟨Z908,(R (R Z4828 u96 96) u106 106),Z908,Z908⟩,⟨Z1866,(R Z5405 u120 120),Z1866,Z1866⟩,⟨Z2864,(R Z6808 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R u65 Z418 65),(R Z4317 u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1127 u94 94) u118 118),Z4937,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u57 Z2095 57),(R (R Z5506 u120 120) u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3357,Z7078,Z3357,Z3357⟩⟩,⟨⟨Z555,(R Z4501 u120 120),Z555,Z555⟩,⟨Z1341,(R Z5044 u120 120),Z1341,Z1341⟩,⟨(R Z2321 u61 61),(R Z5684 u120 120),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3610,(R (R Z7290 u52 52) u116 116),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3880,(R (R Z7710 u52 52) u116 116),(R u1 Z37 1)⟩,⟨Z775,(R (R Z4731 u124 124) u127 127),Z775,Z775⟩,⟨(R u102 Z1757 102),Z5315,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R Z2637 u52 52),(R (R Z5836 u120 120) u127 127),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 Z314 7),Z4103,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z969,(R Z4859 u106 106),Z969,Z969⟩,⟨(R u102 Z1951 102),(R Z5437 u96 96),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u121 Z2955 121),Z6852,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z454,Z4348,Z454,Z454⟩,⟨(R u71 Z1169 71),Z4960,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u46 Z2147 46),(R (R Z5613 u96 96) u106 106),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3425,Z7163,Z3425,Z3425⟩⟩,⟨⟨Z587,(R Z4567 u106 106),Z587,Z587⟩,⟨Z1392,(R Z5198 u106 106),Z1392,Z1392⟩,⟨Z2417,(R (R Z5706 u120 120) u127 127),Z2417,Z2417⟩,⟨Z3656,Z7420,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3967 u124 124),(R (R (R Z7761 u28 28) u52 52) u116 116),(R u65 Z70 65)⟩,⟨(R u1 Z827 1),(R Z4771 u96 96),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1799,(R (R Z5349 u96 96) u120 120),Z1799,Z1799⟩,⟨Z2732,(R (R Z5869 u120 120) u124 124),Z2732,Z2732⟩⟩,⟨⟨(R u71 Z331 71),(R Z4215 u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1023,Z4878,Z1023,Z1023⟩,⟨(R u7 Z1995 7),(R Z5465 u106 106),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3033 57),(R Z6907 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z488 u106 106),(R (R Z4430 u96 96) u106 106),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R u84 Z1220 84),(R Z4992 u106 106),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2220,(R (R Z5631 u96 96) u127 127),Z2220,Z2220⟩,⟨Z3491,(R (R Z7213 u52 52) u116 116),Z3491,Z3491⟩⟩,⟨⟨Z632,Z4590,Z632,Z632⟩,⟨Z1559,(R (R Z5237 u96 96) u106 106),Z1559,Z1559⟩,⟨(R u112 Z2487 112),(R Z5775 u106 106),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3716,(R (R Z7466 u52 52) u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4031,(R (R Z7796 u52 52) u116 116),(R u84 Z179 84)⟩,⟨Z883,Z4795,Z883,Z883⟩,⟨Z1829,(R (R Z5379 u106 106) u120 120),Z1829,Z1829⟩,⟨Z2828,(R Z6754 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R u71 Z363 71),(R Z4275 u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1076,(R Z4900 u127 127),Z1076,Z1076⟩,⟨(R (R Z2052 u38 38) u48 48),Z5484,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨Z3318,(R (R Z7014 u52 52) u116 116),Z3318,Z3318⟩⟩,⟨⟨Z522,(R (R Z4461 u96 96) u124 124),Z522,Z522⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5020 u106 106) u127 127),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2250,(R Z5666 u106 106),Z2250,Z2250⟩,⟨Z3531,(R (R (R Z7255 u28 28) u52 52) u116 116),Z3531,Z3531⟩⟩,⟨⟨Z679,(R Z4640 u120 120),Z679,Z679⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5269 u106 106),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2524 57),Z5792,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3782,(R (R Z7559 u52 52) u116 116),Z3782,Z3782⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3801,(R Z7589 u28 28),(R u1 Z5 1)⟩,⟨(R (R Z701 u94 94) u110 110),(R Z4646 u127 127),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u1 Z1672 1),(R (R Z5275 u106 106) u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2542 121),Z5803,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u84 Z187 84),(R Z4046 u127 127),Z7812,(R u84 Z187 84)⟩,⟨(R u84 Z891 84),Z4801,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1843 u52 52),Z5386,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2833,Z6760,Z2833,Z2833⟩⟩,⟨⟨(R u71 Z368 71),Z4289,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1097 u30 30),(R Z4924 u96 96),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u102 Z2057 102),Z5495,(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨Z3326,(R (R Z7034 u52 52) u116 116),Z3326,Z3326⟩⟩,⟨⟨Z540,(R Z4474 u106 106),Z540,Z540⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5026 u120 120),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2258,(R (R Z5671 u106 106) u127 127),Z2258,Z2258⟩,⟨Z3555,(R (R Z7263 u52 52) u116 116),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3854,(R (R Z7641 u52 52) u116 116),(R u65 Z26 65)⟩,⟨(R u71 Z739 71),(R Z4709 u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1720,(R Z5301 u124 124),Z1720,Z1720⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z5825 u120 120),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R Z272 u38 38),Z4076,(R (R Z7846 u52 52) u116 116),(R Z272 u38 38)⟩,⟨Z928,(R Z4834 u96 96),Z928,Z928⟩,⟨Z1871,(R Z5411 u127 127),Z1871,Z1871⟩,⟨Z2888,Z6834,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z428 65),Z4324,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1139 7),Z4946,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2105,(R Z5590 u96 96),Z2105,Z2105⟩,⟨Z3378,Z7124,Z3378,Z3378⟩⟩,⟨⟨(R Z570 u28 28),(R Z4508 u124 124),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R Z1362 u28 28),(R Z5049 u124 124),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5695 u120 120),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3616,Z7370,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3885,(R (R Z7732 u52 52) u116 116),(R u1 Z43 1)⟩,⟨(R u112 Z788 112),Z4739,(R u112 Z788 112),(R u112 Z788 112)⟩,⟨Z1770,Z5323,Z1770,Z1770⟩,⟨Z2656,(R Z5856 u127 127),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z319 71),(R Z4112 u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1004 84),(R (R Z4865 u106 106) u120 120),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R u102 Z1972 102) u110 110),(R (R Z5442 u96 96) u127 127),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u121 Z2963 121),Z6864,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z459,(R Z4358 u120 120),Z459,Z459⟩,⟨Z1182,(R Z4965 u127 127),Z1182,Z1182⟩,⟨Z2189,(R Z5619 u96 96),Z2189,Z2189⟩,⟨Z3437,(R (R Z7170 u52 52) u116 116),Z3437,Z3437⟩⟩,⟨⟨Z592,(R Z4573 u106 106),Z592,Z592⟩,⟨(R u84 Z1434 84),(R Z5209 u96 96),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R Z2426 u48 48),(R Z5757 u106 106),(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3666,Z7440,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3999 u96 96),(R (R (R Z7768 u28 28) u52 52) u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z847 65),Z4780,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1814,Z5355,Z1814,Z1814⟩,⟨(R (R Z2744 u54 54) u61 61),Z6733,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z336 7),Z4235,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1050,Z4889,Z1050,Z1050⟩,⟨(R u71 Z2013 71),(R (R Z5471 u106 106) u124 124),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z3069 u124 124) u127 127),Z6943,(R (R Z3069 u124 124) u127 127),(R (R Z3069 u124 124) u127 127)⟩⟩,⟨⟨Z493,(R Z4438 u96 96),Z493,Z493⟩,⟨(R u57 Z1245 57),Z4998,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2230,(R (R Z5642 u96 96) u127 127),Z2230,Z2230⟩,⟨Z3503,(R Z7228 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z647,(R Z4610 u120 120),Z647,Z647⟩,⟨Z1572,(R (R Z5245 u96 96) u124 124),Z1572,Z1572⟩,⟨(R u112 Z2498 112),(R (R Z5780 u106 106) u120 120),(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3746,Z7480,Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3809,(R Z7594 u28 28),(R u1 Z14 1)⟩,⟨Z705,Z4679,Z705,Z705⟩,⟨(R u65 Z1689 65),Z5280,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2550 121),Z5807,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4057,(R (R Z7817 u52 52) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z901 84),Z4807,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1848,Z5391,Z1848,Z1848⟩,⟨Z2838,(R Z6783 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u1 Z389 1),Z4300,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4929,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u112 (R u102 Z2071 102) 112),Z5499,(R u112 (R u102 Z2071 102) 112),(R u112 (R u102 Z2071 102) 112)⟩,⟨Z3337,Z7046,Z3337,Z3337⟩⟩,⟨⟨Z545,Z4479,Z545,Z545⟩,⟨Z1317,Z5031,Z1317,Z1317⟩,⟨Z2277,Z5676,Z2277,Z2277⟩,⟨Z3568,Z7275,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3861,(R (R Z7671 u52 52) u116 116),(R u65 Z30 65)⟩,⟨(R u71 Z748 71),(R Z4715 u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1734 u38 38),(R Z5307 u120 120),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2613,(R Z5829 u120 120),Z2613,Z2613⟩⟩,⟨⟨(R u102 Z289 102),Z4086,(R (R Z7851 u52 52) u116 116),(R u102 Z289 102)⟩,⟨(R Z940 u20 20),(R Z4839 u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u102 Z1900 102),(R (R Z5415 u120 120) u124 124),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6840 u28 28),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z440,Z4334,Z440,Z440⟩,⟨(R u7 Z1148 7),(R Z4950 u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2126 121),(R (R Z5595 u96 96) u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3386,(R Z7134 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z577,(R Z4553 u106 106),Z577,Z577⟩,⟨(R Z1366 u28 28),(R Z5053 u127 127),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5699 u120 120),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3632,(R (R Z7393 u52 52) u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3915,(R (R (R Z7746 u28 28) u52 52) u116 116),(R u65 Z63 65)⟩,⟨(R u112 Z802 112),Z4746,(R u112 Z802 112),(R u112 Z802 112)⟩,⟨Z1787,(R Z5340 u96 96),Z1787,Z1787⟩,⟨(R Z2660 u116 116),(R (R Z5860 u120 120) u124 124),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4117 u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1013 84),Z4870,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1981 7),Z5448,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3020 57),(R (R Z6876 u52 52) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z467,(R Z4366 u127 127),Z467,Z467⟩,⟨Z1196,(R Z4983 u96 96),Z1196,Z1196⟩,⟨Z2204,(R (R Z5623 u96 96) u124 124),Z2204,Z2204⟩,⟨Z3469,Z7189,Z3469,Z3469⟩⟩,⟨⟨Z597,(R (R Z4581 u106 106) u124 124),Z597,Z597⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5214,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R u112 Z2432 112),(R Z5762 u106 106),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3694,(R Z7446 u28 28),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4010 u106 106),Z7777,(R u71 (R u65 Z125 65) 71)⟩,⟨Z859,(R Z4786 u96 96),Z859,Z859⟩,⟨Z1818,(R Z5361 u124 124),Z1818,Z1818⟩,⟨(R (R Z2766 u118 118) u125 125),Z6743,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z340 7),Z4254,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1056,(R Z4893 u127 127),Z1056,Z1056⟩,⟨(R u71 Z2021 71),Z5476,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6964,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z500,(R Z4449 u96 96),Z500,Z500⟩,⟨(R u121 Z1265 121),(R Z5012 u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2239,(R (R Z5647 u96 96) u120 120),Z2239,Z2239⟩,⟨Z3519,(R Z7248 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z657,Z4628,Z657,Z657⟩,⟨(R u93 Z1591 93),Z5250,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2507,(R (R Z5784 u106 106) u124 124),Z2507,Z2507⟩,⟨Z3756,(R (R Z7510 u52 52) u116 116),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3827,(R (R Z7616 u52 52) u116 116),(R u1 Z18 1)⟩,⟨(R u7 Z714 7),(R Z4688 u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1698 65),(R Z5284 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2570,(R Z5811 u120 120),Z2570,Z2570⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4063,(R (R Z7825 u52 52) u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z905 84),(R Z4811 u124 124),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1859,(R Z5395 u124 124),Z1859,Z1859⟩,⟨Z2843,(R (R Z6791 u52 52) u116 116),Z2843,Z2843⟩⟩,⟨⟨(R u1 Z402 1),(R Z4306 u124 124),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z4934 u120 120),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u57 Z2089 57),(R Z5503 u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3352,Z7069,Z3352,Z3352⟩⟩,⟨⟨Z550,Z4494,Z550,Z550⟩,⟨(R Z1338 u122 122),(R Z5035 u127 127),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u46 Z2296 46),Z5681,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3575,(R (R Z7285 u52 52) u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3866,(R (R (R Z7695 u28 28) u52 52) u116 116),(R u65 Z34 65)⟩,⟨Z764,(R (R Z4723 u120 120) u124 124),Z764,Z764⟩,⟨(R u102 Z1750 102),(R (R Z5311 u120 120) u127 127),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2633,(R Z5833 u124 124),Z2633,Z2633⟩⟩,⟨⟨(R u102 Z293 102),Z4099,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u84 Z947 84),(R Z4846 u120 120),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1911,(R (R Z5433 u96 96) u106 106),Z1911,Z1911⟩,⟨(R u57 Z2946 57),(R Z6845 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z450,Z4345,Z450,Z450⟩,⟨(R u71 Z1163 71),(R Z4956 u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u46 Z2141 46),(R (R Z5609 u96 96) u106 106),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3417,Z7145,Z3417,Z3417⟩⟩,⟨⟨Z584,(R Z4560 u106 106),Z584,Z584⟩,⟨Z1389,Z5193,Z1389,Z1389⟩,⟨Z2412,(R Z5703 u124 124),Z2412,Z2412⟩,⟨Z3645,Z7416,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3955,(R (R (R Z7752 u28 28) u52 52) u116 116),(R u65 Z67 65)⟩,⟨(R u1 Z817 1),(R Z4750 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1794,(R Z5346 u96 96),Z1794,Z1794⟩,⟨(R Z2664 u116 116),(R Z5865 u127 127),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4203 u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z4874 u124 124),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1990 7),(R Z5452 u124 124),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3030 57),(R (R Z6883 u52 52) u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z478,(R Z4422 u96 96),Z478,Z478⟩,⟨(R Z1203 u20 20),(R (R Z4988 u96 96) u120 120),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2212,(R Z5628 u96 96),Z2212,Z2212⟩,⟨Z3475,Z7198,Z3475,Z3475⟩⟩,⟨⟨(R u93 Z628 93),(R (R Z4586 u106 106) u127 127),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5220 u124 124),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2453 u127 127),(R (R Z5766 u106 106) u124 124),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3707,(R (R (R Z7451 u28 28) u52 52) u116 116),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4026,(R (R Z7789 u52 52) u116 116),(R Z162 u20 20)⟩,⟨Z873,Z4791,Z873,Z873⟩,⟨Z1823,(R Z5376 u106 106),Z1823,Z1823⟩,⟨Z2825,Z6751,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z344 7),Z4266,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u93 Z1064 93),(R Z4897 u127 127),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2030,(R Z5480 u127 127),Z2030,Z2030⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z6990 u52 52) u116 116),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z515,(R Z4455 u96 96),Z515,Z515⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5017 u106 106),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2244,(R (R (R Z5652 u96 96) u124 124) u127 127),Z2244,Z2244⟩,⟨Z3527,(R Z7252 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R u46 Z667 46),(R Z4637 u120 120),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5256 u124 124),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2518 57),(R (R (R Z5788 u106 106) u124 124) u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3776,Z7547,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3833,(R (R Z7628 u52 52) u116 116),(R u65 Z22 65)⟩,⟨(R u7 Z723 7),(R Z4702 u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1704 65),(R Z5289 u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z5815 u120 120) u127 127),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z268,(R Z4071 u96 96),(R (R Z7832 u52 52) u116 116),Z268⟩,⟨Z909,(R Z4829 u96 96),Z909,Z909⟩,⟨(R Z1867 u116 116),(R Z5406 u124 124),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R Z2872 u120 120) u127 127),Z6811,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4319 u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z4939 u96 96),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u57 Z2097 57),(R (R Z5507 u120 120) u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3359,(R (R Z7080 u52 52) u116 116),Z3359,Z3359⟩⟩,⟨⟨Z557,(R Z4502 u120 120),Z557,Z557⟩,⟨Z1352,(R Z5045 u124 124),Z1352,Z1352⟩,⟨Z2334,(R Z5685 u124 124),Z2334,Z2334⟩,⟨Z3611,(R (R Z7292 u52 52) u116 116),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3881,Z7713,(R u1 Z38 1)⟩,⟨Z779,Z4734,Z779,Z779⟩,⟨(R Z1762 u106 106),(R Z5317 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2638 u52 52),(R (R Z5837 u124 124) u127 127),(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u7 Z315 7),Z4104,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z997 84),(R Z4860 u106 106),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u102 Z1954 102),(R Z5438 u96 96),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u121 Z2956 121),(R (R Z6854 u52 52) u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z455,Z4350,Z455,Z455⟩,⟨(R u71 Z1171 71),Z4961,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u46 Z2149 46),(R (R (R Z5614 u96 96) u106 106) u120 120),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3427,(R (R Z7165 u52 52) u116 116),Z3427,Z3427⟩⟩,⟨⟨Z588,(R Z4568 u106 106),Z588,Z588⟩,⟨Z1393,Z5200,Z1393,Z1393⟩,⟨Z2418,(R (R Z5707 u124 124) u127 127),Z2418,Z2418⟩,⟨Z3658,(R (R Z7421 u52 52) u116 116),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3971 u127 127),(R Z7763 u28 28),(R u65 Z71 65)⟩,⟨(R u1 Z828 1),Z4772,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1803,(R (R Z5350 u96 96) u124 124),Z1803,Z1803⟩,⟨Z2735,(R (R Z5870 u120 120) u127 127),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z332 71),Z4218,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1027,Z4879,Z1027,Z1027⟩,⟨(R u7 Z1996 7),(R Z5467 u106 106),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3034 57),(R (R Z6915 u52 52) u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z489 u106 106),(R (R Z4431 u96 96) u106 106),(R Z489 u106 106),(R Z489 u106 106)⟩,⟨(R (R Z1232 u96 96) u120 120),Z4993,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2221,(R Z5638 u96 96),Z2221,Z2221⟩,⟨Z3495,(R Z7217 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R u93 Z635 93),Z4598,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1560,(R Z5238 u96 96),Z1560,Z1560⟩,⟨(R u128 (R u112 Z2488 112) 128),(R (R Z5776 u106 106) u120 120),(R u128 (R u112 Z2488 112) 128),(R u128 (R u112 Z2488 112) 128)⟩,⟨Z3722,Z7470,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4033,Z7799,(R u84 Z181 84)⟩,⟨Z884,(R Z4796 u120 120),Z884,Z884⟩,⟨Z1831,(R (R Z5380 u106 106) u124 124),Z1831,Z1831⟩,⟨Z2829,Z6755,Z2829,Z2829⟩⟩,⟨⟨(R u71 Z364 71),Z4278,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1077,(R (R Z4901 u120 120) u124 124),Z1077,Z1077⟩,⟨(R Z2053 u38 38),(R Z5485 u120 120),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z3319,Z7017,Z3319,Z3319⟩⟩,⟨⟨Z523,(R (R Z4462 u96 96) u124 124),Z523,Z523⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5021,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2251,(R Z5667 u106 106),Z2251,Z2251⟩,⟨Z3534,(R Z7256 u28 28),Z3534,Z3534⟩⟩,⟨⟨Z680,(R Z4642 u124 124),Z680,Z680⟩,⟨Z1659,(R Z5271 u106 106),Z1659,Z1659⟩,⟨(R u57 Z2525 57),(R Z5793 u120 120),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3783,(R (R Z7562 u52 52) u116 116),Z3783,Z3783⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3803,(R Z7590 u28 28),(R u1 Z6 1)⟩,⟨(R (R Z702 u94 94) u110 110),(R Z4647 u127 127),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u1 Z1674 1),(R (R Z5276 u106 106) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2544 121),(R Z5804 u120 120),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z189,(R Z4047 u127 127),(R (R Z7813 u52 52) u116 116),Z189⟩,⟨(R u84 Z892 84),(R Z4803 u106 106),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1844 u52 52),(R Z5387 u120 120),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2834,(R (R Z6762 u52 52) u116 116),Z2834,Z2834⟩⟩,⟨⟨(R u71 Z369 71),Z4297,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4925,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u112 (R u102 Z2058 102) 112),(R Z5496 u120 120),(R u112 (R u102 Z2058 102) 112),(R u112 (R u102 Z2058 102) 112)⟩,⟨Z3327,(R (R Z7036 u52 52) u116 116),Z3327,Z3327⟩⟩,⟨⟨Z541,(R Z4476 u106 106),Z541,Z541⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5027 u124 124),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2262,Z5672,Z2262,Z2262⟩,⟨Z3563,Z7265,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3858,(R (R (R Z7650 u28 28) u52 52) u116 116),(R u65 Z27 65)⟩,⟨(R u71 Z742 71),(R Z4711 u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1726,(R Z5302 u127 127),Z1726,Z1726⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z5826 u124 124),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4081 u106 106),(R (R Z7848 u52 52) u116 116),(R u102 Z286 102)⟩,⟨Z932,(R (R Z4835 u96 96) u120 120),Z932,Z932⟩,⟨(R Z1893 u38 38),(R Z5412 u120 120),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6835,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4329 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1141 7),Z4947,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2121 121),(R Z5592 u96 96),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3382,(R Z7130 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R Z571 u28 28),(R Z4509 u127 127),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R Z1363 u28 28),(R Z5050 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5696 u124 124),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3617,Z7378,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3886,(R Z7733 u28 28),(R u1 Z44 1)⟩,⟨(R u112 Z791 112),(R Z4741 u106 106),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨Z1773,(R Z5324 u120 120),Z1773,Z1773⟩,⟨Z2657,(R Z5857 u120 120),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z320 71),(R Z4113 u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1007 84),(R (R Z4866 u106 106) u124 124),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),(R Z5444 u106 106),(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z6867 u52 52) u116 116),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z460,(R Z4360 u120 120),Z460,Z460⟩,⟨Z1184,(R Z4979 u96 96),Z1184,Z1184⟩,⟨Z2194,(R Z5620 u96 96),Z2194,Z2194⟩,⟨Z3439,(R (R Z7172 u52 52) u116 116),Z3439,Z3439⟩⟩,⟨⟨Z593,(R Z4575 u106 106),Z593,Z593⟩,⟨(R (R Z1443 u96 96) u124 124),Z5210,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R u112 Z2428 112),(R (R Z5758 u106 106) u120 120),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3689,(R (R Z7442 u52 52) u116 116),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4001,Z7769,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z849 65),(R Z4782 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1815,Z5358,Z1815,Z1815⟩,⟨Z2758,(R Z6738 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z337 7),Z4239,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u93 Z1051 93),Z4890,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u71 Z2016 71),(R (R Z5472 u106 106) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z6944 u52 52) u116 116),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z496,(R Z4439 u96 96),Z496,Z496⟩,⟨(R u57 Z1250 57),(R Z4999 u120 120),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2236,(R Z5643 u96 96),Z2236,Z2236⟩,⟨Z3505,Z7231,Z3505,Z3505⟩⟩,⟨⟨Z652,(R Z4614 u124 124),Z652,Z652⟩,⟨(R Z1574 u29 29),(R (R Z5246 u96 96) u127 127),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u128 (R u112 Z2499 112) 128),(R (R Z5781 u106 106) u124 124),(R u128 (R u112 Z2499 112) 128),(R u128 (R u112 Z2499 112) 128)⟩,⟨Z3750,(R (R Z7481 u52 52) u116 116),Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3823,(R (R (R Z7595 u28 28) u52 52) u116 116),(R u1 Z15 1)⟩,⟨(R u7 Z707 7),(R Z4682 u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1692 65),Z5281,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2551 121),(R Z5808 u120 120),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4058,Z7818,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z902 84),Z4808,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1851,Z5392,Z1851,Z1851⟩,⟨Z2839,Z6786,Z2839,Z2839⟩⟩,⟨⟨(R u1 Z396 1),(R Z4301 u120 120),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1105,Z4931,Z1105,Z1105⟩,⟨(R u112 Z2074 112),(R Z5500 u120 120),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3339,Z7049,Z3339,Z3339⟩⟩,⟨⟨Z546,Z4482,Z546,Z546⟩,⟨Z1328,Z5032,Z1328,Z1328⟩,⟨(R u112 Z2286 112),(R Z5677 u120 120),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3570,(R (R Z7276 u52 52) u116 116),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3862,(R (R Z7680 u52 52) u116 116),(R u65 Z31 65)⟩,⟨(R u71 Z749 71),(R Z4716 u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u102 Z1739 102),(R Z5308 u124 124),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2626,(R Z5830 u124 124),Z2626,Z2626⟩⟩,⟨⟨Z290,Z4089,Z290,Z290⟩,⟨(R Z942 u20 20),Z4840,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u102 Z1902 102),(R (R Z5416 u120 120) u127 127),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u57 Z2939 57),(R Z6841 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z443,Z4337,Z443,Z443⟩,⟨(R u7 Z1149 7),(R Z4951 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2128 121),(R (R Z5596 u96 96) u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3388,(R (R (R Z7135 u28 28) u52 52) u116 116),Z3388,Z3388⟩⟩,⟨⟨Z578,(R Z4554 u106 106),Z578,Z578⟩,⟨Z1372,(R (R Z5054 u120 120) u124 124),Z1372,Z1372⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z5700 u124 124),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3635,Z7398,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3935 u106 106),(R Z7749 u28 28),(R u65 Z64 65)⟩,⟨(R Z805 u96 96),Z4747,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1788,(R (R Z5342 u96 96) u106 106),Z1788,Z1788⟩,⟨(R Z2661 u116 116),(R (R Z5861 u120 120) u127 127),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4118 u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1017 84),Z4871,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1984 7),Z5449,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3021 57),(R (R Z6879 u52 52) u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z469,(R Z4367 u127 127),Z469,Z469⟩,⟨Z1197,(R Z4985 u96 96),Z1197,Z1197⟩,⟨Z2207,(R (R Z5624 u96 96) u127 127),Z2207,Z2207⟩,⟨Z3470,(R Z7192 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z598,(R (R Z4582 u106 106) u124 124),Z598,Z598⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5216,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R u112 Z2434 112),(R Z5763 u106 106),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3696,(R Z7448 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4014,Z7778,(R u71 (R u65 Z126 65) 71)⟩,⟨Z864,Z4787,Z864,Z864⟩,⟨Z1819,(R Z5362 u127 127),Z1819,Z1819⟩,⟨(R (R Z2767 u118 118) u125 125),Z6744,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4263 u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u93 Z1058 93),Z4894,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u71 Z2022 71),Z5477,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3231,Z6968,Z3231,Z3231⟩⟩,⟨⟨Z503,(R Z4450 u96 96),Z503,Z503⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z5013 u106 106),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2240,(R (R Z5648 u96 96) u124 124),Z2240,Z2240⟩,⟨Z3521,(R Z7249 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u46 Z659 46),Z4630,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R (R Z1604 u96 96) u127 127),Z5252,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u57 Z2509 57),(R (R Z5785 u106 106) u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3757,(R (R Z7520 u52 52) u116 116),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3828,Z7623,(R u65 Z19 65)⟩,⟨(R u7 Z716 7),(R Z4691 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1700 65),Z5286,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z5812 u124 124),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4064,(R (R Z7828 u52 52) u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z906 84),(R Z4812 u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1862,(R Z5396 u127 127),Z1862,Z1862⟩,⟨Z2850,Z6801,Z2850,Z2850⟩⟩,⟨⟨(R u1 Z404 1),(R Z4309 u127 127),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1125 u118 118),(R Z4935 u124 124),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u57 Z2091 57),(R Z5504 u124 124),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3353,(R Z7072 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z551,Z4495,Z551,Z551⟩,⟨(R (R Z1339 u94 94) u122 122),Z5042,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u46 Z2297 46),Z5682,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3579,(R (R Z7288 u52 52) u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z35,Z3868,Z7698,Z35⟩,⟨Z770,(R (R Z4729 u124 124) u127 127),Z770,Z770⟩,⟨(R u102 Z1751 102),(R (R Z5312 u124 124) u127 127),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R Z2634 u52 52),(R Z5834 u127 127),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z294,Z4101,Z294,Z294⟩,⟨(R u84 Z950 84),(R Z4847 u124 124),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1914,(R Z5434 u96 96),Z1914,Z1914⟩,⟨(R u57 Z2947 57),(R (R (R Z6846 u28 28) u52 52) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z452,Z4346,Z452,Z452⟩,⟨(R u71 Z1165 71),Z4957,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u46 Z2143 46),(R (R Z5611 u96 96) u106 106),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z3422,(R (R Z7150 u52 52) u116 116),Z3422,Z3422⟩⟩,⟨⟨Z585,(R Z4565 u106 106),Z585,Z585⟩,⟨Z1390,(R Z5195 u96 96),Z1390,Z1390⟩,⟨Z2413,(R Z5704 u127 127),Z2413,Z2413⟩,⟨Z3647,Z7418,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3959,(R (R (R Z7757 u28 28) u52 52) u116 116),(R u65 Z68 65)⟩,⟨(R u1 Z823 1),Z4768,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1796,(R Z5347 u96 96),Z1796,Z1796⟩,⟨Z2665,(R (R Z5866 u120 120) u124 124),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z329 71),Z4206,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z4875 u127 127),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1992 7),(R Z5453 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3031 57),(R (R Z6899 u52 52) u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z480,(R Z4423 u96 96),Z480,Z480⟩,⟨(R Z1205 u20 20),(R (R Z4989 u96 96) u124 124),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2213,(R (R Z5629 u96 96) u120 120),Z2213,Z2213⟩,⟨Z3488,(R (R Z7200 u52 52) u116 116),Z3488,Z3488⟩⟩,⟨⟨Z629,(R (R Z4587 u106 106) u127 127),Z629,Z629⟩,⟨Z1553,(R Z5221 u127 127),Z1553,Z1553⟩,⟨(R u112 Z2485 112),(R (R Z5767 u106 106) u127 127),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3708,(R Z7452 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z163,Z4028,(R (R Z7792 u52 52) u116 116),Z163⟩,⟨Z881,Z4793,Z881,Z881⟩,⟨Z1825,(R Z5377 u106 106),Z1825,Z1825⟩,⟨Z2826,Z6752,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z361 71),(R Z4273 u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u93 Z1067 93),(R Z4898 u120 120),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2036,Z5482,Z2036,Z2036⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6997 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z518,(R (R Z4458 u96 96) u120 120),Z518,Z518⟩,⟨(R u121 Z1276 121),(R (R Z5018 u106 106) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2245,(R Z5663 u106 106),Z2245,Z2245⟩,⟨Z3528,(R Z7253 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u46 Z670 46),(R Z4638 u120 120),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5257 u127 127),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u57 Z2521 57),Z5790,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3778,Z7549,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3835,(R (R Z7630 u52 52) u116 116),(R u65 Z23 65)⟩,⟨(R u7 Z725 7),(R Z4703 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1706,(R Z5290 u124 124),Z1706,Z1706⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z5816 u124 124) u127 127),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4072 u96 96),Z7834,(R Z269 u38 38)⟩,⟨Z910,(R Z4830 u96 96),Z910,Z910⟩,⟨(R Z1868 u116 116),(R Z5407 u127 127),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R (R Z2873 u120 120) u127 127),Z6813,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z422 65),Z4321,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1132 7),Z4940,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2099 57),(R (R Z5508 u124 124) u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3372,(R Z7097 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z561,(R Z4503 u120 120),Z561,Z561⟩,⟨Z1355,(R Z5046 u127 127),Z1355,Z1355⟩,⟨Z2336,(R Z5686 u127 127),Z2336,Z2336⟩,⟨Z3613,(R (R Z7305 u52 52) u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3882,(R (R Z7716 u52 52) u116 116),(R u1 Z39 1)⟩,⟨(R Z780 u48 48),Z4735,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1765,Z5318,Z1765,Z1765⟩,⟨Z2651,Z5853,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z316 7),Z4105,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z998 84),(R Z4862 u106 106),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u102 Z1957 102),(R Z5439 u96 96),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z2957 121),Z6858,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z456,Z4351,Z456,Z456⟩,⟨(R u71 Z1172 71),Z4962,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2151,(R (R (R Z5615 u96 96) u106 106) u124 124),Z2151,Z2151⟩,⟨Z3428,Z7167,Z3428,Z3428⟩⟩,⟨⟨Z589,(R Z4569 u106 106),Z589,Z589⟩,⟨(R u84 Z1422 84),Z5202,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2420,(R Z5753 u106 106),Z2420,Z2420⟩,⟨Z3661,(R (R Z7432 u52 52) u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z87,Z3974,(R (R (R Z7764 u28 28) u52 52) u116 116),Z87⟩,⟨(R u65 Z840 65),(R Z4774 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1805,(R (R Z5351 u96 96) u127 127),Z1805,Z1805⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z5871 u124 124) u127 127),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z333 71),Z4221,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1044 u29 29),(R Z4880 u120 120),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1997 7),(R Z5468 u106 106),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3058 121),Z6920,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4432 u96 96) u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1235,Z4994,Z1235,Z1235⟩,⟨Z2223,(R Z5639 u96 96),Z2223,Z2223⟩,⟨Z3498,Z7220,Z3498,Z3498⟩⟩,⟨⟨(R u93 Z637 93),Z4600,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1562,(R Z5239 u96 96),Z1562,Z1562⟩,⟨(R u112 Z2489 112),(R (R Z5777 u106 106) u124 124),(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3724,Z7471,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4034,Z7800,(R u84 Z183 84)⟩,⟨(R Z885 u20 20),(R Z4797 u124 124),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1833,(R (R Z5381 u106 106) u127 127),Z1833,Z1833⟩,⟨Z2830,Z6756,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z365 71),Z4282,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1079,(R (R Z4903 u124 124) u127 127),Z1079,Z1079⟩,⟨(R (R Z2054 u38 38) u48 48),(R Z5486 u124 124),(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨Z3321,(R (R Z7020 u52 52) u116 116),Z3321,Z3321⟩⟩,⟨⟨Z526,(R (R Z4463 u96 96) u124 124),Z526,Z526⟩,⟨Z1288,Z5023,Z1288,Z1288⟩,⟨Z2252,(R Z5668 u106 106),Z2252,Z2252⟩,⟨Z3545,Z7258,Z3545,Z3545⟩⟩,⟨⟨Z683,(R Z4643 u124 124),Z683,Z683⟩,⟨(R u1 Z1663 1),(R Z5272 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2535 121),(R Z5794 u124 124),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3784,(R (R Z7566 u52 52) u116 116),Z3784,Z3784⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3805,(R Z7592 u28 28),(R u1 Z7 1)⟩,⟨(R (R Z703 u94 94) u110 110),(R Z4648 u127 127),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u1 Z1675 1),Z5277,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2547 121),(R Z5805 u124 124),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z194,Z4055,Z7814,Z194⟩,⟨(R u84 Z894 84),Z4804,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1845,(R Z5388 u124 124),Z1845,Z1845⟩,⟨Z2836,Z6768,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z370 71),Z4298,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4927 u106 106),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u112 Z2061 112),(R Z5497 u124 124),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3333,Z7042,Z3333,Z3333⟩⟩,⟨⟨Z543,Z4477,Z543,Z543⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5028 u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u112 Z2273 112),Z5674,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3564,(R (R Z7270 u52 52) u116 116),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3859,Z7667,(R u65 Z28 65)⟩,⟨(R u71 Z745 71),(R Z4713 u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1728,(R Z5304 u120 120),Z1728,Z1728⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z5827 u127 127),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨Z287,(R Z4082 u106 106),(R (R Z7849 u52 52) u116 116),Z287⟩,⟨Z935,(R (R Z4836 u96 96) u124 124),Z935,Z935⟩,⟨(R Z1894 u38 38),(R Z5413 u124 124),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z6837 u52 52) u116 116),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4330 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1145 7),Z4948,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2123 121),(R Z5593 u96 96),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3384,(R Z7132 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R Z572 u28 28),(R Z4510 u127 127),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R Z1364 u28 28),(R Z5051 u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2347 u125 125),(R Z5697 u127 127),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3619,Z7379,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3895,(R Z7737 u28 28),(R u1 Z45 1)⟩,⟨(R u112 Z797 112),Z4743,(R u112 Z797 112),(R u112 Z797 112)⟩,⟨Z1779,(R Z5325 u124 124),Z1779,Z1779⟩,⟨Z2658,(R Z5858 u124 124),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z321 71),(R Z4114 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1008 84),(R (R Z4867 u106 106) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),Z5445,(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨Z3018,Z6871,Z3018,Z3018⟩⟩,⟨⟨Z462,(R Z4362 u124 124),Z462,Z462⟩,⟨Z1186,(R (R Z4981 u96 96) u106 106),Z1186,Z1186⟩,⟨Z2196,(R Z5621 u96 96),Z2196,Z2196⟩,⟨Z3441,Z7181,Z3441,Z3441⟩⟩,⟨⟨Z594,(R (R Z4578 u106 106) u120 120),Z594,Z594⟩,⟨(R u93 Z1487 93),(R Z5212 u106 106),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u112 Z2429 112),(R (R Z5759 u106 106) u124 124),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3690,(R Z7444 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4002,Z7772,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z854 65),(R Z4783 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1816,Z5359,Z1816,Z1816⟩,⟨Z2761,Z6740,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z338 7),(R Z4246 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1053,(R Z4891 u120 120),Z1053,Z1053⟩,⟨(R u71 Z2018 71),Z5473,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z6957 u52 52) u116 116),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z497,(R Z4440 u96 96),Z497,Z497⟩,⟨(R u57 Z1251 57),(R Z5000 u124 124),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2237,(R (R Z5645 u96 96) u124 124),Z2237,Z2237⟩,⟨Z3506,Z7241,Z3506,Z3506⟩⟩,⟨⟨Z653,(R Z4618 u127 127),Z653,Z653⟩,⟨(R Z1579 u29 29),(R Z5248 u106 106),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u128 (R u112 Z2500 112) 128),(R (R Z5782 u106 106) u127 127),(R u128 (R u112 Z2500 112) 128),(R u128 (R u112 Z2500 112) 128)⟩,⟨Z3753,(R (R Z7484 u52 52) u116 116),Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3824,Z7613,(R u1 Z16 1)⟩,⟨(R u7 Z710 7),(R Z4683 u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1694 65),(R Z5282 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2556,(R Z5809 u124 124),Z2556,Z2556⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4061,Z7820,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z903 84),Z4809,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1853,Z5393,Z1853,Z1853⟩,⟨Z2840,Z6788,Z2840,Z2840⟩⟩,⟨⟨(R u1 Z398 1),(R Z4303 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1108,Z4932,Z1108,Z1108⟩,⟨Z2083,(R Z5501 u124 124),Z2083,Z2083⟩,⟨Z3341,(R (R Z7051 u52 52) u116 116),Z3341,Z3341⟩⟩,⟨⟨Z547,Z4483,Z547,Z547⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z5033 u120 120),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z5678 u124 124),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3572,(R (R Z7281 u52 52) u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3863,(R (R Z7687 u52 52) u116 116),(R u65 Z32 65)⟩,⟨(R u71 Z751 71),(R Z4719 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1741,(R Z5309 u127 127),Z1741,Z1741⟩,⟨Z2629,(R Z5831 u127 127),Z2629,Z2629⟩⟩,⟨⟨(R u102 Z291 102),Z4091,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u84 Z944 84),Z4841,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u102 Z1903 102),(R (R Z5417 u124 124) u127 127),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u57 Z2941 57),(R Z6843 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z444,Z4338,Z444,Z444⟩,⟨(R u71 Z1158 71),(R Z4953 u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2131 u106 106),(R (R Z5597 u96 96) u127 127),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3390,(R Z7136 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z580,(R Z4555 u106 106),Z580,Z580⟩,⟨Z1373,(R (R Z5055 u120 120) u127 127),Z1373,Z1373⟩,⟨(R (R u46 (R Z2370 u38 38) 46) u48 48),(R Z5701 u127 127),(R (R u46 (R Z2370 u38 38) 46) u48 48),(R (R u46 (R Z2370 u38 38) 46) u48 48)⟩,⟨Z3641,(R (R Z7409 u52 52) u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3939,(R Z7750 u28 28),(R u65 Z65 65)⟩,⟨Z811,(R Z4748 u120 120),Z811,Z811⟩,⟨Z1791,(R Z5343 u96 96),Z1791,Z1791⟩,⟨(R Z2662 u116 116),(R (R Z5862 u124 124) u127 127),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4119 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R u84 Z1018 84) u116 116),Z4872,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u7 Z1986 7),Z5450,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3022 57),Z6880,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z472,(R Z4368 u127 127),Z472,Z472⟩,⟨Z1198,(R Z4986 u96 96),Z1198,Z1198⟩,⟨Z2209,(R Z5626 u96 96),Z2209,Z2209⟩,⟨Z3471,Z7193,Z3471,Z3471⟩⟩,⟨⟨Z599,(R (R Z4583 u106 106) u124 124),Z599,Z599⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5217,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2438,(R Z5764 u106 106),Z2438,Z2438⟩,⟨Z3703,(R Z7449 u28 28),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4018,(R (R Z7780 u52 52) u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z869,(R Z4789 u106 106),Z869,Z869⟩,⟨Z1820,(R Z5373 u106 106),Z1820,Z1820⟩,⟨(R (R Z2769 u118 118) u125 125),Z6745,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4264 u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u93 Z1060 93),(R Z4895 u120 120),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u71 Z2023 71),(R Z5478 u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z6969 u52 52) u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z512,(R Z4451 u96 96),Z512,Z512⟩,⟨(R u121 Z1270 121),(R Z5015 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2241,(R (R Z5649 u96 96) u127 127),Z2241,Z2241⟩,⟨Z3522,(R Z7250 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z663,Z4631,Z663,Z663⟩,⟨Z1614,Z5253,Z1614,Z1614⟩,⟨(R u57 Z2512 57),(R (R (R Z5786 u106 106) u120 120) u124 124),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3763,(R Z7527 u28 28),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3829,Z7624,(R u65 Z20 65)⟩,⟨(R u7 Z719 7),Z4695,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1701 65),Z5287,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z5813 u127 127),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4069 u96 96),Z7829,(R u71 (R u65 Z233 65) 71)⟩,⟨Z907,(R Z4826 u96 96),Z907,Z907⟩,⟨(R Z1865 u116 116),Z5404,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2863,(R (R Z6804 u52 52) u116 116),Z2863,Z2863⟩⟩,⟨⟨(R u65 Z415 65),(R Z4311 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z4936 u127 127),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u57 Z2093 57),(R Z5505 u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3355,Z7075,Z3355,Z3355⟩⟩,⟨⟨Z553,Z4498,Z553,Z553⟩,⟨(R (R Z1340 u94 94) u122 122),Z5043,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R u46 Z2300 46),Z5683,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3609,Z7289,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3875,Z7705,(R u1 Z36 1)⟩,⟨Z772,(R (R Z4730 u124 124) u127 127),Z772,Z772⟩,⟨Z1754,(R Z5314 u96 96),Z1754,Z1754⟩,⟨(R Z2635 u52 52),(R (R Z5835 u120 120) u124 124),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 Z309 7),Z4102,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z952 84),(R Z4848 u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1923,(R Z5435 u96 96),Z1923,Z1923⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6847 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z453,Z4347,Z453,Z453⟩,⟨(R u71 Z1167 71),Z4958,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2145,(R (R Z5612 u96 96) u106 106),Z2145,Z2145⟩,⟨Z3424,(R (R Z7156 u52 52) u116 116),Z3424,Z3424⟩⟩,⟨⟨Z586,(R Z4566 u106 106),Z586,Z586⟩,⟨Z1391,Z5196,Z1391,Z1391⟩,⟨Z2415,(R (R Z5705 u120 120) u124 124),Z2415,Z2415⟩,⟨Z3649,Z7419,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3963 u120 120),(R Z7759 u28 28),(R u65 Z69 65)⟩,⟨(R u1 Z825 1),Z4769,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1797,(R Z5348 u96 96),Z1797,Z1797⟩,⟨Z2719,(R (R Z5868 u124 124) u127 127),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z330 71),(R Z4213 u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R u84 Z1022 84) u116 116),Z4877,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1993 7),(R Z5464 u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3032 57),Z6903,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z483,(R (R Z4429 u96 96) u106 106),Z483,Z483⟩,⟨(R u84 Z1209 84),(R (R Z4990 u96 96) u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2217,(R (R Z5630 u96 96) u124 124),Z2217,Z2217⟩,⟨Z3489,Z7208,Z3489,Z3489⟩⟩,⟨⟨(R u93 Z631 93),(R (R Z4588 u106 106) u127 127),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1558,(R Z5235 u96 96),Z1558,Z1558⟩,⟨(R u128 (R u112 Z2486 112) 128),(R Z5774 u106 106),(R u128 (R u112 Z2486 112) 128),(R u128 (R u112 Z2486 112) 128)⟩,⟨Z3713,(R (R Z7459 u52 52) u116 116),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4030,Z7793,(R Z164 u20 20)⟩,⟨Z882,Z4794,Z882,Z882⟩,⟨Z1827,(R Z5378 u106 106),Z1827,Z1827⟩,⟨Z2827,Z6753,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z362 71),(R Z4274 u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1072,(R Z4899 u124 124),Z1072,Z1072⟩,⟨Z2049,Z5483,Z2049,Z2049⟩,⟨Z3317,(R (R (R Z6999 u28 28) u52 52) u116 116),Z3317,Z3317⟩⟩,⟨⟨Z519,(R (R Z4459 u96 96) u120 120),Z519,Z519⟩,⟨(R u121 Z1277 121),(R (R Z5019 u106 106) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2246,(R Z5664 u106 106),Z2246,Z2246⟩,⟨Z3530,(R Z7254 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R Z673 u30 30),(R Z4639 u120 120),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5268 u106 106),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u57 Z2522 57),Z5791,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3780,(R (R Z7550 u52 52) u116 116),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3837,(R (R Z7632 u52 52) u116 116),(R u65 Z24 65)⟩,⟨(R u71 Z733 71),(R Z4706 u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1712,(R Z5291 u127 127),Z1712,Z1712⟩,⟨Z2596,Z5823,Z2596,Z2596⟩⟩,⟨⟨(R Z270 u38 38),Z4074,(R (R Z7835 u52 52) u116 116),(R Z270 u38 38)⟩,⟨Z915,(R Z4832 u96 96),Z915,Z915⟩,⟨(R Z1869 u116 116),Z5408,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R (R Z2875 u120 120) u127 127),Z6815,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z424 65),Z4322,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1135 7),(R Z4942 u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2100 57),(R (R Z5588 u96 96) u106 106),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3373,Z7100,Z3373,Z3373⟩⟩,⟨⟨Z564,(R Z4504 u120 120),Z564,Z564⟩,⟨Z1358,Z5047,Z1358,Z1358⟩,⟨(R (R Z2342 u110 110) u125 125),Z5693,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3614,(R Z7358 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3883,(R (R Z7725 u52 52) u116 116),(R u1 Z40 1)⟩,⟨(R Z782 u48 48),Z4736,(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1767,Z5319,Z1767,Z1767⟩,⟨Z2652,(R Z5854 u120 120),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z317 7),Z4107,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z999 84),(R Z4863 u106 106),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u102 Z1963 102),(R (R Z5440 u96 96) u120 120),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u121 Z2961 121),Z6860,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z457,Z4353,Z457,Z457⟩,⟨(R u71 Z1174 71),(R Z4963 u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u46 Z2154 46),(R (R (R Z5616 u96 96) u106 106) u127 127),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3430,(R (R Z7168 u52 52) u116 116),Z3430,Z3430⟩⟩,⟨⟨Z590,(R Z4570 u106 106),Z590,Z590⟩,⟨Z1423,Z5204,Z1423,Z1423⟩,⟨(R Z2423 u48 48),(R Z5755 u106 106),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3663,(R Z7434 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z88,Z3986,(R Z7765 u28 28),Z88⟩,⟨(R u65 Z843 65),Z4775,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1808,(R Z5353 u106 106),Z1808,Z1808⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R (R Z5872 u120 120) u124 124) u127 127),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z334,Z4223,Z334,Z334⟩,⟨Z1046,(R Z4881 u124 124),Z1046,Z1046⟩,⟨(R u71 Z2007 71),(R Z5469 u106 106),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3059 121),Z6926,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z491 u106 106),(R Z4434 u96 96),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R u57 Z1239 57),Z4996,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2224,(R (R Z5640 u96 96) u120 120),Z2224,Z2224⟩,⟨Z3500,Z7222,Z3500,Z3500⟩⟩,⟨⟨(R u93 Z641 93),Z4602,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1563,(R Z5241 u96 96),Z1563,Z1563⟩,⟨(R u128 (R u112 Z2490 112) 128),(R (R Z5778 u106 106) u127 127),(R u128 (R u112 Z2490 112) 128),(R u128 (R u112 Z2490 112) 128)⟩,⟨Z3735,(R (R Z7472 u52 52) u116 116),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4035,(R (R Z7801 u52 52) u116 116),(R u84 Z184 84)⟩,⟨(R Z886 u20 20),(R Z4798 u127 127),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1836,Z5384,Z1836,Z1836⟩,⟨Z2831,Z6757,Z2831,Z2831⟩⟩,⟨⟨(R u71 Z366 71),Z4283,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1082,Z4921,Z1082,Z1082⟩,⟨(R Z2055 u48 48),(R Z5487 u127 127),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z3323,(R (R Z7029 u52 52) u116 116),Z3323,Z3323⟩⟩,⟨⟨Z529,(R (R Z4466 u96 96) u127 127),Z529,Z529⟩,⟨Z1296,Z5024,Z1296,Z1296⟩,⟨Z2256,(R (R Z5669 u106 106) u120 120),Z2256,Z2256⟩,⟨Z3546,Z7261,Z3546,Z3546⟩⟩,⟨⟨Z689,(R Z4644 u124 124),Z689,Z689⟩,⟨(R u1 Z1666 1),(R Z5273 u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2538 121),(R Z5795 u127 127),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3787,(R (R Z7576 u52 52) u116 116),Z3787,Z3787⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36037 ok36037)
