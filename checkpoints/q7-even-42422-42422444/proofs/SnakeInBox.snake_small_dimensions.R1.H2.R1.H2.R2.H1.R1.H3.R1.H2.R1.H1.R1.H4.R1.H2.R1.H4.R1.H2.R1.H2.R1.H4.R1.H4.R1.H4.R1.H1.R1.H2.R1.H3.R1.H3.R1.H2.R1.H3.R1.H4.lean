import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s34362 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7895909108658213191704) (lf 90117) (lf 90117)) (node (lf 15369347205) (lf 8043699245025388494892) (lf 15369347205) (lf 15369347205)) (node (lf 114912724082829) (lf 9371981942711529554020) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175194343) (lf 972862188887408666) (lf 16175194343) (lf 16175194343))) (node (node (lf 139275) (lf 8855392002071987912728) (lf 139275) (lf 139275)) (node (lf 4228243499) (lf 9371864822732938641460) (lf 4228243499) (lf 4228243499)) (node (lf 52232775721031) (lf 1103500668712976446) (lf 52232775721031) (lf 52232775721031)) (node (lf 1693419988264484952) (lf 999903577860980798) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 10256777044238889312262) (lf 8855355975473992138780) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 434201) (lf 8855446061760190873654) (lf 434201) (lf 434201)) (node (lf 15101305051) (lf 7674728314962298044424) (lf 15101305051) (lf 15101305051)) (lf 3162407)) (node (node (lf 18143888187405) (lf 8265060171711282511912) (lf 18143888187405) (lf 18143888187405)) (node (lf 11953940561512599404548) (lf 8043744303011894837332) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1859747) (lf 720657311219318804) (lf 1859747) (lf 1859747)) (lf 3539297))) (node (node (node (lf 1597603) (lf 8855193843688383250456) (lf 1597603) (lf 1597603)) (node (lf 127004935774371) (lf 8486466138791496826924) (lf 127004935774371) (lf 127004935774371)) (node (lf 6375989323) (lf 1103503963624030216) (lf 6375989323) (lf 6375989323)) (node (lf 132507191877809) (lf 7305766425083811184672) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1812111379) (lf 1008889887468552216) (lf 1812111379) (lf 1812111379)) (node (lf 1466419) (lf 8265123228703135580212) (lf 1466419) (lf 1466419)) (node (lf 135804116066455) (lf 134704670769240) (lf 135804116066455) (lf 135804116066455)) (lf 141304358887647)) (node (node (lf 18143619768329) (lf 1035913684256079900) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015911276699) (lf 918836586618650682) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825364451415) (lf 7453151215494289850380) (lf 69825364451415) (lf 69825364451415)) (lf 3391803)) (node (node (lf 8117414157133615890572) (lf 8486466136592473571368) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 125908377182341) (lf 9371972926716181774420) (lf 125908377182341) (lf 125908377182341)) (node (lf 108203214782563847118569510) (lf 7010456384819777716246) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3375481))) (node (node (node (lf 1613957) (lf 6715425574329711493144) (lf 1613957) (lf 1613957)) (node (lf 7046832169) (lf 8855473077860397006892) (lf 7046832169) (lf 7046832169)) (node (lf 6107603027) (lf 1103512759985618956) (lf 6107603027) (lf 6107603027)) (node (lf 2007219) (lf 7305766428382346068006) (lf 2007219) (lf 2007219))) (node (node (lf 46731190542357) (lf 8264898035527627112476) (lf 46731190542357) (lf 46731190542357)) (node (lf 3557187605) (lf 1035926878395613236) (lf 3557187605) (lf 3557187605)) (node (lf 66526426865689) (lf 5903624711100845686792) (lf 66526426865689) (lf 66526426865689)) (lf 3318163)) (node (node (lf 119307280507029) (lf 6715425583125804515368) (lf 119307280507029) (lf 119307280507029)) (node (lf 4228341815) (lf 9371954898024021098554) (lf 4228341815) (lf 4228341815)) (node (lf 53332690018385) (lf 7969687071156861091852) (lf 53332690018385) (lf 53332690018385)) (lf 3260743)) (node (node (lf 6509830169) (lf 9371972902526925963304) (lf 6509830169) (lf 6509830169)) (node (lf 13356277897) (lf 8855464093750886432854) (lf 13356277897) (lf 13356277897)) (node (lf 66527500755045) (lf 8191147084731138834454) (lf 66527500755045) (lf 66527500755045)) (lf 3539327))) (node (node (node (lf 221195) (lf 8486322012608304431128) (lf 221195) (lf 221195)) (node (lf 102266125508770) (lf 9371765743541136310324) (lf 102266125508770) (lf 102266125508770)) (node (lf 1531272257522516036) (lf 1103500666699710496) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 8523800679) (lf 7969849220534656024624) (lf 8523800679) (lf 8523800679))) (node (node (lf 117110136316053) (lf 8043591149838238384156) (lf 117110136316053) (lf 117110136316053)) (node (lf 135801968320663) (lf 7896161326730020814902) (lf 135801968320663) (lf 135801968320663)) (node (lf 1558297154224275530) (lf 7969714090555602108424) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3178773)) (node (node (lf 10404368996933625331722) (lf 8043600163634562908200) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 5033730115) (lf 9371909871923351961676) (lf 5033730115) (lf 5033730115)) (node (lf 9445746397716005191840) (lf 7969903243938975268876) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3424599)) (node (node (lf 12013887651) (lf 810742498980167724) (lf 12013887651) (lf 12013887651)) (node (lf 12175202411205714526218) (lf 1035947769116541018) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 15973761226) (lf 8781623039076013375510) (lf 15973761226) (lf 15973761226)) (lf 1035945568885194763)))) (node (node (node (node (lf 155659) (lf 8855139800492854706200) (lf 155659) (lf 155659)) (node (lf 1026915284316078212) (lf 8855355984270085161004) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 121510062301381) (lf 1080990362460094566) (lf 121510062301381) (lf 121510062301381)) (node (lf 139654084813030) (lf 7969741125347505913888) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 9961593105863934033926) (lf 8412679151501408124952) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 7449600047) (lf 8412670159695316156468) (lf 7449600047) (lf 7449600047)) (node (lf 65426780905495) (lf 1103503967650562116) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007261) (lf 972891875701358672) (lf 2007261) (lf 2007261))) (node (node (lf 118207768879251) (lf 8412670146501176623132) (lf 118207768879251) (lf 118207768879251)) (node (lf 335897) (lf 8855464076158700388406) (lf 335897) (lf 335897)) (node (lf 15101305045) (lf 8191327221019652587528) (lf 15101305045) (lf 15101305045)) (lf 3326247)) (node (node (lf 1279038238836817932) (lf 918826691014000680) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 117111747289283) (lf 8855401042256591503444) (lf 117111747289283) (lf 117111747289283)) (node (lf 7047258181) (lf 7969786154746709934100) (lf 7047258181) (lf 7047258181)) (lf 3178857))) (node (node (node (lf 4630585349) (lf 6715389545532692463640) (lf 4630585349) (lf 4630585349)) (node (lf 126455112851618) (lf 8855419034664868462636) (lf 126455112851618) (lf 126455112851618)) (node (lf 1712209) (lf 1103466580496564236) (lf 1712209) (lf 1712209)) (node (lf 132507124760752) (lf 855771897110446112) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 10403094675) (lf 1026904285978066968) (lf 10403094675) (lf 10403094675)) (node (lf 3959840803) (lf 981883682867068980) (lf 3959840803) (lf 3959840803)) (node (lf 9076770979996205891734) (lf 5460866824533992112136) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 140203773386943)) (node (node (lf 48929945346057) (lf 6641602578033813061672) (lf 48929945346057) (lf 48929945346057)) (node (lf 855787295844221082) (lf 8486457139288823463994) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123710025195735) (lf 666609717644263436) (lf 123710025195735) (lf 123710025195735)) (lf 3350935)) (node (node (lf 1826977) (lf 8412697174696010661928) (lf 1826977) (lf 1826977)) (node (lf 12027664488512300269574) (lf 9372026969911710318676) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 127008828350631) (lf 7231844335302459260950) (lf 127008828350631) (lf 127008828350631)) (lf 3473785))) (node (node (node (lf 581639) (lf 7896017195049270280216) (lf 581639) (lf 581639)) (node (lf 11342766217) (lf 9372026947921477763116) (lf 11342766217) (lf 11342766217)) (node (lf 14698586323) (lf 1103486372377247766) (lf 14698586323) (lf 14698586323)) (node (lf 1859795) (lf 855775195645329446) (lf 1859795) (lf 1859795))) (node (node (lf 83417800140907063963435012) (lf 756690507358601244) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12685058197) (lf 7527109351664846848054) (lf 12685058197) (lf 12685058197)) (node (lf 14564384981) (lf 7969660047360073564168) (lf 14564384981) (lf 14564384981)) (lf 3211529)) (node (node (lf 88520954912905) (lf 7896017203845363302440) (lf 88520954912905) (lf 88520954912905)) (node (lf 12819325111) (lf 9371972912422530613306) (lf 12819325111) (lf 12819325111)) (node (lf 1585320401457315920) (lf 7305631306099873546252) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3244363)) (node (node (lf 15100813465) (lf 1080956277599633448) (lf 15100813465) (lf 15100813465)) (node (lf 14564335813) (lf 9371981935014948159574) (lf 14564335813) (lf 14564335813)) (node (lf 66527500754985) (lf 8191210135125922136086) (lf 66527500754985) (lf 66527500754985)) (lf 1035920280117379083))) (node (node (node (lf 42334217805837) (lf 7822257240352062128152) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879686315) (lf 8264979113515059462196) (lf 11879686315) (lf 11879686315)) (node (lf 121510599237843) (lf 1103500667102363686) (lf 121510599237843) (lf 121510599237843)) (node (lf 7986798647) (lf 972874283515314224) (lf 7986798647) (lf 7986798647))) (node (node (lf 117110136283269) (lf 8855247889082935050268) (lf 117110136283269) (lf 117110136283269)) (node (lf 1107986125593821334) (lf 954863184614424630) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12765570287405265141786) (lf 7010510420318724866056) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3227927)) (node (node (lf 102814874558611) (lf 8855256902879259574312) (lf 102814874558611) (lf 102814874558611)) (node (lf 13356277955) (lf 8412724216084984234060) (lf 13356277955) (lf 13356277955)) (node (lf 1859683) (lf 5903633724897170210836) (lf 1859683) (lf 1859683)) (lf 3391835)) (node (node (lf 15369314467) (lf 7822239236948668891180) (lf 15369314467) (lf 15369314467)) (node (lf 14698520779) (lf 1144034160576233562) (lf 14698520779) (lf 14698520779)) (node (lf 130857051963562) (lf 7231844337501482516506) (lf 130857051963562) (lf 130857051963562)) (lf 125352379449351)))) (node (node (node (node (lf 548883) (lf 6641584554839210524696) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 8265096202707324796972) (lf 1368103) (lf 1368103)) (node (lf 990906280989769868) (lf 1103464381204840456) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 62129856913489) (lf 7010555469509138186272) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2214731785) (lf 9371909843336049639448) (lf 2214731785) (lf 2214731785)) (node (lf 7583703085) (lf 9371900851529957670964) (lf 7583703085) (lf 7583703085)) (node (lf 119311441748167) (lf 1103503967784779846) (lf 119311441748167) (lf 119311441748167)) (lf 2089087)) (node (node (lf 12282159251) (lf 8412697168098940895260) (lf 12282159251) (lf 12282159251)) (node (lf 34638576050203) (lf 9371981917422762115126) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832803997) (lf 5682263784414951669772) (lf 14832803997) (lf 14832803997)) (lf 3178801)) (node (node (lf 121506572230805) (lf 8412670153098246389800) (lf 121506572230805) (lf 121506572230805)) (node (lf 15369609413) (lf 981901275053113428) (lf 15369609413) (lf 15369609413)) (node (lf 1892455) (lf 855765300040679444) (lf 1892455) (lf 1892455)) (lf 3309935))) (node (node (node (lf 10000343173) (lf 7895981166252251250712) (lf 10000343173) (lf 10000343173)) (node (lf 1384489) (lf 8486511174787770613804) (lf 1384489) (lf 1384489)) (node (lf 12396716473473078771728) (lf 1103478675124649996) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 974931) (lf 999887085186564128) (lf 974931) (lf 974931))) (node (node (lf 12013723795) (lf 9371981900930087698456) (lf 12013723795) (lf 12013723795)) (node (lf 12148170899) (lf 8855446060660679245876) (lf 12148170899) (lf 12148170899)) (node (lf 53332287348821) (lf 6493884492663606050824) (lf 53332287348821) (lf 53332287348821)) (lf 1153061708313116862)) (node (node (lf 1677893641) (lf 7822194198753371848744) (lf 1677893641) (lf 1677893641)) (node (lf 12685107381) (lf 8043744288718243676218) (lf 12685107381) (lf 12685107381)) (node (lf 15101321431) (lf 7305586270103599759372) (lf 15101321431) (lf 15101321431)) (lf 3522881)) (node (node (lf 1564823) (lf 9371927866530652176424) (lf 1564823) (lf 1564823)) (node (lf 98531217821735768159698950) (lf 8855419057754612645974) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805189808295) (lf 8191075027137100775446) (lf 135805189808295) (lf 135805189808295)) (lf 3219847))) (node (node (node (lf 9740061023700435124228) (lf 8486313005409049673752) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1400875) (lf 7822239241346715402292) (lf 1400875) (lf 1400875)) (node (lf 14430134467) (lf 1103503964563554326) (lf 14430134467) (lf 14430134467)) (node (lf 2007269) (lf 972868785957175334) (lf 2007269) (lf 2007269))) (node (node (lf 99516339626131) (lf 8412490002516081475612) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228309031) (lf 8486340043499488362550) (lf 4228309031) (lf 4228309031)) (node (lf 14564384921) (lf 7969669054559328321544) (lf 14564384921) (lf 14564384921)) (lf 3326217)) (node (node (lf 720660063086346376) (lf 8486313014205142695976) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 139650796044470) (lf 1144016568390189114) (lf 139650796044470) (lf 139650796044470)) (node (lf 141302345490649) (lf 747674510937079820) (lf 141302345490649) (lf 141302345490649)) (lf 3244369)) (node (node (lf 2886000675) (lf 6862999537914772619308) (lf 2886000675) (lf 2886000675)) (node (lf 118761216065732) (lf 8412724223781565628506) (lf 118761216065732) (lf 118761216065732)) (node (lf 66528037642281) (lf 7453376400973216923670) (lf 66528037642281) (lf 66528037642281)) (lf 819754091852234763))) (node (node (node (lf 112710479093893) (lf 8043699234030272217112) (lf 112710479093893) (lf 112710479093893)) (node (lf 12685025453) (lf 9371783757939645825076) (lf 12685025453) (lf 12685025453)) (node (lf 119311307415701) (lf 1103492971191943216) (lf 119311307415701) (lf 119311307415701)) (node (lf 17114783927) (lf 882809987549134910) (lf 17114783927) (lf 17114783927))) (node (node (lf 7822230218758660702340) (lf 8412535038512355262492) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3691421737) (lf 8486466144289054965814) (lf 3691421737) (lf 3691421737)) (node (lf 122610245066955) (lf 8781397851398063046664) (lf 122610245066955) (lf 122610245066955)) (lf 3195163)) (node (node (lf 14698111123) (lf 8264979106917989695528) (lf 14698111123) (lf 14698111123)) (node (lf 13624729795) (lf 8855464088253328293964) (lf 13624729795) (lf 13624729795)) (node (lf 15504023779) (lf 7010456383720266088468) (lf 15504023779) (lf 15504023779)) (lf 3277151)) (node (node (lf 12148121769) (lf 8855256905078282829868) (lf 12148121769) (lf 12148121769)) (node (lf 44535388921925) (lf 9371972933313251541088) (lf 44535388921925) (lf 44535388921925)) (node (lf 827469) (lf 747682207518474266) (lf 827469) (lf 827469)) (lf 1144040757645852683)))) (node (node (node (node (lf 1335429) (lf 7895963151853741735960) (lf 1335429) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 954857687056285740) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436465223) (lf 1103489669972656136) (lf 5436465223) (lf 5436465223)) (node (lf 7584161841) (lf 8191147090228696973344) (lf 7584161841) (lf 7584161841))) (node (node (lf 5436088337) (lf 9371927857734559154200) (lf 5436088337) (lf 5436088337)) (node (lf 11879678120) (lf 8486466143189543338036) (lf 11879678120) (lf 11879678120)) (node (lf 135804250415303) (lf 1103503968455868496) (lf 135804250415303) (lf 135804250415303)) (lf 1720444884563640382)) (node (node (lf 963870386017198226) (lf 8486529180390187106332) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1414162721943142426) (lf 8043699252721969889338) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332690034775) (lf 6493920523659648335884) (lf 53332690034775) (lf 53332690034775)) (lf 3391797)) (node (node (lf 8117288054694580748428) (lf 9371900844932887904296) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15369543813) (lf 1008922872817385556) (lf 15369543813) (lf 15369543813)) (node (lf 57731273252903) (lf 972858890352525332) (lf 57731273252903) (lf 57731273252903)) (lf 3424627))) (node (node (node (lf 1155205) (lf 8486276976612030644248) (lf 1155205) (lf 1155205)) (node (lf 2751782921) (lf 8486529189186280128556) (lf 2751782921) (lf 2751782921)) (node (lf 16175079633) (lf 1103496267310956556) (lf 16175079633) (lf 16175079633)) (node (lf 1666396739890462770) (lf 7010555472807673069606) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 7748434236364146507923) (lf 6641584557038233780252) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824099) (lf 8855464075059188760628) (lf 12550824099) (lf 12550824099)) (node (lf 53332287348761) (lf 7969624018563054534664) (lf 53332287348761) (lf 53332287348761)) (lf 17248952545)) (node (node (lf 5972959257) (lf 8412490009113151242280) (lf 5972959257) (lf 5972959257)) (node (lf 12685058205) (lf 8412697184591615311930) (lf 12685058205) (lf 12685058205)) (node (lf 17114587355) (lf 6125012663782550487052) (lf 17114587355) (lf 17114587355)) (lf 3227973)) (node (node (lf 1318945) (lf 1008898683561574440) (lf 1318945) (lf 1318945)) (node (lf 127008023044291) (lf 8486511197877514797142) (lf 127008023044291) (lf 127008023044291)) (node (lf 1108012517094375590) (lf 747680008495218710) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3408255))) (node (node (node (lf 11342520453) (lf 6863008534118911098904) (lf 11342520453) (lf 11342520453)) (node (lf 102815948431523) (lf 8412535051706494795828) (lf 102815948431523) (lf 102815948431523)) (node (lf 8043744303020015894674) (lf 1103486373048336416) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8523817079) (lf 7969876238833885413418) (lf 8523817079) (lf 8523817079))) (node (node (lf 99516339658901) (lf 6715425576528734748700) (lf 99516339658901) (lf 99516339658901)) (node (lf 105015642841255) (lf 8412634131997808754742) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101272217) (lf 7969687068957837836296) (lf 15101272217) (lf 15101272217)) (lf 3244303)) (node (node (lf 972865490711134344) (lf 6863008542915004121128) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 401441) (lf 8265105227498765598796) (lf 401441) (lf 401441)) (node (lf 141302345441441) (lf 7969849200743446724620) (lf 141302345441441) (lf 141302345441441)) (lf 3424597)) (node (node (lf 1859747) (lf 8264952087519248678956) (lf 1859747) (lf 1859747)) (node (lf 118761216065672) (lf 8486529214475047567450) (lf 118761216065672) (lf 118761216065672)) (node (lf 16040878283) (lf 7674755344256643710998) (lf 16040878283) (lf 16040878283)) (lf 100063611633675))) (node (node (node (lf 112160656171140) (lf 8043735262827291246616) (lf 112160656171140) (lf 112160656171140)) (node (lf 3288719403) (lf 8412634130898297126964) (lf 3288719403) (lf 3288719403)) (node (lf 9002984002601856041108) (lf 1103512762401538096) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1144050110474928310) (lf 7969930293024530235454) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 47832447000599) (lf 7822257242551085383708) (lf 47832447000599) (lf 47832447000599)) (node (lf 991287) (lf 8412697182392592056374) (lf 991287) (lf 991287)) (node (lf 999920078253867162) (lf 7231979435594699227144) (lf 999920078253867162) (lf 999920078253867162)) (lf 3440925)) (node (node (lf 1286173) (lf 837761897721184296) (lf 1286173) (lf 1286173)) (node (lf 15235375299) (lf 1035940072535146572) (lf 15235375299) (lf 15235375299)) (node (lf 1892579) (lf 6493974571253223391252) (lf 1892579) (lf 1892579)) (lf 3408225)) (node (node (lf 15369412777) (lf 8855274919476792344620) (lf 15369412777) (lf 15369412777)) (node (lf 5436448837) (lf 9372026976508780085344) (lf 5436448837) (lf 5436448837)) (node (lf 69826572574823) (lf 8191210137324945391642) (lf 69826572574823) (lf 69826572574823)) (lf 6715317487938654404632))))) (node (node (node (node (node (lf 155653) (lf 8264843990133075312664) (lf 155653) (lf 155653)) (node (lf 15369412741) (lf 8265060173910305767468) (lf 15369412741) (lf 15369412741)) (node (lf 121509793849541) (lf 1080989262948466788) (lf 121509793849541) (lf 121509793849541)) (node (lf 17114734831) (lf 8781623041275036631066) (lf 17114734831) (lf 17114734831))) (node (node (lf 647185) (lf 954846691940007960) (lf 647185) (lf 647185)) (node (lf 7449468971) (lf 7896161325630509187124) (lf 7449468971) (lf 7449468971)) (node (lf 52232775720983) (lf 1103503967247908926) (lf 52232775720983) (lf 52232775720983)) (node (lf 2105589) (lf 7969903274725300846660) (lf 2105589) (lf 2105589))) (node (node (lf 10256777044238822162438) (lf 918820093944234012) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 991285) (lf 1008906380142968886) (lf 991285) (lf 991285)) (node (lf 14832853205) (lf 891787499989942280) (lf 14832853205) (lf 14832853205)) (lf 3227943)) (node (node (lf 10477894764999764770828) (lf 8412634124301227360296) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 13758931139) (lf 8265105231896812109908) (lf 13758931139) (lf 13758931139)) (node (lf 1876069) (lf 6494001592850987663380) (lf 1876069) (lf 1876069)) (lf 3391845))) (node (node (node (lf 106663500726404) (lf 756688308335345688) (lf 106663500726404) (lf 106663500726404)) (node (lf 127005875314855) (lf 963864886311043116) (lf 127005875314855) (lf 127005875314855)) (node (lf 6375989319) (lf 134699302060040) (lf 6375989319) (lf 6375989319)) (node (lf 141303419117745) (lf 7674701306558673305632) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1812127763) (lf 9371954879332323426328) (lf 1812127763) (lf 1812127763)) (node (lf 3691421747) (lf 8412697181293080428596) (lf 3691421747) (lf 3691421747)) (node (lf 9076798002144061571270) (lf 1103512765085892696) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 141304358887615)) (node (node (lf 2214797335) (lf 9371981903129110954012) (lf 2214797335) (lf 2214797335)) (node (lf 105015911211163) (lf 7896161328929044070458) (lf 105015911211163) (lf 105015911211163)) (node (lf 12913153249393756520526) (lf 7674512144379207122956) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3440955)) (node (node (lf 1319067) (lf 8855401018067335692328) (lf 1319067) (lf 1319067)) (node (lf 8412670172895966150788) (lf 1035944470581657684) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108203214782563297027211302) (lf 7969687076654419230742) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3408249))) (node (node (node (lf 73735) (lf 6862999526919656341528) (lf 73735) (lf 73735)) (node (lf 57727649128457) (lf 1035922480349102124) (lf 57727649128457) (lf 57727649128457)) (node (lf 6107619411) (lf 1103489670777962516) (lf 6107619411) (lf 6107619411)) (node (lf 2023651) (lf 7674701309857208188966) (lf 2023651) (lf 2023651))) (node (node (lf 46732801155093) (lf 8412471988117571960860) (lf 46732801155093) (lf 46732801155093)) (node (lf 169328347856916) (lf 9371981916323250487348) (lf 169328347856916) (lf 169328347856916)) (node (lf 66526963769369) (lf 6124985639985762959368) (lf 66526963769369) (lf 66526963769369)) (lf 3350935)) (node (node (lf 88520954929289) (lf 6862999535715749363752) (lf 88520954929289) (lf 88520954929289)) (node (lf 8523341883) (lf 8486529196882861523002) (lf 8523341883) (lf 8523341883)) (node (lf 53332690018337) (lf 6125039685380314759180) (lf 53332690018337) (lf 53332690018337)) (lf 3293511)) (node (node (lf 6509830161) (lf 8855473075661373751336) (lf 6509830161) (lf 6509830161)) (node (lf 14564335815) (lf 1026938370838528086) (lf 14564335815) (lf 14564335815)) (node (lf 57731273498665) (lf 7305766419586253045782) (lf 57731273498665) (lf 57731273498665)) (lf 1035911484024225803))) (node (node (node (lf 352267) (lf 8855256894083166552088) (lf 352267) (lf 352267)) (node (lf 1417261) (lf 7527109350565335220276) (lf 1417261) (lf 1417261)) (node (lf 1531272257522515988) (lf 1103503965234642976) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 8523800663) (lf 8191210149419573297200) (lf 8523800663) (lf 8523800663))) (node (node (lf 99516339626117) (lf 8264952078723155656732) (lf 99516339626117) (lf 99516339626117)) (node (lf 855784546461073558) (lf 8265096208204882935862) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1558297154224275482) (lf 8191075019440519381000) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3195157)) (node (node (lf 10404369013426299748362) (lf 8264961092519480180776) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 5033746499) (lf 8855419052257054507084) (lf 5033746499) (lf 5033746499)) (node (lf 9445746397716005126304) (lf 8191327223218675843084) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3490135)) (node (node (lf 15235113123) (lf 9371756731943835041836) (lf 15235113123) (lf 15235113123)) (node (lf 12175256455500754599946) (lf 9371981937213971415130) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15973761194) (lf 6125039693076896153626) (lf 15973761194) (lf 15973761194)) (lf 1035947767908483083)))) (node (node (node (node (lf 286731) (lf 702645112806801432) (lf 286731) (lf 286731)) (node (lf 1026919682362589316) (lf 918828890037256236) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 114912724033677) (lf 1144040757646000230) (lf 114912724033677) (lf 114912724033677)) (node (lf 1974385) (lf 747685506053357600) (lf 1974385) (lf 1974385))) (node (node (lf 1140957193) (lf 8486466127796380549144) (lf 1140957193) (lf 1140957193)) (node (lf 1450033) (lf 8486457135990288580660) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151174) (lf 134703328591940) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007229) (lf 8781623070961850581072) (lf 2007229) (lf 2007229))) (node (node (lf 12282175639) (lf 954848890963263516) (lf 12282175639) (lf 12282175639)) (node (lf 991273) (lf 1026920778652483638) (lf 991273) (lf 991273)) (node (lf 15101305037) (lf 972852293282758664) (lf 15101305037) (lf 15101305037)) (lf 3162411)) (node (node (lf 1279039888305586188) (lf 9371864816135868874792) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 125907840311491) (lf 963886876543598676) (lf 125907840311491) (lf 125907840311491)) (node (lf 1603338648727339076) (lf 792714905257377812) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3309929))) (node (node (node (lf 4630618117) (lf 6862963498122637312024) (lf 4630618117) (lf 4630618117)) (node (lf 1035927981128999074) (lf 981879284820557868) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 62128917192781) (lf 1103469879031496716) (lf 62128917192781) (lf 62128917192781)) (node (lf 1153054011731607728) (lf 8781587015776552484896) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 12013707411) (lf 9371972893730832941080) (lf 12013707411) (lf 12013707411)) (node (lf 12282405043) (lf 9371927873127721943092) (lf 12282405043) (lf 12282405043)) (node (lf 9076798002144061472918) (lf 5682227753418909384712) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1153061708850118878)) (node (node (lf 5972893719) (lf 6715389554328785485864) (lf 5972893719) (lf 5972893719)) (node (lf 855787295844155546) (lf 8855392020763685584954) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 140202833862875) (lf 8781316788803793485836) (lf 140202833862875) (lf 140202833862875)) (lf 3408193)) (node (node (lf 1269911) (lf 8486484150990983086120) (lf 1269911) (lf 1269911)) (node (lf 12027736546106338197510) (lf 1144030862041350228) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 135805726941383) (lf 7305631311597431685142) (lf 135805726941383) (lf 135805726941383)) (lf 3506553))) (node (node (node (lf 1122313) (lf 8043591147639215128600) (lf 1122313) (lf 1122313)) (node (lf 97318121824393) (lf 1144008871808794668) (lf 97318121824393) (lf 97318121824393)) (node (lf 14295916739) (lf 1103489670912180246) (lf 14295916739) (lf 14295916739)) (node (lf 1859763) (lf 882796793409601574) (lf 1859763) (lf 1859763))) (node (node (lf 86321931657363) (lf 6641602571436743295004) (lf 86321931657363) (lf 86321931657363)) (node (lf 1098981675319574676) (lf 7822257256844736544822) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 119311441764505) (lf 666607518621007880) (lf 119311441764505) (lf 119311441764505)) (lf 3227913)) (node (node (lf 119307817394325) (lf 8043591156435308150824) (lf 119307817394325) (lf 119307817394325)) (node (lf 140200551866551) (lf 1035930176930496570) (lf 140200551866551) (lf 140200551866551)) (node (lf 1585320401457315872) (lf 7969714092754625363980) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3457357)) (node (node (lf 123705863938201) (lf 9372026945722454507560) (lf 123705863938201) (lf 123705863938201)) (node (lf 14027366537) (lf 1080981566367072342) (lf 14027366537) (lf 14027366537)) (node (lf 66528037642341) (lf 855766399552307222) (lf 66528037642341) (lf 66528037642341)) (lf 92367030124555))) (node (node (node (lf 80999653353768227677749252) (lf 8412553050711841521688) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12684992683) (lf 8412553066105004310580) (lf 12684992683) (lf 12684992683)) (node (lf 119311307530389) (lf 1103496269324222506) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986667575) (lf 8781623053369664536624) (lf 7986667575) (lf 7986667575))) (node (node (lf 6641530511650192507012) (lf 810733702887145500) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1107989974220062870) (lf 9371900852629469298742) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 122610379350219) (lf 7305658325498614562824) (lf 122610379350219) (lf 122610379350219)) (lf 3277079)) (node (node (lf 120407060603027) (lf 819747499211669544) (lf 120407060603027) (lf 120407060603027)) (node (lf 13624713411) (lf 1008918474770874444) (lf 13624713411) (lf 13624713411)) (node (lf 6913040483) (lf 7010438369321756573716) (lf 6913040483) (lf 6913040483)) (lf 3440987)) (node (node (lf 12148121763) (lf 8043600165833586163756) (lf 12148121763) (lf 12148121763)) (node (lf 14698504387) (lf 8486529217773582450784) (lf 14698504387) (lf 14698504387)) (node (lf 925797) (lf 7305631313796454940698) (lf 925797) (lf 925797)) (lf 125352379449355)))) (node (node (node (node (lf 548899) (lf 6715371531134182948888) (lf 548899) (lf 548899)) (node (lf 56628003282983) (lf 8412670155297269645356) (lf 56628003282983) (lf 56628003282983)) (node (lf 990904631520952460) (lf 1103469878763061256) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129856913457) (lf 7305703374689027883040) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3288473609) (lf 8265123213309972791320) (lf 3288473609) (lf 3288473609)) (node (lf 7583703081) (lf 8043744285419708792884) (lf 7583703081) (lf 7583703081)) (node (lf 122610110881991) (lf 134703462809670) (lf 122610110881991) (lf 122610110881991)) (lf 69826975227999)) (node (node (lf 14429642899) (lf 8412724189696705167388) (lf 14429642899) (lf 14429642899)) (node (lf 1414164371814629418) (lf 1080963974181027894) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14832738461) (lf 5903624713299868942348) (lf 14832738461) (lf 14832738461)) (lf 3211569)) (node (node (lf 121506840682645) (lf 8486457129393218813992) (lf 121506840682645) (lf 121506840682645)) (node (lf 13758931077) (lf 8412724220483030745172) (lf 13758931077) (lf 13758931077)) (node (lf 57731273482311) (lf 7674755343157132083220) (lf 57731273482311) (lf 57731273482311)) (lf 3482023))) (node (node (node (lf 1122437) (lf 8043555118842196099096) (lf 1122437) (lf 1122437)) (node (lf 3288670247) (lf 8855446056262632734764) (lf 3288670247) (lf 3288670247)) (node (lf 15101206733) (lf 1103486371706159116) (lf 15101206733) (lf 15101206733)) (node (lf 974899) (lf 1071944679627227168) (lf 974899) (lf 974899))) (node (node (lf 14161207443) (lf 1080947481506611224) (lf 14161207443) (lf 14161207443)) (node (lf 12550856883) (lf 1008905280631341108) (lf 12550856883) (lf 12550856883)) (node (lf 66526426882133) (lf 7231754255613330292744) (lf 66526426882133) (lf 66526426882133)) (lf 1148553160883421374)) (node (node (lf 5972893717) (lf 7895981175048344272936) (lf 5972893717) (lf 5972893717)) (node (lf 12685107373) (lf 8265105217603160948794) (lf 12685107373) (lf 12685107373)) (node (lf 17114603743) (lf 7453160222693544607756) (lf 17114603743) (lf 17114603743)) (lf 3547567)) (node (node (lf 1826967) (lf 8412724196293774934056) (lf 1826967) (lf 1826967)) (node (lf 14430036163) (lf 981902374564741206) (lf 14430036163) (lf 14430036163)) (node (lf 1108016365720846534) (lf 720658410730946582) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3416479))) (node (node (node (lf 9740061028098481635332) (lf 8855247886883911794712) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 90067113590792198824411146) (lf 7896026217641687826484) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14430134419) (lf 134700241584150) (lf 14430134419) (lf 14430134419)) (node (lf 2007253) (lf 999890383721447462) (lf 2007253) (lf 2007253))) (node (node (lf 117108525670547) (lf 8486276978811053899804) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228309015) (lf 837769594302578742) (lf 4228309015) (lf 4228309015)) (node (lf 15101272277) (lf 8191029983444245594120) (lf 15101272277) (lf 15101272277)) (lf 3195149)) (node (node (lf 7969714099905612644488) (lf 8855247895680004816936) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 516145) (lf 8412670172889455689804) (lf 516145) (lf 516145)) (node (lf 141302345490641) (lf 792710507210866700) (lf 141302345490641) (lf 141302345490641)) (lf 3342673)) (node (node (lf 1368227) (lf 7527082324569524437036) (lf 1368227) (lf 1368227)) (node (lf 972891882010476680) (lf 8486511200076538052698) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 13282160193960349040680) (lf 7969885235038023893014) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 1035926877187244043))) (node (node (node (lf 112711552835717) (lf 8412634115505134338072) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879686285) (lf 7822338320538517733428) (lf 11879686285) (lf 11879686285)) (node (lf 121510330671253) (lf 1103496269726875696) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577781975) (lf 7969885257028256448574) (lf 16577781975) (lf 16577781975))) (node (node (lf 7822230220957683957892) (lf 8855256896282189807644) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8120623157) (lf 8855401025763917086774) (lf 8120623157) (lf 8120623157)) (node (lf 122610245001371) (lf 7010555456314998652936) (lf 122610245001371) (lf 122610245001371)) (lf 3244315)) (node (node (lf 14698373275) (lf 8412553059507934543912) (lf 14698373275) (lf 14698373275)) (node (lf 14161600707) (lf 1026932873280389196) (lf 14161600707) (lf 14161600707)) (node (lf 1876195) (lf 7305604288900155785236) (lf 1876195) (lf 1876195)) (lf 3318163)) (node (node (lf 11611218053) (lf 819749698234925100) (lf 11611218053) (lf 11611218053)) (node (lf 44535388921869) (lf 1035951067651424352) (lf 44535388921869) (lf 44535388921869)) (node (lf 827437) (lf 765696606027989018) (lf 827437) (lf 827437)) (lf 6198808653873847435288)))) (node (node (node (node (lf 1597573) (lf 8264898033328603856920) (lf 1597573) (lf 1597573)) (node (lf 88859811120685952419553286) (lf 9371900847131911159852) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6376005711) (lf 1103490769484300296) (lf 6376005711) (lf 6376005711)) (node (lf 62129454063665) (lf 792721502327144480) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5436219409) (lf 8412724187497681911832) (lf 5436219409) (lf 5436219409)) (node (lf 16107577516) (lf 8855401024664405458996) (lf 16107577516) (lf 16107577516)) (node (lf 135804250415255) (lf 134704133898320) (lf 135804250415255) (lf 135804250415255)) (lf 1720444884563509310)) (node (node (lf 1253401) (lf 8855464061865049227292) (lf 1253401) (lf 1253401)) (node (lf 105016045559979) (lf 8265060181606887161914) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332690034767) (lf 7010429357724455305228) (lf 53332690034767) (lf 53332690034767)) (lf 3424565)) (node (node (lf 8117414157133615939732) (lf 8043744278822639026216) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 125908377247941) (lf 8486529211176512684116) (lf 125908377247941) (lf 125908377247941)) (node (lf 56631493189671) (lf 8781623037976501747732) (lf 56631493189671) (lf 56631493189671)) (lf 3506547))) (node (node (node (lf 13221601413) (lf 8855211858086892765208) (lf 13221601413) (lf 13221601413)) (node (lf 7046766631) (lf 8855464070661142249516) (lf 7046766631) (lf 7046766631)) (node (lf 131956429430988) (lf 1103500665357533196) (lf 131956429430988) (lf 131956429430988)) (node (lf 2023669) (lf 7969786164642314584102) (lf 2023669) (lf 2023669))) (node (node (lf 1220629) (lf 6715371533333206204444) (lf 1220629) (lf 1220629)) (node (lf 12550824083) (lf 1026919679140855860) (lf 12550824083) (lf 12550824083)) (node (lf 66526426882073) (lf 630578721601978376) (lf 66526426882073) (lf 66526426882073)) (lf 141304291786976)) (node (node (lf 5972893705) (lf 8855211866882985787432) (lf 5972893705) (lf 5972893705)) (node (lf 12684992669) (lf 981886981401952314) (lf 12684992669) (lf 12684992669)) (node (lf 17114587351) (lf 7010456379322219577356) (lf 17114587351) (lf 17114587351)) (lf 3162439)) (node (node (lf 2214830105) (lf 8486529186987256873000) (lf 2214830105) (lf 2214830105)) (node (lf 126458200121538) (lf 8855446079352376918102) (lf 126458200121538) (lf 126458200121538)) (node (lf 1108016365720617126) (lf 7231916392896497319958) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3441023))) (node (node (node (lf 11342651529) (lf 7822239225953552613400) (lf 11342651529) (lf 11342651529)) (node (lf 11611234467) (lf 8486322028001467220020) (lf 11611234467) (lf 11611234467)) (node (lf 1744981) (lf 1103489671583268896) (lf 1744981) (lf 1744981)) (node (lf 8121147495) (lf 972870984980430890) (lf 8121147495) (lf 8121147495))) (node (node (lf 117108525703317) (lf 6862999529118679597084) (lf 117108525703317) (lf 117108525703317)) (node (lf 100617327796375) (lf 8486421108292781178934) (lf 100617327796375) (lf 100617327796375)) (node (lf 1008925627905638552) (lf 6125039683181291503624) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3260687)) (node (node (lf 972865490711117960) (lf 7527091329569755938856) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 175926021586976) (lf 8412679180088710447180) (lf 175926021586976) (lf 175926021586976)) (node (lf 141302345375905) (lf 8191210129628363997196) (lf 141302345375905) (lf 141302345375905)) (lf 3490133)) (node (node (lf 11476983971) (lf 8412526040109193527340) (lf 11476983971) (lf 11476983971)) (node (lf 118761216049288) (lf 8855464095949909688410) (lf 118761216049288) (lf 118761216049288)) (node (lf 16040878251) (lf 8191264178321450680342) (lf 16040878251) (lf 16040878251)) (lf 1035930175722176523))) (node (node (node (lf 112161729912964) (lf 8265096191712208519192) (lf 112161729912964) (lf 112161729912964)) (node (lf 3288719399) (lf 8486421107193269551156) (lf 3288719399) (lf 3288719399)) (node (lf 9003002017000365523092) (lf 1103489673596534846) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121147497) (lf 936853183077679166) (lf 8121147497) (lf 8121147497))) (node (node (lf 10256632912558071889926) (lf 8412553052910864777244) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 8120623145) (lf 981884782378696758) (lf 8120623145) (lf 8120623145)) (node (lf 999920078253801626) (lf 7969849198544423469064) (lf 999920078253801626) (lf 999920078253801626)) (lf 3473693)) (node (node (lf 18143888236565) (lf 9371783751342576058408) (lf 18143888236565) (lf 18143888236565)) (node (lf 8338874188302428700867) (lf 1080976068808933452) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007363) (lf 7010483405318030360596) (lf 15504007363) (lf 15504007363)) (lf 3440993)) (node (node (lf 15369314437) (lf 837764096744439852) (lf 15369314437) (lf 15369314437)) (node (lf 44535388872717) (lf 1144037459111116896) (lf 44535388872717) (lf 44535388872717)) (node (lf 13503584177088541540430) (lf 855768598575562778) (lf 13503584177088541540430) (lf 13503584177088541540430)) (lf 6862891440528599253016))))) (node (node (node (node (node (lf 286725) (lf 8412417942723020161048) (lf 286725) (lf 286725)) (node (lf 810742502202294404) (lf 8412634126500250615852) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 112713566560397) (lf 9372026978707803340900) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203907735783) (lf 6494001599448057430048) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 647179) (lf 8043744270026546003992) (lf 647179) (lf 647179)) (node (lf 4228243495) (lf 8043735278220454035508) (lf 4228243495) (lf 4228243495)) (node (lf 48934106488855) (lf 1103490773510832196) (lf 48934106488855) (lf 48934106488855)) (node (lf 2105565) (lf 972886378143219782) (lf 2105565) (lf 2105565))) (node (node (lf 10268893331) (lf 8043735265026314502172) (lf 10268893331) (lf 10268893331)) (node (lf 8120606761) (lf 9371954895824997842998) (lf 8120606761) (lf 8120606761)) (node (lf 14832853197) (lf 8781541966586139164680) (lf 14832853197) (lf 14832853197)) (lf 3260711)) (node (node (lf 1279039888305635348) (lf 8486421100596199784488) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 14295802051) (lf 8412679184486756958292) (lf 14295802051) (lf 14295802051)) (node (lf 57731139264581) (lf 7969741118750436147220) (lf 57731139264581) (lf 57731139264581)) (lf 3424615))) (node (node (node (lf 872488965) (lf 9371702677753190219800) (lf 872488965) (lf 872488965)) (node (lf 127005875298467) (lf 9371909854331165917228) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449731143) (lf 1103463281961631756) (lf 7449731143) (lf 7449731143)) (node (lf 140753663541456) (lf 7969849211738563002400) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 5570224147) (lf 8486529178191163850776) (lf 5570224147) (lf 5570224147)) (node (lf 3959857203) (lf 8486484157588052852788) (lf 3959857203) (lf 3959857203)) (node (lf 8191327264458147414166) (lf 134705073422430) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 140204310388959)) (node (node (lf 48930482233367) (lf 1080949680529866780) (lf 48930482233367) (lf 48930482233367)) (node (lf 102816351084699) (lf 8265096210403906191418) (lf 102816351084699) (lf 102816351084699)) (node (lf 12913288357932669026390) (lf 7969660049559096819724) (lf 12913288357932669026390) (lf 12913288357932669026390)) (lf 3506491)) (node (node (lf 1319063) (lf 963862687287787560) (lf 1319063) (lf 1319063)) (node (lf 1630279) (lf 9371981933915436531796) (lf 1630279) (lf 1630279)) (node (lf 131407143526599) (lf 6125039690877872898070) (lf 131407143526599) (lf 131407143526599)) (lf 3424633))) (node (node (node (lf 188423) (lf 7527082313574408159256) (lf 188423) (lf 188423)) (node (lf 7046766601) (lf 9371981911925203976236) (lf 7046766601) (lf 7046766601)) (node (lf 5839151123) (lf 1103492969312894996) (lf 5839151123) (lf 5839151123)) (node (lf 2023635) (lf 7969849215037097885734) (lf 2023635) (lf 2023635))) (node (node (lf 46732801187861) (lf 8486258964412544385052) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685058227) (lf 1080962874669400116) (lf 12685058227) (lf 12685058227)) (node (lf 12691900407449987498008) (lf 6493920521460625080328) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3514795)) (node (node (lf 119307817394327) (lf 7527082322370501181480) (lf 119307817394327) (lf 119307817394327)) (node (lf 8523341879) (lf 8855464078357723643962) (lf 8523341879) (lf 8523341879)) (node (lf 53332689952801) (lf 6493974566855176880140) (lf 53332689952801) (lf 53332689952801)) (lf 3342663)) (node (node (lf 10805813401) (lf 1035920281325846568) (lf 10805813401) (lf 10805813401)) (node (lf 14027382921) (lf 9371972927815693402198) (lf 14027382921) (lf 14027382921)) (node (lf 66528037642343) (lf 7674701301061115166742) (lf 66528037642343) (lf 66528037642343)) (lf 1035913683047514123))) (node (node (node (lf 614411) (lf 819738703118647320) (lf 614411) (lf 614411)) (node (lf 26941055131661) (lf 7822257255745224917044) (lf 26941055131661) (lf 26941055131661)) (node (lf 1531270608053633044) (lf 134700912672800) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8523800631) (lf 855780693203468336) (lf 8523800631) (lf 8523800631))) (node (node (lf 117108525670533) (lf 8412526031313100505116) (lf 117108525670533) (lf 117108525670533)) (node (lf 1107989974220161190) (lf 8412670160794827784246) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1558297154224209946) (lf 720650714149552136) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3162391)) (node (node (lf 12550643867) (lf 8412535045109425029160) (lf 12550643867) (lf 12550643867)) (node (lf 5570617411) (lf 981896877006602316) (lf 5570617411) (lf 5570617411)) (node (lf 9445746397715736690848) (lf 972854492306014220) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3342681)) (node (node (lf 11611218083) (lf 6863008545114027376684) (lf 11611218083) (lf 11611218083)) (node (lf 120410282221763) (lf 1080983765390327898) (lf 120410282221763) (lf 120410282221763)) (node (lf 15973564586) (lf 6493974574551758274586) (lf 15973564586) (lf 15973564586)) (lf 1035951066443415563)))) (node (node (node (node (lf 548875) (lf 9371648634557661675544) (lf 548875) (lf 548875)) (node (lf 1026919682631024772) (lf 9371864818334892130348) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 990906280989769924) (lf 1144046255204139120) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 7584211049) (lf 6494019613846566944800) (lf 7584211049) (lf 7584211049))) (node (node (lf 3288473613) (lf 8855401009271242670104) (lf 3288473613) (lf 3288473613)) (node (lf 3288703017) (lf 8855392017465150701620) (lf 3288703017) (lf 3288703017)) (node (lf 103367511432038939215151126) (lf 1103496271203270726) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1810621) (lf 999917871512141912) (lf 1810621) (lf 1810621))) (node (node (lf 14429659287) (lf 8412679153700431380508) (lf 14429659287) (lf 14429659287)) (node (lf 991257) (lf 9371972910223507357750) (lf 991257) (lf 991257)) (node (lf 15101304989) (lf 1071931485487693832) (lf 15101304989) (lf 15101304989)) (lf 3195179)) (node (node (lf 86322065875085) (lf 7896161319033439420456) (lf 86322065875085) (lf 86322065875085)) (node (lf 125908377182403) (lf 8265123246295321624660) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369789637) (lf 7969849205141493235732) (lf 15369789637) (lf 15369789637)) (lf 3162479))) (node (node (node (lf 4630683653) (lf 7527046284777389129752) (lf 4630683653) (lf 4630683653)) (node (lf 126456052383911) (lf 9371927868729675431980) (lf 126456052383911) (lf 126456052383911)) (node (lf 12396644407632502292496) (lf 1103473177566429196) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 140753663295664) (lf 8191327234213792120864) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 14161191059) (lf 8855473066865280729112) (lf 14161191059) (lf 14161191059)) (node (lf 12550840499) (lf 8412724202890844700724) (lf 12550840499) (lf 12550840499)) (node (lf 9076798001593970114710) (lf 5903588682303826657288) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1153061708850118846)) (node (node (lf 18143619751945) (lf 6862963506918730334248) (lf 18143619751945) (lf 18143619751945)) (node (lf 846779546229620890) (lf 954865383637680186) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15101321435) (lf 6493929530858903093260) (lf 15101321435) (lf 15101321435)) (lf 3440961)) (node (node (lf 1564827) (lf 8855419032465845207080) (lf 1564827) (lf 1564827)) (node (lf 12027736550504384708614) (lf 8412697199984778100822) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 135805726941351) (lf 7453205264187376533526) (lf 135805726941351) (lf 135805726941351)) (lf 3539321))) (node (node (node (lf 79790579942186610048679940) (lf 8264952076524132401176) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11879653513) (lf 6863008549512073887796) (lf 11879653513) (lf 11879653513)) (node (lf 14295916691) (lf 1103490770423824406) (lf 14295916691) (lf 14295916691)) (node (lf 1728691) (lf 891803992664358950) (lf 1728691) (lf 1728691))) (node (node (lf 99516071190675) (lf 6715389547731715719196) (lf 99516071190675) (lf 99516071190675)) (node (lf 1499191) (lf 8264979114614571089974) (lf 1499191) (lf 1499191)) (node (lf 15101272279) (lf 5903633718300100444168) (lf 15101272279) (lf 15101272279)) (lf 3260681)) (node (node (lf 119307280490633) (lf 8264952085320225423400) (lf 119307280490633) (lf 119307280490633)) (node (lf 17114325179) (lf 9371981919621785370682) (lf 17114325179) (lf 17114325179)) (node (lf 1585320401457250336) (lf 8191075021639542636556) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3178833)) (node (node (lf 123156108116120) (lf 1144006672785539112) (lf 123156108116120) (lf 123156108116120)) (node (lf 14564237449) (lf 9372026971011221946454) (lf 14564237449) (lf 14564237449)) (node (lf 62129454227497) (lf 7453367393773962166294) (lf 62129454227497) (lf 62129454227497)) (lf 1035922479140667403))) (node (node (node (lf 81000834017446539126980612) (lf 837753101628162072) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11611234445) (lf 8486340042399976734772) (lf 11611234445) (lf 11611234445)) (node (lf 117112149942421) (lf 1103489672657010736) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114783975) (lf 999895881279586352) (lf 17114783975) (lf 17114783975))) (node (node (lf 7822122132367603810436) (lf 9371756723147742019612) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9076653868811560468630) (lf 8265105215404137693238) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733439179) (lf 7969741112153366380552) (lf 121510733439179) (lf 121510733439179)) (lf 3293463)) (node (node (lf 120409073885339) (lf 9371765736944066543656) (lf 120409073885339) (lf 120409073885339)) (node (lf 14161584323) (lf 9371954907919625748556) (lf 14161584323) (lf 14161584323)) (node (lf 6913024067) (lf 7969669061156398088212) (lf 6913024067) (lf 6913024067)) (lf 3490139)) (node (node (lf 15369347235) (lf 8264961094718503436332) (lf 15369347235) (lf 15369347235)) (node (lf 119860459299010) (lf 8855464099248444571744) (lf 119860459299010) (lf 119860459299010)) (node (lf 925773) (lf 7969714100451206758426) (lf 925773) (lf 925773)) (lf 1080990361923141643)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7527028270378879615000) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540203047) (lf 8486457131592242069548) (lf 56628540203047) (lf 56628540203047)) (node (lf 990906280989720716) (lf 1103478674856214536) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 62129856716849) (lf 7674638256163890004000) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5435957257) (lf 8412697165899917639704) (lf 5435957257) (lf 5435957257)) (node (lf 91882494582086001678942224) (lf 8265105214304626065460) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 135804653084887) (lf 1103496271471706186) (lf 135804653084887) (lf 135804653084887)) (lf 69826438225983)) (node (node (lf 118209782145171) (lf 1008892086491807772) (lf 118209782145171) (lf 118209782145171)) (node (lf 1414164371814629402) (lf 1144014369366933558) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 8265136760400524181660) (lf 6124985642184786214924) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3244337)) (node (node (lf 103914654638221) (lf 8855392010868080934952) (lf 103914654638221) (lf 103914654638221)) (node (lf 15369674949) (lf 8486511196778003169364) (lf 15369674949) (lf 15369674949)) (node (lf 61029942616135) (lf 7969903248337021779988) (lf 61029942616135) (lf 61029942616135)) (lf 3359091))) (node (node (node (lf 13221568645) (lf 8264916047727113371672) (lf 13221568645) (lf 13221568645)) (node (lf 26940786663433) (lf 1008900882584829996) (lf 26940786663433) (lf 26940786663433)) (node (lf 16174948557) (lf 1103489670241091596) (lf 16174948557) (lf 16174948557)) (node (lf 811091) (lf 7010528451209908797478) (lf 811091) (lf 811091))) (node (node (lf 12013756563) (lf 1143997876692516888) (lf 12013756563) (lf 12013756563)) (node (lf 12282388643) (lf 9371954894725486215220) (lf 12282388643) (lf 12282388643)) (node (lf 48934106603545) (lf 7453115184498247565320) (lf 48934106603545) (lf 48934106603545)) (lf 17249067249)) (node (node (lf 2214797321) (lf 8043555127638289121320) (lf 2214797321) (lf 2214797321)) (node (lf 12685107357) (lf 8412679170193105797178) (lf 12685107357) (lf 12685107357)) (node (lf 140202699612375) (lf 7674521151578461880332) (lf 140202699612375) (lf 140202699612375)) (lf 3178821)) (node (node (lf 1827007) (lf 8486511172588747358248) (lf 1827007) (lf 1827007)) (node (lf 15503777987) (lf 9371927891819419615318) (lf 15503777987) (lf 15503777987)) (node (lf 1108016365720846502) (lf 7969741119849947774998) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3359103))) (node (node (node (lf 9740061028098951421958) (lf 810731503863889944) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 10994466657705893576714) (lf 8043600170231632674868) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14698569923) (lf 1103489671180615706) (lf 14698569923) (lf 14698569923)) (node (lf 2007221) (lf 792726999885283370) (lf 2007221) (lf 2007221))) (node (node (lf 117110136283283) (lf 8855211860285916020764) (lf 117110136283283) (lf 117110136283283)) (node (lf 3691307031) (lf 7822338321638029361206) (lf 3691307031) (lf 3691307031)) (node (lf 123709622493337) (lf 675614717875765256) (lf 123709622493337) (lf 123709622493337)) (lf 3244301)) (node (node (lf 972865490711134356) (lf 810740299956912168) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 516129) (lf 954875279242330188) (lf 516129) (lf 516129)) (node (lf 141302345490593) (lf 7231979437793722482700) (lf 141302345490593) (lf 141302345490593)) (lf 3375445)) (node (node (lf 1400995) (lf 7822230229749414133804) (lf 1400995) (lf 1400995)) (node (lf 114362498449544) (lf 8855446081551400173658) (lf 114362498449544) (lf 114362498449544)) (node (lf 13282196222757368004648) (lf 8191246163922941165590) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 98964099989515))) (node (node (node (lf 112711552966797) (lf 918817894920978456) (lf 112711552966797) (lf 112711552966797)) (node (lf 12684992653) (lf 7896125296833490157620) (lf 12684992653) (lf 12684992653)) (node (lf 9003002018649834406084) (lf 1103500667773452336) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577781943) (lf 8191246185913173721150) (lf 16577781943) (lf 16577781943))) (node (node (lf 7822230220957885309060) (lf 819740902141902876) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 450601) (lf 963870383869182006) (lf 450601) (lf 450601)) (node (lf 120410684874907) (lf 7969786148149640167432) (lf 120410684874907) (lf 120410684874907)) (lf 3375389)) (node (node (lf 120409073868947) (lf 8486340035802906968104) (lf 120409073868947) (lf 120409073868947)) (node (lf 15235342531) (lf 9371972922318135263308) (lf 15235342531) (lf 15235342531)) (node (lf 15369789635) (lf 7969687075554907602964) (lf 15369789635) (lf 15369789635)) (lf 3342687)) (node (node (lf 15369347241) (lf 9371765739143089799212) (lf 15369347241) (lf 15369347241)) (node (lf 5167996997) (lf 9371981940512506298464) (lf 5167996997) (lf 5167996997)) (node (lf 630829) (lf 7231979445490303877146) (lf 630829) (lf 630829)) (lf 6346382606463792283672)))) (node (node (node (node (lf 1335443) (lf 8412471985918548705304) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 8043744281021662281772) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449747535) (lf 1103496267042521096) (lf 7449747535) (lf 7449747535)) (node (lf 141303419363537) (lf 8781442900588476366880) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1204243) (lf 8486511163792654336024) (lf 1204243) (lf 1204243)) (node (lf 16107577512) (lf 963869284357554228) (lf 16107577512) (lf 16107577512)) (node (lf 118211661586583) (lf 1103512764549021776) (lf 118211661586583) (lf 118211661586583)) (lf 1720444884026638398)) (node (node (lf 18143619768341) (lf 1026906485001322524) (lf 18143619768341) (lf 18143619768341)) (node (lf 103916399648923) (lf 8412634134196832010298) (lf 103916399648923) (lf 103916399648923)) (node (lf 69825498701915) (lf 7231790286609372577804) (lf 69825498701915) (lf 69825498701915)) (lf 3522869)) (node (node (lf 8117414157133615939724) (lf 8265105207707556298792) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 117111747289221) (lf 8855464092651374805076) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029808136231) (lf 5903651740395191353366) (lf 61029808136231) (lf 61029808136231)) (lf 3539315))) (node (node (node (lf 1220741) (lf 774702706844860440) (lf 1220741) (lf 1220741)) (node (lf 57727112241161) (lf 1026915281094344748) (lf 57727112241161) (lf 57727112241161)) (node (lf 1728595) (lf 1103503963892465676) (lf 1728595) (lf 1728595)) (node (lf 2007267) (lf 792724800862027814) (lf 2007267) (lf 2007267))) (node (node (lf 46732801122323) (lf 7527028272577902870556) (lf 46732801122323) (lf 46732801122323)) (node (lf 6863008549520194945170) (lf 9371972909123995729972) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 66526963769429) (lf 5534689829625983565832) (lf 66526963769429) (lf 66526963769429)) (lf 3162371)) (node (node (lf 88520954929301) (lf 774711502937882664) (lf 88520954929301) (lf 88520954929301)) (node (lf 851282596235411612) (lf 8412724206189379584058) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 1144037465621479638) (lf 7305604284502109274124) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3211591)) (node (node (lf 53328528777241) (lf 8855464068462118993960) (lf 53328528777241) (lf 53328528777241)) (node (lf 14027382981) (lf 1008923972329013334) (lf 14027382981) (lf 14027382981)) (node (lf 9076870067985174806694) (lf 7305703369191469744150) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3473791))) (node (node (node (lf 92369178402948) (lf 8264961083723387158552) (lf 92369178402948) (lf 92369178402948)) (node (lf 12550774955) (lf 8855256909476329340980) (lf 12550774955) (lf 12550774955)) (node (lf 46734814781461) (lf 1103490771094913056) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147479) (lf 8781623050071129653290) (lf 8121147479) (lf 8121147479))) (node (node (lf 99516071190661) (lf 7527082315773431414812) (lf 99516071190661) (lf 99516071190661)) (node (lf 105015642742935) (lf 8855355989767643299894) (lf 105015642742935) (lf 105015642742935)) (node (lf 1794139) (lf 6493974564656153624584) (lf 1794139) (lf 1794139)) (lf 3293455)) (node (node (lf 1269787) (lf 7822239234749645635624) (lf 1269787) (lf 1269787)) (node (lf 1597507) (lf 8855401037858544992332) (lf 1597507) (lf 1597507)) (node (lf 9445746397716005191888) (lf 855760901994168332) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3539285)) (node (node (lf 12013854883) (lf 8486313016404165951532) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 1026940569861783642) (lf 1663051) (lf 1663051)) (node (lf 16040681643) (lf 8191327228716233981974) (lf 16040681643) (lf 16040681643)) (lf 1035940071326973963))) (node (node (node (lf 112161730035853) (lf 8412670144302153367576) (lf 112161730035853) (lf 112161730035853)) (node (lf 7449485359) (lf 8855355988668131672116) (lf 7449485359) (lf 7449485359)) (node (lf 9003002018649834291348) (lf 1103490773108179006) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8121147481) (lf 8191327250706466537534) (lf 8121147481) (lf 8121147481))) (node (node (lf 10256777027746147745798) (lf 837755300651417628) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 8120623129) (lf 9371927874227233570870) (lf 8120623129) (lf 8120623129)) (node (lf 990912328639266970) (lf 855758702970912776) (lf 990912328639266970) (lf 990912328639266970)) (lf 3490077)) (node (node (lf 18143888236557) (lf 7822338313941447966760) (lf 18143888236557) (lf 18143888236557)) (node (lf 1613893) (lf 9372026965513663807564) (lf 1613893) (lf 1613893)) (node (lf 15504007331) (lf 7305631310497920057364) (lf 15504007331) (lf 15504007331)) (lf 3490145)) (node (node (lf 12148121733) (lf 9371783753541599313964) (lf 12148121733) (lf 12148121733)) (node (lf 12248998395249496195084) (lf 8855473108646722584676) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 13503521126143398363182) (lf 7969876230037792391194) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 7526974227183351070744))))) (node (node (node (node (node (lf 548869) (lf 8486204919017992585240) (lf 548869) (lf 548869)) (node (lf 1026919682631073954) (lf 8486421102795223040044) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 121509793849485) (lf 1144039658134372452) (lf 121509793849485) (lf 121509793849485)) (node (lf 17114718439) (lf 7010510433512864399392) (lf 17114718439) (lf 17114718439))) (node (node (lf 647215) (lf 8265105198911463276568) (lf 647215) (lf 647215)) (node (lf 7449468967) (lf 8265096207105371308084) (lf 7449468967) (lf 7449468967)) (node (lf 52232641372183) (lf 1103496271069052996) (lf 52232641372183) (lf 52232641372183)) (node (lf 2105533) (lf 8781623067663315697738) (lf 2105533) (lf 2105533))) (node (node (lf 100615582834835) (lf 8265096193911231774748) (lf 100615582834835) (lf 100615582834835)) (node (lf 8120606745) (lf 8486529194683838267446) (lf 8120606745) (lf 8120606745)) (node (lf 14832853149) (lf 7674755336560062316552) (lf 14832853149) (lf 14832853149)) (lf 3309863)) (node (node (lf 1279039888305635340) (lf 8855355982071061905448) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 15369543875) (lf 8486466160781729382484) (lf 15369543875) (lf 15369543875)) (node (lf 6778806341) (lf 747678908983590932) (lf 6778806341) (lf 6778806341)) (lf 3457383))) (node (node (node (lf 1409359877) (lf 6641602569237720039448) (lf 1409359877) (lf 1409359877)) (node (lf 100066833784994) (lf 8412697176895033917484) (lf 100066833784994) (lf 100066833784994)) (node (lf 7449862223) (lf 1103464381473275916) (lf 7449862223) (lf 7449862223)) (node (lf 140753663541424) (lf 8191210140623480274976) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 10134659219) (lf 8855464059666025971736) (lf 10134659219) (lf 10134659219)) (node (lf 3959873587) (lf 8855419039062914973748) (lf 3959873587) (lf 3959873587)) (node (lf 9076798002144061571222) (lf 134706147213416) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 140204310388927)) (node (node (lf 1677910025) (lf 1144000075715772444) (lf 1677910025) (lf 1677910025)) (node (lf 855787295844221098) (lf 8412670162993851039802) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 12913288357932668993614) (lf 8191020978444014092300) (lf 12913288357932668993614) (lf 12913288357932668993614)) (lf 3522875)) (node (node (lf 1564833) (lf 9371909852132142661672) (lf 1564833) (lf 1564833)) (node (lf 56630687883331) (lf 1080980466855444564) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407143526567) (lf 7010483406417541988374) (lf 131407143526567) (lf 131407143526567)) (lf 3449251))) (node (node (node (lf 319495) (lf 7822230218754297856024) (lf 319495) (lf 319495)) (node (lf 11879653543) (lf 1080958476622889004) (lf 11879653543) (lf 11879653543)) (node (lf 14430150867) (lf 1103496267847827476) (lf 14430150867) (lf 14430150867)) (node (lf 2023603) (lf 8191210143922015158310) (lf 2023603) (lf 2023603))) (node (node (lf 46732801122309) (lf 8855193845887406506012) (lf 46732801122309) (lf 46732801122309)) (node (lf 12148170901) (lf 1144013269855305780) (lf 12148170901) (lf 12148170901)) (node (lf 123709622509781) (lf 7010429355525432049672) (lf 123709622509781) (lf 123709622509781)) (lf 3178761)) (node (node (lf 119307280507017) (lf 7822230227550390878248) (lf 119307280507017) (lf 119307280507017)) (node (lf 69823216705591) (lf 1026922977675739194) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332287299617) (lf 7010483400919983849484) (lf 53332287299617) (lf 53332287299617)) (lf 3195211)) (node (node (lf 15100813469) (lf 9371981909726180720680) (lf 15100813469) (lf 15100813469)) (node (lf 14564253833) (lf 1035945570093285462) (lf 14564253833) (lf 14564253833)) (node (lf 62129454243881) (lf 7969849206241004863510) (lf 62129454243881) (lf 62129454243881)) (lf 819747494782369803))) (node (node (node (lf 1155085) (lf 9371765728147973521432) (lf 1155085) (lf 1155085)) (node (lf 3020251149) (lf 8043618184630142189620) (lf 3020251149) (lf 3020251149)) (node (lf 1531272257522401300) (lf 1103496269055787046) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 7986798679) (lf 7969930285327948841008) (lf 7986798679) (lf 7986798679))) (node (node (lf 117110136348821) (lf 8486313007608072929308) (lf 117110136348821) (lf 117110136348821)) (node (lf 1107989974220161174) (lf 8855392018564662329398) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1558295504352788506) (lf 6494001586253917896712) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3211543)) (node (node (lf 14698127515) (lf 8486322021404397453352) (lf 14698127515) (lf 14698127515)) (node (lf 6644359235) (lf 9371927886321861476428) (lf 6644359235) (lf 6644359235)) (node (lf 9445746396616225063072) (lf 8781623033578455236620) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3359067)) (node (node (lf 12148088995) (lf 7527091331768779194412) (lf 12148088995) (lf 12148088995)) (node (lf 13758980291) (lf 9372026973210245202010) (lf 13758980291) (lf 13758980291)) (node (lf 15168258218) (lf 7010483408616565243930) (lf 15168258218) (lf 15168258218)) (lf 1035953265466703883)))) (node (node (node (node (lf 286739) (lf 6346436649659320827928) (lf 286739) (lf 286739)) (node (lf 1026919682631073924) (lf 7896161321232462676012) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 936861435992506508) (lf 1103463281693196296) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7584211025) (lf 7010528447911373914144) (lf 7584211025) (lf 7584211025))) (node (node (lf 5435957261) (lf 963853891194765336) (lf 5435957261) (lf 5435957261)) (node (lf 3288702993) (lf 954862085102796852) (lf 3288702993) (lf 3288702993)) (node (lf 103367511405016791359471638) (lf 1103500669249847366) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 140753864720572) (lf 1071975465952804952) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 118209782161559) (lf 963856090218020892) (lf 118209782161559) (lf 118209782161559)) (node (lf 8120508441) (lf 1035927977907241014) (lf 8120508441) (lf 8120508441)) (node (lf 14832804045) (lf 5534689831825006821388) (lf 14832804045) (lf 14832804045)) (lf 3244331)) (node (node (lf 103914386186389) (lf 8265096200508301541416) (lf 103914386186389) (lf 103914386186389)) (node (lf 14295867589) (lf 8855419056655101018196) (lf 14295867589) (lf 14295867589)) (node (lf 134155788370116) (lf 8191210134026410508308) (lf 134155788370116) (lf 134155788370116)) (lf 3285391))) (node (node (node (lf 9463472261) (lf 7822194189957278826520) (lf 9463472261) (lf 9463472261)) (node (lf 126456052375714) (lf 8412724198492798189612) (lf 126456052375714) (lf 126456052375714)) (node (lf 12396716465226540220432) (lf 1103475376589717516) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 974947) (lf 972865487422292000) (lf 974947) (lf 974947))) (node (node (lf 10403111059) (lf 1035911485232824344) (lf 10403111059) (lf 10403111059)) (node (lf 12148170915) (lf 8486511179185817124916) (lf 12148170915) (lf 12148170915)) (node (lf 1777753) (lf 6124949611188743929864) (lf 1777753) (lf 1777753)) (lf 1153061708849987774)) (node (node (lf 2214797333) (lf 7527046293573482151976) (lf 2214797333) (lf 2214797333)) (node (lf 855786745484361882) (lf 9371900854828492554298) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 140202833862871) (lf 7231799293808627335180) (lf 140202833862871) (lf 140202833862871)) (lf 3506497)) (node (node (lf 1826971) (lf 981877085797302312) (lf 1826971) (lf 1826971)) (node (lf 12027736550504854511622) (lf 8486484176279750525014) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 131407143297191) (lf 7969714098252183502870) (lf 131407143297191) (lf 131407143297191)) (lf 3187075))) (node (node (node (lf 9739988966106397196292) (lf 8412526029114077249560) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 96768366002312) (lf 7527091336166825705524) (lf 96768366002312) (lf 96768366002312)) (node (lf 14698602707) (lf 1103500666028621846) (lf 14698602707) (lf 14698602707)) (node (lf 1108019663920054450) (lf 8191327237512327004198) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 117108257235091) (lf 7822194192156302082076) (lf 117108257235091) (lf 117108257235091)) (node (lf 3691405335) (lf 8412553067204515938358) (lf 3691405335) (lf 3691405335)) (node (lf 123709622509721) (lf 7010438362724686807048) (lf 123709622509721) (lf 123709622509721)) (lf 3293449)) (node (node (lf 119307817394313) (lf 8412526037910170271784) (lf 119307817394313) (lf 119307817394313)) (node (lf 17114325175) (lf 1080966173204283450) (lf 17114325175) (lf 17114325175)) (node (lf 1585320401054597152) (lf 6494001588452941152268) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3211601)) (node (node (lf 1335331) (lf 6715425585324827770924) (lf 1335331) (lf 1335331)) (node (lf 14564335753) (lf 1144031961552978006) (lf 14564335753) (lf 14564335753)) (node (lf 66527500738601) (lf 7674728322658879438870) (lf 66527500738601) (lf 66527500738601)) (lf 819754091852234759))) (node (node (node (lf 95118293049477) (lf 9371783742546483036184) (lf 95118293049477) (lf 95118293049477)) (node (lf 103915460059277) (lf 837768494790950964) (lf 103915460059277) (lf 103915460059277)) (node (lf 121510599237781) (lf 1103490772168654896) (lf 121510599237781) (lf 121510599237781)) (node (lf 17114783959) (lf 1071953475720249392) (lf 17114783959) (lf 17114783959))) (node (node (lf 7822230220957885309074) (lf 6863008536317934354460) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 450613) (lf 8412679167994082541622) (lf 450613) (lf 450613)) (node (lf 121510733373595) (lf 747672311913824264) (lf 121510733373595) (lf 121510733373595)) (lf 3326231)) (node (node (lf 12550627475) (lf 7822257249148155150376) (lf 12550627475) (lf 12550627475)) (node (lf 15235326147) (lf 8486529206778466173004) (lf 15235326147) (lf 15235326147)) (node (lf 6913024035) (lf 6125012668180596998164) (lf 6913024035) (lf 6913024035)) (lf 3539291)) (node (node (lf 15369412771) (lf 8412535047308448284716) (lf 15369412771) (lf 15369412771)) (node (lf 1679437) (lf 1026943868396666976) (lf 1679437) (lf 1679437)) (node (lf 925741) (lf 7010510430214329516058) (lf 925741) (lf 925741)) (lf 126451891093515)))) (node (node (node (node (lf 1204357) (lf 7822176175558769311768) (lf 1204357) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 8855392013067104190508) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436465227) (lf 1103486371437723656) (lf 5436465227) (lf 5436465227)) (node (lf 7584161873) (lf 7969786161343779700768) (lf 7584161873) (lf 7584161873))) (node (node (lf 3288604689) (lf 981868289704280088) (lf 3288604689) (lf 3288604689)) (node (lf 132503030833321) (lf 8412679166894570913844) (lf 132503030833321) (lf 132503030833321)) (node (lf 122610110881943) (lf 134703731245130) (lf 122610110881943) (lf 122610110881943)) (lf 1720444884563640414)) (node (node (lf 14429905047) (lf 9371954881531346681884) (lf 14429905047) (lf 14429905047)) (node (lf 1414164371814563866) (lf 7896125300132025040954) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1826911) (lf 6272559594774731063308) (lf 1826911) (lf 1826911)) (lf 3375413)) (node (node (lf 6936696433977169445004) (lf 954855488033030184) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 14295801989) (lf 8855446078252865290324) (lf 14295801989) (lf 14295801989)) (node (lf 61029942616103) (lf 8191327227616722354196) (lf 61029942616103) (lf 61029942616103)) (lf 3391859))) (node (node (node (lf 10000375941) (lf 8412490000317058220056) (lf 10000375941) (lf 10000375941)) (node (lf 57727649128487) (lf 9371954890327439704108) (lf 57727649128487) (lf 57727649128487)) (node (lf 132506252353741) (lf 1103492968776024076) (lf 132506252353741) (lf 132506252353741)) (node (lf 679987) (lf 765703203097755686) (lf 679987) (lf 679987))) (node (node (lf 14161240211) (lf 6346436651858344083484) (lf 14161240211) (lf 14161240211)) (node (lf 12282388627) (lf 8486529193584326639668) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769431) (lf 7674476113383164837896) (lf 66526963769431) (lf 66526963769431)) (lf 17249067233)) (node (node (lf 48930482233353) (lf 8264916056523206393896) (lf 48930482233353) (lf 48930482233353)) (node (lf 12685058221) (lf 963872582892437562) (lf 12685058221) (lf 12685058221)) (node (lf 14967070935) (lf 8191029985643268849676) (lf 14967070935) (lf 14967070935)) (lf 3195205)) (node (node (lf 999903581619568790) (lf 8855446054063609479208) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 15503909063) (lf 8412724221582542372950) (lf 15503909063) (lf 15503909063)) (node (lf 1071983720075411622) (lf 8191102048734865047574) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3383707))) (node (node (node (lf 10268778629) (lf 9371756720948718764056) (lf 10268778629) (lf 10268778629)) (node (lf 10994520702000933650442) (lf 8264961099116549947444) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14698569875) (lf 1103503964831989786) (lf 14698569875) (lf 14698569875)) (node (lf 2023543) (lf 855777394668585002) (lf 2023543) (lf 2023543))) (node (node (lf 86321931657349) (lf 774704905868115996) (lf 86321931657349) (lf 86321931657349)) (node (lf 34638307581975) (lf 7896125297933001785398) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564368537) (lf 5903651732698609958920) (lf 14564368537) (lf 14564368537)) (lf 3162383)) (node (node (lf 972861642219094152) (lf 9371756729744811786280) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4228259873) (lf 8043744298613848326220) (lf 4228259873) (lf 4228259873)) (node (lf 123709890961569) (lf 7453340366678639755276) (lf 123709890961569) (lf 123709890961569)) (lf 3391829)) (node (node (lf 1466531) (lf 7896017206044386557996) (lf 1466531) (lf 1466531)) (node (lf 118760544960648) (lf 1008926171352268890) (lf 118760544960648) (lf 118760544960648)) (node (lf 13282196226605860044840) (lf 891795196571336726) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 1035927976698888203))) (node (node (node (lf 94568470126724) (lf 7896161310237346398232) (lf 94568470126724) (lf 94568470126724)) (node (lf 846773498580123788) (lf 8265060178308352278580) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 9003002018649834406036) (lf 134701986414640) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577650871) (lf 891817186803892286) (lf 16577650871) (lf 16577650871))) (node (node (lf 1237015) (lf 9371765730346996776988) (lf 1237015) (lf 1237015)) (node (lf 450585) (lf 9371909859828724056118) (lf 450585) (lf 450585)) (node (lf 999920078253867210) (lf 792708308187611144) (lf 999920078253867210) (lf 999920078253867210)) (lf 3391773)) (node (node (lf 981886983818403986) (lf 8855274917277769089064) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 14161633475) (lf 8855473095452583051340) (lf 14161633475) (lf 14161633475)) (node (lf 15369789603) (lf 6125039689778361270292) (lf 15369789603) (lf 15369789603)) (lf 3375457)) (node (node (lf 12148088965) (lf 8412553061706957799468) (lf 12148088965) (lf 12148088965)) (node (lf 42336231399437) (lf 1080987063925211232) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 7969849208440028119066) (lf 1957999) (lf 1957999)) (lf 6641530511643681980440)))) (node (node (node (node (lf 1597587) (lf 8486258962213521129496) (lf 1597587) (lf 1597587)) (node (lf 100616656707747) (lf 8412679162496524402732) (lf 100616656707747) (lf 100616656707747)) (node (lf 5302214727) (lf 1103500665089097736) (lf 5302214727) (lf 5302214727)) (node (lf 141303419363505) (lf 7231979448788838760480) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1543675923) (lf 8855446045267516456984) (lf 1543675923) (lf 1543675923)) (node (lf 131953275011240) (lf 9371909858729212428340) (lf 131953275011240) (lf 131953275011240)) (node (lf 122609976533143) (lf 1103503968992739416) (lf 122609976533143) (lf 122609976533143)) (lf 141304358953183)) (node (node (lf 1677910037) (lf 9371972895929856196636) (lf 1677910037) (lf 1677910037)) (node (lf 103916399583387) (lf 8855355991966666555450) (lf 103916399583387) (lf 103916399583387)) (node (lf 69825498701911) (lf 7305577262904345001996) (lf 69825498701911) (lf 69825498701911)) (lf 3359035)) (node (node (lf 8117414155484147122316) (lf 8412679160297501147176) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 125907840311429) (lf 1026937271326900308) (lf 125907840311429) (lf 125907840311429)) (node (lf 108203214782563847118798886) (lf 6493947550754970746902) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3252619))) (node (node (node (lf 13221666949) (lf 9371720692151699734552) (lf 13221666949) (lf 13221666949)) (node (lf 3288670217) (lf 9371972904725949218860) (lf 3288670217) (lf 3288670217)) (node (lf 5839167571) (lf 134699570495500) (lf 5839167571) (lf 5839167571)) (node (lf 2007251) (lf 7231979452087373643814) (lf 2007251) (lf 2007251))) (node (node (lf 29139004497941) (lf 7895963154052764991516) (lf 29139004497941) (lf 29139004497941)) (node (lf 1482805) (lf 8855473082258443518004) (lf 1482805) (lf 1482805)) (node (lf 53332287332377) (lf 5682263782215928414216) (lf 53332287332377) (lf 53332287332377)) (lf 3187075)) (node (node (lf 84122774184073) (lf 9371720700947792756776) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564735) (lf 1008908579166224442) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 7453178237092054122508) (lf 1843297) (lf 1843297)) (lf 3227975)) (node (node (lf 6509830173) (lf 1026913082071089192) (lf 6509830173) (lf 6509830173)) (node (lf 14564253893) (lf 8486529212276024311894) (lf 14564253893) (lf 14564253893)) (node (lf 62129454243941) (lf 7453277321781414592534) (lf 62129454243941) (lf 62129454243941)) (lf 3506559))) (node (node (node (lf 106507) (lf 8412535036313332006936) (lf 106507) (lf 106507)) (node (lf 12550758563) (lf 819754096281436212) (lf 12550758563) (lf 12550758563)) (node (lf 48933972254741) (lf 1103496268653133856) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147447) (lf 7305766433879904206896) (lf 8121147447) (lf 8121147447))) (node (node (lf 117108257235077) (lf 7822230220953321111580) (lf 117108257235077) (lf 117108257235077)) (node (lf 135802505322663) (lf 918834387595395126) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232909840411) (lf 7010483398720960593928) (lf 52232909840411) (lf 52232909840411)) (lf 3326223)) (node (node (lf 50031738724379) (lf 7896026211044618059816) (lf 50031738724379) (lf 50031738724379)) (node (lf 4765294659) (lf 963882478497087564) (lf 4765294659) (lf 4765294659)) (node (lf 8302034753247350751392) (lf 7969876222341210996748) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3359063)) (node (node (lf 15235080355) (lf 8855247897879028072492) (lf 15235080355) (lf 15235080355)) (node (lf 99739700883462732043010058) (lf 9371972930014716657754) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15235375275) (lf 972859989864153110) (lf 15235375275) (lf 15235375275)) (lf 1035944469373550603))) (node (node (node (lf 918828892453707908) (lf 8486457120597125791768) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3154468903) (lf 918833288083767348) (lf 3154468903) (lf 3154468903)) (node (lf 1761367) (lf 1103496270666399806) (lf 1761367) (lf 1761367)) (node (lf 8121032793) (lf 972881980096708670) (lf 8121032793) (lf 8121032793))) (node (node (lf 84023517546404981246148614) (lf 9371783744745506291740) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 434217) (lf 8412724203990356328502) (lf 434217) (lf 434217)) (node (lf 999919527894007962) (lf 7453367386077380771848) (lf 999919527894007962) (lf 999919527894007962)) (lf 3522845)) (node (node (lf 15944730714125) (lf 7896125290236420390952) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042086981) (lf 1144026463994839116) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859779) (lf 7969714097152671875092) (lf 1859779) (lf 1859779)) (lf 3514795)) (node (node (lf 15369412781) (lf 7822338316140471222316) (lf 15369412781) (lf 15369412781)) (node (lf 114912724082885) (lf 1035953266674679908) (lf 114912724082885) (lf 114912724082885)) (node (lf 110621361578709332299202606) (lf 8191327230915257237530) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 7822122132363240767512))))))
set_option maxRecDepth 524288 in
private def p34362 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1460218050809b010c02640538086014a10bc047042d01b602f806c84ab018c12a416180c205820b1c06102c50eb602483ac875701241d5406b80be01aa1f0c06507c10ea602483a8876301241d843af80920eba10ec0470439086602382188437011c10d4103808a040a07ec04501f903fe02280fe8203011408043df80ca0f7a12bc06304ad0f8e03283e28f0f1e9c3cc47858f4e1e123b0c7a70ec11bde3d986f68eff1ebc7bc40158f5e0052399c7af0f191cc639987308e4f1ccc393471d8e661c7237fc7330dfd1df63bf877c8edb1dfc3b647638efe1d8a3adc77f0eb51bf63bf86fc8eeb1e4c3c3474b8f261d2a35ec7b70d791ca639487748ecb1ca43b247538e521d4a3b9c7730f211e2e3b9878a8ee31e3c3b847378f621cda31cc79d0c711e563cd86388d7b1e5431c40158d7a0052793c0471e4d03ee02280fa9f6700bc02e4ef586623bd223bc65308ed11f6329847c88f3194c23c44758ca611d223dc65308f50b2e32a82ca9f6315fc01141998d761a3a0cbc1990d1a065a7b0c04705ae3d827d7c6030d631ad43584fad84f6024c11a86cf824e0b543674a1d8a3e28727d5c38306f53b3e0198ece8db300c436c4fa987063e9e21a840c823b027c08e80fa9f4b007c1d14fa3808a3d827d0c67f15a53e7e08380b89f3b074c1044f9b821a12a27ccc3b709513e5e125829c8db706cc25440898db602227c8c4d90acd1e7e1a288ee8dd310e42b346d9827e017236bc0430112010c36b86d90f5e1e7c36386e9009a3e4407d4f95887218b27c9c92d068624fa7c8c231059a089a7c7c7050d8d3e3626c855c9e4f09fc79347478f621d1a7c5c04301121b5c3d786c700a200141074f3781123cdc07e4f8580c23e127c4c03900fd3e1e16b86ce9f0b028c16b871e9f0700940364f818d961c3a7bfc0430755013e0218007009d3df601d80769ef7010c09080fc9d77151475d4f798dae022202ac04300a93dde04486d70f5e1b1c028420f841e08623cbc7b30f2e18e24acc34312b13dd60908091046a09ec3674f738086013a7b8c0430052013a7b7c1d3045d3cf61188f209e5f164411447078a8a10c22ffc6950bfe182c14e46cf80861b3c3b98707042e003c0028f2e8d9f010c36786ed1e793db60d882e48e731e7c39c4f6b83aa09da3a2c7290e893da601c826d1ecf07541024ebb811210c475d86d68dc7009c021809102f6013c37180c89ecb010c045806b009e3d8e36586d49ec3028c07d42538622094a7afc4430a32138a7aec51917e13d6e3dc87218f661c827acc27305313d5e1398f409e4b0224792804e9eab0edc25646c58d8a1d6a7a9c7b90ed31ecc3b44f519e721c3a3d2c7a70f491b7636e80889e9f1d8c3bf87be8eaf1ecc3ab4f4d854a0c527a5c6630a3e1a6a7a4c2a7068e0c523dac7b70f6a3c22371c6e30f621b227a3c14300b928ae515852114453d160d882e88e171ebc38547038f3e1c0a365c79f0d951c7e02280891e6e040a389c7b70e3d1c36386871305291b4e3d886d28e231c4414a4f41807201da799c7b10e191c060238f408dbf00ec03d46c3805e01da360c74501121b0c36f46bf8e021c1c35f86c10d8e1d0c7994f438db20222799cf3300a11cfe3cf873e9e83074410c4f3f81463cd279ec04d000603ea389c7b10e253cee018805c9e6b3cd40444f398f3e1ba279bc6e90f3e1b6279ac6db1d9203ea799c00707551b963d786e49e6301340448f259e4a1b1a795cf2b0e011cee3d787008de31ec437847058f5e1cea375c6eb0f1e1c12797c0fb009a3cb63728f2b8f5e1b1a794c6c10e0d083e38380890d821b72103c2070032083a793c1d1042d1c4604487111e4b1ebc36b4f23806e01da790c1d3044d3c7e0e982289e3b196434c8ea39d461a0278dc01b0042081278cc6b50c0a1ab278bc653071e143c23a4f1583ba077c32746c58d8a1eaa789c05b049d3c460de854a9e1f0c5431b84e29e1b043c1744f0b82be0612784c6590d351c663d987189e0f0ce406c8f058caa0aac1654f038606276a780cec700453bfe2a5843f0ef63bf63ac84629df700e41044ef98cca1a6a77bc653088e132c28880db08ed3bd632982ad01c20b2a779c44108c51e663cc86389de31be43acc7a70eb11d9e3b387b70de93bbe3b6877f0e493bb63aa8eeb8f6e1d9a774c7670f6e1e82773c4e31dcb18e43b587a70f313b8e2458ee18eaa1d7e3db875e8e371e9c38d4edf8cd612e407c848c9dbb14141f4840c9db71a0476cc5491daf1e943d3877a8b1f19442c74ed583ae3b4e0ea832c9da3075413582609d9f093402e4b7786e20fb25b7cb6f16ee16fc2e58b7896ef2dec2e08b7696df2dcc5b885c516dd3b36199832c9d971d04764c78f0dd53b1e0eb81d90c9d3b1605684589d87190c32484a69d8314742a64ebf814e03b275ec50b08293aee3d7874c9d730334255c1eb00451296255864509493ade1de84a49d6b0dac1ff83ec9d67080c0f780229d63144c757c33b0d1d3ab6289868e9d57076c13047838f661e0a754c50b0d1d3a9e326864504460ba2752c64d0c8a06ac0d682e69d471e84750c7b70f693a7e3248645044e16e274ece9d172e12cc5dd4e9d896e12f45c44e9b889611340114e99854e0d041894e9783b608ba74ac5191d27110c2704e9185f20c2c4b184b712bd25a617c830b12d1) (ReplayFast.packedGroup 6 0x40d627486b70fca1a7c39286fd1fea1f143b687ef00c201947f68f5f0fbe1f8477b9033861a1f0a817c0e720611a7e815869f0fcd40ae27486b5205317ac3f6500381ca11ea7fdc5770aea008a34fc4e90d6e1f9480187ab0efa1fbc7fd869f0fc614d43f084b70a2e1ad43f68549085210ac3ee83911db9400e27487ef1ff61a7c3f185350fc2197435b87e5096e1ad43f686810ba2172c18187c90fce07e43e9469f89d23fec34f86a10d6a1fb4341806100c640a42f785eb0f9a1f9c2b9864f0bc60a8412e90029ff713a43f786b70fca01840328ffb0fc640bc3ef8fed097a1dac3d2902aa05f3fec3f1902909d21fbc35b87e50d0a40bc3d1902b095e130c23b87c301c240c618187d2a05f40a427486b70fca1ad43f686850d06018403280630dee1da47fa84e71ebe17b42f785eb0f8a18dc3f087dd0f9a1f9c03a83190cde0e6c2b987db0826193c15d82b9040240b61f38022a0573fec3f1902909d21adc3f287ef0d6a1fb4343868305f21f5c338902b0c9e40b43ed834b0d66176c193502d80c201940318317063218dc31984e70d021da41aa87790c2e153a815c06100c60a841599002a05313a435b87e50fde1ad43f686870d0a0184032843d09ce1dac3b787690eb21bfc3bc8ff50bda17bc2f587c50fba1f343f3807520361f7c223839b0fc2105428c84b7204f10a42a4501b897a118c23080bb06fa068420a81b90852153a7fdc4e90d6e1f943429027087a193422784490fc21f7c2588ffb0fba0fa427d901b0df23fd40b387c4a03713a43f786870eb2118c181901a9ff713a435a8ffaa04f13a435a87ed0d0a404427b502582da1f6a80ec44909ed13a627487dd203a3fee2f687ec89d340743f684e90ede1c9c7fd87e50a16408e2f785eb0f9a1f9c7fb90218ca21a3a7fbc06100c60ccc19b8ff6a03b3fec3f285330c06407280bc3330d1d3fce27387e289d3405c7fd87e509d23fcc32286030d55401e0b384f89fe73fec3f284e91fe61abc80081ad09f2401c3f144e980c2019428b852b0a5e1f8c3f0844309d1405e3f68ffb0fca400480387e3202e403a80fc0c5031140767f986aaa03702ec80cc2cb0fa5405e7fd87e50a560fa427d84f70c8a40560d686aea0270fa43ee501187d2403e2f687dca00f3fec3f2900100c201947f684e509ce1f7c28b843d08861f8433784c709461574802c3bd08e9400603080650a0214248084ffba00a3fec392876d2002018403285110a0e40427fdd0070fce40147f9806100c6403c3e285130fba17b42fa87ed0f9a15cc30186ad0bc60cfc12e8ffaa01f401403080651fea1bd4775900f0fda17b43ee85050a1e40463f18fed0fbd403e0308063201e0cfc18b87db06961f5c17c87eea01f3fcc805c6030d59401e802806100ca17c43ee85050a26143c3f187c50fbe3fb43b786ff1fe940167f9806100c640143e2900b0fb6401c3f385eb0fda180c356833f062e1c9437e8ff4a00f402c3ed90050f8a018403186510d1e401c3e683370fa60a947fa8319201b1c4c37a50079fe6018403280630bea17bc3ee87ed0ae6180c2f086ab200e1ab2805cff320161f9c328868f06661f342f787ed0ae6180c2f1831b0d59402e2f585f30fda1f34301833304ba1a3c31e85e2a00b40143ed83350d1e18f432887e70bd617cc3f687cd0c06402612e85e2a00b3fcc030806500be018c80287e70be217ac2f987dd0fda1f34301833b00ea1aac356868f186e401e28b833f07d20c5c3f187250eda1392802d0050fbe018403280630ca21a3c19c833b0fa61f3415285f50bde0c643ee87ed0e4a15cc301876d0bc23fb41f487e2a00b194c347833b066a1f342f985ef0fce1fb42b986031da2178a801c3190fb5400637e8ff50f893ffe19a87da9ffb09741934ffb862e1f6a7fcc6030c493fde3ed87d3054a0c627fac06100be3fc27f9c7ef0ce20be43eb4ff1837e061a7f7c75908c20df41bf858f0fcd3fb622084e69fd7011c3a1873f1e523d0c00582189fd3005c1024fe78d1a10327f2c50509f93f8e369873c9fc30eac7efcf8f00a13f7632a865104153f6e2bc85e0805702341fb802b00d93f667c78f728bfb18442ca85fc8acb13642afc5650d0a157a7ebc2d701f53f5622785010a5213da7e9c2070672081c10482af0595023e047802b07f601b2387c27f03a20c4416b870e9f6316047d845a58b4a16ac3274f6186ea0dcc3274f2b9e56086210bc2d71ec21bac10b4fd18d8e014a7e7c7870ed613827e6c3cf02a91c3e38782569f9711042704fc9847201527e3c61f0d1d3f162b9858e9f87180c2f24fc18a1e1a3a7dfc6230d1d3ef630485790bcd3eee26484471e2d3ee61af83a89f6f086400983aa9f6b15cc2f34f8585aa3e8c375821a8d531aa430446e185aa3e8a064c6e101913e0e15283129eff3b1c10446e18dca1b827bcc48702053d9606881e700451e6e1b483ba8e1f1e6c3874f3b8b323ae61af83aa8f6f19bc35547b38722163a3d8c4350c591c3613c870d04a9065601c8275032a01da3d7c01d01620b2c106436f86de0db432747a7809a3cb47d1479d82923cea3cdc7031e4d0bae0908fa285c70b8c32382ea8bff109c2ff420f808e083a35fc0490d7d1e6606e8eb884a7018c129470788361c1a3c9c2851f091b8e05086e28f23017c7b2478f88323dfa3c6c05f1f05)) (q (ReplayFast.packedGroup 6 0x1e8475086f709d21fc432c806100ca017c7fb83190f9a1f142f781870fda06e421b85630a2e1a5c27285f70fc60fa47604fff889211ea18cc3191ffd1f6e04287daa0a70ab416550518a0a01d40b6819ea07f3fbc3d187210bea1f347fb81f5207e1f22827c39b08f54136087904b8cee12b23ebc4e90fe2196434d833f05f20c0c3eb87d320930aac80850478cee0b9a7f7cfef0fca0ff627487f107fa12bc18687c309a2135c3f087df0a3e10fc7e2837d1cb311843aa87571d423962822c3952087111c23c503f81020c1417d87d31e0a1f5a1fec3fd061a1f0c040805b2067056c807c1a502ad3fbe0408fef206641043ef900f0f8a40fc81b84c10f8541061ca847ca06f072c81b503fa0663fbc04084e90fe21964340830d0f86072c0ad86e900b61fb42e887c8a0671364819500f9fde408c328900f206540f60d4855ca01f1f7481b900f0dea1c4c2fa85ed0f9a1fb47fb90398d721a3a81bc08102b6016c1fe46e98d721ba27f7d0230fba020434685010a1a142480087e30f8a1f7c3b5876f0dfe3fbc25784b309821f843e1900f20621f2417d8155021e1f5a818c0812033016c0ad500f80c2017c0dc81869fdf1104040900f1fde03143259018a05f111c23b502387223f121fec30b0f9106262698474810302ec030805f010206243e283fd206102060409030a02319dc08782e681031bd403080810fc601947758fed0fbe038481943fd81021f8c05d80e701b21f7c3e184c1201d063e12e8ecc810302043f28501017613a43f8865900c2017c0c7843d0c7e112422787df0fc212cc23187550eba1d6c75087130dfe1eac0c486810f8a0c643ed83fd066a1a64347860d0d721fb20c7c0810fca140429684f909ee404c3f3865120221fb435c868f0346063a809c5f12025063e28080bb00c2017c343818f0ac61f140c486f50e26408c7fb87ed0f9a10dc2fa87dc9d8317cc3f386fb8ae617821fec33f09d21fc419a816d06520acc1a287d6863313a43f8806100c602161a18316810302ec27487f10cb2018402f8063010202143ef84bd201e1f8c37d8ec10ef21dec3bb86f70e421d5c3d28ea108c6119c340863706fa16240c4831907fa1f9c3e287db0a2e163c19a816d0d36192c19f83289d8302ec04080850fbe12f437d900f0fc6152428b8ec10f461bdc390875708c618dc1fe4f118a0a0fa427b43fd80c2017c031818906321f143ed850707f93b0627487f1010a1f7c25e80810a92147c3f085170a9e02ec37d900f0fc61964340902f0f863c44233837d206e40f43f3903901ba3b043e9503d86fa172c2e7837f0fda1f243ee843509a240ee02d83daa07340e40669030a073008c2bb858ea06f0df41f584f70a0a1f741bf87e7206b15d42c7502f861e06f417e83070f921f143eb87d30a0e19dc155865501c613dc32783791ec93c463ae86ff010a1f7c25e84e90fe202042a4851f0fc2145c05d86fb00c2017c76087d301b206243e24ec185e61f5c741c677021e1d2e26884a68df7403c3f184e90fe210f422784630fc21d5c28f8182810b020427487f1010a11242238ff30fc61f843b4851d096e060e3bc8548810b020405d806100ca017c0c1902f0f8a06f43e180e10fa6062437d86f50dfe1d2c77587811d0612bc2a184e501093a0e27487f10a920bcc28b851f0fae1f846b0c677021e132c25343fd82da13e20c1c0810176018402f818309d21fc4032805f0df61bfc3a587810a9e3b0425780858fc6140c78b84750fba0df41fe408181021f7c04284af096e1f842238f170fba17c43f38d5f8ae61a7e1ca858e8307060c81787c4810b02043ef84e90fe2017c0428e830fc61a7c28b851f0a8a1f846af8503089213e427b84711ac2068c6a54d61807e063420280789abf0184032805f00c635842648d5e8d3f02043ef902f0f8a3c4437a86ff1d421e0434f4f118176018402f81889d0713a43f8806100ca1474272876d0ed21efc72cc7790d3f1a7c2a54dfd8d0e18926afce591d06357c6fe8475006e02a40c684f51d3605dc12c8f229ac3017c237850f0a22357c01b8078810b02043ef842900ca017c1be808507b60f440188f1108ea3c5c281851116ee01e46b04f1186e6111c1dd408589d21fc404087df09921f8428f84d70f86021418387d31e22039c3e2408586fa02043ef84e90fe2018403287790ed202147f984750a0640ae3f190258a3a13927f9c06100ca10f42248ff2810b02043ef84d72065020621480bb097a403c3f180810ef21d5c233837d07f23b743ee4081817612f480787e3010202140df87c4a01f01840328fed200f110477ecefd0ed5021605d80850fb6151425e90070f721a7a803c06100c61c843ab84630c6e0c62042c5070a8a12f405d816d0d3e1ee43ab846308ce10f404284fc8d3f13a43f8865906aa1a6a042c3f92025020625e80bb09d21fc4030805f00c6152c28b851d0a3e1f8c3f0844f01021e8c37b87210eae062423187c50c6e141c18c902509f1020625e80bb09d21fc432c8081001a0004042806100be1a0434f81890f8a34fe28390068e6f0e4420a469f8df21d64233861707f2162421783810e6e1d3a274c4e90d6a1fb4807902b0fce13a435b87e50d3e1c9437e8ff50f8a1ad43f6868500c2019402f85ef0f9a01d481a87e307d23ed42098d3f04b60e2c1cf816b0045) (q (ReplayFast.packedGroup 6 0x18fc31d84aca1eb110423050f38eae1de42a750f18c0216da877c4590c9d35060c0817b1a8143b635a868ea1d7121c07e50d18a0a10427bac58f0c9211ea1d8c599046e09ec04b8feb0762003400990d09a0f0b5c7ba47298e521bba3c6c3ef0f191c0613f8700996f341c1fb8cb6a1d305b41598328a1cf1e8c3ab84669a93192432184a899bb195466e45bb850a3e1a2dbc5bb0c8616da69ecd3d1bd605fc6a44d3d830205ec69e4cd78cb21a5a660c3e90bc132fe03a8414995b0d0c7844cab99563304654817d197d32ae6558cad02fe335a655c18102f632aa7f0c013000a3f82872c0bb21c706e40a850e187de0e8a86fc33f0fdd437621f8460999b04ac66650db824632f26b4cccd023e3302375c1350262049c6b44103843a1bac08150d98f7e1df42a450018e621f02756c33b2001337619c8eac99b7336c11b8cdca1af08f41218e04a1ab09a414c4d8b8a0e1a3a662cd8b198a08f46c14ee18ae216e276fc43f21aa3b8476f50d581863fba027c6cd0e82013c1d450d38bba177c2d950d184f6083a35fc6bf0431433e05a80ab033503c607880eb0a2211d2866c01b00423a6c23c47398e721d22705ce1b046a382a865c80b06061fda864c36b07d9431e33886aca18b3c5411350c3866a3ab2860c4df02c542fe0518102a17b0de432750bb86120c044aa50b9861a218a802c52f0d6e131c2ae8447200a128a773cee7217220140618908a17302fc062887c9dcf213c47280c11511218643085c110bd1d9e153815f1dcd061e2718767030d4276034909ca16f181433686aaa16b196c34050b3888e42c633b864ea15f0eec1eb50ad8a1a158a855c6590d0142a61f48412a14f15c42c750a58cee128a851c51d09c1428619d807504ed427e1c38399004542760c58ef108c93e9600b8fa49e5700ec03f4f199e5601426e7c75f091934d63368f189a5f373c69a83f11a5d373e1f983f71b9d37266e482d51c8d426e3ca875b08c142663ad8794a12f016c0ab50958a261042849c4d708ed42462fb8698a11f016c26883b707ad42363008626a117016c0ac50898a12131c81746dd8ee61b726a3c4bf1de51c7638e875c9a77351c69d507f9b1a05fc6ac4d47a0fe35ec0bf8d469a7734ec6f350878a5e1582842c51d09c5420e6fb8e2502fa3562840c44f09f93d8e0128f731ec61e32362c6c508c535c63c387ba9a7735c40c08d3aa0ff05ec0be8d1aa0fb05fc6a5507b8cde1aba83cc1db045141de7b890759e5a03ea31ac1d3048e08a2317c62f0c6a122a0f0c1e103c6193a839c76920e31de42a5506f80f60cec03c506d8b3a0eba79bc0a31e6d37d670f817d1be941ae28280f4a0d30a147a15067893a0dcc1dd412982520402293c5410a4d355e1f883fb1aad41963308698a0c709a4830c1d504c1417600f90311d3603b267bd05d19ee08e471e505f8066017282ec241046608fc67747b58f6a1e8282dc3b300453f667ec83a8a0b334940948d0ea0af3d4c2714fdf88323f7c1d75055807a03c2828c5af045d01ae7b1806aa09f027c0518d109e6f011479b503f8082008a81bc6b70d5540c62bd902b8cea193a814c4250b2a0eaa812c2ab06720b2a809c32304c14006289807503413fde7fb900112aa173455d50018ba2172c4a74ff7958a254c2e78ab89feb0fc42a44ff39d421a5a6dac2d31b693fbe21f84b108c51fbe21f87ee9fab147c7c6cf4b1cb3152c3f8c77d0f7d1fbe2588f4b08c61d643dd47ed868a3be23f3c0d905951f962e786808fbf038416547dd8a121a3a3e2c50908e903d622784f881df03d400b80ee810302043f747c38b1e0df423044e98c92163a1fec44908e90c667688fb4810302043e287df06321f9c28784e8810302043e287df07fa12bc18c87e708fa0e3c274c5f10fb90ff63e287df07fa1e8c18c87e709d21fc432c86810b961fb43e187e5188b14243f1c4d30fc31ae43e4c439207a1ba23e1c3190fce0ff43d184e90fe2196434085cf0f921f143ef877901020c343e184d7206206e43eb87e30fb714742a547d78a06112423b47c587fa1e8c18c87e709d21fc432c85f10fba1f1434087db0fae16243f28c450fc11f1618c87e70bd61fb42f887dd00c2019402f84af097a130425987e50f861f8428586e9206e1f4c0dc87c50fc6061c3b38fec8faf0c643f383fd0f4613a43f886590d02173c3e487db0fca0c343e1805b0b961fb421a87b9010213443eb815707b2145c28e849d1e221f8a622c4e90fe2147c21f8e588fb70c643f383fd0f4613a43f886590d02172c3f684350f72142c35c86250bee1a5c18685171f1a1f0a3e9c3e91fa91f3628f8f4b09cb0d542a543fd8ed20c643f384e90fe2018403285f10fba0ff4800850520561f921fec72106321f9c2f987cd1fee17c43ee83fd0ed20204032805f1fde1f8c80984e50fbe1f6c3478655188a30dc3e98075018a1f123edc7211fee1bdc27487f100c2018c35c87e51fea1f1482887da89cb0c643f387690be21f7404084e49fdf13a43f8806100ca3fb481287df0fca194c81c44e59fe60e3c23d43fd863240a43f34319810213a47f787a30ed20ff43f29001207e1f7418c86b909ca1f8c2b983e91d8318242f044e580c201947f684e70fbe10f482743199fde1e8c3b483fd0fca4004328868f1fde1e8c390876907fa1f9481f87dd2002) (ReplayFast.packedGroup 6 0x208a8a6d27d22994a667448e2f0a8a3a3294bd27f064d4a560cd81ab02a9060e25b8182a527196432f865b1621060e7af851903054a4642a82f714bd4a3e15680e705954a369468aab0a322a7a946c51f0a3a2a4a8aad1550c9d4a2e186884ca5134a2442684bb15294a2626184b710914a1e19a8329034e066a942c5d10b922afa941c1ab02a14a06194927f85720aec011527d86060bbc1808864a4f70c0c939c2ef05fe25aa89ec44722793cfe0228f3e9eeb0e542888f7501ca49cc2c752798a3e12dc86c8cd6a4ef144406d927589ae11f2939c5110c9215dc2ba91d908f549c61819206a4df0e54853526d8ca2430a935c39b0b1d49a628f84b71d45499e0ae84e6a4cb0e6c853526385660d2c194526185660d2c1934eff89623bfa92fc41524bb1b0c1ea525b8cc217e428f8ff2a3a714748e952598a3e2efa92bc301112d495633a92538afa193a928c5210a3a2ef2428c30d10a1493e1858948a49b016c1ea524b8a422eda924c64b064d491e17789f2a48b19cc3275243807a11ea76cced921554906220923f887e2eca91ec6b50c4948ee1868856a4730a5c38352378ef21394784520b8446482a91ac2ff135d48ce02d83d8a4630c2c4ab522f8c7618f42d9521d8a164872916c6470c9616ca915c5f70c5148a62438d26a44f147c34b5225860623d2911c67505d1488636183daa347468c161521f8cee043c253521d886e157290dc673076e128a90cc1bf0376213290bc4350c49485622784a2a28b141c19a9144a17b0ddc85e52138d1a03d2908c4b3097a2eda907c2f9139d42468488624a41b10e4312520b8cea44fa904c03900f147d62c7820aa37746ec8fa8a8ea3770c0c8dd520785de2c0a8f9c5c1216925364a6830323e5481637f8731037e0ccc766832702ba0cfc7f8835b00ce0a2c13b520385de2b7a900c2ff131125161858944a3ff427c2c751fd88ae05d427c51fb869619c435751f9852e18b277fc51f1dfd47de1599030806b0f4401a83d8a3eb0bbc57451f385fe26e28f8c2ef11e947be1778afaa3db255417a8a5ea3d7110421f8baca3d30acc1a48326a3cf19643308bfea3cb0bfc46451e3835a0c9a8f0c07304ed460e0d19182a3bf19bc32751dd837e06ec44d51db9d3611d423b836b23b3034c01151d7860222a28eac6310d353b5e2a58ed70d01474e28f8baca007143c1ce9002a3a3068c2b041838ed2060a8e7c2ff139147361858946a3970bfc4e651c98036082a8e3c2f9161147160ae819ca3870c0445a51c188a2008a8dfc10f227546f633283450d3146ee17c8a50a3730be452a5193886e464a80dc5130f461eac3ab877d203546de186884ea36b0de48d9c36b0b1d46c633a82e4a35f114c01151ad8b8a42d28d5c6730b6546a61c890a6a34f17e42e28f1ca34b06ac17351a38c6e118a776ce951dda3fba8d0c2f914ad467e0df818aa00f401c851519d8cc217e434b519b86920b9a367c2850d9d2e0628e851f170146663428624a14711048514ee98882428c25e8ee92155465e01182bb232b114c32751938d7218928c8c521177125364a6830b1565463e1778af4a31b0c2c4a7518b861622e28c4c3031141461e7758776a30b1a1431651838d72158a8c0c343168d45fe85586810cba2a7a7c6c51f09620d0c0df8f8ca2fb0c0c5a3517b8eb61eac85550f3896203140df90f31fdd45e607b848ca2ef0c0c1778b0aa2eb0be44785173886a0e441ea51718606300a8b7c303180d45b61778b08a2d710cc2b15169924a03145d351678616254a8b2c5f920c9458e321858ea2c3418c314515f82aa0f340a8515d85f223628adc1c10fed35e66bc83531af545661e185b6a2af02a4079515585c619e252eca5d05f22b1243bc4b710ed454e0df8184a2a30e4c20a514f868e3d247adcf5b0d31318663085410a8e318a8a6c85505f221028a5c4bd09622a728a4c2f914c131866308545193d435e25e84bf10a93d960fb8f648f5f029c3d746c188461b02027c095009d1b3e11c86ce9c17435c70550bb889e3a0a834c04720d1149e20d85269fbf02547ef45fd884a17f210bc285042d42ce18690baa153141485450878ca642ca836c42520d93e5635b90868e0f1ae47ca42538502094a371c0990e0d04b609686e28f2300943c841898a12062265fc513197d401633790048fcf0ce43f3411d808a047289cc2ad227142de35a90b6a28f00e4106514582da450e27c864d065945062158548a27f0acc172513d899211d289dc4d1094944e61988326a26f007400b820a8457074c11551358c9616e2899c1210b753cb67968f72a2631934174512f855a0cc4194512d848e3c827f0c35f07591afe7f086bea25714d407a51298d6e1aba893c03d01e544963ab8462a0ff0c341818842a0fb41fc6fb4d419a8241f46f651238dd6334408f8cc8a243142423b511f8cce19743318c0aa23b1bac0958cbd826632f288dc2730535446633a91178ae216ca88ac24d0539444e06287eea2232e8c1bf8b7880d70094035510f8a8e10c2886c031014e04fc076510b83aa0822884c44909f1441e2be80229d471964751869680d7022c035804ca20b15fc1f385e0a207143419d9038a2030b8416d8f150c9e0de401150ff9992049c6b650fd896a12e425d8b988d83018402484810d823ee287dc513034143e6287847aa1ef)))) (q (q (ReplayFast.packedGroup 6 0x428a9f2c20527c7074c78653e186724e540d05031855640c29efc52901e94f7619a9386a7b718042f146338c661a6a8cac67323294f6617a89f2a7af06bc0da8328a7ab1a1c31349e5868a0d0c4f253d386860c529e8d24f216129861a08a60a79f05ac9ae50b1889e42c29e6c5730c02418c2f153938ae64e4c9e5c0410b1d4b3e32581d7259d43fe87f8131023e33427f4c01d1fd14f261b58022a78f027c07e53c586ee0fb29e1c47b2783193416541998ae606629dfc65127664b36328939b25994d3688f934ca73b0ce49ce53bd84523c329ddc4871e6d4ee65a8834116294ede2b993b58bce07549cb53b3855642c2998c30b061a20924b6c30b05f225b291fd331247e2e42943c0d302d24a1a9ceceb327224e729d8c675249e193a9d7cb3f0a3e2cda9d6c36927214eae4b6834112f525661a28958a7532a749d3c2ff13494e96230843f1ed9473618191cca7470d0c59653a185d24e7e059864ea73b0344165539b8cee46529ccc30312514e5e13085e6a72b034401153938ae63d9c2f35391855e0ac4011524f856a493a51bc1b302b128b60838152944b28dc5168519144906660cc85e2a49f0adc0114b4b9cca33f411a8e488d3b1a5c34e866106862d2a7b6c303249d2ece7b682e89703147c5d948939702224a4a1c3030616250a8f6c53d02cf059c0e2819aa39747b418191caa71f19dc22982b70c9d4e367368e8106ae38c29c5c9610a3a258a9c4c5111d36008c0698476a70f143481c5385838a06829c1c10b02a54e0634e906517c214745f9537f838a06da9bec07521294dee1778ad2a6f3043c1715377a14a19dc9bac64d05c9470e8e1923b860648ea7adc3431eb60c5a9b9c4bd15954dc60e5855ea6df4a4c340536d86a60d5470b536b86860c4a731c34110dd224e5c185211719221644288930a42221a448c8990a32224270cce1906a60d647134e199cc60d5470c534b8cf2193a94dd34b21664a6a408d0b3061620429b4d36905ea0bdc411536990ca0c244b55367861a0be41858812a6cb265c17f8a8ea5af0d141a18ad299ef045c8254ce799ee0914120823b19cd250696b894105ee20429afc0ab015a193a99ac659266948c615b82e4a3db48c456351558a26104a867cea50339066619d85730ca2179c2c7836b008207d40f681990c0208a48f683ed0a0e008c0b5845709f214dc0da81b30352433c8aa51ed8676144c7e390a0833315cc0fa858f0bce4d7c19d865123da141c0cc51ed86d647b41f6536383660b8a9b0c2e323654d7e2b985e706761944286868f0d7207d40f6820123da163c1b583ed0a1a059c296802326bb115c27c52738cb62f228f6c29d214146ce95291eca2870cec12e91b302da141c8a1926d836a0caa8d9c57304ba179c93691b307d947b693991eca6b72b141498954a4db15cc12e85e324da428430f81f505394a9618192a495270c0c549535989762202507ca0f096613044184a0f941e12ec417535787660f6225aca19144612d441e5355895206cc25153538cb219745e64abf8b82172c55f514d861a45329a8c16d09f94d3e3228474a69b19845e3534ba16621528e1d1c3158d4d260e58566a68f071c2b353458606274a848c6590f7242429a1c30d10594d061db84cd07ad279e17c89e6a67f19d42da533d89b21ba299dc301151d4ce602d84d907b54cde3318f4f0d2d4cd6331866515e9415e33185210886415c34b4f9188663e42999c5f313c14cc6220844317154cbe44d84bb176d4cae25b932a9df7075477d532d86062af2995c4c311114ca618688aaa64f4844992c4b71709424e06d9092a64701ec0ce53218602228298fc673263b193c883c57b220d3e9e1c78fa6a63715f411085b8a633495401153178982206a98ac38908f53d3e7a7848ca6270be44145291861a209a6e7cdcf0f4149f693e9290a4af495c5544ff58ef63fd2988c4c9205d4c3e0f381f700454c3633a82230af60ed42dc530b85f22582984c2f912b945261819148a60f0c0c5485305958e0bbc58a4f0d8cee3c32981c45120614c0628e90851ea63be297fc30315594bf6186889aa5f70be44f752f985f20c0c52c52f786062a2297ad2071565483e181920ea3730c0c8dc52f380b60f5a978c1b5216d480e9018a7ea5df47bc55452ed85f227c2975c09b0c2a09f438849b58b82173c4da52e986062a1a973c4c10966221a972c75f0f414b8e17c82f711054b8633582a30f29426684c8464a5bf198c221852120ae1a6a87dc07121f54b76151866b0f0d4b6e28b8e599cb21a6a96cd00106b52ec628e851f1761287628e8a1c910b147428f8884a5af0c0417782ff10254a3e19a928ea5ab0e3c93b52d380421162968c62d1d9e0f52967c58f00820812966c4511d654b2e185895aa59302cc08c51df88a2477a963c45107660dea962c2ad0fcd4b0e228864ea583147422082ad097a4afc3b587bb210a3c240ae833f225d4afe3ac92b708c54af61569139257706b419652b99dd6138a95bc0bb05954ad63b5875921e9467628f919ca56700ec0cf52b185de2bf2957c1d30b714ab61c8840c8e6b005439a8380a5570edc8d552a98cea0edc2dc52a78882138a815c6510ae240aa842c44121094a9617c830b12814a8e57482f1132d4a8618282f312b94a7e5eb844117314a760ad914d223b4474891529b85fe) (ReplayFast.packedGroup 6 0x19443298b850b9e2632442c8851122228a9bac4c9094d3e862bc85e29e9f097412f82089e5315e430385e29e4f4d7c0114ee39fca3b6e0d784f69cbf181c2d94e558a1e0e6c23a4e4da736008a725c66f0a761aba724c66d0c0e16d2720c4470cee043c2544e3d8ca6140c3474e378cba146476d4e218cc63d3c34d4e1f887e198c7a5851f09623d3a39cc4d508f90e061b083e10e720e02017c02f00f5386601c807a9ac3111c6b04e13a1121424263803f08e9383e86e843f1dc538361a382a70625381e12e81af065538162bc93da9be702a405684f89be3144423d4deb8c023f6a147c2d1051d37a63458689033534e640582f90ff11b060c0817b1a710ec632a864e851f0a1410d40f1836600cc09f83c5079e1b641248ecf0796069407883b106b20d5473242818c8a4dd2078c0f105024db433f8139111e0d6470c83550902397a140c0f1014e04641478e1926da19fc2408280851f384c1a98e208503223c1808a9d261e07e4155930d17860b945e385bf0c8a190c3388bcb06f62f3c21c83eb170103c6053847f26ee06ac70c8e4101e20a041d8828f1c1a0d4c707428f846249f40f8912f051e38141a98e06851f09fc6f48de71c3e38447128e210cfe1b042cc828f148537a61688f270e121d146f88deb288637a26f8c2d106223e849b643b19c360d4c714428181e24ddc23f8231076249f4987835d1be637c47258e371c9a38f47248e510502025c3604df39be639541aa8e769cab108c1d487430e7e3ca4a308e571caa025c8345461808e09fc7938f4305a2025c7324df380c601846f943b1a6ee0ec2078c1d50046114407881f1225e0982720c6732636518401143b188fe49f498781e703e244bc2288261094619cc7208355290239cc73084230761520633f8139115e0d642cc8e5e9c830d547208e3f1c7237bc71a8e45012e09e43604051811601426bec50f08f935ce6b98d1e9adf35bc68a4d779a4a35d40be8d7e9ae735f40be8d729adf35bc0be8d768b8f270c2e389bf139216fc4e249c3a902270c4de85c51375270e2e085cb138552062e485cf0ba22ff22e3d4811806171c5ff54818b8617346044d51846a3542a3fc24300a933460918135027233420f0c1e104c151f61b1841f075551ee2699120a8f30a9c18a50db825e06e437590da8e1f346c6878d111a2a1c3c68b547785e61fdaa16c2d5285947d601991f490932134424851f10ad51d60ed82269fd706940cd420f97d62e6c25e8bfe80270dc41dd400d9fd60eac0068013041d245ea3a89170376228aa3ac1c1037e2032a39c427083a1522a38c3e91fc951be280852b09f151b60538118a8d70be41818a4ea8d302ec0ad5467821e05629a2c5190a95281e5058a072689517620b842ea68701041064a079416281c4f351bda722008c06682caa00340048de4a079416281ca2e9342940f24bc5058a07268551862bd83b90b71281e2e49461140d519621f84b322f6118aa31c2ab27c74f8c9de54618cea0aac2e78a05214e0e1c7598107019a0b9c0d3915ea8bf038426b8478a8bb282c15581f9140a1704503867504464c34174945b820e4c3aa2cc0e7204935c66b8869aa8af193432384a6941f283c41a84bd105d284650c8a35097e20f2507c4c30982284225aca0f096940c632a9030a8ab143c20a54538af216d2a28c68d08ed513e1f584f6a3630aac8d8544d88a612a2a25c5af07ad512626c9370a88f0a9c7f883410dea1c4c18a544580824f22777ceef09c502be94080af00454ff658782ef15813dde0218f7682c3092479040a1804e02840bd809102c24ff47b9544388463ee2a20c41f06c60ea20f1c26103c61782200c40100f2006c1f6543f8ae6178aa1ec6030c4d50ee30185e2a213140c88454398af24022a1bc08b004a1e9aa1ac6470c8a13e43468328888b027c222848ca8670cd4194543182be3d7a849c51121250296052809f08c550be21f848aa85b0b4c7204db785a60b446db542b8c96190c1745429854a1af2362c6c50d01509e30186faa84b1d5c86e4ffd86663ff2a11c25d22715086804825d2491507e2d78228a7bf082c10493cf866e3c128aac07522a94d4628393509f4f143c7d3505d8a024f7a829c507279d4016198905287fb140c1fe4fd98a12401279ac02120b917fe14485fe809f011479a40118242013c7648f7b0022000c7ec4f3780c23cdaa0ec0331e01506e2a487f10d354bc69788d34a833163c0f4909ea8270384a095417866e1a3aa0ac5330ac5504e26a9120a8231adc3474ef1888203042318ef11e15503e0df854aa81b016c08784d102ad1ed63da90aa9df3147477c53478d724d1aa05c1151a914e6e927939aa81319dc93e5407820e0ba290fc10f243e1934823540584920ba279cc6450c8e02e2379c6f31e7242faa01c575071a163a9b6d36d1cc20d6471251a1a4e2468293ed14d24f94a0e9418196a803091c17153ff8c96190c17353fd8de21b229a6c65926994fee2d6864ea7f3145c2b04859868621629fbc1a702a14fd633a85b8a50f49fc94353f3821a05629f8c1a7035a0672943c511250e008a9f7c43f266d4fb60d0819d015241525c0d25117022f5a9f5c1a7032d4fa6011816925014f9e228837aa5870acc786529b8cee4b0a939d11f24e5204694d830310214e76101939ca403480453f52b5a56a)) (q (ReplayFast.packedGroup 6 0x2848938c2498bf0fc4a2e4c479dfa0a5c13180290ca619546c18f730f221b240bc81810da6449c0478c468dab00a432a8c5f1eb230ac04786d50d9642cc7b954b38c4218f4a58c2690bc552be1818950a95b0a1c11e8f8aa9571b340295453834605426c3c63b0c8219546c352cf890a120462850db835a02e282bcbc70b9e268277ec2970caa194489b4e0b834e0b9a6e4c2e7236536de010801b1fb9361e17491b29b0719548594d5382e644ba6a8c60128a5353e6db8dc899b7478c7664cbb8392157a658c1c90ac132be65d8cdb196208dc6574cdb847a090c6a74cbb9aa6354465d4ccb9c16336c6724cc3a59e081a460c8c1198513862208efd09c133161a18345159923060e081bb1181330e40d81bf0fe508d66628cc3199608d46c34cc39b0608dc6614b2f95d60d045974d6982be415a375c6eb21b635a2201c40309d64322906c1bf1e1518162b886050cda48342d954a9877a163aa53c50d03964cf26bbc43f0966118a6a0cd411aed1ba626986e889d30e542748188a94b0e5489e54a380ba0f6aa50c6b5242d483635a90a7077a18926c1c23d0486360a6f2c6b9241935ce111824e9a8b35140bf8de49a0b16646824d4382fe350a69ecd3d1ae544d6323913487bf0d8c20f83f707bd1d2622384c709510f7e1ef87490e7e0eaa72fc66d0af2397aa4fc44f09fd47e634391f8a93b10547ab87b0a937033c08484cb02ad494e3369252a93311547715497804605d49405495803e097415d8fb51d9a05d41f65493a00a00f47a754918bd62f2aa47c5f31079523660983591829522e450842b10e9127e24f8a8ea90b51044545469899a14a42ae53a7861a0c0c42752a38d0618b2950c5c1115931963288655157e2adc2e28ab891470c0c9d3449f86fe29fa22fc4af08be520424f48918ca6195444892a3151d224632992a10ca6195452882fb128d127e45188910caa127c632894d097a4e9a632c6530caa319454152b3812a024c63948bf813e03fa451d2b3112212bc3208655114646cc45f90109147117c95981cb112219547b688a2a68f19548d9445fa56612bc05d845f02b531968a58a9488bf4acc44884af017619540aa845f093e043c8d9449f8ca619544c68b8b060a2a0a22fc45f093e31941e58c8a98cb127c6328891095e1a2434186550ace326c2a3894ca5672244773c655102122469a380bb093e2244773845f290a030c0638303111e4acca4554418bd622ca959c231095e1a243458c8b2902068463285470a86326c652946907964acc6498c23192e014c7c79440a91712bc45087c9116619442f588a8a90b12bc328865521ae521455d8ab30f92521e2f58ac4a90b195486b84af0ca21304a43884ea68f22443298655268e5212a44c2970f614d1e448865302660c0c4414ee78266224432986550ca23b9c2579347108e435ca43c84d0bd61f2442953479122521c0628303268d521e32a90caa90b04cc4235483880a0e8aa34c3bd19154ace20286890ca21a2c329836b21920e8c27992b2a8c30c0c54a48a38caa228a9edc5eb25f14dde2f585ed16b5314e0e49460917f1a2434181c9036a1582451ca9d0ca62e2c062890e9123127c08d823100b6308c01380530d8e1b9444881a5278e314a448c05b095e51a224fc8a3112222fc9bb84af0c7618fc9aa86412906127c0da82ed27b5520e257863b0c7e129c08b93daa90318ec31f81a9034a129aa30c5310ac14ddea30937690ff2e54261887ea8c3087c9edc65524f94dde25794810c76190431f822f022e129c9a4c1b5208d4d1e3298655151e220c05f890a913b12f4260889ca3db242c06188ea9f3712f4260889e98c317c456f49558be229fa4a4c5bf124122fe4518891095e18ec31f88bf021a129a45fc8bf00b602ec24f8156917f18ec31f8f9a9147224425780bb0ca6195433f8a9d1716030c062888f121e016c0e2815a8f931a2434187c8912312bc34486510caa228c448895518c225244d2899f018a12f42e588bf133a4d1c4d14c61895e02ec34486510d1619549a48a9d178603142e185cd121e2f1c5e592f1179e4ddc5de93db038a47b46308167170232629edc43516be19442f88bc2a6ef1a249a3c439268d4d2625786890ca21a0c25e85d10b9e2edc3e48bc092ab22449a489549123194c4488b8aa693194432a9349153a030c44753498b9e37a6260888892ab194c40c898d09822692451c4af0ca2228c9bb8955097a13049a48de9103a1704a40881ea693228c3288655269203144a794810b8225429a4c65111861704a4088c49bd31a243418de9269219444d993db136937a632893db0b8e10e44da89b292ab4ddc25788a3017619544aa80c3018a208c6f488c8a88717c44c45377895e228c9bb85c30b9e510ca3094818c760edc31f9354a8c3195445780c31581510e45185c30b9e02ec32a93db158203144908de98c7618fc08681c51bd2129a9edc63b0c7e0edc7cd5377a6ee194432a939b85fe2aea6f4c1af1bd14dde2e4939b26ee17243288653076e14c41075377895e1a2432886830ca60edc10793770ab94e6e31f863b095e4d529bbc6510ca6083c21c85c69147194431d86530c7e4e6c9bb8b9f0b92228c9aa53778c76194c31f85c30b9e4ddc5d1539b8ca218ec329863f1322265c2e0899326ef0edc9aa48a38ca2194c1db8b9a9123) (q (ReplayFast.packedGroup 6 0x344a77ec36f207d398e2cc8d289b6f0d6468c4765836a48a22a0c1d3049208a2262c3531a350e9e1d38d25029e3b3a1d3cf191cc63bf41d381a51a1e06a469385411b6e1bbc33f812b0eca131277ec4191dfa0eba78cc4191cc60ea477ec485034a343a731c7411d9236de0d481a7034a349c68d81a31a1e413c1698f788863026c30d84309b2706a46934c4182160b9a5a6c3c51a3d28062cb94ad0002002c78c474b9a1e41647c344a186360cec13044918ce21ad41a5900a804f16bc01383bb00263102013c027036a069c24884cd0872157a248c3b309421924248844f08a6179c5bb874b03a6008a3c2c7ff100612f4405474b886a00641c9941f00b20f6a2d1cf050ad300f407644a18b5e009c0d881b5076636dc16f84a1069e0d2416c81ad034e0cfc2fb83a5042231543a584af077e0f0c7e28d9303a618d4a0f862d25461a1434384990ad217642068e6303e207dc782807b27c202ec2d18917141a2d3445545a39b921ee43dd87851402479c2d18bff1dcf0c344524a019402232a731d1c31b921eec3c288450be2479c2d18ab706022292422c84506020c3453f4dc98d3219649c04d9389fe03d42ec86892161351e41b85f510e528362f98a0c999b45bc55e4b4d923e2e845a48ef117bd28063ab85f30be227fc5018d47140128362f88a0c919717cc2f8882c8943111c9ba44938982130c5c9414789a2422a013c5af028e0dc400985d90926009c34186850d0e1ae430f861d1196045c83384a11e2a41424b7c999068625ba593c343164d2b465a6834116212b3e5868341169127f61a28343159d27d61a2834315a1126624c84910c9d27964f289f5068227f2465c5af00260dc446581a9034603d45bb8ccd1edd2cbe6358b2f1b0e12fc2608bfa9b0f398c42c4ccd8cee411c633864d03ba0aac1c9874b082a07340379146919716bc00983711b0e36dc8238c671b2607741558ccd283e0efc26884c9007200f40f993ed082a1bac4228d790bea232a6dbc5af1edd361e2d7801306e2361c7b78d93a08e319c0ee8059283d361e2d7801306e23dbc8238c670556333426884c9007200f49f686eb219606fc8c4884c999b0f6ca2b83930a6e2dda42cc85910cd08b61168ce1024e36ba116c13b1999009e2d78147002608b40138019045e045c1559046804f16bc0a38013045a009c7b74cdba5ae4ee2635d2d7068633141a29372988f0be4582402786e24e4401344938b1e0e646358f6e845b124c116425384a63d4485f422d828e0dc42d78013045a045ca0f801918cd28461998cda892716bc0a3801306e2311c0d981a9092614dc5bb84350f62092c0ac83db0726319c93e4a0f941e28426c1c86110c9321ea2b9046988f051c2d78c4716ee18d43d84c6b822e319e927904698bf04340ab4c478b5e051c009844f188e18b41e18f6f18ab045c467c677094d232e62a8c5f119e030c4654c5f817e03044ea4c55905e1fd40628826988f16bc31a4c438d6a392a0a3c5af028e0eec620c3750bcd30f6289840c908b21d41818844985730ac6c983f71a4530ae1fd83f11a41095e1888256828f16bc2f3864b03be08bc013c117208d00966158025028e009c60945bb86be40a20a3c1b9052e051c6158ee702a20a5c9a385bb0c6a089401e8fdc98570a5c2dd80331869051e61585bb004a0a5c0a3934705ba0d5460b4c2b8b7606e414b8c3d1dce30ac0aa8031186930f60dc82971dce30ac0ac4c358ca219540e9820a985f507c616c5af00420eea2ddc5bb18570a5c7738655021646ca612c4b126c9051e32a814710211e4624281008c7b106488745bb852e361a013c297034a009a045c10b02b1012e181894e804f069c31d86410caa3722012c025012a0a5c13982691b6e009c305808b1dce046c02585bb186a3dc43688753085e106c31e45bb811609cc3288655052e010410581d3185a0094773811b012a009c61f81a5034e08f461385bb1865012e328865307de012c0e7c0410745012e214804b07aa0f6c2688e050775022e01282971b6e19540138efd0ca6098c04581cf07f63b9c08d879102f2449c621817f034631520e7c0950caa073a045c0950ca2194c32a804107460fbc0e74025852e09cc6db86510ca6098c6c1802500820e8c1f78435187201460458f62804b09cc0138051004a30e43108c41084e18f60d48c3c80a309cc134863d00a230e431085e280a3022c14b827304d2010c0128c39185e30d43108063005231041418ee702363c92012c02504d218f41318e050bc618d43108c67193631ac0e8827f047a09547c080508dab00dc07940a18076194432986d4804f0a5c013809101163d646154027814252cc3288653052e098c0138c871eb201046c18c391b6e43847b1402781423bf43298655052e098c139802718b630d46c1879102f206048938c42804f0a5c6db86510ca61954131804107460fbc0138c2b039f42cc7b140278ca2195414b80410416074c0e7865304d236dc1d183ef1dfa098c6c18c47224e3d8c6178c2d184a09fc0138f730d8e1c2c12a4c478d121a2c1318179033a1e446168c470ea21b2c7e44c478c161b8c0d78c3c985300fc07946d586d6520a050c27304c60a5ca5986d500520df477e86890d16194c32a860b082a311c61c8d831b6e3dcc36887530dc630f462f8c3707da13742798c29033a) (ReplayFast.packedGroup 6 0x2640018d15050a398c005400f800a348c20c80031a2a040c0d181a9034e32a46888d271a3602542438792801b0014691841900063454242800d1a26040c0d181a71952344468d80950f2500360028d23083202642a3800d0dde1d4c21685ed0c7900160018d151a5208ec002400d824a000c68a8791074e0132002c00f1a52001465480031a2a003468781b11a36053c147400d812e00146548143001a346407b81551d9d025e00283cf1951003e38487451a52001465480031a2a0f3c1e283cb1a4a347c68e85991fc21204242800f1a4d003669480051952050c68980031a2a08dc13d8097079e0f141e58d251a3e34742cc835f001a086421187091a4e1d140d983ad090a343a0a7c5991699003e0d98d0e800b34a40018d15047a003c0488d13034a068c0d38d0f1a22346c16b8f7905d6085c76480052955003e00780031a2a08f40a78d1f0b3200341428d1b084e04041d3414f9ef2053a213c1a70362344c0908d0e829f109c6908065001e010c692814f1ee21d920a7c0650006345436386cb0dca41a468d81b1035a343c3708d108087000c68a823d029e349c02a86c70d961b948348d1b036206b468784830085109e0018d15047a003c1e183bd1a3a00a40438d2b0436095e13f85dd1a2d086e09b80031a2a011c79880611a2206ac0d6821a810f08f41438a00810715e42ee85b4801f000c68a823d010e34ac041814f1a4e108c68f800f0d8e01541e18136829f000c68a81b3036a06a4687814f1a35021e0418087000634542138f631a4e06cc0da821b8e96346a10cc087000634542cc84230436349c0d981b51a1e013616b8d1a801f1cec37280870006345402685910e02086410d8d17001e095c68782d71a36069c0da8d131a4e3dec24183c31a49095e0d98d27084204a62ee8d20809b1b943858083000634540948d1b009a349c0d981a91a1e053e8998d128253069c0d881ad036a344c687904f1a4e3dec210847f00263482026c083010e000c68a84211a420f0c3a581ab1a22177468b81d104ad000e02680031a26050c0d28f731951000e0018f2f026a013602686e50252346c78c81a5029e0baa10ecd13028632a2094c04d0dca04a400181b1035a0e9c687904f1a3e087407e8d2b0e8241421d3c1b1035a06d4687904f21d6349a026c0030d8e0e9c0268ca8874f34a40018283048e3462141c09328fd04a600181291952091c68c8d2901260a0c363947e850704a40018ca9048e3464166828285d706940d18d0f1f463442141c6e5098a092e0d381b1035a344c1758d0e8253000c026c1430496344a001c6d7009a3d64001404d82c2050c68981d31b6d000e68783a719523de4026809100063494387812902033b243668054809b344c0d38d1b0352349c0d18d1103a608a411381010b220b346958fa3084e0a243768f470ee6024c2ff4003995204840018d2b03a60402021d04f01f9000e654812101223d8c7ac80430002000c027827d05063d4468c8d931a2d010e09083a71eb20244021804d001241d2021cf7900860e9c0488f590f4e3cc46888289035a346a387cd2509063e1a1d3cf8102c23e0438783a71a1d1c3e79e8f810a82089407b8d290e1e090468c4f819a52091465441018452507c68f8227059a16447c08d2708461b5c687848702011b5e0d881a50dad3e1e6938f81836a3e026dbc70f1b6d3e060d486d79ea2344a080c1010dde1d1436b41379a4a416409b81a51a253de609a8d13034a3dce0938d0e9ec7109420e8f631a3d17fe2ff8d188daf121c1d7421d843a069c68986d702423cbe1258ca8843b346c10e8ca9024e32a468d82891ea2344c0d181a91a22349c21382471e8e024c68c46d78496074c36b424b849636da36bc1b51a4e109c0d68d1100c2413c65480911e5e4eec36b8d1e9eb30b3479042eb85d634427a3c0a300c20b4c0274f2f85060a2413e8d171a3634646c9d12d0692418a36bc0611e6e1b5c24180291a4a1d961df8d1c8e831d942d787408ecb11fc01083bb0e831d9468f471f8b5e0eea387cd0f0286092c16682290b2200cc02e811b02aa457c1e783c71a3a348c68f835f08320eac3a08ec91f4604046888487035e349a2eac7530ddd0e9e0a18d1305ba3d420a1c1030492050a0a7c2d31a1d050e69483a7029e34940d38d1b0cfe050c0d28d0f05a625aa0a1c2cd0286347c69483a7029e3494081803303a63d1c9ef8d0f0b063d64376878b1e5e17521d3c1431a3e040c69482310482346401981d30c6a44b41d393df1a460f2c85341438e1e050c08181a71a52090468c80330c6a44b42d882e7076a493a0a1c2310286417a387c1a51b261c3c081871f03a6507a38fc103034e087468d470f8206069c68d870f043b092c10e470f9a56069c68d86950a2e343c0a78d250906053c08181a703a608a411385b10d66321c4d34253878e347a081c2530462040c0d281a703461c3a2eac67f0ba9094e129871f1a31053e0a7905e84a734a412983cf1a460f1c1d38d1e84a7345469281a91a4e069468784830532098c08181a71a2e346c0d181d105ae094c6884f638786348a7acc4850256040238fc1a70989040e0d38d1b020608761a98d188207093486a400b808a0b5c0058f430e3e1c0c007821c8017002400581029d77106c75d4f5186aa346a792c24507563e3c02a4f1986aa))))) (q (q (q (ReplayFast.packedGroup 6 0xaac966469d99ae1a727acc33527d13d4615b93a0883b10749754f478a22476a3d7c0170f5d3cf632a93b29e7719649394f37a6ce4da2798c50b1f21059e28381669e5f0ad492a4f2da3724bba780c03d1e013c6e1708f609e3319148984f0f8a1610cc9564f098d724872764c0e1042d3aee1a786ae9d73144406d84d720811f0e21e86490f85398e05d91529b9f147ca0d4dcd86862e0a6dbc39b2806163c32485771be2400c8ec47f18fe2503a39ac56b0ade1cd2192c32523c249fa6d8c3550dc5364e1ed879b07b11d1621e9179043900463a280109b1311248494d8581be0e5c23c4d7f9ff6163a6bec1c1097e152a695c38508e934a66e786809a4f142ca084d258ce2498c159834b2349348e0e590ac8a8b194c2a24d218352159a68fc2c901dd34760628466830b03140c24d1b8ace0f2c0a94a5d94ba346617783031625345e8a493049a2b46f406e8f049a2714e468984fb09ee06b432286b29a271a140014d118a6e34fa687c6071fb5341e338834f05c902c605882bc9a0310e426d4cff87d23b8c22b80ed007e00dc8544ce38a1e11d2669cfe9224d334615282c28087010c1744cc982be06ec1a08f0b201a51e265ec44b195311347594c5382be51e2615c2ab277d2f9e17f893c97ab043c78d83af249e4f9220dc33f08352f4e29a8baf889e3c420e1cf0501ba3e7208ec43f0962198c28f8f4b1c3e2e0c3f7941b0f7604740e187610dde122c3a98419085d2e0e2588fd496c704943249470969b0d0c7a54a01840e3dac10549059f62179a44ec64b056e0ad48ff46398ad6199c31c487f88920fa4771487b8ae60494854803904da01da43bc8cf214a045482d48599e121f763dc87a78e421da478747939b1a36246b68cc91afe341c6c247919db605da1f9cd0107e633fa3bfcd2f1b991dce00c801d01d91dc607180d1220d1d9601e8039033d1d4605691c08e9f142407084770e9b112c226930e8e970aac81893188e830ecc33b84470ca60e5c1e0924f29363c3478a80228e773b6c840471186062ad2387c45708aa3aca385c6552722193a384c4d11f311c0e8d092f48e034b5c58a46ed8bea17c451346e38a3a41cc27146e197022fea36bc02104c11b3e1f48fc28d9b165424546bf8b02049231ec01d002e08222ffc4d125e5151e35c8ea88a8b1ae43ee45279bd638145bb90d28a4750640fd8ffa898b042c159919a89031804a1c4431873a43e2216c601086a485c213c6850829106e128831287c31a1c3468c52875f00f40198156875b008c06693de874f0aac7864361876e3b821afc01f003603aa175c0c10186238a16dc2db120a02fc54242db8182030c4704285a1fa0a1426084c317050b5e44e887e851f092482f4285a1fa0a145de428788663af2142d0fd097e2e2a13fcb630be22f6a12bc5191799094e5d7851f17a5092e5ea8bb117cd08ee11d88a1110612c4447423b84764b9c43d423b897a21da116c22d1b62049c671422d826a048c669421d8c8a1934173405f80be09e41328710843733441164219888e395210bc4cb205d085628282138caa505a0eec38f1af9053e12f909f1f89050e2e7899c826f0f2c767862c825309742f3412587d2179a090c685020701dc209410197021a5a07ec64b0c860b9204bd0ff025604ec65e408990b20d146c34087835a4faa032c6210535013e20286de809b074c77e40439e2a08a2014c27b0832166421887510e7e1c0c7db401188323ae2007c1dd05b608ba006c0b5016e002e2d485b10c9d002622990da800b169c9fd40038d56190c2f04001800a348c000841b1f0d00060028d23001e004468980031a3606c40d681b51a1e413c693854502460004692848301fa1bbc3a986e30bda10b2000c0011952002c129400380223c62000c0111a260014691800f0006345400680610002002468881ab035a343c68d81211e5a3f5a006c0051a46003c00680031a2a34a411e8f8b050a346c0d881ad084e343c68880550d8e1b943704011800a348c00780031a2a040c0d281a71952343c3678d1a801f025404c821c801b16440058d1f000a348c0018d15001e32a40a18d1307820f1c6948d1d1a4a165c2a38d2b001a002c68f80051a46000c68a80470022004c23f802901121dfc3b8874d085a0fbc5bb84dd0a6e148c69340298006095c68a4011800a348c6908c2b06c210b43a7874707c1003e00780031a2a0a1410a82131a36109c080824a801f000c68a800f1a4a04dc694823d0086000410d400f8016347c0018d15077e34a468e823d010e00a46958f77001b018c03281291a2d002e0028d230006345420c800b1a1e06c40d28d1b1a260a1404c800d1952398c35f823d1a5100360028d230832002c68781ab1a2201840018d15008e069468980990362346c14280890ee23d0c39f81b31a4e3aec30580111a4a120429383af20da1a442c886091a55002e0028d230832000c68a8047001a34940078d130132002c2438d27036a06bc68d8d11209e0a1416b80611e86013c39f8121195200461e68d291e763472005c0051a46003c68980990832002c68d81ad1a2200440918f36802301340028d23001e344c0058d1b036a349c2a2841901320044654800d1a4a000c68a828704fe34ac68b83cd075e347439f8751085a1774615404d8006398c68a400b800a348c0078d130832) (ReplayFast.packedGroup 6 0x58c2578d8700320cec19b840105de2b1c55488eb02be3d2439287270dfa1f0410c908b0fd9100617c8084822f29bc37888fc810b0cdc08b8333067600640b184010d0e1a342578d871a2e0d0c04285171b2a0c0c47a8afb02be35d47eb4d9594aa23643798a5e810b1a1c34684af0ac206e404280bb2112365429280c52375365605d908914be29442608311108102161a18d9514aa236452f815f1e16196437a8ea11dd61c4c34c8315010a17dc31b825109ce0f742f24d959e5a14940af8fe11e15361e337852f0d5e069c7ca46338ede1db439387bf0c6535d639287270eda1f048ea84e298ab14c462a4117822e10e40b184af0d1a3486343855d9a42157208bc311022d35b61db8e40959702eca06485782be2e440628aa890ab17b42f58b7484eb215c2c7421995523c2c475411782c612bc19b868d0d0e086408b852f2385086619b833b0032058c45f8219068621548368acb0a2e251413a8859190f057c13a4acb82c612bc3468687022d215645f8337067600640b18219095e1a3434388550a2e045e2b08117034e321a42ac343159621546c384c11ada237a42acaa911d621540dd8d6695970c0c18088831016225c0af84411dde3f5a10cc677095e111c7099089017603ac05384a70a2e2b2c6ba8303060222cc2f69485043221d26bac3431aea21546c3c7f70de6212a6bac9451adb06ec8408d678686057c78586f51d421c4c3194acb9fb2470a530c01f003603ca477cb1f0be22d1245fc33706660c4443c4899821e0554a33803101e521e683f906890df4e3c84380eb249e0da4720485784023fea3cfc1ed23fd1d260af84410e533bbca3c46f382be21620b1c31102c51bc60628b2c8d2b293447780c51595149691288d8880329341818ad287c323dc3cf4311899e0f8216dc1e503e6008a0b1c33b066e13340b1908905b61a1c3468e1301d6029c18885310ab90c460d48eb685b71f1434686870ace0ef48448e1301d6029ca04874882c714c40b1427585b621e4062884a8187215c061884282c70cdc19d80ef214a1334346868720e615840d3816304ea41f20b1c333099a149483986870d1a157419d8561034a069c19b8019214a058c3948ec328ae1294077869101120b3433b82ed0de60c446cb817f1ac610042f04311803211fc19d86951b3637840bf809f117e359c373840104de1bc47438e5d06224302394d457094a1a446ff8df70d2a0224701867705da1bce2d784390c11058e34686870ac2069407781631b46047c6ba41638d1a1a1c2b081a5094a069c2ae80ef08fe058c0af82db068636320b1c8571b1a35b439480a302c60d143794857817e030453247299b2e137c6ca843316ed149685284cd0a7e006423f833b066e0ccc346868710ae14c4839855d0ac206940d38e4b28ae21bc05f8eb701de35d46c68d6d1b2e14941818b508a4b0d040af90bf0e521492437c89910de057c6fb90471b0d1f1622387c490af14c485284cd00320cdc199868d0d0e41cc2b081b9034a069c72594571d862aac42b8a711de2057c5488df7210e2982852c33b066e251275bc4471d6e1f12845c1b927f142061868aa8a0f70c344235075854a057c18a84e323860cfc28b907aa0e71a3434391d0a0db41b48f680c1017e2a3a836c8831016031442a4a6194c229c2834ca6f060221b2833d3211565417e05c91069c570d0c319c63327a538761a0947891ef0d0c1a088f69c2b387470a86131c55387630d86111c3941662f58a7c803314dc00c503f86064632805cbf7097e2e9a7edd1cf158925168658945061a23aa4a2c301219521a69cd89be8e7700cc0a844f78606251200cc01910d240fc227868d01ea06ac33b93ff20150066434844f0d1a13dc81f80f50356412c1b888cf0e760cdc63382e300320f0c1db822923f23c447ed504f955a06fc4724fdb9fb617ac53e830316f53f6e5b988f9860629e2434c68d035a03d23fdc68d0d0e3f6a3f8c7f10fd9030e43488f901861fea434c0c5017e21a243dc39110f541160fa91b2a07f40fc820c44f0a6e3c4281fc3370e76227a817c07301d5227ea3592029013227c0df8808a0532fdc0df8924a03b0bfc4bc501587920ef46a4471d8e3a0b0a39dc73b0ae607d429b868d089e0cdc07a81ab201619dc8d9500b895a129c1df858e9fb714d4895866f2029214e18688528e771cec19b84d11fb52b3e8b88ab8892f125c0d580f493fb27f4567473b8a6e1cea801d1531fc340347eb473b8e7617b42f8844f0d1a0cdc07a81ab119e3f84801916d1571400e0d581a3094a0cdc80183c52539400e19b91f923653f8619d868d01ea06ac19b915701de00c47eec1a302b11cee19b873b09963f6e2f88fd5a74e3f527ebc3431e991cee2f8844f0d1a0cdc34584750fae00fc39d836b0fae3f5c8bb93d10b023e2c1818fd49faf2aec18682f9109e29647c5858127a13f56454830115753f268be8a6a8f231e4427e4fb9816a05da7dbc4430a42122a7ccc65d0886146434092e509152bde32f865915ed3e4699a866b16293e3e5c08be89f17033c06f80228e1319cc3844029846e00a27c3c663244d3e061f294989c0f0ccc7034d8589ae36127bdc4191f713de635a900a9df709b477d4f778a1e4c52724c5791c9139062658e409ee713248224f718d224d327b5c5032039384e2238e129ec7)) (q (ReplayFast.packedGroup 6 0x2c2a10cc68b0d1a0cdc19d81df0cee02fc04e94a5262244f41cb80eb26be045480a91f9060252120c3c33b066e1a3434581871022077c8d94187813a0cdc9b24163837a12fc7784117867e392a05fc09d066e1a34199833b0032021408b8163158a02fc3438a6f11d62acc0df8aa902be2aa455981870f4e1cac3bc87b906b6153414584290c5617dc3018dc9158d061e19f834318862b1a0b1ca6f11d62aa40af8ab3037e058c3bc854d085210ac53f8fbb151e11040c385eb00ce1cdc55d416394de23ac554815f156606fc37b876904324a9c05d9311151d045e19b80850a2e1a1c04e801915522acc28e8ac70cde1aac3018337010a145c343809d00322aa4559851d158e19bc357833f067623ac0df81170e560d6c562935b0bd607d455d4117866e0ccc537833b11d6057c3908769062a0c5c31b825109ce0f747e18fb5042d03062f58aba817f02740428019066e1a1c33980bf15662aa406085170a3a2b1c30386aa81830cdc04e8333017e29bc15480191552057c0428ab3037e0cec060811702c61e9c3bc854d102210a40fa91f9042f521c55d41639552057c55981bf02c62a3c3a48a5f076e06d48df4117818229bc554815f156606fc08b81cd02c62a3c3a48a5f021e087438441638d1a085c17580bb14be08648068e1c822f379c0d78e26818329bc3398687067e0d0c56386070d5902fe04e8333017e4dec19980bf022e0cdc1758878817f045c04e8019017e0c048f782eb112d02fe1548085013a02fc08b8163054a0cdc0af920d20060bbc37a8713062a0cfc06091b31a2e07d469a8b0b06bf17ac52e40c1888e1a343458f2f01820cdc20d91c282c70bbc58182eb2641045e05f8085013a006415483370666045c0b1927101fe25320b1c16306660cdc00c8085013a0aa405f811705fe0d7c8f780ff135d0d7e90686f90e3633420b1c333066e0064042809d055202fc08b82ff05de2b4c07f8978822f21e43438301112e2284441815f241a110480186f51dd61c4c83a40bf810a027419d801905520cdc199868d0176031405f835f037e1bc408b906d10ae0a9404e83370d1a1a1c0b19365021e07d411182e3173e0cfc18a87210e5617ac1ad8ba7051642321afcb99042e2282154c3370676027415488eb05fe251446480ff821e03fa175c68d0d16111c79780c085530cdc19d809d11d60cec8f8809d8606027212ac7fd0be220120a3c4d1021e0554a33889900b6007422980ab0e124ef207fcea70e1103062238217099639047c5836908e902761868147010a006419b833b018211fc199868d04c60bac0e6884324fa212c426867702be06fc8a986f90dea1bf43ac87130e5e0fd442380ff013a00fc89e40ff8d1a4c4204ec2cd06be03ac927809d014e02a41738d9d067e03fc1ad8315062e1b9c13c82a91e660952175c147010a006419b833b01820ccc346868b0d0e0bac5348a6705f206fc526867703be299425e8ef30eae1de43ed940f1aea29c2175c147010a006419b80c10d1a0be41758a5714aa06fc78586f90eb20fd48dd8fbb294a293c2f88a5887eb12f477942eb861613440a3808500320cdc19d80c10d1a1a2c34381df05d621bc1fa86f70eae3c2c542894b1082016c2319467087a06a474143f5866e0cec345868d03be1b8c1fa8c290b1a4e3a1fac019066e07d44a383f512951b8e345868d066e0cec0ef8147010a00643438741117e0fd44a38a890dc617c4a448a72917f1e8c3bc810f1542252c4208aa3281e47cc28b8aa51d4e3a0a437c4d1037206fca33805b12990fd6220814702be021419b833b01821a3478586f90dea1d647758ef308ca3fb427184bd07ea0f7428b8a7708263a0c22986d485d7043c18584d1281a05541758947129606e425e815f12851d060ef810f09a2298401f8c2918ce007422981b510ed1b8e54485eb1519077e2238217227a36141c2886f1f16493c0ef8f0c828f021419b833b0d1a238c0a384c3097a1fdc46f913d05f214943a08e40828f0cdc19d918b06760cdc8ae8337067625140a3801906760cdc470808511c6030408784d100b6519c37188df1de61d6c3ab87ab0ef2152c2a7851708523a0c8fc8ea711d246b447346e3835235820a3c3370676021447181b903821fdc061c10f028d0306042833b066e02ec18186f101821b8c06189450616503445c46e3817604cc17584bd117e211a061c0c1010a0cdc18180bb018604bc0df82eb8dc62132061c0c10de2006419b833b0606030c05d830b05d6321c0af88da85d70c2c18680c100320cdc18180bb05d6212c46dd40d12951b8ea06894c85d70c3406086770de20cdc042830306761a1c46d82eb108e1104371923b12ae35d628b8eba92af4a9c8c3940e91b70304378808500320cdc19d830301760ccc34388d912ae236a528c3430de5255ea068943861625348e684410dc6255c0d38e4a91b713446f648d99f7206b480842eb950e0bac4264841954212f454240c18de20cdc19d830305f202ec52888d90182210426883372366016c62f48bfa81a4732378c68d01764c4234ac6870c59106e3438607218e106c7d040c38d1a02ec061821706660cdc83f40c3866e0ccc181833b11b6030c17c8695017650344a144018a3a1bca0b1d27d042e46ea042c33b066e02140b182f901764224188906c82c7021445f86870d1a) (q (ReplayFast.packedGroup 6 0x2bdc2e5867f0b9e118c4ca4af79e3a17ac46d497b861617ac4e5485590aa0c2c4bd48558d321ee43ab8af724f2215428e8b3095ef2ccc6bb8b2490ab506c93c84bd1645047642a94910bd62fdc08e8ba690ab17ac606467d90aa0f7c4ae8b7c87bf197433d867d0cb20f7c734495d8bd6257242ac85515ee2c7c4ae85cd139a25e44d788c902be3d6a58fc5cb0b9e268c4e589ad12ee2a144634af796fa0c2c4d489c11186267c542897290ab2bdc58f885516fb2f0c5ee8b47180e2a1448e485590aa17b49bb946516a52c7e6028bc118062e742598f1c95ef17ac2f8827f163e24045be8b5d150b057c96f495d8be22dea4a5c09b214d1d1e17c892a829b09241138033029a017239ec333064d150633b84a91a921934142422783a60924113822885270a341498a4689bf197457b442189a6142423e43e39d3611ea1efcbcd0526269a142d29b1c9908ee142823a875b0eb417c82f513490eb64af830b15e9089e04d824903a600cc113402b813609240e98033051e00ac09f83ad044f089c5eb43ad827e09240e980330456041c6bf93de805709240158f1e87570ed49c8402b83a6092404d8bd71b7200ac0e9824901362f5c14780331e420b644a582c9150a0ed48de402b92ba074c124809b17ae1504147803302c20aac4a5879d214e0aac4a582c90b5a36542d781d31f3a0a741318f070b2206d41d6835d069e06b46c38fbd1df60f7c01583aa87bf0f7c6e884211ba90f7e211841f1bb50eae6cf83591b3900ae0158dbd1b7634b46e08dbf09be0f7a015c02b0756375c6e98dab1a62090433f817d119100ae01583591b5100ae39e802b06b236b2015c6d30e8e00ac1f184df1a6d25760e9824901362f5c1478033029a089e4a582ab044d1506147809b0492074c0198d9b029a1504853895c9b370a3c6cd83c5049200cc2a08f211bb318045424db9844e368e33a8d949b370a3c04d824903a600cc1e8941f0c5218d48968bd7214e0ed41d64d979f1611e26cac2ab05cd361e5528d149af3193c6a2c4571a8935d63848451235d351622a80229a5f34bc5858d3386162592697c2f9190f0bd44df4be996260d045a74bd78066082c2b891f4954b0ddc818400d876a00340114a578c92417a3bfcd2f0efe34cc1fd8dd89297429c532409b849200cc02e824903a6252c11440638136018a4a5c161154a295c33a8033070e493c705803303a609240b08aa5070e493c84f8a57079a252c0aa4b3b896612f44ce4acb834e0552552c03304920f040b08a850b4e19d461a81d31f3a082c9ef8337058e09e2542c67503a644642d98f9d041615ec19b8d1494e32c4c533c2f51391295e12481d3006604fc52b822694cb074c7ce820b066e0b2a52bd3df020e427a52ac80b149f0c2c3f94a0793920a4449e495d9f3a082c19b8f05044d252e05680cd2056082a4a3c3591cdd250e056912691ff11b476248f78d6e44a40d3856091c30c0c42948df91660c0456248db9d3a2fdc5e584b1174d23165f68bc10a3e301245fc58104b6178a44cc127023e331a437cd6b0262333a42bc33304ba09da426c355067e0d4c6a28d78909712cc9ac48478d0e0a64313484382ea210622b80b8811f3dec7f1808e87c30f8447b88fe8ffb2ad42908a948f4f492c5f847598afe16047c547418ca63f02023c0471192170446240478b86173c4904045808a011c6dc473780623c9a397c1710a6e03d2395c0cb032d1c9622784a68e27401478283508dfb28f42f58a468deb3a2c3098e668de32eac25f8bfa819306a4357409f813e03247d146e78356065a13cc64f059602b477e406380c609e47a146e392c625ac25e895c8a9b142c21b82ea88b71ad4a1e427584ea07b484f442b84ba50fa1fbc6470c9616d2175c4111efa10320c3c18516e617d451e41858be617c450541178be617c4503408586760cdc34388eb030e240c042833b124a0cec08b833706760614475418786760cdc47585f1030d0866346868709b210e481e933c81d7113407541df889a40ba08bc5eb123902fe15b8f9e813b135c0ee40198032027419d8117124a17ac48e8185017d045e19d809d003202fc08b8187923a06160fa91e4822f0cec04e8019017e1a1c2f88903010b52248f24019810a027419d8019017e0cdc199868d0d161a1c08b8b3f17ae057c1809271114219dc0ef8b99253e03140c287230e4a1d6437e876d08ca407c7f6837d07ee019c1ee841316d506160af8f4d1fae0cfc1aa8bfb0d5e3c2c28b92b90de9045e04e8019017e045c91a8019013a045c0c281f517b9061604e8019022e1a1c2f88b65291217ac5f24117822e057c0c2809d066e0ccc0c38b210be207d47e44187813a0ccc343948903ea2d3c2f58b46830b045c0af80bf013a0ccc80e4117817e0c0419983370676006404e80bf037e061c06281850df21d6437a8eeb0e260bbc10c833f022e1c041758ef3254e42142578517243e22d2175cb3b20062fa208bc68706660cdc19d8019013a02fc0df8187018a061437c87590dea3bac38982ef022e086622d8f4d10f22cec5698ef3254e12bc28b921f034e051a0c3c09d003202fc19b8333030e08645c88b2d02be0c0444191bb05d63d3439286fd1596483220dc6610a3a1a6a175c333013a1a1c19f93a31c962eaa10cc187013a02fc3468219294a3eec17782a998c2) (ReplayFast.packedGroup 6 0x22a07fcfc301fe40743068f07207b0c344535037861e26f20b5c16b10813f8e1558fe2a03b231407fc60d01fe40742e88f0720630c3440e501d8c1a03fc78385c5204a3d949868ee69fc315e47f540ff81fe407a02cc2230cea0b94918930d249e01646b98e9d85b60a6a07fce9d0b8a18347be8def274e016c6b98223261a3f8499680ff203a0b8c14080f721260c0c1a18a971c3e2a22817c51f27dd40760d381ad0536446c39582da9d3b17147be93a70cea131233dc303152d183633d860d17da17444d985c517d6407497f460d8c1a253c306867b06062ae40fb81e7200a02ec198865512360acc18681bf114e3bd40668b9d1f620a145e08eff1a4a3012306c67b0ba2171430688c3123240744e1c30311c9183633d860d1386407c802803d01760cc432a867f0ba20acc18681bf103a3bd406689910e9610f495f86f90e5a1dec8a9854f02ba186c74e912ea03f0c0c7fb460d8c1a07c480e85c51d0540760fb81f106621954159867504460ba43d7930f220e3d849fa460d8b8a17bc30b860d1efa0acc33a822324164c34174834b274e4cb407f810724f20b6c50f5015822a4c3a7f0c30314d53f6633a8fc092af029c6a0494f861626f2462c303157119ee33f8fc3118a174433d89c31f2a25cc2bc8fd913823f844cf894f0caa0aac8589087135226440af851d12ad253e1db894f103a35b48df81a9028d3f664e18e5f076a0c0c1868ff7103a1e647d1467b9f8623147ec85c50cf64e9c1558ee7202319d47f1c223176519ee2e2805b0cf615e47f18f7d09a24124806c1a728cd19ee33d8655055607dc7e481e7050a3f8a33dc5c50cf619fc7be8feb0606413c5358abd152e400e1a18fff8a3e39627f5c22325513f8e2e28c01177e3f8630b860d24f13f662e28def1faf0c0c55b81f11d0717bc51c487f8a1e21fa38ec43f018a1c7423148c59f86246c5a2867b0cfe0c0c186830b037e2ae445389bd03ee079c7eb8c050686100472c8bdb0a2e23146a28e829faf079c0fb82ab0caa246c5a286711fae3ec4083834f1b293f5e3278e9b050a35e45ce8bc117b639760af8e5c9f93195433a857904464c347a8930e9f872fb42e885c513662fac111867525fe3f061558bb29f4739247cbceab1e511e663cc93ce9f2b246c2e888c29efb0c0c55b4f7b866650827a7c75124893d0e228931e9e7f02a40764ef987ce04823eec2ad03fa063c0b48e8a8f8b0d1c77c851d02be1f723a7c4d50e9d131e26387c49e671ae421b85678a16159a793c3eb0bc13c2e19d80750a260672778c6bb19b93bbe28582128a37144c28d4ed38a1a072c94a4de7835644ba65ac603196936e67bc8faf0c8e06bc19447678a32110c3b34cb78a6632c265acde71b711dfe12e92048d6719b498e44ab88f6113422581fd09550fee19b82cb03fa07ac3268f7723790fce33686070d650fc63bf812707e632dc1f883fb196906860d0819e9d87342c0938dde9d770cec03a93849d6f06ac7f546ab8c061ad4804825d0c96190c76681af0d552cc632a8b309d4f15fc8ef4e9d867e0d6a745cfb120113a1e21f84b3257d39be335909a9a2715ac84d46cf8c060fa468941e38c060fa40f186ce9cd7180c35a8faf0d5619140d684f89ccf195419c868e9cbb14644ab4e4d85424ada725c64b055e0984a1d4e2787ba37aa709c6b51d6218ec701c6031bef37847bc451b867601d48aa819f07ba499a1c0c51b070137be1118e489bcf078c9e281e09b733f0c6dc943a8007180c35a80030bc206d43218f789bc306d43554ddb803a4b4a6ecce5f16ee343a1cfc57307d2179c12f8dd91a8a0e7c7e24b1f86662c7a6ecc17328e1375e0da8f109bab097492481288d530fa409285e50af21aa26e9cd45289e008a6e8cfb10c9d23de29588f69b8703349874dc18c0e50e26dfc52b206d36f6282868e9b77079c987857f1af136e62bf83ec9b5b14ac35b85608343068c0d046d58daa008c74d8da98712338a6d0c0e32729367e03a85131d5a068c0cf4cb3844a4cfa4a7c9bf060e253a1f9c3f31965335666a81351b653396093812319c9142628494109b3b19348904d9b8a0240e2665c5031ffd32be6658181195d361e19a90e89b0316646c04d3789ba0fb2698c07b032d34b60cd906f032d347635c82129887039c19c93c11be12f5ea168dc2979b3d3c156873c96fb33043248f108e6b15b439a4b3389664372598c3310a8d1ba628486e8964719347698d44963f09749364af79bde0b546d04aa18c96191c32690c50b7125ee0f085e69297194c9af846d1e0121561a78c428ffb007c7b290248ddf144c20a467d899e32ea1efcb81051f0c0c0c142278c22186c7354183a51a1ff455041618a02142422c414d9f8a3d3a08ecd1d018a1c72008c0fb00221bba030c0611e7d026e27893c4805709240e98229044e0a3c04d824903a600cc5eb80cd0056008c0b083b51bb100ae7cb828f005603dc0e9824901362f5c0b08da30066252c7ce822705920b1c06c80cd01c2053405d8c35069e368c19f8675059a35d488380231af20ed41e885b31b0e193c21485f71f7a04a421e82510cfa0fbc219811d03062fbc5e18b9f0fde301a0c1c3df10aa25ec5e28bdf17e2247c0af818292f71a643dc875712f62edc6bb8b9292f7474c93c941b24222e1208ec11d07be25ec34c87b90eae)))) (q (q (ReplayFast.packedGroup 6 0x18bc112820b0c4a1a147998031108f16cc1da80a484172dbc4ca80110c5e089433a88470b6619246c2820a908f2dbc008810b0c5e089426b83b5078a3e2c0ab462f8cea16d41fb864905da36140839106828745641de8478814b194c74d93b080630e5c1ed803108f900466908011036a19d40d98d94802334840da8fd91a42145c02c88471a92046c4ca86750b220b3469a8fe1206217dc61781b3218a42940a191cd23963db44a682e7087e335c15093370f721eec93c87970eae1d8431790dd014a0042852c4d921494316214843923963db493c894ca063265402c88471a9234d47f086751bca050c8634fd99a4206d49b18d2180b2211c6a4899520623f6486286011a413f667ec90309a43089433a85b30af634827a2c6751e89431611283b5185e3482818c059132a211c6a490c5216e3f8433a9031218f25348e58f6d207e473428f85790c0216cc1d285891c1d3b2ea1287b88b773e1c6bb843f21ba1114245848d01f63b2c2dd50c5a062050a860c6850819050e0a190b30b9e42fe9928b92a167263425b898ea12f042c171507f9126335a0a1d211096612f40a15031887232ee26c8cba9a930edc08784d1237e1c246a4845327ea06d41129049035235d402b938307ae035c6144847932a40c44238675036a40f60d982e6a0630aac4084847a06240f426d8995108e2dbc83f8225212e42cc6178034a167016433a89951bfa18a42d983b5053219540fe802326be3c12852c02b07b1425e2d48034908f265433a8059086a2dbc32a82ab0af238143008d510a4e32cc4238d7903fa3aaa840c1fd053226b283fcfd916dd402633a8bb2908f0acc80481730692211c194503d80b218041db91ab0c9233da818c0590c0240c281bd35f0b453cd600d8f349bcf0aac6f382ec9fc319647f050319bca01627f0c65d178a173c4d3403587b200d402e4fd78c9215ec23b8fc381d241fa7dbcf9508ee11d41c48f8a9f2b143c2258e9b1f160e7423e4f338afa19242bd8f8b08ed34863cc88471a292dbe4ca8810957f19242d484ac93973c240d48f32935b1a14313449d8c9212749fa49a3836205624cac05912ef19d41118d50918f035c927405980b225da07fc4c900b635840d4946681170edc0878709237e06d410e405980b2173c2e5808b01fe231c04583b7237e0c0c0da90491fed25de2e380590b96170455f48c780b217042e58b6f011601642e588c70b9e03fa463c08b00b2172c2e789a3132a0c0c7fb85cb0b9e19d446384c512ed231e2e585cf1e0e231c15585f1130e142c65b89cb20be089469089ad1e3714845284d218866142c26c8f811a4234520bbc0a902ed3a762908cac801f087c0078023070a3c6c1eb499580b217042e5899516df171c55fc303157e07c4520c5f3148126de00983d4932b01642e785cb132a03fc02c85cb132a0c0c7e48852932b2dbc02c85cf0b963a744db89a31f2a26541818ff701c202742f889869f2b01642e785cb037e0c0c7fb8f9513963bfc5c180bb068640144bb4f9586063fdc21f84b70cea39241128f95069644bc0d58d949f2b0c0c7fb82ab0caa19d402c85cf0b9625dc7d18799066e4f3c00d857b257e02ec6bc86f9241a26b274ec67504464c3480e930f05b601642e5830318cb17cc4ef4b6f80b2173c2e5808b118e01642e785cb1f8603fe186882081173a747e480590b96238202cc0ff00b22dbc04585c7207a2f06266805b0392519a045cb6f00b203fc04588a71fc240da5b7c5c51f2a03fc02c808b0ba23f84818408b876e14c48df405980b2022c81e474f8a421974750875f19ae16547db408b9fae171c02c80ff09b2016c045867106062b3c63282ab15720dbc3a74ab983ce07dca2d908100451d3e7b083d68117022c02c891b01fe3f5c2e38bc1180a2dbc5ed852114a22d14159830315721d3c198900503ce2e747438d15017612cc3dd84e119ae0f742fb90898afe17825b7c05901fe3f5c2e3850116de2b3c19881f103ce345451d85f516e20fac219838308192dbe02c80ff1fae171c02d84d92112190c1818ab903e228ec5b782e1211707240ac4b6f8b8e016c1279063024a17d45b7508980b203fc7eb85c709b20c0c5678c65055607dc0f38d790afe3ec4a2d9081819a425a7ebc0591fae40f283fc0d500453f5e02c8e9d129d3e567eb85c680b301642e385c51fad01662e88f95206237bc02c5069861a20127cac05901fe174474e8cb70a1617b44c14cb789b21adc65b48f78a0223da6d1c5010a5a1582565c4bb096621f202cc5d100b2267c74e86f3861a222202cc5d10116016481880ff09b241a433f85d113821bcc4c889a90cea0c0c7fb82ab1b46038483a82dd15951bce2e889a90a423e5425983031fee0aac6d1833f25be1bcc2f7815d12e6063c49c4da3935214842218da301ee06ac710912f068625ca83ac52108860b94174833f01ee3882834c0ff09b214041818ff720d2089483982dd035a069c0da815909f2015c6a250738216368a834c2ab20bf19d408582e8a03f0e147c5448f874a03dc24740599d3a4e9c111867505560ba40d880589d3b4c34111867500b635cc74e901d856e501a045c08b203a40f478388c4a03b171477385c51e0e3df2045d01d0116253a80ec5d1011640c47e1cf07203d183635b850d09b232da045cfc9274e03fc0e584d900b6) (ReplayFast.packedGroup 6 0x213c81280e303ce3d943a8857f1e7903d6186830310d6213c4028343037e100472c88950a2e113c32a82ab216219dc47390470e4a412c1e181ad293e17648cc80f491cf04540d592130b4522960a08046841f083c3e48011114a2d0c7738ef51ef9083e3e48011114a2d0c1598c010cb22fac0238b9b041e0c0c55b9005066207dc0f380bb25822f646a28ee71e0e239c48c8993177d239e33b86551e0e345482489191ec20cfc0df92db209922963e48011180219645f5830d06862294473867f1efa0aac78380e112320b2c0df868d1cb23b2492c48e78f9200446008beb061a22941a186591736083c1818ab71e0e24640df84011cb22e0c5ec851721762efa469c30310a11f263e485c1008e0044181885103e220e618685f310711f262e0801111a628c43e48bc917ea239c5d28ef51489239e25b85c100220acc023843f06062b0c802833103ee3c1c0f380cd257e4c3c05d89230df21dec8a981bf281e05749a2851717c60fac27fcd4509fd1f2633f8011008e17043e488e6938f10d41c7903a91cf0c0c4e347c991a6011c518805b0f923c1c47384d701b62886085815691cf17040088a150606288454547c991a6004451882b30b821f2477a8a150a3e0c0c473940f0be61e043bf89dc942b0c0c54c47c98b82011c00887c9144217cc1818a1503e22a2a510c51f14421d543ab8ea1246d1f2602385c100220c0c3e44a318cee1312007c00f20e9234e4698a30948b0c0c5614a318b8200440238303158607c42f98a4491a719fc1818659008e016c0a085c10022234c7838aaf14da2a645a6851f0f721eec3ab876114422a2c26b80db2126056c0d387449443162486e48d38b82011c00888d3138f2abc0f885f31461234e32c85c1008e0044469898514da2a6447383430a3e26d60df8e58930b135c0708ab9070a4332469c5c1008e00443e4898511ce07c42f988d2930b147c32c85c1037e503c72c87790b120d0c3ab8b3316511f2654c81f10be62882389c1ab1fb9050602d84d128ce012e0d381a9243d011e02c804702821ae4025853323f5012e00887131fae0c2c33f80110e2601640a084d913761f2410c89c70d72011c0258f051dea518c05d89911df635dc3aa874f135214043474713802243140088059028213644e58984828300440a08fd7002243140a0c713061600440a08c2f138e0044023804b1dea40147839463132202ec4618efb132706fc77f41418022271c4da85c10022173c023804b1dea40147839463132602ec7f08eff19ad011e00880471fae0044862804780b2011c10c84390e0e05044d5c1b512eb069c2b240478022011c86347138e26180c02c40478e26016400880470c06271a023c30b0022011c38985f712e626ec1a190650f7e1df41a18011185e19fc0258f071186503c2008517214a42ec4d440478cb21c4c2fb80110b82173c4ba83430d321efc3be85c10022173c1a189b50cfe012c7838047281e100428b9081217626aa389c0591bca0044863805914ae48f402c8a570c5237f400889c700960504389833f01760384a318d211df630bc3f78d10828300440258f05209218d4171813f0282364a52bc011218e295c1a7900c8097432c7be85c90095432e2e085cf295d403652b8011138e196402c8435067e10a433f8985185e506c28b90a5237e13441e2900c94af004452b90c79fae43162e085cf061a207a7ebc30d1fad42968408c2f0a3e3bea840c9b50a3e335a818c021003608227f0c1bf008d295e085801114ae0b8a7e6cfcd02a126162e085cf0be226127ecc1ab05c534465cd85c91321271e4e38d10985f30bc4d94fd7903a17244524efb933e17245df4d358f4e2f42690c5c10b9e26d44e38cd70fde264a688c9c10b9230024e3c5c10b9e271a66bc5c120ad30be2e48bea96df113c6884a57845241e42c085e2932b11dc1e4847a8dd31124281862f8f2202a427e45a79d36193a234c91f147e01a45ba4307a7fe16ca019c885060e060a018c6010c4900464ca86750022194c01882ab0066038426b93cf1e0a18f4346847708fa01340a1c2e503623c62019c143036a00ca0a1c03300620aac008867500b234d42bc8b6f0286111c66b41438a7a06a4374403380b200cc21a86750022050c2d38526806700c415580110cea016401980e901aa441c5b786010a4e441465980a48067295c0088031055601644ca84690066528a234c62f08d212ac14c86950595295e52b801100620aac33a8397185e335e329864e94af004401882ab0c9218bc0a18031055600441cb81ad0362295a2d3c1ad2211050e0088143132a01642d3850f071e105477d8e048b4f19d400880310556169c5b7852700b1169e01880110afa15ec7e1805902860aac66b85a71bfa0b2a66bd1b1006130be1058e9a80670e5c01983da82870164300814296df194c224864e908f3f0c105c2251765050e01882ab002219d40a1822504160f0c1e485b30c9215ec7e1862f8c5e11ea105c0590cea00440188143044a0aac4ca820b0b6615ec7eb8fc30c5f1a34165420b8cea050c11283b5077a16a47e180a5210211f20a1c5b50b6e19242be857b1f86050a018c05900222dbc105860109ae19d408581a70c5e18943428f33006232cc423462f89ae19d40ac8155078a015c06791070b65082e02c860100222dbc26b867500b2)) (q (ReplayFast.packedGroup 6 0x25343f78f6c921308a44844993801e21ac13a810700221e042c7498da1ea119c86e80bb10862a4a4c2cb950b92263a491cb870b922632486c10b06920b8a435c00f002222749f1886b0732334c7b3943f0bee08140e9890901ee24348e6491994e617d44ea491194ea17d44eb490da39625348178f6c9213457c47dc1a705c523961e583c9206521ae7e2800e87bf1e040838ffa8023003c853838710d64e7433a800f20462274853886b070e3acc0ff83df111249bc795801109b608ec0e685710cea1944815935f016602dc8918d41149d21ae40883df801e429c1c3867507be3acc066810722be069c6ca43df801e15c4853867511120f7c43581c511ca1e7c0a1c00f113a050c81548e5819628b20a1c00f214e0e6433a889d040a074c0a14889878200ac770486b801e227433a86510ae221ac3cf83df10fb041c174802b10e74d7c0ab486b801e0f7c93790a7073219d41028cd303a63b841e08a2087bf003c9378d49214e0e642b88675113a194425783bf1dc2089484f8d79020e4d7c173915f067e06e48e58659129a0f7c72c484fa2e600e4009840e9073482413b47c9a806163c32485771b2d1e0632587808f4f04447fd47818c8612723bfceb30aea30aa3bbc1a72801127678f82e880b3147ca0740118ae219d4328902b271e013424e82e8801f016400786b90022062e338834f0a661aba023cbc10e9d00460c5801100b2003ca53800f0a1a016435c8e67274d00460c58059001e011c91c80110eee1d3c3bf87808f372b2c6f48b848f030c346a3477f8a9a0fa499493a716620c344028889112a3c6c4354777861a003c02c80472472062c5e084cd1396351a366c80510e601a441b418b80b2003c023923900221b340c5874f88721364379d2330f3640ea366c04700b2003c91c84cd1396045a2ddc30314f511a601583d684ab016c26881c528cd083e009925e8317170441c400f801e016407fc671069e3de204fc6032941003e3e4800f25fa1f24007809f008e261497f40f589ae1f5c80f83fc801f1f2400793290f92003c04f8047130a4cb2007c09f0f92003c0c580ff001e027c10787c901ea4cac1598059061a2224402851f281e1ddc3c0874f04aa22541f48fa684ab21cc12a85f50efe20da07fc00f013e083c32d87c901ea1bcc07f906903170c0ca2c91b681ff12dc28f81bf1cb20c340c540f5801e027c3e480f50a224c4407393a681eb027c00787c9008e073433f9069037e0c0c8db81f109923eec186883710e601a403e8d4a801f19fc04f846901b6004402380f5056603fc77a86530f9219ec18184d700b649dc8498d8902ae0e5c322844d001e2a8a234c04701ea027c15980ff1dea1f2402c8469096e19ea234cef50cf6147c18188e509ae271ca078a790f0217d43bf89da81eb027c107865b0f9203d42dd867f01b63c1c02384690a3e0c0c53584d700b60d0c0ad81b91cb116ee33f80f5008e027c107865b0f9211a428f8303130a413c53583431cb111a60238303130a2a5a07ac09f01fe011a04fc7c9013e4bf43e4809f0d9a11a410787c9013e011c5c980f5176e48445f8805906062ab40f89005145e02ec6bb87550bea1d3c2dd44698f92027c23486cd9e0e4bfa234c7c9013e2cf45f8804700b203d44898303155a07c40fb81e7145e11a452885f50b772f4448c8b6888d3145c3d38bd11a8a3c442fa8b68813f1f2404f9329013e1f2443e87c9041e03d4993809f08d21bcc9d382b30d9911a6379851f087e11a483493a705560ce495f877b0f7635f45a6886a88d306fc1868b8303170d0c435409f8f9203d4993809f0b762e840c58f072659062e02387c9178a0acc48f81bf06062af4802833103e23a1c05d86f90ef6062c9a2854f08d22f7c214884e8b77027c3e480f5264e083c32d85bb170a23ec78392f691f7147c48481bf281e39643bc8303067e1bdc544912f200a057473145bb8566011c107865b0f9216ec7838303152e016c21f8859067e50cc6c3815d1b622a8a2ddc2b30236083c32d87c9059a0c0c47d851f0d9a2394a0787790ef61ddc3ab87611d4216ea47dc7c9152e0cc49608bad11cf0d246a946cd887e147c32d9005066202ec7438fef0f761d547c3875f0d99027e02387c901ea4c9c02c809f06062d245d08bc5157a07c4783891f11ce39745ef48e7947e17d448c8b74813f1f2410780f50606196c04f8b2715122e14783851f136a242204fc047041e196c3e4809f1e0e29ac54b834300b6216628f843f1c421fbc50f8e58813f046c107865b0f920b34473892323a6244422088fb068632b452888590f7224343ab8e210fde4374016809e91f72cd447d874f0eee503a488cb3912220d0c4da4923808e07c40fb820f0cb61f24491834300b6079c6a289930fde387c5c18a1f817603dc87149938686243450f81bf1cb2145c78885f516b5248e02381f10f9201644fb85f5163a246621a884e91cf29ac54b904f1b99213e28283e905d503d63e480f5109e28c497e484f91ce1f2499488e701ea1f240238303109e4e9c1598655200a07dc0f38f650afe0a12427c84f10fb0c3443e484f861a011c4278331258207dc0f385a3112a007c1a4949691cf28c407ac7c9008e03d42498141114b226c25e887c81eb1f2402380f502824bf207ac20f0f922294994865b008e016418180f5061a) (q (ReplayFast.packedGroup 6 0x104853416b82d603f443e421d81660b9a0b5c16b0082003c3288571070e4ec4440821d0f3d2206008816b0082003c3288387249e19c47f4888090fb0c0c43e421d8166087207ec011001e03f41a786510ce2163444e864f0c0a12740598881809a0b9207ec011001e18141a780fd0b1d21f694289228b8b0b5c2e2831890a7192c021407f871a01fa428c3950312112c2b2c44d0409011e1ca805b09ae23b2008c565008e1714007801103f207d418185ef13b9011e0078fc5002207e40fa80470606277c1c885d18bea29f22b2c00f006a00421efc30310a6171442843199f362e5c261888084f319dc32885731f8a1e9c0fa81e9040a511477e836d056625ea102c1e903f6008a008c011008e09e42e8804704f22424008c279040a003c10181ef002215dc1ef80cd020e07248af4279801e081410181ef0aee19d48d482ab03de19442b882031af2163c9af82792192401418c42058616011c4a888110022136400790a7070e010492785710cea1944102887d0f3d081685383870082493c8d485710cea194410281d319663b841729393077a16940d383ed09e215922e8c5d10b9222b24a9c13f1e3122b618788ac92a30c0c491c9510b8a254a3bbc0210eed2466782868d07c52426186881e9043190c32586490ca2010c0d880fc903f207c2e2882091db40d485748e5819a15da435c20307bd205e10083df87be163a3bbc01f003615da388c4db1b2513a659d90b287434074759416ba14e003a03fc57107420292023c00f008e07fc03f80472472204403f8439001e011c13a801f0e221e9c1dd84d907a20df408392390e0e1ae431a84e90cfe472c8e682e3067e05aa388c00f00fe011c13a9239113a19d42b881ff001e194440884d910f9011e007871103f2003c03f87110a46227438386b908721ddc02384e9048e04445d982e3035a069c0da8f39215a03ba403c30320f51dde29182498cea088c124471f86724e1a388c07f051f0a64383424982220ba20b5d0910eae4e92040c1c902a101fe03f8d5f001d01fe007801103ea003c008852302221c7c14780810022003c0f48523003e01fc00b816b06923d620b5c89d0a46007c26d871120464edc009824902d60fb2124d3b70476136c2919023015a1ddc1ec824905c606d469f90c88eef3ad482981b5035250049b6428f80fe003c0088523003e005c0f490230cee1ddc14747a78ca215cc9c747778ca215cc8cb428f913a19dc291811505d2411c00b845303d2069c1478261036a33dc013807b10ee0f0c6fe86250d0a067238fc07f001e0044291805b020e032c0e2815080ff004400781f5001e00440fc807f001e408c42283030bea4a42388c58f215e190ca0246dd81720a3e0d6904680ff004400781f50022016c040800f0a46005c0f4889d0ca215cc142807f051e17f62578d92851f01fc040800f113a004429180170ca207a42b982851e763f141be81f9020e016c00f828f03721ddc314824f0bee1c7c919814b0dba210c2fe9307131a1d5c3bc8303156a060c2a545fd8bfa41fc44987bf0efa152c97445fd931a1d5475085fc8dbb004402d800f0a46227400b865103d215cc142808103f2408c38887a71e760c0c40385f513ae274436e89d8900f298c53a8a770dbb0d0c42c428f8022016c0078523020e054405d8fc506fa227400b865103d215cc14281f920460a3c983830313c62a7c55a8a8111da10fc0df909c851f1b7403f8081001e22740088523002e19440f48573050a3cec7e2837d03f2041c811828f0f721d5c4c687a6851f003c008852300b6041c0a880a9051e18a41a494008dbb003c008852300b6041c0a880a90176020444e80170ca207a42b982851e76408c0fc86dd0e230c0c4f185f515011b76007857303d209842f18fc506fa0a3c40387b8851f17dc34c8697067e145c0db407f8102003c44e80110a46005c32881e90ae60a1479d8fc503f2016c083811b204608c4166842911ca0f2405d80a926be05640dc81a9034e19fc7e2837d002e01fc36e9435051e358c6848ddd286e37fa36ec57304c2178c2fb86dd0e22153c3bc87570606119c54846dd8dba201e3ab84670f4f0c0c48c46dd8ef21ee42a7869906060d0c53445fd851e1a5a040c00f002200d644e90108023003c00880350d3e020410186dc806b02040078fc5070e4e740078011010217f42b98c2b09b607bc7e2909f03fe080c40b9023039a01fc01a88070f4d209611482e2806b020400781ff002217f40e6857303de08a461584db05c620941a493b7002600d2412c00f002215cc04081ef04520b8c2fe8c2b09b607fc7e2842907960d2410d829904c250fc67385f7104a206c93c8818900f06ac4ab47a7861a1fcc2e488068dbb1e9c3c045fd840607bc1ef858f213e041c06689088aef427c6bf4081902221ac0078eb90022003c2bb8fc506fa248c79d91cb239a25347b6851f21ba383c3aa875700923a843bc8f4b1f0e15242a5828928e616542fe809901021b72435c86b1021261608a8042902f0b5c2e48993130a130c40b4993897a4c5a435c00f10d61f261ca84d70f9121ae008886b0aee248e4c98923096e26124c9c4bd09662ee42e4899c8aef00444c9800e81fb15dc11480fc932722749f1486b9326003c4358275020e004444e93e3001e07b448480bb04520b8c19f91cb239a) (ReplayFast.packedGroup 6 0xf42415c4bb09862d62414c6470c9a3d523faca491466285c8038a288f8b20a43fa882b106a20cc3e2883e914f17bc2f988a69bc717bc2f9891b17da2d145ce816317b537660f581fd139d2e3628e822c920f2b8c5c6890715ef057c57b45a9855619540a185690b51375665582390d81373602093ac995f15e46da4235995e08d26e1c6730af212642dc4db5a32a3d0c0114db1910a3a32685cd0b026a3b0c0d28e2e9b5b097c89c4dab8ae220826d2c7ef111d367e71781231bbd3666020836b15e136564428b4287e3103c56f83f110c928ae5158a4a99e3223c44b8521116933ae66a8d950b292d0e29e8e8c95e34e445784479a78211e22cbc3e7168516562cb8ceb0b2a33c26caccd5026a049c6d585991b49361e04a805484f709ec7c24d7fa21633b2682c6090bc533b67d885e28d4f1a9c33c45978b2e3412672c03d1d8e193c7808575041108fe11f8233047233d211fcced047e38ea168cce505aa0b446e34ce59b6a391266acce519a92fe600f801b01d9263636c8f1884af1924322898c844f089c7478e690c2a3a22125c257049515f6325857b0afa2bc207ccb8b01f22ba25ddc8b517f606f44934bb1923a2d1c585874917b9092e5dd8bf90a42092a12bcbb104ae092a2b4c2cb007a3afa229c3b70ce6276c25482cb08a615a22d4c5a905d12c6e2839020962f2c5c28c8b1a9afb246c0af8bda96d319c45b44d7588664ce24b1c30b12c532a60708ca89adf038404e43fb81c20fea6b1c5012821352e2808dac9a9312f42a74d47887e406a5cacef321ea02ec5ca4d43886a40ea5b4c6b50d5d2a562b88b6887a713648d483911e1e10cc14380130d860f4a541ca95150612dc5434d3580260f4a68ec1c902b532a61cd8beb195243e212cc2b904b2284268ac5011a392be601e910a871b0e3468a491392262be21c6cc43071a4e72698c0e501a63fea695c6452251348665f93c926f934560738c4300823f4a688c3cf152133fe35a821299ef191c4ed83b32721335e2f789ee99a706aca3681a51a611c7e32a871e91c748644714abf8c862afa659c33b1b3d32b632e8f90985f12dc7cc4c2b896e38da33ec3331ba914c6298867c91ff0db447f4c018a0a3e021c5c57507152fae2258f76864b141467f431d863a0c9202fc08d00bd1d2e32a874a97b319247b1490992124ff2489c331258120168ee88050382244a471d15b11c52efe2f588ec8bff0e0c2ff4bb987060a1a5dbc03f0745169e33685a68deb1bd40c44bb587060e4c3854bad8be6283a2d3d1070b4d2e962bd91de973738046cc8e2f025a342a5cbc157034a406237ac397070a3f0c74d947a844f089c37a4b9586fa146a5c3d32b265d298e0e28a6296d319b46bc4b5b88963aca5a1d1bd003a4c3a536c05b207629b41d1485d89b210cc42e4b3d85362a4259dc383143d2ce6139807a8ac7158c1e4856095434a84453488d9b8640121d5c65507562a82425c84b17121304446485d872240ea42dc85d097a130c42d4ab596722ad45714b39897a12dc5704b3589ae40ea54ac4bd09662a52594c673076e17fc98d83830726008c0848d74964f056c0538158963b0eec9684b118992410a578cfc305952bb61c7841495a30d440e681b68b6b16dc8ac85b5077a4d3a565c4d708ee135c6958f8a958717044fa4abd9de635dc5da4ab9a3a634d255bc165225d1ede29d87b6956b12cc5764aaf878a00ac2db4aad87b20f6c1da83a289ff05cc27f4a9982e613f24e5c435139527d64fa8ad0821b04349eb913a95270f0c1bd4a919ede093a545ca8920091b066b786c11a86378a544c0dd019a29f60f7857694f7484485f465f8cb6197a2e7c00d0b9d217642e84c115c529e653987e684a7094c28e919094e7192c15782b123fd0b5e16b85c1092529b6268935694c7016c06c928294b7003458685c11621218600682f9061a2182107c4351f76143c1c7820f1f4d295e009925c92130be41818a5a8b9f34bc00685c10b9e2422421c2bb1085229617c8b108927124c4524a5181ce0ce462182cb149f0e5c1c29390945b19cc1db84c9088e4d52433c2f910cd287e0fb81e7139d27761bf909a93b719349aa49cf8672273a4eac1b5036212924e8c629225a16da4e7d3911b420b2a4e5c383076a0f524e3c05b136b038426b9032932727f42f989e4931b4abc74f4957803601da4a8c4d707f9248e18189ce86c319cc1b0465f8cba197c578490985f2259a3ebc6e90fad23b617c90b8915b0be41ef48819a8a05c47f2486b8016093a2c6c2fd16110f7e186885e81fb1954156900503ce07dc0668011a20e3d3a007d1070b690036006801103f2003a008c58d01fa00441ef481f803e42ba008c011069e004435a86710d5e003c44e903c83171adc0c5458d8022207c15b86710b19207e007852300191636083834f05cd0e2e1c5858e82d70d3c62040fd802200340078671044615c43288f51261a0812006c0fd02d60044006800f0b1a0c34185881e8b1b07bc15586710ca221ac2c68efd273e127243ec26110830fb47da42d98ce20d2c198926120f2379a0b5c00d05560044007902b1a1e3f14552870f07220fb20a1d35f01d9003607e887d001e050c008816b110215c42c781ed0ce219446878e5f1c92511400682dd05b24d7c8d488411bb1050e07e814310f9220607e887d001e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15a41638077119509ee0b781f103ce0984702416f83ee07e40f880f1076e0ab48028ec9017603b40b793d7053602b4194833f04f62cf43048409092737d442f4409839a171420484a5078a163418c84bf0de228e42fc85eb100a38547194319892617ac18c458d844e0c347b24409839a12bc1e783c7081221842c68805205206ec4a4458d9c2a3d92204c58d145909ee1db82ad03ee03c480280ed02de0ca419f81f105363c8c05d8ec90d7607e40f381cd0caa08c42c88caf0af2136c11d81430b8a102401585b104f6201440485cb122e220c6d288a084f737b47048daf04f6385a2d8ce2f1aca36747004409849e282452485b10d1e10241ec45c58476136c0e6821b00560c3416ac0f903763b0a07cce091b5e0b5407c8b1516061fbc57a43b783f2171477c83b70dfb3afc37e88af0b7e22ca37ec5cb1541114e0e682c71e86333a1dbc0f103f2171477c808906a21aec0e68655076e1bf4229823b1cfa389473f8dbd1012172c6ab46fd876e03c42e2857903ee195426d867302861bf416543b783ee07e40f880f1076e38c237ec1f703e2073416388291e8606bc66743b781e2136c1db85c503ee07c40e681ab0ad20b1c89a8eab1d12333a2e2c1f106a207e407881f7039a272c1268dc30dfa38c41fe8eb926da283c2e28de88dfb0d440e683cf109a0ff475c86fd100a22b47088c028dfb0c342f986fc9ecb0bdc5894f5d8c9a191c16384ad035e232a426c6c306a207340d5910d1099370e12681f106a207dc0fc81cd01e2370c71884531ccb08ec9b64dc3805603c432a84db078e44d46e149cb83ee07e40f881cd01e239944e58b3c9ccb086c718c5690f5e33dc08c49cb83e20d440fb81e7039a03c426d83b71c620b2c37591350356091c4e54e318caa0b1c6574df585f228b22c6ca0520d61632516cde90df9272e03b884d909a232e69d8ec2909b073442683e08deb172c47646cd8bda17ac5b9457d8f6a219a1fec30d19b503c60f381f701e205de74d86f481e307dc0f386551eba0ff42be824d0d9a0b2c06a80f11d923f0c74d838508ea1a144d6862d27ae0f14252847081e33d741fe81e703ee15f412686cd059605dc7ae83fd03ce07dc2be824d0d9a0b2c06a930f1f7628b40f8835103f20e141d983d101e2272c4658ef897c7395c73282651ab9272e0e68ee713952b0e4fe8ac319b5272e1a889931d711b3632682c708f211dc1e591848afb3d9416586551f863a6c1c28be31bbe0f5a1fecf5d03ee079c32a84c913960ab48028e9b01aa0ff41e7824d0c5211c67d8860126950ff64e5900503ce3f0c7ae81f107fa272c802846f08e207dc0f38e9b1f860ab476484c91eba07340fc81f10caa3e246ef83d51f7e093c117857d06f60fac9eb8df5110a1b3408b8d4d9c620d6473646cd839a20143668d4c9beb0734116830d0dc1272e7ae81f113960b2c6fa83cf078e0f349e1868525a137d626482b1023219340e686eb149e43e46658fb9199d272e26481e71f861ba4a368df487fb272c107417781aa04641a881cd1f860e141fe853d02ee06da7aecf5d03ee07e40f881e71eca0b2c7e18e9b1eef36a45024f65858e293c23c4f5d9eba0b2c2378f638d7619543474f5d949e07c4163864d03f243e45024ccf86a202246674f55837e22826fac1770a7a2b426e7cf17140936760be8d389aaf22cc450888f116a522c6568dce99f70bdc585486398162fcc58787f11241217e43185eb10bd333e7c48d3b1a7104ee6ce82ca824f04ec6e3812719f504ee095813b199d355667d81351c4933266648d571aa933265908adf19922d926aacdf51aa937166e281231c453d3e7a781350246333a7a7cda7024e337a7a1c2ad27221b5c7444f3da10634e277dc01f0afe03b416590050c8e4e5c1b889da9df322a417c885e9dcf21840c3474187123be43a04ee1803e140c1f587909d9306ac0d883289d870c3417b88f49d7f0d440e680891c5220242f588049cfb14f44428e7c9c23384430d8e229d73372c0918e289d3f22a42f888748dd30fac3744bb197622e7a0b1c5ef0bd620dc4fb8a13144e28bc0b188d09bc7378c4534e8f907623544fc8a171466058c5144e898c9630149c84e639802008a72ec3b5245938ee1568713065138861258e210b962f1471bcf5d17bd388612585cb157133c61308d04912f2e9c589892517ca1d245a7486d901633c444b886511061d244364e1f944628d44f98a4b0cd6373a602c3e70bcd2f8e264838507660f5a5e8cab91cb113865f88b9317a22ae42704be1879a093a5c6cb1515d22bec8038b02970319141da837b17020f422dcc3b506de11a42dc4a49849e16c41eb44bf915e2e8c25f8bf29473402c45947f5973a3bcc5ed458da6de1e8c3ab858d0fea17ac5c68ba08feb469c2f785eb147116362c68c050be629222c6cf1d0f6a17dc28b84ad0c8617841ee87f50be616344534bc98bea2de25c6cef317bd2dc634286c3079e0f3420a4abf957e36d251dcbe1115e2e345f94a0988762ab2502ca090bde17b42f58a049413282451d85f516e128262f885f31411094e1298be30a322f225fac25317e937fe4928ba717ca2d3c459816317ed37a62f785f31805377e1da837526952e061f3843a8dc32e043708f8f0a322f3a443cddf1c5e3a1494c8e8d090e048c4434de7949217ac51f4b598876) (ReplayFast.packedGroup 6 0x11674680451d0a35947348e5b0846017a090c029143e0dac1e8410d8052287c00d810d035e01ec0d482c7032d04360148a1f06d6310c26d86470052287c1bb801b095a069403d82c70dcd00a60908029111a04348828029024207c4270810d111a0dcc1b48655055a40147b085ab1e46103c21a860886e704340908029111a0dcc26f843307060f4226fc37309b200a21b9c12100520dcc09080290bf61384086888d0afe137c3228faa84a7094c5fa44df824200a444681f10afe043427091050bee3bd40fb8021055a4f5c27f90051e4612bc05d81f90caa0dbc327840f087a10a421a84df0dc215ec23187570ef215245fb85ef1469137e26f85ff0c2e388437892bf0ef6152462346f1975217ac5d046178d021e8c3ab8abd175217bc50d45ff89be17fc71086970f764afc2e9c2f90ba517fe3408ea30f46449444945fb821a048401485ff111915ee5cc8737172214745d544e1821a00a40fb8596821b00a4090810d09b20dce02d8616821b00a4090888d055a195408683b306e6377a086c6f10052016c090888d055a195427083d706d60dbc6f5810d0cf11386378802900b604844468021055a195426884e1045e19e412790bd06de0f54310908889c300a409090050296134425786f103f23bd4305888d003e00840f882ad03ee08c42c8857b0c0216dc4e885b3048e10a41e486450cae26b49eb837b1ba60f7427045d395c22b8c575927915d1138680280bb030e157c3e286ed0eb61d5c3d587790d02045c27085d30a9251cc3c48ab90e6617ea376cef31aee1bb45ab47c585f2157c80280bb0f8a045c270891316191f164a38e328abf157c2f885f313fd1ebe1f5837a821b0ecc08647379732242c5d587f115d11bc60fc81f11409185e71d85f9834e268a2efd0e70d0117164838b248b1b2ae4586891f16922bdc5ef455986e23b022abc5eb112d04860f88120827717b4601412183f2155c09086550a8e00a40fb81210276155c2ac84d9087229b43a7455f942617d45a945598aae00a4090813b03ee016c26c84391559155e014822d081111e62bf9396881307e4502413b89aa038409d4121824200a4116c1f703ce165c9cb857f23790486090802900b607dc0fc81e70caa46f42bf801f140a4e5c9e483eb06e20f5428a8fbf0d1e093c30e8eab0bc5048601480e103ce135c165864b0c8e193432a84791b3225ea078cee1261d00a6078812100520ab48028ec903ee3cfc19493d7081208b40fc81f1076f229c41d85eb106d08b60f881f7200a03b41db81a71e4607e41868a0508660a1c2af83cd099a08b46f48a2a881307c40fb900517f203b40fc86b908722cc42ac80311f4a2c721dbc50123f900a60f88028824f1bd477c402983f2049c1db80f1024e0224090802908721ae4018862d1bca17dc2ac824d1b2612bc13dc46704f5049e0fc80f1024200a42c6812703ee10e435c83510caa40e4018862d049a364c2ab8409158633522c6c0f1024200a42acc4cd03ee079c21c86b90caa3bec3168547074614fe12683da805307e401484928983521417c885e805303c40908351098207e44c98028824f1ebc08c402983ee07e429f8655140a10cc285868f1e8615a409386c3049a00ac5b88287078200a425a8de90aab17bc42540299cfe39847228e79005239ca093c4090ab2049a260c0f103f207dc1a881210caa13347188993099a049c3618a050866142c3e982870d1e0f0425285170aaa3ae46e2861711da225a24cc2871409114e2f9880511362f44455416f82de20fa1f8c1231bb90b560e6936c824307e40f8812105aa0ede41e85f311510b5677c85f3262509ee43388b482df20bc41a87ef1061048613d82ad01e207dc8028f3f06520cfc0b781f1065a4f5c76481f903ce073432a83b7045e0fc410d824d024208ec25283c50c5218b42ee868505d6061c26092e310b504860e680bb1b3e048443082d48243073410d84a507820f14314862d0bee1774090845287e307dc0768f3f03e23c8c05d81f9095e0fc412683cf0c5218b42fb8b7108a7114c1868cfa88cf218478e4453830e218478e8a0c87e307e40e68cd507e2218467d43f19522073466a81f903e2218422983f10786188421a8ceb1792290a229c2f716290fc626d81f10caa114c31286850e5e28ec67583bf0932177c17b83f088a712bc2fb85db0bba1264a4f83d51b920df43dc87570be6119c50c43b7995e180426d821b049a2abc314427b83f203c40fb81f1076e3be4229827b049a0d440e6858d0bf2399213dc5c501e207c40fc81f7076e05bc77c808904f60d440f381cd04c22a4403b85f91b2608ec73e86211e7a05c467645f980ee0d4404481cd19ee0b2c79f8bad1e79171607881f103f207dc1db84530b1a3be22bec57d10ca22d440587f1114115f6430857c8b1b136c2c68ad11e7e0b2c326864727220ecc256458d89b614dc25fc5f30f89114e0d584530ad10ede13d81f106a207e407881f7039a0ff4204824d076e3ae425f936d0476283c16b8cf7059603b4054858c8b6310d40c3458d95a214dc28b85f3176112fe1a8816f039a03c40f881f904f60ff40f381f7081209341db86c309b60f1c7ae82cb01da02a45fc80bb039a0ff41a883cf1b8a18a41e684db1d721b0c32a8ad10a6e125439b862d0bb22dc44308cc91d8510267a783b78356)) (q (ReplayFast.packedGroup 6 0x4b40298dfb0d8e06ac37293c71b9505be21180290d1a0fc209cc45302dd04ae014800506621804702906327a9001601483370272001424a40638be617ac51940058272016c014800509b20b2468e400580520b140fb81e7059204e44e3805b03f204ac19b83310caa0ea41b5944507460ffc002923302ae0a6c059886a800b00a419c8139138e0cc419b83a903f207dc095836b07460fa420281e7288a19541628caf0af20b244c9829b20c22f842f18005016e018c37085571761018e4c9835102fe018a09cc13900521a1c346812b05aa0ddc19b8b3c82730b5401486870d1a04ac1bb8337066219540fc82c903ce07dc16283a9195e04e21bbc3cd0796157216ac2d500520cc41a88337067207e402f842306ee13040e6847b08e21b0c6aa447b941e0c646f44377884607e416a812b079a11ec26d42d5825600a419b838f072a281208fc11f025e048c6b5411f9af6047c6d3412b825600a40fc833706720ddc014833705aa2cf2238cd8d023e3b0c6e381ab20f90f7e0b884f885ab00a419b81f902560ce416a83778d86126216ac02902560b240fc833706624d041d4813909b22e5a09cc99302320d4408b849282331a3434381ab023206cc00f80b309f206948b583ec82570ddc01481f906620cdc19c868d08460fc41ef84710d86016c02f81cd06a2093424b81ab05aa126c09c812b1b4d125e0e68d3b09c23b0c79e447187be00a4346842307e207e41988351066e0ce44c98471172e073411d84de88e30ddc21181f703ce0f7c01483370662125c0ab810908e1125e0148331067207e41bb83df039a125c10d849b8dfa3be224bc029066e1a3421183f1066207e419c81ab092e192424d44e19d861e1226fcd550981126e502947102c5125e0148331066e0ddc0f38cf082c7378c0b18e8e87bf00a4346837708460fc419b83df09b6125602d8b3c87bf00a40fc868d08460fc419b833907be11ee014833106720cdc268805f06a21a342608117092e0c340b18dfe88e33ec467843df8d860f3c20a8a0486ef108c014833106a20ce4346865506ee11f40f381f7058a32bc1ef805b049a073473243df8caa00a419b833108460ddc0f382c503ee32bc346847d03f20ce403b8b9706a2073411d89931ab235547128d8d0303060469c43778af200a421181f906620cdc19c868d0caa12bc0f381f7058a0ea41f18caf09b6016c14d824f1d56178c2d7800507aa0ddc6a2842900ee4c3c05b899306a2018c0bf8de91c3d05fe29e835107be38846c78df902fe356a211c2c9005110260d588ca87fb06ac0d9910887e31d3423d43df808a45d21d4c57927690bde58582f71151092e1a283431591018e29e8e81049617ac2f78ab91bcd01162f585f311a900a632a8029008a143481c806286e7351427c436d80f606820c8cd9f025604e46d94117913221ba07cc3eb1d81018e022802903e207e450f8a0507060f9c2198c3c808b00a432a8045055a287c2bf80630bc242f41b68679008a079c1568029251e287c3f390051d9207c42bf8063220a03e42f081f706da08bc1b493d706e202ec0fc84a5095e2adc03d81a7035a06744d6824d022e0dcc4588191116a1704455437399d62294605411786e606446c1811705f222a20c8c19126de1e8c3ab855f1de621c42f8889486e733ac66a886114750db61b8837286d305b4283845507d613f207cc029143e07c403191050811018e0228029055a287c0318165065a177407c85131f5103e602282ad03e200a403190050c02059419685dd156e0cfc0d385f7143e15fc3f38ec901a202ec0fb81f9251e195403d819d0d0a03e41d4836906da275423843a98bee15fc1bc84290c422a441e293e706f610f411d81870ba6118c3ad87ab10c24dba1bcc53f0c5903e625784db07664f9c1e680f9030d064666a8e9e81f321842338cd51df217cc41f40638052011480282ad1d92195435d81910c120ab419f86550d76430c50f857f200a02ec0fb81f903ce1f9c94783b51b6a136c11d8b590b720dac1b685ad26a214f40d3843b110e018c6ab86e107e203e20c8c32903221a3a022c029143e011400d801f004233b40f8826086e70dac62183790b6e39748d585b30fce136c015824714910bf6366895d180501160148a1f00520114086802106ea07c49cb4121876a1562086c371143d01160148045021a048466e861d167630f216bca1f032715fc093c6d71809048601480450a263d8a086c029008a0f9c50f408f96820d04582404583e200a402281e708f2287a031c6f5024e0bf41ef404999fa04d47144045805201140f88a1f003601ec531404583e200a450f836b1886176432a8045217a012426d86790c022e02024c6550052287c02290bd059602ec0fc836b188619cc024860907a218740328a1f003601ec0fc836b188617741a88e6703264db45078b2f17c60b5c2d840498ce611fc01085dd06d60d74257849509360fac304822f00920194688404984620f54017824d0c160f741a8808f158621845c68d4f17ae012421183a90e861cfc3c585d70b3238e472180631c69023e1a8805f1cee39c473d8d5d17c6023a02fc3fd011101160148a1f004217741b58c4300360d4432a82310c8e04344ed8cd303f208ec090807b00ca10ec305861d0d1e141c29e8601045e0b4416380451586360c6e3811f1b19) (q (ReplayFast.packedGroup 6 0x37da211ccb50c860ede830943a809f14e4735402d809e07dc0f38e9b005a12bc16a83191eee3f0a18cd4511e0907863748fc2809f0b541559011009d058e0e48da2809f00b425782d5055619540b1900503ce07dc02781e1050a1d447d881152692233a175c369143d07863cd80af8bd6212a027c65505aa0aac0168163066240140f381f7015e013c44640af8ce20d2c931913f05ce02a402680af1ec20eda0b1c02d05aa0aac32a81e105d6079c0fb82850afe287c18c865505aa00b40f082eb0556079c0fb82850c9212bc62a81628633195416a802d03c20bac15581e703ee0a1432484af063214a443b4381802e02b408a934910ed0bae2aa84b4845b3ec414241e183c20b241168a0483c3079c16a81f703c200b425782eb1f624c3c0938a0485d70bac3218cf083c30b54155865503c20e047538a1f05aa00b40f381f7084619c425782ab0caa0a149878649022a129c2978162870300b40f08380884719c425788f7047614d4227887687e3062c0b143818f3617cc25a41e185aa00b40fb81e70702033415586550ce207821dbc4af08d10e0633884af055619540f082eb820e4074015815683c33ec401190bd272d03f6269855c805b00b450280fd0a1e0fc207ec02d01c203f2016c2d5005a3c1c07e41038cb61974186888a805b00b407ec30d076d018e2b5859e805b0b5400682ab0caa07dc0168331200a223405d80cd008a018c33a91f70446482c07e91071ec23a94591833f0b7a17dc78e86170cba4d4c2f58bc4809f15fc0278a0480c70b540fb802d200a03340228331140a3ec4027c5971d8101161988d24805b0b541559011008a0b540fb800d009e281424984531e761a043d1802d0a16040a027ca0503c20fa428286450c86013c9cb404585aa37bc16a81f7001a12540318a050926142c08187a30089040e50287570ed20e0408185ef173a2f6c6be82ea8207284c51388d121ea057c1be8fed07ba040a1c0c7690eae17ac2f98423142e28a4175cfed21ea0f741be810280c70b540068493005a011685a80451d062ff2022c5eb148100b650283ef0f461eac37b87570ed21df4022847b005a2e745ed8d7d0fea246c87a8ff11fda02ec1be806707ba3c143468412805b17bc5098a2711a2110487a8ef302be503c273802d070101163d5877d0f461da43ab86f700c601142f585f305d6108c50b8a290a9e3fc47f690f50852019c1ee837d081d125616a867103c328140f082d488a707dc1558655074e236410f82851f6219240668f9e884701142f585f302be28a20f0c3e903ce4e5c0fb82ab0caa36ec6a2810727fe3c440f086a885ab108c22982d48927124c2f585f313f1070670e81c11d31124e4fb85ef168911ee5f685ef145d11c647684538bd6108a1f8c38f07e1108e97d85ef238d0b562f992ec85230cc400282d505211026002833105ab0d346dc4291855a0a443f382d4875315fc33686071ec216ca193c8331de620ba148c005055a0cc4148833f06524014054930f03ee19541568ea7200a02ec198833f065205741938ef507520be45808af311e62b9c8a98e870df10ea62f582f919ad0c9e1568331067e0ca4802832704be3cfc5028377866203a43a08fc285230b540028655055a22347538ef505f20a442f585f313e10a4655a82ad06622bfc4f788f116122bbc5728291037e10fc95f872d06b50bae02281bf00c50b565df88ac811f331404742c58c0215e495541c184a205745b141bb8376070448a429b96ea17d451f42678dda157a099c435071e5152097cab9143a17c4501412d8a2e17dc5be412b80ea2ee208bd2bb064d014e1c28fc2809f00743c840299eaa202a002c1f90052014c002821900521a34029805b136a001408d833106a20cdc19c8687022e0a6c1f784350f6237f42fb82eb025604cc1be804f0bb20fa42ee82c903ce091ca22812f020a19e40968d930a7a457c5da84af0372068c21e82670dc2391c7408e750b32218a133c35125260b1429e826714b6353c2c685f31449099e6ae8cfd1cae099c02842c5a1221a643ab87bf08c21df42e288930a950a6e014805300b604ac5488337136a0cc416481e703ee0b14831812f0cf209ec09a8fa5030109ee2f185e519da19242bf810500be0fb209ac065025a0f52097c05b09a2317a08bc029066e0cc44c9405f82e202e2029c00500520cdc19c868d0d0e04ac211805303f2017c21a87b107060bac987824d022d04660978cc7026a35ea08bc4351bfa0fa42fb838f06620d4419b83390d1a264c14d87e1095e133408c811704f621b214dc38f0e22073408986eb097e3be2097c131025e337a02fc05f00a63e94014805306620cdc0f3930f023f511423c405f82560014014868d08464c4433c83390fc6017c0e68053066e3cac19883510caa293c3a6864f08ee26542578dfd0bb2047c2be85171ed6221202fc0290662017a0c0c6551df9014e002802906721a34343813300a505be343817e826710d4a4e4053800a07e4211812b00520cdc19c83310d1a01f402987e106a2264c0e68ee70265047e204811e826739fc6c88d5d1c5204cc0c0405380520ce419883370256108c00281f902de1a1c1188053087213340bfd2d1025b004c1dd802106ea4e5a029c2bf00a60f1c1e792d080a7136c23f89931dce07341a88e711b2238a467e8049005a) (ReplayFast.packedGroup 6 0xdd40028053064e0c8c0f882670012049a029c32706460dd400281f104ce00b432a805303f20b242a3808d045a02ec19281cd09b614f43708e2d17760d540dd8f710271014e133832306ea00140f88052864f07c4193416b8ce205aa1bcc53902e24d721bac323013e099a193c323041e099a191c1f106450a6e14d82478bd6091a14dcbdd17860a6c28c8bee85ef17ac17b424798122f2c5a78ba718062c4c193843f048d0c9e4928b4f17d22c4c6298be485370a6c5d84323805a07e451641638d0e13640b14319a302301a175c6b51c050b7e5e18b9f1fde2fba14dcb4706822c2a148cbc7174612c45f9427b90820dac7da4267805a07c40fc818684c30fb42f34247854e1c9c31c41d18ad610fc4ee417f86461a9c2f4416f9eca22ca09ac397199504be2fa85ef16f500b60f8802c821b2c5c58c402d83f200b2078c36f21dd00be35283fc805b00b401792f112ee0012061c1a701850236257823b086a1bca017c29103ce00bc0789005011a51641bb408d805a00bc0789005066207dc0f38291055619540868285011a3ec41238435015218a42ed832c821b11a4016802f01e22cc419881d103ee0a4400682ab1e76136c11d86810f4604bc685802b06920432097d005066204bc1758d94825f1d5c05d81cd0b463cfc71780ad28e220142f9832681e300bc0e8802d052203c47dd8127811a091c16b8eab0caa07dc15581e7050a192402982c9070103c6017802d052203c4a2c820e81e311a401781d1005a0a4400682ab0caa014c164854709b608ec16b83250ad2073429e81911b61014e21a81f703ce0aac7828695048e049c0888f1921b60b8a017c1f703ce00b414882df011a00bc74d80f10662401402991e8821b3f64194405383ce3f0c2bf865500a60434127812f08ea1a144d6862d0bba0f141bd412f8afe0f1c1e7837b0bba18a2086c24d025e1a14237837907ae0194086412f9f7e3f1c1ea810d80261782078c291005e51640f3846903ee3a6c16f808d03a200b4006810d0e0e093c09a80d501e2014c0b78475135a17dc0978b870be617c4415882c82df12bc1e7922b025d04d674d8919079a0c62086c02d005e0a4423482df011a07dc0f3824d20c6043406a8ced00a604d2086cc451d360034782891906321a3425783c91bfa17dc14d812e805f0a4423482df011a00bc80280bb1e760744016800d021a1c1c26d823b0d0239a43d1875702de0bac133416f839a047e1ac8e2e821b079c32a824d021a2edc7d294450afe2fe42f093dd0c421c42086c24d021a0f5c1ed90af00260dd403285e0821b136c68086b90e3e4b445fc83ba811b07dc0f382ab0caa19dc14282e90afe4052017c02d03ce07dc08f82df03a20a44006816f04c2079c30582310e0e04340bf823b005e41840464261849a05fc1eb827b215d05fe26d8d010d7205fa0b7c02d03ce07dc08f82df03a20a4400690251e0a3e240b7860b04621c1c26d823b04c202320b7d063049a05bc09a8d01103e33b216fc1d103ee079c234802d052200341558655048e00ac16f94591d3611e4198854515e207342bf90870c9e0b8466a84950a7a22146a644958a060fac54c447983ce11a40fb82df1d360a440e8800d055600b432a8479050a15fc2648fc3063111e6755802b048e07dc0f38e9b0e0e11e4782868d132a1a5223cd459039a3a6c32a80d5120a1254880853d1a9a335444242df848e0a440e881f703ce00b400682ab0caa0b7c198900508f20a147d880a9099911e638384db047639a41a983491cfd0b7e23c82c90caa07dc14882ab03ce0b7c142857f0c920aac98781150db911e632a81f705220aac0f382df050a15fc3248eab048e07440168a1f07033c1433b82ab0b4615a41c09047036a12b41e180270c510b7e01681e703ee047c015824703a20a440868f050d2a126468083d6821b1c1c26d90af07ae11e40868bf883a3074414881f7005a08b41988265911a165c4868247086a1ec41c190c0845b07dc0f3822d04ca049c083901d1e7206b4171422d83ee079c123822d04cb0334093422d9e0a1a1c3d841d1852200240fb81e703a2038474d84d7063100261559049021e08b4066800883a30a44132890d04ca07dc0f3811f0936074406681f720c233b2132c1d1019a0b2405d84691e760a44016802b04ca0b7c25f86b90c3a364c2fb800d095e0d246a9812e897f195425f868e899b0d2419444c19a8a1eba25fcf070e9e239c28a42df83ee3ec4446802b03ce003415586550926178485e82df06521c4c25786810f461d5c133426583a2033416482911e0e07dc0f3802d0caa047c755849919da1d3c926861d04c912661dd827b802611e2132c68f092a14520e8c1f703ce401413d8499023e126a046ce511aca396c734808d03a20994386449b80b604d4127411f9f4a047c1d14499852200b4015900503ce09ec13085f703ee11a400682ab0e9e126409784af172d12666a2849502e23e7a13dc02d05220aac0fb90051e0a1a1c313906304f50ff61f685e08537125c1fe82e2825f0a6c7518ab90be604ba14dca0d0535049e7d88127004508b60fb82ab0caa0e9c10f822c892f06b40da84f8892b008c1f5890489273ec4793802288d300b407f8291805a001430184691bca0a42234c469005911ee30186b50f6d11a600284538d6a180c830943b0c86)))) (q (q (ReplayFast.packedGroup 6 0x8a45d942d99e3e2eca154cfb31d9e09da0f8d0af000a01720bfc18b0011020e00493cf00120014041833105b20d2c93181af07e5020e004867105563aac5d9400980120ab41988117001209740048331055a045c041866f00120ab40028655200a00f40ea8751221615cc327408d86ea208c4d284b91371020e004808d01060bac0bf81eb001207f415680050caa37040c787dd179a05a435380231f6242f4094417f85d600140048331055a020c32a863d20620aa407380e31b423b147d881f11daa36b49298f0107da05fa0f8c6552186001410481f10d4636b2175c08304060aa40688a7c85af0014a49414d819a03740114083810600241568331022e0014a4980088107408c00480831b820532041c14d00120ab419880050552045c57c80050cda020a0a6c14d0012053e1568331027105360a7800905520ab4198811701ba033412f8005029a427c88542a9a00a002214dc2ad0662045a0fcceb50c49053e00482ad0662045c12e8009000a0ab41989005022e00f432a910b0ae6053c0a18cbd0c9d053e0048005200a0ab41988117007a442c0a6814f01520ca435390c90df5049e59f8b2d09622cda041c607010500b601c8b38801300b419c800901b2049c17582ca824f049c14d802d03f20014154812705ae34bc17a8c60875300141c642a983fe04bc093c02d0672002406c82a9059603642898ebb024d0aa600282a9079d0b561858324855300b453c800883f307fc0c9939c805b07e423d802c848f230c2f888bc83f3001412381f914e1099e17a8b0e83f307e4123800503fe17ac1fe4247800a25a4185800503f207fc17c85eb12c907e6002824714e2091c00281f8848f00144b4830b000a17bc3a3402d805a0014115c5790c0e178ca3a8e4883c300141d54083a87e1beca3a808283a317bc2f58938809f0014115402d805a0cdc002865503c2091c6b182670d9e07fc16a83a90552013c15381d11a5d09961328b6a83a30bd44e289a5132e0bdc0e8898885ab00b4133824703c21b3c0ff8655066e358c00282f9156a0fe416a84230cbe0cdc3f285f10f461e8456d8ad70eae15ac21f8d771c9a1af2211c5f115a90fe655a8ad915fe25944788b0715de2b942e490b50f461eac3ab877d21ba0fe40df8d4886ef0ddc574426784ce00b40ff829b85362c2c204c5eb16250a6e0028c870bd6299a133c005005a07fc204424783c200b4123826703fe108c14d437786ee2bd2211c02d04ce07fc00284099a5e0ede2f5896884cf091c0f0802d0d6a33fc3018515086a0eda123c42304ce07840028409048e0ff2211c2670caa00b419b8d2708120be421185f10bd62b72211cb090bda2b62204c40900590bae32382ea8813180c35b8439076f18ac175864304d250ea133c1ff00590786211864d05620abc016833704ce140c0f087911b3212aa133c423054200b40ff8655066e142400283b7009e099c1d483fd08122bd457d8b0f11ea110ca18856b1dc9102617a8408868314641a087288813013c4b58409135d108e016842308923b84237c1fd066e11a60f58af088470edc01683370fbe00149b44409938a2694464856b0ecd099e13389b887fb26fc17a8b0a876f00b41db8655066e142400282f912c60c2c32f89611176257c4b381bf096e14642e08ed6876f00b40ff822d800a34ba027c04f15ea199c587404f8cd219ac5e3402d809e00b472583b683c7004c1e8404f94e600b6027822d03c60014016804f045a061c0f183cf861634bc192c2f905ab17c44ad422d805a28b416a802d809e00b443d8005025e21ec192418d831a24ec2fa8986809f013c0028655045a108a027c3b7009e2a2402783cf0ee62fe4811887c879f013c00280e11abe11c49b443c786164c221e2d4451f890dd61ba84c3096e20621bac99d0976206a027c2cb0d0e1a341ba804f076d048e2f989f2809f013c09143b785aa28b21d4c97905ea2b4a1bac02d06e90e064f985f515bd0dd6811837486ef12c45814375800a0c94097432789622ba2192c9690bde17b44f3432386fa3f120fcc5ef03f107de0fb89c885ef13a44dc89a50962265a16bd443137d099e17a8b0284cb12c45af422d8d6a180c21a82990c5507e69ec893c83ef17bc49e41f18c7a35fa097c12f141617b452341e79f6209820c6c5ef0bda24ba091c0050caa180c016863d084610d4029c62b1eae418c20a804119d900b62b983b6801300149b49367000b00240168331055a001411192231e0a029c986930e800b0014091805282df2e641bf8b6a8247002401682ad0caa0ea4446408d869a354a016c009011a00b400282ab0446417a016c00925e202340168123066e07d40fb82fd0b2e343a091cfa300110236004808d1f920012046c0090cda3f8c029c02d00124bc40b781f905ed002632a8053055a08b40f381f7011a0a1400487fd1f610026029822d066207dc0f382ad011a3c140f8826706ee002479f84cc811b014c198822d1e0a0ab41338655064602348618a1f220a0f9c30e9095031a1332046c32304ce014c0468331045a07dc132408d845a0c8c1338053166207c419881e71e0a0ddc046802d092207dc0fc82ad01da15a40e684db1e7e02b4a38853d0dc2377471688050246523a116c05308120c8a09cc25d022d014e029826703e20b5a093c51306723d0c03881a080a7) (ReplayFast.packedGroup 6 0x453452e8909013e37ac3008d1707ba0fa48c991b90e060edc8dd85d1886a17421dbc5892569039e17c80e7041200241db835f01ce082400492a5064a1ad4a4443b781ce08240048616841325b40028d1682f70fa43eb40e785f208242c1817b053600149b38325076e18ac2f983fb01cd18ae31c830b271625643da43b782f600141db832502f600149b3850b0caa086481c417b85f20c94104862b0e0605ec8dc851d0cbe12dc7dd858c8cbf196420eced706aa1ed20bdc209237218ac381851d254a08c48dd84bd1dd242ac3da83dd02f60cfc131867d083918ae17c92a50bd617cc52e9239124505ee3d5877d0f461da43ab85f302f50b5e0af908484130c942c1865f0c564a949b3900505ae03742e486bf041118ae00283250cbe1724315465f8cbe19ac00283b68cd70d7c32fc3251802197c33592a526ce0cdc0f581fd237919ae17c8325000a197c01d87030462098c20e887f2375107625e90ab0f561eb43be87310606149452687d10f9e06fc1a1854f1e3a10741ad465f85f218ac00285f301cd18e618586e28c570be430bc5f3124504b678e812d0f6917ee3008e05029e17ea2ffc601000a10d414c86288bf710d48b045e9855a04e22ebc50f09ae3eda18ec33304ba0c7409c45d1871e2cd218ec55705760b6a137c25d0aae0ccc7bd8ffd06563f1c18e403b886e1ae428583e90ba23b74208803b04de2d8c0b889048ba7097c94b455f8abe008a2e8c50507d236f431f8ee28b9b17ac63245c987d204a433e86491bad0fd60d7947082f723344f689e913d612f41fa908502f61f6a2e2c3e90a9916f617c92ca85370b5c14d45b7a8ca2642234c30d08d1087e10f8f0c8b63006419e4043808620422d6c30d06162052021cd6d0085169e32984491e5e03d22ccc57927610c9618583248afb13745bb43258afa0c922cbc33f1ef5163618182f914a515f600285f1113d0bce1798ab489c317cc270457b8d6e50520f0c2ab03c1157e00b88808abb0014a3144df8d72137a2acc47f1959155e2bf8c048897112c6d445558cc6216229fc5710f0114ee2898eba8a6b00dc36a452f89ee4802294c6031bc914262f588ee89ff17c482c44e18be2274a105c25d1421010e32984470cee043c7208d8500860ecc92740f1841603c226fc4390a0251a2266c33b1635130e181928a89330df424c44bf81ee108a25dc4470996365a25cca7700b22372256c65d0cb62852255c30b09d1126e8e684b31ed912668e68f6d239645ec86e44958c9234c46f8415b8c92214a079c0f302b512469af912688f70e641c38f5888f3097c943445988b217444ef44718c0e19b46878dbf219111b6301943e88b317b42f789d288ab0bcc534431f926217d44be40b984be0c7c05c8022875714146f9436d801200144cc84b3134d0bb600480052661082e2f885f3125d068628084f881e324e42fa898281cf0c2c49540838c0238146f5947516ee16da022c1c9196206cc68d4009808a03c41d580090ce2039c041817f81a20aac32a81eb1b423bf4552915481cf011400483ab055619540738ba506d9039e1d58009008a19c415580e701060344071820b05d1039e02280f100120eac15580050caa05fc06880e701c61acc6ed91a9041105fe004804501e2144c19c86710556001475b817f034200e41a78f9d05d905fe07891a9075503c60048045075603c40bf865505562e946ec417f81e205fc1d58009008a3c1c33882ab03d6115426d80830ee211646d044698616207222cc6550b7111560049459008903c6022800901e20eac155800508aa020c071846888ab0aac8158455273903c6004865507560aac0788ba5008a0db604187711b42089495440f180120aac338804506da05fc78384db0756001432a808301a2038c3b886b301e2376c22c8f610412341c015944b22310db619c80e70a220db2235cf9d176511a67ce8d0686db068401c836c8847197469442938526281a174cd450e95047e08f8e68808b002402282ab02d507660209274808b0764022800883e3173441141d983b2195400482ab03e20ba4112842303fa32ba211c2e91f2e07621fec2ab17b240aa174c0051e3e07660ec81f1001219c415583fd066e00f40f582e90ad2111c264853b10ed0ff60ec81f1001219c415580050caa0b2417481150ad2111c67241d980124f3c00481f110aa07621f8c6b51ff1076600481d903e20ff41f887fb1e090ff600481f10ce20aac17481150efd076600493cf03e200241559087000a07641fe820900822c421fecf7303e30ff4041800503e21dcc23492f104510fe636183f883e3020c00482ab0caa108c0418655001219c4074800508d208a40108f1508d607c21fec083001219c4155865507fa0b2401e81430ad20d3c9ff4469801219c47e043fd8caa0024155808307563cd41fe833701d211a21fec65500120aac04183fd08473cd4338884687fb0ff421180831b9e03a422581f188da07c21fec00901060354155865507fa3cd475943fd810603540048671055619541fe8b5b0c9d0ff61fe80088847002404180e901aa0aac32a846b0846494c2d344238012020c23584230ce203a400286551efd108e0048655055619c4041846b0c9e0ff6002882087f334d47f343f3801a202a041c0831e520eaa1e7c607287d0eae004867106eb0aac00282d885d7)) (q (ReplayFast.packedGroup 6 0x9a49e780cd007a002432a806f19da018c7e386ba8023033401e82ab0caa00442ae410380661e6400493cf019a038478381eb007a02ec15580050caa00342c18fb1253612ac03786850d761be479d82290d021e8c3ab8103053614f425586d70dba1ba47368e530f6a08cc4b741039a8a374c1f581b51c0e18ba037c033279e033419b803d1f621e6415586552536038405d8009000a003410980631b7a1b8a031c033000a4f3c07080cd007a3ec43cc82ab0caa4a6c25580091e0e07ac00685830a2a0ba479d86810f561df42f8830b048e26044c5805912fd00ce0378103006601bc408806304464c347f5942b022a0b6a031c06f09860034469837b100e17c425e8845216a1ea43ba86bf0cb600cc33b806f1022003414b8855086a470c31485f71e3a018c19f82110afe48c416d437b80de00cc0c1cfbb060d00ce03780330207204491c86be806701bc01986751022088c6a886be806701bc006866b1022160c01984db0be2211435f8297291210d473486b50c52470c2fb835308cd00ce03788d3001a19ac85a87a11d42040c4088183052e0c1ca4484350d6a18a48e185f70d2e21fc01943078be221120c1c6bf00df060c045806e8307060c1d7837b00de4bc48e58f6d001a253425b851f1d461ed42fb833f060e0ed48e64307801a197434087a10ebe19d421f942f08460e9407b8306876b169c26b8b4286f711cc0c1c3af00de1364218850b08661bcc65b91cb0306126c1bd800d0cea0ed46204183871e1a3c1ed8225030511ce1d7800d1eda19744a684b70d021e843af806f08621b5428784d71e2e3ccc21e8f95044a3c6424793f488631b341d7c06f021b19d4111901d261a0b6a037c58300de043426783af00de2f04086c43100de0434222c6b909b21b3479881a91e1110c603792390219094e03a8433033a06bc9b8410d821a01bc00684d909fe142c2198253093632dc24c81e383c61032129c4d9071e112c78f818908422634857418399c6254c23e410d80de1aa426c805b0866364a037c06f021a160c26883ae821b01bc12a810c828f032c9c2410d80de03ec025c4d10096051a07dcd61099606d40d493790056519a037c06f0c1604344a68f6d096e003425686810f561df43d0875f1d421e8c3ab811b059a1b341f78183239a3fbc21f825323963e1c28f94731db23b5c22284230132175407d4253813e1b320c1c00d021a25347b684b7095a1a04366806f0f421d7c75080ff04a501be086800d0d9a060c19d807500de0d3e06d853a83070034256810d129a3db425b86cd0d021eac3be87a30eae060c35e4253a3963e1c7a5851f0bee0cfc45f91050e8a3e2c2188023020e20920c1c10d0d9a135c1c7809d1e2e112c7c586450c9a42bc45f86d905ce0d3c304410d801a043425c8183052e1acc22d84130f521e843ba8ea104a5060e00684b9052e116c08686b308261ea43ba84ad08e607cc19d805b049e079410885f10b7615ac2cf85f70c5226b40e2810b1f9a032c2498ced060614f413693f1030512e6239833b021a1acc256800d0d0213fc03a85eb0b1511ce2398297021a1acc006845b08261ea43d087751d4212e4129c29708b612b402d8435049e18a40f281f3042217dc0318a450d2e145c1298d451e2112e635984130f561df42f8830314ea12e45404473821a1acc256800d0d021e8c3d587570efa1af427f410d8d4604320c1c18327190436256800d00b6135c33981e503e61a3c07a86fd052e093c4d69209042217dc085815702b211cc0d381a907ae2da41d288570be21c342dd85a10eea1ef4832869d06860432386cb6716da30bc5b046fd8ce613fa095c12b139d1be65528dea8def07ac37ac229212e10e44d5436d86160db21dac33f0f6a145c4ba437b8c9a192c92783b507060f9c1bd46f380e60e4c143449d8cee0cdc1558569093915062648447007a19545788877076606cc2a046f181a234821d5c23b001a0bb485587a30eae0aac2d1856907561ed4376c33f10490eae05d851707561ba636e88928dcf17c42d646e38dc61b9632c865d0616269a371c4ab0d021e8c3d087571d421b5c36e907f0bee441236ecef31aee0c2c4cd46d7957a0c2c4cc43af821e0edc1d7924f27c517562ea842e80df0c147b6894d239a19746a3868080af01bc06b805725051b56255800d1eda25348e6865d087e1a043d187ab0eae1df435e833b00ea406a366c5f10a5d104e181917e8103042c04043898a1e155c1c483e704da104a361c34f212d1afe2f588e08b170c0c5588a9b1a8e2a3222ec7570e321e0c2c591a3058211743cb46bd8d6617ac1818a9b156223a454690dd037e0df42a7934508523b7455346b386062a0a354c00509fd1a8e93b9093070a113416d40eb9e2e03ac0ee468f9d362b2a339c4d7013a112c06782da8cd70c0c94444ff860613fa0efc4d3000a0e3c78b81dd050e35d40ef465fa6fa0f9c03a833b1bb218e62fd8a008c570f9c1c18c3c833715e430081c5066a144c0cd4617936e30f22fdc51300e24542274c0091de1066e274819b0bf517fe28390531ba515fe1f383830afe4b1a0cdc1690196066a2fdd1050bc6097c01144e981ae43ea182c4e9060a2a0a2e9d3c50bcd0ede01091c8864b174c7ac40e78b060c9407385cb076e00142e789690bf617fa1dbc0e70cfe17042e58325254a) (q (ReplayFast.packedGroup 6 0x1a5c3dc8769210a428c0af83dd26fa251210fc57f089e141476e9471092e0e4c0d58c6683c7001412391c310f201bc2b5906704fe08ec26d851f0be221142f588df086a078c1be8edd0a7a162474641e3887e078c23082a50eaa3a840574183843e0014007818285db110c7e7421f82de087c04f8291800a003c183421f80220014007827f038605bc83391c30be221147d38435071e21fc1ee801324ae0f4474a84af0eda1da43df821e84ff2a74180888e848f22bc1808ac08427112c9c4839d01ca11f20e1c97702df003c0028011021717ac46f4101907a0c044f0406fa676220a007c00f004f1364085400f828201bc007802700cb0a5c22d402780de003c338805b00ca10d4a5086c302d61314755802707aa0e0c1c9924e801f01bc02d800f000a00440e18297021a07940f9824704262acc5de8bfb223e04041be829102dd04065f9856b177a10fc2f88b6b086a18a42fb85fd08c2426c3aa82a51d422cfc2e481008427016c002827f06fa0dfc148849f222209945af8b7f0ad6447c1094291a91210d4342840d0026493213fc29700b600142f8827f086a18a42fb85fd05222a741b68ac6852317dc1768f71052215ac1b6837b0c6e0a942308b370eaa1724750810086f7426c08e9241121e0fa49be4291978e0a441b6cecb1f0d0bb65e78c0b087e12c488f856b21360a84152820b16a109fe53f8b7904ca2d7c5bf856b05d9091e5cc8bab1716147c2f88b55086a18a42fb8f871b261efc257877d0a96503c0dc890b1d5a032c69041c38022070c2f98a3483870044007806f000a091c02d827f06da070c999436d80b60df403284350c2e4934009840f12ae0eea0e1c1c30ad617cc5118a4b09620bb62aa81e306aa0b0477f427f92ee01ba123c0110be62862111d0dd0eaa1d5c750821f8ef21f3210ac2b31ff9070e2f98a42830b45541f388c70a7505de3bc87b90f9901be0078177000a01ba0bbc00f030a070c0bb805b000a17ac1be8011158a2fdc5d38c091796236c2b5843f0cce08441098c0d02562d3c15294290e3a1e1c38b89250ed60b0c03a80bb2152146c5f242138a3e15542c4835508ba41c2108c0110065078e21f86672135070e2f5800f000a00440bb8c09038601be02c804b80de012a0e1c56b00222e9c5fb8ac50b06236c5e5843f0cce43743aa875b28522d3c1598a2d0f2a04ac7fe82c121be30320bbc0110b06043451641499566452c547400f801e1354085c05b01bf042c84540338b0628b2007c0330022003c0a480bb01be033c26b867300b605dc0e1829703ca01e407a810b02b206e40d381a91f5e215c37085f112062dfc5b28d671641070e0078673030b00444ae417780b2416c720414989ae016c510412b85660d2c7fe400f80ca135c02d809d071e3eec225800f215d04861fa8f1080cb00440c2400f819e037c02d84d70cea088c9868d73220e003c032894b07b502be5638ab3153a2d3453740338d4600ca056cac7153a4b7c55440338b06004496a8186802300cc056800500220c3418585f3101d02b6019801106060c342f98826806700cc0088583015a0e9c08f8311002202b4019830b015d047e00281c2815f412419f8f07001200142c180fb001a17cc0788931127e24dc25e812d053602ba056c011015a0504019406f821e19dca0684d10196035c0118751076612a202cc2b5043d00ce0378f070066004408f80590bd617cc0048005061624fc499893b116e2cc42e2892d1e3624d202cc1491e0e00240028011001a12ac34087ab0efa17cc185893f126624dc02c88b6823f01bc6b78032815f24fc49b88b7126a24b47c9840080df01bc00880ad860617cc185892880df00cc008830300de027c2e6406f815e0044037874f015901be181806f0022003435984130f421eac750877d0be627644f187cd13ad02be18180110cea088c6a885cc80df00cc008806f015e135c0998435071e4882057c011015b0c0c2e6406fa5aa00ca031c303150100ce0088033000a160c18580f08067004418184e08023018c0198177002201bc056833703d64f3c01e82ab000a195433b812b0b4615a424e92231dde0a142d48abf0aa2502a056c03300de018c19b81eb279e00f432a84330de2151c0088177015e00cc00882ed001a42ac3d08ea10f461d5c0378177066e4f3c01e80bb055600142d18f3f015a063ca3886dd0bd62cac5c78e9d171101be037801180c600cc0f593cf007a0aac32a80cd0f320044090811e8293002400286e48243142c26c8433070604840f1413f8aae09b45dc41218cea441c2dc411f80664f3c066803d1f621e6403182ab000a195426c81030dee00cc9e780cd007a3ec400487990242018c26c81eb000a0034760944507ae04fc0a4829d023d04fe01993cf03d600440bb836d019a00f47d88005045200243cc812100c61364783858307ae130409f829b05c60cfc2f585f104fe14245ae8a85120105de031803303d64f3c01e8176820719d42dc40ed9f7e1042031c03303d64f3c01e806301a2273c0818cdd09d2348430e910480c7018c019833703d64f3c01e80050caa040c08a80ed17f202b42cc849d075504560f5833707122bc2081c06300df00cc00286e680c700cc0818273279e03840f580bb0012001400687990022018c37182150a0a0f9435d86230821018e01983370206) (ReplayFast.packedGroup 6 0x3c024849d01a23742024c04301f20cdc0f593cf0a8200a602180f9009202b401486f90f3100a6056804301f20cdc0f581fd279e02ec15580090caa003c0089009005602bc26d823b048e00a4122824119ea09cc65c81151b421dc40814115839a15a479f8ce1043633640be880a8053004402180f9279e0cdc0f580ad015e136c11d800903fa00a4068812a80530aac0e68569032200a471740afa8b2050a056c04301f24f3c05d8009001e004408a80ad015e038412385c320ae2fcc13f8ba2815f010c9e780bb05560024007801103b202bca2c8246815f07644d289b9015a02bc0c1808c822b010c07c833703d64f3c05d80090556003c00881151e0e1e640708139048e17c4114812118022dfc5af8b5504fe2daa090c53d0dc204844818b7f16ca2d545b582b5164104862ab90631ca608cc736411581f2045409042b78be20a4a090c00f00864f3c05d81eb05560bac32281fd0022003c0218009048e08ec26d85f10526010c004800f002208a4090853d0dc2393c02e82391a110456007804301f20aac0089459056e002408a89b9139a23240c189a4856f0024046811583fa17c408a8293861221d20ecc5c30525047e08f893c81f3010c0078583043e40c407c9049074e074c0a6c02b029a094a07cc043043e3c1c008800f01f200240ec900501760ada0ecc5f311ae28d45258a2314323e344fd40f99e0e002415585831dea0384165868d05ae076407c42d78b0617cc46b8a351496288c4fd8343037e3dc428f8e59095e07740c342b78be628d45258a2304fe2862149c309115d091e4dc89cd132e09fc4d2421f801e00440f8c1f10be624f20f8c5f3023f0c2441e408d918226e44e68247011a269480189788093010c00780110b06012408f81bb8bd6056e4e483091165047e087811f0f321144384855c823f41241d3810f0cee0aac0048655023e0cc40da8eab034e056c1129303157e053439d415b82b63412024c0430556195400785830092171c33a81bb1e0e516481280d10ee2078c26d803d03d616e401141bb808600240088211279e02ec15b804304220cdc0f593cf0176003c2c180490b8e0aac0048011039a4024015814309b615a40dd821b03e1050e15586551e6a3f0a07cc67514ca087c172404980860024007801100923c1ca2c902501a2136c11d803d028637640f580f902570ba4095414385260a7c7344049808600240088211279e02ec15b80490086084433a81fd279e0aac32a8f3508de15e40a14049808608449e780bb0012004402482b781c217ac0ddcc0d17ee2e9c13f8bca8093003c02181eb05560bac32181cd002200242c1804903761824a5841bb839a386c0dd94848093003c02181fd00220124a2081b100ba3352024c00f008607ac15593cf05d60044a2082b705c61b641a98048856f00ac1708cd484a70b749fb421f9f3a3d1207cd4590476136c004821f0c8603e40954043801e010c18384450601059e19d84d90a1a072c12940d78bea14ba057c8c90b862482056c9cd0b86302a021c30701fe059c1a5800f060e0c040088043015e0acc05692c309023c7a056c18f1ffa05740b6833f015902be007801102ce010c18080af06960c1c06b8954815f00440b3800f2396010c1a5894d060202bc3dc87bf0eae1df42f88a7f00ea0d3c54e851f151e05242a490dd08520df43774043801e472c008816706960c044758043056628c44a68a9d030709747fe9205067e1f047a540438022003c4a681672396060c53788eb00862a3c15a838915510ad61a1851d05ae057c31940438022003c4a681672396010c0c1ca6f068623ac0df8a9d015e198c28f8b830f72396454787690be212bca188a7f02f62aa20b3c30701fe060c00791cb06960c1c180801102ce0acc240818f1ffa05740b6833f246a4b7c4518f1f2585059e0c1800f06960c1c18081670d9a035e19d80750a264fc4087904726f20ad415b8185045214ec6f580d72791059e1a581830676003c8e5894d060e0c0400888a30cc60bfc4bc837b054a1ee4390936b04a238144e2856b0f2e10fc2218997135e036c0b341838696060c008800f23ca472c4a683930be214bc1ce88a320820bfc4bc8997135e06fc062851d1acd0e7617f8979132e0d0c8894393801e0c048e5894d0be214bc07d8011001e479445182ff0a3e198c4bc837b037e0d0c3dc8e590ed212bca18817b135d0e2682086cc869700441a5933286f72d344bc434b801e00442f98be6860f0044a43800f002217ac8e74301801e2042148ccbf26fa0df41ee92b48387070c3f98301117109fe3f783551dfd091e33086631341087e15582d883c70aac81280e308d5070e18482ff0fed060e159820a82df057c55441359ee21a6a095c53d0dc23a32085c0e5026901be3268bb2801f0044007806f02de001491c85f3020101be008800f0386060c08581e3056601bc1a586770022160c095406f800a470c037824720ce17cc2f88101108a063c7fe85c902ba0cfc92b841b1ea642120f1c00f0022001413f858303c619c41a5812b82563de451641e385660044002800f238617c442285f30202063c7fe85c902ba0cfc96f92568217004400781e3000a17c4422809f0215078e008800f0386060c0f18005048e470c330887900de419c0858291086a087c92b851d0be6040414b86290bee))))) (q (q (q (ReplayFast.packedGroup 6 0x472a06bc027006620443e480c3019602940008275020e14fc2c7837d21ba1d54750801f002e07b44a6804b0ce2472c28f86ed026902967b693a880fb029403e40cba39a4d92061c94d060a30949d440af8066009c03e80af1f8902fe19f8554815f009c1c880a58bda14ba03ec1771fb501660a2822911f5015e0138810808f19443248575008d012e01182292039011e33b924f130a008a019c027001e40fc0194043a4d212dc3078ed88067009c0078868804f00040fa8033004e003c12a8fd4806700040fa8001004e003c7ea810f00b21344a06805b006629840f9912700ae319a019ce4107663e2a013c001004e48e400081f5006600340008027052e003c023804300fa003c025802680fb12dc934851f0bee3b6421486288067009c0009239006607d40004033801e009c019804b81fe3332019c691004e003c0008bef17863f5402d807d009600cc2aa833f042a0c6203ec29703e6079402d800f17de2f0c28f85d10d46135c07a868f123a28845ee868d037e02ec41c8d6704ba2d1a013c00103ea009a02bc1a7164d009e0078acf004e003c17e85ed11f1012e97b8b9e806729ec2588b9e804f009c000800f021a00cc3798acf008e012c6ba837d071e0e0c0c5924f02ce333402b800d25ee2ccc259917a80af2aec48e8b9f018a10fc23287551d42459419f8ffd063100ce013807d25aa003c00083ef021a012c0198ccd03ca071402b8ead0196008c0b58383030900ce00780470cce010c567919d0f721eec3d28033001a1acc34040338eae199c55d87eb0fd22e7c16f84b1087e00ca03ec001004e04340078673008e012c021866700fa00344e186b325ee1a0421f87a30f561b143ab877d018a4374827837d0a9e4d142148edd024101f655d891d173e43cc06281bf096210a47f7875d0eae1bfc3bc919f268a019c5ee83e921a101a621f81910a3e12fa025cf7d17fd011e33d8bc280874bfc5f74029843a193a013c00103ea003c7ea40018086000401380ae8003009c0008029028617d427b40298052003c0008027008e40fa014c001017e009e02180270051010e0008043030600040079023274d010e1819290806b10cc28580fc800300a4000828f00850006000827900d10006034803500d2029401486b900fa1d3c38384390002071c85681b503665002000c04b00010296095802900d221740974001908a04044a280ef20da000203ec06910a200a2034c029001e2aec01391d6809746a4025400180d201f4000404b88663c3c1c88a571d7900a60078029014a204481f8143015e012c01480a5017f050c2f78176814b00a40528811015f13445ea40a58052003c057886902fa012e06b80478ca210d48d483910f660e2c7f486490c863feca0e884e808702bc2f78fda8053003c0218029008e130c97f810f113a030c82340478052010c00784c325fe22740b580430052003c97f84c3014a4ba43599461001a104c3d187570a46041c02d80bf1aed00a601480ff0282010c00788c50bde3c0a014c04b0052012c021800d01f6148c0238a9f238612dc02d80a5020e104c98387a3087e1d5c23180bf8f8602eca2980be808f010c02580fb113a148c124800d008e1acc20987a10f563a843be87cd20462442023c30d1e76011c1ca869f0cd6212424a88e31dad064632c851f28ca439476b414181f6408c22c40fb8606010a025c043001e4e9c0a0805901f6012a0a0c00f265a19640068303152e12dc28f841c8087003c0218bef146a3f141c885f516d5010e02180290086003c55d814123ad010e02189e1001e2aec7e283910bea29fa021c04301fe05f2021c043032202947e2837d072206ec0ec85f516fd07667e2837d072206ec2fa8b5516be099411141bb9496288c50c84b1044506460808fc50722060e2fa8844808705f44bb800f02fa2f0c6038a3d23ae198c3f487eb17fe061c2fa85d1173e12c421f8042830327842f78ac482ff2f2c2f78a2282fb28b47e28391025d04ae46f85ef02010296023930d03f615c40f480a4805307a43288573005204aa0bbc30322cd050e1859398825707a43d383c5276d04861818aa2822b14141f4879081f32f1448f8b4928622f7a074c5db0bba4e5a071c6611cb102be5f389e0815b112c2b28e54809315cc660404382ee09fc3ab8033817a031c16090dd0e6a1e5a014c2b30b1e01041424011841a4d0c921400f808600a4024800f0556136482f802b01bd003e02180490052003c00880330f3204fc37b895c8067010c02480290caa003c00880ad059203742c1910b0c7a40c40198d9b0a8e079a056c043009200a410882ab04320b2a024c0490cea00a402182ab0caa003c2c185791766193c11280ad0672409428680d101c6078c0bf82e90ba609b40e390ce815b01240218655055619d42bc8bb3044a00a4056821f279e0cdc81b40ad8caa15e43278e9b089a03a40c08420809300a40218655001e004402483390376151c15b94428093012401480430556195400780110b06087c19b81fd03d60bac3218229015a151c2a28d1517f20a6c02e83ed0bce418c6739442815b003c00881ba8093010c0078011279e07c2014c04301f24f3c0fe81eb00521d440248799021e41242ae83b9036a412a024c043055600a407c81fd0caa07ac657804301f207ac0fe93cf00521d4433b82ab0caa) (ReplayFast.packedGroup 6 0x1be0ea8fc5213e0e1c80984a100de1a14316802d034e065c3958da100ad01be7e28041034e4c8a02cce3f047233e202bc00124f9014e00089088093075410680052215011e023839f00fe2c2a023c05700fa2c0c02c8b13008e1b3c58a83e900fe2c2c0248fb501d2014c00e806f022901fe091805780b22c4c02386cf162a23d403e8b0307d237ac58785c920821c0457a81bf0a3e038c5c184af02f62ba2023c17900b22c4c811804700ad01f602c8b130076015e02b89f280b3408c02c406f8892113c5748af50a3e12c47c3836d0f7e0df43be90271db901662f58b0a8097063c3258128808f23d403a80850a26012c02c802501da3f1c88190ed07ba0fa45818b1515f6011c28e8af51d261db43df8b4d1e96165c5694059886a197a025c8f500ea0214002829714be215c8508ad31c26094458a87011f060164023872716062bd43e08b4c808f01d4289904115f601bc002829714be215c56992d700961c8c023871b19a202ec9c2406f92d601bc21a937d0cbe187c45f83e71966368417f8a5e80df144c73391b280b323d4a53804680af17cc8118b0a808f011c9b440538bee0122025cf4d1f06057c12890a111e9011e002927c808b134c0ee403388662bb2015cab91c6d00a64ac93aa804f08d41f0400f8c8a01ba000c027001e00041fe800f00020aac32a80272606011482483a7044a0532013c001004e003c15580050caa07bc10180470509009e00780010aba0112007c0270cea003c2b880010556195402590a7008207bc6bc81ff000a40ac77e836f00fe23fc0598f51005202dc9ce82cb00560a640d381b50d0e1a3412980770d2a1bac68085610476350452a400f8002003c0028027009600cc00482ab0caa014c05d80dd019a0384883874b00fa086421c84d90a8e040c55681610f3a4cf2029c00f0002001401380330556417c015825320e5012e02980010096009c15590090cea15c41558655044a080c6bc902b11fe3f12029c0010556012c0f780270ae219d432a8053214e0e1c444909f0742094c014405380020aac165868d0d0e012c0f780270ae219d432a8053214e427c01481a7036a158a029c0010556009c02585710cea2ecc01583b1040607bc74d902503fe0afc26d823b039a46a48538f89213e02cc05b8097173635041f9404b800200240228001004e0aac82f8001000a011402580e1017601f401580df000a038405d84d900f9012e000800900020aac022802720be00040228f07009600ac040404b801e00149e7808b200a012c2f7894e809702bc4df404580ae0002021c043008a47ac23140458eaa1d6c77587ab215603e45f84043970a2e845ce8b931126010a013c001000a009c78382ab204a034416c805703de427c8b140278002001401381ff0012011405d82030096014c0068f3b14fa03540668dab0b5a163c1be80590bea12d202cc5df00b1014e0258001004e080c02281ff000a29f4066811f00a617d4149405986160c7a025c02700020e440028dab0b1d0116000802703fe0aac16580450096016410c805d825e0c2c002818c80b307fc1e9404b808a000415582cb0d1a009c02587e103fe001402e808d07220162046c5ad031a17b42fa830f1075017608f85ef02b501667a0828680970114000802703fe0014147804a80a717d44c4404b86ea190c0f781ff000a163c14f8391079a06341148ce6808b0114025805302aa055c01588fa80970004013804503de001402c804b0c86014c8af858e80a70004013804503de080c0838576809700040138045040607bc00287770095011600082ab05961a1c013820303de401400481ff000a011426d823b06ea190c029858f00ba08a409b829919cd017611d84db053e3c7c02e823e80a70734460808d001a38ba022c20303de0e5448c402780020aac002800f0012009c0228053279e02ec03e80a50616345419b8009123a2f0c5ee8139180e0c645428b4680a701140008009000a003c02980bb014a0c2c0078001000a002402280530176009c03e86b90116195416485f51d522dca052c9bf001a029203ec00f00fa0c2c6038bc3173e09fc5f7407d933e26cc4e0827f1321014e0078001000a022c022802700120aac80282cb0d0e1a3403e80bf061618f448e8c0717862d1c2fa8b73086e17140298bdd0bee35a205fc99f138226fc4b98991001a0d0c25987b50a4203c409689a8808b000400480570556001477a80e105964f3c343868d00fa1354022873880fb003c045807d061602be48e8c0717860c645f7828d1e9606fc96c407d933e26cc46189c1137e25cc4dd851f037e12dc1a180e2804f00040048057000a003c2e3807d279e02ec07080a5004e0c2c0008799027e0bf2013c009004d01f6000800f000a01f41858a2c814b267c4e085b7137d022e49c830b1479009e185802680fb24e42f789bc80af0014007803388d226fc18488a8804f2fbc5ff8c0705be2f0c601925b0ea9000602b803309b200040078027011601f433a90a70ae22274444879f020e382c593407d80fa009c01980570002003c04581ed0de901f6013807d004e015c007808b00020e4440b408ba07e21a2019c0271022029404580a5004e00cc4088001113a07b49de40a5804e00cc0578811129a000405287c9113a09d406180cb020e14fc2c780d70cea181444482e7017e)) (q (ReplayFast.packedGroup 6 0x1c1c2c784df20c609ea05bc0b7287d040e9e6908c820327ec1a18a4a81ff054403f40fd8caa00b207dc663087e4262023c0f50002219452f80fb161603f400081ff00122c541988ad3067223d466d89f30bea2b7c654804715d22bec15a815f16064b7c1888af481fb000407a886514be03ec5858a8b01fa2a2416540fd83fe03f40c982b11d6503f600081ff070103ee0008a5f01ea21942f989f3066e03ec2f48ad281f70004204800118c2000400480fb11ea0cdc58a865507f62ba407e8547160503f600082b501b903ee06c853b0002318207ac11b00fd03760238afa80ff01fc02b40cd80022972021c02708ae125a006c5eb011e03f407d80f50bd6002419b80ff05564f3c7838799019a03740f580bb001a03ec2f5860b027e04e453d8e63008503fe0028d3281fb17ac166822d059a4f6a07dc5ef0bd63c0c2f585ef000a074400082fb13dd03d62f580f5000a11a207cc441172903d62f593a681e3008400d820c81db039c69740af80022b8c17782f5150e00144c740778cb602ba00bc0170576063c03b40e995060522071c2c7224d03461f48cc10c920344a3840cb82da097406540df800246ec00283c681af10f427e923e81ab121403d40d18a263b6a065cb1f2289030e811827b1f8902fe89b8fc71f7e17ec74540b98002242405c8005138902e600082668167012470240b1800234ba057c6690cc22c5203fc00500fd026e00091ba811f000497c40898a3e43647c3407b800216348c78a9c80c730b4828405f81ca3a6a026c6fb16ee445a01ecf69033d00a61db83ec804f46d41f68027005218a4300803d03a60004117403d8116009c0148629236a17643008001007a49f478991b2807b163c020862d0d0a1c3c3858eb30e5e19e2014c029052e07fc0164029805246d40b88205053100c600092a4805b00048d940298ae6163c8da865100521a1c346809b09f21914326870f08ae08140268281236500a601380af0c3e46d401886351c7a19447e384ed1b1600f404d85f70b1e0104940837d005a0a2c0458029000a07d4102824d00f6500402f89e5011217d40318b7e811317d4125405f836e07340dc805f09a21c9432b8d1725b21a6202fc1cd0372364c257814b00be0a840448d170e0646ec1b6811d122102261ad85252002345a03dc111034a029c08981050026364c25780891a76046403d408987c2022404789f50d8234f465581bd02623602014c027015e187c8da80310c6a19446c5858f00824a04831802d01160a643cf81ff26c204440d280a7020a0aa405883e11baa00a2058cd3b038502be8da85731f8a178c020928120c5026e27984eb004e408431285d904e21774045858f06d6010405785370366026c70281a9005a194414c833d040a065ca00867926bd02be13880050531026e93f832e80f7200c400880d06da1ffa01ec0270d7218b431285d90b1e4324020807b0a5a00f203dc50109e6460a01ec6511b3609c40d0829903d23512013c43900023f141e483bd219200f401392150ae63f14864836b0082009c057807b07920f2c04d80a7040a46ca04dcfc5008215cc04d40af8e1e1c2a04dc09b24fe025a04dc6510c9e40cc964409783ae02c203dcfc50792009c01e90c900f615cc34f83cb077a01041b586510166025ca228d451af2210c057870b013644d427c86850d1a02e4a1f862104ee2a4466140b98bba02de8318626812f3f14059872503d2074c0ea943f0c42055c11d82d119ce025c40940b386d615cc328935f1d663c04614905509ea4dfa03dc0410dbe48240f685fe804f15cc34f8fc507920f2c1de8041219200f40458645015e43c4059801d03d207540f781ed287e01ec30e86211a7e30a401384ef02e60cf481040278c8a34fca1a80b7034a009c0148d3b11760bbc45c40b3877a43c41e49445016e044c33c4027804e02ca05bc4a50cf102be89681d3045e5114846868507bd026e3278ec7016a5112046c09100a900f67e290c909e60104201836b0ae6026c0458651035206cc296853707960f2434f803d011a180430e902120de00047b780ae81672d2c0598243047a38e2059ccf3046e33a2057c04106d619e4763870b288a4d7c6968153223a08ec3c98d4120da51dc3fc408d9f8a01041b585730bc64f54940906103fe0232052c97906862732046c15900ad00f67e280410ae619443108fbf0bc609ac768803d24fe02e451b8d1e81173ebc7e285392191020e00080092365020604a80911c4501fe0008f3680fb000403f80050c0237ac702808100fa066c02b407d8af2020c03e85b281070dc45bb810b08f102063008deb1c0a15e42888081010616d48b04083872e076c7558f47052e0f243144081800a49dc02b407f80fe020c6c4936680ff4a949b383fb071901f6322909300ad01be29386750105012601e84350bf6408c024402b80562ae45e2403da0c201bc024803d007201f4830806f009200f4040807f200a081a03fc00500fe07148a6408787da000a040d06101020acc19a808703460ca2043c06f009200e401e8086810341840378049007a00e403e407f80de061a03ec165032d01be32881d51f8a15cc1c3909f00de38641de83c920c20cd423d8169034e0d244ea8087036a06749af90530d0a0fb403e86210df501f622d908d0cf101be7e281d500de11ec83180e90c51) (q (ReplayFast.packedGroup 6 0xbc5b987e901e615bc2b6813b0c0650ec2f08e9707ba004c77680c7017a016c00a8fd1025103ce5b9851905464b7484d8ff51f9d00be06080e30a320a8c03e866f247e020c33680b9010e19c432b8fc503d20df41c3822f2136383c017859b0b26394a071c0c100fa19bc91f866d0172021c32b80af16d6038c2b58bef00fa2dac041803f0bda2fda071c2a321360df41bf8fc517dd027e32187b280fb190c3d9807c807f07d401f407d81c619bc91f80c10cda02e404386710cae190c079809f17ee2c4c5e58c0317ca0a8c2b5851925ba4b847e7876b0eb61d8c03f83dd1ebe3fbc24685e102ba45a407b86a5038a01f2079c0e3013e2e9a071c5eb0182190c3d980e28183002407980cd029a03020cdc6430c8a33043528f10829b020c0fa80f300120602079c00900ca03cc01f8aba81e70024999806580ca020a074c603007e10ac0a64087810e19bc00480e90ce20bca043c66f001203a433880f305de021a079c66f001203a4338920681872c9c07940498092030a094c5950251065e1a88027276d064e0ff819180024112098c6b51bc21ab2077c337005902de2b994950f3d029e19a832481173e8c15d8130810f0c9c57a403f807e509c8da8fc50736021ca13808b035a06d4884403f8ae6163c3018009284e46d423685730d6a064c05b803f00923d9c102894301de455c22d8191014e51c41268159034e009a05bd427236a020c30194270ae61ad42c78625032202dc10283ff108606c401341938ae6163c1e483f0832307e42c7418d8012026a0c1c005013501663288490802b016400a417da4ca07d46db820e81f30d1c1538665087e147c7a584b101f1011e17a82ff0616011a0a6c6b50c0602da09fc14d027d058e2b98fc5276a1ecc864414d801204d209fc14d027e2aaa0a6c001000a26c417a8afc827f0004958412999de340c2ce8d0c824300c44b5410b8cca453a05fc3350a26408c8508025052e02fa068c33502da0da42b993cb00920642037c06f05221de4813407d8d4e06da02cc00100fa0164181830b0fa200143e3407d85f20162034c0d107d2187484a405980b20bbc3ea800502161f2a030c25d069a0caa02cc0010fb1012e33e81ad0095013e02780090be2050c04f80b2809f0184027809b025612f4018813f00fe016c02c837d06fe050c03e806900f61344081cd43016717ac066407d8002039c0278061013601641bf814306fa00c403f805b025612f409f85f30b82172c02980cd211e10b40cd807b00ea27942aa4059809e018404d812b097a04fc02c85c10b96014c06682c5044601ea02cc04f006201fc02d800100c2026c09584bd027e039c85580690f4601ec3ab90f516de04d2027c061000204fc32c80e700fe17cc32a8005258a1f9c0a683510c9a191c15880b3095e058c25e8c6b025201f408187b90d36145c90d84a3009e0ecc6e68dd9283a016449b410380fe000407387e70542001439085f106260c540ad825102ba33740be8e8881670014059814b024217ac081412180fe000407387e7000a0b5421a857f0bf64e42059c061000200140a6807f01ce1f9c09f8583087e01f4230875b0f5642ac2e7818d03c207f4059407d80fe000407387e7055e0ac4002837d06fe056c0c1843509d1018600080e714a20004073807f1dee04fc08d812b00f601f484984b721561eac3be87a10ebe1e8c3b492690a3e1ed41448659087a11240908423091604d42128f5f185601843ed4191a4fe0cb20c6c5cb020501f600080e70b82172c029807d0199062e96a807e8307144c61e841500e240b20b7c4330acd042604780e31575033e0b78a6e804301fc22380cf28be060c0108297005900860678b111f76254401080190eb212ec9638ef70212177441c4109819e060c4d6913c804300840844183819e25442648fbb088e060c0848d968307033c26384c91f760ecc5ac415381ce023a084c58104b60982067c385088e36142648653019e3b1c0118f8b0212060c0ab40cf8992062c08480cf1e7206bc89d81a30782054a0c5c385088e361401182db03d600b20c2c8c9037e26e20c1c3c1079a51320bec6850d0e1d920bdd3350ab22f3a064c1a7019102662ab81ad252d018604c806082ef1bec1a8802682d715cc9354167800214920b1c0011d21042e17f810a82c300044a040ed800203b20afc5110425056e00085bc82ab00042c6414d80020f1a0a5c001075905260008d1682870004a354141800246e2071c00122ed02ae05580e2827f00041044139800249ea09bc001112104d60008f2c805f190c01741318ca22a52096c9c9020700044b440f99ae21ee42c3942480df1d5c3b480f88087180445f8deb0902429c08181f5213e1a14021806e825700043814123819a0afc002810b139100d61c78433006a3c8c213412188460b4c3da411f80022b340908a690246047a094c001159a1154090c00500020482091c00514d20bbc5664121959a0bd44b8411f85e225c208ac115021e352a08ec05b00fd046602d802c822b14ac0d181a71a5651ba089c1cb00fd04462859016821f136403f410d8002227a083c5730f66041c383410b85ea011a083c5730ca2041c2c790c91b36058c03f41078ae6179c13482991bd6041c3a7807e820f1c1c08386fb0c4214c403f4107820e042c0b9905c821746d41f641078ae6) (ReplayFast.packedGroup 6 0x30c402d8ff7024204dc1518e6e80b71944329865504424d0c0e7826307de01b2020c591003e004c32886530caa016c959802b0c26186c64e85af191a0f540208221268603d413182830d8e1b2438286d328fa32541b580a1039e1e3461c4041808230d202dc01f183a186c015405780de3222028c06f1831007e02d801f0caa004c6368c8b0c32033200fc0fd00820ef402b8c1b00a2007c1de801318de01fc1e48089038a0d6462e4057808203f403f80130ca2194c02b806b0792307c03e8fa501120714a46407d8caa194c04d807f08662ca409584b100f501ae07e800100262a4202bc0fd0002004c54880fd0ca2015c1e4865500a203c4131835d003e010403e83bd00fe03d402386890b2248bc044817900d60204136843b196e3ef2044c6530caa30a480780c2810303d40098c31186e30fc049841f1e49015e07e838300a3010403f865501ea000400986510d16194c1d183c907de102c219824f03a64d0c131827705b6014402b8e970bf2041461d8b291866309c33f82d306ed01f6328865306d60ffc1d1405b81fa0df4328865500b601bc08484330256013c32a86530136194408480cd00fe004c12781d300fa329c2df80b9211e48bc03d83c30962328a03ec6550ca6026c066807f0002004c117908f245e01ec1e184b118ea184c650405b8026093c0e9805b0bee10a41be8655000201fc11783d709b2423c257812b00f6022472f814880df194432986550212026c1bf810c80b7004c12781d300024142009c07f002603f202bcc2300a230fa009c01309b2016c3448683039228dc658402b8caa0332012c6550115004e00080250d12194431d86410d161a0c31f8013034e03240d481a3065213e401586510caa320c084804f19b5004e02d82310236009431d86830ca601bc03e808f01221a4400986af036628dc29c8151095e04fc05d8653247e194432a807b0212026c0958eed08c61d5c3bc84e5182e31fc0408c5900ae0232048c6510c821a2c3298655012201ec084809b029212c4027855519b64f5c1aa8c6281231954095408f8c761a0c32a85170d5e022e043812a80571b84027802a810f195403d851f029101f632980250c761a0c32a842900f6026c095807d0a2e147c357814880fb12c421f863b0d0615243bc877b0eae1d8423180bb02a203dc0d9848d0d5e1562037c05b023606c40da81ad1346054405d806f07860f24344863f09f21944329865500f6042404d812b026a10fc7f785190eb630846528c6318a2315c6488c890122028c244858520ee0b3c3ca406f836a1a2431f81ad09f2194c11886510caa01ec084809b025604d477685191842326404a8d8700af105c36887530be217ac2174025804a194432a80b3021100960128299023a015a029c4d100a5015e02b806189a201fa02bc07f00a752049f9404d8a3a01ba01ec51d088235c2018c25d017d005606d9384802700c401e801301d2002400a812b0136033402984bd235a0c8c3d18757097a03a400480cd21ea17b486e8141021a2f4c0aa4015801a00541e78607000246a485381d5009a0e6484f822b03ea022a01ec0090002054a018c031002a00f400f8522807b00f402b83351daa005401881fb069a3d6202bc03d02d200c42918014807f0cd40b28060807b0024009804f011e0034000803f007a15cc28393b507d600c41bc820480630024018403d8ae619442838009067613340fa820103da17fc6bc86a1057a50fc0d7935f007900fe004803f002a07d4018403f8026013c0048163011d00be027808e802b004c027803e8027004c306807e8027004c0048001005a015c073885d011d004e0048013000200b402b80e7011e041c02d8fc508e22cf2009c0010025003631d867100061adc017800d002a004e07380090322023a006c003010e00240068013020e1162009c00d00fa2812006c0870006142c0068013086e14cc2bd81a71f5d004e004809f042d003631d80031a4e1adc336800901821e8c0068107017a004c066400d800619c43378009001a10dc35b8009011e01fc07385331a45030631d80031a4e142c043818d022a19c4337864300121c843b4809f001a180ca1d84370bc20f7406080e700fe072c2bd40c184a2002452c8aa31d323f2c535851706363eba006c00d019902f6257816f072206541434087860600be0418003010e00bc08381f5025d021e04f802f805e01f62948002805f000c17e850b196e01fa00ac50d1d5d000e00180df000600bc00a85ed0012050a017c003009e0024017803f8012023a00ac003009e00240478015001200be07480cc802b000c337800d001219b4043800300261e8c3ab819b1f8a0df487a8140802746b402940038026000c00a84dd0ce2037200ac0830ce2004c56f80150bda2c4a00ac67115be17c401f8b0a80270bbc06040038182020c33680b9010e19c433786570c8648fc03e800317162bd41518013213615ac5e1803f03ea05fa009cb5f06fa0dfc2c78bc2800701f4337923f010e19c40098ae916062bec56f8519002a11843aa87571dd61de474a914107ba000c589401586fa0dfc7e28b0a80271a4409f866d0172004c2b5858301c60304151807d0cde48fc32b85191f9e0bf41ee80028027020c0c18691027e038c060807d0cde48fc04182310cda02e404386710cae190c28c8edf00fe)))) (q (q (ReplayFast.packedGroup 6 0x28e0068b14814300345d5409f801a27ea04ec00d15a502660068b2c812f00345634095801a27ca049c00d11f902460068978811f0034493408d801a2622045c00d1445022600689a4810f00344f04081801a24f203ec00d11d501ee006896a80e300344874069801a23d2031c00d132d017e006890a80bb003406681810bde015a01ac449005500ce03a80330a260cec30e80350c71016603a80690065013e5d7802a801b013c02a9023001a17d402e805900c50176027805503de080c03f88e500120164000804f00aa15cc802805d0f66065a02ec009200a013c02a81ef00b215cc02e91a919e1017602e8059809e064c02a404f800201fc02780e709b2016406c805e80b300040738059009d01be28783e280db442401540638002483a030c5f10219017e19c8ed28017137400584cc80930344024405980fe072c286805880b701fc0e5850d00aa0afc03f8059a67a02ca02bc001248d015605880050211001e0038eae80a7001c1374051800e440a022c0071e0100de0038546806b001c7e34033800e3ac2017c0072839009e00390c2802701fc009809d01c2135c013802f015a00b2009c013013a03840c5850f071e135c23a843d004e21fc0008fbb006a00cc26b8045006e02b409c4045813a062c7918132806f00cc5164035805604ac4758a6f14be2a7406783408067027407085d7071e07b408484d7020600b2013c027008a062c070803503be00b2013c0450a1e00cc01b84d30896062c075846f0069007693b807e8027004c00e838f0a1e0cd45f5802707c6029c0d68ed4804f143c19a807102ca067a00ec38f0026034c072801d02be017c01183e70c563ec4549401d81ca0cd412f80991da9004e1c7801309a6011401a818908960ccc1438259089a007429a4013802605ac03f84d70bae09641c78fbb145a007c12f8435026638141fc401d803e3f0a009c38f009e3f14009400f8a0a00aa006c10d000a056a005c02b0016003c0068523010500360038fc5072a003c00683870d0a15cc9e5801d08ae35e444e927f016a08bc27c86a10bc6020c03f90631e25003e7e283870d0e15cc9e5800f0bc6075401394970ae6178c0c99060804f15cc00785e303aa4f2c6a28685092d003e34285732796009c00781e91a8a125a007c5731e3e009c9e581b5035a1a1c34284f91646003c1a840279f8a01443428573279618240138fb503aa351484f817109f901462b993cb07160fa409281d50abd002e01586870d0a15cc9e58fc5070e000402881e903ea148c0058053245a3e8402a906080a715cc7e293cb070e00040f481f50a46002c72f8d450c021aec29681710341002e6a283bf0782002c2d5805300fd002e0038d451f42015c005927f1d55015e7d086870d0a093c1fb906300ab4f5c8fe405180023f141c385730f6649bc01586870d0a4f2c1158f2106c201441df94a9078201540ea8d450046015c1fb805906e64f5c831817719ce04b4113852d05ed01660d581750152418c165815719ce058202bc0070bba169405a84fc80ab3f1401580011e4201441e0857329520efc115838724de4f2c7028fb5287e16ac35d807f00a613c4387903328920162029c0070c9e3b1c9c8927f057a025c43940519f8a15cc3d9800104ae43c402980550796014403f852d197501561ec843b0aa6156c0d081ab02b201fa029c10f00a3000411590f10d7500c619a85e9006100ae01581348083001c088402b800a01040154035806a0112020c001000a011c985402b808e26ba00fc25f0572478c76a401382120014076400780fe001c32a8118800f001c009824f01f9001e0038001003e00969788f6e803f000400f8025005618ec31f804100c21b6a020c0070872009401585170c821a2c32993d7035206d40d9804118fa31240288c8101223402028c65501a901063288cdb009e27f2015c0250026007c1de81b5005631ec63681a906ae316a015c01f00a2001a012c025000201fc00f80070026195401684390256093c7b790b7034a014c0438090804b007c31d863f004a00ac2534025803e001c0128041193e10d41e480568083009400f8007008232441de80511911010632a805a804b007c0038655004a010402a8c4d00b74b3c03d4055877a312c028c43500dd0106012801f000e313c21a83c900de312a012c025003e001c009868300a2120c2438001008231d46478fad18d2018c3134041886a0f0c1e4806f1909009631d863f184200946088041183e129c24180518caa01ea020c01f000e10d41e4805080570f0c87b402598421a24341865500fe00ac60f802508fe117c607813d182615842a1812a804b00ac03f8c210d1218ec34181b119621abc012402b80fe004c0a2948c803f001c00992a2800f03f4009824f0002074c117802b1846004c00f92b300da098c07e80410056326c03e8ca70b5e324c1ea82310b2203d402a86c70d921c14369947d0f1e325c1ae80070142016c61f407d846209f430a82950e2a1b2c07a805480db0104015801f0caa01b42d78c9b194e1854066406d803e03f411086510caa4d0c1ea406b808e04b2020c02b002631da015c02b0026010400f8c730c2231e42d7801f0026010460a8c7307b212bc1ea837d18de106404a85910ca21954000804701ea3c9402a835d000e0d9c1b183650d923f7c63886d30142) (ReplayFast.packedGroup 6 0x660118017806e48e4077400f8046001c00080f70006045421a902300aa003c00b80af0142147c0df8e59008e026c00282f6802f045421f8017014e028c25882a70032021c3a4401980fa015c6f5837d1a2602e200bca8500fa037402b8deb054e03e41be80b90ad6011c07d80c3018a001400a400f800e03dc08a902300aa03cc05680eb01e20ad4153800f00fa006c6f580670172511c2b5815d01ae00ac28b8d70802310d428980750c56051c16d802e80070034001806b000a0054000800d1a32000e00080030022028c02380c1000a025a008c033003200dc0008003000e03dc16280b900ee005c01c8011017200f4153803e807b408c02a856b008e030c01e8062802f408c02a80330002000c00380f7058a02e403b856b086a001414b80150c52012c2fb90650f721e5c00b8039809a013a019d02300aa17cc018c04700620202017c43500664df42fd8cbf117e4f22011c10f001b17bc011800d0c16012400a40238bd6015403785eb00b6015200fc0090006033200ec0030085006e0078410802f110404d4007802e00740c980070666019412e867d1ffa0cac32686470576006c0d181ab00b2007c2ab802f01fd007e41c8d37052e0eda00dc19300aa005c24080b90ad6007410a80771ffa0aec7bd85f7000e019400a867d066602ec32382a10c9a0f740558045058600842a280530e2e031c0438ff2802f000400b80070326097402a8333003620e401c801f0aae49fc011818f015240141af401b802e001c7ab40178036001c00b825d10ae069c50881b1222a02ac07f401b800e09741998f7b0e7a0cac03d825d0e7a0ae415d867d06660cac02c801b00e640b200dc079003634da00bc25d0666082c32585e700da0cac00b825d0c96178c03dc857225a182414e831d0c9609742f3807b00b101b612e820b0c96178c2f381ad036a1824036801710ae44b414e831d00f715f489a4017a4120f9c00b406f83fe005202dc2bf0321015e007807d081901260028047021100866af8013004203f2021c009019a17b4086400b808e002c020c06f0219002e02381790be217d402a800b000a07fc040400b8be201542fa800b005a07d40064027800e0124013403f808e01ea013c0550be6001c0138031800a0182014c0010129009e00380470101001e01f8165000e044c19a80070a1a0674003914300520ab4013402984da3b32013c05b0029001e013804100860cd412e80070656007435d4027a2860cd4014802704ba0cac00e8102805300a48a18027020500a60ae8057006200a406d809d068a4c0496f80b68053450c01440c7810e02b408a82ec80af450c02a8057004f009c01886ba816f037c01080e6812f0bbc00a403b806a00ec23b408781ea029c28c80ac805713ec015407d87d200aa02cc1730055014e1f5802a809b14dc015404382da00aa020c507005500ee281802a802b005401d80870be617d408b403b8076038c2f8810a8077000c04b800b00861ae401d8041016d010e0018097001604ac0658001005a032414b87ed0f721c8402180d1038202da021c01d10ae014c203867c8017002c00ac11b0199002e03e8003012e002c02a85f30be2021c07180510062021403a851300b204ac068802b0196010c063801500fd010e2898075009a110486b80e5038a4712005c003012e01f47ba81070ae6408c2c780c70256038c1be85f5010e06648a1804304ea094406880b90686033c005802a819f106c3dc87210eae383487a80c90f4e452a05bc02b019e0344074876f0e4e3d2405b410b83220152074c17901a20d0c54280e90b620474128810b287e179402a83dd0be63fb40438021018d047606883430236033418b87270f820474090869b0a3a04ac083803700aa17c407141218c621a4c072411d86863d6c83286310172389c273411b8bda17ac08bc0e320460152085c5f7021602da072c4e30ede1db439387bf1c55032e28b851d0a3e00ac5d780e8816f000406440b3818a3bfa04ec00101c9023605d93ce81070bbc0b3406f800a0232032c01d284500960df80d28023011c048400380ca0fc400080250d56000c041806e80070d3431086b10262191c9eb868d035e0cbc29480031abe1914004825f0021020e22d811d053101be127808280cb01942294061801a021a025c2a505460272014c5f100a900760308013036a00a490480cb00960fb400d836b003a01e2014c06104ba004c1998857257a045c14b864b0642179c88481930051005e199801f00e61014011806f0152005a030c14f016602dc03080548167069c05981ad1e1502ce12e8557034e28443268647057602ac01781b101fd015e2f880b2801b003402b40dd801a037208cc00d275d0456006817a822300340c240cf801a033a087c00d0245040600681008173003405c40a5801a029206bc00d01ad042600681f6820b00340934103801a0bf207ec00d030d0216006808481ef003466d40f5801a4942079c00d171503c60068af481db003459b40eb801a2ef2074c00d1539039e0068b5481cb003456f40e3801a29fa06fc00d16bd036e0068b6a81b3003446440d5801a2452069c00d11ad03460068a6e8193003452f40c7801a2a3a061c00d1371030600689cc817f003450c40bd801a28d205ac00d149502ce0068b7e816300345a840ad801a2f3a053c00d17f5)) (q (ReplayFast.packedGroup 3 0x3400f8003204601542f98023000e022c0078011002a034c04f80b502022a1403e854c802b17cc38f80608023001c81180550be6003c04f80b5017e000c04580bd01f200a2007d02300aa17cc00380bf0006022c05a8023001e02f402a85f3004e034c01280b305360052007d02300aa17cc003802316620182003c0230006001c00780b10022024c00b800701da02c43318099023e041408c81bf1cb202cc77f80f7011a0052008c099086a01449be811f020a0a4403e400f8046000c8118055000200640078011003601a406a808f00e203e402f401b886a18ac6ec40118032003c042802320460054041801100fd) (q (ReplayFast.packedGroup 2 0x5f40164001801e002c006800100aa17c4007810c800b00041d480028003000c0108001022a01fc02380051dea03840a580c10122029400880350076504c25781111ffe030a008c0030042022454280d8801f004c001400d8006004c00e40038006011c003819300aa17c40204007808e00c42fa80408007) (ReplayFast.packedGroup 0 0xc0c980008007000c004800480070004001800700ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34362 : (runProg 6 (evenMask 217) (s34362,get4 s34362 0) p34362).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1.H4 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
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
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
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
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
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
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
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
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h54 h64 h69 h79 h82 h96 h100 h116 h117 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u18 := (R u82 Z864 82)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s34362 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4742,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u82 Z909 82),Z5260,(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1954,Z5856,Z1954,Z1954⟩,⟨(R u117 Z2852 117),(R Z7393 u116 116),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u7 Z302 7),Z4865,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1143 7),Z5372,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2194,Z6586,Z2194,Z2194⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7794 u116 116),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R Z518 u15 15),Z5009,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u32 (R u28 Z1406 28) 32),Z5491,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨(R u126 Z2377 126),Z6858,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3498⟩,⟨⟨Z663,Z5141,Z663,Z663⟩,⟨(R Z1735 u36 36),Z5753,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7080 u116 116),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4765,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z947,Z5280,Z947,Z947⟩,⟨(R u7 Z1992 7),Z6018,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2914,Z7454,Z2914,Z2914⟩⟩,⟨⟨(R u1 Z392 1),(R Z4887 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1235,Z5390,Z1235,Z1235⟩,⟨Z2235,(R Z6694 u116 116),Z2235,Z2235⟩,Z3245⟩,⟨⟨Z551,(R Z5049 u124 124),Z551,Z551⟩,⟨Z1485,(R Z5540 u124 124),Z1485,Z1485⟩,⟨Z2413,Z6895,Z2413,Z2413⟩,Z3591⟩,⟨⟨Z704,Z5160,Z704,Z704⟩,⟨Z1758,Z5778,Z1758,Z1758⟩,⟨Z2638,Z7179,Z2638,Z2638⟩,Z3858⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4784,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u28 Z988 28),Z5304,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u57 Z2089 57),Z6098,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2953 121),Z7598,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z453,Z4914,Z453,Z453⟩,⟨(R u28 Z1291 28),(R Z5410 u124 124),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2258,Z6733,Z2258,Z2258⟩,Z3326⟩,⟨⟨Z576,Z5073,Z576,Z576⟩,⟨(R u32 Z1554 32),Z5571,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2459,Z6928,Z2459,Z2459⟩,Z3647⟩,⟨⟨(R u32 Z777 32),Z5182,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u100 Z1848 100),Z5804,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2668,Z7245,Z2668,Z2668⟩,Z3886⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4808,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1070 u69 69) u87 87),Z5326,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6334,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3029 57),Z7701,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z482,Z4944,Z482,Z482⟩,⟨Z1387,Z5464,Z1387,Z1387⟩,⟨(R (R Z2316 u46 46) u61 61),Z6789,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3412⟩,⟨⟨(R Z621 u15 15),Z5094,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u1 Z1666 1),Z5724,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2503,Z7023,Z2503,Z2503⟩,Z3719⟩,⟨⟨(R u65 Z854 65),(R Z5206 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1894 u53 53),(R Z5830 u124 124),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z7289,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,Z4603⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4748,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u82 Z913 82),Z5265,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨Z1961,(R Z5866 u124 124),Z1961,Z1961⟩,⟨(R (R Z2876 u87 87) u103 103),Z7419,(R (R Z2876 u87 87) u103 103),(R (R Z2876 u87 87) u103 103)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z4870,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u7 Z1149 7),Z5376,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2209,Z6618,Z2209,Z2209⟩,⟨(R u126 Z3205 126),(R Z7844 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z523,Z5015,Z523,Z523⟩,⟨(R u32 (R u28 Z1411 28) 32),Z5496,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨(R u126 Z2386 126),Z6878,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3506⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5146 u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1743,Z5758,Z1743,Z1743⟩,⟨(R u54 Z2572 54),Z7124,(R u54 Z2572 54),(R u54 Z2572 54)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4769,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z966 u67 67) u87 87),Z5289,(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,⟨Z2030,Z6038,Z2030,Z2030⟩,⟨(R (R Z2927 u116 116) u118 118),(R Z7459 u116 116),(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4892 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1253 57),(R Z5395 u124 124),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2239,Z6713,Z2239,Z2239⟩,Z3257⟩,⟨⟨Z555,Z5057,Z555,Z555⟩,⟨(R Z1496 u125 125),Z5546,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2428,(R Z6899 u116 116),Z2428,Z2428⟩,Z3613⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z5166,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R Z1787 u36 36),Z5787,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2655,Z7194,Z2655,Z2655⟩,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4790,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u82 Z999 82),Z5311,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u121 Z2115 121),Z6198,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2961 121),(R Z7603 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z461,(R Z4919 u124 124),Z461,Z461⟩,⟨(R u82 Z1331 82),Z5420,(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨(R u100 Z2270 100),Z6744,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3352⟩,⟨⟨Z583,Z5079,Z583,Z583⟩,⟨(R u79 Z1591 79),Z5576,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6939,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3665⟩,⟨⟨(R u79 Z791 79),(R Z5190 u124 124),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u100 Z1855 100),Z5810,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2675,Z7262,Z2675,Z2675⟩,Z4171⟩⟩,⟨⟨⟨Z267,Z4816,Z267,Z267⟩,⟨(R u82 Z1103 82),Z5333,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2163,Z6434,Z2163,Z2163⟩,⟨(R u57 Z3033 57),(R Z7728 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z486,Z4949,Z486,Z486⟩,⟨(R Z1391 u92 92),(R Z5471 u124 124),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R Z2321 u61 61),Z6809,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3425⟩,⟨⟨Z631,Z5099,Z631,Z631⟩,⟨(R u65 Z1689 65),Z5732,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2507,Z7038,Z2507,Z2507⟩,Z3735⟩,⟨⟨(R u82 Z894 82),Z5212,(R u82 Z894 82),(R u82 Z894 82)⟩,⟨(R u117 Z1905 117),(R Z5837 u124 124),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7299,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,(R Z4685 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4752,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z917,Z5270,Z917,Z917⟩,⟨(R Z1974 u118 118),Z5962,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2884,Z7435,Z2884,Z2884⟩⟩,⟨⟨(R u7 Z339 7),Z4875,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u32 Z1197 32),Z5381,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2217,Z6642,Z2217,Z2217⟩,Z3211⟩,⟨⟨(R u79 Z531 79),Z5030,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1461,Z5502,Z1461,Z1461⟩,⟨(R u126 Z2393 126),Z6885,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3545⟩,⟨⟨Z685,Z5151,Z685,Z685⟩,⟨(R u100 Z1750 100),(R Z5766 u124 124),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2613,(R Z7143 u116 116),Z2613,Z2613⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4775,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z970,Z5293,Z970,Z970⟩,⟨(R Z2055 u36 36),Z6058,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u57 Z2940 57),(R Z7486 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4897,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1271 121),Z5400,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2243,Z6720,Z2243,Z2243⟩,(R Z3261 u125 125)⟩,⟨⟨(R u28 Z560 28),Z5063,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u126 Z1533 126),Z5551,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u79 Z2434 79),Z6910,(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3619⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z5171,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1791,Z5793,Z1791,Z1791⟩,⟨Z2659,Z7199,Z2659,Z2659⟩,Z3868⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4794,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1023,Z5317,Z1023,Z1023⟩,⟨(R u121 Z2123 121),Z6222,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7628 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z472,Z4931,Z472,Z472⟩,⟨(R u28 Z1346 28),Z5426,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u100 Z2277 100),Z6760,(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3359⟩,⟨⟨(R Z593 u92 92),Z5083,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R (R Z1601 u87 87) u96 96),(R Z5586 u124 124),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2486,(R Z6969 u116 116),Z2486,Z2486⟩,Z3691⟩,⟨⟨(R u1 Z823 1),Z5194,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R u100 Z1865 100) u116 116),Z5817,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨Z2684,Z7272,Z2684,Z2684⟩,Z4255⟩⟩,⟨⟨⟨Z291,Z4851,Z291,Z291⟩,⟨(R u82 Z1113 82),Z5339,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z2177,Z6510,Z2177,Z2177⟩,⟨(R u121 Z3057 121),(R Z7774 u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z490,Z4960,Z490,Z490⟩,⟨(R u28 Z1396 28),Z5476,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2332,Z6817,Z2332,Z2332⟩,Z3443⟩,⟨⟨(R u79 Z638 79),Z5108,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u65 Z1698 65),Z5740,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2535 121),Z7059,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3754⟩,⟨⟨(R u82 Z901 82),Z5219,(R u82 Z901 82),(R u82 Z901 82)⟩,⟨Z1925,Z5842,Z1925,Z1925⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z7330 u116 116),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,Z4707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4759,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z940,(R Z5275 u124 124),Z940,Z940⟩,⟨(R u7 Z1984 7),Z5998,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u54 Z2891 54),Z7441,(R u54 Z2891 54),(R u54 Z2891 54)⟩⟩,⟨⟨(R u7 Z343 7),Z4882,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1229 u72 72) u87 87) u96 96),Z5385,(R (R (R Z1229 u72 72) u87 87) u96 96),(R (R (R Z1229 u72 72) u87 87) u96 96)⟩,⟨Z2223,Z6678,Z2223,Z2223⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R Z543 u67 67),Z5042,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5534,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2402,Z6890,Z2402,Z2402⟩,Z3564⟩,⟨⟨Z700,Z5156,Z700,Z700⟩,⟨(R u100 Z1754 100),(R Z5772 u124 124),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2623,(R Z7168 u116 116),Z2623,Z2623⟩,Z3837⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4779,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u28 Z978 28),Z5298,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u100 Z2073 100),Z6082,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7579,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z436,Z4905,Z436,Z436⟩,⟨(R u121 Z1279 121),Z5405,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2249,Z6727,Z2249,Z2249⟩,(R u126 Z3304 126)⟩,⟨⟨(R u28 Z565 28),Z5067,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u126 Z1545 126),Z5560,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u79 Z2443 79),Z6919,(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3635⟩,⟨⟨Z758,(R Z5176 u124 124),Z758,Z758⟩,⟨Z1805,Z5797,Z1805,Z1805⟩,⟨(R Z2663 u116 116),(R Z7225 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3882⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4799,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1054,Z5321,Z1054,Z1054⟩,⟨Z2131,Z6314,Z2131,Z2131⟩,⟨(R u57 Z3019 57),Z7663,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z478,Z4937,Z478,Z478⟩,⟨Z1378,Z5458,Z1378,Z1378⟩,⟨(R u100 Z2286 100),Z6775,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3385⟩,⟨⟨(R Z597 u92 92),Z5088,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5718,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2499,Z7005,Z2499,Z2499⟩,Z3710⟩,⟨⟨(R u82 (R u65 Z847 65) 82),Z5201,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R (R u100 Z1869 100) u116 116),Z5823,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨(R u117 Z2757 117),Z7278,(R u117 Z2757 117),(R u117 Z2757 117)⟩,(R Z4363 u124 124)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z4860,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u7 Z1132 7),Z5367,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2186,Z6530,Z2186,Z2186⟩,⟨(R Z3069 u124 124),Z7787,(R Z3069 u124 124),(R Z3069 u124 124)⟩⟩,⟨⟨Z503,Z4969,Z503,Z503⟩,⟨(R u32 (R u28 Z1401 28) 32),Z5482,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨(R Z2344 u125 125),Z6848,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3454⟩,⟨⟨Z652,(R Z5113 u124 124),Z652,Z652⟩,⟨(R u65 Z1704 65),(R Z5745 u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7071,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3759⟩,⟨⟨(R u82 Z905 82),Z5232,(R u82 Z905 82),(R u82 Z905 82)⟩,⟨(R u54 Z1936 54),Z5851,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨Z2830,Z7367,Z2830,Z2830⟩,Z4736⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4744,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u82 Z910 82),Z5261,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1955,(R Z5860 u124 124),Z1955,Z1955⟩,⟨(R u117 Z2853 117),Z7394,(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4866 u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1145 7),Z5373,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2196,Z6590,Z2196,Z2196⟩,⟨(R u126 Z3200 126),Z7804,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z519 u15 15),(R Z5010 u124 124),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u32 (R u28 Z1407 28) 32),(R Z5492 u124 124),(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨(R u126 Z2380 126),(R Z6867 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3501⟩,⟨⟨(R Z674 u46 46),Z5142,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u100 Z1739 100),Z5754,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2560,Z7096,Z2560,Z2560⟩,Z3776⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4766 u124 124),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z952,(R Z5283 u124 124),Z952,Z952⟩,⟨(R u7 Z1995 7),(R Z6022 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2924,Z7456,Z2924,Z2924⟩⟩,⟨⟨(R u1 Z398 1),Z4888,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1239 57),Z5391,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2236,Z6698,Z2236,Z2236⟩,Z3246⟩,⟨⟨(R u28 Z552 28),Z5050,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1487,Z5542,Z1487,Z1487⟩,⟨(R Z2423 u15 15),Z6896,(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3593⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z5162,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1763,(R Z5781 u124 124),Z1763,Z1763⟩,⟨Z2639,Z7184,Z2639,Z2639⟩,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4785,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z989,(R Z5305 u124 124),Z989,Z989⟩,⟨(R u57 Z2095 57),Z6138,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2955 121),Z7600,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z456,Z4915,Z456,Z456⟩,⟨(R (R (R Z1313 u18 18) u30 30) u58 58),Z5411,(R (R (R Z1313 u18 18) u30 30) u58 58),(R (R (R Z1313 u18 18) u30 30) u58 58)⟩,⟨Z2261,Z6735,Z2261,Z2261⟩,Z3328⟩,⟨⟨Z577,Z5074,Z577,Z577⟩,⟨(R u32 Z1557 32),Z5572,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2461,Z6933,Z2461,Z2461⟩,Z3649⟩,⟨⟨(R u32 Z778 32),Z5184,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u100 Z1849 100),(R Z5805 u124 124),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2670,Z7258,Z2670,Z2670⟩,Z4031⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4810,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1076,Z5329,Z1076,Z1076⟩,⟨(R (R Z2159 u46 46) u58 58),Z6338,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z3030 57),Z7702,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z483,Z4945,Z483,Z483⟩,⟨(R Z1388 u92 92),Z5466,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6790,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3413⟩,⟨⟨(R Z625 u15 15),Z5095,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u1 Z1672 1),Z5729,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2504,Z7031,Z2504,Z2504⟩,Z3722⟩,⟨⟨(R u65 Z856 65),Z5207,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1897 u53 53),Z5831,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z7294,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,Z4631⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4749 u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u82 Z914 82),(R Z5266 u124 124),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z1963,(R Z5868 u124 124),Z1963,Z1963⟩,⟨Z2878,(R Z7421 u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z335 7),Z4871,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1182,Z5377,Z1182,Z1182⟩,⟨Z2210,(R Z6622 u116 116),Z2210,Z2210⟩,⟨(R u126 Z3206 126),Z7845,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u79 Z525 79),(R Z5019 u124 124),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R u32 (R u28 Z1412 28) 32),(R Z5497 u124 124),(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨(R u126 Z2388 126),(R Z6879 u116 116),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3517⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5147,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1744,(R Z5759 u124 124),Z1744,Z1744⟩,⟨(R (R Z2584 u18 18) u58 58),(R Z7126 u116 116),(R (R Z2584 u18 18) u58 58),(R (R Z2584 u18 18) u58 58)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4770,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z967 u67 67),(R Z5290 u124 124),(R Z967 u67 67),(R Z967 u67 67)⟩,⟨Z2044,Z6042,Z2044,Z2044⟩,⟨(R Z2928 u118 118),Z7482,(R Z2928 u118 118),(R Z2928 u118 118)⟩⟩,⟨⟨(R u65 Z421 65),Z4893,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1265 121),Z5396,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2240,Z6715,Z2240,Z2240⟩,(R Z3258 u125 125)⟩,⟨⟨(R u28 Z556 28),Z5058,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R Z1497 u125 125),Z5548,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2430,Z6900,Z2430,Z2430⟩,Z3615⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z5167,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R Z1788 u36 36),(R Z5788 u124 124),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2656,Z7195,Z2656,Z2656⟩,Z3863⟩⟩,⟨⟨⟨Z141,Z4791,Z141,Z141⟩,⟨Z1002,(R Z5312 u124 124),Z1002,Z1002⟩,⟨(R u121 Z2117 121),Z6202,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2962 121),(R Z7610 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z467,Z4921,Z467,Z467⟩,⟨(R Z1337 u92 92),Z5421,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2272,(R Z6746 u116 116),Z2272,Z2272⟩,Z3353⟩,⟨⟨Z585,Z5080,Z585,Z585⟩,⟨Z1592,(R Z5579 u124 124),Z1592,Z1592⟩,⟨(R (R Z2477 u46 46) u64 64),Z6942,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3675⟩,⟨⟨Z797,Z5191,Z797,Z797⟩,⟨(R u100 Z1857 100),(R Z5814 u124 124),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2677,(R Z7263 u116 116),Z2677,Z2677⟩,(R Z4183 u124 124)⟩⟩,⟨⟨⟨Z268,Z4820,Z268,Z268⟩,⟨(R u82 Z1107 82),Z5334,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z2166,Z6474,Z2166,Z2166⟩,⟨(R u57 Z3034 57),Z7729,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z487,(R Z4950 u124 124),Z487,Z487⟩,⟨(R Z1392 u92 92),Z5472,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2323,Z6811,Z2323,Z2323⟩,Z3427⟩,⟨⟨Z632,(R Z5100 u124 124),Z632,Z632⟩,⟨(R u65 Z1692 65),(R Z5736 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2509 57),Z7044,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3737⟩,⟨⟨(R u82 Z895 82),Z5214,(R u82 Z895 82),(R u82 Z895 82)⟩,⟨(R u117 Z1914 117),Z5838,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u62 (R u54 Z2783 54) 62),Z7300,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩,(R Z4687 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4753,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z924,Z5271,Z924,Z924⟩,⟨(R Z1975 u118 118),Z5970,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2885,Z7437,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z340 7),Z4876,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u32 Z1200 32),Z5382,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2220,(R Z6646 u116 116),Z2220,Z2220⟩,Z3228⟩,⟨⟨(R u79 Z532 79),Z5036,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5506 u124 124),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2394 126),Z6886,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3546⟩,⟨⟨Z691,Z5152,Z691,Z691⟩,⟨(R u100 Z1751 100),Z5768,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2616,Z7158,Z2616,Z2616⟩,Z3830⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4776,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u28 Z975 28),Z5295,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u100 Z2067 100),Z6066,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u57 Z2941 57),(R Z7488 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4901 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1274 121),(R Z5401 u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2245,Z6723,Z2245,Z2245⟩,(R Z3263 u125 125)⟩,⟨⟨(R u28 Z562 28),Z5064,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u126 Z1535 126),Z5552,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u79 Z2437 79),Z6911,(R u79 Z2437 79),(R u79 Z2437 79)⟩,Z3620⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z5172,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R u100 Z1793 100),(R Z5794 u124 124),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R Z2660 u116 116),(R Z7200 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3875⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4796,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1044,Z5318,Z1044,Z1044⟩,⟨(R u121 Z2125 121),(R Z6226 u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7630 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z473,Z4932,Z473,Z473⟩,⟨(R u28 Z1347 28),(R Z5429 u124 124),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u100 Z2279 100),Z6761,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3373⟩,⟨⟨Z594,Z5085,Z594,Z594⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5711,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2488,(R Z6990 u116 116),Z2488,Z2488⟩,Z3696⟩,⟨⟨(R u82 (R u65 Z840 65) 82),Z5197,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R u100 Z1866 100),Z5818,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R Z2689 u36 36),Z7274,(R Z2689 u36 36),(R Z2689 u36 36)⟩,Z4295⟩⟩,⟨⟨⟨Z292,Z4853,Z292,Z292⟩,⟨(R u82 Z1114 82),Z5363,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z2180,Z6514,Z2180,Z2180⟩,⟨(R u121 Z3058 121),Z7778,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z491,Z4963,Z491,Z491⟩,⟨(R u28 Z1398 28),Z5478,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2336,Z6830,Z2336,Z2336⟩,Z3445⟩,⟨⟨(R u79 Z641 79),Z5109,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u65 Z1700 65),(R Z5741 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7061,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3756⟩,⟨⟨(R u82 Z902 82),(R Z5220 u124 124),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨Z1928,(R Z5845 u124 124),Z1928,Z1928⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z7341 u116 116),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,Z4733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4761,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z942,Z5276,Z942,Z942⟩,⟨(R u7 Z1986 7),Z6002,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2897,(R Z7442 u116 116),Z2897,Z2897⟩⟩,⟨⟨(R u7 Z344 7),Z4883,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1232 u72 72) u87 87) u96 96),Z5387,(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,⟨Z2225,(R Z6682 u116 116),Z2225,Z2225⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z546,Z5044,Z546,Z546⟩,⟨Z1475,Z5535,Z1475,Z1475⟩,⟨Z2403,Z6892,Z2403,Z2403⟩,Z3566⟩,⟨⟨Z701,Z5157,Z701,Z701⟩,⟨Z1755,Z5774,Z1755,Z1755⟩,⟨Z2629,Z7169,Z2629,Z2629⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4781,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u28 Z979 28),Z5300,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R (R Z2080 u72 72) u103 103),Z6086,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u121 Z2949 121),Z7584,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z440,Z4906,Z440,Z440⟩,⟨(R u121 Z1280 121),(R Z5406 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2252,(R Z6729 u116 116),Z2252,Z2252⟩,(R (R Z3315 u96 96) u124 124)⟩,⟨⟨(R u28 Z566 28),Z5070,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u126 Z1546 126),(R Z5564 u124 124),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u79 Z2446 79),Z6923,(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3642⟩,⟨⟨(R u32 Z770 32),Z5178,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R (R Z1817 u67 67) u103 103),Z5799,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R Z2664 u116 116),Z7240,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3883⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4803,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u117 Z1056 117),Z5322,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2136,Z6318,Z2136,Z2136⟩,⟨(R u57 Z3020 57),(R Z7683 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z479,Z4938,Z479,Z479⟩,⟨Z1381,Z5459,Z1381,Z1381⟩,⟨(R Z2291 u124 124),Z6780,(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3386⟩,⟨⟨(R Z598 u92 92),Z5091,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5719,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2500,Z7006,Z2500,Z2500⟩,Z3713⟩,⟨⟨(R u65 Z849 65),Z5202,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u100 Z1870 100) u116 116),Z5825,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨(R u117 Z2758 117),Z7280,(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z4403⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z4861,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u7 Z1135 7),Z5368,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2187,Z6570,Z2187,Z2187⟩,⟨(R u28 Z3080 28),(R Z7789 u116 116),(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R Z514 u15 15),Z4973,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u28 Z1403 28),(R Z5486 u124 124),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R Z2345 u125 125),Z6852,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3455⟩,⟨⟨Z653,Z5114,Z653,Z653⟩,⟨Z1706,(R Z5750 u124 124),Z1706,Z1706⟩,⟨(R u121 Z2547 121),Z7073,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3760⟩,⟨⟨(R u82 Z906 82),(R Z5233 u124 124),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1937,(R Z5852 u124 124),Z1937,Z1937⟩,⟨(R Z2846 u53 53),(R Z7368 u116 116),(R Z2846 u53 53),(R Z2846 u53 53)⟩,Z4737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4745,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u82 Z911 82),Z5262,(R u82 Z911 82),(R u82 Z911 82)⟩,⟨Z1957,Z5861,Z1957,Z1957⟩,⟨Z2856,Z7412,Z2856,Z2856⟩⟩,⟨⟨(R u7 Z310 7),Z4868,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1146 7),Z5374,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2198,Z6602,Z2198,Z2198⟩,⟨(R u126 Z3202 126),(R Z7828 u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u79 Z520 79),Z5013,(R u79 Z520 79),(R u79 Z520 79)⟩,⟨(R u28 Z1409 28),Z5493,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u126 Z2382 126),Z6868,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3503⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5143,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u100 Z1740 100),Z5755,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2563,Z7103,Z2563,Z2563⟩,Z3787⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4767,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z958,Z5284,Z958,Z958⟩,⟨(R u7 Z1996 7),Z6030,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2925 u116 116) u118 118),Z7457,(R (R Z2925 u116 116) u118 118),(R (R Z2925 u116 116) u118 118)⟩⟩,⟨⟨(R u1 Z402 1),Z4889,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u57 Z1242 57),Z5392,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2237,(R Z6702 u116 116),Z2237,Z2237⟩,Z3254⟩,⟨⟨Z553,(R Z5054 u124 124),Z553,Z553⟩,⟨Z1490,Z5544,Z1490,Z1490⟩,⟨(R Z2424 u15 15),Z6897,(R Z2424 u15 15),(R Z2424 u15 15)⟩,Z3595⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R Z5163 u124 124),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1765,Z5782,Z1765,Z1765⟩,⟨Z2651,Z7189,Z2651,Z2651⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4788,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u28 Z990 28),Z5306,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u57 Z2099 57),Z6146,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2956 121),Z7601,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z459,Z4916,Z459,Z459⟩,⟨(R u82 Z1319 82),(R Z5415 u124 124),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R Z2267 u36 36),Z6737,(R Z2267 u36 36),(R Z2267 u36 36)⟩,Z3337⟩,⟨⟨Z579,Z5077,Z579,Z579⟩,⟨(R u32 Z1560 32),Z5574,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2463,Z6935,Z2463,Z2463⟩,Z3651⟩,⟨⟨(R u79 Z785 79),(R Z5185 u124 124),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u100 Z1851 100),Z5806,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2671,Z7260,Z2671,Z2671⟩,Z4103⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4811 u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1079,Z5330,Z1079,Z1079⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6342 u116 116),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3031 57),(R Z7703 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z484,Z4946,Z484,Z484⟩,⟨(R Z1389 u92 92),Z5467,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6791 u116 116),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3422⟩,⟨⟨(R u79 Z628 79),Z5096,(R u79 Z628 79),(R u79 Z628 79)⟩,⟨(R u1 Z1674 1),(R Z5730 u124 124),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2505,(R Z7032 u116 116),Z2505,Z2505⟩,Z3732⟩,⟨⟨(R u82 Z891 82),Z5208,(R u82 Z891 82),(R u82 Z891 82)⟩,⟨Z1902,(R Z5835 u124 124),Z1902,Z1902⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7296,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z4655⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4750,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u82 Z915 82),Z5267,(R u82 Z915 82),(R u82 Z915 82)⟩,⟨(R Z1971 u118 118),(R Z5872 u124 124),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u54 Z2879 54),Z7423,(R u54 Z2879 54),(R u54 Z2879 54)⟩⟩,⟨⟨(R u7 Z337 7),Z4873,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u32 Z1193 32),Z5379,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2212,Z6634,Z2212,Z2212⟩,⟨(R u126 Z3209 126),(R Z7849 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u79 Z526 79),Z5023,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u32 (R u28 Z1413 28) 32),Z5498,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨(R u126 Z2390 126),(R Z6883 u116 116),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3519⟩,⟨⟨Z683,Z5148,Z683,Z683⟩,⟨Z1746,Z5761,Z1746,Z1746⟩,⟨(R u82 Z2596 82),Z7141,(R u82 Z2596 82),(R u82 Z2596 82)⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4773,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z968 u67 67) u87 87),Z5291,(R (R Z968 u67 67) u87 87),(R (R Z968 u67 67) u87 87)⟩,⟨(R Z2052 u36 36),Z6050,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R (R Z2930 u116 116) u118 118),Z7483,(R (R Z2930 u116 116) u118 118),(R (R Z2930 u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z422 65),Z4895,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1268 121),Z5397,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2241,Z6716,Z2241,Z2241⟩,(R Z3259 u125 125)⟩,⟨⟨Z557,Z5059,Z557,Z557⟩,⟨(R Z1498 u125 125),(R Z5549 u124 124),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u79 Z2431 79),Z6906,(R u79 Z2431 79),(R u79 Z2431 79)⟩,Z3616⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z5169,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R Z1789 u36 36),Z5790,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2657,Z7196,Z2657,Z2657⟩,Z3864⟩⟩,⟨⟨⟨Z162,Z4792,Z162,Z162⟩,⟨(R u82 Z1008 82),Z5313,(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R u121 Z2119 121),Z6206,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2963 121),(R Z7616 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z469,Z4922,Z469,Z469⟩,⟨Z1341,Z5424,Z1341,Z1341⟩,⟨(R u100 Z2273 100),Z6749,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3355⟩,⟨⟨Z587,Z5081,Z587,Z587⟩,⟨(R u79 Z1595 79),Z5580,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6943,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3689⟩,⟨⟨(R (R Z810 u72 72) u96 96),(R Z5192 u124 124),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨(R u100 Z1859 100),Z5815,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2679,Z7266,Z2679,Z2679⟩,Z4235⟩⟩,⟨⟨⟨Z270,(R Z4824 u124 124),Z270,Z270⟩,⟨(R u82 Z1108 82),Z5335,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2171,Z6502,Z2171,Z2171⟩,⟨(R u121 Z3055 121),(R Z7730 u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z488,Z4951,Z488,Z488⟩,⟨Z1393,Z5474,Z1393,Z1393⟩,⟨Z2326,Z6814,Z2326,Z2326⟩,Z3428⟩,⟨⟨Z635,Z5101,Z635,Z635⟩,⟨(R u65 Z1694 65),Z5737,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2521 57),Z7049,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3739⟩,⟨⟨(R u82 Z897 82),Z5215,(R u82 Z897 82),(R u82 Z897 82)⟩,⟨(R (R Z1919 u69 69) u103 103),Z5840,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u62 (R u54 Z2786 54) 62),Z7303,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩,Z4699⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4757,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z935,Z5272,Z935,Z935⟩,⟨(R Z1976 u118 118),Z5986,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2888,Z7439,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z341 7),Z4877,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1205,Z5383,Z1205,Z1205⟩,⟨Z2221,Z6654,Z2221,Z2221⟩,Z3231⟩,⟨⟨Z535,(R Z5040 u124 124),Z535,Z535⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5508 u124 124),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2396,Z6888,Z2396,Z2396⟩,Z3547⟩,⟨⟨Z692,Z5154,Z692,Z692⟩,⟨(R u100 Z1752 100),Z5769,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2619,Z7159,Z2619,Z2619⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4777,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z976,(R Z5296 u124 124),Z976,Z976⟩,⟨(R u100 Z2068 100),Z6070,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u57 Z2945 57),Z7569,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4903 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1276 121),Z5402,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2246,Z6725,Z2246,Z2246⟩,(R u126 Z3292 126)⟩,⟨⟨(R u28 Z563 28),Z5065,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u126 Z1536 126),Z5553,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2439,Z6912,Z2439,Z2439⟩,Z3632⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z5173,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R u100 Z1794 100),Z5795,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R Z2661 u116 116),Z7223,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3880⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4797 u124 124),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R Z1046 u53 53),Z5319,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u121 Z2126 121),Z6262,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7641 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z476,Z4934,Z476,Z476⟩,⟨(R u28 Z1349 28),Z5454,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2281,(R Z6762 u116 116),Z2281,Z2281⟩,Z3375⟩,⟨⟨(R Z595 u92 92),(R Z5086 u124 124),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u32 (R u28 Z1612 28) 32),(R Z5715 u124 124),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2490,Z7001,Z2490,Z2490⟩,Z3707⟩,⟨⟨(R u82 (R u65 Z843 65) 82),Z5198,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R (R u100 Z1867 100) u116 116),Z5820,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R Z2690 u36 36),Z7275,(R Z2690 u36 36),(R Z2690 u36 36)⟩,(R Z4307 u124 124)⟩⟩,⟨⟨⟨Z293,(R Z4857 u124 124),Z293,Z293⟩,⟨(R u82 Z1119 82),Z5364,(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z2183,Z6518,Z2183,Z2183⟩,⟨(R u121 Z3059 121),Z7779,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z492,(R Z4964 u124 124),Z492,Z492⟩,⟨(R u32 (R u28 Z1399 28) 32),(R Z5479 u124 124),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2339,Z6835,Z2339,Z2339⟩,Z3451⟩,⟨⟨Z644,Z5110,Z644,Z644⟩,⟨(R u65 Z1701 65),Z5742,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2541 121),Z7064,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3757⟩,⟨⟨(R u82 Z903 82),Z5221,(R u82 Z903 82),(R u82 Z903 82)⟩,⟨(R u54 Z1930 54),Z5846,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z7362,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,Z4734⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4762,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z943,Z5277,Z943,Z943⟩,⟨(R u7 Z1987 7),Z6010,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2912,Z7443,Z2912,Z2912⟩⟩,⟨⟨Z387,Z4884,Z387,Z387⟩,⟨(R (R (R Z1233 u72 72) u87 87) u96 96),(R Z5388 u124 124),(R (R (R Z1233 u72 72) u87 87) u96 96),(R (R (R Z1233 u72 72) u87 87) u96 96)⟩,⟨Z2230,Z6686,Z2230,Z2230⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z547,(R Z5045 u124 124),Z547,Z547⟩,⟨Z1479,Z5536,Z1479,Z1479⟩,⟨Z2404,Z6893,Z2404,Z2404⟩,Z3570⟩,⟨⟨Z702,Z5158,Z702,Z702⟩,⟨Z1756,Z5776,Z1756,Z1756⟩,⟨Z2632,Z7173,Z2632,Z2632⟩,Z3841⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4782 u124 124),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z980,(R Z5301 u124 124),Z980,Z980⟩,⟨Z2083,Z6090,Z2083,Z2083⟩,⟨(R u121 Z2951 121),(R Z7586 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z450,Z4910,Z450,Z450⟩,⟨Z1282,Z5407,Z1282,Z1282⟩,⟨Z2254,Z6731,Z2254,Z2254⟩,Z3317⟩,⟨⟨Z573,(R Z5071 u124 124),Z573,Z573⟩,⟨(R Z1547 u96 96),Z5566,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R Z2448 u103 103),Z6925,(R Z2448 u103 103),(R Z2448 u103 103)⟩,Z3644⟩,⟨⟨Z771,Z5180,Z771,Z771⟩,⟨(R u100 Z1845 100),(R Z5800 u124 124),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2665,Z7241,Z2665,Z2665⟩,Z3884⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u72 72),Z4806,(R (R Z188 u67 67) u72 72),(R (R Z188 u67 67) u72 72)⟩,⟨(R u117 Z1058 117),Z5324,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2145,Z6322,Z2145,Z2145⟩,⟨(R u57 Z3021 57),Z7684,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z480,Z4941,Z480,Z480⟩,⟨Z1384,Z5461,Z1384,Z1384⟩,⟨Z2295,Z6782,Z2295,Z2295⟩,Z3388⟩,⟨⟨Z599,Z5092,Z599,Z599⟩,⟨Z1659,Z5722,Z1659,Z1659⟩,⟨Z2501,(R Z7007 u116 116),Z2501,Z2501⟩,Z3715⟩,⟨⟨(R u65 Z851 65),Z5203,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,(R Z5826 u124 124),Z1871,Z1871⟩,⟨(R u117 Z2761 117),Z7287,(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z4535⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z4862,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u7 Z1139 7),Z5370,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2188,Z6574,Z2188,Z2188⟩,⟨(R u28 Z3081 28),Z7791,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4977 u124 124),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u28 Z1404 28),Z5487,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R Z2346 u125 125),(R Z6854 u116 116),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3456⟩,⟨⟨Z654,Z5138,Z654,Z654⟩,⟨Z1712,Z5751,Z1712,Z1712⟩,⟨(R u121 Z2548 121),Z7075,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3762⟩,⟨⟨(R u82 Z907 82),Z5234,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R Z1946 u46 46),Z5854,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R Z2848 u53 53),Z7373,(R Z2848 u53 53),(R Z2848 u53 53)⟩,Z4740⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4746,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u82 Z912 82),Z5263,(R u82 Z912 82),(R u82 Z912 82)⟩,⟨Z1959,(R Z5862 u124 124),Z1959,Z1959⟩,⟨(R u117 Z2862 117),Z7414,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u7 Z316 7),Z4869,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1148 7),Z5375,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2207,Z6610,Z2207,Z2207⟩,⟨(R u126 Z3203 126),Z7839,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z522,Z5014,Z522,Z522⟩,⟨(R u28 Z1410 28),Z5494,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u126 Z2384 126),Z6869,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3505⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5145,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u100 Z1741 100),Z5756,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u54 Z2566 54),(R Z7105 u116 116),(R u54 Z2566 54),(R u54 Z2566 54)⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4768,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z964 u67 67) u87 87),Z5286,(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩,⟨(R u7 Z1997 7),Z6034,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2926 u116 116) u118 118),Z7458,(R (R Z2926 u116 116) u118 118),(R (R Z2926 u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z415 65),Z4891,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1248 57),Z5394,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2238,(R Z6710 u116 116),Z2238,Z2238⟩,Z3255⟩,⟨⟨(R u28 Z554 28),(R Z5056 u124 124),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R Z1495 u125 125),Z5545,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2426 u15 15),Z6898,(R Z2426 u15 15),(R Z2426 u15 15)⟩,Z3596⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z5164,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨Z1779,(R Z5786 u124 124),Z1779,Z1779⟩,⟨Z2652,Z7193,Z2652,Z2652⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4789,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u82 Z997 82),(R Z5310 u124 124),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u121 Z2112 121),Z6150,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2957 121),Z7602,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z460,Z4918,Z460,Z460⟩,⟨(R u82 Z1322 82),(R Z5417 u124 124),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2269,Z6739,Z2269,Z2269⟩,Z3351⟩,⟨⟨Z581,Z5078,Z581,Z581⟩,⟨Z1566,(R Z5575 u124 124),Z1566,Z1566⟩,⟨Z2472,Z6937,Z2472,Z2472⟩,Z3663⟩,⟨⟨(R u79 Z788 79),Z5186,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u100 Z1853 100),(R Z5809 u124 124),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2673,Z7261,Z2673,Z2673⟩,Z4131⟩⟩,⟨⟨⟨Z247,Z4812,Z247,Z247⟩,⟨(R u54 Z1086 54),Z5332,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6430,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z3032 57),Z7723,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z485,Z4947,Z485,Z485⟩,⟨(R Z1390 u92 92),Z5470,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6807,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3424⟩,⟨⟨(R u79 Z629 79),Z5097,(R u79 Z629 79),(R u79 Z629 79)⟩,⟨(R u1 Z1675 1),Z5731,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2506,Z7033,Z2506,Z2506⟩,Z3733⟩,⟨⟨(R u82 Z892 82),Z5211,(R u82 Z892 82),(R u82 Z892 82)⟩,⟨(R u117 Z1903 117),Z5836,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7298,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,Z4675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4751,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u82 Z916 82),Z5268,(R u82 Z916 82),(R u82 Z916 82)⟩,⟨(R Z1973 u118 118),Z5958,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u54 Z2881 54),Z7425,(R u54 Z2881 54),(R u54 Z2881 54)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4874 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u32 Z1196 32),(R Z5380 u124 124),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2213,Z6638,Z2213,Z2213⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z7851 u116 116),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨Z529,(R Z5027 u124 124),Z529,Z529⟩,⟨(R u28 Z1414 28),(R Z5501 u124 124),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u126 Z2391 126),Z6884,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3521⟩,⟨⟨Z684,Z5150,Z684,Z684⟩,⟨(R u100 Z1749 100),Z5765,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R Z2607 u116 116) u118 118),Z7142,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4774,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z969 u67 67) u87 87),Z5292,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R Z2053 u36 36),Z6054,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u57 Z2939 57),(R Z7484 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4896 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1270 121),Z5398,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2242,Z6718,Z2242,Z2242⟩,(R Z3260 u125 125)⟩,⟨⟨(R u28 Z558 28),Z5062,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R Z1499 u125 125),Z5550,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2433,Z6909,Z2433,Z2433⟩,Z3618⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R Z5170 u124 124),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R Z1790 u36 36),Z5791,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2658,Z7198,Z2658,Z2658⟩,Z3866⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4793,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R Z1021 u92 92) u116 116),Z5316,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u121 Z2121 121),Z6218,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7627,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z470,Z4927,Z470,Z470⟩,⟨(R u28 Z1344 28),Z5425,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2275,Z6755,Z2275,Z2275⟩,Z3357⟩,⟨⟨Z590,Z5082,Z590,Z590⟩,⟨(R u79 Z1598 79),(R Z5584 u124 124),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6960,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3690⟩,⟨⟨Z811,Z5193,Z811,Z811⟩,⟨(R u100 Z1862 100),(R Z5816 u124 124),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2681,Z7267,Z2681,Z2681⟩,Z4253⟩⟩,⟨⟨⟨Z290,Z4825,Z290,Z290⟩,⟨Z1110,(R Z5338 u124 124),Z1110,Z1110⟩,⟨Z2175,Z6506,Z2175,Z2175⟩,⟨(R u121 Z3056 121),(R Z7732 u116 116),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z489,Z4952,Z489,Z489⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5475,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2330,(R Z6816 u116 116),Z2330,Z2330⟩,Z3430⟩,⟨⟨(R u79 Z637 79),Z5105,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u65 Z1695 65),Z5738,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2522 57),Z7055,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3741⟩,⟨⟨(R u82 Z899 82),Z5216,(R u82 Z899 82),(R u82 Z899 82)⟩,⟨Z1924,(R Z5841 u124 124),Z1924,Z1924⟩,⟨(R u62 (R u54 Z2787 54) 62),Z7323,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩,(R Z4703 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4758,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z938,Z5274,Z938,Z938⟩,⟨(R u7 Z1981 7),Z5994,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u54 Z2890 54),Z7440,(R u54 Z2890 54),(R u54 Z2890 54)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4881 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1221,Z5384,Z1221,Z1221⟩,⟨Z2222,(R Z6666 u116 116),Z2222,Z2222⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u79 Z538 79),Z5041,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5533,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2401,Z6889,Z2401,Z2401⟩,Z3563⟩,⟨⟨Z699,(R Z5155 u124 124),Z699,Z699⟩,⟨(R u100 Z1753 100),Z5771,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2620,Z7167,Z2620,Z2620⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4778,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z977,Z5297,Z977,Z977⟩,⟨Z2070,Z6078,Z2070,Z2070⟩,⟨(R u57 Z2947 57),(R Z7576 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4904,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1277 121),Z5403,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2248,Z6726,Z2248,Z2248⟩,(R u126 Z3293 126)⟩,⟨⟨Z564,Z5066,Z564,Z564⟩,⟨(R u126 Z1544 126),(R Z5557 u124 124),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u79 Z2440 79),Z6914,(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3633⟩,⟨⟨(R u79 Z754 79),Z5175,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u100 Z1799 100),Z5796,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2662 u116 116),Z7224,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3881⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4798,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R Z1049 u53 53),Z5320,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u121 Z2128 121),Z6282,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3018,(R Z7658 u116 116),Z3018,Z3018⟩⟩,⟨⟨Z477,(R Z4935 u124 124),Z477,Z477⟩,⟨Z1358,Z5455,Z1358,Z1358⟩,⟨(R u100 Z2283 100),Z6764,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3382⟩,⟨⟨(R Z596 u92 92),Z5087,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u32 Z1614 32),Z5717,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2493,Z7003,Z2493,Z2493⟩,Z3708⟩,⟨⟨(R u82 (R u65 Z845 65) 82),Z5199,(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨(R (R u100 Z1868 100) u116 116),(R Z5821 u124 124),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R Z2691 u36 36),(R Z7276 u116 116),(R Z2691 u36 36),(R Z2691 u36 36)⟩,Z4351⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z4859,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R Z1126 u118 118),Z5366,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2185,(R Z6526 u116 116),Z2185,Z2185⟩,⟨(R u121 Z3060 121),(R Z7780 u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z493,Z4965,Z493,Z493⟩,⟨(R u32 (R u28 Z1400 28) 32),Z5480,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨(R Z2342 u125 125),(R Z6837 u116 116),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3452⟩,⟨⟨(R Z650 u69 69),Z5112,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u65 Z1703 65),Z5744,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2542 121),Z7069,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3758⟩,⟨⟨(R u82 Z904 82),Z5229,(R u82 Z904 82),(R u82 Z904 82)⟩,⟨Z1931,(R Z5850 u124 124),Z1931,Z1931⟩,⟨Z2825,Z7366,Z2825,Z2825⟩,Z4735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4763,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z945,Z5279,Z945,Z945⟩,⟨(R u7 Z1990 7),Z6014,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2913,Z7453,Z2913,Z2913⟩⟩,⟨⟨(R u1 Z389 1),Z4886,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1234 u72 72) u96 96),Z5389,(R (R Z1234 u72 72) u96 96),(R (R Z1234 u72 72) u96 96)⟩,⟨Z2233,Z6690,Z2233,Z2233⟩,Z3243⟩,⟨⟨(R u28 Z549 28),Z5046,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1481,Z5539,Z1481,Z1481⟩,⟨Z2407,Z6894,Z2407,Z2407⟩,Z3589⟩,⟨⟨Z703,Z5159,Z703,Z703⟩,⟨Z1757,(R Z5777 u124 124),Z1757,Z1757⟩,⟨Z2635,Z7177,Z2635,Z2635⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4783,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 Z987 28),Z5302,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u57 Z2086 57),(R Z6094 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2952 121),Z7597,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z452,Z4912,Z452,Z452⟩,⟨Z1288,Z5409,Z1288,Z1288⟩,⟨Z2255,Z6732,Z2255,Z2255⟩,Z3318⟩,⟨⟨Z574,Z5072,Z574,Z574⟩,⟨Z1553,(R Z5570 u124 124),Z1553,Z1553⟩,⟨Z2454,Z6926,Z2454,Z2454⟩,Z3645⟩,⟨⟨(R u32 Z774 32),(R Z5181 u124 124),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u100 Z1846 100),Z5802,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2667,Z7242,Z2667,Z2667⟩,Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4807,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u117 Z1067 117),(R Z5325 u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2151,Z6330,Z2151,Z2151⟩,⟨(R u57 Z3022 57),Z7698,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z481,Z4942,Z481,Z481⟩,⟨Z1385,(R Z5462 u124 124),Z1385,Z1385⟩,⟨Z2310,Z6784,Z2310,Z2310⟩,Z3390⟩,⟨⟨Z609,Z5093,Z609,Z609⟩,⟨(R u1 Z1663 1),(R Z5723 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2502,Z7012,Z2502,Z2502⟩,Z3716⟩,⟨⟨(R u65 Z853 65),Z5205,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1893,Z5827,Z1893,Z1893⟩,⟨(R u117 Z2764 117),(R Z7288 u116 116),(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z4571⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4863,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u7 Z1141 7),(R Z5371 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2189,Z6582,Z2189,Z2189⟩,⟨(R u28 Z3091 28),(R Z7792 u116 116),(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z517,Z4978,Z517,Z517⟩,⟨(R u32 (R u28 Z1405 28) 32),Z5488,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R Z2347 u125 125),Z6857,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3458⟩,⟨⟨Z657,Z5139,Z657,Z657⟩,⟨Z1729,(R Z5752 u124 124),Z1729,Z1729⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7078,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3763⟩,⟨⟨(R u82 Z908 82),Z5258,(R u82 Z908 82),(R u82 Z908 82)⟩,⟨Z1951,(R Z5855 u124 124),Z1951,Z1951⟩,⟨Z2850,Z7392,Z2850,Z2850⟩,Z4741⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34362 ok34362)
