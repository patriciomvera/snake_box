import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s40059 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490139) (lf 7453232280287582666764) (lf 90117)) (node (lf 105563922071696) (lf 116557561413716) (lf 7674737340853250474026) (lf 105563922071696)) (node (lf 106115624272048) (lf 1117009263874179112) (lf 106115624272048) (lf 106115624272048)) (node (lf 9076870067985174806694) (lf 1026932871938129996) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 79174032212100) (lf 9328721944) (lf 7453277320681902964756) (lf 79174032212100)) (node (lf 8633913990596238000266) (lf 954857684640038936) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535120453641) (lf 918836583665713204) (lf 44535120453641) (lf 44535120453641)) (node (lf 679987) (lf 134701181517850) (lf 679987) (lf 679987))) (node (node (lf 14027071633) (lf 128652189450280) (lf 738678310154010650) (lf 14027071633)) (node (lf 3557187619) (lf 1117018059967332376) (lf 3557187619) (lf 3557187619)) (node (lf 1728595) (lf 918834384642572342) (lf 1728595) (lf 1728595)) (node (lf 3195149) (lf 6789068426640514777096) (lf 3195149) (lf 3195149))) (node (node (lf 31338296188937) (lf 1116992772475125814) (lf 972868789983707174) (lf 31338296188937)) (node (lf 66524279119913) (lf 1035913683047989276) (lf 66524279119913) (lf 66524279119913)) (node (lf 14832803997) (lf 1053947873035092032) (lf 14832803997) (lf 14832803997)) (node (lf 3391797) (lf 8781478916191355863048) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597573) (lf 3457387) (lf 7674755338759085572108) (lf 1597573)) (node (lf 125905692565667) (lf 128649974726667) (lf 7674737344151785357360) (lf 125905692565667)) (node (lf 13624729795) (lf 94563771777068) (lf 13624729795) (lf 13624729795)) (node (lf 131407411765419) (lf 125351037190230) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 42334217805837) (lf 136348502523928) (lf 7674755343157132083220) (lf 42334217805837)) (node (lf 130304007577741) (lf 864791188308672536) (lf 130304007577741) (lf 130304007577741)) (node (lf 128656552321162) (lf 112155286896692) (lf 128656552321162) (lf 128656552321162)) (node (lf 2023543) (lf 134703731736650) (lf 2023543) (lf 2023543))) (node (node (lf 12013723795) (lf 1053936877918584843) (lf 7453250302382673575962) (lf 12013723795)) (node (lf 34638441930791) (lf 819740897712701468) (lf 34638441930791) (lf 34638441930791)) (node (lf 1531272257522515988) (lf 9150539923744552026166) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3211543) (lf 7231799291609604079624) (lf 3211543) (lf 3211543))) (node (node (lf 85232590957988797898440714) (lf 1116994970222805003) (lf 972878685588357176) (lf 85232590957988797898440714)) (node (lf 1414164371814629418) (lf 105557411659816) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 7181492323) (lf 1026926274868330560) (lf 7181492323) (lf 7181492323)) (node (lf 3211583) (lf 7969930263337716285448) (lf 3211583) (lf 3211583)))) (node (node (node (lf 4630618117) (lf 3408249) (lf 7969669061156398088212) (lf 4630618117)) (node (lf 100617059360931) (lf 1117021359509012586) (lf 7674755362948341383224) (lf 100617059360931)) (node (lf 97926681115943860034904068) (lf 1026915279751938092) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15906480301) (lf 9150639029324633423974) (lf 15906480301) (lf 15906480301))) (node (node (lf 385041) (lf 954848888546885643) (lf 7453205264187376533526) (lf 385041)) (node (lf 7449468967) (lf 1053944574500093976) (lf 7449468967) (lf 7449468967)) (node (lf 112713566560397) (lf 116554273030196) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712130745) (lf 1103490772705525816) (lf 16712130745) (lf 16712130745))) (node (node (lf 116558702747794) (lf 9328836660) (lf 972867690203643936) (lf 116558702747794)) (node (lf 105015777091735) (lf 7822239228152575868956) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106587159) (lf 8412580091001303466042) (lf 48934106587159) (lf 48934106587159)) (node (lf 3522845) (lf 7674566185375712411656) (lf 3522845) (lf 3522845))) (node (node (lf 1279039888305586188) (lf 1053947873035026443) (lf 6789167522324991524902) (lf 1279039888305586188)) (node (lf 34638576148527) (lf 100061598367784) (lf 34638576148527) (lf 34638576148527)) (node (lf 23891583044) (lf 1035940071326974024) (lf 23891583044) (lf 23891583044)) (node (lf 3293511) (lf 8781316788803793485836) (lf 3293511) (lf 3293511)))) (node (node (node (lf 581639) (lf 85770966892568) (lf 7453205263087864905748) (lf 581639)) (node (lf 32438613270563) (lf 1116978477548142616) (lf 7969903274725300846660) (lf 32438613270563)) (node (lf 56630687899719) (lf 9150611975841031946284) (lf 56630687899719) (lf 56630687899719)) (node (lf 1958125) (lf 1103490769752735756) (lf 1958125) (lf 1958125))) (node (node (lf 3288473613) (lf 100064618266664) (lf 7231952421693516349462) (lf 3288473613)) (node (lf 35737416572945) (lf 136347495497752) (lf 35737416572945) (lf 35737416572945)) (node (lf 5436465227) (lf 1053968763756265524) (lf 5436465227) (lf 5436465227)) (node (lf 3227907) (lf 1103512764549021776) (lf 3227907) (lf 3227907))) (node (node (lf 12215050374) (lf 100064886849590) (lf 7969849211738563002400) (lf 12215050374)) (node (lf 9076653868811560468630) (lf 954848888547246108) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426865689) (lf 1053944574500323386) (lf 66526426865689) (lf 66526426865689)) (node (lf 3195179) (lf 7969741112153366380552) (lf 3195179) (lf 3195179))) (node (node (lf 4228128799) (lf 128651921014856) (lf 7453376409769309945894) (lf 4228128799)) (node (lf 864796144299327662) (lf 1026926274868150312) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 13208400238163494748198) (lf 128649974726728) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3391829) (lf 738678309214486540) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 155655) (lf 3375461) (lf 7453277316283856453644) (lf 155655)) (node (lf 6644097059) (lf 1117009265149542484) (lf 7231952435987167510576) (lf 6644097059)) (node (lf 106115221553312) (lf 128649974693928) (lf 106115221553312) (lf 106115221553312)) (node (lf 2040037) (lf 9150621000632472748108) (lf 2040037) (lf 2040037))) (node (node (lf 9664798854) (lf 116557561364504) (lf 7453313349478921994260) (lf 9664798854)) (node (lf 1351106279510458380) (lf 100059182432280) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 48933166948361) (lf 1026922976333217844) (lf 48933166948361) (lf 48933166948361)) (node (lf 2007251) (lf 1103483074513403936) (lf 2007251) (lf 2007251))) (node (node (lf 1543675923) (lf 94561490010123) (lf 7305631313796454940698) (lf 1543675923)) (node (lf 12282388643) (lf 85765396955164) (lf 12282388643) (lf 12282388643)) (node (lf 5704933395) (lf 1026920777310076982) (lf 5704933395) (lf 5704933395)) (node (lf 3326221) (lf 7453151213295266594824) (lf 3326221) (lf 3326221))) (node (node (lf 84628054252200188107210772) (lf 102263910105146) (lf 909820594223661098) (lf 84628054252200188107210772)) (node (lf 66524816023577) (lf 9150611967044938924060) (lf 66524816023577) (lf 66524816023577)) (node (lf 1810593) (lf 918839883140268096) (lf 1810593) (lf 1810593)) (node (lf 3522869) (lf 7305793433487435923464) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1204363) (lf 3285391) (lf 5682272796012252938260) (lf 1204363)) (node (lf 125355399856260) (lf 136348770959450) (lf 8781560002974881234992) (lf 125355399856260)) (node (lf 15235375299) (lf 1116987273641361452) (lf 15235375299) (lf 15235375299)) (node (lf 1071986469458493610) (lf 1035953265466703958) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 81000834017453136398098442) (lf 774704900767711243) (lf 8781587009179482718228) (lf 81000834017453136398098442)) (node (lf 1062946280693907596) (lf 100061329932312) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 44535388921925) (lf 125351037042740) (lf 44535388921925) (lf 44535388921925)) (node (lf 7986798679) (lf 1103483074916057126) (lf 7986798679) (lf 7986798679))) (node (node (lf 7748434236364146507923) (lf 100064886702132) (lf 7453340374375221149722) (lf 7748434236364146507923)) (node (lf 30239992635415) (lf 918820090991247388) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311307530437) (lf 1053942375477067830) (lf 119311307530437) (lf 119311307530437)) (node (lf 3326231) (lf 7969669054559328321544) (lf 3326231) (lf 3326231))) (node (node (lf 102265051635850) (lf 918839882200645643) (lf 891820489365307460) (lf 102265051635850)) (node (lf 105015911276699) (lf 5771788328) (lf 105015911276699) (lf 105015911276699)) (node (lf 15369789603) (lf 1026926274868363328) (lf 15369789603) (lf 15369789603)) (node (lf 3350935) (lf 5903624713299868942348) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074084997) (lf 3506553) (lf 7231817312605183361044) (lf 11074084997)) (node (lf 1035923583015338118) (lf 774704900767711256) (lf 8781623057767711047736) (lf 1035923583015338118)) (node (lf 125908377182341) (lf 7822338316140471222316) (lf 125908377182341) (lf 125908377182341)) (node (lf 13503516619794991923246) (lf 1103483072902791176) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 647199) (lf 85767946993675) (lf 828752501456437270) (lf 647199)) (node (lf 12819243183) (lf 954868679756480536) (lf 12819243183) (lf 12819243183)) (node (lf 130306155323589) (lf 1117009263874179124) (lf 130306155323589) (lf 130306155323589)) (node (lf 2007261) (lf 1103490773108179006) (lf 2007261) (lf 2007261))) (node (node (lf 1237015) (lf 125351036878859) (lf 7674593220167616217120) (lf 1237015)) (node (lf 135802102669463) (lf 8633895967397272535068) (lf 135802102669463) (lf 135802102669463)) (node (lf 12618104419557713788998) (lf 102260353335354) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3277089) (lf 792723703497883656) (lf 3277089) (lf 3277089))) (node (node (lf 86322065875085) (lf 112159246352456) (lf 7010591501604692099110) (lf 86322065875085)) (node (lf 11732417495893667069982) (lf 1116992771199516712) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15906676901) (lf 116554273030216) (lf 15906676901) (lf 15906676901)) (node (lf 3490121) (lf 7453160222693544607756) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1630343) (lf 2684551179) (lf 792723704303190036) (lf 1630343)) (node (lf 90068884532267570048622602) (lf 102258474024984) (lf 7969903275824812474438) (lf 90068884532267570048622602)) (node (lf 56630687948871) (lf 864791188308672564) (lf 56630687948871) (lf 56630687948871)) (node (lf 1958065) (lf 1103483073708097556) (lf 1958065) (lf 1958065))) (node (node (lf 5435957257) (lf 105562176487464) (lf 7453340372176197894166) (lf 5435957257)) (node (lf 11215908654132681310224) (lf 116554004594712) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 7449731147) (lf 7822257256844736544822) (lf 7449731147) (lf 7449731147)) (node (lf 3318163) (lf 738667313829609480) (lf 3318163) (lf 3318163))) (node (node (lf 48929945346069) (lf 954863185889493046) (lf 7969876233336327274528) (lf 48929945346069)) (node (lf 31339772813337) (lf 1035913683047874588) (lf 31339772813337) (lf 31339772813337)) (node (lf 16711885013) (lf 1116994970223067194) (lf 16711885013) (lf 16711885013)) (node (lf 3326251) (lf 7305676339897124077576) (lf 3326251) (lf 3326251))) (node (node (lf 1318945) (lf 136347495497739) (lf 7969903258232626429990) (lf 1318945)) (node (lf 4362592313) (lf 116553870278696) (lf 4362592313) (lf 4362592313)) (node (lf 16577847527) (lf 1117018059967332424) (lf 16577847527) (lf 16577847527)) (node (lf 3539285) (lf 7674566187574735667212) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 286739) (lf 3506533) (lf 7674674273965792755724) (lf 286739)) (node (lf 12013838499) (lf 126450683002891) (lf 7305766433879904206896) (lf 12013838499)) (node (lf 5033746499) (lf 1117018059967332392) (lf 5033746499) (lf 5033746499)) (node (lf 1630363545429098570) (lf 1053958868151484500) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 221195) (lf 9060433944) (lf 7674701299961603538964) (lf 221195)) (node (lf 164929764409356) (lf 112155286732824) (lf 164929764409356) (lf 164929764409356)) (node (lf 12101460473106039095304) (lf 918839882200645684) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 2023603) (lf 1103496268653133856) (lf 2023603) (lf 2023603))) (node (node (lf 1812127763) (lf 864785695783780396) (lf 765702106941571098) (lf 1812127763)) (node (lf 837769598262853778) (lf 918820090991149084) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6107586627) (lf 7822338321638029361206) (lf 6107586627) (lf 6107586627)) (node (lf 3260687) (lf 5682272789415183171592) (lf 3260687) (lf 3260687))) (node (node (lf 1269787) (lf 954865384912748602) (lf 891809494249029680) (lf 1269787)) (node (lf 136352328261814) (lf 94561490010152) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832836817) (lf 9150503900445091135552) (lf 14832836817) (lf 14832836817)) (node (lf 3522871) (lf 8781532959386884407304) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597587) (lf 3359091) (lf 6272568606372032331796) (lf 1597587)) (node (lf 56627600613411) (lf 1117018060974129252) (lf 7305793459875714990136) (lf 56627600613411)) (node (lf 46734143692867) (lf 837764093523214380) (lf 46734143692867) (lf 46734143692867)) (node (lf 15906726117) (lf 1117021358502264918) (lf 15906726117) (lf 15906726117))) (node (node (lf 112711552835717) (lf 819740897712504843) (lf 6789095455934860443670) (lf 112711552835717)) (node (lf 3288719403) (lf 1053942375476805656) (lf 3288719403) (lf 3288719403)) (node (lf 1495239061920104516) (lf 954875276826345524) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16712130791) (lf 1103500667102363686) (lf 16712130791) (lf 16712130791))) (node (node (lf 46732801155093) (lf 105562444922932) (lf 7674737332057157451802) (lf 46732801155093)) (node (lf 93694038668630720082395158) (lf 1026906483658752028) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510599237829) (lf 8634103147273783115830) (lf 121510599237829) (lf 121510599237829)) (node (lf 3162395) (lf 7453178234893030866952) (lf 3162395) (lf 3162395))) (node (node (lf 18143888236565) (lf 105562176667712) (lf 909835987386449990) (lf 18143888236565)) (node (lf 104466155454618) (lf 128649974415400) (lf 104466155454618) (lf 104466155454618)) (node (lf 15772442819) (lf 8634103152771341254720) (lf 15772442819) (lf 15772442819)) (node (lf 3457347) (lf 6493920523659648335884) (lf 3457347) (lf 3457347)))) (node (node (node (lf 13221601413) (lf 3416479) (lf 7969687075554907602964) (lf 13221601413)) (node (lf 31339370061863) (lf 85766739034136) (lf 7674737351848366751806) (lf 31339370061863)) (node (lf 1026937276495052932) (lf 8412670155297269645356) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040943847) (lf 1103496267042521096) (lf 16040943847) (lf 16040943847))) (node (node (lf 1187975) (lf 1053928084040663068) (lf 7305658333195195957270) (lf 1187975)) (node (lf 16040452267) (lf 1053947873035026456) (lf 16040452267) (lf 16040452267)) (node (lf 121509793800333) (lf 128649974693940) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577847487) (lf 1103496271069052996) (lf 16577847487) (lf 16577847487))) (node (node (lf 47832447000599) (lf 128652189450292) (lf 7453277327278972731424) (lf 47832447000599)) (node (lf 135802505322663) (lf 864776895194464284) (lf 135802505322663) (lf 135802505322663)) (node (lf 48934106603593) (lf 1053944574500208698) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227943) (lf 909817293809729544) (lf 3227943) (lf 3227943))) (node (node (lf 121506572181645) (lf 116557561364552) (lf 7674674288259443916838) (lf 121506572181645)) (node (lf 12953575611) (lf 102260353220648) (lf 12953575611) (lf 12953575611)) (node (lf 1892455) (lf 1117009263874179144) (lf 1892455) (lf 1892455)) (node (lf 3391821) (lf 6125012663782550487052) (lf 3391821) (lf 3391821)))) (node (node (node (lf 22541666230281) (lf 9060122648) (lf 972867689398337556) (lf 22541666230281)) (node (lf 129204227498147) (lf 5771690008) (lf 7969930299621600002122) (lf 129204227498147)) (node (lf 13356253318) (lf 100061329932340) (lf 13356253318) (lf 13356253318)) (node (lf 15906513073) (lf 1103492969312894996) (lf 15906513073) (lf 15906513073))) (node (node (lf 9731940489) (lf 112159514787880) (lf 7674728322658879438870) (lf 9731940489)) (node (lf 106114751766673) (lf 1053958868151468056) (lf 106114751766673) (lf 106114751766673)) (node (lf 44535388905489) (lf 7527136373262611120182) (lf 44535388905489) (lf 44535388905489)) (node (lf 3383707) (lf 7969624018563054534664) (lf 3383707) (lf 3383707))) (node (node (lf 31337759301641) (lf 100061598367755) (lf 7674755349754201849888) (lf 31337759301641)) (node (lf 66524816023607) (lf 9150503880653881835548) (lf 66524816023607) (lf 66524816023607)) (node (lf 190221619183642) (lf 9150620990736868098106) (lf 190221619183642) (lf 190221619183642)) (node (lf 3506477) (lf 7453277314084833198088) (lf 3506477) (lf 3506477))) (node (node (lf 10625473221738958618640) (lf 1026932871938015243) (lf 7453277332776530870314) (lf 10625473221738958618640)) (node (lf 35737953509409) (lf 128649974579240) (lf 35737953509409) (lf 35737953509409)) (node (lf 15503777959) (lf 954875276960628812) (lf 15503777959) (lf 15503777959)) (node (lf 3473751) (lf 828752500785348620) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1106053) (lf 3457383) (lf 7969876222341210996748) (lf 1106053)) (node (lf 15235080355) (lf 136348770959446) (lf 7453367408067613327408) (lf 15235080355)) (node (lf 13356277955) (lf 864785690750517292) (lf 13356277955) (lf 13356277955)) (node (lf 13355938164155175485482) (lf 8486529211176512684116) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1269899) (lf 126452897726488) (lf 7674728321559367811092) (lf 1269899)) (node (lf 95119232770189) (lf 125351036878872) (lf 95119232770189) (lf 95119232770189)) (node (lf 99740291179273090748661770) (lf 1026926274868150324) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1108019663920054450) (lf 134702523777080) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10403094675) (lf 94567328825388) (lf 7305658335394219212826) (lf 10403094675)) (node (lf 1387139475112869908) (lf 1026906483658653724) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1744981) (lf 954863182601158710) (lf 1744981) (lf 1744981)) (node (lf 3195157) (lf 6272568599774962565128) (lf 3195157) (lf 3195157))) (node (node (lf 32437673615379) (lf 102260621656075) (lf 882806693040783416) (lf 32437673615379)) (node (lf 16644571321) (lf 954857684640038952) (lf 16644571321) (lf 16644571321)) (node (lf 120960776274080) (lf 8486457142587358347328) (lf 120960776274080) (lf 120960776274080)) (node (lf 3473723) (lf 8781541966586139164680) (lf 3473723) (lf 3473723)))) (node (node (node (lf 872488965) (lf 3506547) (lf 7231799298206673846292) (lf 872488965)) (node (lf 88858040197222780681601030) (lf 1117019160485757030) (lf 7453376419664914595896) (lf 88858040197222780681601030)) (node (lf 55531042054213) (lf 918828887084433452) (lf 55531042054213) (lf 55531042054213)) (node (lf 1941709) (lf 1117019159478976602) (lf 1941709) (lf 1941709))) (node (node (lf 7527046280383705464964) (lf 864776894657298443) (lf 6125039690877872898070) (lf 7527046280383705464964)) (node (lf 3154468903) (lf 954865381221548056) (lf 3154468903) (lf 3154468903)) (node (lf 121510062301387) (lf 1035940071326974004) (lf 121510062301387) (lf 121510062301387)) (node (lf 16577781943) (lf 1103490772168654896) (lf 16577781943) (lf 16577781943))) (node (node (lf 117108525670547) (lf 116553870114827) (lf 8781559990880253329434) (lf 117108525670547)) (node (lf 93696104730989123407757334) (lf 6863008536317934354460) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9003002018649834406036) (lf 9150639002936354357302) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3293467) (lf 6789122469836043321352) (lf 3293467) (lf 3293467))) (node (node (lf 10477894764999764770828) (lf 1026926274868150283) (lf 936859784173977674) (lf 10477894764999764770828)) (node (lf 1564735) (lf 100060390408232) (lf 1564735) (lf 1564735)) (node (lf 195719848542276) (lf 954875276826345544) (lf 195719848542276) (lf 195719848542276)) (node (lf 3162439) (lf 7305577262904345001996) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1105927) (lf 102263909990407) (lf 6789122476433113088020) (lf 1105927)) (node (lf 1333096279248805926) (lf 85767946993688) (lf 8781560010671462629438) (lf 1333096279248805926)) (node (lf 47833655337027) (lf 1116987273641639980) (lf 47833655337027) (lf 47833655337027)) (node (lf 1958063) (lf 134701181403148) (lf 1958063) (lf 1958063))) (node (node (lf 95667176423558) (lf 94567328481320) (lf 7453250300183650320406) (lf 95667176423558)) (node (lf 1450033) (lf 5771952152) (lf 1450033) (lf 1450033)) (node (lf 8707800064226900869260) (lf 128649974726708) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 991297) (lf 1103496271203270726) (lf 991297) (lf 991297))) (node (node (lf 84023517546408279848181766) (lf 837769595577647158) (lf 7674674284960909033504) (lf 84023517546408279848181766)) (node (lf 9076653869361651925158) (lf 864776896402423836) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106505241) (lf 9150503897146556252218) (lf 48934106505241) (lf 48934106505241)) (node (lf 3408169) (lf 7231871349203642138632) (lf 3408169) (lf 3408169))) (node (node (lf 990878240020267148) (lf 9328869448) (lf 7305793449980110340134) (lf 990878240020267148)) (node (lf 105015911309487) (lf 918839882200645672) (lf 105015911309487) (lf 105015911309487)) (node (lf 61029808136231) (lf 128649974693960) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211601) (lf 7305604284502109274124) (lf 3211601) (lf 3211601)))) (node (node (node (lf 79790579942186610048679940) (lf 100064886702104) (lf 7453232284685629177876) (lf 79790579942186610048679940)) (node (lf 129205167022243) (lf 128649974317080) (lf 129205167022243) (lf 129205167022243)) (node (lf 44535120453701) (lf 1053942375476805684) (lf 44535120453701) (lf 44535120453701)) (node (lf 974931) (lf 1103483073842315286) (lf 974931) (lf 974931))) (node (node (lf 10805715081) (lf 125351036780555) (lf 7674755344256643710998) (lf 10805715081)) (node (lf 864788446912544912) (lf 126450683002904) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1513254010252492816) (lf 8412580088802280210486) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 3260681) (lf 5903624711100845686792) (lf 3260681) (lf 3260681))) (node (node (lf 48930482233365) (lf 1035927978913873974) (lf 792724804888559654) (lf 48930482233365)) (node (lf 35737953542185) (lf 8634031075386093895708) (lf 35737953542185) (lf 35737953542185)) (node (lf 1810645) (lf 105558888218688) (lf 1810645) (lf 1810645)) (node (lf 3244337) (lf 7305739390291907379208) (lf 3244337) (lf 3244337))) (node (node (lf 106113677893777) (lf 1117004866834595916) (lf 7969822195638356869162) (lf 106113677893777)) (node (lf 106115691389105) (lf 116554004594728) (lf 106115691389105) (lf 106115691389105)) (node (lf 135805726941383) (lf 112156226535500) (lf 135805726941383) (lf 135805726941383)) (node (lf 3359067) (lf 972867688861466636) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 155653) (lf 3539291) (lf 7969741114352389636108) (lf 155653)) (node (lf 1335331) (lf 1026937269984591883) (lf 7674755355251759988778) (lf 1335331)) (node (lf 106115624272032) (lf 6040502312) (lf 106115624272032) (lf 106115624272032)) (node (lf 1892581) (lf 1035940071327088716) (lf 1892581) (lf 1892581))) (node (node (lf 79174032212100) (lf 112159246352408) (lf 7969786154746709934100) (lf 79174032212100)) (node (lf 8633913991695749628042) (lf 94563771711512) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 48933166964745) (lf 954865381221548084) (lf 48933166964745) (lf 48933166964745)) (node (lf 1666396739890462770) (lf 1103490770692259866) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14027202705) (lf 136348502523944) (lf 6125039693076896153626) (lf 14027202705)) (node (lf 3557187603) (lf 1053968763756265496) (lf 3557187603) (lf 3557187603)) (node (lf 5839167571) (lf 954863182198407222) (lf 5839167571) (lf 5839167571)) (node (lf 3244301) (lf 7010429355525432049672) (lf 3244301) (lf 3244301))) (node (node (lf 48930482233353) (lf 864793387331960843) (lf 1071947981786038310) (lf 48930482233353)) (node (lf 66524279119897) (lf 1053928081825906716) (lf 66524279119897) (lf 66524279119897)) (node (lf 14832738461) (lf 1116998268757803072) (lf 14832738461) (lf 14832738461)) (node (lf 3424565) (lf 7305766411889671651336) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1204359) (lf 3506539) (lf 7969903243938975268876) (lf 1204359)) (node (lf 94569074278532) (lf 128652189450330) (lf 7969885249331675054128) (lf 94569074278532)) (node (lf 14161600707) (lf 94564040212524) (lf 14161600707) (lf 14161600707)) (node (lf 129207851638955) (lf 126450683035734) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 80999653353768227677749252) (lf 136347495104523) (lf 7969903248337021779988) (lf 80999653353768227677749252)) (node (lf 130303739076749) (lf 100060390408216) (lf 130303739076749) (lf 130303739076749)) (node (lf 1053954476615417994) (lf 116553870278708) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 8121147495) (lf 134704134389840) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161207443) (lf 1116987273641295883) (lf 7453277323980437848090) (lf 14161207443)) (node (lf 34638441930775) (lf 837755296490618908) (lf 34638441930775) (lf 34638441930775)) (node (lf 12544182333624451366932) (lf 100061598629942) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3227927) (lf 7305586267904576503816) (lf 3227927) (lf 3227927))) (node (node (lf 85232590957989897410068490) (lf 1116994971498381370) (lf 1071957877390688312) (lf 85232590957989897410068490)) (node (lf 1414164371814629402) (lf 4832264232) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6913024067) (lf 1035933474257289280) (lf 6913024067) (lf 6913024067)) (node (lf 3244351) (lf 8781623031379431981064) (lf 3244351) (lf 3244351)))) (node (node (node (lf 4630683653) (lf 3424633) (lf 738675011216424980) (lf 4630683653)) (node (lf 127005338427555) (lf 1117021358502264843) (lf 7969903268128231079992) (lf 127005338427555)) (node (lf 117111747289283) (lf 1035922479140896812) (lf 117111747289283) (lf 117111747289283)) (node (lf 1957999) (lf 1103464381204840456) (lf 1957999) (lf 1957999))) (node (node (lf 647185) (lf 954848892238331932) (lf 7969714098252183502870) (lf 647185)) (node (lf 7449600047) (lf 1116994970222805016) (lf 7449600047) (lf 7449600047)) (node (lf 121509793849485) (lf 1026937269984591924) (lf 121509793849485) (lf 121509793849485)) (node (lf 16711884985) (lf 1103492971728814136) (lf 16711884985) (lf 16711884985))) (node (node (lf 116558232961156) (lf 9060433972) (lf 6789149504627947126816) (lf 116558232961156)) (node (lf 135802505339063) (lf 819740899860201500) (lf 135802505339063) (lf 135802505339063)) (node (lf 48934106488855) (lf 8633941019886220738618) (lf 48934106488855) (lf 48934106488855)) (node (lf 3178785) (lf 7969714090555602108424) (lf 3178785) (lf 3178785))) (node (node (lf 88521223397525) (lf 1053947875249963072) (lf 7453250308979743342630) (lf 88521223397525)) (node (lf 34638576148511) (lf 1026920777309929512) (lf 34638576148511) (lf 34638576148511)) (node (lf 15369789637) (lf 1053954470104891464) (lf 15369789637) (lf 15369789637)) (node (lf 3342663) (lf 5682272791614206427148) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1122439) (lf 85763786211339) (lf 7674566191972782178324) (lf 1122439)) (node (lf 58827831877675) (lf 94560953106456) (lf 7969930296323065118788) (lf 58827831877675)) (node (lf 47834057990211) (lf 9150620983040286703660) (lf 47834057990211) (lf 47834057990211)) (node (lf 16040960209) (lf 1103492968776024076) (lf 16040960209) (lf 16040960209))) (node (node (lf 5435957261) (lf 100059182333963) (lf 7453313350578433622038) (lf 5435957261)) (node (lf 91880723694654925561987088) (lf 954875276826345496) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 5436465223) (lf 1117019159478976564) (lf 5436465223) (lf 5436465223)) (node (lf 3252619) (lf 5460866824533992112136) (lf 3252619) (lf 3252619))) (node (node (lf 18143619768341) (lf 918834388602028086) (lf 7305793446681575456800) (lf 18143619768341)) (node (lf 1515577) (lf 85767678918684) (lf 1515577) (lf 1515577)) (node (lf 66526426767385) (lf 1116994970223034426) (lf 66526426767385) (lf 66526426767385)) (node (lf 3244331) (lf 8781397851398063046664) (lf 3244331) (lf 3244331))) (node (node (lf 2080595991) (lf 128649974579211) (lf 7674737338654227218470) (lf 2080595991)) (node (lf 1581121) (lf 1053947873035026472) (lf 1581121) (lf 1581121)) (node (lf 16040911075) (lf 136347495645256) (lf 16040911075) (lf 16040911075)) (node (lf 3424597) (lf 7231844329804901122060) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 155659) (lf 3391845) (lf 7231952416195958210572) (lf 155659)) (node (lf 6644129827) (lf 6040502283) (lf 7453313364872084783152) (lf 6644129827)) (node (lf 1597507) (lf 125351037190184) (lf 1597507) (lf 1597507)) (node (lf 16644882660) (lf 9150639015030982262860) (lf 16644882660) (lf 16644882660))) (node (node (lf 9664798852) (lf 9060401176) (lf 7674674278363839266836) (lf 9664798852)) (node (lf 164929965760554) (lf 102258474123288) (lf 164929965760554) (lf 164929965760554)) (node (lf 48933703852041) (lf 1053944574500094004) (lf 48933703852041) (lf 48933703852041)) (node (lf 2007219) (lf 1103489671583268896) (lf 2007219) (lf 2007219))) (node (node (lf 1812111379) (lf 819749699509993516) (lf 7453205266386399789082) (lf 1812111379)) (node (lf 12282388627) (lf 819740897712603164) (lf 12282388627) (lf 12282388627)) (node (lf 6107619411) (lf 1035927976699035702) (lf 6107619411) (lf 6107619411)) (node (lf 3162383) (lf 7674512142180183867400) (lf 3162383) (lf 3162383))) (node (node (lf 84628054252196339615170568) (lf 918836587625283642) (lf 972870989006962730) (lf 84628054252196339615170568)) (node (lf 66524279021593) (lf 8634112140179386712092) (lf 66524279021593) (lf 66524279021593)) (node (lf 1777873) (lf 8412634137495366893632) (lf 1777873) (lf 1777873)) (node (lf 3359031) (lf 7453367386077380771848) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335435) (lf 3309935) (lf 5903633724897170210836) (lf 1335435)) (node (lf 1026915284114751620) (lf 1035953265466703883) (lf 7969930285327948841008) (lf 1026915284114751620)) (node (lf 8338874188302428700867) (lf 819749695013699628) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1062978719843958954) (lf 1117018059967332438) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 95118293082253) (lf 774704907143184412) (lf 5903651740395191353366) (lf 95118293082253)) (node (lf 1062944631225090188) (lf 100061598367768) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535388921869) (lf 126450682888244) (lf 44535388921869) (lf 44535388921869)) (node (lf 7986798647) (lf 1103489671985922086) (lf 7986798647) (lf 7986798647))) (node (node (lf 1220629) (lf 102263909990452) (lf 7305793443383040573466) (lf 1220629)) (node (lf 34638307581975) (lf 954848888547082268) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311307530389) (lf 1026920777310224438) (lf 119311307530389) (lf 119311307530389)) (node (lf 3408153) (lf 5903651732698609958920) (lf 3408153) (lf 3408153))) (node (node (lf 837755303000948874) (lf 918839886428602432) (lf 909834887874822212) (lf 837755303000948874)) (node (lf 105015911211163) (lf 6040223784) (lf 105015911211163) (lf 105015911211163)) (node (lf 15772475619) (lf 1035933474257322048) (lf 15772475619) (lf 15772475619)) (node (lf 3408193) (lf 738671712144621580) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221568645) (lf 3539321) (lf 7305604288900155785236) (lf 13221568645)) (node (lf 1035927981061849222) (lf 85765396856856) (lf 7305793463174249873470) (lf 1035927981061849222)) (node (lf 1026937276964839618) (lf 9150503889449974857772) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1648378493627121710) (lf 1103489669972656136) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 647215) (lf 85771235835932) (lf 909817294749253654) (lf 647215)) (node (lf 16040468655) (lf 105558888153112) (lf 16040468655) (lf 16040468655)) (node (lf 114912724033677) (lf 6040502324) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941725) (lf 1103492972131467326) (lf 1941725) (lf 1941725))) (node (node (lf 47830433718291) (lf 125353654517812) (lf 7305676353091263610912) (lf 47830433718291)) (node (lf 105015642841255) (lf 7084387479601361141788) (lf 105015642841255) (lf 105015642841255)) (node (lf 12618104419557713788950) (lf 102260621770810) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3293473) (lf 828752500516913160) (lf 3293473) (lf 3293473))) (node (node (lf 88521223348365) (lf 112159514787912) (lf 7231952430489609371686) (lf 88521223348365)) (node (lf 11732412989545260630046) (lf 864793387331960872) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15369543845) (lf 1026937269984591944) (lf 15369543845) (lf 15369543845)) (node (lf 3162443) (lf 7674521151578461880332) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1122313) (lf 9328459800) (lf 828752501322219540) (lf 1122313)) (node (lf 90068884532267569981440010) (lf 105557411561496) (lf 8781560015069509140550) (lf 90068884532267569981440010)) (node (lf 98530627489893313900199942) (lf 100060390408244) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040730801) (lf 1103486372243030036) (lf 16040730801) (lf 16040730801))) (node (node (lf 3288604689) (lf 105557411561483) (lf 7969849206241004863510) (lf 3288604689)) (node (lf 106114751783085) (lf 116554273030168) (lf 106114751783085) (lf 106114751783085)) (node (lf 7449731143) (lf 8633913996089433210934) (lf 7449731143) (lf 7449731143)) (node (lf 3350935) (lf 7305541231908302716936) (lf 3350935) (lf 3350935))) (node (node (lf 18143619768329) (lf 100064618528822) (lf 7453376406470775062560) (lf 18143619768329)) (node (lf 66524279136309) (lf 1053928081825792028) (lf 66524279136309) (lf 66524279136309)) (node (lf 16644776148) (lf 8486529196882861523002) (lf 16644776148) (lf 16644776148)) (node (lf 3375405) (lf 7453250292487068925960) (lf 3375405) (lf 3375405))) (node (node (lf 35736342749213) (lf 136348770959432) (lf 8781559997477323096102) (lf 35736342749213)) (node (lf 35738356162593) (lf 5771952168) (lf 35738356162593) (lf 35738356162593)) (node (lf 16040911047) (lf 1053968763756265544) (lf 16040911047) (lf 16040911047)) (node (lf 3359063) (lf 7969714092754625363980) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 548883) (lf 3539301) (lf 7453340366678639755276) (lf 548883)) (node (lf 15235063971) (lf 126453166162006) (lf 7453340386469849055280) (lf 15235063971)) (node (lf 5570617411) (lf 1117019159478976552) (lf 5570617411) (lf 5570617411)) (node (lf 1630363545429098538) (lf 1117009263874195540) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 352267) (lf 9328869400) (lf 7969849205141493235732) (lf 352267)) (node (lf 164929965760524) (lf 116553870114840) (lf 164929965760524) (lf 164929965760524)) (node (lf 1663051) (lf 954868679756480564) (lf 1663051) (lf 1663051)) (node (lf 1859795) (lf 134701315817510) (lf 1859795) (lf 1859795))) (node (node (lf 3422740499) (lf 94567060275244) (lf 828752501724872730) (lf 3422740499)) (node (lf 31339638579221) (lf 954848888546983964) (lf 31339638579221) (lf 31339638579221)) (node (lf 14295916739) (lf 8633995060882726027318) (lf 14295916739) (lf 14295916739)) (node (lf 3293455) (lf 5903633718300100444168) (lf 3293455) (lf 3293455))) (node (node (lf 32437673631771) (lf 102263641784378) (lf 909823892758544432) (lf 32437673631771)) (node (lf 136352328261814) (lf 819749693805658152) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832836769) (lf 954868679890862144) (lf 14832836769) (lf 14832836769)) (node (lf 3359035) (lf 7453376393276635529224) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597603) (lf 3391859) (lf 6493929535256949604372) (lf 1597603)) (node (lf 30239724216359) (lf 1117018059967332363) (lf 7453367412465659838520) (lf 30239724216359)) (node (lf 46734412128323) (lf 864785691287486508) (lf 46734412128323) (lf 46734412128323)) (node (lf 15906726093) (lf 1035953265466703962) (lf 15906726093) (lf 15906726093))) (node (node (lf 112711552966797) (lf 819740903416971292) (lf 7453178242589612261398) (lf 112711552966797)) (node (lf 3288719399) (lf 1116992771199516696) (lf 3288719399) (lf 3288719399)) (node (lf 1495237412451287052) (lf 112155958018100) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16712130743) (lf 1103489672254357546) (lf 16712130743) (lf 16712130743))) (node (node (lf 46732801187861) (lf 9060286516) (lf 7969885237237047148570) (lf 46732801187861)) (node (lf 93696104730989123407855654) (lf 1035913683047710748) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311307415701) (lf 9150611981338590085174) (lf 119311307415701) (lf 119311307415701)) (node (lf 3195163) (lf 7969687068957837836296) (lf 3195163) (lf 3195163))) (node (node (lf 18143888236557) (lf 105559156588555) (lf 936857585150722118) (lf 18143888236557)) (node (lf 104466155389082) (lf 136347495333928) (lf 104466155389082) (lf 104466155389082)) (node (lf 15772442787) (lf 9150611986836148224064) (lf 15772442787) (lf 15772442787)) (node (lf 3195205) (lf 6789068428839538032652) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074183301) (lf 3383707) (lf 738678309751357460) (lf 11074183301)) (node (lf 26940786663433) (lf 918820090991050776) (lf 7969885257028256448574) (lf 26940786663433)) (node (lf 8412670172895966150788) (lf 94564040491052) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1958123) (lf 1103500665089097736) (lf 1958123) (lf 1958123))) (node (node (lf 1433745) (lf 1116978477548142603) (lf 7453232285785140805654) (lf 1433745)) (node (lf 12819226791) (lf 1116998268757737496) (lf 12819226791) (lf 12819226791)) (node (lf 130305886822541) (lf 136347495612468) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023615) (lf 1103500669115629636) (lf 2023615) (lf 2023615))) (node (node (lf 47832447049751) (lf 136348502523956) (lf 7969786161343779700768) (lf 47832447049751)) (node (lf 135802505322647) (lf 7527136358968959959068) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426882133) (lf 1116994970222919738) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260711) (lf 936838891574001672) (lf 3260711) (lf 3260711))) (node (node (lf 720662262378037388) (lf 9060401224) (lf 7969822193439333613606) (lf 720662262378037388)) (node (lf 106115691372719) (lf 102260621656104) (lf 106115691372719) (lf 106115691372719)) (node (lf 61029808365639) (lf 6040502344) (lf 61029808365639) (lf 61029808365639)) (node (lf 3457357) (lf 6272586616372495335436) (lf 3457357) (lf 3457357)))) (node (node (node (lf 40133852274697) (lf 9328558104) (lf 6789149498030877360148) (lf 40133852274697)) (node (lf 129205167038635) (lf 6040125464) (lf 8781587038866296668234) (lf 129205167038635)) (node (lf 126457193447558) (lf 100061598367796) (lf 126457193447558) (lf 126457193447558)) (node (lf 1712305) (lf 1103496267847827476) (lf 1712305) (lf 1712305))) (node (node (lf 10805715085) (lf 9060401192) (lf 7453376400973216923670) (lf 10805715085)) (node (lf 12953460909) (lf 1117009263874179096) (lf 12953460909) (lf 12953460909)) (node (lf 12396576851988690042896) (lf 7822284278442500816950) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3178761) (lf 8781280757807751200776) (lf 3178761) (lf 3178761))) (node (node (lf 48929945346057) (lf 100064886997046) (lf 7969903254934091546656) (lf 48929945346057)) (node (lf 31339772715033) (lf 954848888949997596) (lf 31339772715033) (lf 31339772715033)) (node (lf 190221619118106) (lf 9150639005135377612858) (lf 190221619118106) (lf 190221619118106)) (node (lf 3522861) (lf 7969786148149640167432) (lf 3522861) (lf 3522861))) (node (node (lf 10625612834976808796176) (lf 1053954470104891403) (lf 7231952432688632627242) (lf 10625612834976808796176)) (node (lf 4362543153) (lf 112155958018088) (lf 4362543153) (lf 4362543153)) (node (lf 131407143526599) (lf 954875277229064268) (lf 131407143526599) (lf 131407143526599)) (node (lf 3490135) (lf 882795696313892876) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1138821) (lf 3359083) (lf 7453376395475658784780) (lf 1138821)) (node (lf 12013887651) (lf 125351037190155) (lf 7674728336952530599984) (lf 12013887651)) (node (lf 13624713411) (lf 94562832252972) (lf 13624713411) (lf 13624713411)) (node (lf 131407546245291) (lf 9150611997831264501844) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1400971) (lf 126453166161944) (lf 7969876226739257507860) (lf 1400971)) (node (lf 130303739125925) (lf 126450682724376) (lf 130303739125925) (lf 130303739125925)) (node (lf 99740291233317385788735498) (lf 1035933474257109044) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2040053) (lf 134702926430270) (lf 2040053) (lf 2040053))) (node (node (lf 12013707411) (lf 94567328858156) (lf 7453232287984164061210) (lf 12013707411)) (node (lf 169328347856916) (lf 774704901304713244) (lf 169328347856916) (lf 169328347856916)) (node (lf 48933972369429) (lf 8412670160794827784246) (lf 48933972369429) (lf 48933972369429)) (node (lf 3227925) (lf 6493929528659879837704) (lf 3227925) (lf 3227925))) (node (node (lf 50031738740763) (lf 1035930178205564986) (lf 891813892295540792) (lf 50031738740763)) (node (lf 1531963) (lf 94564040146984) (lf 1531963) (lf 1531963)) (node (lf 1859683) (lf 8634031095177303195712) (lf 1859683) (lf 1859683)) (node (lf 3506491) (lf 7674755336560062316552) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1409359877) (lf 3539315) (lf 7305586274501646270484) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 1117019159478976523) (lf 7674737348549831868472) (lf 88859811084653856798556166)) (node (lf 55531042086981) (lf 954857684640268332) (lf 55531042086981) (lf 55531042086981)) (node (lf 1941677) (lf 1117021358502264922) (lf 1941677) (lf 1941677))) (node (node (lf 7527046286980976582794) (lf 85770967253020) (lf 6493974572352735019030) (lf 7527046286980976582794)) (node (lf 4228243499) (lf 102260353220632) (lf 4228243499) (lf 4228243499)) (node (lf 114912724082829) (lf 1053954470104891444) (lf 114912724082829) (lf 114912724082829)) (node (lf 2039929) (lf 1103492971191943216) (lf 2039929) (lf 2039929))) (node (node (lf 117108525670533) (lf 116557561364532) (lf 828752502127525920) (lf 117108525670533)) (node (lf 101717107957927) (lf 7084369465202851627036) (lf 101717107957927) (lf 101717107957927)) (node (lf 9002984002601856041108) (lf 864793387868880954) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3375389) (lf 7231844327605877866504) (lf 3375389) (lf 3375389))) (node (node (lf 1279039888305635348) (lf 1026926277485690944) (lf 972888581193007178) (lf 1279039888305635348)) (node (lf 35738356244535) (lf 918834384642424872) (lf 35738356244535) (lf 35738356244535)) (node (lf 23891583074) (lf 112155958018120) (lf 23891583074) (lf 23891583074)) (node (lf 3211591) (lf 7453151215494289850380) (lf 3211591) (lf 3211591)))) (node (node (node (lf 73735) (lf 9060401163) (lf 7010483405318030360596) (lf 73735)) (node (lf 1333096278779019272) (lf 1026906483658555416) (lf 7674737355146901635140) (lf 1333096278779019272)) (node (lf 56629748359235) (lf 1026915279752085548) (lf 56629748359235) (lf 56629748359235)) (node (lf 16040943847) (lf 1103475376589717516) (lf 16040943847) (lf 16040943847))) (node (node (lf 1187857) (lf 9060122664) (lf 7305703369191469744150) (lf 1187857)) (node (lf 26941189365801) (lf 6040387608) (lf 26941189365801) (lf 26941189365801)) (node (lf 8707854109071898132620) (lf 136347495645236) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 3162371) (lf 1103500669249847366) (lf 3162371) (lf 3162371))) (node (node (lf 84023517546408279781031942) (lf 864791193073483830) (lf 7969822190140798730272) (lf 84023517546408279781031942)) (node (lf 9076653869361651925142) (lf 8412580074508629049372) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426882073) (lf 954865381355978810) (lf 66526426882073) (lf 66526426882073)) (node (lf 3457321) (lf 7305658325498614562824) (lf 3457321) (lf 3457321))) (node (node (lf 990879889489035404) (lf 125353386082376) (lf 7453367402570055188518) (lf 990879889489035404)) (node (lf 12819325111) (lf 954868679756480552) (lf 12819325111) (lf 12819325111)) (node (lf 65427854647335) (lf 136347495612488) (lf 65427854647335) (lf 65427854647335)) (node (lf 3244369) (lf 7453178237092054122508) (lf 3244369) (lf 3244369)))) (node (node (node (lf 79791760533807327459983364) (lf 102263909990424) (lf 7674593213570546450452) (lf 79791760533807327459983364)) (node (lf 6862972516324592599178) (lf 136347495235608) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 48933166964805) (lf 1116992771199516724) (lf 48933166964805) (lf 48933166964805)) (node (lf 974899) (lf 1103489670912180246) (lf 974899) (lf 974899))) (node (node (lf 11879456905) (lf 125353654517800) (lf 7969903249436533407766) (lf 11879456905)) (node (lf 1466419) (lf 136347495612440) (lf 1466419) (lf 1466419)) (node (lf 1712333) (lf 8486367065097252634678) (lf 1712333) (lf 1712333)) (node (lf 3293449) (lf 738671711876186120) (lf 3293449) (lf 3293449))) (node (node (lf 31337759285257) (lf 1053942377423388726) (lf 828753601907589158) (lf 31337759285257)) (node (lf 35737953542169) (lf 9150539909450900865052) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810637) (lf 105559156654144) (lf 1810637) (lf 1810637)) (node (lf 3260721) (lf 7453313342881852227592) (lf 3260721) (lf 3260721))) (node (node (lf 10805813393) (lf 1117004865827602443) (lf 7453340383171314171946) (lf 10805813393)) (node (lf 106115691389089) (lf 116554273030184) (lf 106115691389089) (lf 106115691389089)) (node (lf 135805726941351) (lf 1026932871938097228) (lf 135805726941351) (lf 135805726941351)) (node (lf 3391835) (lf 1071946880663797772) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 286725) (lf 3318163) (lf 6789167508031340363788) (lf 286725)) (node (lf 2886000675) (lf 1053958868151468043) (lf 7969903260431649685546) (lf 2886000675)) (node (lf 106115624206496) (lf 125351037157416) (lf 106115624206496) (lf 106115624206496)) (node (lf 16711999717) (lf 1117004865827717196) (lf 16711999717) (lf 16711999717))) (node (node (lf 79174032212100) (lf 116557292929048) (lf 7231952420594004721684) (lf 79174032212100)) (node (lf 1417261) (lf 94564040146968) (lf 1417261) (lf 1417261)) (node (lf 48933703852101) (lf 102260353220660) (lf 48933703852101) (lf 48933703852101)) (node (lf 2023669) (lf 1103492969715548186) (lf 2023669) (lf 2023669))) (node (node (lf 7674638256168252833928) (lf 136347495235595) (lf 6789122479731647971354) (lf 7674638256168252833928)) (node (lf 3959873587) (lf 1117019159478976536) (lf 3959873587) (lf 3959873587)) (node (lf 6107603027) (lf 100061330079798) (lf 6107603027) (lf 6107603027)) (node (lf 3260685) (lf 7231790284410349322248) (lf 3260685) (lf 3260685))) (node (node (lf 48932092846089) (lf 864793392365174842) (lf 828755800930844714) (lf 48932092846089)) (node (lf 35737953443865) (lf 1026906483659063324) (lf 35737953443865) (lf 35737953443865)) (node (lf 1810649) (lf 7822338327135587500096) (lf 1810649) (lf 1810649)) (node (lf 3473717) (lf 7453340364479616499720) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1335431) (lf 3539307) (lf 8781559983183671934988) (lf 1335431)) (node (lf 125355869642914) (lf 136348502523994) (lf 7674755358550294872112) (lf 125355869642914)) (node (lf 15235342531) (lf 1026915279751774252) (lf 15235342531) (lf 15235342531)) (node (lf 1071986469458690250) (lf 128649974726742) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 81000833945388945089052676) (lf 136348770959384) (lf 8781559987581718446100) (lf 81000833945388945089052676)) (node (lf 792728653582860428) (lf 918834384642424856) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 128656485138570) (lf 5771952180) (lf 128656485138570) (lf 128656485138570)) (node (lf 8121147479) (lf 134704671260760) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013756563) (lf 1116987274916986924) (lf 7231952423892539605018) (lf 12013756563)) (node (lf 31339772698647) (lf 864776894657495068) (lf 31339772698647) (lf 31339772698647)) (node (lf 1531270608053633044) (lf 1026920777310191670) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3277079) (lf 7453160220494521352200) (lf 3277079) (lf 3277079))) (node (node (lf 102814874558611) (lf 105562176553024) (lf 891817190830424126) (lf 102814874558611)) (node (lf 1414162721943142426) (lf 112155286732840) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15772459235) (lf 1053947873035206720) (lf 15772459235) (lf 15772459235)) (node (lf 3277119) (lf 5534689831825006821388) (lf 3277119) (lf 3277119)))) (node (node (node (lf 9463472261) (lf 3449251) (lf 6125012668180596998164) (lf 9463472261)) (node (lf 127005875298467) (lf 1117021359777448042) (lf 8781560007372927746104) (lf 127005875298467)) (node (lf 125908377182403) (lf 1053936877918814252) (lf 125908377182403) (lf 125908377182403)) (node (lf 61030076833871) (lf 1103469878763061256) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 253963) (lf 85767678558219) (lf 747687708163620886) (lf 253963)) (node (lf 11879702699) (lf 105557948629016) (lf 11879702699) (lf 11879702699)) (node (lf 130305886871693) (lf 1035944469373550644) (lf 130305886871693) (lf 130305886871693)) (node (lf 1121531563521802424) (lf 1103496270263746616) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 954848892909928580) (lf 6040223755) (lf 7305658338692754096160) (lf 954848892909928580)) (node (lf 101717107859607) (lf 8412535038512355262492) (lf 101717107859607) (lf 101717107859607)) (node (lf 47834326425623) (lf 918836583665827898) (lf 47834326425623) (lf 47834326425623)) (node (lf 3211553) (lf 747687707224096776) (lf 3211553) (lf 3211553))) (node (node (lf 88521223397517) (lf 1116998269764829248) (lf 6789194543922755797030) (lf 88521223397517)) (node (lf 96111964126363120197550110) (lf 1035927976698888232) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15369789605) (lf 1117004865827602504) (lf 15369789605) (lf 15369789605)) (node (lf 3408201) (lf 6789077436038792790028) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1237127) (lf 85771235328024) (lf 7969714097152671875092) (lf 1237127)) (node (lf 90067113590792198824411146) (lf 3489988632) (lf 8781587035567761784900) (lf 90067113590792198824411146)) (node (lf 56630151012419) (lf 9150638997438796218412) (lf 56630151012419) (lf 56630151012419)) (node (lf 16040960177) (lf 1103496267310956556) (lf 16040960177) (lf 16040960177))) (node (node (lf 2214731785) (lf 100064886702120) (lf 7674674279463350894614) (lf 2214731785)) (node (lf 11215841098488869093392) (lf 1035940071326973976) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 7449747535) (lf 1117021358502264884) (lf 7449747535) (lf 7449747535)) (node (lf 3285391) (lf 5682227753418909384712) (lf 3285391) (lf 3285391))) (node (node (lf 13745439023113) (lf 918834388870463542) (lf 7453367399271520305184) (lf 13745439023113)) (node (lf 35737953558581) (lf 85767947354140) (lf 35737953558581) (lf 35737953558581)) (node (lf 12691900403601495457864) (lf 1026922976333479994) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3260715) (lf 6789167505832317108232) (lf 3260715) (lf 3260715))) (node (node (lf 4228112411) (lf 128652189450312) (lf 7969885243834116915238) (lf 4228112411)) (node (lf 35738356228145) (lf 1116998268757737512) (lf 35738356228145) (lf 35738356228145)) (node (lf 15504007367) (lf 1035953265466703944) (lf 15504007367) (lf 15504007367)) (node (lf 3473749) (lf 7305631306099873546252) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 286731) (lf 3424613) (lf 7305739392490930634764) (lf 286731)) (node (lf 11208532131) (lf 9328869462) (lf 7674674293757002055728) (lf 11208532131)) (node (lf 4765294659) (lf 126450683035688) (lf 4765294659) (lf 4765294659)) (node (lf 1925227) (lf 116554273046612) (lf 1925227) (lf 1925227))) (node (node (lf 1138699) (lf 5771558923) (lf 7969822183543728963604) (lf 1138699)) (node (lf 1351106279510458380) (lf 105557411659800) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 12101460473106039095364) (lf 1116994970222805044) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 2023651) (lf 1103490771094913056) (lf 2023651) (lf 2023651))) (node (node (lf 3422724115) (lf 837764098019508268) (lf 7674566195271317061658) (lf 3422724115)) (node (lf 12550824099) (lf 837755296490520604) (lf 12550824099) (lf 12550824099)) (node (lf 5839151171) (lf 1053942375476953142) (lf 5839151171) (lf 5839151171)) (node (lf 3211535) (lf 7969660047360073564168) (lf 3211535) (lf 3211535))) (node (node (lf 84628054252200188107210760) (lf 918836587893719098) (lf 828759099465728048) (lf 84628054252200188107210760)) (node (lf 136902151184567) (lf 9150620974244193681436) (lf 136902151184567) (lf 136902151184567)) (node (lf 1777825) (lf 8486421113790339317824) (lf 1777825) (lf 1777825)) (node (lf 3408183) (lf 7674728314962298044424) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597579) (lf 3342703) (lf 738672812193136660) (lf 1597579)) (node (lf 125355869642884) (lf 1053967664244621323) (lf 7453340390867895566392) (lf 125355869642884)) (node (lf 1613893) (lf 7822239236948668891180) (lf 1613893) (lf 1613893)) (node (lf 1071985919098699946) (lf 1053968763756265558) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 112710479126669) (lf 85765396856843) (lf 738675011350642710) (lf 112710479126669)) (node (lf 1062946280693858444) (lf 1026920777309929496) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 42336231399437) (lf 128649974579252) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986667575) (lf 1103490771497566246) (lf 7986667575) (lf 7986667575))) (node (node (lf 29139004497941) (lf 105562176487476) (lf 7453367395972985421850) (lf 29139004497941)) (node (lf 65425170161703) (lf 85767678754844) (lf 65425170161703) (lf 65425170161703)) (node (lf 121510330785941) (lf 1053942375477100598) (lf 121510330785941) (lf 121510330785941)) (node (lf 3490073) (lf 6789095448238279049224) (lf 3490073) (lf 3490073))) (node (node (lf 102264984453258) (lf 954868683179196480) (lf 936856485639094340) (lf 102264984453258)) (node (lf 102816351084699) (lf 125351036878888) (lf 102816351084699) (lf 102816351084699)) (node (lf 15504007363) (lf 1053947873035239488) (lf 15504007363) (lf 15504007363)) (node (lf 3440961) (lf 6124985642184786214924) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10000375941) (lf 3187075) (lf 7453178241490100633620) (lf 10000375941)) (node (lf 1035927981531652230) (lf 819740897712504856) (lf 7453367415764194721854) (lf 1035927981531652230)) (node (lf 954875284410613892) (lf 954857684774584364) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1648378493358686254) (lf 1103490769484300296) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 81605370723245044590002182) (lf 1026906483658555403) (lf 972867689532555286) (lf 81605370723245044590002182)) (node (lf 11745452199) (lf 105559156588568) (lf 11745452199) (lf 11745452199)) (node (lf 121510062301325) (lf 125351037157428) (lf 121510062301325) (lf 121510062301325)) (node (lf 16376496348) (lf 1103490773510832196) (lf 16376496348) (lf 16376496348))) (node (node (lf 30238650343447) (lf 128651921014836) (lf 7453250305681208459296) (lf 30238650343447)) (node (lf 105015642841239) (lf 837755297430192156) (lf 105015642841239) (lf 105015642841239)) (node (lf 103367511405016791359471638) (lf 1026922976333332538) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3162407) (lf 882795696045457416) (lf 3162407) (lf 3162407))) (node (node (lf 121506840682645) (lf 116553870278663) (lf 7305739406784581795878) (lf 121506840682645)) (node (lf 106115691405495) (lf 102259413696552) (lf 106115691405495) (lf 106115691405495)) (node (lf 130307497435301) (lf 1035944469373550664) (lf 130307497435301) (lf 130307497435301)) (node (lf 3195211) (lf 7969669056758351577100) (lf 3195211) (lf 3195211)))) (node (node (node (lf 22541666164741) (lf 94560952975371) (lf 891802896105521172) (lf 22541666164741)) (node (lf 102816082665643) (lf 112155286634520) (lf 7969930297422576746566) (lf 102816082665643)) (node (lf 98531217785703672605851654) (lf 918834384642424884) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941713) (lf 1103489670777962516) (lf 1941713) (lf 1941713))) (node (node (lf 5436088337) (lf 9060286504) (lf 7305793441184017317910) (lf 5436088337)) (node (lf 11879702701) (lf 1026937269984591896) (lf 11879702701) (lf 11879702701)) (node (lf 1712209) (lf 9150422830154240180278) (lf 1712209) (lf 1712209)) (node (lf 3514795) (lf 7453115184498247565320) (lf 3514795) (lf 3514795))) (node (node (lf 31338296188951) (lf 100064886964278) (lf 7674737335355692335136) (lf 31338296188951)) (node (lf 35737953558569) (lf 1116978477548503068) (lf 35737953558569) (lf 35737953558569)) (node (lf 50033349713947) (lf 8634103149472806371386) (lf 50033349713947) (lf 50033349713947)) (node (lf 3440941) (lf 7231916385199915925512) (lf 3440941) (lf 3440941))) (node (node (lf 35736342732825) (lf 112159246434380) (lf 7969930279830390702118) (lf 35736342732825)) (node (lf 4362592305) (lf 6040387624) (lf 4362592305) (lf 4362592305)) (node (lf 16040911015) (lf 1117019159478976584) (lf 16040911015) (lf 16040911015)) (node (lf 3408215) (lf 747687707492532236) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 548899) (lf 3359079) (lf 7305793435686459179020) (lf 548899)) (node (lf 11476983971) (lf 136348502523990) (lf 7969849220534656024624) (lf 11476983971)) (node (lf 6644359235) (lf 1117021358502264872) (lf 6644359235) (lf 6644359235)) (node (lf 1630363545428901930) (lf 1026937269984641108) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 614411) (lf 125353386082328) (lf 7305793440084505690132) (lf 614411)) (node (lf 97318390292645) (lf 5771788312) (lf 97318390292645) (lf 97318390292645)) (node (lf 58829979623499) (lf 105558888153140) (lf 58829979623499) (lf 58829979623499)) (node (lf 1859763) (lf 134701584252970) (lf 1859763) (lf 1859763))) (node (node (lf 5570224147) (lf 918828887084204043) (lf 909817295017689114) (lf 5570224147)) (node (lf 169328549208114) (lf 85767678656540) (lf 169328549208114) (lf 169328549208114)) (node (lf 14295916691) (lf 9150503894947532996662) (lf 14295916691) (lf 14295916691)) (node (lf 3326223) (lf 738672811387830280) (lf 3326223) (lf 3326223))) (node (node (lf 32437539397651) (lf 102263910219834) (lf 972874287541846064) (lf 32437539397651)) (node (lf 16644513974) (lf 94562832187432) (lf 16644513974) (lf 16644513974)) (node (lf 14832771233) (lf 954868680159297600) (lf 14832771233) (lf 14832771233)) (node (lf 3391803) (lf 7674737322161552801800) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7158066364012550996100) (lf 3424627) (lf 6789077440436839301140) (lf 7158066364012550996100)) (node (lf 56628540153895) (lf 1117018061242564708) (lf 7674728341350577111096) (lf 56628540153895)) (node (lf 46734412161093) (lf 864785692495446060) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906726061) (lf 1117018059967332442) (lf 15906726061) (lf 15906726061))) (node (node (lf 6346382602072256233604) (lf 837755296490422283) (lf 7969687076654419230742) (lf 6346382602072256233604)) (node (lf 4228259887) (lf 864793387331960856) (lf 4228259887) (lf 4228259887)) (node (lf 1495239061920055308) (lf 112156226453556) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2023655) (lf 1103492970789290026) (lf 2023655) (lf 2023655))) (node (node (lf 83417800140907063963435012) (lf 9328721972) (lf 7674755346455666966554) (lf 83417800140907063963435012)) (node (lf 93696104730989123407855638) (lf 1053928081825628188) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510330671253) (lf 8634112154473037873206) (lf 121510330671253) (lf 121510330671253)) (node (lf 3244315) (lf 738678308946051080) (lf 3244315) (lf 3244315))) (node (node (lf 15944730714125) (lf 105562445135936) (lf 972886382169751622) (lf 15944730714125)) (node (lf 102816283967642) (lf 837769590141796392) (lf 102816283967642) (lf 102816283967642)) (node (lf 8634112179769926238370) (lf 9150620994035402981440) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3227973) (lf 7010429357724455305228) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221666949) (lf 9059893259) (lf 6125039689778361270292) (lf 13221666949)) (node (lf 31338833174537) (lf 954848888546885656) (lf 7674755366246876266558) (lf 31338833174537)) (node (lf 1026937276964839556) (lf 1026915279752052780) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16040943791) (lf 1103463281961631756) (lf 16040943791) (lf 16040943791))) (node (node (lf 1433739) (lf 1116978478823964700) (lf 7969741119849947774998) (lf 1433739)) (node (lf 16040452263) (lf 112155286896664) (lf 16040452263) (lf 16040452263)) (node (lf 8707854109071898132676) (lf 125351037190196) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1958079) (lf 1103512763743715396) (lf 1958079) (lf 1958079))) (node (node (lf 84022336846697872777953286) (lf 136347495333899) (lf 7305739403486046912544) (lf 84022336846697872777953286)) (node (lf 135801968320663) (lf 7822284264148849655836) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106603545) (lf 8412634134196832010298) (lf 48934106603545) (lf 48934106603545)) (node (lf 3309863) (lf 972867688593031176) (lf 3309863) (lf 3309863))) (node (node (lf 990879889489084564) (lf 9328836680) (lf 8781478932684030279718) (lf 990879889489084564)) (node (lf 12953575607) (lf 1053944574500093992) (lf 12953575607) (lf 12953575607)) (node (lf 61029808365607) (lf 125351037157448) (lf 61029808365607) (lf 61029808365607)) (node (lf 3490125) (lf 6789095450437302304780) (lf 3490125) (lf 3490125)))) (node (node (node (lf 40134926016521) (lf 100064618266648) (lf 7231871355800711905300) (lf 40134926016521)) (node (lf 102816082649251) (lf 125351036780568) (lf 102816082649251) (lf 102816082649251)) (node (lf 15436669062) (lf 1026920777309929524) (lf 15436669062) (lf 15436669062)) (node (lf 130857723101360) (lf 1103469879702585366) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 11879456909) (lf 9060433960) (lf 7674737329858134196246) (lf 11879456909)) (node (lf 11879686289) (lf 6040502296) (lf 11879686289) (lf 11879686289)) (node (lf 12396576851988690042896) (lf 864791189785149494) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3211529) (lf 5534689829625983565832) (lf 3211529) (lf 3211529))) (node (node (lf 18143619751945) (lf 1026920777309929483) (lf 8781559994178788212768) (lf 18143619751945)) (node (lf 66524279136297) (lf 8412670146501176623132) (lf 66524279136297) (lf 66524279136297)) (node (lf 1558295504352788506) (lf 918839882200711232) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178801) (lf 7010591485112017682440) (lf 3178801) (lf 3178801))) (node (node (lf 10625612834976808763408) (lf 1053954472319729740) (lf 7453313361573549899818) (lf 10625612834976808763408)) (node (lf 4362477601) (lf 1035940071326973992) (lf 4362477601) (lf 4362477601)) (node (lf 131407143526567) (lf 8412670172889455689804) (lf 131407143526567) (lf 131407143526567)) (node (lf 3178841) (lf 891802895568650252) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1204357) (lf 3391851) (lf 7674737324360576057356) (lf 1204357)) (node (lf 15235113123) (lf 125353654517850) (lf 7969876242132420296752) (lf 15235113123)) (node (lf 14161584323) (lf 918828887084269612) (lf 14161584323) (lf 14161584323)) (node (lf 131407411962059) (lf 9150621005030519259220) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1663115) (lf 128652189450264) (lf 7674737328758622568468) (lf 1663115)) (node (lf 97318390243469) (lf 128649974415384) (lf 97318390243469) (lf 97318390243469)) (node (lf 129206375243971) (lf 1053947873035026484) (lf 129206375243971) (lf 129206375243971)) (node (lf 2007269) (lf 134703329083460) (lf 2007269) (lf 2007269))) (node (node (lf 14161191059) (lf 1035922479140667403) (lf 7969741122048971030554) (lf 14161191059)) (node (lf 169328549208084) (lf 774704902646890524) (lf 169328549208084) (lf 169328549208084)) (node (lf 48933972254741) (lf 8486457137089800208438) (lf 48933972254741) (lf 48933972254741)) (node (lf 3326229) (lf 6789077433839769534472) (lf 3326229) (lf 3326229))) (node (node (lf 85231410240267290920763402) (lf 1053944576715079738) (lf 909828290805055544) (lf 85231410240267290920763402)) (node (lf 34638576050203) (lf 1035922479140667432) (lf 34638576050203) (lf 34638576050203)) (node (lf 6913040483) (lf 9150539929242110165056) (lf 6913040483) (lf 6913040483)) (node (lf 3522875) (lf 7969903241739952013320) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630585349) (lf 3252619) (lf 7453160227091591118868) (lf 4630585349)) (node (lf 88859811120685952419553286) (lf 1117019160754192486) (lf 7969885253729721565240) (lf 88859811120685952419553286)) (node (lf 97926090784102505085681668) (lf 94563771940908) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906676941) (lf 9150621013826612281444) (lf 15906676941) (lf 15906676941))) (node (node (lf 7527046286980775231620) (lf 85771235688476) (lf 6789122477532624715798) (lf 7527046286980775231620)) (node (lf 7449468971) (lf 1026922976333217816) (lf 7449468971) (lf 7449468971)) (node (lf 121509793849541) (lf 1117004865827602484) (lf 121509793849541) (lf 121509793849541)) (node (lf 1693419988264353848) (lf 1103486374658949176) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 85771907383428) (lf 9060401204) (lf 891802896910827552) (lf 85771907383428)) (node (lf 101717107957911) (lf 819740898920677404) (lf 101717107957911) (lf 101717107957911)) (node (lf 9003002017000365523092) (lf 7822284280641524072506) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3440925) (lf 7305631303900850290696) (lf 3440925) (lf 3440925))) (node (node (lf 1279039888305635340) (lf 1035933476472012864) (lf 1071967772995338314) (lf 1279039888305635340)) (node (lf 35738356244511) (lf 954863182198259752) (lf 35738356244511) (lf 35738356244511)) (node (lf 195719848542276) (lf 112156226453576) (lf 195719848542276) (lf 195719848542276)) (node (lf 3227975) (lf 7674512144379207122956) (lf 3227975) (lf 3227975)))) (node (node (node (lf 188423) (lf 126452897726475) (lf 7231844334202947633172) (lf 188423)) (node (lf 1333096279248805896) (lf 1035913683047514136) (lf 7969885260326791331908) (lf 1333096279248805896)) (node (lf 47834058006599) (lf 1035922479141044268) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040943791) (lf 1103483073171226636) (lf 16040943791) (lf 16040943791))) (node (node (lf 1140957193) (lf 3489988619) (lf 7453277321781414592534) (lf 1140957193)) (node (lf 35737416605737) (lf 125351037042712) (lf 35737416605737) (lf 35737416605737)) (node (lf 8707854107422429315212) (lf 1053967664244621364) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 3187075) (lf 1103496271471706186) (lf 3187075) (lf 3187075))) (node (node (lf 100065692762246) (lf 864791188308672523) (lf 7305766425083811184672) (lf 100065692762246)) (node (lf 9076626847213796245654) (lf 8633941003393546321948) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426865737) (lf 8412670162993851039802) (lf 66526426865737) (lf 66526426865737)) (node (lf 3522857) (lf 7453232278088559411208) (lf 3522857) (lf 3522857))) (node (node (lf 2214846491) (lf 125353654517832) (lf 7674728331454972461094) (lf 2214846491)) (node (lf 12819325103) (lf 105558888153128) (lf 12819325103) (lf 12819325103)) (node (lf 13208400242012121219142) (lf 125351037190216) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3342673) (lf 7674539165976971395084) (lf 3342673) (lf 3342673)))) (node (node (node (lf 79791760605864921497911300) (lf 105562176487448) (lf 7969741118750436147220) (lf 79791760605864921497911300)) (node (lf 8633859947400709554314) (lf 94561490010136) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 40136939708425) (lf 864793387331960884) (lf 40136939708425) (lf 40136939708425)) (node (lf 811091) (lf 1103490770423824406) (lf 811091) (lf 811091))) (node (node (lf 14026940553) (lf 126453166161960) (lf 8781559988681230073878) (lf 14026940553)) (node (lf 3691421747) (lf 125351037190168) (lf 3691421747) (lf 3691421747)) (node (lf 14027432081) (lf 8633941017687197483062) (lf 14027432081) (lf 14027432081)) (node (lf 3326217) (lf 6124985639985762959368) (lf 3326217) (lf 3326217))) (node (node (lf 48929945329673) (lf 1053942377691824182) (lf 891803996690890790) (lf 48929945329673)) (node (lf 66524816023605) (lf 85767947468828) (lf 66524816023605) (lf 66524816023605)) (node (lf 1810589) (lf 1026926274868215872) (lf 1810589) (lf 1810589)) (node (lf 3309873) (lf 7674674271766769500168) (lf 3309873) (lf 3309873))) (node (node (lf 12953329821) (lf 1117004867103031372) (lf 7453367404769078444074) (lf 12953329821)) (node (lf 106115691323553) (lf 1026937269984591912) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407143297191) (lf 1035940071327055948) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440987) (lf 6789149493632830849036) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 548869) (lf 3514795) (lf 7453250294686092181516) (lf 548869)) (node (lf 3422871587) (lf 1117009263874179083) (lf 8781559999676346351658) (lf 3422871587)) (node (lf 869299194036617376) (lf 126450683002920) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 2040039) (lf 9150611993433217990732) (lf 2040039) (lf 2040039))) (node (node (lf 9195012228) (lf 116553869885451) (lf 7305739396888977145876) (lf 9195012228)) (node (lf 26941055131661) (lf 1116987273641295896) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535120437257) (lf 102260621656116) (lf 44535120437257) (lf 44535120437257)) (node (lf 2007267) (lf 134701181567008) (lf 2007267) (lf 2007267))) (node (node (lf 1204243) (lf 136348770959400) (lf 7231844337501482516506) (lf 1204243)) (node (lf 12550856883) (lf 1117021358502264856) (lf 12550856883) (lf 12550856883)) (node (lf 5704933443) (lf 100061598515254) (lf 5704933443) (lf 5704933443)) (node (lf 3293453) (lf 7305577260705321746440) (lf 3293453) (lf 3293453))) (node (node (lf 84626873552489231146975240) (lf 102263641669690) (lf 891806195714146346) (lf 84626873552489231146975240)) (node (lf 66524816023593) (lf 1116978477548650524) (lf 66524816023593) (lf 66524816023593)) (node (lf 1810641) (lf 918839882871832640) (lf 1810641) (lf 1810641)) (node (lf 3506485) (lf 7969849198544423469064) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1597575) (lf 3162479) (lf 7969930265536739541004) (lf 1597575)) (node (lf 1026915284114751620) (lf 136347495645195) (lf 7969903263730184568880) (lf 1026915284114751620)) (node (lf 14161633475) (lf 1053936877918650412) (lf 14161633475) (lf 14161633475)) (node (lf 1071986469458690218) (lf 136347495645270) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 81000834017446539126980612) (lf 85771235426332) (lf 7969930269934786052116) (lf 81000834017446539126980612)) (node (lf 1062946280693907620) (lf 954863182198259736) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1679437) (lf 6040387636) (lf 1679437) (lf 1679437)) (node (lf 8121147447) (lf 134706147655790) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161240211) (lf 100064618266676) (lf 7453313352777456877594) (lf 14161240211)) (node (lf 34638307680295) (lf 85766739230748) (lf 34638307680295) (lf 34638307680295)) (node (lf 1531272257522401300) (lf 1035927976699150390) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3293463) (lf 7674521149379438624776) (lf 3293463) (lf 3293463))) (node (node (lf 85772310036618) (lf 105562444988480) (lf 909831589339938878) (lf 85772310036618)) (node (lf 105015911276715) (lf 116553870114856) (lf 105015911276715) (lf 105015911276715)) (node (lf 15369789635) (lf 1116998268757917760) (lf 15369789635) (lf 15369789635)) (node (lf 3309887) (lf 5682263784414951669772) (lf 3309887) (lf 3309887)))) (node (node (node (lf 10000343173) (lf 3473785) (lf 6789095454835348815892) (lf 10000343173)) (node (lf 819750800901554310) (lf 85764591550488) (lf 7969930289725995352120) (lf 819750800901554310)) (node (lf 125908377247941) (lf 1116987273641525292) (lf 125908377247941) (lf 125908377247941)) (node (lf 61030076833839) (lf 134701181370376) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 385055) (lf 85771235803164) (lf 792723704437407766) (lf 385055)) (node (lf 11879702695) (lf 918839882200645656) (lf 11879702695) (lf 11879702695)) (node (lf 121510062301381) (lf 1053958868151468084) (lf 121510062301381) (lf 121510062301381)) (node (lf 2007277) (lf 1103500668310323256) (lf 2007277) (lf 2007277))) (node (node (lf 116558702747780) (lf 9328869428) (lf 7453232291282698944544) (lf 116558702747780)) (node (lf 135802102669479) (lf 8486322014807327686684) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426780905495) (lf 954865381221662778) (lf 65426780905495) (lf 65426780905495)) (node (lf 3244321) (lf 765702105733611528) (lf 3244321) (lf 3244321))) (node (node (lf 121506840682651) (lf 1116998268757737483) (lf 7453277330577507614758) (lf 121506840682651)) (node (lf 11732417495893935505438) (lf 1053942375476805672) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15906676933) (lf 116554004594760) (lf 15906676933) (lf 15906676933)) (node (lf 3457353) (lf 7231799293808627335180) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1368199) (lf 9060024344) (lf 747687708029403156) (lf 1368199)) (node (lf 90068884478223274941366282) (lf 100059182333976) (lf 7674755370644922777670) (lf 90068884478223274941366282)) (node (lf 56630687883331) (lf 837769590141796404) (lf 56630687883331) (lf 56630687883331)) (node (lf 1958097) (lf 134701181468692) (lf 1958097) (lf 1958097))) (node (node (lf 3288473609) (lf 102263909990440) (lf 7969822184643240591382) (lf 3288473609)) (node (lf 11215908654132681342992) (lf 1117004865827602456) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5302214727) (lf 837769591081353270) (lf 5302214727) (lf 5302214727)) (node (lf 3293443) (lf 5903588682303826657288) (lf 3293443) (lf 3293443))) (node (node (lf 31337759301653) (lf 954863182198259723) (lf 7674728328156437577760) (lf 31337759301653)) (node (lf 31339772813353) (lf 1026906483658915868) (lf 31339772813353) (lf 31339772813353)) (node (lf 12691760790363645214744) (lf 1035930175722438714) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3309867) (lf 7231889363602151653384) (lf 3309867) (lf 3309867))) (node (node (lf 4228112407) (lf 136348502523976) (lf 7674755353052736733222) (lf 4228112407)) (node (lf 35738356228129) (lf 112155286896680) (lf 35738356228129) (lf 35738356228129)) (node (lf 15504007335) (lf 1053967664244621384) (lf 15504007335) (lf 15504007335)) (node (lf 3490133) (lf 7453205258689818394636) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 548875) (lf 3457381) (lf 7453313345080875483148) (lf 548875)) (node (lf 11476967587) (lf 125351037157387) (lf 7969822198936891752496) (lf 11476967587)) (node (lf 5033730115) (lf 136347495645224) (lf 5033730115) (lf 5033730115)) (node (lf 61030076604459) (lf 1035944469373567060) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 106507) (lf 9328836632) (lf 7453340371076686266388) (lf 106507)) (node (lf 1351106279510458380) (lf 4832264216) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 12101460469257547055112) (lf 105557948629044) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 2023635) (lf 1103492970118201376) (lf 2023635) (lf 2023635))) (node (node (lf 5570207763) (lf 864785690750451723) (lf 7969714100451206758426) (lf 5570207763)) (node (lf 12550824083) (lf 85766739132444) (lf 12550824083) (lf 12550824083)) (node (lf 5839151123) (lf 1116992771199664182) (lf 5839151123) (lf 5839151123)) (node (lf 3244303) (lf 8781316786604770230280) (lf 3244303) (lf 3244303))) (node (node (lf 84628054252200188107194376) (lf 954865381221548043) (lf 882802294994272304) (lf 84628054252200188107194376)) (node (lf 12886417590) (lf 9150638988642703196188) (lf 12886417590) (lf 12886417590)) (node (lf 1712289) (lf 8633995066380284166208) (lf 1712289) (lf 1712289)) (node (lf 3424567) (lf 7969876220142187741192) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335443) (lf 3482023) (lf 6124994653782087483412) (lf 1335443)) (node (lf 1368103) (lf 1117018059967332359) (lf 7969849224932702535736) (lf 1368103)) (node (lf 42336097181763) (lf 8633895976193365557292) (lf 42336097181763) (lf 42336097181763)) (node (lf 1941739) (lf 1117019159478976598) (lf 1941739) (lf 1941739))) (node (node (lf 112711552868493) (lf 85771235524636) (lf 6125012669280108625942) (lf 112711552868493)) (node (lf 1433647) (lf 1035927976698888216) (lf 1433647) (lf 1433647)) (node (lf 44535388872717) (lf 136347495497780) (lf 44535388872717) (lf 44535388872717)) (node (lf 2040055) (lf 1103492970520854566) (lf 2040055) (lf 2040055))) (node (node (lf 46731190542357) (lf 105557411659787) (lf 7453376403172240179226) (lf 46731190542357)) (node (lf 65424633159703) (lf 85767947190300) (lf 65424633159703) (lf 65424633159703)) (node (lf 117112149942421) (lf 1116992771199811638) (lf 117112149942421) (lf 117112149942421)) (node (lf 3522841) (lf 7305604282303086018568) (lf 3522841) (lf 3522841))) (node (node (lf 1286173) (lf 954868679756480523) (lf 972885282658123844) (lf 1286173)) (node (lf 104466155454634) (lf 126450682724392) (lf 104466155454634) (lf 104466155454634)) (node (lf 15504007331) (lf 1116998268757950528) (lf 15504007331) (lf 15504007331)) (node (lf 3547567) (lf 6272559594774731063308) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074117765) (lf 3219847) (lf 7674539170375017906196) (lf 11074117765)) (node (lf 8486322024707295297670) (lf 864776894657298456) (lf 7453376422963449479230) (lf 8486322024707295297670)) (node (lf 1026932878448541828) (lf 954857685043019820) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13503516619794991923246) (lf 1103492968507588616) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1187979) (lf 1026906486276390940) (lf 6789149499130388987926) (lf 1187979)) (node (lf 12819226795) (lf 1026926274868150296) (lf 12819226795) (lf 12819226795)) (node (lf 130306155323533) (lf 126450683002932) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023663) (lf 1103492972534120516) (lf 2023663) (lf 2023663))) (node (node (lf 47830836387863) (lf 128649974415371) (lf 7305703374689027883040) (lf 47830836387863)) (node (lf 105015642742935) (lf 8412553052910864777244) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777753) (lf 1035930175722291258) (lf 1777753) (lf 1777753)) (node (lf 3211559) (lf 891802895300214792) (lf 3211559) (lf 3211559))) (node (node (lf 121506840682637) (lf 116557292929096) (lf 7453313359374526644262) (lf 121506840682637)) (node (lf 106115691405487) (lf 954865381221548072) (lf 106115691405487) (lf 106115691405487)) (node (lf 9003074083391570215076) (lf 1053958868151468104) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293515) (lf 738675010679554060) (lf 3293515) (lf 3293515)))) (node (node (node (lf 40133852209157) (lf 94567328481304) (lf 909817294615035924) (lf 40133852209157)) (node (lf 129204361732267) (lf 116553870016536) (lf 8781623065464292442182) (lf 129204361732267)) (node (lf 98531217821735768159698950) (lf 954863182198259764) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1941681) (lf 1103490770289606676) (lf 1941681) (lf 1941681))) (node (node (lf 5436219409) (lf 112159246352424) (lf 7453367393773962166294) (lf 5436219409)) (node (lf 12953460911) (lf 1035944469373550616) (lf 12953460911) (lf 12953460911)) (node (lf 44535523156041) (lf 864791188845625398) (lf 44535523156041) (lf 44535523156041)) (node (lf 3547567) (lf 7674476113383164837896) (lf 3547567) (lf 3547567))) (node (node (lf 48930482233367) (lf 100064618561590) (lf 7969885240535582031904) (lf 48930482233367)) (node (lf 35737953558553) (lf 7822338307344378200092) (lf 35737953558553) (lf 35737953558553)) (node (lf 190221619183690) (lf 9150611983537613340730) (lf 190221619183690) (lf 190221619183690)) (node (lf 3457325) (lf 7305703361494888349704) (lf 3457325) (lf 3457325))) (node (node (lf 87045020344130017658339344) (lf 112159514902604) (lf 7305703380186586021930) (lf 87045020344130017658339344)) (node (lf 4362592289) (lf 125351037042728) (lf 4362592289) (lf 4362592289)) (node (lf 16577781959) (lf 1117021358502264904) (lf 16577781959) (lf 16577781959)) (node (lf 3424599) (lf 765702106002046988) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408231) (lf 7453367388276404027404) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 136347495612427) (lf 7305793455477668479024) (lf 12013854883)) (node (lf 97322144410151951708749891) (lf 837764092583641132) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1630361895557480490) (lf 1117009263874228308) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1155211) (lf 125353654517784) (lf 7453367392674450538516) (lf 1155211)) (node (lf 97318390292621) (lf 6040223768) (lf 97318390292621) (lf 97318390292621)) (node (lf 99739700883462732043010058) (lf 105559156588596) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1728691) (lf 134701986906160) (lf 1728691) (lf 1728691))) (node (node (lf 10134659219) (lf 954857688331354156) (lf 6789149501329412243482) (lf 10134659219)) (node (lf 1387139475112869908) (lf 85767947091996) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 116562394103954) (lf 954863182332723254) (lf 116562394103954) (lf 116562394103954)) (node (lf 3178773) (lf 6124994647185017716744) (lf 3178773) (lf 3178773))) (node (node (lf 50031738724379) (lf 102263641817146) (lf 855785095276511288) (lf 50031738724379)) (node (lf 136352328261814) (lf 918828887084204072) (lf 136352328261814) (lf 136352328261814)) (node (lf 14564335777) (lf 8412670166292385923136) (lf 14564335777) (lf 14564335777)) (node (lf 3440955) (lf 7969885227341442498568) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1089541) (lf 3473779) (lf 7010438369321756573716) (lf 1089541)) (node (lf 30239724199971) (lf 1053968763756265483) (lf 8781532985775163473976) (lf 30239724199971)) (node (lf 55530505183301) (lf 8412580083304722071596) (lf 55530505183301) (lf 55530505183301)) (node (lf 1941733) (lf 1053968763756265562) (lf 1941733) (lf 1941733))) (node (node (lf 7526974222789667537028) (lf 837755301926486044) (lf 738678309885575190) (lf 7526974222789667537028)) (node (lf 7449485359) (lf 102259413696536) (lf 7449485359) (lf 7449485359)) (node (lf 114912724082885) (lf 1026932871938015284) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023607) (lf 1103496269324222506) (lf 2023607) (lf 2023607))) (node (node (lf 83418980732527781374738436) (lf 112159246352436) (lf 7969903251635556663322) (lf 83418980732527781374738436)) (node (lf 93696104703966975552176150) (lf 1116978477548339228) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9003002018649834406084) (lf 9150620988537844842550) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3277083) (lf 6493974564656153624584) (lf 3277083) (lf 3277083))) (node (node (lf 18143888187405) (lf 1026926277217255488) (lf 1071965573972082758) (lf 18143888187405)) (node (lf 855786745484361882) (lf 864791188308672552) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1876069) (lf 9150639008433912496192) (lf 1876069) (lf 1876069)) (node (lf 3342661) (lf 7231790286609372577804) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221798021) (lf 9060024331) (lf 6493974571253223391252) (lf 13221798021)) (node (lf 31339370061833) (lf 85767678558232) (lf 7969903271426765963326) (lf 31339370061833)) (node (lf 43435608825923) (lf 1035922479141011500) (lf 43435608825923) (lf 43435608825923)) (node (lf 1958119) (lf 1103469879031496716) (lf 1958119) (lf 1958119))) (node (node (lf 1433735) (lf 94560953106443) (lf 6789167513528898502678) (lf 1433735)) (node (lf 16040583343) (lf 116553870278680) (lf 16040583343) (lf 16040583343)) (node (lf 8117504253868195217548) (lf 126450683035700) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16510730430) (lf 1103492972668338246) (lf 16510730430) (lf 16510730430))) (node (node (lf 84023517438318590189256710) (lf 136348770959412) (lf 7453313356075991760928) (lf 84023517438318590189256710)) (node (lf 7010591510958326464662) (lf 864776896133988380) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426882121) (lf 8633995063081749282874) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326247) (lf 6789149491433807593480) (lf 3326247) (lf 3326247))) (node (node (lf 990879889489084556) (lf 9060433992) (lf 7453340380972290916390) (lf 990879889489084556)) (node (lf 12953575599) (lf 105557948629032) (lf 12953575599) (lf 12953575599)) (node (lf 56631493189671) (lf 126450683002952) (lf 56631493189671) (lf 56631493189671)) (node (lf 3178833) (lf 7231817308207136849932) (lf 3178833) (lf 3178833)))) (node (node (node (lf 40134926082057) (lf 100059182202891) (lf 7305658332095684329492) (lf 40134926082057)) (node (lf 129205167055019) (lf 126450682626072) (lf 129205167055019) (lf 129205167055019)) (node (lf 126457193447558) (lf 1035927976698888244) (lf 126457193447558) (lf 126457193447558)) (node (lf 974947) (lf 1103473178237517846) (lf 974947) (lf 974947))) (node (node (lf 14026940557) (lf 9328869416) (lf 7969885235038023893014) (lf 14026940557)) (node (lf 12953460881) (lf 125351037157400) (lf 12953460881) (lf 12953460881)) (node (lf 1513254010252525584) (lf 864791190053584950) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 3227913) (lf 5682263782215928414216) (lf 3227913) (lf 3227913))) (node (node (lf 31338296188949) (lf 1026920779927552054) (lf 7969930276531855818784) (lf 31338296188949)) (node (lf 66524279136281) (lf 8486457122796149047324) (lf 66524279136281) (lf 66524279136281)) (node (lf 1558295504352788506) (lf 954868679756546112) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211569) (lf 7231952413996934955016) (lf 3211569) (lf 3211569))) (node (node (lf 10625612834976674545680) (lf 1117004865827602439) (lf 7674674290458467172394) (lf 10625612834976674545680)) (node (lf 11806208975238511067168) (lf 1117004865827602472) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 127008828350631) (lf 9150539935839179931724) (lf 127008828350631) (lf 127008828350631)) (node (lf 3277145) (lf 909817294078165004) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1335429) (lf 3441003) (lf 7969885229540465754124) (lf 1335429)) (node (lf 8338730055520019054755) (lf 126450683035659) (lf 7453376415266868084784) (lf 8338730055520019054755)) (node (lf 15235326147) (lf 954857684640104492) (lf 15235326147) (lf 15235326147)) (node (lf 131407411962027) (lf 9150639019429028773972) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1155085) (lf 136347495104519) (lf 7969885233938512265236) (lf 1155085)) (node (lf 130304007577765) (lf 136347495333912) (lf 130304007577765) (lf 130304007577765)) (node (lf 112163810721930) (lf 1116998268757737524) (lf 112163810721930) (lf 112163810721930)) (node (lf 2007253) (lf 134703463301190) (lf 2007253) (lf 2007253))) (node (node (lf 10403111059) (lf 1053936879865249836) (lf 6789167515727921758234) (lf 10403111059)) (node (lf 1499191) (lf 7822194192156302082076) (lf 1499191) (lf 1499191)) (node (lf 1531272257522516036) (lf 8634031089679745056822) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3162391) (lf 7010438362724686807048) (lf 3162391) (lf 3162391))) (node (node (lf 85232590831888008332066826) (lf 1116994971229945914) (lf 936849888569327672) (lf 85232590831888008332066826)) (node (lf 32439015923739) (lf 100059182432296) (lf 32439015923739) (lf 32439015923739)) (node (lf 7181475939) (lf 105559156768832) (lf 7181475939) (lf 7181475939)) (node (lf 3162431) (lf 8781559980984648679432) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1409392645) (lf 3375481) (lf 7674521155976508391444) (lf 1409392645)) (node (lf 88859811120685952352403462) (lf 1117021358502264839) (lf 8781541992974418231352) (lf 88859811120685952352403462)) (node (lf 97926681079912863791333380) (lf 94564040376364) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676909) (lf 9150639028225121796196) (lf 15906676909) (lf 15906676909))) (node (node (lf 253969) (lf 918820095219302428) (lf 7305631311597431685142) (lf 253969)) (node (lf 4228243495) (lf 1035930175722176536) (lf 4228243495) (lf 4228243495)) (node (lf 130305886871749) (lf 116554004594740) (lf 130305886871749) (lf 130305886871749)) (node (lf 16712130777) (lf 1103489673193881656) (lf 16712130777) (lf 16712130777))) (node (node (lf 954848892909928580) (lf 5771788299) (lf 909817295420342304) (lf 954848892909928580)) (node (lf 105015777091751) (lf 7527091322972686172188) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002018649834291348) (lf 864793388808405050) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3490077) (lf 7453205256490795139080) (lf 3490077) (lf 3490077))) (node (node (lf 1279038238836817932) (lf 1035933474257109003) (lf 972891879727890512) (lf 1279038238836817932)) (node (lf 35738356211743) (lf 100061329932328) (lf 35738356211743) (lf 35738356211743)) (node (lf 195719848542276) (lf 1026932871938015304) (lf 195719848542276) (lf 195719848542276)) (node (lf 3260743) (lf 7969660049559096819724) (lf 3260743) (lf 3260743)))) (node (node (node (lf 319495) (lf 136348502523915) (lf 7305631310497920057364) (lf 319495)) (node (lf 1400875) (lf 1053928081825431576) (lf 7674755369545411149892) (lf 1400875)) (node (lf 56630151028807) (lf 1116987273641672748) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040911023) (lf 1103489670241091596) (lf 16040911023) (lf 16040911023))) (node (node (lf 2214731789) (lf 9328558120) (lf 7969786155846221561878) (lf 2214731789)) (node (lf 26941055115281) (lf 128649974579224) (lf 26941055115281) (lf 26941055115281)) (node (lf 8707854109071898083468) (lf 1117018059967332404) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 3195139) (lf 1103500669920936016) (lf 3195139) (lf 3195139))) (node (node (lf 10134634630) (lf 100064618414134) (lf 7453340377673756033056) (lf 10134634630)) (node (lf 9076653869361651826838) (lf 918820090991411228) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48933972287513) (lf 1026922976333447226) (lf 48933972287513) (lf 48933972287513)) (node (lf 3162411) (lf 7674593206973476683784) (lf 3162411) (lf 3162411))) (node (node (lf 2214846487) (lf 126452897726536) (lf 7969876236634862157862) (lf 2214846487)) (node (lf 12819292335) (lf 105559156588584) (lf 12819292335) (lf 12819292335)) (node (lf 13208400242012121219110) (lf 126450683035720) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3375445) (lf 7969687071156861091852) (lf 3375445) (lf 3375445)))) (node (node (node (lf 79791760605869320014209030) (lf 9060286488) (lf 7453250299084138692628) (lf 79791760605869320014209030)) (node (lf 8633913991695816810634) (lf 94562832187416) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 48933703852103) (lf 102259413696564) (lf 48933703852103) (lf 48933703852103)) (node (lf 811059) (lf 1103492969447112726) (lf 811059) (lf 811059))) (node (node (lf 11879587985) (lf 128651921014824) (lf 7969930271034297679894) (lf 11879587985)) (node (lf 3959857203) (lf 136347495645208) (lf 3959857203) (lf 3959857203)) (node (lf 1712273) (lf 9150449851752004452406) (lf 1712273) (lf 1712273)) (node (lf 3178765) (lf 6493920521460625080328) (lf 3178765) (lf 3178765))) (node (node (lf 48932092846101) (lf 1116992772206690358) (lf 909818395200405542) (lf 48932092846101)) (node (lf 31339638497305) (lf 1026906483659030556) (lf 31339638497305) (lf 31339638497305)) (node (lf 14832804045) (lf 1035933474257174592) (lf 14832804045) (lf 14832804045)) (node (lf 3375413) (lf 7969822176946659196936) (lf 3375413) (lf 3375413))) (node (node (lf 12953329809) (lf 116554273030155) (lf 7453376411968333201450) (lf 12953329809)) (node (lf 106115288670369) (lf 1035944469373550632) (lf 106115288670369) (lf 106115288670369)) (node (lf 135805189808295) (lf 1117004865827684428) (lf 135805189808295) (lf 135805189808295)) (node (lf 3473755) (lf 7305658327697637818380) (lf 3473755) (lf 3473755)))))))
set_option maxRecDepth 524288 in
private def p40059 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f860b593e08e171c2c0665413890213e2a08c28505c9503e99c823a906721444198682a81b1064299844ca817014c09e540985e61012a03c39d078911c620c8470a80b05ac072825305661d529a5c3eb05d11d5602d9385100a1d5411c8011000a4d2a9c2c05b0df61c9c9c25375a6ea08f23d2c8290f49500e066870b109a1dd41745401850a0be29ffc11103c6024c1ce832b033a4f8c9bc8734a7fb20143b3535f81364d7a0afc06502bd4fde0f2809127ed1ed641e87b4a7f7083c15453f9822e4cea3e1c7a90f854fde1e2819d0f4e201439c5323a6464efa9b8d37101994fd60278299041e088a9f9c70d01994d761ce80cd26ba06729f8c1af03dd4fbe9d681eea7db08349b553eb822e4fa6032815ca7cf016c06e80a300f64f969d58702a7c704440aa532f80ce4cba132c09304c91e564288794a7c3016c07281df03de05549bc8746a7bf20a43b253dd808e020a992c2ff26494af603192bca7b71b0c1cc53d98fba1ea438453d78ece201438353d581ea0a7417c53d3812e03d414e939a96f34f4c096813116f14f4e578813314bd4f4616382468eb720bc3ad53cf8d860e52997c2c7265d1fee42887faa79b181c67053cba6f21d8a421c84510854f2638980cc8fc321443f053c785fe0c5a9e2c2ff07454af607d80808ebf1d7c95e82e2a73308149cc9336a78707f420253c189f619d29dfc2ff06294ef607993328e331c6442786f48dd703c4375533b80ca4cea9ddc3fb25614e8e17f93a2a773099c9adc0cd26b61d829dbc84d0ebd4ed602492c8a767018c07e8088a76308142ec823ea75f20f43a853ad8e8e4eae41e86f6a743017c12993a0810f018c0238086a7530f8c17453a782d607ba9d2c05d019a4ddc0ad53a3862a4c641d1479390a61e4a9bfc76126fe0b929d0c03b00f11c064278700a73f1c2c3af80cd033609aa9cec5bb25ef1a0c97b8808a737013c05a53898126017c10293892733099c3a79397909e1d829bad3750ea14e560fe8408a727017c9c4539183ba06cc9c7c0cd014a4dc6385884d0dfd1bae04b804501691ba63e180cd0dd61c5236ec74d0eaa1b7437486f30f824dc29c6c70f01994dc69b8807c8f7b20f43de538b8e9a4e26102823aa70f017401c80dd02e24db2371c05d01ce095c0b880cd0e161c3c36e86e30de61c8c9c2c079000605529c1c049253d4e0605182e30e024dfe42787768103011c040537d808e4aaa9bdc09d01b14dce9b980cca6f320f439153778e464dd641e870ea6e71c4495d81548efb1ba43be5371800e11b2999c09703964cca9b7c84d0e3d4db603c9335819a4cd4379536b85a6019c19f8246a6d320a439b536787c607ba9a3d3470e994d960f18154a6c721343a65361909e1cca9afc20f05051ee642687b8a6bb1ccc9adc84f0e194d6604982b107e203ac9aa535780be09441f8823903de1d344268742a6ab07bc06693350e8506a604c81a8a6a7033438586dd26a31d0c0f8534f81e20202372c1ef0e921b943bd82e8a69b1c944148752a697055403c93498e3e4d1e42686f2a68b1d149a1c84f0e314bde4298830a5034a0497b881e845b026c1165341813a129299fc6e90ea94cf60228080903b214440e533b8682057299cc755019a1ba4389422d859e09fa112c225003e08b20d6c09903594cde1028238835b047c0d65335909a1c2a999c04d01694cc603382d3265f0834123532d804200cc111529580964a52995c09903591e4632b86d68ddf1bbc3c85319a6321e4a10bc21704321a62994c0ad09bd4c9e0cb81baa64b0c5c991c8410f0321443c053218d5211842a4531f8d661a6c1c686c4a63b4ad401a531b809e089a3c5c8530f154c66429877ea62f1414290531582a20cd2989c2fd046a0cca41ac8350d054c4627e8674a61f1cf43f1c8450fc54c363fc88530e754c2e35786d68e5b19a420046ed8dda1cb2984c0770ab23ca2378c6f10ff215ba983c3f907f619d436586c30b314c162b883a31002201c3cd53038a3e15bc980c7df25ff214c3fc52fd8d0a1b3297dc1fd0b314be62b886830ffa4bde4228834a5eb1524979c7df0fd7214c3f552f187620ecc186827ca5df4b8434c52ed862e4bae39e8783908a1e0a974c40525cf0bdc17780d8a5cb142c2b852e38cc21b32970c02f006216d296fc583015a07ec0eb52dd843a0b4413e52db859e09ea96cc2cd04f94b5e2bf863d088e135296ac55125a7140c28f52d1803a00c422652cf8422083c1da52cd87620ed404d820f059e09f2965c3d107614b260318086a58f046c09e52c58842127a961c09d08421292960c11702794afe09e802f04514af642687748f3f21343cf408381f2020a95dc8290e494ae623992b78bca17bc34c52b58422084c34c52b380d211c2958c0f904014abe2bd84daa55b138427b52ab81f24a7a954c117027d4a9e2bd84dea54b190436652a38d361abc36252a180c603ec042529f80c6021224fc09d093d4a762ca86cca537161c36652998b121b32949c09d08364a4a94bc069083211ca94ac06301fa020a949c4b7093d4a462c186cca51f0b4413f528d842a09ea945c4950c294a26420880b90a2202a344c689250f1904942c57b0d994a0e24a8574a503167c341527f824e069a93ec5130a2a00d293dc30507760e8293cc215059a093a93bc50b0add49d611a836d04b1) (ReplayFast.packedGroup 6 0x1fe43a89399a76a46223a8c2b5012608143a890b31f9207941ce80e1050e09ac3b388050e0e1ce49cc90c10366028c001819ca733516c865533787c60e3a3a8c20501260ad499987511fb6442c070828707d6099c3b0884f0eee0b9a3a8c32b03ce0814049805f056a0e7413587630ec220f442787510f424cdca03825107c60fac1c79156a6674ccc9c5d2ab00924452999c32b03ce081404982b5073a52023fcc2b500c6470c88d90d32002024c0f2839d02220a1c1348767100a1ce40ce81b3036a451c9ee90788e4b190426a470f85c61c36142822288e3079402f832b27c503369cc872523ae484c89491fb1f0a43a4066816b02e61c8c8af40cd8e1a078c07382050122094c159870f211e11c43fc80cd22bd1fe60268ecb012e03cc99980b70c824a62238c70f211e013407382050122094c159805f035e072c8af873100f201fc23891a7007a03dc056924d24aa120492784190e9b172c227473183c6039c37b883d0e8e0fd40f7447181ce51ec0738079007a493403f8097050a02e426592550902493c03484708e1f044407382050122094c159805f00764e84379884d0db61d349cf80170476102c232924f00d211da386c1e301ce0814048825305661c348af8731035e06c484780cda8f605ac073820504a60acc02f8097050a469c02780b5017a034407b92550ff220f438780cd09c6493ca22847780be11c423b86f30ba221349c55445806600c411592d7028911c603c803d08e249323fcc16b00be1bdc3a8807f047612042e88475249d1e8e3eb84f68e6305ac08881e30122067c399884f0e8a07c2386c70d02e61c8e2c692568e1b04440f180e7040a024412982b300be1cc49c482670ba21d8c3b08767107a213c40286f70e461c3439c93a100f201fc0ab80cd033e423c01b845d035e04f49278473804600c4239473181e6039c0488097050a4ef48d3908f009e4e8405a86f3035e2134398819e8e4b4e64a3e91c723863d7488d90d3056a024c1ce81e502221c940d1819d0f46451c1f581b120f21fe49cdc761109e1e841e347f9809a024c15a826b04d2080c142822322fd1e8e0d780e700b60ad404f81e901e61cdc3b1883d0dee1c8ca4681570a1615bc2c6858f0ff247a48f3885309161cec03d803b03811cde049809704d20a149cd917e8e4b0e7404982b50e6e20a43b2826b04d2080c142917f009e088a38fc71f02d652348a3471f83ca039c02d839d01260ad49f1871f0e4a1c8c4268829107a1bcca2287650f4609a416e9406a88b016c0499385100a1d9ca22826aa91b05cca45c58d23d1520e3d383caa8fb4e6415f947d065642cc86e8f2521b2024412980e7073a081413587610ece213c40287770f421ce4a41934b2181520e0f280f329060f8c1009489812206bc0e5819d021640f2a41c2bf078d51f615f805f28fa3cc489191212166039c1298093040a079ca0293370eaa442c3a88165107a41343b193bd050a099aa3ec2bf01220794a4181e5057e025c8f890d91ed63ad4a02825301ce45343aa80f302e60594902907f039601349de80b70c8251c62c986cca73351f49cc9471238e470c7ae911b21a6400415a8093073a016c0738039050e09a43b18767107a201437b8707014606cc8a3858d0b1e47a48f38173091601eaa43c2b505cd51de2cb91e8a8e30caca3890b2a73351f49cc947d01220794a3b91c72386400415a839d050e51fc134547783ca024402f82bf28ee3dc48f890dd20120e74102811101ba00e413587630ec220f442786e10ea21c3400b823f019a102c23285d1243e52160348476a8ef0afc0f2809128ee520e1ce8205290309aca3fc761109e1e841e55477857e079486c8f6b280a094ca3b547da3ae484c89491fb1f0a404c1598091040a094c073828728f74dfc1335399a2363cc48918fdb2242017c15f8253011e0a1c9cc5479a7be09aaa3bd14d01ce51d63aa817328e7163490253dfa7be1cdaa38c091057e0cac86e8f2521b23f2412980e7073a0814143937f04d51e9e40287a6a8d70afc02f81e5280e51ac99b546984a251a2a37c1e328db0c943aa546b8ea220f43d1546984aa3dc2a33d20b04a63dea191d46521a60c8c8e7546586560c848715463909a1cc2a30c10902c60552a2fc09928a951460339450a6b74d6c135528f81364a3a388c7110199517602292aaa69f0114031934ea8b70124955545980924a82a2bc04525414ffe02f93fea833005ca0c80a2a8ab040c06c5419a8321c0a9b8d371014d022e025808aa8a70fac0f754518bda0922a27c093274951363dc86f28dd3016c04a86e92849512e0d78200a837019ca0d5449850a0b8aa23c5dd1066205a24dc411093551160028078a6eb4dd4066544385724cda3e6c84f0f99510604d82c501b1128604e84a0a87f03d406c543d85ea0362a1dc3ff04014dde066937702ad50e607a943780ce0b1c06c5435890e13ca9d6c07f275a07d2a18c1e5012250c2a19c32b0ea950c6088832b2749508e135801103391296a1184a4a85f1764389542d8072029a389c0cd0e2650ae402882b0c9950a69d58762a84b138402d84112849509e02d9425890211b2a0ed41d0199508e01380d8a84313f406c541f81ee0ab2a0ec70f275601f2a0dc5f108e91c5638a80cca83320f4370541780b605ac0ab449b8c1e126aa0ad3ab0fb5)) (q (ReplayFast.packedGroup 6 0x44848fd8f6b280a45341f594b320fe0c7c4179427a7ce4362a02ceb5270e41fc8c4804f250e06bca02941782fa51caa07c5d108be11d48ff54058076042c073825323f60794159809f29221bcc37a86fb28c64d0c3be819d033e04dc09a85050de21dac3bf93bf07ca0a4417153f781ce094c75a949100f241fc01b94aaa70f0134a5547378e3e4d3c066831f0e6e4e1c7c2912922be20bc9d090e9211e4f9e08b815ea70f0814159831f270e094c79f8f3107d60e74a5a93b184d64e5c3d05387840a0acc18f94430e9e1d4c9cb87a504d60e7488583eb03c20f2239bc20505660c7c07987371f0a3b2c12994430e9e4cfc9cb86fb04ce0a149de91a7211e013ca4880b9016a05942c1938721d11cde10282b3063e1cdc9d8946904a63d44a338e4f1e62013c19e9287076e072c5bc810b1e114ec639b80f3040a0acca21874f272e09ac133839d050a3a1488a804f017202d42c1938782be00bca404737840a0acc39b82531e620e740f28739a8fe09aa39bc2050566510c3a7933f272e09ac133839d050a3cc485993bd01ce079c9c2816520990d7e085875086af0d5c348835e8e3f033418f911b23ae470c8e3839d0576079438f9001050e51fc134471fa236475c0f291c305760e748e380cd063e025c9a78f5d01ce1c7c86980650e72451c1f583c527221e8483c9397009a045c135826904060044142803527ee45fc0d78737017a03dc9c34739a23607941ce93b10e72072c83c4739a2360e740f28739276303cc15d82010e6e0f8c9d6c7650f4a0f1239cd11b0216079415d839d035e0674a418738a7230774a49535781d64d5a9c4c05b27591d7e158875e8ecf0aec3b35387804251129c0c08f27014dc60479370a6eb017ca07533d80be4dd295fc0df27214ae603492b88dd3139c37446dd80c21b72429c08f270d1d4615d875090a303a4a1a449b812a126a427c2bf2861213603093b0908b023c9f3483d80a64afa41dc1df28c120e6031933c810b01a4042483780d2515241ac1df282d20be0ef9404905b138ca13482b811e50b2414c2b92711209e029822280fb016c03e407980b601e203dc05b00f501fe02d807e833b02440ce423980be08e2053c08f014d099e0498266833f02440cf41a38122068a236c06108d9028e04780a28933025424c446b80c211aa237c06108dd08fe02f823e8477017c11d423d80be08f20adc05d02b5055e02e815682b301740ac415580ba055224bc095092d029604780a48153023c054426b812609aa134c09304d1068604881a081030194040480d908a20d23f7c8450fdd1e3e422878e900f211440647d190a21f42370c83d0dc11c6e41e871a8e17213438546db909a1b6a3e5c84d104d1ebe42687ca8f3b1ebc3ce47898f5e1e223b9c7af0ee51d763d7875c8e831ebc3a0472f8f5e1cba400c80710011fce40387f28fcf201c3f347d5900e1f523e4c8070f911cfe403873e882f20bc20b4821905e208240cc82f10311f4e41787d28f8f20bc3e3480f905e203a373c8530dcd206e429881a902b214c40a47a98f5220b23eec7a90fb91ede3d487b6900b201441547f790521fda3a4c8290e911b7e42786de8f67213c3d9468390761a0a418c8390d051ec641b86828dcf20c434144178f62105a00bc6e7002d1b8637080168dbf1b7c00b46db8db6005a9f7c0e500b64fbaa5ac39d03ca0aec1e254b380b60774073817504a600ec0d893eea887017ca215365822201749b254a183ba52829e8c06727a14b7604d92dca5b3026c96c52db81364b6a963c053258d02f604b80bc8173025c05c424780ce091a251c09d0945093e033824e8497019c125424980ce0922126c06704990a0e04d828284f7026c13d427d813609f213fc09b04fd4a3604d928c8503026c14045398d3e14e2044c063011102de04b80b6816b025c05a40bb812e02ea2e7c69d0b9d14fe34f853e8a771a7c29d45378d3e14da29ec69f0a791b1634d86c4a4ff026493f41a78132069a0d5c099035511d60348474a963108495954af81fa4e0aa56c04b255549e60339278a957072c94354a9899e1b32a53c2d701b152969f5908e8ebf1d7c13346f78dee20f43a381f0a74307741fa93a08107019404153efa7de01e2a3cc2b51e7e51e477654a39e1206d477654a18122042c0d8819c82bb01940ae801d020e048408b83b716f14eb624593aca743039c0ba81b127de4e82a4fc1cf293b18cc366549ba742526637b883d0ef20ba2a4bc7850edf20bc3b75495809a04f29a5c2532695524e0ba81b10e6607baa48c0e72741523e267929c96f303cc04b839d0ea206bc05b80b50c8215ec366869f0d0e39c43158b7919150336066816180ca0582a40c2270c7a1b32943c0f3012e02dc94380b4a8fb01248c4547b8c820a9aa3cc0e1050e06cc3b35423820e045c3a89407a80e06cc0d88fbaa80f3f9c0da90608ecf024c1ce826b0ece201438387510006028a3b0c2670ec21d9c42788050eee1c1c17180a307c6512a9f1c2871fed1d4604981e5073a51e40ce473381261d243a28829109e1d943999422819b03343a891d7242644a48fd82b3012208149cf915f01d64d3c80982870366099c3b388050e0e028c9eec03725914e7ea2d91a68ff34df48474083808a020a3a8c7512246471c8f890dd012207941ce82bf040a0caca404751a69e) (q (ReplayFast.packedGroup 6 0x1c1c11c831f29ce4fac79281e30222055c9e484691f2652142058419002e01047c554e79dda528ca738f08a70703e49c194eaa9df0c7c11c54eda01e43cc7e454eb840a4f8c9bf54e981264f8c3af54e7807e028aa72d3bd03960a143af83e304010fce1f994e3a69e3cfa9bfc2b126fd538611182130c5552ee05c858303a90fce10580cd269e52ec7bd8f5107e60a14a6ec04f01e602d40e780b91c9e5316366863314f10fce102809307e61d7aa5dc3fb1c9e03cc1009391839e52ec7a853379cfe52a487c50f3864a214ea21934d26c90986877929721e5082e0668853228e4cdca628f5d04ae473c105817529b9082ea628f5d01d607741059001050e06cc01c94d0841753147ae825722fe03ac75782b1009e082c14282dd04c241e44138225005e17249c894c383a21b329c8c0b5028a02f407b92d684c3016c0ee80930362042c01d939103de09843a387430db64eac38d840b00f604dc218851923b6434e2e584508417473c8bf83b929c2082c83c93f921a60444a7191e90d860e541cc831f07c64f82105d17f29c2082a3f9c7f31061082e8e7820b29854d9e01d81dd00f61be43a49367071d082e1dc820b29ca479c243848123b64784a64c4192565082e01d91cf077201ec379936f041653249e791e8a9cb538c2c591e8a9c707741059350a9c3013c8e78eaf035e06c42e2907884174dbc10594048b8b20f4963813d0b8a047434c83430d820e52a6fc3e307c15346051870527031d240f8533790a6451c07580cd298a3d7499b9001050e06cc01c938101460fc438191cf2756534403c94dda0f205ac9fc90d2a66f03ac0ee82b1266e473c1f8818122fe013ca6d90790ef20a14a6e803d23b6537c0d780b501ee479ca6b949900fd537e0c083f101d60ac437254dd81d60ac4a4c80788ef30ac404982e30ebe1de400293ab00f1536e0ee81b100764fba99bd4d120f24fe499b90d28ddf172c26585418832113a105c11126de4edc41a826904ce1ab42a0839f04160ccc3778682a66f05ac02680eb266e0a148bf9385035e1cc403c807f007a476ca6b91e729b303dc26580b8a9af122c24091e923c2535629985cb29a71064228473182d61cc29c2c04d028e04f405a80bd005e03dc96b822aa66f0ac40ee80eb02d64e1418f809329a601e400293370ebd534e15880eb0df61df41fa82e2a9a307740d881750076533e1fa93eea7030a1c1588093270200143af54c5a76a45faa5bca79296e298a9ebc0a327ae099aa5bc6350551214e15880cd296e400414380e110a653147ae8257239e0fec800803900b6024ca6793f921a60e3c1cc81e3063e1b0c8f4817326ca1c8495d87010df21c4405180a700f606bc27782010202479aa67c3fb200200e483c81b501461c0c37f9379276e09a41cd94c907c2034ca66c201299715f40ec54c9863e0d04869816526c9531607c938322fd214e80080e1050e45fc4299079036a00fc05187032756516c7ae807902f605948e794c3a1a652361a0816090a74004a4691cf26fa3d740708287056253141f194c30202479ca5f81e310a6531e27286d523d5530e01c8201035e028ca618702a98b00e4070828705620b8c3bc94c3a75601e4a60c171297f4f9c869548da00245fc07083fb27f2516c8698f5d00720e3c18f948d29714dfe9bf8266883f52f4366441d883e107434c54bd809e0a8c26980b8a9771b34a55c04f29554e169c2936527fa4aec13386f9000a01e2a5cc07926924d92a5bd17f009e03cc7579287039e1b34a55c2a3292718e405c548389a61b32a40c4e509e951e61b282e88e731e2c3bf42e185c21c7e15186cc85c303cca4080b8819b033418f871f05c21ce2a18c6cd050a500e2e48224a427014c96392c106c11cde023929e85cf06d41af42e18e6e1c7c06682e105ce47ec8a683eb2242462418f93991ed620bca5990d920fe1dde08b8053027a1d9e0a1858103ad0b9e170871f05661cdc1029213272e1ddc3b3912922163f6c1f580df050e0b9a3b3c71f019a0c7c10282b30e6e484c3b193af0472094c3b287a505c21d9ca3c8f848ecf500c3b393b5234d1d9e07082870ece021ca0354039fce404c1f594b4a427099c90982871fb50b8638f82e12806094c8c4945b1ed5500e066871f05c2448439b933323f6401ca1894031ed551fe2e486cca8eb4cd4a485473836a50d69f3907ea80700e407081e501220acc02f94030e9e4cfc38086fb279201f48c49435014a13bca07c58f2405500e159831f047a0fb407081e501220acc02f9403007203841599499281e01f2a1ac1af036a518483f5431a3f643649998f6b04a60c7c07082b303ca4ccca3a8f6aa667516c8c442e18e3e0acc39b80cd063e081499982e11fb60a1c1338763275e08e4129911528b63cc2170c2050566484c3b18765275e1e9411c8253286a094c10294b507c60b7417094311dda3d443b381af2946518608b940aa8634ac495581af00921d9c7fb53338e3e08141598737019a0c7ca1891291fb642cc143933304ce3cc43b18253288b4ebca215431840a0acc90987630eca4ebc3d2823904a650c4a1ad39f1f0950c6159839d03ca0f2a909c26b04ce0e7414390128e6f1c7c0668737242550b636685c905460892a02c16b26c9484e18f8739a426448c0f291f1073a0aec10287388e6f4d3c38f80cd0e6e) (ReplayFast.packedGroup 6 0x52a405c54f189c613947c98f9f00d2529aa75c04d253d4e060ee93810ec9539e27293c9100a192aa71d39727e645ce2729172a8cf428427294a721494e460ee820505624e440788f090362042c9ef839b28ce51ee0b19502a8cf034c07581dd28ce0f841f193e303dd519e18f834110a63c929f1c0d305621d2c3a193bb8efa4ea4a66539183d20814158939127c6099c14293baa7c708141588763275e08e418f934f1e12058c0b08f24a7230814158939104ce0a140f493bba69e3d4402794bb01694e4607581dd0eca1d249a78f09036207c28b9c6d51f3d1d8610580cd002e094c3b091731e7e4ed489f517384a6094410282b122e64df47278f5128ce3bb402983fb27224fe42e280e1071e0e641338f25035e0c7c361876327fa078c0888f9d26f24ebc383815b047e028c2a185d100823e4c94b8f8aa2e70ac48b9900f21120a1c07081b5007e4f5a8b9c2b12722099c9fe8707277603bc07091732a0e3bb29ddd4e72556516c9dd803728f63fda9c8c28727c6516c77651739f36516c8dc476184a6538c1f9c3f304a25174a3343f384a60fec079934f0402393c9c840178416081400b80e707e653c41f98017041603343b080d30202039c10291732a3a547ca759522aa3f5474073820527f253aca8f551d840a5484a8e93ceaa430814a8e8fbb02ca52347e4551d81ce53aa8b9c0e7040a0ac4a9091732a3a1bcc9b193b70472099c18f828727d653b2a8ec079007254728b9c20505621de43799363299a08e418f9172aa43039c15883fb299a1bcc03c807f0ef200e49fc8fc92042214c245831f2706408aa66c20526c64edc11c826b063e0e6c1f0477981ce524403c80391f751d861f98017041603343bc82050ec25334a909523a01e05c49f38fc8aa434fe4a8fcfc902e6163481154cd840a1d84a66951da7ce53b2a66c3fb27f23f24a828852a58f17442058465258d527e2e892c7a90a406a3bcc0cd07e6005c10582050ec23eec3bc831f28864cfc37d9491279e05941a08fc88ef3082c1028017019a1d841f992c70ef24f3a3b0c0e70562024c14380390ec151ee0d780a2a79f3eec0bd900ea58f03341058779299a45ce073820501260f8c3af94e9050a0a1ca7693e922cb00bc00e82228ef30feca6643f3802e039c105805f0562024c06683f30ef24b1c830916522ae4fe4a3d90c101ee078c0b9917122e64f3c18f9443267e527c9e45165a58e41840b89164a8f70fcc066820b002e1de49639061009a3a3c073947b03a2537414280b9227e5316366863d044951ee0268e8f016a02dca8d947aa7071b0c1c952c782ca05ec860948d22ad1de61f98017041603349c1877922ae43cc8b2d3e721811de602f93f92182214c18f93f92182078c89f804f01ce0ac404994c501a603dc8b88779015a4594379949f0e15459603c807f007a122c8b291730b9614cc22a477981ce4e149638285076a537c3bc54c5809e3a3ca8d81d10e3e531405c53df833a4f7c135551b809e4e1405b81470546542e2bf86cca7070fcc00b913f009e039c105820500be0ac404980cd20c2042ca48803b0de61bd49b193b70db64d0c11c939304ce09ac2d1831f0d560a141cf950b270643cca8890c0aa1706bc0c980b50e1603dca72d171293f139436a917487e7005c073820b040a024c06680f307e6542ca72949f02f605f4a8cc58d2485545e95a822aa93f42240c2949eaa1703cc1fd820103965234a85816502fa54562c690faaa1b4eac03e550ba07a52ae0b9949f8b1a428aa40d48d219551e6073848b29014e0e09a950b026d0fce07994ab07e6013c9c1949f050a4ef405a81cf28f24cfc37d94912a1a39c420f5479809e03cca4f8285016a06bc9de9478aa1b039ca488079007a425aa3cc205056208e418f90f301ce543437a86fb26861df4a88903d021600eca3c8134aa234fa40178222aa1b52440b0903ca93f039c10282b10ef2099c1f18763275654429c1c04f040a017c15880931d864e1c9439089035e54321f9d4ab01e608141588ea1233a29e49c383f3270641bc14294910de64d8c11c831f27d20074943949f017152ae079820505620d8c1fd82010afa06bc0e5950f29565444379936304720c7c36695138d360e4aa88c0f3295608040e5857d292239c4366550f840a017c158809320de5436085949100761bcc37a9363276e1b6c9a18239272609ac2d18135026e1aac1cf950ba77e141ca84c6e70efd4e0e10282b104ce41bc3b193ab2921005e1058205002e4e0c7f3828701c24dfa9c1d38301de038477690212a0f52bc7fb5505863e0e3a9c1c205270653ac7764017802e538aa22d4450ec5005e00b80ef269e163c7cd54f5a9ea1b3200bc0f3019a025c00b820b269e393c9c38f091ea2013c94381cf29ba0a1405c95011ef6059c79294a900ca129c7cd8161063e510c3ab87dd294e3e7c27284f6aa035404a81d48d1e4954060b494fd8b1a3e723d1c70b0f455376102937e802f005c07094dd1fce3bb4a2d94fca9ff103423654fd81c23fdaa7dd3bb26fa532aa6ed4e3269e53747a854f98c963e7aa47d48f016d53760278e4f250e073c36682a329b953de1fd838ea9eb0a8ca79c4cf01710fce87990ca802f082c10283f3002e53c67f394eb850e4dfa00bc20500be0ac404993831dda0a1c41482670ba21d8c9fe9379275e)))) (q (q (ReplayFast.packedGroup 6 0x1b6c20580d905ae48a4275947aa9c7013c01e92190996172c227803304511bbe08894a901ca077404886ef00f61bcc9b7870b0db6055c205846388c651ea377c09103ba0444a549193009e039475d86ef244e538484081b126a21c2c36d840b2566115c90f46ef8912120c90c86ef243d53863618399072a17141f1831f035e4f82377c04f0ddd537607b82b9040a017c01b803d2432132c05c828504ce20a43b193970ba24eac9f9929700fe117c90f54a982ea05ac84093f921b9503607281dd295243741a093f9210206c48c9804f281a4d9a1f9c03b01ca077404882b929b601e41f186f307e6034ca6654a981220ae4102805f0222464c027940d28ea00f490c85cb044a08a4142803304ce4e5c9f984e328f74acc90f547580f61bcc38586db09c61394205921f245250b62f59484a81b3aec24384810916486490f92270b961b0c30594d30bde14a495a82288b9b448c8f88ebb291a4e1c86e908102ca00ec04881e30b9a0fec75d9391039e4cda9c8c0f304014cde33686cc8b9b03cc15c805f012e489407491930b9a01ec379870b240f541c2718069243d173691280f3090e12042459219243e489ca5e85cb0d86182c2f5867487e703a415c805f00f21bcca66870b01ae541a0f9d34f019a07cc8e18eb51ed6017c159825301ce0fcc83f804d270e45342e6920322e650b48c445cda7f2436489081e3009a0244267816b0e161bcc8c4807900fe00f4240848b23fa47fca6a920487e7039c89083f3229a07740d881750dee52421f9d40f01ce448404882b300be0fcc8a681dd02ea5244379870b099f139436a920687e7039c89080910566017c04b80f307e6523486c81e302ca51d21f9d4eb09c601a48ff41f3a69e0334a8e820503e603dc26782531ea2393c798804f0ec20fcc2e694f522e703dc0e884cd016d1736784947b05623cc478481b101d63d4402780f7270217341334bd58c120892267c1f301ee54749a78363019a0ee4a9084cf1d0a3cc4a8d904d009a52a4a9744cf83e603dca9080eb09da5474066939117aa01349fc84cf02d6537414280b50172074499b44cfa7f2013407b84ed2a5e0a1405a80b9035e074426584cf266e03aca069172a8ff00f403c51739d9e1b325ead52901d607a407b83632a1e013ca6e85cd850a02d405c84cd03a907cea8e820500be4d3c06681f301b603cc2e682531ea2393c7988f9b1e7e013c5ea8f090b8a02ac0e8947f04492f560ee81b128f60ac404994e304ce0b740f7874322e61c2a2e6c1f301e6036ca8e8205269e0d8c06683b9002e173479894e1209a4dfc88a8285104e089410882130b9218ac9668bb127462f52a70c0db01a60ac40ba93bb292117360f980f3002e547406685cd27214eee37993bb0df5503601e873100f146ee9c4848b07c646ec03f538587c646eea6686f28b9b036c10282b12a5a01349fc91bb030605ac73f90f921f6432ca068285270a07442e690ef007a121c03e86f30d864d8ca7783948b9b14cc0a1802f04561734366540d840a0ac404982670ebe1d8c1f193af24bf08e4361831f072146eea9693f9009a036ca97828524be539c0d780ad237629e4112863129c146ee86591bb0e6201e403f803d090246aca0691b0a9cf0a140ee80db00be0ac404993850daa539c8de55338f52192a92fd3f92a5e0a1402680db1dba46e487c9385035e02b40e8873100f200f4366925f0b9a08aca98c033089d54b6a94952caa4f1c2c38a86f30f86549aa96c1dd01b608141b1950f26fe0a14a9681f127c7036c9f1552d809e06bca9680bc802f005c88553b98c7a13528ddc0eb219646e48dd8731091601fa0f9d51d040a017c1588093269e025c06693b904a63d447988f9b009e1d840ee80ef29e21c2c9e4874327fa099c14282dd016a06bc0f953b9aa3a08149a78363019a0ee4a9080eb27723cc4a8d904d009a4fe4859816b26fe445414280b92a5b54c453c551b840a0ac40ba803b29221bcc37a911526c64edc9a1804f04724e4c133826b0d560a149d18305016a0e8c0d78797026a1e3c0848334a7735484a8e8363019a4e449dc801d009a013c99d950f02ea05ac81e53b981d6081404993b927f254b40c1816b1cfe43ec36190cb2a360e640e883e328621d7aa96c2052a5a29e4a978285017254c631994e0aa5f03aca6e552d81d646e4865937f050a02d40d7873100f201fc01e848b235646ec299952b8d8615aa9dcd3b92a5305d40b5948d2079549e03e9525800e11aa9dcc1dd01d607a4102805f0562024c04b88672772291ca928267050a52eaa92c05f0ec64e5c9d593f32922519a9dcc1dd0126025c0d781b1016a519c14293b8aa1f543c0d8906eaa471a6c3665521aa3a0814158934f06c603341dc80171d0a3cc488583fb04024e1c0d7904d291a00ec85981650212524437986f5276e4d0c135951fa74604d2a8ec20b2235541e272950381b20b5c91454eb89ca036416b9206a98b1e7434153a98a3a04da9c8c761041603349c880d301e203dc7cd80eb03ba081402f82b1012645cc9e4933f27fa1df411c826b063e0e6c9d483e0a72303341058761272253ac07581dd298952a614280b501720744a5454c5a98a3e6c727804d1ea2546c0e8950329b95316727804d012e081402f82b1012653c49e493fd04ce0a1405a80b91ea20744a625503850a) (q (ReplayFast.packedGroup 6 0x1c9c9b7877d0e860b8c0f78285035e06cc375900685c3005c17080e101ce401ca2e8f6a85c3082c054801722421714170900723ea09447b582b328de436437291f504a23dac01c80790dea1c043799363056651bc86c85cd0472080c8c494351ed600e40da870d01451b9600e815e8b9b3dac01c80790df61df437a934323ea0c7c9f493eb020e41fc0da81350dca4622170c0170416448405485c505c1105e20b87b085c30acc8fa82511ed651bc86c85cd1d6a4fdc9c392870de61bd437d907f035e073c9b193430efa042c01d813523121b9411c820305c11cc62d2862a8dcb0c7c1b294492a21173602791888b8b005c99944cf8e361c0a22bc62f0c55005e10582b30152024c1028017050e03841338763275e115c267912704a21d7c1b79442899f082c10282b3002e0a1c070809301521d840d991ff08d200dc267825107e21d7a267d2c91ef5115e10582050566005c14382670ec64ebc9d580e1013e024c0548457224e09443af944307c60fc418f8325221642cc9f5904d0ef200fc79885cd035e4ac222bc20b040a0acc00b828704ce1d943a480e10ec207740f9c1b303e1005e10580a903e63f6c893825108ae171400b8181099d17167429387209a05ec267cf31276a445222bc20b015207cc89382511fb60814066845703d203ac1f89115009e17140ef90b30dca3cc439884cf022e4fa418f94430ea61d240fb473184a203ac1f882b329364132372c0f10102024c3af82850dd6445402780f129751716075825107e24454027820501261d7c14285c51e621b9482691bb01a603dc89a8731271201e403f9137007a120489694d5225d1b9607582b329351716128820501d6024c1f8875f050a0acc37286ea88af07cc7ed8e8522164e1c0f98fdb2216082c054912704a251747989115009e0814159904d29221bcc9b193b72886099c18f8325050a544485941f3841602a43b08457201e07cc0b681771f92118e9f38fba83e7403c128820501d60fc4a7481dd29da118c77693a11f76014c0f984cf835e4b02231d00f04a253b410280eb07e253a40ee81e9009207cc0d792c1280d07ce0f9900e88af1d8410580a9019a4d3c22b846302ea06040b58ebb2111118e12981dd01d608140498463099e3aec1f8875f050a17148ddc3f1009a094c07582b3016a1b960d786e49d774f9c87144cf88c6013412981dd01d60acc879919d099e034c07b92412376490c398807900fe00f4240923329aa48e2398c0eb05664eea267c25321e6118c02680eb099e54bc14280b5017206bc265873128fe48ca267c25321e603ac920952f050a02d40d7873100f201fc01e84812466532491c446384a6077407582050126017c23183f121e652cc3af903d20de0a14032804f099e171607593e303e9133e1f88097016a02e40d7935927de519c01e84cb212d118e9d0908888af3dec22b816d02ee3c949f38f0888af09447a8804f03ba43cc79281f3035e06c49608f0883e70fc412880eb05661b92054c0cd03e602a48e3912323e23aec80482b9040a133c8a881dd0366037c8c9938b1ee252a401c8469050a115c84093f900a6437408882250b96538490c922709124cec03d4457857208140d980392952037c0ee809100be042c9a8936f0db61c2c2e2846308ae437299dc0df0ded115e20594a91d764d9c99d84570246048495c921e88c7102c2318834a7174ed48c945c5863e0d040aa90dc899f47c4891900929f63dc42679081040a0ae475d919300a617140d781cd286211a2267c4cf02ca4e2a267c2b9040a017c1fd84cf2717523486e44cf821602440f184cf27b6489a267c03901ba133c2c79224899f122ca3a4469807203749eb40a983e6033410582b3099e03ac05491211fb6081414382670ec64eac234904d27f242cc9c58f3104a600e40b58078a7170acc8908fdb040a11a4043904c88d303ac0db803f0b9902a60548469200e4e2c0ba816b20fe4fe486c538b807206cc12981dd299d4e0e17f83a088d30acc1028469007247fa234c2b301d602440ee825327423eec9fc8fc9022211a401e901702d63fdc2e58225050a52da234c16b040a017c03c86f326de4d8c38586db106a4e4c2058469293d02a605493991ed54dfe25780a481534dfc9c5803701524b249c153dda7f23eea054d38b006e081407582b302c605bc9ee8eed1e123e7414381b30082099c7c593fd0a661c1c0a180a90062129c226538b840a0acc8ff8eed27163f2499d801d25914e2e159820523fe058c0438fbaa6ff0acc102938b27ba4dfaa06c57f0a714e2e8ff8eed276a3fda9c1ceed1e4a00fc9fc8f08a6ff03ac776828703664e0413351ff81d606cc2e646ef83a6291a2e6c28727ad133e10581f3099e44847ed910b040a0a1c070938b1e62094c9bf44cf84160acc02f81f3019a1d84803914d01c20fec9998f6b04a6173426790d906824fe483f817d27064812267c09103c605940b9907f240a165c80380392406133c38586f300fa121c24091fd23fe015420c8533089a114431e92ae8b9b4ccc7b5825307f6038415985cd21b20d041c745cd807201e4379809100be078c38584cf281d082e88d820b238507ce0668097269e07cc8e3912323e23dc402f8205057202442e6915103ba0394a54940d244a03dc8c994e30dde437403293f92102042c0d893510e16) (ReplayFast.packedGroup 6 0x7740f190c0a7130ff416482b9040a078c08893df07360f8418f93650e424d5e17c939726770a1413348398e660ae400b883901f603d407f8f311f0a3cfc77691e9073a06cc99d4839802e20e4960cf3128b2445241cc7330572005c41c92c127124e647c293571e7d4e669cc9459234d4e6610282e727fe4e64040945920dd4e66a2c90caa713027c15c82050366501c79f915f073a09ac3b1937908e2020486052c1857208148f092c11f0a0e740f282e727fe09ac7848f250eca4fac3d29387863e0f2a960d39f040a0b9ca2c937d20dd478604f82b9040a06bc0da87f91f0a528c1ce826b0eca1e949c447f98ff20ae4102839d03ca09ac3b287a525620f8c1ff8323078a0c8484448398e660ae441c92c123d247847c28f3f073a4cea960c8390e660ae4102801725823e14776839d0ea209ac08587651e121e940e59388a58320e48f0c733040a4d3c809875127fe042c7e480811f7520e600b87330572081441c92c1270e0ae4102945723c2404a960c8390e660ae410292c1270f3e14776839d012e09ac3b1937908e23c949acc06501b14b06031945d20260e7406c83b310f547ae87485cd245940260f281e321d120e60d78733002e0b2c80488391f0a3bb41ce91c305420ecc960483990721cdca0351e983ca07748af51e1a80e0e74040826b1f921d8c9bc8470a38706bc37580b51e7e01340d88f08a013005c10082b9040a0f8c17583ff2012404c807839d03ca0c849d6826aa0134f4c3758f508e67005c8e19009002e446c7b88f5d26b2400439991e9228e07748f580dd007245fc9c3810323ce47849c5c6f700f5478606e803900b6121c24091db23c2015c2e584192716113c37f84a701494e1e8e1801722363dc47ae935920021ccc8f49147270e07748f582c901ba00e417c828529a14e1e0ee91eb01ba00e402d809107c607bc3a387450e924eac380807b014a4e1c8048710a3d3005c7b89359200247a439946718ce21b329b3c29f0d9947a688d8f5d07fa03fc8f582c901ba00e49b391e8a7170244a63870aa3d303748bf83fd059200e48f453678dea1c04a0080a2a3d303fc757807b05f20a7c94e86cd23ce164c24591e8a3d706bc0d991471aaf03fc8a847a1857a4e32399cf711eba4d6480080dd2386446c8eb82bb073a07943d087331aae07c48a34d579ee23d748e191d726b2400406e87a122fe00e488d921f0de601ec37f80a501460a146ab907923d6479c75780170ce24a728f5c053090e535c8ed4d57a43e1c5c08582e7026e080c21a822300ae476a3d0d11b23ae07948e1839d05763dc47ae93592002037401c805b01223abc00b81af036606d48a3907901fe4d9c03d917f23d61e8417c8285053e09a49cb93fd27e61c1c41584ef253a479a3d0d11b200206d483c8053002e06cc8a391c323ae0e7415d832307661e849cb826b04d2080c14280a1044e18dc2e586730cd218a426c8d56a3d703fc8eb805b23d64e261918200a3d7475c0f282bb01221e948f58710a70f13bc75d53678366451c07f81b520f2475c0f2839d0576037402d80910de64edc3cf870b04d20a148f582f906470f8c1ff94b5063e4fac19151eb859647ac272858f23cd4d66757801701ea45fc1f9d3d3009e0fca9abc39d03ba4cee39981f0a6670a749ea80b905960ecc31c92c08187030c17c52c18c522b02943d4bd298548a6272870aa44b487c3798079000600143a8521f873a0aeca3193b7238e0044135520781ea47c69e9804f053a073c05480b8a38f0e740f2819ca2a30ff410050dda0f24ef4026917301853dc67b88016a1030c1c1da5009857a19a48f54f71a8b245fa75dc67323cd1ec617c87798c760aaa3afc2c928a90fce14e80b9019b18e494840c385421b32054c6390d99005e05480172416030c9c58f7102e205ec3bc90dc8187005c89191f1238e02a490580cd0ebe3dc4a3490f321ba030c8a881dd01ca0fcc804803903661d4e37b807887e7025c3a980f7244a0fcc3bcd3e721011d4e04b80e503ba019404882b900be1de490f87530e161bcc03c807f29ba12049124779812e03940ee80910572017c3bc922529ba01e437987b10e151de607281dd01220ae402f83f3240e42049e48117267e510c18f93e8818747c487990dd05723aec06d80c301ba402404b877924524a1c90f85d9244d4a1e04b8779245247c415c84750ba2489e9c991ff8eae46ee3d486489d770814048805f1d76402401c80790de61bd49b187012686510c18f93eb2326420408581b50db604dc052840b0a32129c219876124313aee032809701e63aec2e894a708ea48a42ec921e9d770ae44149393050a4cfc9de86fb210200ec03c47b185720324a6e807908ea1bcc2e8936327251de603294a68ec3015c2e584528ebf005c9c5475389d6540a3a5c15f0b8b00c4959420b83e202943808744802f02a400b91f5041617147b5870f82e205ec17046e5883a11422e2d1f5266645340bb816d05c3509c83f420b841602a400b91f522420b848a685c50dca3daa377c03903664fba372c2b304a203ac1f8946f21b252cca1a45c5a3ea45341f8912103ba03ac12882b30dca51f40d981ef0e9646243be85c526ae080c38745c5a2424534159825107e217142e690d9063e44848a681b3013e4fa408b86ee8dcb4d3c80345cd864a4d922e2c1dd01d6))) (q (ReplayFast.packedGroup 6 0xb2415c82050126017c1fc93d505f20a141338829272e17449f9845f08ea46c21dec3fd0592067e07a82b9040a024c02f93d505f20a14339866904ce46e49c491bc82b320e439982b9040a005c0cf9129238605640f081e7221642cc07f8e710de64edc8e3826b04ce09541de83c3050a449c1ff82f915420b2c1a486d69ce33f6c01c807b222a163c22041599072067c00b8733238644a47388158888344d42458481090e44dc897912d0832015c2e58451089e14c433784da82b3442c88a8fdb00720ae4102815900f61bcc37a86f9276e1ecc3a48267050a07c40d781b7014241340298827044a00bc2db85cb028a44b428c844082b344547ed82b9040a48940ac81af08d20a1411285cb225a19cc804913482b3014c15c820528c242cc195815904ce0a14413924d805e04f20acc2b9040a024c02f8763272e4de49d793f302b208fc22e85d108ea44ba912d10b1fb641340e981b723e319a4337862914bd39c689491f104aa449c88a8e85244a0ffc7385225a3e2095489380ff0ec147c67ed80390572081420b943300f209ac85986f326c64454a2183210776449c8f8910b27de06bc0db9461209947c61ff8a6aa38f0ae41029363276e510c1e1826aa38703d474283f32229406ea218465863e05820cfc8390e66005c0cf80f501fe040c232901322be49540d99009249a081415c8469050a469c2e58224a01300e424384af0b4701ec283d3e5014911968f482b9040a0e7413587630eca4de49b4874908e2141a0cfc839002e067c06481e523d23b2c8d391f12026163c2c6803924aa495c22dc48b00f6084e37e87dd09f1067e41c8733033e095415c820500be005c10985a3234e48b4809803908b6457c0d98469050a08942e5924d03e21d1c9d5807b090e119222dcecb07fe116c8478e7187320e3c3599213039a1dde33786cc88b700e4049810b0cd219cc92c925509ca4f249c6880527561b84324807b0816116c2e89485249d168e00b87331072067c12a8213057208141ce826b0ec61d949bc93690e9211c473885078a0e402480d87770b45406e0d794611fee06cc89f50099f9207cc8604507a80e471c08585069ce31ccc15c8205073a09ac3b1937908e21d943d293af2756005c41c819f04aa084c738832304c23e7e9c393ea84c309548718fc900720e641c7807b0d860c7c87d823f090612242e882609ce310cc3b0d4cb28751446304839888674024807439f9fee0b9c837421384263b2c1f991a684270ae4102809300be0e7413587630eca4e5c9bc93690e921e949f9847104260e7c21991c70216141c026851107c64ccc2d1c1f1227d14461ce83c68a0f07c48304433835e4f4c89f8ea1036241bc08b804d016a02dc09f82a12a150e7e032809701b20b2c1cf81af039e471c08581cb1ce24294272933721410e7e9e9943b2339084e1ce90cb27a606bca4481f12181067e41c873305720814049805f002e3e7c0cf81e50426404c01c80790de61bd49b193b70e024d0ca21826b063e064c0cc93eb014a1b6c8d3908f094e102c09b851908661d84926421383ca47a415c82050126017c16c809f23864ef4847810b007601e437986f526c64edc36d934328864e4c13582670b461aac1cf8193026e141c373876b0525067e00b873310723e7c15c82050126017c109841704d60e741cf9013007201e437986f526c61c2c380934328864e4c18f86ab033e5292232c67324a9067ea31819e882f0ae4049805f0ec64e5c9d593af27e601e403f9393007a00e422f85d1202e4a5c80d4213802e1ccc41c8f9f082e470c232915f08ee423c02680b9234e209c53c82130c6618aa23bc03b03621d4a232c06505720814049805f277a423c085803b00f21bcc9b1870b0db64e4c205846508ee493a20bc2b9040a024c02f839d244a09ac0d78763272e4f4c9d593af27e601e403f9393007a117c2e891ab252e46c20cfc10b036a1b6c0cf80a5026e168c23285110866105a804c2e721113e7e15c82051f3e43a41ce922504d606bc3b193ab00f2432c01c93f69f3f0ae4a3790090eaa0cac916831f071e0f8c7cf90e9244a51ac0d7946507fe430437790cb27ef4f4c7e44f9f87c60ae4a378755065648b41ff915f29b6423c37790131f3e470e14e91a69f3f3b2c02680b5017206bc0e893ef0d9a00f4269924c90731ccc00b88391f3e470c79853bb895e13d28e1c0fb27ed3e7e15c809300be470c07d80ff02063cfc7cd81dd1f3e4f24402866929f13e7e27286691f3d4eb69fc93d71e120e6c08593dea7134e5c27293f2a3874eec8e18f2500ca4eb244ec3fd040222749c0c57d267718bc36651c38572024c02f81e323863dec2e692bb0e2219a43398f9f09ca3e6a8e1c2c9057208141fc91c31dda4e0479f81b326754e061fc944b2711470e1fc82c905720814a078f3f23864cee9c0933aa3870fe4a078f3f012e078c72782b9040a024c02f91c303620a141508f0904ce01349cb93f329e23e6c8b986cca81f078c16482b9040a024c02f9389035e503c9abd35727e54cee99d82f8a81f025c72782c929e203647cd8019291d1cc63178730a7ff007494f53f780c64fdc00d929ea7ef0b2406c50f3a19643cc8ce53e3a07a173484447b187fa0b24a2d87b0a7af0b241fc834107c14eee03193ad8592036444e93a18c5e4e7e3298628a733) (q (ReplayFast.packedGroup 6 0x20c7a843c3840a0fa41e1820527a61bac14282670ec64de48f5847121950f0e80983c31f910fa61028f851e4a0f0e1ce8471279609aa189c39d04170c840d0d44504d5067ea03945702b33c240d88f3e826b056400b8733033e082c89083c323ea095409a9007007201e40d086f50e02028c14286f90e920c4c22f914c86270b2407f83fd05f104d60d0813520fe0f0c8fa825522423ad407a83e9039607448a6831300f2462401e841f23f90c4e0ee86f6834344840d783e9200e06cc6ab914c826b0f0c8fa82550772448416c810b007601e437986f528c61c049a18441026a04dc1898463200e028c145876b0f264bfc1d081a10a0a15ba231d121078647d412a803b00f21bcc9b785cd21b20b2404b80f526b111060d781b5200e0fa69e9918887870b2489083f923124f543399007240600e41e1907f00a60fa480491fd0b96089411482850066211424584510a6648121e1c4410785117e0ee81f0888346241fc82c927aa401c3399203224206d480491fd0b96015c085844126ca0c7c16483e1259e08a21f4c3f9035e06cc8a680ff04010f0ea4690d88417067c0ac91210e66005c8fd82bf03ca082c8fa8255064251bc86c918907d241fc02983c3200e00e4a3980790de61bd49b187010472028c101870c87d30afc12a832103ca00ec03c86f30f3e0fa41e443c3857e09541909189053a4f4c9de81af229a0f9c9f781ef000a1d1c9d782388417056489091fb03ca1ccc15f819f01223ad402f801723120fcc803820b0786117c238942688bf00e439092bb0e021be438880a500f613bc0ca420b9d6a46241f9900706c644840f282bf00be41fc0da845f01fe453410581f088bf448475a918907e6401c83f81b50ec2074c8f8420b836a042c01c80910e8e1d143a193ab0e361c049b0870b00f604d409b80a5033a082c9df843509621f543c3444180721c8495d870126861be405180a5026e01ec1428435044a172c8fe43f381ea0fca1e1c1af0366453407f943a84c34d1c11c419f802e05647b5819981f602220cac67324050566399805f002e024c10282b910720564164819503323f6c01c819f04aa445489383f904c2442c3399135088201ec37993b704d60e6c9eb8669216644e40ef922884c33f6c01c80ff05f219cc142844104ce50a403d419f80720ae403c86f326c6510c9c9831f0ba2067c893832521661b5489c85d9225e11cc9f4419f85720b241fc94cc83330654164819904aa445489383f927a9066607a81951d0a0664893819f0de601e488a803d00764f4c89692872099067e07a809705924d8ca21832526b242ca0ccc2c907f24f5488a4195859206540ee819904aa067c761919d22ae03fc1fe82f9053e4a620cfc19503ba032415c8205033e4e649eb839b0daa09ac8ba95330ed1067e1fc819503ba078c0cc8255033e0b2407f82f9050a523410282b904ce1d8c9d793ab04c1067e0cf8ec3233a481c8ab4199832a077415c82050126017c23183c31fce00e403c86f326c64edc9c9826b0ba2066436d86d5081645d42ec948522d50f0e23183c308bd118e1e1819503c60b2404b80f508c64d648798e7f240d1bbe8dc8edd240d118e07a809705924d649cc43c3832a078c16482b907f253343798079007200ec0cf93dd1f91067e1fc82c927aa52020cac2b9040a024c02f819f032a09541e1900f233a00e423180ff0206455c92081b3201211a4919828500ae172c113803308ee4afc253844e88ef13942719245285a48e2231c2c90126118c9e4871127fa1d24133828505f20f8c1fe9157036607ba231c6730cd24904272924487870f0c37783bd08c600e40d9847727151bbe1fc82c901264f249c693fd100a4de4135839b27ae0f8418f93650c9619a487e44778786040c1fc82c9077a118c0d98469050a082c23b86ef021643e49ef839b27ad1bbe08893df07360f849a8831f26de20ea105c4ef041511de8dc90a10cd2209c9398033044a13ac301948524cd118e08180ff22e21394334917487870fe4164809305f20a141338763272e4ff49d593f30e0e0ef401c882b08d201ec27781af078606cc20bc67322e10f0e1fc8200877b19cc334902109ca40920cac19f05920f0c23b83bd020620a40ca80390076118a0cac2050572105c135809300be01e437986f926c61c2ca66874927260f8ca7286ef03de065496386da90530ae4a76882900721bbc9c28078877b0f0c10282b9082e099c14282c9077a1bcc9b19443063e214c9ac889d80524fa2429c2b9050a0ef437c874929da07cc41443bd80f20ef401b803d007200ec80b8e631f76172c113866f0066114429a86cc88ef067c1e1845f85920ae407f83fd299a1bcc03c803929da398c44e93588787081415c841704d60e6c16483f927ae53341f086f3063e01e442980391f910ef603c80391fed067e16483bd07861be43a4845f04aa067c1f183f9233a455c9f893d288bf0b2404b80f505720f0c3799359040a4edc133828504d60e6c37c874926c64dbca21831f08be20a4738847727c539c616480f5009a02d40d794df03dd20a6860946f22ad117e1e186f3057208149db8267050a03d416483f905f10f0e07a82c9078609540cf83f91d860fcc8ce43c381ea0b2403c807f006e0f0c22f93d3053a02e42c186390d9a1a74112445f812e4d6487943c381ea) (ReplayFast.packedGroup 6 0x5c21980c301b6056403880e501d2037420b81cd02ba06847ed91270e1a05ec82641a182ba0684386900f030a0b9a0d0c15d06be4f3c1cf859705720c8c1f4875102fa490a0aec15d1fb60a7c826817d0b2e44da0aec2b9040a057414f83131f924fe49f59013063e0e740d0431382e60b9e2cb9022853f0ae410293bd050a0a8413383c308bd057614f859702ba3eec0be902282bb0ae4a46815d211e05f492b429f8b2e11c20e6d13520420a7c277844103990a7e76e829f21f205940b990a124e24ef41509470853f44d415c948d02ba49520e6d24106264952061c04902b2030c0e6910b02ea05ac14f904c839b030c00b80490866056433981cd27ce0b9c15c805f01264e6423493c9100a17cc0b586d50c9643f22f9c2b90126017c9e488050daa192c8ba4469a9ca05ac36a872285cf0b9c0e643bd8be617e434c42e7a7ce0ef48f482e707de081415c839d04d61d943d2873321810ef68af816b21d10b9e15c8205073a4e6c13541cd8ce6017c10282b908d20734a4691e9077a06540e680650ec205d417391711fce139404b80f522ea0b2c06c4761839a019485084e5214a057c1658029287e508a234c46902f605d48ab4469a0c2060484443bda11e05d48af41cd839a43040ba903c839b05940b5906081870564024801701860ef482681cd07fe449c0b8829fa7ce42ca0e6ce8501fe08040e6829f22290ef60be858d226d030e00b867301850c8e916818524ad030e00b8049086605640618323077a11a49f387608b6b16d434c4761a1c60614a8a446982e205cca8c43bd818603fc1fe8201039a0b2415c820500be024c9fc876103c64d5c1fe82c901fe080406181cb035e0ae410283bc86470c8c234475184aa0c4a399c32b079511a607f8201035e072c0e684691d960a7c8d3446981fe0ae4102805f073a07940ca875104d604443b287a50e660b2c1dec2f9050a11a41de47619cfe0a7c865473385723e7c391d0f909ca43f2191c2b9040a0ffc191922d02e24f9c874470d81fe4ef40e5804d054202dc0a386ef8afe173634f86cc8187163c061447188e205940be90fa88e340f40b990a28417025c0ec40c381fe030c10583fd040215f423881d889df42840bd924088e30d7c1cfc2c9012e4d621afc39f21c605ec81e420b81860ae410285cd0416030c2e686ef040a0ae41ce826b0eca4da40f2805f073e03fc1008471035e0d7c3a8804f09dd1bbe10282b9073a09ac3b287a503ca0f8c1e283b3063e0c84a32908927d2042c00e8b788b9b48b40bd908e873f05c40b29088818703fc1ff82010afa076407f83ff073e0b24100857d291a173473f80c2873f03fc1cf87608b9b0594a55439f87fe03fc1cf804f234e0ae4102839d03ca09ac3b2820126d206bc0ce84ef821641ba1cfc3ff01fe0ae4102805f06be4f541cf8ecb2876073c36682a129250e7e15c8205073a0794135876526d20e7c238c097040203640329488873f0594837435f85960ecc1af908f02fa1c8a1afc1e5032a2de408590a109ca42920acc433057208140248017073e11c47988f3f02b20d7c79844638b021b321afc35f1ef605b4231435f86be3e141fc93f91e4a05bc9ed8f9c86bf0d7c231d3e71e490d7e10282b9073a09ac3b287a502220cac3a881ed2969056679f81dd1e1205640bb816308c60d7a238c199002d0c4e15c82050625118e7bd93ad1e490e7e00b80ff08660ae4102839f26fa3cc47278463040207347a8829f8d9a0a7ca01446387fa3e14191c39d27620c8a1cfc01708660124231839f1e123dec0bf94fc873f005ca2c9115002e10cc1cf934f29950e7ea2c80ff269e45448d38205073d118e96083ff01fe08142318f09040206bca80835e88c703fca2c945d0f620e7c8d3443380923dc47ae8433228e05d40b594bf20f1109621284230d3110ce7b88f5d1d5e012400b843301d203748f3900121ba05f4a3b44339ee23d74024843320f2118ca6091ce88c7005c75d8f711eba005c024911b086641e4231900100720ffc07f8eaf08e20b24100857d0d9a45fc14f82f888e3118c80083ff1d5e475c8bf8053071e0e643599213035e487c37f80a3014a0a14257882723b600bc95a852f0285118e75793bd05424a62219c17d2915067e04982bb26b9065604982bb073a4d6a09ac57b09a9012600b81350092067c7b580e90329067e0cf813487e713340e780b6809304d402480dd01d2005c1f986732041082e21982550415117e1ff951325390fce09a804901d2039400b845f1d1e0fcc89f445f8ce61bba1f4c205211e0c4c844415d840a0e740ae826b07870c7ca224049826a01240cf8f30809304d400b804907d2117c95e83c288bf0fa4a2b8e4f009a036c2208f3f01da3e6c8b986cd054253ca220c1cb22a10fa61f4844107873bb407183c288831104a2c913f01be3fda220c3fd29964ac21f4d34f07d2393c9038f50810720343fe856e809304d400b80490106110495e8eed01be3cfa220c083026a005ca2b83e99e7e03b41e1c6731f35020e02480170e6604d40608083257a393c7c28eed073a038c7cd83b3253a18bc56040838256072c3fc808307d1082e102839d041610ca024c733040a005c09a80db018201240cf835f9f0a0d7c784419f81b60222024c19f035e08148f0943b0786020c7769013255601241cf4083a7a6))))) (q (q (q (ReplayFast.packedGroup 6 0x15ba0c3c0d50056091c44e81871112229c44d8879025a24a244dc029003604f4067929f115e21cc43d8893032e223c44d856911c9226e435801b005602648578235113642b4302822891cb0d8c016809911ca4474881854307f64464a4285eb2615239619593a2915f04b449588df128e065c4578151128122be04c8f1100ee24d2453c01b019e4a7c4598865114e15a44638151261222f2444c029003604f41b1889d0136026444488b3116e21944578305062e1dfc3c588c7060a4152444c029003604f406a802b048e0d8c44e888911ca47c443d48e5911200a400d813d01aa00ac12380cf253e227404b809911ca239c4ca8151205e3bd48fe825307fe40ca472d2031113061c014801b027a033c94f8363113a025c04d809912b221e449488e512760bfc18b87870dda1cfc444896102d615a47864961831e01dc4b0488982de41120c3c3631112061c4ac8879125225a417f83170f0e1f9c8f5896ca08b06ec0cb8972927748148fe83fb206d2226822893b10e604cc444493b825e04b449d504590ca22bc09888c2830f061c014801b027a264482288c2a0ab1ab40a892050669061e014801b027a03540158247019e4a7c1b1889d0136026490388b710ca22bc4538305062e1dfc3c3878b0fce061c82a90571dea05444635057860a05ac0c19205066a19e42905055a0aa3be4815832b04a6416c1fc9056830f0c141b188af062e1e1c37688a710ca00a400d813d019e4a7c0f483fb030e01dc45e52078052006c09e80d50056091c067929f06c62274901887b1256239c17e83170f0e1bb490981e907f6481c0c3c1871e060cac77e5213812e02648fe81511329481e03b8988a40700a400d813d208947f68148fa5036640aa822c89d06c60354015824723e20c1404d809924060c5c3bf91fd240a05441958a0d032e4112902d031073a40a2901c099128e25040cb8151205147f6182878b0f260e8c0cb8a0d23f71ab498a51f1860a02644398893062e065c3bf9029208a1e4c19583a2a3d7140c2aa8520a3d31ab40a88555025e152c9798520a3cf167c13191e1892a185a8edc52123af0c5c8e3c7890fd11d9e04b8029003602643b381d2a3871b2c0eb45e38bc61a62881c0970132440c82281b71fa146f61f482aaa37318ec15451b1901e16e28d3c59f0b7545d60cb8a22a2e7027404d939ea20b1e543c65047812e02648828fd5036e411a8b8c375114d45ae01c807b27ca20aa7eec1b703623f728afc6530ce93fae0da8feaa2a30b3410a8248a28f4d240aa513f858e448289cc051017144d633b867d0a91086e10d821d0d3144be34c821d076944b604982b1279144861068248a23713a420885d908dd442e07a8297017143e61d581aaa1e7183413e44bf8af612fc36650e981fe036286ed08b090e421286cc2c5052a432e107827aa1830b241fe83e0a14b167c2df50a3a07a036404c83b4a11f12ac2548fb6a1130e3c3624f638b3a16846984313862611aa779c05d012a183c7798f991ec63c3c070803f050e10441028109283141fe7df81731f4941e63168633093d0ce608080f31f790cc6198867b067141be01c84ab014941860298142833b078c088819ca09b010c9d4503d81360b3c06c5025a5864b1431986268e33122428e871900f5408608481111f4d1c6638c8136a02f01749bb5013850e400610282649fcf015c01a4fdb823e4fa27e4c3ab059e0f827cfc3ab25b53e161508f7b81ea02e27b8c3cd060e0eba7b5c5830166076a7aec4090ebe166279fc59d0b753cc640a88089e4b16749ce4eed8af21b320a3c5790a6d05060a3801d02813b2e98781be9d771084a424eb58b723abe403881e88ab18d4366444b8896008422a4e8f8f120c52742c67f0b7139fe3f0880b0b7219f428f4e7190361daa51dc4470b9d284698c93c6937f09cc1da491d8b4a189242ec1fd08051d9604880950e46141430ac7fd0fc61482147c615051d1d86176943c851f284414787650ffd0a3e50887ff10421d843b7885d011a023c04985870cea0b6497389bf14761b5c16480d905ea0a3c48e4a3b8d5e28ea30aca110ffe208430a4e4f8cb2036251dc6d91475287e0fd80d89423024404a8a1f1422355e285857696f304cc0df4a3784e6189a515c273075d214e179867490730bfc1d24829841e09f23fcc09501261d423b2c82110ba02343b087650d361a1451d86d9137e185436b83d70f624b9c33a47b189fe036230ac0950126190c32986148ecb20843668761812a024c31b862f145628dc3a8c59f0c2d1cce31d86cc8c2b185451b47238a0a15d2387c05f0f821ef499f870da71a003411d464b812a13a438545f9812e03cc06c45f380a202da1e5c39d079513be250934108364a9a238c053045111a6236944d00f9117e0fd927e8883040406c4433836e028a20bc2b507d60f121f4c69d04510f0e2d58624873f0ad41f593c90f4e0f121afc57d03b50c8e01e847d08da0c4ea26807a85cf0b849118489242d0b8623e848324390a7e2bd81a7003a02da0e6c045016d068604c80d90046069a0aec0fb011505660f3832b02a9030e08c81c3035501260718041095e029a00bc0170092030c0cc8f6b02b245340ba816b05c105660cc8f6b02b21c3c8fa415983323dac1ff815927ce0e6486c86c302e648120acc1991ed6505c83f40c38092) (ReplayFast.packedGroup 6 0x41640b8902a82f705940bd90bca3fb08fc9a6815aa3eb05ec0b290e4a2270064012863d222547c60b58175207d47a626386cca37716042c1844ca3730a5417c517587a210128b9c131278e1e1c3f391eaa2e3471c9e3511f80ce01941ed830706c1444e3208226a1af0cac43a4899913221fc230888a924f019c8bd48e184a6463246dc25310cd21c688990d711c2236c433836710e1236e1b4837311b5238643a88e106fe249a889d113223e23a41bd88daa23f0e141bf892ca22721c4433837910f9440e034919aa1f7118421c9230a1af019c03283d506ad42ae2ab88eca0ab1be43df848108d6001c03d441783c2105a823c17128d91b7636e823aa0731a4c34b821ea0630a0c816c307076140a6206847b08d5409e160823aa04754343ed500580964b227eac021004e00b4019927d0a753f4e2d5862c9fa317c48904fcb89823f1e20d849e9f8707841f393549f031adc36b4f19856e03849c64eb5842e091a3e7c4990c9220143e74e8f83c604440ad4aed88521a62511c2b9047d283603085d9012a183c1028a0d23fe08ea506ca0d0ed3099c8dd8768941b0b7c49dc93b0c9128061c2837b176527d622480530b9d27be0eb835f02324caa4d1c8210ffd266e27792ae932b206c3bf499182be0d824c6c78910961af24bbc977131a296c0988b74931b04b40998aec92ef2a64598812f198525ce83690710a8640b24b4c067049200ac06c4965a046409c35e84a91082202c2dc49598ab605447e690ff095643ea48cc305032e4be2457c0a1115d245e330930a921b14e429f8513089d23c621c85270fca1fa440787890b7e19fc18c48e78872429233cc6790cf6476a472c4370b71234636588cf83ae075402680b891971f5440848c78b4a09bc31348c38b3e3ad430848bd8b3e202440d8610916f190405982a8915f0704987852491570b74149489d80a202f2449d2371f0211f491f487ba382473c30791d490f3167c437c5bb10b33a3c409445792da005e0c3801708ae268c4ac889d01aa033c04b801b0056091c473837510de08cc11a899b253e180c1138f4b1fe203748648099222602748ce899b10b202340f186571282468a437c90d013a025c00d809b005647047fe91cf050e47148bd866f0ce6089c2e584d923a2472c254898c88af005c22b48658fbe1fac2a5445792b2229c45b899508ae15a44c8832510f5115e0c392a2802f061c43c88a7115e005c48c92a3115615a448b886f064b140c8f44017830e229c44e8017118e0c9446882632546033c014801b013615a409f8865253e054481890d702f63c62192c8c7019e027401680290036026c3988457119e1b142b488c3027e219445e929f08a2054421c90391e4205ec8704017830e2394453889d002e065c9518029003615a409f858d0649005e0c388e5114e027404d809912d2259413180171446115c3628569013a026c398889d012e00b400d8451119615ec2c88a0d13de224c0a888f09197232c4b94457813a026c346845692e7227404b8029003604fc5068a0113de224c050812f02a23e924b4c3b90d5e100c2c686c492cb0c141d087970fc61abc3628a0d0ad228044498925825e47aa457c8a710f222bc0c3892511aa416c44e80d5013a025c04d802b013227f4050896504c6291451481971f86093c2d5865b0c59259604b809b01323f4c0cb8a28925715fc34f80a892530ee43c8c6b50f21246e1dc86d6921719cc20443258132025c7e19103208e0c94495902891ef1e5c1d148f191e23f2c2548fc691e312ac25690f091cb035445fc02b048d21e64578981030e22744b98879116715a49514879914e22cc0cb890b013a025c016801b013602644b488790af625940508fd304c625f4398897708a645d243cc969114e22cc0cb869b1216033c014801b013222fc43c813f253e04bc77b8171205122be48d88a7115e22cc4b98197012e026c04c900712fa098c7e980a120b6259245fc0970136026488f8fd504c602844be949d12c922be44e81871236239445388af0af222fa457c69f114e22bc366857f11e122be3178639115d239648d88a71fa240140c3889d11ca23c680388af91e24154457826311ed23c604d8099125223c44fa8263223d415606a80970056026405082471f85232e04e809b0e62025c016801b119540160c388be919718cc82a48bf91ca22fc465900511a2401e3179172a00b027404d8263200d3f460c3891b114e027404d857b1fa2098c80288cb117e401e24a917123e94016131809b013223dc494911f11e30dd447848f7813a025c04d80a1200e401424a837511ed3f46453857b0d9642aa7e1cfd51f860c947e8517588763f5a855d0ab22e622ba855c18722e627d485583751201449e21d8831906244963f3851ea233025c014801b0132050c0ec50b18c6e1b32857c58309b542b611a9116a157027404b802d003602647ea9127095a1134892505b8af6239248dc90b030e227448d809910de0ddc45388ab032e42c40a88918a0af1e049e348e58c72239282ac45109b941162dd8f11901e1e124b6c09701360bcc8dc496185fa04b418b494785fa0c5a4a0c4e90e2524ee40293c8926b414c0d98faa925706dc8554929917e065c4f748e5813a025c27d84da830f061c1ca48afa2ea23420c3c187114f07f43b3489b8b3e098c3094889892a)) (q (ReplayFast.packedGroup 6 0x4c248da48958bb612242c388950b0e01a4766933692c7094c91445db822a044c03480630bb6258c7cb8f95090a3e2403180691286393495e496380c6258c7298fa108f23e3c4b5c9432579258e031847f08f63e344a180631ca24af24a1c027003214d449ec57b089924de03480631ef23dfc23f8f7c8bb704542c385db112b0cbc99b45db8bb64cda42fc47b1edd176e03480631ca6393423d8e4a865f009c00c869f0d3a114208ac58b0229081e1439370822b044c08a82070b1a1614197847910be019c03185db1eb1217e42f885b90b61b3242fc4e300ca018c42f8f211e76077c44a8f670572198477b866f1f223e2c5068f6c912b035c012863b0c5e09f242fc53324a9216e01180190d3e050a197c585022a018c72886cd0c72045403181131efa4ccc2998f8d0d860194793854f10b6220c4f6832f02a21adc4b1485b80c6009c24f8f9b01a200642568eef01720a8c7a9432f910627e44f6893702a21a944b186bd223e210482b898a840f045403480631f2a0cbc08a806300d23de4361858d1e7a03b40338f5b00ca3c8c2a780590046487442d885f114228944a981510a1625fc35b911f2656267c79793c705fe1e143bf88210f261fac89a93211472225432184e50dae081c1dc82050741225603480631f321b5432d8f8314820e74309485b8d4a1af4420883f0f021fac2a4850b1122250c0a893c712de265c2a3c6b7223d0cbe08a806300d23de43618a15022a018c0348f790d86019c7ad80651e46153c2a3831f065e0cac35e8f8310821e0449e8393278e0f444c9454780c601a42c68f3d01da019479181df0a8e3e0c031806900ca3c8c011921d0daa1b4c42d896b1f32447c272932b274a0444797454780c601a42c68f3d01da019c7ad80651e46035c0118025077225ac7c086b7223e264c9958f2f109e0e742708f691f26188414141158a9e044c0348065022a121c23e93330d3e15a42bc933721ea16348b6816b1142222c35286bd107e1fac2a4850b11210456089858b00d204542ed923124690456089858b0b1a39bc2c285470a9e4ccc34f85690a66222c36688a10d4a2154072806900ce019402c889524b643c48ee846108ba151435e883f022a081c160866124c9225635284810d7a210441f880b0fd644d42dc8637112939be03485db1463458c24091668bb714cc9994547804e008c00c85470a661144226813f0b7b1a7431e92908a8f01a40328547090243b42c692c68a8f162c878858d02d6459a20ac6570c01104e1959250865346d424591b28227044c03480631e0e0ca484e848b090e495c209806300d23c1c032903b213e163482f816b210e1b0c450856b088e222c44a86a50d7a210441f880b0fd644d42de441380d2495c0138019089e172c836432980d2044c73782098b0e4cda089c11308fa120c24080650412422c85386c30b1a418c07291f100ce41ec8458065207e01644458855114211842a2854708ba1af441f8115040e0b0415f90a90daa4242104c06900ce01942c3858b0b1e426c83e904120ca05ac44c82090a721a3c34986970c021b54849836121ad082686990708227018c0338efd00ca3bd4780805926aa3be40ef935b1e1a162c785925709c611e407686c3022611842a2854704120ca4103808f012a3b8c7e58f088653018c0338efd05820acc78786691dfd081e0ef871127921d2499f82068413018c7868f010d86019c77e8209022a3bec404883f0b9616f435e8a30840f077c11f831f02a20e5c1f181f4822b082410386e68227018c0338efd00ca3bd402c885b142a0ca420982bf06564e349d287bd0026044c08a846f0bb6175c9ae441380c64d4478743298bb20b049c687bd08de004c20a8413274a0cbc194935d8d7a1b9c41f535b82de4d5e2a1888aa6ab16342c78f0d08fe3c2a9a8c6d51e054d263df87bd25764e340058156a68f1e143ad825aa667008c00c8142a62b0afca1953098b9611c297cc7810639131e2639336a5e748ec884c47d2469434e013801921a5249e4708926899f06dc2674fd99fb244240da8fe49fb306dc0d88fd8a59f4dbc0aa52c782d6458a858c69d21614b062e386cca53301a403290bf02ca417a90ec06700d2018c7ad82c1057e3e6436a8f829e57190405984de9def009c94c471380ce018c7b080591f464874160871292f3019c0318f6100ca3ca435b86cf0d6a1b4c90e89791f0d3b9e7728ef91dc606cc77b4ee59dca3b9c0da8f2a9dcb06dc0d88ee4a57f202c2e052bd8d9a4ac601380190c72171c22744cf814a133c09b52998c7218bc2514865a4623de2291c6ad0a0621942914469802a00142345287894e114a939c03d00f610fc3d986f4a4e316742dc526785e61022918c481090e48c292cc06500c63ddc0b38f20a4af01a492b90958902121c84a525780d2018c782cf0708f23c1281ac06500c640d292ac0270032171c228524f8fba13d24bcc32b12f148de31f86cca45b019c0328173030642e2862c54321890c8e2068322a45301a4033917ca44b542418a521f90b23cfa90ec06900c63e8c2ec8f96a42743347aa816b2281481e129817d20d1481617e859d1e7e1aac97b51ff8d661b1281ac17b206a47fc780920382da3bd28ffc06500c605dc85ec1631e3940d6032817b00c63c4c77c81671e7105ee0bd818102d605d481a417b82f6) (q (ReplayFast.packedGroup 6 0x7dc22785cb065107de0fb848b0912496a0fbd25d090e49b20acc207022601a40fb915507d2453c0ac8413054209940688019016e01a47468e8284cb104c15080691d1a1b3426684d104c9104e0348e8d01a2006405a80b90b061dda0acc06900763f9406e815908261c0c0518285227a10be00c80250445104e0ac806900ca42fc084812b253200ec38d8137227a1464869867304cb458c243916c82b301a47f28065217e0424033914502564a6401d80d701a2008c0d78fd903560e6c209915d03ce0afc19581590e4e1e9c89e83c507c60be4142829504ca452a209c02303560e6c06b80d100d20fe487c914b280209960338069228a081415c80dd011e0164013801904ca1d8c9fe86e10e0e20ac89e84a7085e1d348b143e9822601a403281f7217e042403391450256081c94c802329220acc37993b726de05648ae83e9035e104c7f28fd921f206ac8a5839b2025104e089820703ee01a41f481af02564a64033914529221bec3be82b304a6039c0688019282202d21f4c06900ca42fc084812b2532019c8a294910dea4d0c38080e70076016409b851907d245b42099163086a10c4052890d1fca452c9fa913c882701a40138019089a129c26580a51fc90fa603484ed090e28c4869913c83ef044c103806900ce0194072817507d2258c209875303be434486d94910df21d241fa81f68ea7081c08980e5007601a4033806510c2478c87a922104a61d4a430c207022605d4072803b00d2019c032848703e21d1c9d5871b00f21a2473e949121a221848ec4e7d80d2019490b90db10c3434c084841f8a3204da209c207022601a409580d110c2104c73e8ec1246215f41af841f220539f62098207090e21844b1811302ea039402c8e7d03be3ab41fc81f10e8e4de4a82883a9d5b21841038413090e3ab40898e7d0212258c0ba803b0256035c0348edf07c63bac28c8581026e076c38b93d526de05648d24eeb8226081c4b18413090e0fa44308ead1cfa042476f83e300d204ac06b80d1004e006417c863b1ed6113408a8e829d5b01a4033802700323ab477591d89cfb01a40328027003239f48768eeba3761dda76fc17501ca00ec03481df27c207bc195874724961c6c8d281370a32434a209c86112c60fa4103811300d2019c032923b23c643d40848edf07c60fe420993e09dbf035c06882f90c7601a476c8e838afa1b32430c963040e044c0ba886092c70fa4103811302ea0394068806900ca00640d781b70362258c87a901d2262077c05a82851d064f4c8d94e83804606ac1cd806500d243d403391e324423a0ca48825328661bcc92893b721f240049004963804606bc0898207090e069c4b14e8380d2008c15982bf0572484487c91ee92c706c40d7806901a200647418fd922563b7c05b4883a9220acc99a468992c601a48c843e9840e044c441868902ea0fa4430857d266d0fa60348019004a0fa474f4883840e044c0ba812b06be21840d7802300d2044c34481a71fb11a260d881af01a2008c00c80b70af6069c0348e83266d081e03480630226081c3448f9711063cf47758f950b22018c0348e4d266d3bae031806900ca3c8c0ef810902c6055c9bc87471c9a034400c80ed03e206bc0db81b11dd63cbc05b80b5053e4a92442c1b71109247e0688019053202d2486c093040a1b7a442c0df0149220e03180690d1216347cb468980c601a40328f2302d2222a103c11300c601a44428f9511063e5c2428f89127a019c03480631eb601947918e4d0256035c0688019004a1b3433792550b8e3dbc29c890d05661a2431984bf09a6081c13e8f931dd6079c0f18f691f063cbc14386d50342247c0d78ef2927b009c00c85791279081e03180691f2a393409580d700b2006401286cd0cde49542e38f6f0a7224340778689094e18cc25f84d304fa3e4c7758f6909c200fc103488380c601a408980651e46220c0b1858d1e79220e03180691ef254ac2bc806300d222147ca8e4d0d9a18e444192b11dee3e242548f92899f00fc06f84ce910b044c031806900ca3c8c2c78f3d02c639340958eef09f6018c03480191f2e155c2a888a1110a161c304890c9f231a4c29e4f6780d2018c7a0cf3b1e8211e479e4f27a1f23cb2787c06500c63c84784c4791e4d3c1e03280631c863c8423c8eef1e4d20be195882e8ea705ac3a94eff8ce64822777c591266d3b7e26894829cdf098c93d4a398b220cbc95e4a25865e4ac48f44a0d8fd21e2418e49f99e02421c240908a93db039c12982b30e16405c379800300f1250e0318e530d9924de03489371286120c4b5c481248d250e91e864b891648ea2edcedb09123b3208aced9090e3b32089c113022a176c325848108fa120c4b589430b0e498a4b5c5db0c9604544b5499f840a4dd24cbc31d13273c442e0496b88fa120c4c5933712d5262e1978ed292d7120c23e84811dbe4af4931464b822604542ed8069004a192c4b584890916496c98491b292d701a49368edb090e25ac92e489585724e4a325c5db022a0194034889521ee163c8b7816b01ca019c8f2898b24ba00f4325807904a619cc173464b80ca01a487b858f22de077c0b580e500ce479406b80d100b2009c37986f90e9207c40fa81af0ce6488c15983eb24a61b540d0926f2266192c0d99269203e12ec24f498b822a01a444a8113004a) (ReplayFast.packedGroup 6 0x187c96e491f859a4a3246bc62f11ad24562ec846891ff0244049883891af23fc04a808f0126235c48a8637145a0a443b887d5096610dc4f148d78c7618dc48f88d7044a024c04a918891af247c31d84bf124e034c13e820f0cde02540478ff70c6e03c446b49278c76247c31b8927044a023c04a8ff6926f0b4406c4927897e18dc47f84a70172007c022804f04fa0b1446bc095011e024c8bf892111f223d446b49219ea2094c8c9491f91fe129c25049158c762482486c20d048d23fe31b88ff0c7227c247fc6390c76023c04989150c5e27cc47ac2911ce21fe246dc8db0ed923ce183835891df04c48f548db900e16ea450c637129218bc4a787f9103e226640391a69127190c445c3d51f01220e1dc8f8090eb0b1c126425b84b63cfc433c80b0eb12186017801d04512156106824a907741e431346dd81ee02ea234c4690db91dde1028a228ec7014c0a2475388764292150c2a11fd6443a3a6c5790a711c863908c8f07062b12390c37d07122a3a389cca91b9604cc5b3470d9c3a10ec7044689824e4caa2edc48b09f1073607881cc8b23011c9544531852a13462e5820f044d13362d78034897f085496c4321857e0c8499e449da2fa094c8c8445d81f20222218c6330b621274312441581fe080417c832f8afa1cca172c273054d0b8634686870d26085c132c2c7049108de14b81f780a202d208ad2c90227008495940758bb2409a02cc06500ea019c02c8115022607dc24190d5090243fc33990df04a6163c861817510cd07de03280631c863ca423d81f71e4105662c181da80eb016408a807502b211f47778065065e39ea0acc07500ca018c02c81151c86081c9588f0680eb016408a80752562045402c815900eb0194787847d090243c202cc11500d208dc132807508fa105402c858d1461016611b811500ea11f42408265082a0b8403391dd0226059402c82e5243619bc2c286cc882b162c11b4075822608dc132807502c6162c2c68f6680eb08dc03a84150d86228220ac265046e0454089812b00d2019c35d88990ad615e429e868f0d26105220fc5050a3d056619781588827077c07590168687088c2e74329863e3f22172c1df01ca0424a48825305661bcc9d5936f26c620d4230845d0e190b861978ed0846f045411b8481090611f41709263127a262c08982e50eee48aa172c06723da059446d42e1822608dc0b2888b022608dc0b281150b1e215423e848300ce016422e82e523be19cc8b482e101ca077c44142e5822a08dc241847d13164ac494d42a1836e06c47ef4237822a08dc089816926ad099619781f6846f045411b826508ba222a132c23700c6099442a8f430542018c08a8fa108f23e3c49e85988543077c03186731ee603ac333871284cb08dc08a811300c6163c7d0847909c63e3c132893d05420d0c19481e705ca3e1a194c10900c601640aa93730e42023c04a800126863bc47ce84c106510d0e0318e5301de1ddc7b942e580ea0b941a180630046078c799911f26550b96150823710e90a86089823700c6163c7d0811500ce3d841958f8708f23e3c49e89790daa04ac03488991286180492a86930a71099603380631ec20acc1608f730cd23e8a11bc0631ca6045408981631e8608dc7c7847905423e8211bc93d2562250a03ac11300c601d411b826502ca05a47bf4265846e045403280631e3a120c8734237822604ac03a903500c6045403282371e3a12042cb91f4846f044c03a8165046e018c089812b00ea40d408a925908f2165c7be423780c601d408981651c9207da03ac075046e163449b407580ea018c11b8f7d022a138c08980651e3a035c06880591e7221540ef80ed04ca4de441d82e50e221d240f881af0362068479642e580c6019c7ab823310cd099603180651e3a077c0338f5700b2008c3a3938d03e20afc15c81af03623dd47938f64846f163c031806500ea3c7408a8f3926b6162c7bf41f7a562056649e86cc80eb056403a886682b30454240811300d2019c00c802502b207dc49b92f31d8a4744a48919f241a434c2e5853126ce089a0fbc11302b2045423e806703ee472ca488efe83ef044c01d815900f2009c00c832f256219cc49385cb23d2113a0acc15903ee08dc49b832f004e006425f844d089e14c4960423782260454240806521ca042403391d1126e1bd49a1803b00b2009c00c9241082224348cf91f721a6172c28c8531089e04dc0d7891f2226136a0fbc1590b1e1bcc9b786f5022600ec08a848300ce019402c8855046e28e48ad90e723a64a4c41d81df0212490c273841103ed08de089806510aa1bcc9b786f5022a120401d806700b2456487291d11076077c084815708b211740fbc1f70dbd081e2c886cc83ef08dc3854159822a11f403391cb090248d437d877d0de61f2c9b180d700d2018c01286670ce6224c90484eb0bb20adc12982e52726192414290f323e5045613281f702b20454103432981a2009c00c80b7089a06bc20f4115822a01a42188413065110c6034802700324ac4512844f0cce18242e585c325261a2431288f311de240c47a88ff215612549344413803200941f4c5cb045109962c6815883ef081c034815904ca16340fb426580d20994150c66d253909962cb85da822b01a43378265065e19cc08a4265a50a19cc13285930eed099603480270032)))) (q (q (ReplayFast.packedGroup 6 0x2bcaa1fd1c70a4950f69cd877ea4cb0544932543b8cb24b9c95f80d8a4330bf41b490d2a3573c448524f8b886e01dc8d5921928b23e2a932d2650ae121be35786c506c621baa1accf11b0e3244356850b05fa542489a46f18de22022a19cd891b3e449621d8503224a1d4a934c31724d2152a915c307245623ca0d2c02f034950c617e94298dce20248d354278d5a508e17e9508894b0274252452382a2148aa0cc2fd06d204c418b52018a024802a0bc2fd0d5a2032a08c19103a9503e7ed93e9005e0c3c914540785f60ec2994d32906f60d941bc8a66a807167c30953fd85224fe48d3512fa25e48a29fcc77310254fde34d80cc90cf219c12e53f581f2076a9f8c2d126154fbe3c0872aa7cb08d42ef5265a4ca152a576caed26814f8e4d18610a7bf00cc28b53dd8a4a4f5e79e90a4896312542585135958e33c41b490f29e0f125421d841f1e0e1f940c88821226a0ed29e9c6af21114f2e91483b5005e4f2a9e7c42529094f2e019851704354ec621d841f24c33cf42e05019886a498c93084ab2031476e17e850523b54eb60ea81d7009a050a9d4c6b50dad4e7e249842d09a94e760c89388a7374bfc2b8519385fa464a4f0c05913c14e6619f83aea1a704c4869529987b64a62978c3d125e14e4e21a92d4a5e7083c979538b8d221b5a0ecc1d503b203cc05c53898a0a4a0a9c3c01f006611329c2cd7b086a362287fd38506e243fa9c2cb9f070e31a268ec6a70d463472390c721195e2b841bd8d82a6ff0df41c08a6aa6ef0de453d5371a0262a245468371153d4d9e1be838117b521fe02c887e84eb0164499421f804a087c13a80d8a6c302640159228a0274c049849012a6b7439c8e98f7f241e456c417922ea6af057c1ab53558d4e1a9463853518132026c1d95345a66600d40d2c1a524514b7693d81a502be4b72999c30d061e00d2105c09904154ca6994836906fe2eda994caa106ce29aa98cc6a70d4a33d2978c3b30762026c34892f0a6130df4984530d87a2100a984c36506f62aca809d01319fd4c061b5838306fa2a8297cd34109b94bce162827ca5e30f4497883b325db0b4436b52dd860e0f6c35b922b06c1249e1d789270d3104de09b934503e14b6620d84a2a58f160485852bf83f2101295ec6372a454aa62808536a5331acc183928d875e0ec425f81a513214a260c8927b860e0f6c1d8526f860e0f6c1d752698f021fb2932c7ef0ff9496602680b4a4af4afc42052558c72548a929ceff1b6d49466d790a91a5d492e33f831aa48f00c4010813c8b5f1ae42d78698a45712fc1d75229876a0ec4167827ca4471a9c910c98d062948761b583811785486e0a890c8a4031e0c403831b240216fa90bcb0124230bf4096836925da06fa906d2890d79482602a844ea40310b4095853ca3ef411418e51f58db2366a1a1c637068547ce2858c4c90a718ec429513da27a469a8f8c43911ce44968928810a26310ec89851ef8a06389a8f4c5832651477621d8f06a3af0da458251bd848e18028ddc43b0872370a8d2c1310a41464e1b383148f5b201c3d6516d80ae114273fc43b1cfd429e85387e50a3d459e019827ca2c713ec250515d81e602d28acc37d17c1453e36c8d971b3233cc17e914b86d6487a89ecf11215144d612f8750a267475c29351318266409c852512b887616e288fc7852227203c79f510f85fa5424760510385fa1aac37350ff86ee2a324e7c059139d43ce17e8314a1cb3c4418e50db8b3e411286bc133063a390c3c3842d0e7e137c04f81c0a1a7475c47750d183220eda85fc7e90e5e0622855d04521530bf41b28314919712cc46585bea14f203c85250918966232c85250798b3e0bf41b5886e90b30dac42c8752a0db0bf41b5831495db109c57650578c0e37921a1c03300420d0a82ac0a10965411e18383cd07610d0e214841b068540fe22685cea077016445d5035809e02da813c81110261e243f3901d063539f61be8e7ca03b1a04292501386ce2f925f1c37d07022f8a804c43b25a5400621084a29fd71b644a94fe58a0a140c7104ef79dee1c8a7efc36b07022f1a7d1c81f1f3b201c8524f9b93ce25fc1b280589f3333947c9c6d919393e0e018802102853dd601082289edf471c28f4f6b86fa0dac67c4f6987323a627b3c7610ce93d962bd95229ea34c649c14f3d8fce2042799c9a30ae93cbe35a86009e5b0d6c795c11f034d3c9e42087810fc20c5c34085209e3306441d84f0fa5f22102783c5050e464c0428f4a4f826604c45274eff86f20df460a4ef7a61a2de2779c383070229e2778c83926324efa777c80d103e185a775c43925a93b7e230909e9d830d944a34eaf8f3a0e92756ceaf0b7539f61b58cfc9cf70dac1c1838114cd390e50685269473085416682828f9f13a43e749ef8afa27ba518c0df29a1067e0f2819e832b07940ca45db81d2176a512c6c72379288e07490549403095482349f3811e3c62174c0ef05d10f2e15d83ca8dd303a437449e38d2a0ec2172c63505c9238612a88e090e30d8c438498b871228024bcc0e326fd258e16490e8853f15f414f4433807e10ca4a7c0e32011126e273849a909b0af4426484580722112298c0570a6108de07a8236910b00fc44249438b063caa463c635118d24f608f815e87e703cc1f9482b81ba20aa48ec63112390b862f382e0924f) (q (ReplayFast.packedGroup 6 0x1a5434b813b0a6610ac99943a9843e15f41d48e7d0b1a075273ec21f061a1a44a46827d06621a7c066856925ba404c1c9940f027608ac73e86d5094241e210fc3310d3e03342b4857d25ba404c1c987ef281e1b347cd83af097e087c2c681db269e432429e9475214543260289139089e034c8b350a38d1e1b5c3328d88843f1a7c066936109421e4423a858b075e12fc1d8857d25ba503c366813b0a5614cc0e4947d0d1a10ac9a2820f043e036c337919d012a43248bd918d1fe2465c8cf919900ba079c15984ad09c21e8a7cdc3310d3e03342be92dd281e3e6c2c681d507561b54250856920260e4c1128e7d20f346148d1860f23393e6e2b4857d25ba1fbc1ee8f3d0d3e1b3409d852b0b1a1b4c851912f03924b2433781049e7b13fc8514f078066521273ecd391c62486c5834dad8b3e18426c4cf4b219245ec8c69197105e44ea520c3d1075d279e24a8dfe92df01644f34331866221660fe857d10b21a2c348896f0d99256e2818c0290b3229c0fe83d1075e1014177827d004a4b9a198c33112b60c1c624895b060e1a2c17d83310b3e290436c80cd1b5a21642828f8b1e7a33c242cccf710b236226d6cc9718d2324428286a7224d256e1988d211b5a256c624c6d9193a33f473e82fd2445256e36c8d2126c238942828f071ede3e2c4ad8c4919e13e2e2cf945c9edf32444968c489c4b325c83c8cf69be30bf443c4dad866229048fa4d218d6e0f6c9464a418662167c36c8a409893033431c8685291a5242520cc931b2a364c352850b244a4b746794a1590821af2418c3db1f01148e28285031b3d0cc62be83310d161a4429186cd106207f44b7497f887636b24b7c3d1080a199436b48318d16033418382fb12fe20c450a8e0b1c7634e46db843b12dd28562cf8a150a0a167c4a9843b1f1520c665e8ce518f6336c21d859f0a0a20c43568cd292ff25fc6644a159c4e140c928497f9c26387c6908d9d1c2e142ca4945238afa548c291857d2a460c3c4bf93ad0752245a4bfc3070d22163484448f1826223c24b7d0a9238e107a27bd3d909ed254e9eb841e8fdf3e6c4a947538d5a1d4a3c7d3f905251d4e2cf94308a4707f41e884050cca4c2a198c1a526c215f419881fd25e20f4496e8405075e0b1413e801f004a00cc28b8c490a46442c0a181da8a4706440fe80d9268202b4a3d8159085a04ac29194810ae21ff43f1841f1c26285469045239c2e389c697852315fd0cc63a986af0d6e25fc4b7948106623dbc7098e1f1b3a524c69043318d5e25fc4b78a4106611b4679f93f911550cc635794810d6e06949f486b51c26387c6ce8df71a42387424a94450662064494187fd100e3cfa198c6b50d5e387435b8d211c3e1a841d89229076a0ee4368803304be128c3a88af3103e05443c787ef0a9a43f42ec833092df1abc4b7497f8d0a03323a9c97f0ea625bca408df11c4a4b747b7d0e11b6e382c69c843b1ede42a2870c59f1e0e3e2e6c88dff28463452712ce131c3e36742cf942325ba34826f8c97f0ea625bc5208cc89b5b10e46e24a41997a3c1c7cc4a15a8922bca4b7ce3b1c2e389c8928e0490cf46c43f247538ea6112c250886712de141428591f31c222904574496f8d364f2c0c892991fb612844b78a152376147c616d39b0fbd285634d93cb03223c1c2b887fd100e4a6450a8dbb15e310e42e04a158ae21ff43f1841f08723404a248ad492df112c94c8af1185a112c94c85710ffa201c4b78a41289234446818a15177929066f88dc717f2285624a82dd1f1525be5718ad7112310dc2e0486790ce14142858d9290cf112c34d93cb03224a647ed84a110ce224467e8da50d5a499456848919e0e47c2433cd8515e233cc6c98d77092a10dca4590ee8ea728542be844b291a1a6c9e592991fb64d844488dad0f62287c2cc8a410a0638946918c531ba637e457a8c0306de0b7403b88670ea522464b7889113ae0dbc02c4dad8afa1ec450f85991482313467fd2610a3d313621d94829483383468c8df31b922bac21b836f02a21b0c8704a15a86636b24bfd36127ee509ca4080cd0d8e313467f92dd291a5244520897f142a524e2cf9422a92313ec06c948f815a266aa46c3dd0cb21b5aa11c6ad284642a267fd427290203343638c4d1b3a36dc6d3859f25ba33fc35682fd106210e46c14c4d8afa33244a98c9f185213ec62681910ae21ff43ff87e30ede107c21684df013e22ac5d954279c76385c713859f0a06336c96e92519a5e509c9284c4d87620ed496f903c98931a6c357947c985b30b46268c3b189210dc24a8a8102a243ba578ce111a3e1ab49328af0a3e347c46ba548b82a22b22a44ca1f0b31520e21c8dbca86750cc6ca4f9b9f3627128f9c50523e55206282850b1c2551fe02c89a4a8fb249c36b52ed87ba4bb41d7547b8afa508426b80ad01b151de2c085389347268c941521da43a31d41bb8a98a8eb083c98d54738d020c528d5d1ab062951c69738408a8df1844a36c9a30ae516b61ca8400899b16b4266545d8d4e5172954c42d255151ae3408570a4570f6c35b922aa6e336bc1bc8c0ea027404c9b8898b193d51a6249856ea8cf4bdc79f5465a7b213ca79ec43b0ea63cf420f54618cee16ea7d1cfa32805517617e836b26b9515e41f86bca44b0bf41b59224a8971fac41f54498d5a4992a22c37106de) (ReplayFast.packedGroup 6 0x4dc41ee8cfd19d615242cc854f0ad2343468f87c79a621fb499086071a6915262bc857d1a3e2d242aa81ed261d12462c58d0d0f5a2ac46948559041234e435284ed02c2503c3c88d3508ea34b4230850b22de43dc2a4816b0fe21f1c248540f89fe25f44bd937126b5082634d8208a7f31ad432f86d6a7b3142c0cb8570a7af04cc9e353cb80aa11329dcc1b1095245da698c7e10ff64f2c696841f0ade10b421a84390926344c9dc8d30a79715ec28f84351a254eb6a38939b86c61af29bfd32725d64f1a1d9c6d705a24bb41d98965824a069a3d6c9650b1225f44bd87ad0dae393c0ff8cfd0db234e4617c69b122e1b323d6c58d0b1e25944be897b0daa258c7b1867519fa18dc6988c2f06c61b6469c86071a6a1eb45e34c2f8d8a4e6a3d6c58f03d225f44bd83b90daa258c7b1867519fa18ec61782dd1e7e1eb41fb4f6383fe4dc24b2c6af1a724d6c9bf8d290d5e34e4558855b03fa2d240ff86b51a6a1a844be897b0b1e163436780d905de214c33a8c2f0c7218dc2008d13094202ec6988f6306c602844b2539b8db234e29bfc1ff12fa25ec9b8530f8a0a04bc290930f264d100e36b840308024dde16590e8a6e30f5c06c536787ae1b5c16593c2a6c307fc202535b8db233f29a2c2ad05560bac141491f8c4e247c3005215812e027426e41298d1e1a44094516181e202e25f2cbe5242a0fc48b0531b84c64e0a980c6d912dd4b762ad856313a94b362b0855d15b14ac62fd8698a53307f41af528d8a0a1492932c5152655495e0ed81d70232418289ac05502854326185932a9edf16a481f41d983b244d47b790c8a4a70ddc5355251a6e2336a924cc9707022f7a8fcc65523f219d285ec26305153ce60bd8f39217a3c02247c077091d490e13193bf245f26543095229992210d464752238c6e1a74741521b888a144c29e520f8ca2189a81fc637207d47be04e91eea31746547fc82872315483606780d505f147e616282cb0c4d47d613183a092f301044bc4c7b86e60dfc63d51f38cd2189a8f8c2631de1279e71389e71c6147be20d80348b4f128c2d3841b0b9d40fe00f8033207d3ca679490651e1a05ac82051bb8212055a8d0c2f305593ca67a18f2902ea430a7a1c16302ca3d0a8cbc39524cd459e3338598a2b70bcc1538405191b0b3c1414c29991a30a2133c60f04cd109e213849e86bb057c1ae513b85a6092289acf6f151a0e2c5d0512f85ba49d2893d48123de385a849c05911c223b24c5c98b2125449635c90eb0d311f3e30787ce91c33d2c470917aa217494c67250ffa6ce324c1c38ba6a1fb0d74878c1230d313236646826319c943ae18490eaa1df0144a6c50eda8964c82875c30b0069439e02c88eca1c70b5412449ed80be27b2870c58124fa00d409c8538980330046ce50af816642ba4c5c98b21d53e1e917920f07d6456a5f2c3e507ce454a4c5c1651f0d07660ec8be513164dda5f2cbe506fe2b4a864c98b070e2992851d0a306da0dbc53d50a395660e145e4507987120dc41c38a66980330041bc8cc8a0274ca45cf8ba106de29927cdc57d2a453e6608d811d0d310d6618583589edf0e0c9bf4195840a0652790c0ab03ad27be50f80d9015627ba73ec39926ad389605582a89c2718d42d282731c23194c3134d8fa60243fa6c4c3cf01b1348631a8e8298a702ac17882a88fdf314c61f8559150912963f784a50abe154456547ef9b2635dc2ac8ac88ccb1fbc2a987ef0ac22b2a215c42b0aa6158457a44a5958a15546bc442b95d6156c706421f8cca10ac2af85551bb507ee0d2854f0afa13ec2cc80cd0d1607ec34284fb0c725234252821f038a4aba64fc55d0ac62ba2489c6d91af1216642c855d0aa6376242ccdcf0aae38423f7cd770aae364a1dac5510abe2a5210fc3b12452087c1da46659c262bcc2ac8dd088572b842a88afa875f264c18a43a9a1e23c8424090ec86630d9c1b48a7a834b21641d48307034a0cc434f940f019a199498086d926320ebc6c08d8f086e495c35e43af8db24c64a0786bb0726167c2508e25085650d487183af1af233bc0a88ac48ccb43fc35d83930db23e6464b8c69151a325421584a10cc70544871442b8b3e1254a1a43afa41a23921d4c33107521a7c06681a51a424c0436c93190d7a21044058781226a0ebc4488d80875f167c4728df119dd0ea60d293611a424d5435d90ff0d7a210440586d91f323dbc647859f11c90c3602c8912843f009481e41d9993e262c54f41a586621a7c2be86cd043e07640d286970d220c3429c948d0dae09f433183a9076506962be869f0d9a076448b81a507620ebc69093e9097e10ac34785390a6e070c1c990130b3219c494a935a88570ebc9b0857d291a1b5c13e8663004a52220ecc69f019a0f6c9e981d9061e0e9c9f486d5094219920ecc3dd0afa1a7c36693610856076429c87ef0386166495887b08fdf1b4c89741d988560f6c0d293e90d3e4f4c06685130a5e128c36a81d9075619961c9901321ce492492191f90c1e34e47188151160d07662be9229003e0762215c57d07b64d841ee85370a7e1a3c8448393202610ac0e185990fde1ec2215d2cd23410ea60e18598843f15f4198869f0d9a15a496e940f0fde0e4c80980cd043e1a44186948d04fa0ea43c886d70766093c23a858d0cca0264250842b03b64d3c98d8d888857))) (q (ReplayFast.packedGroup 6 0xcc0108a249e730144a714b778d921a7434f844b00ae136c20d8450905713b426f8e5f1d9a400441584ab1d9d2cce34f814104020e640ec8e8902ea39a226cd01709b2004c235461594ba2ddc0988b3282f7141430a856e82ef04940d5416782f63ce40bb8ef902ce3c4aa8ec4bd1f8d546e36c89a6aa33167c912c6a7244944a60cb9128aa2b028409981c0aa27140c2a98520a42b18f490a50518a0a04bc29042a1854241424e1c6d9200e270a90ac57f088e48523bcc09701361de2a88c01b005608a29f1c49527c615baa87c2bb0f59543632092909fa7027404d8fd2a203028425a504b8a16440a821c0970136412c1544935926a410a7f0cfe1220206d4829550b83da04b4829504b812e006c04d802b0c7e08a41524fd9a77e525c85e4f479fb2412a774c09701363d1c77482871e91541e06a801707c1420604d8099210154162998450aa074d4422b5347a68e0c62a80c63b2a453e462bf84471f2220d2172c27305ca53f615580f5016d08862d482211069516e1ba8b08a59b120474f4e978db22a3273ac3df01b139161c08a7496f73a8c3398e96966f19fc18a417f8d364b340bf816902f205f459b8e891cea39141cc8395068206642024b3788ba4b340be817902fe04ac34d8e49073253f49668b370ac2158c34f8b7b025a328a5bdc69f16c12cde0be817902fe2cdc095869b29fa0e647448e4928b63a6259bcb3716f553f60fe9299269e3912966c69b259a2beaa7dc057045253e60198450a59b1a7c9668ae8a89b513469854f5a5ee16e259bc69b0ac204c40978b36a9e71c0444254f18982114aa77c4cb0be553b62ce9102a377079c8dd54eb81d2197aa74c20f2691539e0998b6ca9cb1b6433254e38d3a1a7ca694b7b8d361a7c6648af3025a2deaa70cb7b02622cdaa37c69b160a04c46714d2d808634b2945c6b906c13ccea378495251619f4799546f892a51baa6fc2ff074b098c1d254dd8c6a16ac31354db84e609e411353e58d564f92a6cc3ad24fe249aa6bc2fd0d5608d41b383150bbe20543bf54d58232069aa68c0ab0559118e34f8462a99f0d9c6f84eb58c023ad41a586989d6b0b4c75a54cd87a21002a65c3b90741246e321891aa98f3d4c24191b2a987007ca9854c1809a02f2a5fc04d006a04e405e54bb8afe111c29b54b78ebe4c2a09bc10903be04da8b0c57d034d011602291608de314142cf843b0b72125437852f580aa14da883d2d30a064bd2444c50b111125062d58940826b13ec09a43c38ca20f0a48ac4eb122941961688282a0bf15fc29f4fe382c20f4c7c04fd79fae06d40d88fe29faf3f5c0db9106a097412c7dc50519f7e41440d99064a09341240d9905ca097417c0d9904a93cb183c4f248bf917e0362a59c25321a93c6e78d818302d6437a78dd4b71e3533f6a59818319f952de0b78f72a9673d540b78f14a95709341248347042d17362bc85cca95300b422754a58cda16620abc039014504460888156a947086c13d52218aae1a941c09220a93f0854a2852db84364b6aa4dc44f006204f22b3c5430acd524e01c807aa9231a9c3528d04a40702845434bf5803a522a0bbc17724052e765fa80a11739480e0f4817b24063ce2a45c031089d520e019803106221072a40c16302da3ecaa3ed2950b3151ee4458016a89718d47cd5375842a0b341234143808e050a007c00f002a4dd2a24c2e1227e173aa22c47f09e5344e3188d12a86b18ec153543385aa0932a18d43119e20df4636543186e20dac64854278266251aa0ec2fd06d6434aa07c4e109e94eb6199833703ce055a9cdc72f0fd14dce3199522a6b7097c9c1534980ae47ba907c0ef09e945de0e481a6a2df016ca0e48d98136025c15288d8a05317c494b4fdf89c6150c8144d3581360b3406c4d3189ce104423545a3891212b42d1421d84fe09ec10e86248e3300ec38c4d2d881a11ec28e843c9a53008424f4d138b4a189a3e2c7e10f8933f60b590cc99d7039c03e454b8b56288a287c1090a1e152a51dc2ff0dcd28de79885e0944718d451b497d894218e48b184ee92f717f487142e9856e0ba21e5c1e507952506317920e906b18f451d443381be10ca3e3c09512811eb602e9372873f07841cf447789c211da26cc05d2691135e26c86cb09ad197e243803d00f50c4e0b58a2309024aec41a801300060c4a178c2f105d603622a4c6a50d7912463d685491a7212444be897b0db233f41e892e889231eb42488d2d0a9234e4675865f1a3e15e42cc8d290a9e1f1c3fe850b0d4a15c40c88197169207540958c791fbe2ac64c693c68f8f1a944be897b10861b649d68cfc8cbf34b469485491a724d6c2818ab10a9234e42b0865f11de31e232fc5491a721a9467587ad12fa25ec3ef87e725fe15c40c8819716924ba43d6857d03ae21242a48d3912fa25ec9b880f5273610222a4c5490cbe15a468f84911a1a34a4281854f0f8d197e2488ab10f5a25f44bd85990af215f42bd8d2d1a3e2d246898d2901b2142c2aa812f0a421f7c3f492ff0e8215c42b78191032e33ac32f8cfd03da45dc25581c08cbf0f4420282f125e11526357849115621eb46968d2922de1b54165865f0b3215f41d98ceb080a152467e465fa2de197c69a8d291a5a142c248854f0ad2343468f8d310fda4c828b7cd291a5a142c069849115621eb44be897b2616) (q (ReplayFast.packedGroup 6 0x3a4076953eaa9b4a5c7db554b80f6001c23655498cce3f02aa3c0e72a8b19cc7d8554384360a0aaa0c0eb01ce54fe7d4845d1dc554f62f88248aa7715e429e55399f7254de2e88474aa6b13ac2748fb929623eeaa99c31f048d54c63398fbca85713842078498a25b17441668faf058e3ec416a8fc100ba0abca15912ca3fb079c02e832b23fa4e349d293af002208fa8fec00b001a47f275fc2d31f5a3afc7d5534d855e0b1c1648fad1f6a0814195823f269a3a3aa97d29f1dc554b61f5870b0e864f243d3831f068a105ca5a8fa507363e9c0b587ad1502041c8f9550f83be07847d2834f1f6943c609090f09e0f3c1c12454f19f763aec7dc549f8daa3f02a09c16b1f1d503e18f834f1d1e3e929eac5f129094eee00d80cf253d4e9e03180fb01b14d6618f833f069e3e94a409364a50f12042418fbd0b163efa931c39b23e706bc0d5516b83c20ad438550a187ce078404982bb0e223f0c3d281af296a0f147d3839b035540fe04982bb271940ae19c84e309c213947dc8fbb1f8217ac75d4fe7883a3f9a811c3e503ce405e7d983451f49400649e8fa69f934ed47d54fa1855e0ac415982b71f5e3eb4a4f8fc09f1f4fa47d24f8783323ec27b4c0e900f93b8624084791dc652b47db4ed58c4212823e5c0ef0f961f5c27594128ed30af43b4499f8126267a767c31f1d8f3ebc7e48fa69d8b094c7d58ee31d873afca578fbc9d7f3acc75bd3b51dc53ace07782c104a6120448a4eab896e4b62753ce550d993a868a88fae909b13ac2ec846d0f824cfc232884c9d27176420684eb08dd17a650893c48bc717a42f14e918156076a468c63911a1397672e8f8f0902498a72ec47908fa3e821c4ce5d07120e0c1bd8d90871332441c48cbc9d1716742f04b1f82e605f40c1902a950303949d34a4994922a0458f813116352a06096812f183d29265408a49026629f2744c50b27c53a1e2ce93e29cf3160c26a4be597ca3e1a72ecae715220df45634b7ba11e42625bbcb77214212b47de4b77895e12a47dd47cf81d2408c3e744538066086481f8452944b138c9dd497b8d3a0834114482b92f617f4783404980920bcc72482f501110bb6049950e8163072c14b40498d3a1a6c31d80b116ee012427682ed090e19a4415860a85db02c41798e5d009202c45bb8295144a1a74a88952f05ea0bb417982851cf22dec2578e738d3639ca5bdc0e90d361a7c8b5839903b241845bd4e7981d21a7434d869f00ae114c253916b0732076489a8b7baa5a05949ac8e78809302c45bb82950c76405c024470381ba45aa024c04916ee0a5405886c90d3a1a6c31d860b0ce619a42e889411056399475b84df1dc211f415e87031db1012605880490ce63992024c2f32a5e01245bb8e87050a03745bd916a9d0f1a6c34f839903b24184a968ec502fa165c7634b7b81620bcc5bd8e5d8d360e640ec8e5c96f7129c0588b77052a289434d82f316f6128c72b84ad1ce70e640ec8ebe9caf1a6c1cc81d91d852dee14a86870c7647ca5bbc2f316671a6c1cc81d91d31250e2078e56816302c4034804905da17e2058c66901610a5e026814481632ddc14e8e9f0902138c05882971d2a3a9c4a18b331d42183c2088e73094e2dec27a4e738d3a1a7c2254b3380a21a7434f8e8892870a7414b8e951d4e18ec343862716ee3a7c24084e309da02c404b80490d360bd417682f31d3a103472b8ea121d2009c0338e93094617644a18b330645395e25487cf0c1e2dee3ec87cd09312dde14e884585b22dea058c29d05b203a45bd404985da0bcc02480e501ba3a1c9ea8e5680931a7434d863b0ce6012405886690c16211414e8e9d1d463ce496648458d921a7434f882b1d3a3a8c225848109b652c474f482b8d921a1c142829516ee189c76884df1d663b5424082bd1d9a20ac2f890010dfe3aac76793b7040a099a058c0490ce654bc34e869f05da0bcc14280b11d463b4474893d5052a015ca9a8e65144a4a1c8b540b1809254bc34f82f3050a02c47398f691d16397ca9a8845035e06dc3b18e6c9ed31a7402b8229004a54ca76ec60d268139ce34f8e871d3a39647398845035e06dc7338e9b80aa0512058c0490d3a1a7c14e8e9d00a202c4744c41b29e102c6024829d1d3a0bcc7438e732a5e1a7c75080b100f600eca9840b189c21a7434f86fd0fba13d4253844a809319cc179842d007a3a24024829d1d46121c739807b27561bf43ed80b10f9e3a82058c2f3053a39cc03d86f328c63a8c14b8e952a5e1a7c31d87dd1dba129c4a180b109ea05140d384e51cce3a0475394a10daa0e7474d4edd8d0e47cc2504e738d363da2024c2f30ce63a2401e842d2a5e1b2431d84df0092399472c8487052a54d4512807b0dfa1f743e7849f1cc51f3e254940e809354bc34e869b05e60a14024848708fa182c3348ea31dc23b642e882951d6e250415e8703a0021f3c76e4049807a1a6c7398ea300921c0c9d5807b1ed306047b44e73807a1a7ca9a807b108a1bd40d781b70e021d8c0248e72aa6b1a7c0ba90612a593a2634d839903b23a223e7c40f095a1f3aa99c69d05ea18ec3b094410557025ca8882aaaa6344d4733552f804600a43b0552d8d360e640ec8e68aa5329945378133148d116e074845aaa4335f4a71c6d91bd1405e34e869f055628948b64e498d360e640ec8e48944b) (ReplayFast.packedGroup 6 0x78c04880c1020e1eb437194812a7d067e01793d10122017c7d281e3018204a4169956900ba17147dc86731f7a138c38892bb281e4d642a18fa9032b16347df4129864217442f385ed032a17147dc8fc109d6017c0c881291f4a078c04880c1020e00c400e8023005200bc72a93a50a863efc0cf8fb127a20c2c892835b24fa54aa0cfc05f1f4a17447da85ed1f82179c0ca805d0b8a3ee427581e3018202449e488050ada3ebc251839b033e28e2251c5c51f72017c7d2809103c6041c06093a50a863efc02e84a28adb17147dc805f1f4a02440f1810701824e942a18fbf00ba0e74251c39f08e716347d441958b8a3ee47e084eb00be3e940f1809100ba0304018831f032a3ec4aa0937527923ebc402883b26823eec307864e88cb0b241678fb11f5e5504129899e87cf4b2477143e59f6a40f47d743cb80be3e9401180290ebe040c7da943706563eb21aac03d2a9e1f3c27a8fbb094e4b1203ec35500f90f1e1298ceb06ab001411c4195858e00bca994085a74a01c618f824a80bf00c4042805f290a3ee202fc19500e23f0416a8fad00be0b447d7801d01a60b2c7d8901b065b094ca97405f832a01c47e082d51f5a017c08f8fa705ae3ed41688faf073a08141658fb12a820cb404880c100621d3c9d79397271a09ac273860d28a102160388fc102460484ab04071865a065408f8fa70122048c09080c11caa02147d882c706aa01c41e392b71f710f1e7d6805f09d64fcc03ad54f2a6101c61aa874f032a02147d882c71f5a017c08f8fa705923ed41628faf073a081409083b7065a024406094f127e611cc7dc85d900ea06647718071157d0d5608f8fa7032a02147d882c91f6a0b147d7839d058e3eb410280c100624e5c135860d2ac502160918121006239540428fad06aa3ee42ff948486ab047c7d38195010a3eb41698fb5059a3ebc1ce832d2a82024406083551dc6016c27587110f4a55647d983e5078d0d560ca80d327fd02160ca80d3003a0d541298ec51dc602147dc43bd9d863eaa1aac0310bee5504196811f1f4e0244060803125663ee42ec83bc865b0654069811f1f4e048c09080c10062008c01480bf03ba07947d48fb5294e11744b182d31f823b8c7d88fad04a60f9c7dc89151d66120c7de85971f7d06560ca85c51f7106561968fc1032a00a401180d901b60d547d6811f1f4e03042ec84eb08ca3ea40ee83ca88cb036c22e83391dc2245477143e79caa4ae21e5c091077b119499e4195824604840188e55032a4ae47dc41958052008c06c80db032a3ed41aa8fad00be047c7d38091018200c41968fc10bb23b142758fb1274e258c0818ee31f523ef40ee93c90dd220147dd8edd0c9d0cb60ca83278daa3ed2190d54f1f7a0c84aa38ee2864311747d480eb1f0d067e3068648832b0c8409181211caa178c014802301b20c84ab4811f1f4e0d547d68031094606547dd85f52681065601883212ad2047c7d380c103ca0d547d6805f0242048c014802301b2128c1de87a526d20ee4083802f1caa06541f38faf0d9e0e740cf83cb0d32068c1e3832d064e166c2b6880d0e7a0fbc0e0419580be395430686cf0d32187c0ca45f580be18343108195832a3eba251d4851f72138c7de84a309ce3eea251c4fd0ca6128a1dec3212ad2047c7d381e506aa3eb402f8091024604840608e550e2217d427184e11f723eec1de8eba8beb03041aa8fad2ad200a401180d90ef63ef419c945501fa3ea47d8934b1dc50d2636786988643008c01492b11f8217d41aa8fad023e3e9c04881e529e200c4a428fb90bb20d247d983211d8a09547d58fb121b35164771434982c20d547d685d900be047c7d38091018207949e4933f0772048c090801d005e395418f83490eee4cf434c8faf1d8a40c47d58fb10b4a536c86c54f189d613a4a7845f58bea1ae40b045f59f82047c7d381e507720d547d6805f024604840608031005e395434c85ab07ce3ebc102839d0bea09acab1c60f28a34d047dd45f789d64acc7dc45f5812203049cb93f309d613a47dc92c31f750f9e1d8828286ab047c7d38091024604840608e552ac60c7c1aa834f068a1a647da8fb303ca17dc7dc80612ace17d42d58fc128a228e42758faf2ad24f243d394b507c60f941f38fb1082a3ea2ab4c02300524ac606d80d88bef558c09081231caa0d5434c802f0bee09222ffc5f70bfe1a62060c0c125623f02ab3c02f04910306aaf82af005e091c15e8faf056e3ec41618fb50b8a3ee4aaf80cb01820abc017834f067e3e947d982490ba2559c0cc8ee2aacf05c41918fb72acb14c47d55563805e091aa28c30b023e0d3c1d852b1aabe0abc01794508beb17d495855619caa178aaafcfad05830afc7da82c1293d4f560af8fa4906f139427584e91f7a3ee47dd809d106d3a8616a8fab0bda4482415c1e727560174aa7903f1f5e1bcc005870b057e3eb42f691508027079c02e954f02d61ca49ea86f327561ee49b781550016004caae8fc110563ee4271882d207e174475053d5aa9e395432f8fb7083a01ec24093d51f711ca60f3805d2a9e0004003800302aa3eac3949379227e1f0c2e8882d1f7217f47e0955d89ca0b0c9c6555b9f6a40060f38fa503ca4002675c25319d555661a28160aaaf03940c1807a84cf0af41335555a2a23eb2aa9d33f0eed55463348fc0aa9f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x53fa03ec18101ca0c7c02d800f04623ec4163823d1f66428441b807d1f823ef427184e11f723eec2fe8eba85db3eac2f6913e847b08c47d882c70302543c072831f00ce0d140ad8fa51f7a01f4176945f204101f608182c7106e50dc03e8fc084630aec04981812a1e039418f806700b6003c16c82311f560d14a96820d1f4a08f41a4807b06263edc02b832c8693019c0078037007a3edc196d1ef20523eec2738fb8847b0fac379823d0f3e0c861cd8416862711f4132d41b1f7108f600786f30df21e7c3a494b5150247cc7d342319f623ecc1f8825703d20ee42038a6a830305ac0c09016832b44fc7d5415b863e0d1419f834706763e940098fb48253036c27c40c189d63efc15b9541090603047d78093024e3eb47628914824f3efc24193ed10aa3ed41a28fa520fe150c0f384d881830adcaa080c122a23b147d641078b4a173a060c483122a5552038c1e100e102fe20c942c810b0b542f6896880eb0b1c123834f1f4a0cfc7d98171010a3ee412485d10bda3f0441b807506450216163953c80e30fac0fa405f9f523b8c038805f0cd63ec2038c07d00e20b2ca2a407d805a02747dd84e7285a3ee202fc06700be3eb2038cfa91dc63ec402f8ea11f5901b64868faa80bf20bc193400f9caa00c42e28fb900e23e9c0928127001e13ac2738fc11f764d0430e8348801f01c47d3805f1f4a03040838023005201b403e800f1f8204a406c80851f7a0ce4a2f80fd1f523ec4771816b0825021604280bf1f5102160ad807d001e3f04094956900da02147d685c51f72017c7d2805d0182008c014845d26ee3b847718fb12a4e06543e087c3267e1bf41e3814d00fd06562e28fb91dc2003c7e0806d0cc200c4698846b1f76103424f8fb7097a3a9a0adc00f1f8202147d68023005202fc7d4845d26ee3b8c1298fb0817f01f4ab4806d0b8a3ee402f8fa5003a0c4c1f3400f80fa55a403680711f4e17147dc805f1f4a0074011800f1f62517c7de80bf1f520c4c9508ee2817f01f4011800f1f6200a4874400f8b8a3ee40428fad0bb201f4ab4806d00be3e94060802300523b1400781df1f5211742208ee31d663ef203ec06d010a3eb42e28fb900be3e9406080bf00fa3f042ec91fd1f6a0b241678fb11f5e3b1475f88951f7a1d5c3e1911b1d263eec9498fb6817f01b40428fad0b8a3ee402f8fa5020e02fcaa795411f7a3ec41e582cb058a056c7e08faf0e4e1764aa9407d80da02147d6805f1f4a030408382d705a23ed47d781e70656513a036c5c51f72017c7d285431f7e09942e28fb900be3e942a18fbf00da077c239406d80da04a411e8fc080db017c7d280851f5a01b47da85c51f72017406087150f5201f436a864d1f8101f62ec949e80db17147dc805f1f4a02147d6805d0182041c19581951f8204a49c693f30f5a4eac9d7832108c2119c036807d1d6e3eaa036c0851f5a017c7d2805d020e007411886df00da0f9a190c05f1f4a030408387ad00ba4e349d787bd010a3eb42e28fb9267a08fc00a846d1f5601dc75b4195832a02147d680711f4e17147dc805f1f4a017406080230bb208f49c6933d0f7a4ebc762823f1f620054a2f846d1f563ef424090d8847b17147dc80851f5a17643218031012602541478faf1f764d043118f2e832b02147d685c51f7200c40ca8093012a3ebc7dd82d126823f0431185d91e5e0a3a0cac1951f62034c0428fad00be3e9402e80c1003a4e349d7823d1f820b447d7832d288508f62e28fb901821764762823c832b02147d685c51f72017c7d2805d01820b2c1628fc11f5e176404993390eed0216042805f1f4a0c841638fb12a820b4c7da81e72259021619082cd1f5e024c06082c71f62550402f8fa500ba0b4c7da81e70e161d0c9e487a7020e00bc0ca8fa907d602140f381f502a20f220cac05f1f4a17147dc83bd0a8606521dec321058e3ec4aa0805f1f4a0b4c7da81e7059a3ebc04980c1020e00bc042432180e23e9c0938031003a008c014802f1caa091c12485e72249067e2e88248825300c404980951f5e3eec3109340801f1c3c007846e80e3067c0948fc100e23eb402f8fa503c602442e28fb90182041c0118029059655a406c93a701fe040c7718fa91f7a05ac27187ad06560c9a0cfc05f1f4a01c47d6819f06560c820cfcfb1033e0c867da8129293d067e0cf954100e23eb402f8fa503c602442e28fb900ba030419093c9109e1e9c2a18fbf0b1a0f241f58fa8864317147dc805f1f4a008c01484e301b23ef407e83391dc620bc7d4419faa8204a47e080711f5a017c7d285c51f7200c416b82d11f6a3ebc195856d09ce3eec32e9340825301c47d6805f1f4a078c2e28fb901821764275819f06423ec4aa083bd02523b8c19584651f690c860cf85c51f7201c47d685d900be3e9416282c91f5e3ed49a6832b0a8604a47df8265aa9e162c7de419faad2017c7d280711f5a17147dc84eb03c60304048805d285d04a62e28fb909d6017c7d281e30182024402e87150f864f2499f80711f5a176408387ad267a08fc76280151f6211b47d5807721b101c6017812900e255041328fb080e304a40cf802f06420b3416982c71f5e3ed47d880710ad90c860949566833f17147dc84eb1d423f02094c5c51f7200bc09482d32ad2067c7d88247063e0cfc19084eb293d0c867d9805f1f4a) (ReplayFast.packedGroup 6 0x95c8a88fb30bce1ae419d8699241e129c2134013863e08c47d281e700fa036c0698fc91dc6016c385938d0e861ef49bc824300263edc7d58fd1224209867dc85d10301090e1188fa503ce01f406d8fc91dc6016c0078fbd0672040c7d48fb1280a0fac1cf8fa724c62a02009c2311f4a079c7e48ee300fa0c7c06880cf001e39540098fb10dc63ecc19d83471f56056e1068fe6802701f406d8fc91dc6016c1188fa503ce4e349bc831f001e03fc0ca8fa90d7205ac0ad940500263ecc7d3830723e63f0a042c31f04623e947da81e700fa036c7e48ee300b6021498a82531f563ec40818fbd047f0304385938d0f5a1bcc9d780030022197c03d823f1f6e12042e8819ba52e3ee2060c07d02063ef41188fa501b63f24771809300163ebc0aa853125763edc37c865e810b0c7c1188fa51f6a079c03e80db1f923b8c0b58fa9067203fc7d88253010a3edca648fb90902066c000800d04c233aa042c03d058a121c8b786f3001a4d8c11c407d85c23f2477182311f4a077c7d4807d0b1a41fa03ec0c11f723f24771808500fa3eb412982e104623e940f38fb500d240f47d782430de64d8ca21815314e1090e1218fbd01823ee47e48ee3010a01f47d68253058a0b36a648fb6858b00f42438f688487199c0608fb92a6e090a159c1df1f51090e1628fbb1f8203047dc8069059a40f47d7860f00fa3eb4121808505663f247718253244d0b861628fbb012a03047dc824300d2021403e8fad05663f2477182532a820ba44cf82e107c90ba6060953885c3090c042807d1f5a0acc7e48ee304a6550400783c926790b363c88474858b0304132d4b11f71090ea9a8fc101823ee4102c5eb08e9053618f800f029a3e3a093c00f029e4f52060cfc91dc64a1c0608fbd010a01f47d682b31f923b8c1299541122a5522060c08500fa3eb41598fc91dc6094caa08eb30902138c7e080c11f5e026c16880d900ca3e9409388570337016c385938d22de549c37993af000a01fc0a88238818301f47d68fc91dc602147598fc101820c9a093c00f1caa078c0ef8fa71f52198436681c7034d030603e8fad040a024c2718fc91dc6021415982532a82016c0079001271a4ebc1e4823880fb02147e48ee303360abc16a8fc100fa3ef427282651f721f2c06085d10c9903067e48ee3010a55040cd82af05aa3f041668faf05a63ed403e8fbd04ca3ee47d582d909ca024c06088551f6e00f412182571f66049c361860b0c6e19d2121cfc91dc6120427295410485099603e8fbd03360b347d782d51f820214aa08fc91dc640a42f88fb71d760cb47dd4243869245bc37d90230efa0ba203ec26500fa3eac060c20d057101f6121807d10aa3eaa03ecfc91dc63edc23e803d0486066c16a8fc109d60b347d7809305a63ed4157808500fa3ea416282571f563ecc2cb80c0858b55047e48ee322de408c4458bd68487066c16a8fc1059a3ebc04982d31f6a0abc042824305c23eec1908fb7081a0b12190c9411d550b867e08faf01261044162c5d109d655047e48ee300b6003c7d582b91f6e11f423687bd02be4e340f38fa48573015c1f4419b80ce0214aa08fc91dc6016c15c8fbd26f63eec04a819b1f720b14273841104ae199c7d58fb31f8244849f6890d068a0adc2e88fb51f4a079c9c687bd250e11b2162c2b91f7a019c2498d3501b23ebc3338fc10c1e199c336862912010ae60428fc91dc6066c7dc84e312d217442f68fc1056e1f2c326419b8be23c1a042cfb1010a066c7d685f10329066eaa28fbd1f620214034819b09ca13847e08fbb05964dea0cdcfb12aa23ec4190819b1f5e0ae4aa28fbd2a9e3f24771805b058a024c9c693af0eee0c7c0428069001e0b847dd809d01b20b241de8fb485c33ec4190819b1f5e0ae4aa28fbd2a9e3f24771805b05c20b160cd8faf040a3f2477182c504aa3ecc7d8808500d20c84064955b05920fe406c866905f202747e082851f76183c3b442e18c1e024c49d42c59f62021403494412a8a3ef47d8808500d20c847d78895275e0b8406c8faf013a23f41628fba85c33ebc049954f1f923b8c02d82cb05923f047da955b2ab90b162f285eb0c5a3f04307890083373ec40428069288102163398fb906423f247718fbd2a9e120427182c51f7650943de87db010a3ebc27a9565211d02167dc83211f923b8c7de82c51f7650943e0933f079602147d6877706460c7c0b08fa4810b0f2c12f8fb906423f247718fbd058a3eeca1287bb0f9a019c17082c7117e0214a1b862d1ee23f0404c82bd0c1e126c7d386e9033626721e5c25f058a3eec7dc8fc91dc63ef424083cb1f5a0b8404294370c5a27947e043cb86423f2477194250f764e5c10282b90dd219a47e0955b04ce0b24a0043c9863e0ef61958f8e8647138c7e48ee30902553c02d82b908d209547d983f91f6a556c195903f275e1dda162c09d286e3eb47dc8fab058a0bcc21792e6858b19a47e08fbd0cde39543668fc91dc63eac1628faf09c61204aa783212a3a3edc2068323109a161483f42c5858a46e21a4c4811ed10c86a9886691f820c847d685d91f7201a4a208348869f504c7d44349aa9e19a47e083211f5a17647dc85d11d763eec7e48ee31f5e5534196c4e9090e250a190c5d1058e25a210bc21704910c4e15b938c847b0c840d54231801e057a0c0c4e308f2)) (q (ReplayFast.packedGroup 6 0xc8e17f83ae864317b4a194313a6ee1b5a176c28723090ba621292b285c31854170812f02662a6a170caef025a3312166c0f301750b16329888a8583042c38c42bd83ae01340ea42b388764f7214dc04d016d0996096836903124fbc4a342618d6a1abc30542478c762342121c3ab0d1108fe3c785ba847b15fc92a423b8c724a1211cccd51e7e335a118c6530dad08568238f71079a047c8a88360833f19442a5419b8caa03620cac6410559060625f928a82b7056c5b9812d1981056e0978131165d055625d84a0829b0c1c86441278d1e1a5c1ad40cb8d3a48da063c2f30801031672e84871f2d03063598085927a0d6a03fc2ff29be098c14881b5063501f609991710a4d01e61449497062901d631f85ce80db154c804405f85fa434a01bc55b0d79004e31a82730c55003e32090ae801b04648bb400b81d60c4a002c4bb0175000e001831f00be01b47d640039f92002c001807d000a3ec408282b72a91001602f8fad000601f406880cf1f923b8c0078e55032a01d47da80051f5e0af47d58fc1265e08342fd834b0025001603a8fb500be3eb400282311f4a3f24771800b1f5205ac03e80db001e08540068fa7297200dc7d58295044501d603e81031f7a017c7d6800504623e947e48ee300163ea40b580030196031c06d82c30e523f0403c86f310564b3a02fc2c100050016001955f000600147da82b505863ec41768fc0800b01fc0028faa8017000c03e80ff1f423ec2001c07d000640ac0018fc900ea01f4082800b1f76017c132400b84623e947e484e9001501d6001807d01a620dcaa8405f84623e9403e8fc909c613ac7de83390017017c7e0400580fa034c10682490d7203440678fc91dc6003c72a833f06963ecc7f382571f6e01d47d8400380fa03440678fc91dc6003c72a800b000a3eb4001807f067e0d2c1a88fb304ae3ec47d5820d0027056c03a8fb6800700147d6800b04623e947e48ee3000605c40b58fb31f520cfca7b400384623e9400182b30006004c37987b9001600147d6808506960d440608fb91f5601f419c80d301a2033c0078e55041a056c7db819f0301030603e82311f4a078c7d38e5508ea117c2ff4085801600147d6807fa6623eaa001c00b000a3eb403f82311f4a01f406d8fc91dc6016c9b680030f5a3eac18f824680ff003c04980911f5e3e9c006c3ab265500167d580c104623e9403e80d11f923b8c007807f02d63ea419c800d0de60b147db80050eae4ebc3e18085012602547d794e91f7502167e48ee300fa08c47d2816b1f520ce41628fb701b6016c9c6812729923ee4240952506910016060807d04623e947e48ee300fe05ac7d48339001a1bcc1628fb700ae001400581711f660fec92f907e800b3f2477182c51f6e01f406880cf001e080c0028035069210647dc400d80163f2477182311f4a01fc0b88fb302d63ea41fd80c100fa036c02d800f1caa4d8c006870b029a078c11c94431f4e080c7d790f91f3e071c14d86cc801b024c048800d1f5e3e9c194823880ff030403e80db010a3ec403f83e32932030403e80db1f923b8c03c80130002055203fc0851f62030400582311f4a01f47e48ee3018a05540ef8fa90672004c37986fd26c61f7403f8fb91d66527a03fc07d04623e940ef8fa90672030406880cf1f923b8c007807f03360d547db419b80ae106401a82030476174494b407f80fa08c47d281df1f520ce47e48ee3090e0b32009c07d04623e940ef8fa90672036c7e48ee30cbe01fc7db8ee1002505560428fb1018208c47d2807d01b63f24771805b0e164e349b689ed0de64ebc002807f04761184a9c40c584623e9403e80db1f923b8c0498091018a3ebc7d383290ea90216060800b04623e9403e80db1f923b8c07f8fa903be28043aa8fb3063e0fe4042809301223b1a042c2311f4a01f407f8fa903be040c7de80db1f923b8c02d870b26da1bcc01e808500fd030600582311f4a01f406d8fc91dc6016c12982551f623eac7d9810301fe0fe47de8fa902d6077c060870b271a1bcc3de865f02aa3edc00380030f5a08d44168012818308c47d2807d01fe3ea40ef8fc91dc605ac04980911d9e03020aac07d01b63f24771865f00f602167db8481002753247dc400b84623e9403e80db1f923b8c02d8fb503ce002c7d8810301fe3ef47d4816b047a3eb4195823f1f55002e0058fc91dc6004c12980851f5608347d6401380fa036c7e48ee300b608c47d28fb503ce05549c693af26f21c2c3a186f30016004c7db823d1f5a0cac98a933d078e090c2e8806f0692066a123c20d00fa034c123423d801601b603e80d300d9004e7e48ee3007a004a0aac00b1f6a08c47d2807d01a603440078093012a00040068faf1f763eac10793491f6e021400986f326c605544868fac82ab0cac11c408580fa034c7e48ee304a6091c7d6401380fa036c7e48ee3001e0b1403c8339069d002e7da807d01a2003c0428fad0026024c04a8faf1f7608540058fb726923eaa005c0130016000418f82311f4a079c03e80db1f923b8c0aa8fb1020603fc7de8fa9090e05ac8a3807a82ab004c0488fa7012a3eec0498faf00160c7c1188fa503ce01f47e48ee3001e098419c8fa902d60fac0aa93e10e4e06bc3d3823c84c30b843dc821500fa034c8a8953d04c10b867e48ee3090e395437987d7058a) (q (ReplayFast.packedGroup 6 0x2c7c78981691df11dee476836304ea21fc01380d100ca018c01180190ef52536476836321cd250e098893a8ef7080481d813d025a1dec794493ba03a0c5a49ac80f225506560598194926718fc7cd490392021f92476c02711da4c0401388ed1fd6009c476837906fa240a476c027127624cc476837900d3019c49d806900320094303860913be08a449a866910f924ee4388058926b019c0319092925b3a0c100485f9eda217c7b9425184a23d22474c16d1e7521f68cd917b0bb2468a013d47f004e24b41c088e8804f27143578935138a26c44d2806900c6009c00c86c50ad21824303887d135a11444db89bd11d201dc21c84611f1124de095853e926b0d8ca3f491583f23c8203fc80910261e4c3b9878900fd0eb634c83ad29450d161e89351068924368c686c3232924062ce91b091fb160429f47398e720cda472c3db046122fe45f893491a323440da81b320c5234600181b11fd122fe7f081b703623f3a457c5790a2d22563b990bc90cf028400148658af214fa42bd27d0a79213e2858d94909b21346998bc3070e33e2426c84d18220db46d9484d86ea0dc45f0483b8db22f6241bc4e309ca1384935483589ca13e2419c7631d36173a2d9c4ff0ce909c631a85b304e2189a417c09b126d1f1699186bc875f30f453f8c2b18360ebc58e42b181260ac49c6423f85ba08fa0fbc4db03ee13521a5c50b032e0d2a246c55125aa1f14246482d9056167497b482b8b3a2392402c3df27f11faea5d869310691f3e1bc93be8f97065c9e3877f0f0e1e4c39f93c507de4c9a3e4d1c7262d1f0e64b8b25032e31f23e0c01b29511eb65a6812d156d1ea62d093e48f4f3c0c0b9903682df05bc77a47a5812e0a923c7c02902791dee0f68b1f1df11dde018802102891d5e3ab87468ed3319c59c813319d11d5e9bc81108eab056c5758133152d1d3e0dd873d0e761e0c97f946b062d1ca636c8b868e4f45c498b47258e4a5384097812d19911c965798a6102662a7a38cc2ff10f11c3e3878c99159e0dfc5f0471586ca509a15fcbf50a790aee15f82bb23811c468e3831a8e1f1c3c5d6837b14e91c3e1c2837915311bee09093e883e707740f9421586160852374c4e5241d07ee2db81fa834b16dc0d246e3895250aa26cc57909b10a6614c94748dbf025ca1c41358c7204d2344c0dd292519b617994348cbf18bc708464f8c764682326c62f0785192607b94ee87670f741d946318c76456a316c30b21f9188e0b48f428c3f18bc8fc421f8796087a30ed07921450cc61b583308b5f0c242d744238832108c29e461581e617ca307c053263907ce06f81f28223078c08845ff8af616620abc28702ad1306028841b0982113a2fec2d10c4220a2062c0c51cba120c23f847b1f19031606285fd091212147ca45fda4b6122c7c440c5818a49722fdc8652475133609d8139099917de169824c8a9716742a9854a8beb18ec23145e786de17961dd84f48bc71ab4230859d046a17822e2c657111515b631d82f3065a46822a5c86725a514c63b7829289eb0c148fd44d98ad214e2091c56902be045c091874c894715f47ae885c89370d6c79583b0891f1adc93d830707b63cb2239c57d25f511be28293170ae204aca08445fa9621c92212c59d27c9105e304844a87cb33642128cc7082e13ec65d8cad086a11bc20f87e710921f7c3f5850512a225343d8845f19ca3344352932119c21af49fc83d707c9109634f84252536105a237ccad08be33942ab8cd088d349fca55441788be339421284170cea25344a88468882f11bc22f8ce50af215f42bd85850b12331c59a8cbb19b214146688553082e21043f087fb25a6544c93b93b90ae111be22f8ce5129a254432b8e4f19b23344670850b08de16640ff8f9288df117c672854f082e43b46564469a5ce3e4a22fc60719a2117c2b48cc70a0632b42a78ce126421fb43f086091dd63372233c0af1335117e656845f0c12337222fc60719c23344230847508be32ec2bd84fb0b322ec454e855900ee11747cb445f8c0e3384230859d086e239440887c917622a742ac848e885f10ec281812f115d1096217858f084910be66886cb129a254421792e7080a51c41dc83d707aa0f4436a83630f6231e46458599260e0c14356854f19ca1af441f878b23f62a72217cc9d085e1b2ca528cad19b23344285863719ba153c2b48cc71dd61f7c3f593212799109631d8425193a33446138637129a254422f89631f2633943038cad08ea2ec41128ce108cb118416e919088bf245c217c6d919c910962c68cd10c72128465d863b129a25447b181ff03fa245c54e8e4f01b202ec672888b1fc6256463c4417929a254466886a50d7a1b641b18c9d25ce51c47b18400818b031493644138266149a1f8c057045753e411543e9826606ea1f3c44b08a2014495743e5a2162f8c5d8838719390f2e1e58557193d0f2e1e5855b0ac2371a1e5cad70aa62b621e4c57f0a6d0f1e02a9504877b45943b143af82a209921cfc2ff06350d5688f831c86a30c8412682d3261505ae8a190cf02d63d5a1a7d1c1073a47221a5c495134618421a4c59d22550d1e3199290868b0f4420141078c62041a19fc30510650ce692585ba831b202c3c08b370b75017602e805b03190cb611282290c764fea195c1df03e10ca6096813116a90c9e2ce86a90d05) (ReplayFast.packedGroup 6 0x13bc2a38197026630b498b45478a8e2db2277ccaf0db2323a007c4fb0c725434059800f0092457c277485b90b6354a476c58326e522565478a5102661f263e4839e90cf04c41b4872686731f943f4880f0f120ce232ed4b1123d107e44a91a68107006420f86af0cba23b40418dc31b7a272c6a28db91b7e219c4a68d0090cf141449689190b3e1aaca144083883e197447680831b92372c6e788671266222a433cbe91a06533c65140838032107c32e88ed0d5e020c4af894313b2219c4a6c38d07aa100a433c95f128610ec68386071bbe2534433494388761bc44a18d0d263e153c9d849438a0a219c4b140839bba35346f38505092a415c2d0808327c6224c68440838b42020a476c6af0d36194c317900704620f5c47688428cbb19746a28db9128635d244ac8951025250e5f38dbb15aa0e148b98ca0925b181c6e048ed843a226600c87b11ecd0876167821d084e4b6a32ec41f11da37246e5865d1b9e24b424a856f11321ff2041c3050d56020a32ecd471b9220346e6892d0b3a1abc11883b90cba0bfc651465d8cba1aa46e348ed883e23b44ac895f128635ec6f0843b17da429440987890f9e329a4a1c43b0de236044a189638c0e37aa4a1cbf115be0e14938881110261f9c3c4894307c9257e6a586f11aa1256621d86af0ca618bc40682310772210c12f82cf12b2258c404895f0f264e0c6534963887617024afc50504be202497f87930ade15c49c18493032e0874a258b2692b3352c6a7850524e220443f3852518fe04c455b48ed8c0e00646a68ddd0a0a27746f288ed1bce12542d08959261615bc3ff88210c2e375413186a91882020c31d8761060a16cc73a8d0892b3190c9f148ed9bca3774421825f11da1aa46ea48ed8ca61abc11883b90c5e353428288ed0cba0e842cd879b0c4a2004a3448ed85fe32a2421d3a10526197a20fc41f1b7a37146a28db91b7e14144218d75123223b432b880d1116370c68086a70b3e50a2476c9190a0a36fc6e28dc10b3a1a8c47694291b85246617f8ca091db37146e086a31b7e167428286530c5e0b1468083051232020c5af84930c4a1a1c74148438db23712406c0190f22195c35a862f0b5619344a092c5084e127c81e8f2f123e3ad401082f512f6507c33a465d901a020c3cb84930742097c9d0441f8cba107c421860b0d6a195c3c8888b07ae230c4768de11b92378c6268d070b3e0c1435394f5129b140c6e948ed8cae222c4768dcf1ba2340c24a859f060a1a9c496808291db25344764951860a1a9c406494d8de221649d848c38b56193496288c3093d24ce6e7859f0c864f8c496c50b1b8d23b63788dee90cf167418286ab29e9210e6ee8dcb1bd214144768de7092a24cc6f286571116219c684856f0ffa210c353892c926714146f485a10d464f8c321888b10ce342419f8841125b1af41bb8adc91db194c162860b0d6a16ac3268791093e4b141eb88c3806646f220fc41f1177378c36c8d7a883f548420f854b0a0a10ec45d8d831b02199485348bb8de21b646f7487f892a230a20fc41f0a97374436c8d76883f194ca90844b0876107c35a85ab0c9a1e4496284271ce63ad220fd5210876107c6c18d7f0a9635e2438c68d0461107e21d86d91bda49c440887e7043e107a433cde90aa6375232ecd4d1a8e352c6a9843b0a0a219c6a884950cba4c0a433cd470a0a197420f87df25fe35242a58d4f28d2193242dc6d91a750e8e1dc83a28ef700bc9ef465d9a8e154c6a445478db22d42238c0bd113a013c08344439ba225fc6f443af986629fc1d781ed16391056187813c8793539c6e8430d887635da17cc3dd0cba1b5a149c5b1093d09d631c92a682cb006404b8297006a49f422183c8827f0ff420a40d198220e0c5d64065a1e2057a02fc40d0879016617f921e804b24848bf401990e20062011c0a10525006601280d10046006402c805f12de274c13a887f0ab604fc0b289cf0af2019442d813d0c7618bc31b81fd061a27844ed8247034a06448f8898682cb0164a0e917312be151c4c3406580b21a7c03288bb01a200642e6823b0c76272405b88670619019601280d10032019209fc02501a200640958131025a273c81d869f00cb4a64197806481af054417e926880d304d4249927680cf4bfc4444065847602e202fc06900ca0164012838d13a6273c4af827500be21fa032c059004a15a498f895f0c0e277c032860913b6481413a406580b2274c28589d680c7124c26d40278aaa4b4a012c8ed27b62564476836300b2009c06b80d10046006417c8025009219cc1978415117616640f6857b0af2458405b813f12a20a82012c063004a392417c832f0ef5009617c8959129a23b40118025125a01940b28067133e420ca05847112660e62033c2f9129a019c011825323023ac483e863b1d06502a032c06700ca52cc86f492d85f225644a680d100ce01940b9896304a648b473b863b1259258e4ac8173030605f44768065004a267c81990bb08e2258c1cc42f992b225344768363004e035c068806500c60be418682dd1e36267479b90bb02e6454a4cec99d1349267e4ac899f00ca431a4d2c94d004e23b41b1830d05ba034406b82f912b201940318019004a089c7a490c7133f05cc8ca499d81a208042be88ed257a0e624b1c0d1126608024acc8ed06c621fa4a8c06500c6)))) (q (q (ReplayFast.packedGroup 6 0x343a500c50b032e4c12489c9131bb527be67e89ef228205cc85b49ef99fa3cd21fecbef17462f3438c8bf086270ff418940d78d5a0da406b49ed93da27bc25584a9201527be91984af201d27b68089241095a48d22dac37f06e631aa188d483062216d24f2c3d52a0e27224f0c3d50729277e99581d693bb0f5c4c349db995e2a3c2ad8ca493b337a456e855b1ba9258e6f18adb0ab6374a49bc5390a6e04ac29ec42d132d0d7e19394f50f1210b449b93c684171ab406b40838b021a7c366820b01061c5493281d48107160429c853d0b1a0d7c0ea84d300a2522c995406380c6020c1e8935112c64c2c4e8c33926c226f24b1c08310ae018a493c6b7208e08540d3485787a2152e3c8860a875f49fc0d3830f124d04d61d7823e80c7152c031854f01061abca46869b026a27444b1823b10ad258e2be9337047f15f44b140638a961a6c09a8d771b96020c4cd8be910ae18e427d857b0c0e1ccc6e38dcd187637242ce8f3f101208fc97f809f00c649da42bc1350106372c5b088571b9e27646e440bb81ea02ea4ecc083026a372c6dc8ca31aee181c6e68be906f23cfc43c8809299e1a0497f8d0325124a0a42bcdb91aee05ec3038c3b1b9a2fa42ce80a1047d152e09a854a8033006442b482f803220ba1a2c0190689183e00c860e8627006418944cd80321332251c0190945100e00c840293af0064974419b8032066a4e9c01926f5273e00c94b693970064a5f42f180320bc24e4c01926e1271600c8f62937b006472749b780324dda4d8c01923dd26b600c8d88934f006487049a5803250824cfc0191e79267600c90ea930f00644f7497f803250ea4b7c01928e124d600c933292070064a2047b1803243a23b0c01920791d7e00c87608bf300642fc47158032287a389c0190f61110600c8440885f0064a5343f180321d7a1d7c01928a90ce600c92e681b3006406c4035803200d20bdc273108504d609a8d790a0635f419c869b01062b14252899b16a204bc29087e5101e181c79f8d7e826b0ce4357869b01060ebc31c84fb02f60c1c1ed823115da04d420e83e682f7020c19c83af0d3615ec95284fb0c7205ec0a089350d5e42242a7858d07e22b6465281ed06f6435a1f8c97f0a0614843ef87e925fe1d043c4806907e210bc5518715151d10be0f6905280d313ec13a809f038207b40348ada875f24d44bf8083067205ec0a0842f08960ebc56a8ca1130e36ea1d7c97f0d5e10ec1d783db0f2208c44b787130a06240c29243af92fe05ec357869b2112153c29387e50ede153c2c2858d0e6641741d783f5004524d6041833902f62d8c5938a510262261a389cddf0de237aa217c083067205ec3898ca902f62d9c56e837b03da37548f590d30fd20bec17e87411a1206ec1ed8f1882f71abc34d8e8302f6266c2a7891707b642220bdc57d0d364cec0668dd51b7e379c6ee849519522b74098855502f50ce6041842f1afa360c49a8b51191e199419c8d7a926b269c4cf8c8f1af614146ba8d83158a26742b091a51afe1f942ce8934933715f4197933b034910bea7180831336050436c8ae116da1c940f6842f195e1c844d28de2885f112c6e284431cda10ba4d2c23b1cd20e4c93d81910e9d266e00c94e3010615f488c899d133e1b645708caf1bda378c22181310b3a141429287df2206343c35b899a933f006411d800f0d0a1a1c0fd948d0462197c06c83ab25bd267600c857d0d6a266ea4687b10ad6258a217cae11bb615ac10f842f22d2311c2c48732930f23bc1bd8a0c92ff04cc0978a8e92f710ec56a496f9b7637643788dd292c70064a444347a54a0d1c0fd495f87aa031a4acc7e72a25254e36e80bb01ea19d2499c3c30b5652c4300491f98661b6462349198b3a1aa4a3348bb9cfe285244ac6412a451f3e1c683d50e5a222a1fbc69b047507de1dc83f6810707dc34d823b01051f2600c905b09f618e43b086750ca6119c72747278f9e0e7e3c4832683ef020c0fb839f1b92351c6e58dd110e22d8465181970e4e0e045f4472785fe487c9d189291b990e7e10f839e8793166c12f865e873f020c0fb88bb12a60f246f18b65194e04cc1cf87870fce544c6e943c983ee020c4a988bb0e4e32bc1e487c88e4f14140fb80830c72246445d895312be22544ac896328ba0dac2cd859d0e4e04cc4998b690ca610c435a92b3123d256627d8639058a25645b5899b163a098c04f93fc92c70ce459e48958af613ec5938895261e07a42b5859892b3065c31c84fb058a266c04f89591129257e65487130e4e0e045f74953810607dc438d05b10e122ee6a68d4b11762d3463f833982660ce498b48bb931221c600c863909f607f497392e909fb1b5433a44b9803225b417986390ca622ec33a86cd09fa12e49b888710c4924ce5b58b271f162cf248cc08303ee13ec42986570c1507de0fb854a9177006480386530c721a1434380490462197c33a82cf28411d461419065059e1b5a0fbc85b010624cc4a6952103ee1d4445d41f78af613ec31c89190a9e16644cd80f303ee257c05a4751843e13ec31c89530db236043a88c3292a7311c6f7875184c6254c21692a71cf2027c24982911ce21d424afc02126812566828812f1d95253631c865308624acc3058261128716ac48f49338106216c007821f1233246445d492d9bde1b646c049198a0a) (q (ReplayFast.packedGroup 6 0xaa2489c0f7206921c634e863d250921be23990ef25310dc69eb813312b21e1a1b0cf6b18ea0dc464c414d927a05341b0485b8d4a1a8c66748578d4a1a8c36c8da285e30bc49b047ad809e014c0ed47ab87be19647c0475b81a617ca3a7c6bb03b11c9e81a82a88e231adc93784bf0bfd1a662d093e28d0745645d64661806600841134217803a02e2093c127042d06068238f711e560602068c6bb0cc20e2c0688a748cc3391454c43d987b20362042c307010a0ec2132c2a704ca0aa232ed2f50a7119362a98561152918b652893c68bff0c1c1ed8361127a057c1db802f20611796183927b07b6175e49e836086bb18b41ae45d58a0604cc38885208947267434c413782c604da041c4fb0bfd01a60fe88a70945018e031806901060ff634f85790ad20ff2234d16726150ff69519523266e1984983891686df18bc3774265809e08a2041c0690d5e018c041948d0bca0f6c3c88265060e0f6c357869f0ad24a8c091836108d20ec2132c91708c509667958360847b07b413241f78d3e15e439940838baa020c03180690d5e1a7c2bc85690c0e4a8c1b181230bca08940fb823d043a09643268d79191e35fc6ba8d8118660bfc354836e84b301a495183630c0e1abc031869f043a0ff412c82dd083e0f946f582ff0cb9096660d871918890876329862f043907de69d8c7f156e2f34618818d126e0b743ac87ab0d2e096412e822f00d60d8467e81f68bab35f40418c4117de0b746a6806900c615a430392a31baa37746f2847506c6142c354822519520bfc9df87850efe1d6c3b786e704b242f42ea85d71bce194c8db45e580d2018c29ec56927a5020e0318069010617d42b492a306c6179427a864d0f9214f2326cca70e32378229ec5f50ad2181c29e84f50bca4a8c1b1864d05fe197443c8dea8cbb167443744f58d5e13d2326c1970ad217d43578c8f19423294547850b03da06a427a8571024612841f28803092a1d0489b90b302d24c9a2f2d2a306c61abc6a48d4b18fe1eb418e87c909ea1dfc6a280671aa114f65a88b4d16d22c9c5b18b65161e0bfc285872689eb1f2431d8653200e08c442182cf1131020e6be80630bea2d9c6a680690ad24a8c6ee8ca906c6065c56e812d03da1d3a034c06910ae020a03fc59f00fd0e7617b931086df098c2cf91e7092a207c9008eee86bf167c3cb8799100e1dbc41085bf052212b430b40838106354c03486831a1e0c140318ddb0d5a1a7c2bc8de91bc62b8499d8caf0a160da46f793bf0b3e542215fd27f034e535415f408380d2215c041407f80fe16ea041c08300d20e741af868300c60dbc68383a1194e0c141b58315243e1dfc3c98ddf0f220ee498d8de0879318bc32986b50b56197432643a18af21a7c99d436f8d3e15e43998c3e86bf01a4341808306de0e74031869f0af21ccca48835f10e20f2427a81970742142c6528dd906d647c21d0c197060a17941d083e5229637aa27acb2716c613d45b543c9873a020c031836f0af21a7c3998871060a524448981970792142c652836b243e14f49d143c9832e0c142f283c906ee0dac54743c9860a216c91283c91de1216e4ed885b1955244e3178653164e2d8c1b5850b244a487c2cd8a3916d121c6a488c6b167a341417f850b0bca3c94685435fa922306c58e8c3d18560bfc285836b0bca310c2ce835f2206153ca2b43a18b3e098c1d0485b8b3a4d72277c50b09dd1c8617e921e873b018c34f80690af20e74041468387aa152a1cec9892676082c341436f80c61a7c03485790e66020c438933b06de1a0c39082ff073a2b6c6e98d07070643cc90f877f1bbe1e2c489439d85fe52441ce885b06d643cc90f87850efe20843c5891f0b3e479c912850b1b75247e56f8dd91bd6244e49491fa90b734146808d0d0a164a048f3439d85fe524453f8c3d1872311461583830a16167c24a9417067e3bbc3fe878d0aea0e748fd4721994a306c6508ca707ca31ac28591e70b3e254440f46839a92352c63f8d5119ce13d6285951886df229c105c3d513a2222a041cca91a9a020c5b38dd50d4a2b744ec838309e9020e0318dd50d4a15e46a68ca905fe01a434f88710bea36fc6ee8c4115ba276499d850b0706379c13184951dde16846f286b50cae4d9c44580831a1204ac105406980d20dbc57045e5832e1e441dc930486bf1a9417f859d06bd14f64948dd686df01a436c8ac480d3018c2bc836f0d3e548439087330bca360c6238caf1bb607b4096831d0efe1e1c97f873f038202846e2853d00d1179636c8d79191e156c352812d131a0c722a3c55b0d4a13d60968ab089df268c8f343a19d5e1a0a1b7c3a10a8e018c34f952109de0dbc4ed82fd1226156c6c190a90efe1e2c8fd83b90f22258c50a8dec89df0dbc4cd885b122613bc879877f0f16179427a8d8307721e44551436f86ee0dbc6c143a18a8e018c34f95210742266c2a7891f0d6e42044a6d48d1259247e687855b1a090e86506952100c61a7c19786b7129a2a743c8885b07421c8448f84ef277e1e143b78aa31b0637bc1f690bc95470bfc36c921f1afd2a761dc83a0925b1c4c11f43a190b61c8448f84ef05fe4efc3bf87930742098c496494d8ca618bc4a6821d846208744214a0d941a33ba540d3c70a1629460cb943c94730f0c35a865c943f202440d9402942b142ca764a0d8db2) (ReplayFast.packedGroup 6 0xbdc2ae8c6a85ef079c636860318ee1a8c35e88410fc231ac21a92d518e10a7e14f84bc83cf2c3c0f38b290d4e193435e88410fc22c9c21a92d51659079e25e829f161e1a9c32686bd10821f840f38ba5174610d4293812f14c9079e25e8b0f14fe193435386bd10821f844238819107e1e2c3e883e50c0618dc34e82f70f52190c0f3929b10a5079e0f38c1d18364e4c61042f7997232ac21a82e10a4d079e31b82350b421ea42f0864300c2079c21685cf0d1a1b5c22982f70b65079e969851f0a4e32cc652893f0d0214240979101066e0ccc9d684f103ce4de4aae429f820e169431b8653053e18941798343093d2c3e53f83cb0d4e1af44208781284e1f844c68b11162a4e4c5874caf826650fca134cad846a02847f643c39f8e0f0a654c0fb055914c62988784931b1a9c4c69192994f194c6894c9f933a0dd463fc38b07022a224f1cccb032e2cb214fcc7f187501d631f869d0d9a18540ff83fb00ea0a7c4f144bd8c3a041c25e8c9e99432cac8c98b40897b1a74329891d097a4cea64fc61d1917041c3298c8a84b309641d8475ba68a1d6c1414c9da2a24e62645cfc7123931fe3339293123931e624a912898eb38ac71a8e3f1112381a633c6670189313604b8b6d2316236261ec2631879311e3348c4693231adc4c8425784ae018a5cbc45d276616625cacb6d17291b7616686dd0b312e568c588d9172e2e645ca87132031012e02592ab28f9312657f849515cd311e3338105137924ce32986b5126531167038e35092a38fa50fca1f234d310e31d86d5113131066c88db7092a36ba61fc87508090a7699d861c809f013c14e43bf8c760efa61ec1971e6530ee317915e946f1aac11a8a371e7d086e10d875098730f5c9fc473189261cc24adc50512b5086612593750432197a619c9d10dad30c632d94dd275209bc1f045dd934a4aba221c4610bb90ea61d48442985b0f841184bef97de38fa1adc6b702be0d6a615cfd72092000a314d28f045a1b5a313cc2b15a50a4e31382930c5130ae56183bb15652bb60cd862693b31aec57689d8984f1a943518e2895bb18cc9424ad783da06ea4bdcad712f62b725f8c6d919e12fbe6b7826318c117762ce85dd1e6216ea5f6d4fd054d0ea61d48e1b086a10e470343a9886e10e46fb416d875205b25f3c47d23652f8e858860a8ce319c42cc4bd789063d1a5d6c4891dcd297611a8a5c96f7425484c847d21392dde7828f0a92d72ddc5bd909688a300c4228464b8c9625aa190d3750642344a474cbad1ead05b67a088e902da3c24791418580ae113a0b8c17123a605cc8674171830a05c486a4bcd9eb611ec7ac4bb1a3ca477c23c91ec92d748f44b58f7e975b473424091d096db46047aa825323292dae7aa91bf090246d2318c63107a250225b4c1ff13792d9e031844b01892d962e580c496c7167c1a54b61a33612048cf422b8b9608aa5afcb5f1ebe11fc7ad4b5f8906122c8f14b3996723d825a6cf6123ca12048f645ef90b238c470f85511bdd0ba62f782e89673477c23e91e4966f0a549794257a566031212ac25704aa45e259acf4f1ea611e47a648bd917a469a0fac0e503e90ea60b88b35075123a647483a8966b121c23e90f4911f122424191a88bf717ec44791091ef9192e3258f7d08fe3de2325c4830c951bbe31e86ee831701dc0c54b1d977a05445fc488fa46211e47bb48818872498477547598eb209722abc4350919088696e888f0aae220200ccf91242a111c2bf863d24364be40278019044202d407b934125ad2b6e56d8d9695db158c2ab8af695c7361c2ad8ac695bf37ec2a98df495b7154c6d04ad990162074852939f1b592b5635186a51b452a8668b85571a0522ee41f85a11475213e33e85248ef3154c45d42ab8c76026c155430d886e0c321dfc7790ebe534406c433581064ef413a4153877e054c19a45238a46213a2dcc59f0b724aa4373461d8db22b54550861c95ab1b6430e85630ab635e2562ca550aa6295a550ca1515891876624861d15aa1b645504ad58db2187456c8b3b176e0e2c6348ad5025a0c743c48603109633ec35186bc95b318746c7922315ab1b646348cf9234e204c4078789108e293e18a867b0d792796044934f010e4fd230ecad513ca187436c86a70d7a21043f08781149e2c945468a7f1926414464b4a7f8c6e1732527c6370b9a251c194ca4f06522b2230ec6bb0c3a29fa56ad22313c92ade43a94330ce929fe1ba925293cb1b646c786a70d7a21044058781234e2f848c98c98906b1b6467c45a381da04da2c1c0dd0b450e7631c839c88a70f444f243478b060d1a077c0ef1069055e06e8156841b0834229496181da29fa37dc36912c109d627d8274869b0d3437d4ab187565362060c38d01812a8e1c091f68b4701042d142c182fa0b0254ec0eb22d5114e00f845285cb18d417249cb812e272a53fc4e32889294636c8c90942b158c50a456194a2154c2b08aba94a32ae42ad8d5a947310e421b8ae2942b155c565484f909e364a506c1fd0afa4a6408c81d6874b0c141d2429d853a3dea4edd3e927d614543a647278c761c9c33649d18daa27424d1c403138a25ba4cece7b173e0dde1bb8a64931302847fc49638e4e0a9a4acc1332265254607982a892530ee449449378c821bba494c39510b9247e35a83d125e20ebc36b491781ee))) (q (ReplayFast.packedGroup 6 0x36a4567855b0a8e1af46a0884107b61fec11888891b61004e068807505662d6c64c8da10c3a0d842778c370026151c56744038d26100a277c07501a20acc5ad8361050a028430e86bb16b618bc329895319f232646d08acf072604b40a8800327d63f12009c0131a8112f61c08be0878702847fa42b385661aec06881d8861b10ec29242b38566034436c8b5319222b1c571865c857f194c803855c85670c3415983c30af20f6c1838075057e0ec21a5c3db09790ace18683c307b61adc068834b0db23e0432187910462148c56a84ef056636646cd8e871b290ace099877905663692277cb550ef22d5a1a5c30d07860f6c06886d919261e4464a8ad50ef10c3636c834b061a034427787190b3e2d2c55a812d15462f2a277cb5d1a862b442a38da486971b6418683e50b3e0f0c0688931164a31f42778c190f561d7c31d8c95192e03641a586430b6513be63e8c95192e1f0c277430d8db218341e180d10e4e0e8406883c30d6e20ec284830d0645142669e843b0a1120ee5928c19014218bc329821d12a63962393c9c30ca615763d587268a1331f42ae8b4a878703446c786d907860344678861d19220bf490f88bd1b190f0e36c83c2833f067c61843c3878620ec03a88c323261e1440785090b81230e1e186a701a218743178c950ef2173464948bd8c5e25049ba89328787034430e80750d760e443178cef086e182c1e19198907703446c788bd01a220ea45ec6d901a218745db86a70c5e2f743bc85cd17b522ee17e94f4913318bc1678aec903310dc191465d870604b40c6831d10821e1435e880f28c106060508ff281a3005c1b1865d00ea257c0c0888b058a190c068881907020e0c7798a7114d229cc5368b63148d215e1e980d88f3f28e44bd465d993e005a29cc5390cba526c29b47758b6e14223aac59d146d1c9e31d88988c9b194446142f1819e0bc20b2c04d02c9179617987268b4f1adc2f24135914e04d209fc2c9027d152e0d78754878b1dd43cf83c48a9311f47694017802e229c2a483d512fe222a2a4c01706e31aec45381fd0c990a0617880d8802f005c327837107aa1eac1404371802e1aec03a82e592da0b945b4919685cb25b4179863b0b6627242a542818bf250220c0c88b124e196c0c04017802e222c32182e50d760b141b888190f561714162888b031a21042a488790cf60a0435e45498a920bfc90f8e2d16062e2c71b812d150115266b085a70a9120661f2859f1032287c45e8263190212546434819983a2c6c6108c230696305a3e8c19704c644423d4c2fd05fe2ed23adc3390ce918c61e4860a83030f541838181124d0b9603a82e50d760dc400b888b0b8a190c318875b184e1eac44582810f891d6e6b68d551ad6357c6b286798b423a22318cc25196e2cc41f28c89187a335200bc6bb06e2005c3188791138a19361ca896e8c6301d42c945d78aa6140c9ae437187a21e449a8892706720e54a6642e580ea1aec16286530c5e254c17285d70b9a0f2403a86310c9a2c64602837117f9193603a86790432193233ccb451a360dc4692464d80ea19e43268adf131919e65ba8b7f0aa62632326c64d06e231446568e188c9b31546568e288c632d3c6ae8d5f0bc3154c19b45d78c5e1734162935500ea333466185530d7a21043f089772a250b9632983d12752182a009c2e5003a00840098695034e26fa009c49f0025165634f85948b53297c2ad8b828b4f2b042ad8d608b2b18d477645938d76182a2aec133132d142621b806285a70934169840080eb180c911807484b3215c35e41e7860e175c1d8407594fe01d43a7807529ca079c7b787ab1916092412c80750a121b6456a8d9b1a7a3664649852311761af2284c07529ca01d42ae86a50a061af442087e10db2142212cc6b7060e0f6c12c455d8db2325419b8b568a13147c290922902662d4421a8b52897b1adc1184403884e18921bbc46106b312747a7407583ce01d444587ab0503153c35d821f044215e45b487130b3101d60f3828100e9085e10b80bc853f07f42be88ce850319a444540758c0618dc03a869d1dd908561ac935680eb488c03a40bd83fa15f450689de80eb18dc03a840303ce1a742e7868d0b52085405e82a70d9a419464684050b2a19d205ec4030b4e01d435d869d03ce173c34685a9042a0a0414f801d017a4b242b587ab04922e5214fc07503ce173c34a85a90f560f541248990842b085414f86cc80eb488c31b93870806079c25e82a706ee193c3ad8075079a101225ed3870806079c35d889d0f56222c13e82490ad640146268b69188d100e16281e686ef0ab430a840885ef0f5435b8402853f458482341e7a446079c4ce829f18fe079a14fc1e706d60dd41bb41e794fe12f43018f6f0496079c68e82f718de2ef4688829f15421424179864f019618c40e6859316d9142668f86bd0f8a210467487810ff64bc418a81911a321a0494142f785ee29fc1e544f1846a3fb217bc2f70c0629fc0f38d1d0d7a21043c084f119422c4a278c6bd10821e044c686fb14dd0bde14f860314fe079c68e86bd108e20645d38cc507ca08d42d085e1197e118465141e785ee154c2ae81e71a090cde09984f085ef0bdc0f38603066e13c40998b3f086a2cf2278c6791e4e1af219bc33710821af433d86a312b22d1a19bc7810fc251cc28f42f783ce) (q (ReplayFast.packedGroup 6 0x49c99442578942329c12b869d05d630ec2c3873305a90bae14a82d5a65a127a12bc4a10b4a18dc7e385ce84a31354a04424585aa17b4a55414383b6075c08c8142827709444704139874225ec35c85f50d7624ac1d0897b024e16dc1128017073204e42c0869f266e128c031919f1e961204243919b2992466209cc2450a5e1a7c1d0897b024e1aec2db892b02720e6412b813b0a66160499b844f0832192c031425782764b2209cc1390d3e0baa122c92b074225ec09385b70d76133412280170bea0892122c5810a6e144c09d869f07320d7412289a7019e1d9c94f858f04ad1336043813b0b6e14ac34f83a112f6049c32b86bb125613341cc85af045204ac2c093370c0217c4741866f00c6238436c8bd9174210dc4cb460192f6049c2db85fb00c5133609d8127002e54441728229099a0914959860085d7049c00b951105d525ee11b861c92bf1a7c9c0495b9c7234bc11a8c0e92a715f4858822492a30ba4a42494b950e098c56142b9a9860ae24a0c60900c524ce3018062926313842548850924f00f403d94eb01ca452247dc77b2569188e47d86231e9e150c78a4623893a094c862417382fa481c0b9902e82df3ca458f816f0c4605e4789416f963e05bc77c48fba322150c86348f38cd6273a46fca5d14991e9e4c587a702fa05a478f42a5a6ea21d41524451803a1142467d34f1952022244bc2c92615128e9a793f501110e2e1ad948486170c2c97743838d6e0f5410a435d8d1e0d721c0d08b210a11e484341278946049c1c188cf07160e04439438391be21ac1c18906824f182409384a3112e252c1bf88fa91cb1184050901e91a337fc2a88dc48a930e1c2a44775a1fe30021bec37d24a11d6e6158f4708f2234488688d11fba413a387d13b21c64c2a26ac95112c5112635b869d0b8611221bed24906fa1352106c6372892083412446839bda38bc70e93931c1115266088cdf06f236ca1c3c683070e0e0464c44a38eb6152409386090e1d11262248529088a128a26dc9b109b514966da83851609049e09385250eea241c467c95706fe2292461c09f04e9220e81385c090b31e4c32188832705197e9ad865e90774bac0e047c3971e04cc70f47799c3a04cc5c64775824e1d6e2a481d888473a0c3379394824f1dd409383630b6e1acc36287790a9e1f0a093c3630b6e1acc36285690eea108c35986070d361eac1ea82c50eb6049a3bac3630d66181c362854f0b6e1dd44ad87c380c610e467f477586c61acc36285690eea2fec5d38be917f22ffc06084610a161aa42ce8bcf05fe224ca2347798a0a140c665837f15e9108e211837f06f22b221bdc37b0ef21e961bf837915991de664b8385152d0dee5398bdf06f62eaa3bacba717b60dec537442399260e145494357870a0de453e41278d661a6c093835684ab29b421d8a6e84a309541288f4486b7491c2114309805e0c241ad476996f62dda3adc06525c2057a060c307079a030482347278ad24c7a1aec6930d2e0d7238cc80b1e7d178621c85e08cbb5034227853a8c3f17e415445e188c21aa488345dd860e28aa26ed4b1299213722ebd1a9235a120459a45a9a07214da2aec30707b628aa2adc6b711ca0872292c5b70d7614942ad802b0036089c0ec88a720b6004a2adc74f0a930d8c17b40858d6e0f6c042454789fe18e4a4744df81fa137a292c6bb06c6257c0ec44d5870e2eaa248c439086e36121d2c3cd11e50dae04d87a486c313ec11b861d00da1aec3198e830d0e187c231905b0ad624b211bcc9f046d0c161ca80c685d70b94307429f8a923b6a11bc06d114e08dc31c84fb13a21d6a09ac29f05d604d2172c0331ee90ace62989ac853f07f445393c322ea2772138c71f24ad085e14f8217265508de35d85b705ca0346112801680db327c036861d117a16dc2c9406d81a224ac03640d181a201b40d5c3d126a208ec3428c3281a301b43e481ab01a237c443c82ff234e1da487241ab81a2167c0d5935504e208dc60f8c83197e330418281970a160aca11bc59f06c20c1411b8c8486c3175c6428c211996278c28282b3a98a0e92138d35518de31c411bc5530d7a210440591a683574d545918b2116562cb418285d681a301b449580d0834315eca4e86850d1618cc1e892cb14824bb436b81a10c4226940ff85dd09aa08dc20240d184e2034424886a7031a21040d540d180da416c068427180da416c06883e48357216435e40d189f6194c61d839d05de0362036c5b700da0344a18861d0356004c5f882fd0db2487c1598d8c835701b40688a5080db1b640688d8f01a201b400981ab0c3a08940cf86350ca609c4201822900a6015ca9d836105fa487c6cc85e11b450d8667985e119e906ae068861d00261aec634822510c20e445d088bd02f6326c42a87c3035642b2068c0130d760b94112406d81a20dac03642b3833e0892036c0d100da004c159836105fa1a9c87988790f12212c2d486bc85672d0c35282b31692469c40788470d7a156c526406d80da0dae1b58383149901b603690f30a131e1440784ef8eea1702036cb410876170440887e700da2d0a068cb2128b62c84353801301a212f634f85790e6608921b0c0130567165411240d196561de4596401381a201d415980130db2362a009c6d90566034403a8c99002612f40688075056636843528b5b0d6e) (ReplayFast.packedGroup 6 0x4eac0c1805b238a034c75481c1222e06cc0ee858302ae029405181ef13e6473c8e084a7050a0fac2758427219647248e683a708424ae20e0c6f50e021bcc08191c5056e03f47ab805b01ee3ff404781012286036c0e08a9d0e1647240ef90cf1e5606b40d78157075647020e0c0d3019e13ac27491cd239e269496241bba0e606bc0d9817fa9aa445a053c103238a0adc07e8f5700b603dc7fe8039011e04048a180db2992473427580a723a6120caab86f303761c2a053d4c9239a13ac08191c5056e03f47ab805b01ee3ff404781012286036c0e093f30e0245ec02b80390b9605fc3308285014e10cc25390730a66220a0e0c101228606ee0ee81df222e24f4867417f889e0f1c253888520e505363eb85da8233138c07484f30fb61ef49d5954a817b049c11b921c80cf0bfc8d38263083e21e440482d906c61e4ca658400804f2c4c5d3812d14dd00662828133221d000e00c8027171a338c0dd80031b6a019c70e8ce318c6009c5c68119063a1e143c3880f0ede1cfc0bf8e09029a153c05e414d8af2053419a853e82ff028401183f50381053621684470b8238f205ec6ed000636d40138b8d02322c146f681ed031e01dc6094067800636d46718c63004e2e3403381ed1609019e0138b8d02320c743c387e70e7e54540e08e09013e09d4216928d1c71009e001857d1b6a42c400c8c630232304c11282dd07322ccc8c6866f1d0500667178ce3003234dc17e863b0b9a387408c90d31609006600c86531c82019c3218027077240b49378e3903221f2412f8f331c11019e00c8027000636d451e8d710ca6196471c8e410f921d7c4c38e0909422e340d48495032e0fb48914019804e0ee40018db5003235c41dd8f811a6d009e0fb8e1d00ce00646b88ce3029a2e342be832f0196009a033c6d500cd009e71e80491c3a0464582946f278e1dfc3c387930fce4e0c12f88b71c121c3401380bc80cf18ec03385cd1c39019e6f68067171a14646718133029a35c40bf81411cd505fe0998119047638e47048505086a32bc9468d370fbe177481692ff273a39020a6c11927ae1dfc3c9820f2789019e2be80670232000c97183991d79046608c8c1280cf182c31d80670b6619d451e80d900321a74463832f171a390427d8e091ae238e48b181a918f10466001852480cf28f43af4019947a1d7c31d85cd1c3a28f433a85b309da13ec6f68e09086a1a0c3f287d3096a027c154826d01b1000e0338d7107a2000c00c830480cf0534001860b171a18fc00c8d3719c6046470e89371c72065c0bf82f31072019c9e2411999c638e40a68b8d003234dc6098367284e1dfc97f81970a0a15c2033c3b904be0942001c14d003234dc67182fd000638f40338e4102321de440241199256000c71e80671c82167c631814d171a38240508e39092a232c21b8dec80cf000c00c8d3719c6019c704857b293a304c1128367072a3a62033c0031c7a006469b8ce305fa05341d084a71c3a1de4386831b204e1e1c2df87e7109d000e671814d171a318c34e863700ce39042d2822d0d9a21c42bc8e0908e21de4050800310660c3c08c92ca845b35c40a680671c8238bc00c8d3719c6475c11640679c5e38e467180191a6e21c47048c132326019c3bf417f960a1e5c3c186fa829b338c71780191a6e0bf4582836921e61dfc3c5892923f502f63c28787101e1f9c2df867d061a05fc28f401980320e941ea86b7278614c405e86df029906ee0968b0480330e946b88ce305fe00647048b8d024e2c1409693c70efe1e1c3c9873f041e0e8c0dd4019874a35c45c68e39032e338c0938ef104be38e41d28d71024e4efc3bf92ff003218cc5c6819704fe18ac249857284ff049c1d28d71277e1e14407827f1c7a166c2dd427f80320e946b8812719c638bc116cb8d1c724efc0cb850b0efe3bc497f825f0e6215d2107c1971c7100661d28d711c8200646318ce31126049c921859f10e238f200ccb8d07aa338c00c8641074a35c409382f328120aa40f48b05013e4efc096883a803339041d28d71024e28f412f8ce3041e0ee41e9822d270626943cb879910a61e0c4108643278e500c0958779003238f2107c639041e0bbc16893c0841f18e41d2827f05065024179820f0bf20ab2327c7ab0ea218a410794090bf2193a0ddc1bb037e07a4050940918c5071e0e38732874b1adc7b883cd22a216bc1d2456d83fa15f432787ad0ad914c667193c310ba07f42be81d50256075c04f836305b20bcc6318531063925ae093898d1551255e072935284e309c411248d59aea323c6bb896b16a1220e2e5844a8c4704cc44141458c462db2014c01b005223544fe8957141205144b5c13312d526364c6836706e62a524c6cba906d229c24c5c01f24991e8604987a092ff2d7c5a6493393ae07e406c48e19ea24f1a402d0db06351ce617e82350e72464a3b3c7810fc21d9a300c38d05ed14ae65289d50c0235e4295820b1a0914ae4998dd70d5614ac2978dd50c6e18245f58ddb23261e2442586bd0b9a087a3b3c3170d02469235cc263245e4f1a325c2dd1fb11806300852f0c123752300c6d91bb516be1838c9d03cd14be2db80628a572fac09383671a09144e1ed86d689ab2dac266d4c7091611fc7a7436d951229941b68a8c89473d248c8848323290bae40280d8852b19a414a8d1285ab))))) (q (q (q (ReplayFast.packedGroup 6 0x2b1a064c041035e06ec3df8705019202948e681ef894e12b496291ce837706bc02392bb0e92044419591170386450a064c40d08f601040238fdf08d634c48e880c909d6473c2c791d522860cac51887450e0219ac05291c5094e0a1c76a91c083671a2406e8506807303b402380390d121bd438080a520de129c115417782ee3d5a0c1c001094e12bc14d8ffc81e30744078417d8b863e620bbc0010e6d05c623f84330a5505ae39b8f56829b120ca268688808f011c107844f1ead04a6142895322f504069be914281e7050409e811d0a6d03c67549336815f4d3c7ab40ad9d521b3400094bd22f5029e2c691d2811700040454047808e107a003c0e3000d028e27289b723a901c6000929e808f09fc03581e90201001ea3280a48003000412880a301b6001c8a180ef015e472c0238f57014e249c37c874903e202b47fe8007228603c488b81b120e60134000811b00e204f2078c07112ca0002056c00700e2450c00081b312ca445a023c071000e450c00080f11ffa02b40d981b7222e41cc0bb8047082902b605791cb014647440788ffd095e03ec8e2825112f21c243ee86e923aa1b5405191d101e23ff405791cb12f21c143a480fb238a01c40008007228603bc34a869101b63aa48e4840707d62d5c0f78065042a433c0a88b3a80e302bc8e580072286094405191d1035e01c405680fb01e247147fe91c3095e25e48f487090fba1ba48ea86d52392101c1f58d74815b06bc05791cb0002001c8a180ef04a2028c06d8f57014e1bdc4934071835e02bc8e58001000e450c07786950d221a5c12880a323a2036c0698ea900e23d5c053805b124e253c9d58ffd01ea04a405580ad238a0eb496291c1239e13841584071835e02bc8e580072286094405191d101b603ec07891c51ffa12bc4bc80710e0e1c243be87dd0dd2475436a91c907d6521a077c1e103be47241a690ce818753248e640af84a20f1c8bd40a7800e000434a86911d5201940b5400780021a543488ea901f23d5c05380072396033c06987b1238a17e47fe80f91eae028c8e883a504a21a2437a870100720004348869701b6034c0678ea90e060294142828700e245ec0d791c1222e084402b951704f606d449a84450eee41ca003c0cf01a617e47fe80f91eae0004348869704a2028c8e880db1d5212bc0039117015e253c38181b5050a41cc8bd811b00a6183ca8b840b0b6e49ca057c0f91eae000434a86911d52029e032858d02e1001e06985f91ffa028c8e884af019e1ec48e280f91eae000412880710e0616348e9800702e101c600086950d221a5c0698ea9050a0a1c1d691c0800f05f47ed9073060e030a000c0af23a6001c7ab80a71ffa03cc8a181830146474407a91c500b6094406d81bb239a138c03891d5056e03bc22d87d7000200ec385907303ba003488b4071814647440dd91cd09c6029c7fe80af23a6001c7ab80f3228603d48e2825100e2555c00082e900b62a740a64071814e3ff405791d3000e3d5c0799143030603d48e280db0df21d2436a8071239106ee16880af23a6001c7ab80a71ffa03cc8a181830146474407a91c504a2249c37c86fd0e921f7407791d5061e03240fa83eb05d1029e0038f57015e474c05383a3239610fc06780d30376450c3d891c5000e3d5c05791d304a2028c8e886890e061bcc37e8285050e1ebc3ee917b238251e441491d50c1a188437191ce874710fc06780d30376450c3d891c5000e3d5c128847107461c0a238c0071eae02bc227d1d3014f05c40be80a6887f028c8e884a7095612bc8e78fc72395084e75486cc8377001c7ab8039015e474c12880a323a2555c37a87010376472c1d282128377001c7ab80af23a600e412895570dea1c0405191d1095e25e444281ba800f03c407c8ffd2286001c02fc1af036e06cc0bf9072800f03c47fe80a323a2017c8e584af000e473407d91c504a225e438487dd0dd2109e10291d480bf001c8e68ea908322542003c0f11ffa02bc8e980a323a2017c8e583a50146474427180f9228603c47fe80af23a609444b087db0fb21ef4380888520e6109c003846b0867150c081442781e23ff407c82132285017e07c914301e23ff412880a323a2036c257804112c21f6c3ec87bd0f6a1c047ef805f1a5a0294867851920e606bc2c840af841e02ba19ac52f087d0ba636a91c8815f02bc17491cd066a107e2c6914287a7493c37e43c78b96018a19acffd1eae028c8e884e304a2036c19a87db144a472c27983a5894e12ac115cfc7239d084e06d888503760292057c2e904a2036c07880f31eae040409491cb00a2084c8bd807b007641cc2998883015e08aa109c0a323a20ba48e684e304a2036c109412981e23d5c8e6825101b600f403d86fd0fba028c8e884e304a204a2080d14302023d5a174cea905d211d21d1c285050e45ec8e0805709a10cd603581e904a24eac0808688861f0944051812923a10c16a5891ce85a353248e542518146474412894c92396121c13fc20f1ead094605191d111d2473423c822da00a472a107d3b522f502fe2448483239602fc8e641c1834e445a0bac703050a0a1c8bd85fd2381040e9f390ce8147028c33391d4820305ac0ba80a7a7ce41ca051c0a30b16474a051c0db020603f407b8ffd0202450c05391cb1eae00e4244955722f61be43a486f50e02) (ReplayFast.packedGroup 6 0x139c01c9073008e162c8e880ed095201342798f570fb21c0444280e2808b162c02f400b80163ff40589143007241cc0db808101490056310928e80170054038800b1d5202747ab80450b0a1154250409d808e02048e884e300c202c48a1809d007241cc00080d9055e02e488b849f094200c40108429014502e604881dd0362255a05ac2af01b102c62c6800a8103162c005c00b01023ff400ac4c50986084a005c0811ffa00040058d290171002e69480b1239602047fe8001016e06bc0059143039e02d4250400b807241cc8e98015222e042c023904d0e36002a05acea908a902c60408ffd00023aa489c951d08aa4b6200ac0811ffa027400080d9002a06bc0d381a9005e00740188125016e02d49a08a2b098a09b421782c9118e099200ac0b123a2474c0408ffd1f96472c242803920e614740218001013a036402380dd219e042482687170e3a4edc3dc87b71fbe473496292c3094e10f400a80f1035207142d1914281e31834157839b04ee09ac8e040dd813a000408f81ad27d20f649ab40b1800202047fe84bb013a127c0aa8031004216c4051d32b0172066c5114081a3a600e48398001013e00fc040914301be06dc05280a3222e4a4c4e991cb0a3a02c409b90ce816302c40d684a104ee210a051c081228600e483981b7014a002c38d80a280171d1c0054081a3a600e4839820f1eae03740789117036a0b0404080a481e3163c05281af1d52069c2c48031093e52749a040e3a69e3ff2003c4e3000d02968e880e3007241cc01f80f1239a52c48e784ab09c213dc05240f1a3a200e4839803f09c603c48e58007895e11e400340f181164744071803920e600fc0238f5701e21a240d986fd09561f748e794b1239a138c27c40f1a3a2011c7ab894f2396038c47494b10832473c23b906f095613da075c59723a502c60ac8f2a814700e483981b10216011c8e9904d0101002e00089d3007241cc39a94a10016471448182c9069d002e0ee800113a6028c8ea804700d24724167800b239a108496190250b565212005c1dd01220184275800a8147011c16582d7238a01a48e44081a526472a038d4b1239901a6075945280bf53248e591d1008e083c7ab8305009b53aca0a89308073017c8e68ea9007200c408d811d257100e605191cb00d2474c0008039091205aa01cc081222e01340bb91430146472c03491d30072011c01e86f90e9207cca4a8ffc809b028c8e5806900720004754858f0b1247440c1937d1eae01c40268ffd09ca496414d91d50e3e20bc05885a902c902060518069007249fc0a38140807b00f4aab405f8146472c03491d30072011c23d805f0a3215e429b811d0102433c2a185670fea4dbc08881c08103017c2bc80a300d214dc08e815e80bf00e402f8ffd0102433c08b8296810301a48e980a3239611ec2a1852a80bf017c05188c280bf000401c829b1ffa02048e8806923a6011c02f90cf0a86163c8a1817f0eae07ca02fc08123a201a48e980a3239600e42c88f570b1e3cac8a1805f0375020603491d30146472c23d80390002138c0c180e3009a13cc7ab87db01021ef47ef90ce814701a48e98039008e53248e680a323a219247fe80f1239e04047ab843302990406051810081e3028c8e894c9239a01a48e992951eae120c05191d1252a3d5c20d84b7007219247fe94c9239a011c34486f90fee03c428c93ca81e301a48e980470ace040a051d4c9239a01a40b891d280e3011c03491d309161a2437e87dd0df21d2406e803909e6139427091d5239e069c04e8175222e47140f980a3228501a6034807101e2472c02a85330832534c9e5857b0c7a1372078c0f10b16474208cc673238903c603480010e6e3d5c02684e1060901c600080391d52496414d864100e2081c8e84071800200e414d857b24b201a427680710a66117a038c039028101a600087371eae011c8e6858b23a223a427180e9009a472c2998069094e046427985d10fb64eac3448ffd22f6134c2bd85cb2a46182a034c04d239603a401c8047000217cc9e58ffd08361a248e786fd0956493a026c039008e060ca75941510a100e602381af00723ff402681cb0392450c88b81dd00d2472c07891d101da07c43a393ab29d601c47ab40f1807203c47fe4129a52a3d5a034c0391ffa0004754917b297a3a0a01cc1af00d2472c0438f570252450c0e191d1033a00e20e1c1c3222e04a48a180871eae01a48e580551d5207bc8e98533040e13242e3844a83df026406e81af008e00040f781f5239a120c34486f50df21c043a481f103c247243b083f12382055c8e241f58afa42c42a041ef9d52131a0e1c129013e15f40c881d6833b53244744129810e06bc0e181fd222e040c2c78f5701ba016c04791d1033a04a427184e1060a47320ced1d11eae037402386ff0de641bc34491cf296223a2094c1e3008e4dbca31870b26ca067415783c1063e0e6c1f091c882034a548e8406980d2037406f81011ead01a6000806923a607bc8678737008206bc0238f57129e47442cb914303be04a451841ef8afa06bc02380011d5202047ab894f266e47420ddd117008e12244a7868923a21be43a481f30193163c8a140698206153c0648543239a0104216809f035e011c7548069094e029438287490656450c2c78add2586135a034c069008e07bc9518ae70db2)) (q (ReplayFast.packedGroup 6 0x11d43af81d9007a166407585d90012512455b82c708920832075c1d90c8618dc301800310e202d4057869d2476455491c883718823a0c04a80ed017640342558e0b13ee2dc432381eb0f4500f63018475000621c42be85790b0a02ec075803d0bb248ec91c900d247a12ac078c8d11bed03be072851081d70b1c10640e98ce60372072c33901b902b6a2c8b64809f1d7c438807528b2013c05784a1016a0ce430e86030ce6172c99694850f5602b42c290b0815b1664062823f0af20ef405640e3824e327a06fc3671a71037631b86430cea032630185870c122f8a061c7ab0e2502fe2d092428173180c0578643137a416c03a8003148a27f451486791431020e0518082815f1a7411d80af0cce095c48e40af815e30ea05ac589216102c6573920314c102be0578669123902be2d28637093e3f1c1a182950b9d02b636c88d4814f0e1480940a5a7160eda051c127193e31ec0938c9f17660cc45e4409d93b63f32045c1270b6a2ee2022c1270089020e0938c9f153e0cc45594081a7ee4af4225407ba69e050a030c643143d017e1fb8a9f1d2e017c439820a80bf018402f807b153e0d8454c860301022a6c5448a65072a08d416980088103017c03d8a9f06c22a643018a9b15120e4c30e8653086252141908a65046a00f203dca8910e618e43038a9b0d562a3c02f860914ca0d4454c82350b3a00241c7807b0c86199c32985df07ca205c4058ad911ce15fc549407ba61601c61ce89c880c3017c3348061151201c4303930b153629941a8823500120fe41c7407180c22a2402f8a9f06c22a643018a6510ea0e5454d8235001101a674b8a9e80c31eac31c887309f6036419c875f01ea03fc54692af04ea020c4be842d0a9e2a5454b834b0a160f2436c8a8f15362a7c99086090fe2240454c405f824e017c64f8a9e80bf049c3038a9500be182454c405f95122a6c532875508c22a3a026ca9315362a5454783b50bc1011e35d806d10990116994836c807f4ed4467403b85e618ec1ea86b70f560b14a04864f0c3d00e62f391051cdd00462449297231d002e1b1834503b10026005804523a200fc8e5820f1eae00248a1848901d5002e02291d1007a4acc010820f1eae00248a180471d52002c3448ffd07e64cda005c00b239e004401f91cb081e00e4839820f1eae00ec37a87b30669011600591cf007e472c207820f1eae011c0748487095214bc939403fa99200f6022803f007a3aa40b0835d00721d348e98009228641cc02380010402058449e9047263e445c3928ac50856065c2b040458012107a01fc009228616348e9803d00723aa40b0835d23fe51dc10f403da39a00248a190cf007a150c053403da39a002c8e790cf002200f469880092286163c2c691d108fe474a01ec03920e6002c8e7841109ce011c0008ea90f761efc3e692bb093204448dd860d222e472404c842f10f6090c1d586d3043500d67ab80110012450c01a858f11d100d601c90730076002c8e791cd09ce011c01a91d101d20f4c03d403580120322008c009228600442c791d08023129c00591cf0012450c25584a91ffa472c30a81cf0159002600591cf0012139c8e684e9084d002601a91d30012475400880bf009a3d5a008c00923aa00448e481e1006a474c00591cf012a00e48398001007e3d5c01d80e5007a20bc15d403f80224724040805f007e0ad48e286730089017e01a8061239a474c01c907329924acc8e58fd50a3a273201fc00923aa00448e481e10016473c04a870b0e86038c0f0803920e6011c0db805f00d219ac8e24009802247240f0803523a6002c8e78095007241cc16180092396022c7fe803f01be017c0388129007b016c01e40718012472c01a91d3013a01c47ab409d801208b2045c009239600d48e9808b015e0144245848323a2473432484cb03e9022e00891c90586078401a91d30016473c04a803920e64d3c7ab805b0076039401ed3352aad002600891c90586078401a91d30016473c04a803920e6011c28e803d1eae022c00480e3095a133a045c00b239e025401a91d3002247240f082c3007a3d5c01c9073269e3ff406f84ad29e64fca040c0df01c500f602d848901ca4cd401e4011806a474c00591cf007241cc0008761238200448e580430a3a103c0268f5700b61224072803d0dea4eac3d9843d095a3ff404b842f23aa1e840ee81df222e433c0d6811f07b24fa2026c04d295e45ea008c04d025200d48e9801100e3120c0614011807241cc01d8001009a1d848e0803523a6555c37a870100223ff40db81570231004637a93430de64edc9d580e5007241cc01d805b00021d848e083b90016473c023809721de192421780d9050a06bc8ea887b055e099c3d0826900220774a8f404d806a474c01c9073008e47440228f570076116a022c05f01c500d602280350b16017c07188e8806b162c023803920e601c47ab803b01ca01ec3798045239a017c7fe8035219e077c0404035809a017c7fe8051012e14ac02291cd0016473c2738411008e00e483980711eae00ec072807b0de61ee423686a900c2153c04a80011d5202040ee80ef03c2445c8e4811f1fb610bc1a991d5083a174c01a82030db6043408787f30a1d020604b800b239e139c0308095000202d438540718116013202fc03920e606dc052404da396002c8e78045239a) (q (ReplayFast.packedGroup 6 0x29dc4cd8f9b01ba29a203ac07f14f6020c0008a750db229ac00b8237044a171403a40c9800229d403f804d019229bc12a81190106390a08cc07f023601fc0008a750192095453785270fca203c0268e8522650326064836300fe047453640c98192000453a807f0232181c53d86d9027229ac2e2806c8233000408c860b0ad24232064c0c9010601fc08dc607023303ac026812714ce0bf4536800114ea29dc41588130f120c6a064c0c914f601fc5368119023604860008a750222047e3038a76823b013418e8f11000213bc53a411b8282000441e8a4714da29d453194c101423fe429980eb086e060208cc0c914f601fc0268119063a1e144108a630d3629b40008a7513361abc5398a69043a479c53c4119819229ec084c69b065d0326000807f0db229ac00b822510c241842fa883c80ff01fc53580c90db229ea064c57b0d364a9400082250af629c453a863909f6181c53b847501d6032426685e109aa15a4537407f823629ec03f8a6301c319047b2407f823629ec357869b023221ac142807f14d20f4498581a102124bc203fc11b14f6046402682ff0736000453a82850d5e291c5398a710a16246403f8a7714f2196c07086332566250a08dc00114ea04640368a470d6e0f541628a790f9206ac3278a730352298c11287d114d104660008a75023223b453d82c506c104660008a75023207ec5348a6314f2019c0264119800202cc2b641178aa21782088ca7101d620ac40484f525fe043e539888914f1037631d8a630c5e29e4131863914da1674026835f05fe1abc75680dc808f049c023410d90aa0a9206ac0d51131001607b80048047048401140bd817a1d3a085c127261104261d781a88207026c62641018d6e17fa078c33b193903be3568152808304cc282862c800f010400340ed88e615f434d933681d7000403140e996c23d2a070c65b0861010e2cf82ff04c64efc77891ab0f0a1dfc021876f10421e4c14890bd0c26185c9c180e1036a12b416184e903ca4e3a072c263024e4f1c35c88590efd037e7488915025606442f440dd9136246c8fa40c9a69e022480284de817317047888318816b0b740c68758815f10dc4c99192815b1c940368976814f07149c84099a652404c053837318d101d64b682f70d6e0f542d7803a80d30c7418d812705fa2aca027d2c7009d017e43788fc809f1a7c960854f0a7e14dc07986930c6e27d2026c05f006b000454c804f153e00d403a8a8f00d2013453e809909ea0f92026c6af0d361744548882b050a20443ea8809103610dc54b80ad07ca156c8448569009902b6357887323ce1bc424a8a8b15264154a468569125a292a052c3830612438a04cc87300be18ec3038a91151e2a6c21b882b10221f5454b84b110fe13b4321875f0ce9013e74b80358b6e017c01a8a90807b0b1411b4035953200f401a8a9f046e49bc44582c504be190c50f83e4806b00f45328a99018200d4544403d95322a3c21b85c11012205401e8a65009e2a2403a85e3152901d63038a9a809f21cc300403d9532129c54f8083046e005c01d8224806b00d421b8a8e806b0f449858643006a195c54d4035884a3cc493840198d5a0062014c127182a037c1f24023867a4fa2005cc49160d002657f8e170abe378a000c6030c12008c005800910e202d405786370d3a1d7c0648675137a1b3c36a82f100020e6418490e3042900060ec86d50c3a0e44a1980030002013c4ad86cd0b9a16148938be50bde1a6407840238c1200a401a800910e202bc31b869d007a180c001804f00ea1b5404c8c0f18be381466d82dd1d062e1c011876d0f060c740968afe8133180c00180af10e2026435486370d3a142c0528bf7197a382c62585a10c960b746ac8e8316e202b418e812d15cd02b63c2877f0ede4bfc373828b0ae20bec12f90d0814b02bc43886030006026428586370d3a1a6460a8c6505ba02b42b88191017202943c240b9815e0f949df8315280e35ca056c0af0c6e1a743ff80a58ede008c7418b8e8133279c6ff8e2719a638c434c85a10d0218444ca831480eb00d401e8029001221c405784a100ea279c1cc924480eb02bc4388009006a00a43018003009e00f403a85a101323a246078c5f19b6192ca6b8d69106234ba04cc5a117ee32f4625864b29ae35644188d1480eb180c23a80af001200d40148003007a37bc2308399247d013e6db8daf1b4e19e46c8403d83b200a634e863700160ce401486cc806b002c8588035067200a201ac0af0c3a180c43880750d76002c31b80c30f56448401a86d5009e19d201ad1651cf900a605a86370b0e13f4202400b819e026c04c8871015e002c01488a70bca222c978845680531824301801b005621c4014920d044600f2014c60920861a74197802d0c06521404b801b013621c405784a10c6e00a2005c6090056033c00d80b9044619a482140098c12002406a802b0c06092401686432566033c00d929f0136026405780ad014a420436983d1072218744c0800b006a28f411a8906815b002406e8643015a51ec90640ad8012037401692b3012e006c04d8871015e128431b869d12da0cbc014c6cd0b9a4a6c5f68585089a00a4056951a807b03540158249005a4acc067801b253e01d451e8a19120e0ddc4f5400981de037402780e50c1218dc0748603000621c405784a1016a) (ReplayFast.packedGroup 6 0x1ce0b1802700a2055407e8075009e4c7c0398151013a410449b8149036a3f3430a88648293054485a927f09b101ce98f92a3009e009c03a8155173e04b40a48bc300a224dc5dd9041029e2f04142836307c603ac21b909b200a05bc78681e907f60ffc039937f0f4e420c15a83c505c501460aa802700ea013c98f815900a22e7c0968169029318145e280eb02fa3b7a028d31f009e03f4013815502b2058403a815102924104096809d02ca3f34166915d00a2417a0b2c0a1174a43343778224813b4104861816f036e4d3c04e414980ea05445c8812d0291056607e8075009e4c7c9f5898b104e05640a890cc82b34a8c98f8b9f025603f41b1804f00ea009c0aa93eb1316491c4138159063a1e144078b931786021c90993bd1ff202845dd91a706de2f1a0acc12b0c0a1fac0759485139605645dd8b9311ca2f120acc15102b22e747e6415581fa2c5c0aa812b01fa2c2498f8b0b00ea013c28580d682ab4a8c07e8b09263e01d4013836313b615e426c88650d2e1454216804b02de0feca9181a70b8e0ec458c8323161905264ed9040804f01d407e804f263e05240aa8027173e0c945844027809e4c7c95180fd0292055403a88ef0fd21e2401383630639058e98f816082ab01d40138141163a0584820414980ea04d402740fd809e01d407e81358ab203aa07ec60901fa4c7c09a822502c2433207ec0fd026a089207ec07502aa03f409a816281fb11cc03a814901fa484a0b1c1492426450439b816302d10556951931f07f607e40b58129937a4c2a027c04f02ca04a40aa85bd18090556027807502aa2fe40b2812902e62ea498f8bbf0d360d1c5e88867180504a6027807502aa2fe409481738abe14aa094c1650af6013c094815502822ea403a8bf9026222540b4c22520e104a60b2857b0251059602792a3175201d40aa8bf9263e2efc1b18bf305fa14ac09884350abe44ca0aac1550b02013c9518ba9263e2efc17e83630d364cec60490b110f230120aac52b2546013c3048c05263e2efc3038c070d560d8c03a8ba9162a04b44a38785101e1dfc17e882b17e615fc2dc836f181104a631e9522809f181c027411fa36a46bc23c91be821b05bc1ff815481f30134470810e81db172408f405598562eb4150404f88ea4c7c0948aa902ca08d407c83510a56013c0ab8087276605d2027d2a306c604a402680ed263e2aa407c89470f0a203c0b28235085a49c457b8351254640142958055009e3bf42419076809f050429a804e80ab1a6c83e81410d82111c02a40f982ca4c7c0948aa9046a03b452b804d0a5604ac0998ae901f205f40bc817310ca19240869003036a05a488e410da4f2215443a810d23162a0a0bed485252e3f520b9c0ed0a5604a452b812b009a04cc57480f902ca4c7c554823502f2163c0b94179a63e14ac1a8897e82e714ac52b812b009a04cc57480f902f205cc324886482f3295c095804d026605a4574417382562f5c7724169834e49fc00e80310c12197207cd005269e022423a93b30a7603e493f875a825314ac0b280ed263e01dc0b9817d046a04a4802808908ea05849d980d301f209345d8817902d242e2094d31f02fe092c42a802f27d204a47aa417f9ec205a40b08f1682fb31c40968b4282eb41ec83e848520e905ce0b992a30a5601dc98f816518e208d41b1825b000233320b9c16525460d8c98f8173063a00043c291131a4905ce951816506c60bf42958077046a4d1a0b2c52b02ca333c98f8d2702e637f20b2d2a306c603b498f8d270a5605d434d857f071605dc0b28ccf17022be40968363085a111c4cb8e2882ef4014043853e82eb333c57c8b81025a14ac707855f23b6388a0b9c609015e38a20aac13716d902e60aa8681017105c62fb8c3e82d74d440c3405f8d3642c44f2950102ca112c904805e82cb4cdc062415982a211842ac847521ee4fac84f415796722f34244848323b1055621d9261061904be097804c82a70d6c959414d8002182a0a1c1430db20f2c2bc897b0a9e08840758a150f561c4c4458b690b31050e00089d8827b26f406c86d7059219d2012cb6d06b205142b287f50f7234c40124137824a05cc094c1691e2904968348efb04a6419a090c2cb112d047e31d8224823b469c1f2411b85ce217a088c1d10392091c366410f80022af4075810f1572220455d410f821e000455e410f821e2b0c36c8ab5046e2aec44585c50d4a190c55f844301d5043e2db85790ad2181c55d847501d6043c55f8075044a044208cc59d208a464a079c0f30a7d04463548461172e13548da8f4f0ce612241ac9271045e202440a8e8a821f15e4a804027804e04bc0988b0881bb25dc21b84390f3e2dbc0968cb0819304ec03a405580aa491c09e817d241101fe3d5908880eb01d408f80c90a9e043c362836300fe000453a80dd04aa29bc536804d10d616741a488091022204c3f387891276146ca94910314ce1eac496410f80fe000453a80dd04aa29bc02686a10d621acc53b8a7114ce167428188ba81bb01d40008a750c0e29dc03f8a6d01d620ac40492ff14e203747cd862f021d037603f80c90a9e181c53b800101d615e4538846114da291c090838b14c6089436e83c2819301d4064807f14da000453a80dd148e54a43038a770ad204442bc8a63044a1b744c440dd80ea1a6c0008a750c0e)))) (q (q (ReplayFast.packedGroup 6 0x2702002c157000a037c02f890f0002181c4dc828f015a0432002c05f000a2424002805f10da05a4048808f03da020c09681b90e7a1e0c18e400582d2003400281ed10d100160b48091011e06f439e8783001a0014471816911ba1bec434400d85ba00140b4808f01260a2400681ed009a01e443b400d82d21dc439f8091011e06f2002c005001a16dc0b2400d91ba023c0b1828f0da22522002c1570002181c02f822502ae1acc34d8111012202540478093051e00147f78ff71f9e45447f6800d1ff6176475d8ff4801b2ac400a400580be08940b4811101be024404a80930dd6001488a9189001a029c8a8950b22fe21a40a48920800b017c08886eb000a130475d804f00c501e61b282fd011e024c16e807882d3017c08888a902ae023c04980010c0e23341478291015b167446d405f91ae017c0ab869b1dd9017e0488095015a1cf439d878325fe1e4c2b981570d5e1a6c08880df119226cc4a289ff11fe04cc4cc8ec112e20ecc247927b24de1574080927f048a017a056c1110122023c0b480ad119225145bc89fe82d3044406f8091011e22e44978b79135d02b60888091011e05a40de80ad03da221a0b4c8ad1182218c09887650aaa23120b2c0011291058e3038157944e037c4e3811111a60244047816310061d040de81ed11450446048809502ca15f4088876b25fe206c5138723140e1a7c000933b14661fe4521411182ca044449180df138e023c4558904822305940b589fb02ae02540478a2702d21ffc3e988210222290c7098a33096610dc4f4411182ca1fe4088416b82ae05940478093016616f45198a2702d21ffc41087f9148609cc72d832e82af05944d0816502ae1e6c4008a2702d305940b1c091012a355c50b41598d6616ba0a4c0f5120503f63918a0281bf037c01385690122023c0a48939110e020c0b288c1025a03f44c780c12422259a0a4c0270a9e1a6c0a4815911423a0c4564159804e153c0a4815902ca218a0acc0270a9e0524041813101fa05643f487892832058c0b2c8d71f35058e45a80c111610566013854f02621d948f58a0a829302b439e87830fc6052409985210d02140c18b8083111905260268925127d02b6048808f16f202b206fc11102b2037c52187f9104605242e68a0682b3044406f8a430ff220943b9810d0c76248a086c08f01260a4206fc95511ae0434491815901be234c0488095011e1b342bc8a271dee281a0acc08f01261a7c50381490ee20a42086c0df0b2a281c4698091012a023c513872310061d04086415791fe25520a4c0df11a60244047873f021b2de44aa40df8292055c5218d210d0e255408683b90afa07f4046926706c605644d080df01ab035406c41598c6a09cc159415792aa0524086857d000228cc3fc88250f3a23fc4d083cf0e6618ec179868b133e13f20a4c1491486248c0888155811e024c47a4149a44604342be8149272a0d8c0488093267625541128e951de23a041d589a08293488c5198923011e024c16c828d0eda201c31789e90b9a2bc4503410d821a2552088c001146504360fe940910ba0d8c9e182d901220254047809312460a2403c876b0d024bfc2bb8a2681fb284447f40cb91ae118a056c12f037d028e02180e4813b049c35e8a4f0cee411204cc0010b9a19d40a080ad0b1239a4971408b80361e3a041c08306d2028c04580990c0e2eba04cc36301060da4051808b17524a8c2b48ba70a0603ac2a786ad02a211842a687ed0fc224949c98b0927ee2e92041c08301fa032c04c8083013a022c09383632546153c3d48bbd0baa2efa07ec3631165032e04e82d506c6020c95186bf06890266041869b0116049c1b1809908462c2a04ec08b024e2e7a045c3630132022c22e81990811022e04c809d03fa0d8c09380fd06e6022c041869b06c6026404e8409019604341b1890b013104361b1812727d64a8c2b48a0d1f064acc89a816c819703d4088409d86c6049c04e80cb01fb05840b340cb81060d8c2c692a2813b020c1b192a30ad2050204cc1270131019e01393d280bf144c10d404f8bae2cd42438be6804f0ff4013804f263e1a6c03388a70afa07f423989e502c2017c94c80f701b2181c00082ef02e211d4138814480bf03ac033857d07ee3e0c959805e80cf4c7c0b0860708ea4a8c0a083f7004e013c1b1931f00ce0b8404e80cb016e4ed44b940cb9956373490c8d0a816f01dc2ac8f0c813b0b8402680eb15ca2abc57782fd086a15448994067a54605041fb8027009e4c7c03384ed276602dc04e80eb01fa1184216938701961234125823514aa41dc7ad8fff110612740db83ff2289027603393b302821a6c0b7929d01da4a8c0a080672766009c98f809c81fb4ecc27683f7004e013c98f80eb08c2032c11a835102ad02de95193b309da05041fb8027009e4c7c48980f70c9202dc00f824b021a03ac2308157046a032e5528557154d019e1fb8027009e4c7c033934f00e64d3c9c385f3049603d4441814480cf4a8c0a083f7004e013c98f869b00ce4b4480293870496032c075846112fe220c1ac88df07fe19c48b088be81974a8c80283f7004e220c086409d86a20432039c0c501d5019e07580c5172e117404481990d96101436a85b280a3019c0874027809e01d409a802700a201cc04e852d2a0102760138051126e03f42bc80cb0a71) (q (ReplayFast.packedGroup 6 0x49c3b9878905164efc12f926f17a5032e008808f001e483447980eb015a1abc23a80cb0cde04f407d87a501d1032e47986af0cde1b0c09e80fb09a902b600882d9011e03ac66b8c971e7e204c3ae8bab24ea31cc093825d00ee0132008c08f001e03ac2db86070196325c61180ad18e6049c11282391756204c16e875d00220972056c00f0196308c0478c97015a3cfc409875d225e2eaa065c0d5001e02b40658f3f10261e242db8225011e0dec1c790f3231a33dc16e8bc081ab003c05680eb019616dc1128607011e049c23a80d501be29cc2ac8c0281bf037c2ac8077016a367a06fcacd08ca2bd206ac0eb0c0e003c05680cb024e11d42db8225011e243406f80d52369037e00785b7044a049c48680eb0c0e02b40658475011e1b0c8cd80d588c2300c16e8d9e8197003c3f780cb150a003c5cd808f186a0d5c07588f10ad2313a065c00f0fde2e6c0478c3506ae16dc11280eb150a01dc4788f55189e02ce802808710c902b63038cd7011e003c07585b71b5631741128c0d06f202d416e801180d64634361890d0022128a047c0ad0c0e003c03c80b3019e023c4b740b388a6540c09440ad8b1a009a007c7c9001d029636185fa801f02b4052800f0b6e181c058c63b08ea1b0c01f81f716cd02b631d869b2535029eaa1877b0505003e951858b001e401c3af8c3a801f003c25088b301d616dc225860708ea17ec9a789ed1bf237cc87d8e02814b1abc4b6808f1345028e3618f9681333de49da919a812b1b0c1a24093810623c2048d19f27663d2a047c6c3004d023636c8da880f30f54445838d014901a6098876680c30a1c8c3405f85da4632028ce3b171e35cc9ec8e30808b1adc20095030671005660781271a5e0d9c66d400f81060112006c88b07aa1adc7b882c5060e4bb441782f10e21002e000800f00a2003402f80b100162b9c5838b010b3e0054465405f83ee01e4579800d00a22b9c530800f160e44c4026400d800201445738b01002a003c5838b01001a2b4c0fe857d00a22b9c005805f03ae027c848405f801e2c04583819100be3e743fe405f801e0144005857315fd014602f800d15a6003c583804d00c201a45438001160207ec028406985e60652030c00f160e21c4580806900c101e60008b0080d324ac392405f801a2b4c02f8069025601e4320808d01664a62046c5cd0e4901e6034805f00f207dc392407980f2202497f8ae700d204ac02f800d15a6003c583857d03fa4a640ea82a303222bfc231938915e501e60008b01001e469c5834069801e2c1c0008b0100c3013486d806880bf00041124015886e2b82007c00116020034569804d058a2acc57f8afb05fa142c007400d809a0f8c0008aff1602005400682bf15f62acc0cf850b240a000a006c0150f92013402f8ab305fa00345308aff07c601e4030948d021e189c5008afa80f32b9c026805f15660bf40008b0115fe1a8435a8afb0006142c4168ae080c3128400583e300be0e5c00a863b001a013408588a501b21d7c27f920b07ea02648ab405f960e005431d800116022bfc45287ab01b21d7c27f86750c86017c573887f087607dc579405f89fe18ec2334015800a0004580804d02160f8c44f8a87002a2c1c2cf913d1566013c051810e809f0e64042401580022c0457f804d009e2bec1a5850b15660bf4007c6ad1e4a22f4001400d80022c0457f804d0216003c543800d15ce00543178b070b3e005c0878afb0a16508c559803d8f561c42006c00f0afa013408583e3007a013c4a9800c809f2bfc57d850b00022c04026810b021e0f2417f93bf073e000a01ec0050002003c5438b01009a042c44f8b0703f6043c4a580431fb20fb407c40158002003c543857d16022bfc026810b114a2b9c00a8b07002e043c0d292fd0a9e253200bd3bf132a479a00ace830ca62b9c000800f16021a7c3438af30c4a10ec7e389531d39003e452863b065e1a143438049001e005432982310b66035200ac3e30016128472b400d86964cec1cb8e98800b001436c8005002a000401e800d009e25d400b86a700bd0036002800d011a082c11b403d801a001401e80050002013c4ba86a7002e18bc00a85cd1406283c2a986bc80bf050c35e404f8002003404880950126286c44582c50b8a190c516828f0b4251b430c4017800a25d41ba88f8802b003400088410ff600140488095002e013c00a805f046e03f450d405f812a023c1628f71208e0f3414c8b37044a218417284052682398c0e381a6809f21043fd881d000a013c030805f046d01860488093143628b449589f1250619f48f0405f824e202c0c6811c809f21043c082c5000a08dc4ba906d1291005e40e87fb002d00563fd87950122025400a805f11fe013a02fc7fb0f2a263c47f8014802f0014048809500be08dc3fc803d024e288400b87231256281202fc0050122025450d8723140624ac0658012809f1c8c4cc40158122025449c87231289003600a80050122025400688b9000226e4497804f12ba0d844d4805f121e17d44d789b30cca477202fc08f01260a44a4b90f2809f013c49780150122024c1a58ef11305013e00089b9001a22e40488095138205543fc890f104617d440089af0e4626ca00ac005024e25741ba88ea801b24bc00281af000226e403681270122024c778898307b60d2c35b86d700c2) (ReplayFast.packedGroup 6 0x157c0c74111801e36a207cc307093502be057807101f1043e03b8baa815f1f3c0574101828201dc0ad8100821b04b40988b7282033c0408a900527660e0207cc0af001a35a407c80fd800238d207cc0f90006336c0578059824e016207cc5c5015d039e041800a815f000407c80e7015e01c471a80e7170e385c311843901d502be038800101f2039c6978e35181e533c71d836f01d602bc70240f981ce01c466d40e7804e153c075856901ce2cbc639804d1982332c2a5892502a2020c3f48bab0e5e062a073c0270ad203ac2a780e71a462df47068af505fa020c304895908723882073c0270a9e039c07c8a5915560bf42ea40f981ce009c075854f243218240498d2a81cf009c2b480eb0a9e2dcc68c8aeb0a96020c0a886fb0f0e2fec376818a81ab182457e40d18c1234aa02dc6091709011e04080471256004c1ed87910f560d2c8908100808f034401bc31f0db201b45ad8c99006e1bec5674037863e1b6403680471b421e244258037159d012602d80f900921b2434d869f276a01ec39281171ccd016e22e80498222016c72980491c9a03ac06a8e4b08f2162c72840d58d3a1a7c02d94fb1c8d016e02d80e700925324769404980921b1c2c580d481cf016c07384fb0219039e02486c701ab081433a405b81d61a7434f805b089604a407e80eb0d3a1a7c22580d480b703ac02d812901ce03f6243847d0b163b62073c0eb01ab04a42c5810e80b704bc76d858b0d3e1a74075805b1dae106c8b680fc80b716347468ed900921b1c33a8eb901ce129c02d84e1255a1f5c06a86d51d9104be34e869f0d8e03ac24084fb025e0f9c751869d05c904be34e869f083645b47514129853e12242418ecc823b0f8c1cc41178d3e0502088c69b0d3e087a087cecd1da2120472540fda59a3a8a024c04903321a7411280fd0ce6391c07586c90d3a1a7c363810f1cca12042438e611cbe1374225410f9d4603ac34d869f0902121c245810f0ad63b6a087c69b0d3e3ce42b58ed281fb1b24363809f0d3a1a7c07e844b09ba3a7c075815d1c8e120442240fd813e1b243638e9d021a137407e8e9e821b1a7434d869f021702041d440fd9d3a03ac23d869b0d3e15ac75240fb81021c9207cc69f010103760a181a481230ee48fa40079e9602449a79005022a021c22e8ff12332466ca858006815705048cc80dd20d5027631d8e2501b102060408071000203e40218847104202ac36c809d20b642044e18985137624444d591e713690276038808101f2010c05586d9007e21243f3883f25fe1eac2be86bb0e2a036404e85230a3e03942378071270902ae3d580010afa0efc19782ab00921c5406c87ad01560cb207cc6bb01f601e2072c54706960f240a6408180e2020400080f900862104072807101fa1b645ad818d164903f636c80f9008621043f080e500e202742918337025e148207dc8bd029903e6000806d01ca01c436c803f19f232645ad8da902662b6c8ed40e580e2049c0368001070d03460368834816348845f040958002098203cc0710c39018e2ce85a11c7d01161e8935103fa07fc02283b301b1011603183d1001a01142d64063804e1abc04a86090c0e009c05884750b1e018c068845d00ea020c05286af004e1a6ca61844b17ea14a403c831081a3163c30386af01a2222c36b835121820fec22e813b10a60892068c0270daa1b0c39640b181a21ad432d8fd3062630e4058405f80be3fc2068c14d004e1abc04a865311164c2c22b83d7218202c62208c3a80e30004038404587fe0112038c0b106e201c2061cc3907a24d4414040718b261ad405886570f220f4422b80710f220f4422b80bd0cae30e435a80130c9a03449af863b05e6214c48b89c8816317142c9407180e21b5a056c011010601d204cc099000238a204cc0f91b4602640588e0f199e301c57c8131015a37f407080e4816303ec2db80e5142622cc3e480c3016103ee07280fb0f9237f207dcd27199e14ac0578c0681cb00047148c57199e03e46d180e5180e02d4295807715f103e607c8003000238a411b80431082202c8d382c51c5903e629586091c52009c2a78ccf0ad22be40498e0e81cb049c1b28d2681331b6400140818db200fe01f8d9d010233cc0218841101600046cb80e51e7e3662040c0f90002365c0728d990e42324a01fcac917b635dc03b80e51b3203e4040863b1b2612942308475013200fc0514081810203e60088bda810300046cb8c9301f236740728d9917b6089479f88131aee1e2418e8ac9065201dc2be93f7010227942488f4c81f3365c07286bb19261dd40c6914f01d3210402140e58c0e36740008d970eea324c0c68841008622f44bd4005800a039206fc01126250276074834b0285010e06f80430db2049c00080e90d7a1a946d0809d192903a600086bb02860afc31840df824e0b142e281430d7a19ec35286a310b638b40008879184d010e35b83db00860d143c885ae80870f6c093834b0f22050c12c40378d4a00da002c005008503560028a9c819700149f940b9800a1b82056c43b002202e2047c7cb025a002a008c0e301060134008860906ce0dfc0938aad00c60d8c951836706fe15a40938607155e2a9c08b896a80230d9c1bf81271565003e2db800f044a181c0658c0d001e032c5cd808f17be004405682d90b3a42ac79f8bc11026))) (q (ReplayFast.packedGroup 6 0x46b423d91b2807f11fc24291a8806b2f5400dc01b007e00d42c3805a806b13d400d80350c12218401f858f0d5e01542c382e502be03840c2886105ca001c075805700a6219428b9257034e012202bc229017a022c0794049828e012201fc057003600fc302847480af015400d803500e6172c3e482b880ab4ed400d403580364ed42c5803508ea181400d8035007f0b949594035803600d402d857b01d615a400d80ad1106029201ac01b0d5e15a405e80eb006a00fc026c0ad014900fe225805708a215ec32084da806b006c07580ad0b96029200dc03505ea00d401f86730c12181c3e4875f0f8211d4075801b253e031201fc58500d100d631d803f006a0052024c14100aa05bc52f8a5b14aa1bc4529403f807e1b2c153836b00fe0dac01f86cb0af20a9c0268607004e4a8c0698c4322a21abc1c781e709ea012203fc0d90ec24fc2026c585007f013401f80ad01d64d3c2b486090896181c23a858b014900fe045803e80972db41ac888f08f63d3201fc36b004e00fc07b80d9004e1abc03f403fa722166201ac6cb055900965b68145004a04dc0928a57026600d201bcc95009600fc30380368097182401bcda71596020401b804b1b4100de01b92c70101012e35d8093192a369c01b804b0272023456a87c51a7d024e2b180ea807f00fc5ee404b80222f7201fcda10022026401f8da7243e0bf467a80430e32210201fc0991b420044053803f0af215a4060812b0a7e1d3421685010d1e49c490286c5102633d40258789277e2b2c69f812d16ae3e6c0ac80f1068205bc049808d01da04da060cda100220d5404c40a7813216740088acb026247da01bc6bb03b22d5c0008c95006e011c0968cf51a7e4c9402140498092029a05ec04911f502e602493ce816f012418540b58092156a059c0491a4102c6024821a815f012456e40a980920872051c049123d024e024813e80cb0124032408d8092266a045c049065d020e024823a80fb012499d407780924b6a037c0490dc901ae0248e8280d30124399405b80921c7a02cc0bd01cd0136320801580921b32007c0490151002636c80eb00e2002498c86bb03b228541b086bd1082202c3c0889119e243cc648400980e21b6467c8c9905fa03ac0588da0800f005430480150012001c0884009801e0054013805901d615a40048aab009a2bac03a8af527261fa43c491928013005400480ad0afa016401381610ad207f403d80eb00b634645fd80691c19016e00780eb086a01ac00a80ad004e153c02d406b802a0024056857d00b2009c0b0856903fa01ec0758c731756332c034c07702a21b0c78e405b8262390a007c05b002a003c3048e0080b30054304806b0012005407593f700b2335465a8437105620443f3806919824b546654069802a1c9c0344059802a01a40608059001e359202cc05900d2005450e860080b30164035c009002a4fdc00a806900d6030409380eb0c0e38cc66b8d671032380a034c007002a003c0594007800e01a40358cd480d3003c00a400780d2020c00a800f000e0344035806f00d2020c00a800f000e0f8c29e801480df0054007806901d63854098855f1c423f9406b406b8c120052034c015001e0352003c0150c12001c62d801502120022003c285002a00243048a1d1816089407587ab125a2bf43618077000d0056004801500d60204963808d002a01f4035806900de325c67b818d01d101f60248009002a02042c0806b063e0a72037c6d9002901ae038801480d30054038837c802b336c0348d69000238d402d8e0501d610dc00a832280d3012400480011c6a03ac713800b0ab2266a02ec0490199016e02480cd0013002402d800b01aa002402d800f0015016e05780090db22b32004c0eb009200242bc873300b601a40008e35015e36bc02e808318be303c03b80b480d301a436c80af000236a2034c06b00ba04b4041806d1e1e010a02ec05b015e0172004c05b015e002402ecc970db2336a004c08100de10b4035854b0282016c04180af1b5e002470b81ed226601a403e841305fa0c0c39587e903121d0456b81e303461cd49bc8e8f0ad60172037c05b010203f4035805b0102152c0048e17028210e42b5909a80d7016c057872916b1016e02d8609001e2e1202dc60900de01ac02d8579014605dc096800f1c4202dc605406f80de01ac02d857902ee022c4c593e7001e1eac00086070e2603647108153181620f4124859901fe0512037c05b015e4f4a02ec55f00d21cac096818f00de062402e892522e6434c0a5814f0fd20c043a083e903461cd405c840b08b24acc84f406b8282028c096805b0c12024c03b806b0abe003c70a40938c12028c5fd8c0b0abe024a035cf0d269e4b2422e8b97054200748b0405b814602bc2a7856900d6016c0f6803f012602ce3048da880b715a42a780a316e6024c02d406b810615a40a080a3021a1b0c82c859700d63c04a5692ab02260e02035c06b21ba53244fc40a3815e2cbc64b81ed1996028c2b48cc1124a1fa4397810f022d028e66580af192e2cbc0f68bab00ee028c660811727362492051c0b323fe2eac03b8ccb0ab215e40bb8153014611843038cd68167332c2ac80af192e2cbc0f68c7302a204042b480b28203020c660854b217e2492059cccb0ab202bc0418bab071e01dc08080b31efd045e0418cc10a96) (q (ReplayFast.packedGroup 6 0x1f2431d80112812162400a4011800207dc225810b011618ec07582f3002219d401f866d0552182c0e688610bd61d8c07d8768807f0bcc31d86750c860004004825f1f46002c328860a802325b427f885705e618ec04584ff12c60e543b080c68013002400840038012000a01ec009185100ee0049126807300244fe40378012358a01ac00919a500ce0048df68063002468a402f8012312a016c009197900ae0048dfe805300246c84027801227da010c00916e1007e0048d5880270024676400d80123162005c0010012004460a80290012004c6db83e50016007c6b9800d1a72046400180c30145007e004800b07ca0e6c9df877f25fe014200ec6b707b61e4418383b1000249fc05b81a680270f9477f8013003a0f6c35b800b023a03e200ec00907ca3bfc0058b8f1a72007470f87c3284e1e1c3f38007251a002400080110876020c705401d80120f9469c82fd1dfe004c1f18a3f148a15e40038e310a161ab40008069284642a4031877f00064bfc3c586b50f22195c077948d0772036460a8391044a15bc19980db234608cc3e3401380120f946b9800b171e023c003400b800200240108e0b003a004c6b983e500b200449df877f0f161e242a3801f0015008e41580ea804300240098d7307ca01640088509277d007e004800707ca35cc17f8a451c62142c2f383271a720bac001401d8012004c0458a451b6e07f4041821701a624cc4f0896e802715f40348009148a004c1ee8001002206942a7892c8027000400480071c62142c0098db707ca1e4400180632846007c69c40138012001c1f2808b03fa0034978930d1a720644718836305fa0c543bf92ff25c9003e31a826f0caa0a4a004c00f0012257c040400980e200240008081001e17d403c804310821e0407186bb073248ac36c8c99277e3502007c001010215e400784bd0025002604081f700e2009c004905b0039002600486bb004600760048127003a1b64010818d192100262db8008803b2104021801d12f5008601086bb103a020409c81d9000e00dc56a850b031a31f460c8c9b23ce16741f2833f016a31a2013c06d008621043c0880b024e469c2dd867f062a0f941d08080804300842be807d01b900862db8046803f01ac93783db0b4e12fc30d8f80802300840058cdf003e2e2409680111b6607b42a4800726fe013c6b740218016337c00f8b89002236cc6998e2b02a204d411e401f803e35bc00e80210022009c01e8396804f007c6b7801d00ba12847158c45001600442a480851a6605843314021803e00846b7401f811628d400f80231a66002c66f8e2b243224ac70d40238f56039406c401f8022318466f82ff073636cc51a801f0d6e02d43d58629094238fc5f78c450e2a31d48a6880307de1e748fa401f9a6638ac0088db3077631841cd800b19be00e42f38e3f0f1a02a43ca868d0cbd004601182c51a66007c66f8c11044a38ac17e8011062a1dfc3c5862f0ca61ab445e8003043208d406f873923060ee4118868d0c4a3aec8be85450ba6440a011c01f18c2337c71f8e2b004635bc5f782ff004e2e246088011062a00ac3bf80030f2602443c84027803e0f8c013402b8d52168466f82ff18c228bc60883151fb202fc8f887850efe0b6c16f86450326065c3b788211476032c14886170a1a1f3405084968047007c63083e307a2020c00687911c0e01140118d33000645d45c480bb10ea0284608822509e1007e00f802b09722034305402b9c7e01a43068095005619b43a880b1005e00cc457402b805630e4305402b946a4d7c0158b8905e618ec154809f007634cc6b78cdf000e065c90b402b85e60272013c083004736cc51a81fd004a008c6b74025867245d2011cdb300d607f471f8c61146a098c4b783630d96337c011819103ae075415e824702563e1495f83b911c1008e7788cde804328d43e481f7011605ec0038e071c36025471f85050766310c3c886d70006190c34c401f87a21f240229408803b18bc035401b804603ac1048025003a0134011856925663e0c01080330e9611d400f801d0b1a006c36186050be2059c11380c8803f00740128209004603ac05680a5003e00b4959401f8242036407a801d004a008c2c6820901d615a405292b300623e0c02481d3004615a4012801d041203ac052847507ee006c3618605044a02aa00ed3bb003a04849d3401d80464d3c01283f70b0a1634075856900361b0c9da8115003a02b404492c900be034c00f807b04fa041c055401d80461b0c01282090ad2006c00e80eb015a021c03a8b91173204c41c0401d80464d3c012858d041203ac2b4801b00224b240438381003a292402481d2804b008c1fb8569082d008e033802729924a8c01386af004a048c0af8065004600742e1806e804b006c01f930b0cd2009c802803500a6015c02580550af615e42c3951d113a050435d8105005613540124057804e401401a857d00aa163c26a894080574c2c2f6802a80ab00fc2344053804e401401a807513de012e01f8589185d00fe1ef80270c1200fc27d87c10e2500fe01a8027200a1354075402b8e1e09044b4402781d600fc01a92a3004e0e3c3d5860708ea01cc633867309fe4c2c06c811b0056026c04b936b0206012c46c8ee9090612240309014807f04549d9803e809345840ed81a6807f00d4075811f007e) (ReplayFast.packedGroup 4 0x106003c00d80010012000c005859f001a001c013802d005e00ac008801f0026049c00240138a161d4c0184011800e006c006802b0a1600b400080090006002c2cf80110052508c02780308023006c0068039008a0092007c01b00020024001800b0b3e003400380110116020c01683890052008401581f70066010400c801f003a00c2001c00f0f92006c0008009001e004415f819f00061674059800d000e00b4015817b00520084018850b003e0bf4a0b8197077623da007c62f0b9a02bc04a801b007600340008009005a00ac05a80a900620be435682fd0c9a3c94001400d8036129c04a800d0c5e194c007840304620a4c00883d100ed0036003801b00161254006803b0ade1ff44038001234e0022006c00700360004004800d0c86195c3298003001612546d6881f100e008a006c5cd001a006c00084a70c5e1284003800b092a18ec0ec822507324672006c01b0b9a18ec00686d708a6033c4f089a2801b222c2e6863b0c5e0004075801b0d6a000c3508691000e002c004859f1056202440d91e100b2097c520803d001a412c2858a3b0025003e2538015012a003a00ac653094e000405a80950dae02a442183dd074e09e4326824f0172000c0ec8225072221f2007c17b057e003c616400d806a00dc00b800c8023)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40059 : (runProg 6 (evenMask 217) (s40059,get4 s40059 0) p40059).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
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
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  intro h18 h64 h76 h84 h90 h94 h100 h111 h112 h116 h120 h127
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u47 := (R u111 Z2401 111)
  have u109 := (R u127 (R u112 (R u111 Z2430 111) 112) 127)
  have u107 := (R u127 (R u112 (R u111 Z2433 111) 112) 127)
  have u103 := (R u127 (R u112 (R u111 Z2435 111) 112) 127)
  have u79 := (R u127 (R u112 (R u111 Z2437 111) 112) 127)
  have u48 := (R u112 Z2454 112)
  have u52 := (R u116 Z2666 116)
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
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s40059 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3739,Z6965,(R u1 Z4 1)⟩,⟨(R (R Z805 u76 76) u79 79),(R Z4560 u109 109),Z7668,(R (R Z805 u76 76) u79 79)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5155 u84 84),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2665,(R Z5726 u109 109),Z2665,Z2665⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4004 u76 76) u100 100),Z7122,(R (R Z188 u76 76) u84 84)⟩,⟨Z1074,(R Z4774 u76 76),Z1074,Z1074⟩,⟨Z1825,(R Z5329 u90 90),Z1825,Z1825⟩,⟨(R u57 Z2947 57),(R Z6238 u18 18),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4176 u84 84),(R Z7293 u18 18),(R u71 Z369 71)⟩,⟨(R u57 Z1244 57),(R Z4892 u76 76),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2083,(R Z5443 u100 100),Z2083,Z2083⟩,⟨Z3373,Z6738,Z3373,Z3373⟩⟩,⟨⟨Z563,Z4364,(R Z7497 u18 18),Z563⟩,⟨Z1409,(R Z5024 u107 107),Z1409,Z1409⟩,⟨(R u126 Z2393 126),(R Z5594 u100 100),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3564,Z6847,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3806,Z7022,(R u65 Z23 65)⟩,⟨Z897,(R Z4635 u109 109),Z7713,Z897⟩,⟨(R u65 Z1698 65),(R (R Z5199 u90 90) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2761,(R (R Z5790 u107 107) u109 109),Z2761,Z2761⟩⟩,⟨⟨Z267,(R Z4042 u76 76),Z7158,Z267⟩,⟨Z1118,(R Z4800 u76 76),Z1118,Z1118⟩,⟨(R (R Z1921 u103 103) u109 109),(R (R Z5352 u90 90) u100 100),(R (R Z1921 u103 103) u109 109),(R (R Z1921 u103 103) u109 109)⟩,⟨Z3018,(R Z6378 u18 18),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z427 65),Z4239,Z7337,(R u65 Z427 65)⟩,⟨Z1346,(R Z4937 u90 90),Z1346,Z1346⟩,⟨(R (R Z2159 u46 46) u58 58),Z5471,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3424,Z6756,Z3424,Z3424⟩⟩,⟨⟨Z624,Z4415,(R Z7527 u18 18),Z624⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5075 u84 84) u90 90),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u57 Z2518 57),(R Z5619 u107 107),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3608,Z6874,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3859,Z7049,(R u1 Z42 1)⟩,⟨Z954,Z4714,Z7754,Z954⟩,⟨Z1738,(R Z5252 u100 100),Z1738,Z1738⟩,⟨(R u126 Z2818 126),Z5864,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z305 7),Z4083,Z7196,(R u7 Z305 7)⟩,⟨(R u7 Z1148 7),(R Z4822 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1957,(R (R Z5374 u90 90) u109 109),Z1957,Z1957⟩,⟨(R u116 Z3106 116),Z6542,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4280 u90 90) u107 107),(R Z7407 u18 18),(R (R Z489 u76 76) u90 90)⟩,⟨Z1373,Z4956,Z1373,Z1373⟩,⟨Z2193,Z5515,Z2193,Z2193⟩,⟨Z3458,Z6788,Z3458,Z3458⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4455,Z7568,(R (R Z678 u30 30) u46 46)⟩,⟨Z1564,(R (R Z5094 u84 84) u109 109),Z1564,Z1564⟩,⟨(R (R (R (R Z2586 u18 18) u52 52) u54 54) u58 58),(R Z5658 u100 100),(R (R (R (R Z2586 u18 18) u52 52) u54 54) u58 58),(R (R (R (R Z2586 u18 18) u52 52) u54 54) u58 58)⟩,⟨Z3649,Z6900,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3974 u76 76),Z7076,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1028,(R Z4749 u76 76),Z7804,Z1028⟩,⟨Z1773,Z5301,Z1773,Z1773⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6074,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4130 u84 84),Z7249,(R u7 Z337 7)⟩,⟨Z1199,(R (R Z4847 u76 76) u100 100),Z1199,Z1199⟩,⟨(R u7 Z1981 7),(R Z5408 u90 90),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3321,Z6686,Z3321,Z3321⟩⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u107 107),(R Z4324 u100 100),Z7457,(R (R (R Z544 u76 76) u79 79) u107 107)⟩,⟨Z1393,(R Z4992 u100 100),Z1393,Z1393⟩,⟨Z2258,(R Z5555 u107 107),Z2258,Z2258⟩,⟨Z3519,Z6814,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z713 7),(R Z4498 u100 100),Z7612,(R u7 Z713 7)⟩,⟨(R Z1600 u79 79),(R Z5121 u84 84),(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨(R Z2637 u52 52),(R (R Z5683 u100 100) u109 109),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3708,(R Z6932 u18 18),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3775,Z6986,(R u1 Z9 1)⟩,⟨(R u1 Z827 1),Z4584,Z7689,(R u1 Z827 1)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5161 u84 84) u107 107),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z5745,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R Z4012 u76 76),Z7131,(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R (R Z1097 u18 18) u30 30),(R (R Z4784 u76 76) u90 90),(R (R Z1097 u18 18) u30 30),(R (R Z1097 u18 18) u30 30)⟩,⟨Z1833,(R Z5334 u90 90),Z1833,Z1833⟩,⟨(R u121 Z2952 121),Z6310,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4191 u90 90),Z7300,(R u1 Z389 1)⟩,⟨(R u121 Z1276 121),(R (R Z4905 u84 84) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2093 57),(R Z5448 u100 100),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3380,Z6742,Z3380,Z3380⟩⟩,⟨⟨Z569,(R Z4376 u100 100),(R Z7506 u18 18),Z569⟩,⟨Z1413,Z5045,Z1413,Z1413⟩,⟨(R u112 (R u111 Z2484 111) 112),(R Z5600 u109 109),(R u112 (R u111 Z2484 111) 112),(R u112 (R u111 Z2484 111) 112)⟩,⟨Z3570,Z6856,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3823,Z7037,(R u65 Z28 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4644 u109 109),Z7722,(R (R Z914 u84 84) u90 90)⟩,⟨(R u65 Z1704 65),(R Z5206 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2769 u125 125),(R Z5802 u107 107),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z271,Z4055,Z7166,Z271⟩,⟨(R Z1126 u94 94),(R (R Z4804 u76 76) u107 107),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1925,(R (R Z5357 u90 90) u100 100),Z1925,Z1925⟩,⟨(R u57 Z3032 57),Z6410,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z436,(R Z4256 u90 90),Z7364,Z436⟩,⟨Z1355,(R Z4941 u90 90),Z1355,Z1355⟩,⟨Z2164,(R Z5477 u107 107),Z2164,Z2164⟩,⟨Z3430,Z6760,Z3430,Z3430⟩⟩,⟨⟨(R (R Z649 u79 79) u109 109),Z4427,(R Z7539 u18 18),(R (R Z649 u79 79) u109 109)⟩,⟨Z1485,(R (R (R Z5079 u84 84) u90 90) u107 107),Z1485,Z1485⟩,⟨(R u121 Z2542 121),(R Z5626 u109 109),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3613,Z6886,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3863,Z7060,(R u65 Z64 65)⟩,⟨(R Z966 u84 84),(R Z4734 u76 76),Z7765,(R Z966 u84 84)⟩,⟨Z1758,Z5258,Z1758,Z1758⟩,⟨(R Z2848 u56 56),Z5990,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4091 u109 109),(R Z7205 u18 18),(R u7 Z315 7)⟩,⟨(R u71 Z1163 71),(R Z4828 u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1962,(R Z5380 u90 90),Z1962,Z1962⟩,⟨(R u126 Z3205 126),Z6574,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z493,(R Z4291 u90 90),Z7418,Z493⟩,⟨Z1377,Z4962,Z1377,Z1377⟩,⟨(R Z2210 u47 47),(R (R Z5523 u100 100) u107 107),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3472,(R Z6795 u18 18),Z3472,Z3472⟩⟩,⟨⟨Z683,(R Z4470 u100 100),Z7588,Z683⟩,⟨(R Z1578 u63 63),(R Z5100 u84 84),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u116 Z2599 116),(R (R Z5664 u100 100) u109 109),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3658,Z6911,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3979 u76 76) u84 84),(R Z7084 u18 18),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1047,(R (R Z4754 u76 76) u84 84),Z7819,Z1047⟩,⟨Z1782,(R Z5314 u90 90),Z1782,Z1782⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6130,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4138 u84 84),Z7259,(R u7 Z341 7)⟩,⟨(R Z1207 u56 56),(R (R Z4859 u76 76) u107 107),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u7 Z1993 7),Z5421,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3326,(R Z6717 u18 18),Z3326,Z3326⟩⟩,⟨⟨Z550,Z4332,Z7464,Z550⟩,⟨Z1397,(R Z4997 u100 100),Z1397,Z1397⟩,⟨(R u112 Z2280 112),(R Z5564 u109 109),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3525,Z6822,Z3525,Z3525⟩⟩,⟨⟨Z758,(R Z4507 u100 100),Z7619,Z758⟩,⟨(R u64 Z1613 64),(R (R Z5128 u84 84) u100 100),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u116 Z2644 116),(R Z5696 u100 100),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3715,Z6941,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3782,Z6996,(R u1 Z15 1)⟩,⟨(R u65 Z845 65),(R Z4603 u107 107),Z7698,(R u65 Z845 65)⟩,⟨(R u1 Z1672 1),(R Z5181 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z5757 u107 107),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4018 u76 76) u109 109),Z7140,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1101 u18 18) u30 30) u54 54),(R (R Z4788 u76 76) u90 90),(R (R (R Z1101 u18 18) u30 30) u54 54),(R (R (R Z1101 u18 18) u30 30) u54 54)⟩,⟨(R Z1843 u52 52),(R Z5341 u90 90),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u121 Z2957 121),Z6330,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4204,(R Z7308 u18 18),(R u1 Z398 1)⟩,⟨(R Z1282 u90 90),(R Z4910 u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u57 Z2100 57),Z5454,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3386,Z6748,Z3386,Z3386⟩⟩,⟨⟨Z599,Z4384,(R Z7515 u18 18),Z599⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5057 u84 84) u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u112 Z2491 112),Z5606,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3579,Z6862,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3833,Z7041,(R u65 Z32 65)⟩,⟨Z921,Z4686,Z7741,Z921⟩,⟨Z1714,(R Z5223 u100 100),Z1714,Z1714⟩,⟨(R u126 Z2803 126),(R Z5812 u107 107),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z292,Z4063,Z7178,Z292⟩,⟨(R u7 Z1132 7),(R Z4809 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5363 u90 90),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z3046 121),Z6434,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z456,(R Z4264 u90 90),Z7378,Z456⟩,⟨Z1362,(R Z4946 u90 90),Z1362,Z1362⟩,⟨Z2173,Z5495,Z2173,Z2173⟩,⟨Z3441,Z6773,Z3441,Z3441⟩⟩,⟨⟨Z653,(R Z4434 u107 107),(R Z7546 u18 18),Z653⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5084 u84 84) u90 90),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u121 Z2550 121),Z5639,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3627,Z6890,Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3875,Z7064,(R u65 Z68 65)⟩,⟨Z975,(R (R Z4739 u76 76) u100 100),Z7777,Z975⟩,⟨(R Z1762 u100 100),Z5271,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u120 Z2852 120),Z6010,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u71 Z319 71),Z4108,Z7220,(R u71 Z319 71)⟩,⟨(R u71 Z1171 71),(R Z4834 u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1968,(R (R Z5386 u90 90) u107 107),Z1968,Z1968⟩,⟨(R u127 Z3255 127),Z6610,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z503,(R Z4300 u90 90),Z7438,Z503⟩,⟨Z1385,(R Z4979 u100 100),Z1385,Z1385⟩,⟨Z2244,(R Z5528 u100 100),Z2244,Z2244⟩,⟨Z3501,(R Z6800 u18 18),Z3501,Z3501⟩⟩,⟨⟨Z696,(R Z4476 u100 100),Z7592,Z696⟩,⟨(R u127 Z1583 127),(R (R Z5106 u84 84) u107 107),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2613,(R Z5670 u100 100),Z2613,Z2613⟩,⟨Z3672,Z6919,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z158,(R (R Z3986 u76 76) u90 90),(R Z7091 u18 18),Z158⟩,⟨Z1056,(R (R (R Z4759 u76 76) u84 84) u107 107),Z7833,Z1056⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R Z5318 u90 90) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R u120 Z2920 120),Z6146,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4148 u84 84),Z7267,(R u71 Z361 71)⟩,⟨Z1222,(R Z4864 u76 76),Z1222,Z1222⟩,⟨Z2043,Z5432,Z2043,Z2043⟩,⟨Z3341,Z6727,Z3341,Z3341⟩⟩,⟨⟨Z554,(R Z4339 u109 109),Z7474,Z554⟩,⟨Z1401,Z5010,Z1401,Z1401⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z5579,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3533,Z6833,Z3533,Z3533⟩⟩,⟨⟨(R Z780 u48 48),Z4531,Z7637,(R Z780 u48 48)⟩,⟨Z1623,(R (R Z5134 u84 84) u100 100),Z1623,Z1623⟩,⟨(R u116 Z2649 116),(R Z5708 u107 107),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3721,(R Z6949 u18 18),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3789,Z7012,(R u65 Z19 65)⟩,⟨(R u65 Z853 65),(R Z4616 u107 107),Z7706,(R u65 Z853 65)⟩,⟨(R u65 Z1689 65),(R Z5195 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2745 u61 61),Z5774,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4030 u76 76),Z7147,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1108,(R (R Z4793 u76 76) u90 90),Z1108,Z1108⟩,⟨Z1894,(R Z5346 u90 90),Z1894,Z1894⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6362 u18 18),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4220 u107 107),Z7325,(R u65 Z418 65)⟩,⟨(R (R Z1312 u18 18) u58 58),(R Z4915 u84 84),(R (R Z1312 u18 18) u58 58),(R (R Z1312 u18 18) u58 58)⟩,⟨Z2136,(R Z5465 u109 109),Z2136,Z2136⟩,⟨Z3413,Z6752,Z3413,Z3413⟩⟩,⟨⟨Z611,(R Z4391 u109 109),(R Z7523 u18 18),Z611⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5063 u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R u112 Z2506 112) u128 128),Z5612,(R (R u112 Z2506 112) u128 128),(R (R u112 Z2506 112) u128 128)⟩,⟨Z3594,Z6868,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3840,Z7045,(R u1 Z36 1)⟩,⟨Z938,Z4702,Z7748,Z938⟩,⟨Z1726,(R Z5247 u100 100),Z1726,Z1726⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z5830 u109 109),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨Z296,Z4071,Z7189,Z296⟩,⟨(R u7 Z1141 7),(R Z4816 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1952,(R Z5368 u90 90),Z1952,Z1952⟩,⟨(R u121 Z3059 121),Z6506,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z473,(R Z4275 u90 90),Z7387,Z473⟩,⟨Z1366,Z4952,Z1366,Z1366⟩,⟨Z2185,Z5504,Z2185,Z2185⟩,⟨Z3447,Z6783,Z3447,Z3447⟩⟩,⟨⟨(R Z673 u30 30),Z4447,(R Z7552 u18 18),(R Z673 u30 30)⟩,⟨Z1553,(R (R Z5090 u84 84) u100 100),Z1553,Z1553⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z5653 u100 100),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3642,Z6894,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z88,Z3918,Z7072,Z88⟩,⟨(R (R Z992 u18 18) u52 52),(R (R Z4743 u76 76) u109 109),Z7786,(R (R Z992 u18 18) u52 52)⟩,⟨Z1767,(R Z5283 u107 107),Z1767,Z1767⟩,⟨(R u127 (R u120 Z2860 120) 127),(R Z6046 u18 18),(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u103 103),(R Z4124 u84 84),Z7232,(R (R (R u71 Z333 71) u79 79) u103 103)⟩,⟨Z1182,(R (R (R Z4840 u76 76) u100 100) u107 107),Z1182,Z1182⟩,⟨Z1973,(R (R Z5393 u90 90) u109 109),Z1973,Z1973⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6634,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z518,Z4316,Z7448,Z518⟩,⟨Z1389,(R Z4983 u109 109),Z1389,Z1389⟩,⟨Z2251,Z5540,Z2251,Z2251⟩,⟨Z3509,Z6810,Z3509,Z3509⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4484 u100 100) u109 109),Z7605,(R Z703 u94 94)⟩,⟨Z1590,(R Z5116 u84 84),Z1590,Z1590⟩,⟨Z2632,(R (R Z5676 u100 100) u107 107),Z2632,Z2632⟩,⟨Z3690,Z6925,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z162,(R Z3992 u76 76),Z7101,Z162⟩,⟨Z1067,(R (R Z4764 u76 76) u84 84),Z1067,Z1067⟩,⟨Z1819,(R Z5323 u90 90),Z1819,Z1819⟩,⟨(R u57 Z2940 57),Z6194,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4167 u84 84),Z7278,(R u71 Z365 71)⟩,⟨(R Z1229 u84 84),(R (R Z4871 u76 76) u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2055 u48 48) u56 56),Z5437,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨Z3355,Z6733,Z3355,Z3355⟩⟩,⟨⟨Z559,Z4350,(R Z7490 u18 18),Z559⟩,⟨Z1405,Z5017,Z1405,Z1405⟩,⟨(R u126 (R u112 Z2386 112) 126),(R (R Z5589 u100 100) u107 107),(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3547,Z6841,Z3547,Z3547⟩⟩,⟨⟨Z798,Z4546,Z7648,Z798⟩,⟨Z1637,(R (R Z5148 u84 84) u107 107),Z1637,Z1637⟩,⟨Z2656,(R (R Z5717 u107 107) u109 109),Z2656,Z2656⟩,⟨Z3733,(R Z6955 u18 18),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3741,Z6967,(R u1 Z5 1)⟩,⟨Z811,Z4567,Z7673,Z811⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R (R Z5157 u84 84) u107 107) u109 109),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z5727 u109 109),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R Z4006 u76 76),Z7124,(R (R Z189 u76 76) u100 100)⟩,⟨Z1075,(R (R Z4775 u76 76) u107 107),Z1075,Z1075⟩,⟨Z1827,(R Z5330 u90 90),Z1827,Z1827⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6266,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4182 u84 84),Z7294,(R u71 Z370 71)⟩,⟨(R u57 Z1245 57),(R Z4894 u76 76),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2086 57),(R Z5444 u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3375,Z6739,Z3375,Z3375⟩⟩,⟨⟨Z564,Z4371,(R Z7500 u18 18),Z564⟩,⟨Z1410,(R Z5025 u107 107),Z1410,Z1410⟩,⟨(R u126 Z2394 126),(R Z5596 u100 100),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3566,Z6849,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3808,Z7023,(R u65 Z25 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4636 u109 109),Z7714,(R (R Z911 u84 84) u90 90)⟩,⟨(R u65 Z1700 65),(R (R Z5200 u90 90) u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2764,(R (R Z5791 u107 107) u109 109),Z2764,Z2764⟩⟩,⟨⟨Z268,(R Z4043 u76 76),Z7159,Z268⟩,⟨Z1121,(R (R Z4801 u76 76) u100 100),Z1121,Z1121⟩,⟨(R Z1922 u109 109),(R (R Z5353 u90 90) u100 100),(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R u57 Z3020 57),(R Z6382 u18 18),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4247,Z7347,(R u65 Z428 65)⟩,⟨Z1347,(R Z4938 u90 90),Z1347,Z1347⟩,⟨(R Z2160 u58 58),(R (R Z5473 u107 107) u109 109),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3425,Z6757,Z3425,Z3425⟩⟩,⟨⟨Z625,Z4416,(R Z7530 u18 18),Z625⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R Z5076 u84 84) u90 90) u100 100),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u57 Z2521 57),(R Z5620 u107 107),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3609,Z6880,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3860,(R Z7054 u18 18),(R u1 Z44 1)⟩,⟨Z956,Z4715,Z7755,Z956⟩,⟨Z1743,(R Z5253 u100 100),Z1743,Z1743⟩,⟨Z2825,Z5962,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z306 7),Z4084,Z7198,(R u7 Z306 7)⟩,⟨(R u7 Z1149 7),(R Z4824 u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1959,(R Z5376 u90 90),Z1959,Z1959⟩,⟨(R u116 Z3117 116),Z6546,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4282 u90 90) u109 109),Z7413,(R (R Z490 u76 76) u90 90)⟩,⟨Z1374,(R Z4957 u107 107),Z1374,Z1374⟩,⟨Z2198,Z5517,Z2198,Z2198⟩,⟨Z3469,Z6789,Z3469,Z3469⟩⟩,⟨⟨Z679,Z4456,Z7572,Z679⟩,⟨Z1565,(R Z5096 u84 84),Z1565,Z1565⟩,⟨(R u116 Z2589 116),(R Z5659 u100 100),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3651,Z6901,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3975 u76 76),Z7077,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1032,(R (R Z4751 u76 76) u84 84),Z7808,Z1032⟩,⟨Z1776,Z5305,Z1776,Z1776⟩,⟨(R u120 Z2907 120),Z6078,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4131 u84 84),Z7251,(R u7 Z338 7)⟩,⟨Z1203,(R Z4849 u76 76),Z1203,Z1203⟩,⟨(R u7 Z1984 7),(R Z5410 u90 90),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3322,Z6713,Z3322,Z3322⟩⟩,⟨⟨Z547,Z4326,Z7461,Z547⟩,⟨Z1394,(R (R Z4993 u100 100) u107 107),Z1394,Z1394⟩,⟨Z2262,(R Z5557 u107 107),Z2262,Z2262⟩,⟨Z3521,Z6817,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z716 7),(R Z4499 u100 100),Z7613,(R u7 Z716 7)⟩,⟨Z1606,(R Z5123 u84 84),Z1606,Z1606⟩,⟨(R u116 Z2640 116),(R (R Z5685 u100 100) u109 109),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3710,Z6938,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3776,Z6993,(R u1 Z12 1)⟩,⟨(R u1 Z830 1),(R (R Z4591 u107 107) u109 109),Z7691,(R u1 Z830 1)⟩,⟨Z1659,(R (R Z5166 u84 84) u109 109),Z1659,Z1659⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z5748,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R (R Z4014 u76 76) u107 107),Z7132,(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R (R (R Z1098 u18 18) u30 30) u54 54),(R (R Z4785 u76 76) u90 90),(R (R (R Z1098 u18 18) u30 30) u54 54),(R (R (R Z1098 u18 18) u30 30) u54 54)⟩,⟨Z1836,(R Z5336 u90 90),Z1836,Z1836⟩,⟨(R u121 Z2953 121),Z6318,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4196,Z7301,(R u1 Z392 1)⟩,⟨(R u121 Z1277 121),(R Z4906 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2095 57),(R Z5449 u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3382,Z6743,Z3382,Z3382⟩⟩,⟨⟨Z570,Z4378,(R Z7508 u18 18),Z570⟩,⟨Z1414,Z5047,Z1414,Z1414⟩,⟨(R u112 (R u111 Z2485 111) 112),Z5602,(R u112 (R u111 Z2485 111) 112),(R u112 (R u111 Z2485 111) 112)⟩,⟨Z3572,Z6857,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3824,Z7038,(R u65 Z29 65)⟩,⟨(R Z915 u90 90),Z4675,Z7723,(R Z915 u90 90)⟩,⟨Z1706,(R Z5210 u100 100),Z1706,Z1706⟩,⟨(R Z2770 u125 125),(R Z5805 u107 107),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z287,Z4056,Z7173,Z287⟩,⟨(R Z1127 u94 94),(R (R Z4805 u76 76) u109 109),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1928,(R (R Z5358 u90 90) u100 100),Z1928,Z1928⟩,⟨(R u57 Z3033 57),Z6418,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z440,(R Z4260 u90 90),Z7370,Z440⟩,⟨Z1358,(R Z4942 u90 90),Z1358,Z1358⟩,⟨Z2166,(R Z5482 u109 109),Z2166,Z2166⟩,⟨Z3433,Z6764,Z3433,Z3433⟩⟩,⟨⟨(R Z650 u109 109),Z4428,(R Z7540 u18 18),(R Z650 u109 109)⟩,⟨Z1487,(R (R (R Z5080 u84 84) u90 90) u109 109),Z1487,Z1487⟩,⟨(R u121 Z2544 121),(R Z5627 u109 109),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3615,(R Z6887 u18 18),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3864,Z7061,(R u65 Z65 65)⟩,⟨(R Z967 u84 84),(R (R Z4735 u76 76) u90 90),Z7769,(R Z967 u84 84)⟩,⟨(R Z1759 u100 100),Z5266,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R Z2849 u56 56) u63 63),Z5998,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4092 u109 109),(R Z7209 u18 18),(R u7 Z316 7)⟩,⟨(R u71 Z1165 71),(R (R Z4829 u76 76) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1963,(R (R (R Z5382 u90 90) u107 107) u109 109),Z1963,Z1963⟩,⟨(R u126 Z3207 126),Z6578,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z497,(R Z4292 u90 90),Z7427,Z497⟩,⟨Z1378,Z4966,Z1378,Z1378⟩,⟨(R Z2212 u47 47),(R (R Z5524 u100 100) u109 109),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3473,(R Z6796 u18 18),Z3473,Z3473⟩⟩,⟨⟨Z689,(R Z4472 u100 100),Z7589,Z689⟩,⟨(R Z1579 u63 63),(R Z5102 u84 84),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u116 Z2602 116),(R Z5666 u100 100),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3661,Z6912,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z141,(R (R Z3980 u76 76) u84 84),(R Z7085 u18 18),Z141⟩,⟨Z1049,(R (R Z4755 u76 76) u84 84),Z7822,Z1049⟩,⟨Z1787,(R (R Z5315 u90 90) u100 100),Z1787,Z1787⟩,⟨(R u120 Z2914 120),Z6134,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4139 u84 84),Z7261,(R u7 Z342 7)⟩,⟨Z1210,(R (R Z4860 u76 76) u109 109),Z1210,Z1210⟩,⟨(R u7 Z1996 7),Z5427,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3328,Z6724,Z3328,Z3328⟩⟩,⟨⟨Z551,(R Z4334 u107 107),Z7468,Z551⟩,⟨Z1398,(R Z4998 u100 100),Z1398,Z1398⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z5572,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3527,Z6823,Z3527,Z3527⟩⟩,⟨⟨Z761,(R Z4508 u100 100),Z7622,Z761⟩,⟨Z1614,(R (R (R Z5129 u84 84) u100 100) u107 107),Z1614,Z1614⟩,⟨(R u116 Z2645 116),(R Z5698 u100 100),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3716,Z6942,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3783,Z7003,(R u1 Z16 1)⟩,⟨(R u65 Z847 65),(R Z4604 u107 107),Z7699,(R u65 Z847 65)⟩,⟨(R u1 Z1674 1),(R Z5185 u84 84),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z5759 u107 107),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4020 u76 76) u109 109),Z7141,(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1102 u18 18) u30 30) u54 54),(R (R Z4789 u76 76) u90 90),(R (R (R Z1102 u18 18) u30 30) u54 54),(R (R (R Z1102 u18 18) u30 30) u54 54)⟩,⟨Z1871,(R Z5342 u90 90),Z1871,Z1871⟩,⟨(R u121 Z2961 121),(R Z6350 u18 18),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4206 u100 100),(R Z7310 u18 18),(R u1 Z401 1)⟩,⟨Z1291,(R Z4911 u84 84),Z1291,Z1291⟩,⟨(R u121 Z2117 121),Z5460,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3388,Z6749,Z3388,Z3388⟩⟩,⟨⟨Z602,(R Z4386 u107 107),(R Z7516 u18 18),Z602⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5058 u84 84),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u112 Z2493 112),(R Z5608 u107 107),(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3589,Z6863,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3835,Z7042,(R u65 Z33 65)⟩,⟨Z922,Z4687,Z7742,Z922⟩,⟨Z1717,(R Z5235 u100 100),Z1717,Z1717⟩,⟨(R u126 Z2806 126),(R Z5823 u109 109),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z293,Z4064,Z7182,Z293⟩,⟨(R u7 Z1135 7),(R Z4811 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5364 u90 90) u107 107),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z3048 121),Z6462,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z459,(R (R Z4266 u90 90) u100 100),Z7379,Z459⟩,⟨Z1363,(R Z4947 u90 90),Z1363,Z1363⟩,⟨Z2177,Z5497,Z2177,Z2177⟩,⟨Z3443,Z6775,Z3443,Z3443⟩⟩,⟨⟨Z654,(R Z4439 u109 109),(R Z7547 u18 18),Z654⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5086 u84 84) u90 90),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u121 Z2551 121),Z5641,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3633,Z6891,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3881,(R Z7068 u18 18),(R u65 Z69 65)⟩,⟨Z976,(R Z4740 u76 76),Z7778,Z976⟩,⟨Z1763,(R (R Z5277 u107 107) u109 109),Z1763,Z1763⟩,⟨(R u127 (R u120 Z2853 120) 127),Z6014,(R u127 (R u120 Z2853 120) 127),(R u127 (R u120 Z2853 120) 127)⟩⟩,⟨⟨(R u71 Z321 71),Z4115,Z7221,(R u71 Z321 71)⟩,⟨(R u71 Z1172 71),(R Z4836 u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1969,(R (R Z5388 u90 90) u107 107),Z1969,Z1969⟩,⟨(R u127 (R u111 Z3256 111) 127),Z6614,(R u127 (R u111 Z3256 111) 127),(R u127 (R u111 Z3256 111) 127)⟩⟩,⟨⟨Z512,(R Z4306 u90 90),Z7440,Z512⟩,⟨Z1386,Z4980,Z1386,Z1386⟩,⟨Z2245,(R Z5530 u100 100),Z2245,Z2245⟩,⟨Z3503,(R Z6801 u18 18),Z3503,Z3503⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4478 u100 100) u107 107),Z7593,(R Z699 u94 94)⟩,⟨Z1584,(R (R Z5107 u84 84) u109 109),Z1584,Z1584⟩,⟨Z2625,(R (R (R Z5672 u100 100) u107 107) u109 109),Z2625,Z2625⟩,⟨Z3675,Z6920,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z159,(R (R Z3988 u76 76) u90 90),Z7097,Z159⟩,⟨Z1058,(R (R (R Z4760 u76 76) u84 84) u109 109),Z7836,Z1058⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5319 u90 90) u109 109),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6150,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4154 u84 84) u107 107),Z7272,(R u71 Z362 71)⟩,⟨(R u120 Z1223 120),(R Z4866 u76 76),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2052 u48 48),Z5433,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3351,Z6730,Z3351,Z3351⟩⟩,⟨⟨Z555,(R Z4340 u109 109),Z7475,Z555⟩,⟨Z1402,(R Z5013 u109 109),Z1402,Z1402⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z5582,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3534,Z6835,Z3534,Z3534⟩⟩,⟨⟨(R Z782 u48 48),Z4539,Z7644,(R Z782 u48 48)⟩,⟨(R u64 Z1624 64),(R (R Z5139 u84 84) u107 107),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2651,(R Z5709 u109 109),Z2651,Z2651⟩,⟨Z3722,(R Z6951 u18 18),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3801,Z7016,(R u65 Z20 65)⟩,⟨(R u65 Z854 65),(R Z4627 u109 109),Z7707,(R u65 Z854 65)⟩,⟨(R u65 Z1692 65),(R (R Z5196 u90 90) u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2749,Z5777,Z2749,Z2749⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4032 u76 76),Z7148,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1109,(R (R Z4794 u76 76) u90 90),Z1109,Z1109⟩,⟨Z1897,(R Z5347 u90 90),Z1897,Z1897⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6366 u18 18),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4224 u109 109),Z7326,(R u65 Z421 65)⟩,⟨(R (R (R Z1313 u18 18) u30 30) u58 58),(R Z4921 u90 90),(R (R (R Z1313 u18 18) u30 30) u58 58),(R (R (R Z1313 u18 18) u30 30) u58 58)⟩,⟨Z2140,Z5467,Z2140,Z2140⟩,⟨Z3415,Z6753,Z3415,Z3415⟩⟩,⟨⟨Z615,Z4404,(R Z7524 u18 18),Z615⟩,⟨Z1447,(R (R Z5065 u84 84) u109 109),Z1447,Z1447⟩,⟨Z2507,Z5613,Z2507,Z2507⟩,⟨Z3595,Z6869,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3841,Z7046,(R u1 Z37 1)⟩,⟨Z940,Z4703,Z7749,Z940⟩,⟨Z1729,(R Z5248 u100 100),Z1729,Z1729⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z5833 u109 109),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨Z297,(R Z4074 u100 100),Z7191,Z297⟩,⟨(R u7 Z1143 7),(R (R Z4817 u76 76) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1954,(R Z5369 u90 90),Z1954,Z1954⟩,⟨Z3071,Z6510,Z3071,Z3071⟩⟩,⟨⟨Z484,(R Z4276 u90 90),(R Z7401 u18 18),Z484⟩,⟨Z1369,Z4953,Z1369,Z1369⟩,⟨Z2186,(R Z5509 u100 100),Z2186,Z2186⟩,⟨Z3451,Z6785,Z3451,Z3451⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4448,(R Z7553 u18 18),(R (R Z675 u30 30) u46 46)⟩,⟨Z1554,(R Z5091 u84 84),Z1554,Z1554⟩,⟨(R (R (R (R Z2582 u18 18) u52 52) u54 54) u58 58),(R (R Z5654 u100 100) u107 107),(R (R (R (R Z2582 u18 18) u52 52) u54 54) u58 58),(R (R (R (R Z2582 u18 18) u52 52) u54 54) u58 58)⟩,⟨Z3644,Z6895,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3939 u107 107),Z7073,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z994 u18 18) u52 52),(R Z4745 u76 76),Z7798,(R (R Z994 u18 18) u52 52)⟩,⟨Z1768,(R Z5286 u109 109),Z1768,Z1768⟩,⟨(R u127 Z2862 127),Z6054,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z334,(R (R Z4126 u84 84) u90 90),Z7241,Z334⟩,⟨Z1183,(R (R (R Z4841 u76 76) u100 100) u109 109),Z1183,Z1183⟩,⟨Z1974,(R (R Z5395 u90 90) u109 109),Z1974,Z1974⟩,⟨Z3317,Z6638,Z3317,Z3317⟩⟩,⟨⟨Z519,Z4318,Z7449,Z519⟩,⟨Z1390,Z4985,Z1390,Z1390⟩,⟨Z2252,(R Z5542 u107 107),Z2252,Z2252⟩,⟨Z3512,Z6811,Z3512,Z3512⟩⟩,⟨⟨(R Z704 u94 94),(R Z4490 u100 100),Z7606,(R Z704 u94 94)⟩,⟨(R u127 Z1592 127),(R Z5117 u84 84),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2633,(R (R Z5678 u100 100) u107 107),Z2633,Z2633⟩,⟨Z3691,Z6926,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z163,(R Z3996 u76 76),Z7102,Z163⟩,⟨Z1070,(R (R Z4766 u76 76) u84 84),Z1070,Z1070⟩,⟨Z1820,(R Z5325 u90 90),Z1820,Z1820⟩,⟨(R u57 Z2941 57),Z6202,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4168 u84 84),Z7279,(R u71 Z366 71)⟩,⟨Z1235,(R (R Z4874 u76 76) u107 107),Z1235,Z1235⟩,⟨(R u120 (R u112 Z2070 112) 120),Z5438,(R u120 (R u112 Z2070 112) 120),(R u120 (R u112 Z2070 112) 120)⟩,⟨Z3357,(R Z6734 u18 18),Z3357,Z3357⟩⟩,⟨⟨Z560,Z4354,(R Z7491 u18 18),Z560⟩,⟨Z1406,Z5019,Z1406,Z1406⟩,⟨(R u126 (R u112 Z2388 112) 126),(R (R Z5590 u100 100) u109 109),(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3548,Z6842,Z3548,Z3548⟩⟩,⟨⟨(R u112 Z799 112),Z4547,Z7654,(R u112 Z799 112)⟩,⟨Z1638,(R (R Z5149 u84 84) u109 109),Z1638,Z1638⟩,⟨Z2657,(R Z5719 u107 107),Z2657,Z2657⟩,⟨Z3735,(R Z6958 u18 18),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3756,Z6972,(R u1 Z6 1)⟩,⟨(R u1 Z823 1),Z4575,Z7674,(R u1 Z823 1)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5159 u84 84) u107 107),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u116 Z2694 116),(R Z5730 u109 109),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R Z4010 u76 76),Z7129,(R (R Z190 u84 84) u100 100)⟩,⟨Z1076,(R (R Z4776 u76 76) u109 109),Z1076,Z1076⟩,⟨Z1829,(R (R Z5331 u90 90) u107 107),Z1829,Z1829⟩,⟨(R u121 Z2949 121),Z6270,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z386,(R Z4183 u84 84),Z7297,Z386⟩,⟨(R u57 Z1248 57),(R Z4896 u76 76),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2089 57),(R (R Z5445 u100 100) u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3376,Z6740,Z3376,Z3376⟩⟩,⟨⟨Z566,Z4372,(R Z7502 u18 18),Z566⟩,⟨Z1411,(R Z5030 u109 109),Z1411,Z1411⟩,⟨(R u112 (R u111 Z2481 111) 112),Z5598,(R u112 (R u111 Z2481 111) 112),(R u112 (R u111 Z2481 111) 112)⟩,⟨Z3568,Z6850,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3809,Z7026,(R u65 Z26 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4642 u109 109),Z7718,(R (R Z912 u84 84) u90 90)⟩,⟨(R u65 Z1701 65),(R Z5202 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2766 u125 125),(R (R Z5792 u107 107) u109 109),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z269,(R Z4044 u76 76),Z7162,Z269⟩,⟨(R Z1123 u94 94),(R Z4802 u76 76),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z1923 u103 103) u109 109),(R (R (R Z5354 u90 90) u100 100) u107 107),(R (R Z1923 u103 103) u109 109),(R (R Z1923 u103 103) u109 109)⟩,⟨(R u57 Z3021 57),(R Z6386 u18 18),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4248,Z7354,(R u65 Z430 65)⟩,⟨Z1349,(R Z4939 u90 90),Z1349,Z1349⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5475 u107 107),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3427,Z6758,Z3427,Z3427⟩⟩,⟨⟨Z631,(R Z4422 u100 100),(R Z7532 u18 18),Z631⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5077 u84 84) u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2538 121),(R Z5621 u107 107),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3610,Z6884,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3861,Z7055,(R u65 Z62 65)⟩,⟨Z958,Z4716,Z7758,Z958⟩,⟨Z1746,(R Z5254 u100 100),Z1746,Z1746⟩,⟨Z2837,Z5970,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z308 7),(R Z4087 u107 107),(R Z7202 u18 18),(R u7 Z308 7)⟩,⟨(R u71 Z1158 71),(R (R Z4826 u76 76) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1960,(R Z5377 u90 90),Z1960,Z1960⟩,⟨(R Z3120 u128 128),Z6550,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4283 u90 90) u109 109),Z7416,(R Z491 u90 90)⟩,⟨Z1375,Z4960,Z1375,Z1375⟩,⟨Z2204,(R Z5521 u100 100),Z2204,Z2204⟩,⟨Z3470,(R Z6793 u18 18),Z3470,Z3470⟩⟩,⟨⟨Z680,Z4462,Z7578,Z680⟩,⟨Z1574,(R Z5097 u84 84),Z1574,Z1574⟩,⟨(R u116 Z2590 116),(R Z5661 u100 100),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3653,Z6907,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3976 u76 76),Z7078,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1044,(R (R (R Z4752 u76 76) u84 84) u90 90),Z7811,Z1044⟩,⟨Z1777,Z5308,Z1777,Z1777⟩,⟨(R u120 Z2908 120),Z6082,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4132 u84 84),Z7252,(R u7 Z339 7)⟩,⟨(R Z1205 u56 56),(R Z4854 u76 76),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u7 Z1987 7),(R Z5413 u90 90),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3324,Z6715,Z3324,Z3324⟩⟩,⟨⟨Z548,Z4328,Z7462,Z548⟩,⟨Z1395,(R (R Z4994 u100 100) u109 109),Z1395,Z1395⟩,⟨(R Z2263 u48 48),(R Z5560 u109 109),(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨Z3522,Z6819,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z719 7),(R Z4500 u100 100),Z7614,(R u7 Z719 7)⟩,⟨Z1611,(R Z5125 u84 84),Z1611,Z1611⟩,⟨(R u116 Z2642 116),(R Z5693 u100 100),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3712,Z6939,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3778,Z6994,(R u1 Z13 1)⟩,⟨(R u65 Z840 65),(R (R Z4592 u107 107) u109 109),Z7692,(R u65 Z840 65)⟩,⟨(R u1 Z1663 1),(R (R Z5167 u84 84) u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2719,(R (R Z5753 u107 107) u109 109),Z2719,Z2719⟩⟩,⟨⟨Z194,(R (R Z4015 u76 76) u107 107),Z7133,Z194⟩,⟨(R (R Z1099 u18 18) u54 54),(R (R Z4786 u76 76) u90 90),(R (R Z1099 u18 18) u54 54),(R (R Z1099 u18 18) u54 54)⟩,⟨(R Z1839 u52 52),(R Z5338 u90 90),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u121 Z2955 121),Z6322,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z395 1),Z4200,Z7302,(R u1 Z395 1)⟩,⟨(R u121 Z1279 121),(R Z4907 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2097 57),(R Z5450 u100 100),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3384,Z6744,Z3384,Z3384⟩⟩,⟨⟨Z571,Z4380,(R Z7512 u18 18),Z571⟩,⟨Z1427,Z5049,Z1427,Z1427⟩,⟨(R u112 (R u111 Z2487 111) 112),Z5603,(R u112 (R u111 Z2487 111) 112),(R u112 (R u111 Z2487 111) 112)⟩,⟨Z3574,Z6858,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3825,(R Z7039 u18 18),(R u65 Z30 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z4679,Z7735,(R (R Z916 u84 84) u90 90)⟩,⟨Z1712,Z5212,Z1712,Z1712⟩,⟨(R Z2771 u125 125),(R Z5807 u107 107),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z288,(R Z4059 u90 90),(R Z7174 u18 18),Z288⟩,⟨(R Z1128 u94 94),(R Z4807 u76 76),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1931,(R (R Z5359 u90 90) u100 100),Z1931,Z1931⟩,⟨(R u57 Z3034 57),Z6422,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z452,(R Z4262 u90 90),Z7371,Z452⟩,⟨Z1359,(R (R Z4943 u90 90) u107 107),Z1359,Z1359⟩,⟨Z2169,(R Z5484 u109 109),Z2169,Z2169⟩,⟨Z3437,Z6769,Z3437,Z3437⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z4430,(R Z7541 u18 18),(R (R Z651 u79 79) u109 109)⟩,⟨Z1490,(R (R Z5082 u84 84) u90 90),Z1490,Z1490⟩,⟨(R u121 Z2547 121),(R Z5628 u109 109),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3616,Z6888,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3866,Z7062,(R u65 Z66 65)⟩,⟨(R Z968 u84 84),(R Z4736 u76 76),Z7770,(R Z968 u84 84)⟩,⟨(R Z1760 u100 100),(R Z5268 u107 107),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2850 u56 56) u63 63),Z6002,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u7 Z317 7),Z4099,(R Z7211 u18 18),(R u7 Z317 7)⟩,⟨(R u71 Z1167 71),(R (R Z4830 u76 76) u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1965,(R (R Z5384 u90 90) u107 107),Z1965,Z1965⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z6602,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z499,(R Z4298 u90 90),Z7428,Z499⟩,⟨Z1379,(R Z4967 u100 100),Z1379,Z1379⟩,⟨Z2213,(R Z5526 u100 100),Z2213,Z2213⟩,⟨Z3498,(R Z6798 u18 18),Z3498,Z3498⟩⟩,⟨⟨Z691,(R Z4473 u100 100),Z7590,Z691⟩,⟨Z1580,(R (R Z5103 u84 84) u100 100),Z1580,Z1580⟩,⟨Z2605,(R Z5667 u100 100),Z2605,Z2605⟩,⟨Z3663,Z6913,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z155,(R Z3983 u76 76),(R Z7088 u18 18),Z155⟩,⟨Z1051,(R (R Z4757 u76 76) u84 84),Z7823,Z1051⟩,⟨Z1788,(R Z5316 u90 90),Z1788,Z1788⟩,⟨(R u120 (R u116 Z2916 116) 120),Z6138,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4142 u84 84) u100 100),Z7265,(R u7 Z343 7)⟩,⟨(R u120 Z1212 120),(R Z4862 u76 76),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2030,Z5429,Z2030,Z2030⟩,⟨Z3337,Z6725,Z3337,Z3337⟩⟩,⟨⟨Z552,(R Z4336 u107 107),Z7469,Z552⟩,⟨Z1399,(R Z5000 u100 100),Z1399,Z1399⟩,⟨Z2313,Z5573,Z2313,Z2313⟩,⟨Z3530,Z6831,Z3530,Z3530⟩⟩,⟨⟨Z770,(R Z4518 u107 107),Z7623,Z770⟩,⟨(R u64 Z1615 64),(R (R (R Z5130 u84 84) u100 100) u109 109),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u116 Z2646 116),(R Z5700 u100 100),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3718,(R Z6946 u18 18),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3784,Z7009,(R u1 Z17 1)⟩,⟨(R u65 Z849 65),(R Z4614 u107 107),Z7701,(R u65 Z849 65)⟩,⟨(R u1 Z1675 1),(R Z5188 u84 84),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z5762 u109 109),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4026 u76 76),Z7145,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1103,(R (R (R Z4790 u76 76) u90 90) u107 107),Z1103,Z1103⟩,⟨Z1879,(R (R Z5343 u90 90) u107 107),Z1879,Z1879⟩,⟨(R u121 Z2962 121),(R Z6354 u18 18),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4211,(R Z7314 u18 18),(R u1 Z402 1)⟩,⟨(R (R (R Z1310 u18 18) u30 30) u58 58),(R (R Z4912 u84 84) u107 107),(R (R (R Z1310 u18 18) u30 30) u58 58),(R (R (R Z1310 u18 18) u30 30) u58 58)⟩,⟨(R u121 Z2119 121),Z5462,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3390,(R Z6750 u18 18),Z3390,Z3390⟩⟩,⟨⟨Z605,(R Z4388 u107 107),(R Z7518 u18 18),Z605⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5061 u84 84) u100 100),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u112 Z2495 112),(R Z5609 u109 109),(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3591,Z6864,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3837,Z7043,(R u65 Z34 65)⟩,⟨Z926,Z4688,Z7743,Z926⟩,⟨Z1723,(R Z5239 u109 109),Z1723,Z1723⟩,⟨(R u126 Z2807 126),(R Z5826 u109 109),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z294,Z4067,Z7184,Z294⟩,⟨(R u7 Z1137 7),(R Z4813 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5365 u90 90) u109 109),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6470,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z461,(R (R Z4268 u90 90) u100 100),Z7383,Z461⟩,⟨Z1364,(R Z4948 u90 90),Z1364,Z1364⟩,⟨Z2180,Z5499,Z2180,Z2180⟩,⟨Z3445,(R Z6779 u18 18),Z3445,Z3445⟩⟩,⟨⟨Z657,(R Z4440 u109 109),(R Z7548 u18 18),Z657⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5088 u84 84),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2556,Z5645,Z2556,Z2556⟩,⟨Z3635,Z6892,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3895 u76 76),Z7069,(R u65 Z70 65)⟩,⟨Z978,(R Z4741 u76 76),Z7782,Z978⟩,⟨(R Z1764 u100 100),(R Z5279 u107 107),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u120 Z2855 120),Z6030,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u71 Z325 71),Z4116,Z7223,(R u71 Z325 71)⟩,⟨(R u71 Z1174 71),(R (R Z4838 u76 76) u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1971,(R (R Z5391 u90 90) u109 109),Z1971,Z1971⟩,⟨(R u127 (R u111 Z3257 111) 127),Z6626,(R u127 (R u111 Z3257 111) 127),(R u127 (R u111 Z3257 111) 127)⟩⟩,⟨⟨Z514,(R Z4307 u90 90),Z7446,Z514⟩,⟨Z1387,Z4981,Z1387,Z1387⟩,⟨Z2246,Z5536,Z2246,Z2246⟩,⟨Z3505,(R Z6802 u18 18),Z3505,Z3505⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4480 u100 100) u107 107),Z7596,(R Z701 u94 94)⟩,⟨(R u127 Z1586 127),(R Z5111 u84 84),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2626,(R (R Z5674 u100 100) u107 107),Z2626,Z2626⟩,⟨Z3677,Z6922,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z160,(R Z3990 u76 76),Z7099,Z160⟩,⟨Z1060,(R (R Z4762 u76 76) u84 84),Z1060,Z1060⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),(R Z5321 u90 90),(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨(R (R u120 Z2928 120) u128 128),Z6174,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4158 u84 84) u109 109),Z7273,(R u71 Z363 71)⟩,⟨(R u120 Z1224 120),(R (R (R Z4868 u76 76) u107 107) u109 109),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2053 u56 56),(R Z5434 u107 107),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3352,Z6731,Z3352,Z3352⟩⟩,⟨⟨Z557,Z4347,Z7478,Z557⟩,⟨Z1403,Z5015,Z1403,Z1403⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5587 u100 100),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3545,Z6839,Z3545,Z3545⟩⟩,⟨⟨(R Z783 u48 48),Z4540,Z7646,(R Z783 u48 48)⟩,⟨(R u64 Z1626 64),(R Z5143 u84 84),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2652,Z5711,Z2652,Z2652⟩,⟨Z3725,(R Z6952 u18 18),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3803,Z7017,(R u65 Z21 65)⟩,⟨(R u65 Z856 65),(R Z4628 u109 109),Z7708,(R u65 Z856 65)⟩,⟨(R u65 Z1694 65),(R Z5197 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2757,Z5781,Z2757,Z2757⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4036 u76 76),Z7153,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1114,(R (R Z4795 u76 76) u90 90),Z1114,Z1114⟩,⟨Z1903,(R Z5348 u90 90),Z1903,Z1903⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6370 u18 18),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4235,Z7328,(R u65 Z422 65)⟩,⟨(R (R (R Z1314 u18 18) u30 30) u58 58),(R Z4925 u100 100),(R (R (R Z1314 u18 18) u30 30) u58 58),(R (R (R Z1314 u18 18) u30 30) u58 58)⟩,⟨Z2151,Z5468,Z2151,Z2151⟩,⟨Z3420,Z6754,Z3420,Z3420⟩⟩,⟨⟨Z620,Z4408,(R Z7525 u18 18),Z620⟩,⟨Z1461,(R Z5068 u84 84),Z1461,Z1461⟩,⟨(R u57 Z2509 57),Z5615,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3596,Z6870,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3854,Z7047,(R u1 Z39 1)⟩,⟨Z942,Z4704,Z7750,Z942⟩,⟨Z1734,(R (R Z5249 u100 100) u107 107),Z1734,Z1734⟩,⟨(R u126 Z2815 126),Z5855,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z298,(R Z4076 u100 100),Z7192,Z298⟩,⟨(R u7 Z1145 7),(R Z4820 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1955,(R Z5371 u90 90),Z1955,Z1955⟩,⟨(R (R Z3095 u52 52) u58 58),Z6534,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4278 u90 90) u107 107),(R Z7404 u18 18),(R (R Z487 u76 76) u90 90)⟩,⟨Z1370,(R Z4954 u100 100),Z1370,Z1370⟩,⟨Z2187,Z5511,Z2187,Z2187⟩,⟨Z3454,Z6786,Z3454,Z3454⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4450,(R Z7556 u18 18),(R (R Z676 u30 30) u46 46)⟩,⟨Z1556,(R Z5092 u84 84),Z1556,Z1556⟩,⟨(R (R (R Z2584 u18 18) u52 52) u58 58),(R (R Z5655 u100 100) u109 109),(R (R (R Z2584 u18 18) u52 52) u58 58),(R (R (R Z2584 u18 18) u52 52) u58 58)⟩,⟨Z3645,Z6896,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3955,Z7074,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z996 u18 18) u52 52),(R Z4746 u76 76),Z7799,(R (R Z996 u18 18) u52 52)⟩,⟨Z1770,(R Z5287 u109 109),Z1770,Z1770⟩,⟨(R u127 Z2866 127),Z6062,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4127 u84 84) u90 90),Z7242,(R u7 Z335 7)⟩,⟨Z1193,(R (R Z4843 u76 76) u100 100),Z1193,Z1193⟩,⟨Z1975,(R Z5404 u90 90),Z1975,Z1975⟩,⟨Z3318,Z6654,Z3318,Z3318⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z4319,Z7454,(R (R Z540 u76 76) u79 79)⟩,⟨Z1391,Z4987,Z1391,Z1391⟩,⟨Z2256,Z5545,Z2256,Z2256⟩,⟨Z3515,Z6812,Z3515,Z3515⟩⟩,⟨⟨(R u7 Z707 7),(R Z4492 u100 100),Z7607,(R u7 Z707 7)⟩,⟨(R u127 Z1594 127),(R (R Z5118 u84 84) u107 107),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R Z2634 u52 52),(R (R Z5681 u100 100) u109 109),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3696,Z6927,Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z164,(R Z3998 u76 76),Z7103,Z164⟩,⟨Z1072,(R (R Z4768 u76 76) u90 90),Z1072,Z1072⟩,⟨Z1822,(R Z5327 u90 90),Z1822,Z1822⟩,⟨(R u57 Z2945 57),Z6206,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4172 u84 84),Z7282,(R u71 Z367 71)⟩,⟨(R u57 Z1239 57),(R (R Z4877 u76 76) u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u120 Z2072 120),Z5439,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3359,Z6735,Z3359,Z3359⟩⟩,⟨⟨Z561,Z4356,(R Z7494 u18 18),Z561⟩,⟨Z1407,(R (R Z5021 u107 107) u109 109),Z1407,Z1407⟩,⟨(R u126 (R u112 Z2390 112) 126),(R Z5592 u100 100),(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3550,Z6843,Z3550,Z3550⟩⟩,⟨⟨(R u112 Z800 112),Z4548,Z7661,(R u112 Z800 112)⟩,⟨Z1640,(R Z5151 u84 84),Z1640,Z1640⟩,⟨Z2658,(R Z5720 u107 107),Z2658,Z2658⟩,⟨Z3737,Z6961,Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3763,Z6976,(R u1 Z7 1)⟩,⟨(R u1 Z825 1),Z4583,Z7677,(R u1 Z825 1)⟩,⟨(R Z1657 u128 128),(R (R Z5160 u84 84) u107 107),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z5741,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R Z4011 u76 76),Z7130,(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1079,(R Z4782 u76 76),Z1079,Z1079⟩,⟨Z1831,(R (R Z5332 u90 90) u109 109),Z1831,Z1831⟩,⟨(R u121 Z2951 121),(R Z6294 u18 18),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z387,(R Z4184 u84 84),Z7299,Z387⟩,⟨(R u121 Z1274 121),(R Z4899 u76 76),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2091 57),(R (R Z5446 u100 100) u109 109),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3378,Z6741,Z3378,Z3378⟩⟩,⟨⟨Z567,(R Z4374 u100 100),(R Z7505 u18 18),Z567⟩,⟨Z1412,(R Z5034 u109 109),Z1412,Z1412⟩,⟨(R u112 (R u111 Z2482 111) 112),(R Z5599 u107 107),(R u112 (R u111 Z2482 111) 112),(R u112 (R u111 Z2482 111) 112)⟩,⟨Z3569,Z6852,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3818,Z7027,(R u65 Z27 65)⟩,⟨(R Z913 u84 84),(R Z4643 u109 109),Z7719,(R Z913 u84 84)⟩,⟨(R u65 Z1703 65),(R Z5204 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2767 u125 125),(R (R Z5794 u107 107) u109 109),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z270,(R Z4052 u84 84),Z7163,Z270⟩,⟨(R Z1124 u94 94),(R Z4803 u76 76),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1924,(R (R (R Z5355 u90 90) u100 100) u109 109),Z1924,Z1924⟩,⟨(R u57 Z3022 57),(R Z6398 u18 18),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4254 u90 90),Z7356,(R u65 Z431 65)⟩,⟨Z1352,(R (R Z4940 u90 90) u100 100),Z1352,Z1352⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5476 u107 107),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3428,Z6759,Z3428,Z3428⟩⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R Z4424 u100 100),(R Z7533 u18 18),(R (R Z647 u79 79) u109 109)⟩,⟨Z1484,(R (R Z5078 u84 84) u90 90),Z1484,Z1484⟩,⟨(R u121 Z2541 121),(R Z5623 u107 107),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3611,Z6885,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3862,Z7058,(R u65 Z63 65)⟩,⟨(R Z964 u84 84),(R (R Z4733 u76 76) u84 84),Z7759,(R Z964 u84 84)⟩,⟨Z1755,(R Z5256 u100 100),Z1755,Z1755⟩,⟨Z2838,(R Z5974 u18 18),Z2838,Z2838⟩⟩,⟨⟨(R u7 Z314 7),(R Z4088 u107 107),(R Z7204 u18 18),(R u7 Z314 7)⟩,⟨(R u71 Z1161 71),(R Z4827 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1961,(R Z5378 u90 90),Z1961,Z1961⟩,⟨(R u126 Z3204 126),Z6554,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4284 u90 90) u109 109),Z7417,(R (R Z492 u76 76) u90 90)⟩,⟨Z1376,Z4961,Z1376,Z1376⟩,⟨Z2209,(R Z5522 u100 100),Z2209,Z2209⟩,⟨Z3471,(R Z6794 u18 18),Z3471,Z3471⟩⟩,⟨⟨Z682,Z4463,Z7582,Z682⟩,⟨(R Z1577 u63 63),(R Z5098 u84 84),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u116 Z2598 116),(R (R Z5663 u100 100) u107 107),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3656,Z6909,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3978 u76 76) u84 84),(R Z7082 u18 18),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1046,(R (R Z4753 u76 76) u84 84),Z7818,Z1046⟩,⟨Z1779,(R Z5313 u90 90),Z1779,Z1779⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z6114 u18 18),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4136 u84 84),Z7253,(R u7 Z340 7)⟩,⟨(R Z1206 u56 56),(R Z4857 u76 76),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u7 Z1990 7),(R Z5419 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3325,Z6716,Z3325,Z3325⟩⟩,⟨⟨Z549,Z4331,Z7463,Z549⟩,⟨Z1396,(R Z4996 u100 100),Z1396,Z1396⟩,⟨(R Z2264 u48 48),(R Z5561 u109 109),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3524,Z6821,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z722 7),(R Z4506 u100 100),Z7618,(R u7 Z722 7)⟩,⟨Z1612,(R (R Z5127 u84 84) u100 100),Z1612,Z1612⟩,⟨(R u116 Z2643 116),(R Z5694 u100 100),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3713,Z6940,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3780,Z6995,(R u1 Z14 1)⟩,⟨(R u65 Z843 65),(R Z4599 u107 107),Z7693,(R u65 Z843 65)⟩,⟨(R u1 Z1666 1),(R (R Z5170 u84 84) u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2735,(R Z5756 u107 107),Z2735,Z2735⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4016 u76 76) u107 107),Z7139,(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R (R Z4787 u76 76) u90 90) u100 100),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z1842 u52 52),(R (R Z5340 u90 90) u100 100),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u121 Z2956 121),Z6326,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4203,Z7303,(R u1 Z396 1)⟩,⟨(R u121 Z1280 121),(R (R Z4909 u84 84) u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2099 57),(R Z5452 u100 100),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3385,Z6747,Z3385,Z3385⟩⟩,⟨⟨Z572,Z4383,(R Z7514 u18 18),Z572⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5052,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u112 (R u111 Z2489 111) 112),Z5604,(R u112 (R u111 Z2489 111) 112),(R u112 (R u111 Z2489 111) 112)⟩,⟨Z3575,Z6859,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,Z7040,(R u65 Z31 65)⟩,⟨Z917,Z4685,Z7737,Z917⟩,⟨Z1713,Z5218,Z1713,Z1713⟩,⟨(R u126 (R u120 Z2800 120) 126),(R Z5809 u107 107),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨Z289,(R Z4060 u90 90),Z7175,Z289⟩,⟨Z1129,(R Z4808 u76 76),Z1129,Z1129⟩,⟨Z1937,(R (R Z5361 u90 90) u100 100),Z1937,Z1937⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6426,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z453,(R Z4263 u90 90),Z7377,Z453⟩,⟨Z1361,(R (R Z4944 u90 90) u109 109),Z1361,Z1361⟩,⟨Z2171,(R Z5486 u109 109),Z2171,Z2171⟩,⟨Z3439,Z6772,Z3439,Z3439⟩⟩,⟨⟨Z652,Z4431,(R Z7542 u18 18),Z652⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5083 u84 84) u90 90),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u121 Z2548 121),(R Z5630 u109 109),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3620,Z6889,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3868,Z7063,(R u65 Z67 65)⟩,⟨Z969,(R Z4738 u76 76),Z7776,Z969⟩,⟨(R Z1761 u100 100),(R Z5269 u109 109),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2851 u63 63),Z6006,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z318 71),Z4100,Z7217,(R u71 Z318 71)⟩,⟨(R u71 Z1169 71),(R Z4832 u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1966,(R (R Z5385 u90 90) u107 107),Z1966,Z1966⟩,⟨(R u127 (R u111 Z3254 111) 127),Z6606,(R u127 (R u111 Z3254 111) 127),(R u127 (R u111 Z3254 111) 127)⟩⟩,⟨⟨Z500,(R Z4299 u90 90),Z7437,Z500⟩,⟨Z1384,Z4973,Z1384,Z1384⟩,⟨Z2242,(R Z5527 u100 100),Z2242,Z2242⟩,⟨Z3500,(R Z6799 u18 18),Z3500,Z3500⟩⟩,⟨⟨Z693,(R Z4474 u100 100),Z7591,Z693⟩,⟨Z1581,(R Z5105 u84 84),Z1581,Z1581⟩,⟨Z2611,(R Z5668 u100 100),Z2611,Z2611⟩,⟨Z3668,(R Z6918 u18 18),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z156,(R Z3984 u76 76),(R Z7089 u18 18),Z156⟩,⟨Z1053,(R (R Z4758 u76 76) u84 84),Z7829,Z1053⟩,⟨Z1791,(R Z5317 u90 90),Z1791,Z1791⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6142,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4146 u84 84),Z7266,(R u7 Z344 7)⟩,⟨(R u120 Z1217 120),(R Z4863 u76 76),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2031,(R Z5431 u100 100),Z2031,Z2031⟩,⟨Z3339,Z6726,Z3339,Z3339⟩⟩,⟨⟨Z553,(R Z4338 u109 109),Z7470,Z553⟩,⟨Z1400,Z5002,Z1400,Z1400⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z5575,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3531,Z6832,Z3531,Z3531⟩⟩,⟨⟨Z779,(R Z4524 u109 109),Z7636,Z779⟩,⟨(R u64 Z1616 64),(R (R Z5132 u84 84) u100 100),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u116 Z2647 116),(R Z5703 u100 100),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3719,(R Z6947 u18 18),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3786,Z7010,(R u1 Z18 1)⟩,⟨(R u65 Z851 65),(R Z4615 u107 107),Z7705,(R u65 Z851 65)⟩,⟨Z1680,(R Z5194 u90 90),Z1680,Z1680⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z5766 u109 109),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4028 u76 76),Z7146,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1105,(R (R (R Z4791 u76 76) u90 90) u109 109),Z1105,Z1105⟩,⟨Z1893,(R (R Z5344 u90 90) u109 109),Z1893,Z1893⟩,⟨(R u121 Z2963 121),(R Z6358 u18 18),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4216,Z7322,(R u65 Z415 65)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z4913 u84 84) u109 109),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z2131 u107 107) u109 109),(R Z5464 u107 107),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨Z3412,Z6751,Z3412,Z3412⟩⟩,⟨⟨Z609,(R Z4390 u109 109),(R Z7522 u18 18),Z609⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5062 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u112 Z2498 112),Z5611,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3593,Z6865,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z35,Z3839,Z7044,Z35⟩,⟨Z928,Z4695,Z7747,Z928⟩,⟨Z1724,Z5241,Z1724,Z1724⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z5828 u109 109),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨Z295,Z4068,(R Z7188 u18 18),Z295⟩,⟨(R u7 Z1139 7),(R (R Z4814 u76 76) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1951,(R Z5367 u90 90),Z1951,Z1951⟩,⟨(R u127 (R u121 Z3057 121) 127),Z6474,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z462,(R Z4270 u90 90),Z7384,Z462⟩,⟨Z1365,(R Z4950 u90 90),Z1365,Z1365⟩,⟨Z2183,Z5501,Z2183,Z2183⟩,⟨Z3446,Z6782,Z3446,Z3446⟩⟩,⟨⟨Z663,Z4446,(R Z7551 u18 18),Z663⟩,⟨(R Z1499 u125 125),(R Z5089 u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2560,Z5648,Z2560,Z2560⟩,⟨Z3641,Z6893,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3903 u84 84),Z7071,(R u65 Z71 65)⟩,⟨Z987,(R (R Z4742 u76 76) u107 107),Z7783,Z987⟩,⟨Z1766,(R Z5280 u107 107),Z1766,Z1766⟩,⟨(R u127 (R u120 Z2856 120) 127),Z6042,(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4123 u84 84),Z7228,(R u71 Z328 71)⟩,⟨(R u71 Z1175 71),(R (R Z4839 u76 76) u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1972,(R (R Z5392 u90 90) u109 109),Z1972,Z1972⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z6630,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z515,(R Z4308 u90 90),Z7447,Z515⟩,⟨Z1388,(R Z4982 u107 107),Z1388,Z1388⟩,⟨Z2250,Z5538,Z2250,Z2250⟩,⟨Z3506,Z6808,Z3506,Z3506⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4482 u100 100) u109 109),Z7599,(R Z702 u94 94)⟩,⟨(R u127 Z1588 127),(R (R Z5115 u84 84) u100 100),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2629,(R (R Z5675 u100 100) u107 107),Z2629,Z2629⟩,⟨Z3689,Z6924,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z161,(R Z3991 u76 76),Z7100,Z161⟩,⟨Z1064,(R (R Z4763 u76 76) u84 84),Z1064,Z1064⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z5322 u90 90),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u57 Z2939 57),Z6182,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4160 u84 84) u109 109),Z7274,(R u71 Z364 71)⟩,⟨(R u120 Z1228 120),(R (R Z4870 u76 76) u107 107),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R (R Z2054 u48 48) u56 56),(R Z5435 u109 109),(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨Z3353,Z6732,Z3353,Z3353⟩⟩,⟨⟨Z558,Z4348,Z7479,Z558⟩,⟨Z1404,Z5016,Z1404,Z1404⟩,⟨(R (R Z2321 u47 47) u61 61),(R Z5588 u100 100),(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3546,Z6840,Z3546,Z3546⟩⟩,⟨⟨(R Z784 u48 48),Z4545,Z7647,(R Z784 u48 48)⟩,⟨(R Z1627 u30 30),(R Z5146 u84 84),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2655,Z5715,Z2655,Z2655⟩,⟨Z3729,(R Z6953 u18 18),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3805,Z7018,(R u65 Z22 65)⟩,⟨Z859,(R Z4631 u109 109),Z7712,Z859⟩,⟨(R u65 Z1695 65),(R Z5198 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2758,Z5784,Z2758,Z2758⟩⟩,⟨⟨Z247,(R Z4041 u76 76),Z7154,Z247⟩,⟨Z1115,(R (R Z4797 u76 76) u90 90),Z1115,Z1115⟩,⟨(R (R Z1919 u103 103) u109 109),(R Z5350 u90 90),(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6374 u18 18),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4238,Z7333,(R u65 Z424 65)⟩,⟨Z1341,Z4927,Z1341,Z1341⟩,⟨(R (R Z2157 u46 46) u58 58),Z5469,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3422,Z6755,Z3422,Z3422⟩⟩,⟨⟨Z621,Z4414,(R Z7526 u18 18),Z621⟩,⟨Z1464,(R (R Z5073 u84 84) u90 90),Z1464,Z1464⟩,⟨(R u57 Z2512 57),(R (R Z5617 u107 107) u109 109),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3606,Z6873,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3858,Z7048,(R u1 Z40 1)⟩,⟨Z943,Z4713,Z7753,Z943⟩,⟨Z1735,(R (R Z5250 u100 100) u109 109),Z1735,Z1735⟩,⟨(R u126 Z2816 126),Z5858,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4080,Z7195,(R u7 Z304 7)⟩,⟨(R u7 Z1146 7),(R Z4821 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1956,(R (R Z5373 u90 90) u107 107),Z1956,Z1956⟩,⟨(R u116 Z3105 116),Z6538,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4279 u90 90) u107 107),(R Z7405 u18 18),(R Z488 u76 76)⟩,⟨Z1372,Z4955,Z1372,Z1372⟩,⟨Z2188,(R Z5512 u107 107),Z2188,Z2188⟩,⟨Z3456,Z6787,Z3456,Z3456⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4451,(R Z7557 u18 18),(R (R Z677 u30 30) u46 46)⟩,⟨Z1559,(R (R Z5093 u84 84) u107 107),Z1559,Z1559⟩,⟨(R (R (R Z2585 u18 18) u54 54) u58 58),(R Z5657 u100 100),(R (R (R Z2585 u18 18) u54 54) u58 58),(R (R (R Z2585 u18 18) u54 54) u58 58)⟩,⟨Z3647,Z6897,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3967,Z7075,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1023,(R Z4747 u76 76),Z7803,Z1023⟩,⟨Z1771,(R Z5290 u109 109),Z1771,Z1771⟩,⟨(R u127 Z2869 127),Z6070,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4128 u84 84) u90 90),Z7244,(R u7 Z336 7)⟩,⟨Z1194,(R (R Z4845 u76 76) u100 100),Z1194,Z1194⟩,⟨Z1976,(R Z5406 u90 90),Z1976,Z1976⟩,⟨Z3319,Z6674,Z3319,Z3319⟩⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),(R Z4322 u100 100),Z7455,(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨Z1392,(R Z4991 u100 100),Z1392,Z1392⟩,⟨Z2257,(R Z5553 u107 107),Z2257,Z2257⟩,⟨Z3517,Z6813,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z710 7),(R Z4494 u100 100),Z7608,(R u7 Z710 7)⟩,⟨(R u127 Z1597 127),(R (R Z5119 u84 84) u109 109),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R Z2635 u52 52),(R (R Z5682 u100 100) u109 109),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3707,Z6928,Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z166,(R (R Z4002 u76 76) u100 100),Z7112,Z166⟩,⟨Z1073,(R (R Z4772 u76 76) u100 100),Z1073,Z1073⟩,⟨Z1823,(R (R Z5328 u90 90) u100 100),Z1823,Z1823⟩,⟨(R u57 Z2946 57),Z6210,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4174 u84 84),Z7283,(R u71 Z368 71)⟩,⟨(R u57 Z1242 57),(R (R Z4881 u76 76) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u120 (R u112 Z2076 112) 120),Z5441,(R u120 (R u112 Z2076 112) 120),(R u120 (R u112 Z2076 112) 120)⟩,⟨Z3372,Z6737,Z3372,Z3372⟩⟩,⟨⟨Z562,Z4362,(R Z7495 u18 18),Z562⟩,⟨Z1408,(R Z5023 u107 107),Z1408,Z1408⟩,⟨(R u126 Z2391 126),(R Z5593 u100 100),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3563,Z6844,Z3563,Z3563⟩⟩,⟨⟨(R u112 Z804 112),(R Z4559 u109 109),Z7667,(R u112 Z804 112)⟩,⟨Z1649,(R Z5152 u84 84),Z1649,Z1649⟩,⟨Z2659,(R Z5723 u107 107),Z2659,Z2659⟩,⟨Z3738,Z6964,Z3738,Z3738⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40059 ok40059)
