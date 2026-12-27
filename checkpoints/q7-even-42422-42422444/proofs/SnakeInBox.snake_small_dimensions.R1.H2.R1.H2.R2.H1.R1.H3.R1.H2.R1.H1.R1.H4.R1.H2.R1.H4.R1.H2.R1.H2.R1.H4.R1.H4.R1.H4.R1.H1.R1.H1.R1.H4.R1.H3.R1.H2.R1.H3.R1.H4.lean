import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1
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
private def s31372 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100059182432267) (lf 57349) (lf 57349)) (node (lf 15235080355) (lf 126450682986560) (lf 15235080355) (lf 15235080355)) (node (lf 114912724082829) (lf 882806691430170636) (lf 114912724082829) (lf 114912724082829)) (lf 1657386792259289136)) (node (node (lf 9887580933094851559428) (lf 1035913683047514136) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11476967565) (lf 1144042956669141076) (lf 11476967565) (lf 11476967565)) (node (lf 1728663) (lf 936859785516154954) (lf 1728663) (lf 1728663)) (lf 1720444884026638398)) (node (node (lf 10403111059) (lf 85768349941788) (lf 10403111059) (lf 10403111059)) (node (lf 101717107859607) (lf 134702523645972) (lf 101717107859607) (lf 101717107859607)) (lf 15504007363) (lf 3244321)) (node (node (lf 121506572230797) (lf 1053962166686400564) (lf 121506572230797) (lf 121506572230797)) (node (lf 15369543813) (lf 134703329247300) (lf 15369543813) (lf 15369543813)) (lf 1630363545428901930) (lf 3244383))) (node (node (node (lf 1204359) (lf 9060679732) (lf 1204359) (lf 1204359)) (node (lf 10847144907794593103878) (lf 139646433230912) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6375989323) (lf 8781587009179482718228) (lf 6375989323) (lf 6375989323)) (lf 9445818464106941382832)) (node (node (lf 647185) (lf 139646432870424) (lf 647185) (lf 647185)) (node (lf 7449468967) (lf 128650914381920) (lf 7449468967) (lf 7449468967)) (lf 1558297154224209946) (lf 17249059056)) (node (node (lf 10000416900) (lf 85769960816668) (lf 10000416900) (lf 10000416900)) (node (lf 12752076954) (lf 1103473178505953306) (lf 12752076954) (lf 12752076954)) (lf 9003074083391570215076) (lf 3178801)) (node (node (lf 4228112411) (lf 1080990361923141684) (lf 4228112411) (lf 4228112411)) (node (lf 14027382981) (lf 1103496271203270726) (lf 14027382981) (lf 14027382981)) (lf 16175177957) (lf 3178857))) (node (node (node (lf 4630683653) (lf 6442975243) (lf 4630683653) (lf 4630683653)) (node (lf 11879637129) (lf 981896874993287244) (lf 11879637129) (lf 11879637129)) (node (lf 62127843434573) (lf 8560027928508030550048) (lf 62127843434573) (lf 62127843434573)) (lf 1728691)) (node (node (lf 1695919) (lf 8053751832) (lf 1695919) (lf 1695919)) (node (lf 1369155862660497424) (lf 1080992561483350122) (lf 1369155862660497424) (lf 1369155862660497424)) (lf 1826911) (lf 3227913)) (node (node (lf 1261025489527685140) (lf 1080963973643681844) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 140200551833759) (lf 1103478676735262756) (lf 140200551833759) (lf 140200551833759)) (lf 135805726941383) (lf 3195205)) (node (node (lf 1318945) (lf 918834385179476022) (lf 1318945) (lf 1318945)) (node (lf 1908945) (lf 6051252706886319079432) (lf 1908945) (lf 1908945)) (lf 110621361578709332567638062) (lf 3482023))) (node (node (node (lf 1237127) (lf 126452897726548) (lf 1237127) (lf 1237127)) (node (lf 1044931881714614408) (lf 8855491109851092566092) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1728595) (lf 882806693175001126) (lf 1728595) (lf 1728595)) (lf 206716307161192)) (node (node (lf 14026940557) (lf 85766202359836) (lf 14026940557) (lf 14026940557)) (node (lf 1466531) (lf 1103496267042521096) (lf 1466531) (lf 1466531)) (lf 1144036915530023070) (lf 3195157)) (node (node (lf 981871590655615122) (lf 1035940071326974004) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 14161633475) (lf 1103496269055787046) (lf 14161633475) (lf 14161633475)) (lf 1621361844068098150) (lf 3178833)) (node (node (lf 10805821596) (lf 9371999931821271629878) (lf 10805821596) (lf 10805821596)) (node (lf 129207314800843) (lf 6493920523659648335884) (lf 129207314800843) (lf 129207314800843)) (lf 140203773452495) (lf 3359103)))) (node (node (node (node (lf 548869) (lf 9060384820) (lf 548869) (lf 548869)) (node (lf 1315079680977813508) (lf 139646433132608) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 121510062301325) (lf 828744804740546580) (lf 121510062301325) (lf 121510062301325)) (lf 141303419363561)) (node (node (lf 9731940485) (lf 1144000075715018776) (lf 9731940485) (lf 9731940485)) (node (lf 129754184630412) (lf 1035947767908532314) (lf 129754184630412) (lf 129754184630412)) (lf 1630359) (lf 141304358887647)) (node (node (lf 14161240211) (lf 1080949679992602652) (lf 14161240211) (lf 14161240211)) (node (lf 135802505322647) (lf 1103503964429336596) (lf 135802505322647) (lf 135802505322647)) (lf 8634112179769926238370) (lf 3195173)) (node (node (lf 121506572181645) (lf 125351037239348) (lf 121506572181645) (lf 121506572181645)) (node (lf 1468216364241534982) (lf 134705074077790) (lf 1468216364241534982) (lf 1468216364241534982)) (lf 131407411962059) (lf 3408225))) (node (node (node (lf 1597587) (lf 100059853537291) (lf 1597587) (lf 1597587)) (node (lf 12282290339) (lf 125352379449408) (lf 12282290339) (lf 12282290339)) (node (lf 7449862223) (lf 7305631311597431685142) (lf 7449862223) (lf 7449862223)) (lf 811091)) (node (node (lf 647199) (lf 125351036977176) (lf 647199) (lf 647199)) (node (lf 12819243183) (lf 9371981942711529554020) (lf 12819243183) (lf 12819243183)) (lf 122610245066955) (lf 3227907)) (node (node (lf 30238650343447) (lf 8855473069064303984668) (lf 30238650343447) (lf 30238650343447)) (node (lf 532509) (lf 1103472079396962336) (lf 532509) (lf 532509)) (lf 61029942616103) (lf 3309873)) (node (node (lf 6375858207) (lf 128650914381876) (lf 6375858207) (lf 6375858207)) (node (lf 1712327) (lf 1103496271471706186) (lf 1712327) (lf 1712327)) (lf 1941733) (lf 3359083))) (node (node (node (lf 10000375941) (lf 126452897726528) (lf 10000375941) (lf 10000375941)) (node (lf 15637733513) (lf 1080976068271833164) (lf 15637733513) (lf 15637733513)) (node (lf 62128917192721) (lf 7305658338692754096160) (lf 62128917192721) (lf 62128917192721)) (lf 8523817079)) (node (node (lf 2214731789) (lf 8053850136) (lf 2214731789) (lf 2214731789)) (node (lf 16174686383) (lf 1103463281693196296) (lf 16174686383) (lf 16174686383)) (lf 69825498701855) (lf 3178765)) (node (node (lf 10404098780955983101962) (lf 119852807749684) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 4362477601) (lf 1103490771363348516) (lf 4362477601) (lf 4362477601)) (lf 9076870068535266394310) (lf 3211591)) (node (node (lf 53328528777241) (lf 1035927976699134006) (lf 53328528777241) (lf 53328528777241)) (node (lf 1044949476048404616) (lf 7305631303900850290696) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 132507192090831) (lf 3473779))) (node (node (node (lf 9739988966106397196292) (lf 1035947770123173978) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1400875) (lf 1144026463994839116) (lf 1400875) (lf 1400875)) (node (lf 6107586579) (lf 999900283486847014) (lf 6107586579) (lf 6107586579)) (lf 2105589)) (node (node (lf 11879587985) (lf 85768349843484) (lf 11879587985) (lf 11879587985)) (node (lf 1387137825643986964) (lf 1103463281961631756) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1585320401457250336) (lf 3277079)) (node (node (lf 2214830107) (lf 1144026463994478644) (lf 2214830107) (lf 2214830107)) (node (lf 55530505150531) (lf 134702523826218) (lf 55530505150531) (lf 55530505150531)) (lf 16175145191) (lf 3375445)) (node (node (lf 1335331) (lf 112155823800384) (lf 1335331) (lf 1335331)) (node (lf 1053962173398221003) (lf 7305577262904345001996) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 8855513644349823500462) (lf 3473791)))) (node (node (node (node (lf 286739) (lf 125351036878859) (lf 286739) (lf 286739)) (node (lf 15369281699) (lf 1053962166686400576) (lf 15369281699) (lf 15369281699)) (node (lf 8707854107422429315212) (lf 7231844334202947633172) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 132507057856721)) (node (node (lf 13758505101) (lf 5637570584) (lf 13758505101) (lf 13758505101)) (node (lf 3288719403) (lf 9371972930014716657754) (lf 3288719403) (lf 3288719403)) (lf 16577716423) (lf 140204310388927)) (node (node (lf 29139004497941) (lf 1026906483659014172) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653868811560468630) (lf 1103473178237517846) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1603338648727339044) (lf 3260711)) (node (node (lf 990878240020267148) (lf 8053850164) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12027736546106338197510) (lf 1103490773108179006) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1071986469458690250) (lf 3375461))) (node (node (node (lf 872488965) (lf 1080963975187660854) (lf 872488965) (lf 872488965)) (node (lf 15503646887) (lf 126451891093568) (lf 15503646887) (lf 15503646887)) (node (lf 16040730831) (lf 828753600967917590) (lf 16040730831) (lf 16040730831)) (lf 2023669)) (node (node (lf 1302673) (lf 8053587992) (lf 1302673) (lf 1302673)) (node (lf 16040452267) (lf 9372026978707803340900) (lf 16040452267) (lf 16040452267)) (lf 999920078253867210) (lf 3326211)) (node (node (lf 10256632915856606773254) (lf 100059853537332) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 69823216672799) (lf 1103489671583268896) (lf 69823216672799) (lf 69823216672799)) (lf 108203214782563847118798886) (lf 3359031)) (node (node (lf 14966595743) (lf 139646433427508) (lf 14966595743) (lf 14966595743)) (node (lf 1630345) (lf 1103509466953613406) (lf 1630345) (lf 1630345)) (lf 69826572574827) (lf 3506539))) (node (node (node (lf 13221666949) (lf 131948912050187) (lf 13221666949) (lf 13221666949)) (node (lf 12416491657) (lf 112158239883340) (lf 12416491657) (lf 12416491657)) (node (lf 14027448525) (lf 8191210140623480274976) (lf 14027448525) (lf 14027448525)) (lf 8523800631)) (node (node (lf 3288473609) (lf 1080989262411497496) (lf 3288473609) (lf 3288473609)) (node (lf 16174686353) (lf 1103472077786349576) (lf 16174686353) (lf 16174686353)) (lf 12913288357382577569822) (lf 3293453)) (node (node (lf 10671595675) (lf 128649974513716) (lf 10671595675) (lf 10671595675)) (node (lf 5033730115) (lf 1103509463061299236) (lf 5033730115) (lf 5033730115)) (lf 9076870068535266164902) (lf 3342663)) (node (node (lf 53330676293657) (lf 1035927976699232310) (lf 53330676293657) (lf 53330676293657)) (node (lf 99740291179273090748661770) (lf 828753600028393480) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 132507192058031) (lf 3424633))) (node (node (node (lf 1188963496839159814) (lf 1144039658134208523) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 15772016811) (lf 1053967664244621396) (lf 15772016811) (lf 15772016811)) (node (lf 14698569923) (lf 1044936280431722544) (lf 14698569923) (lf 14698569923)) (lf 2007261)) (node (node (lf 1204243) (lf 1080949679992504348) (lf 1204243) (lf 1204243)) (node (lf 11437512784544503578646) (lf 134702523580428) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 7181475939) (lf 3522841)) (node (node (lf 18143888187405) (lf 126450682986548) (lf 18143888187405) (lf 18143888187405)) (node (lf 11953868503918561476612) (lf 1103489672657010736) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 16175145189) (lf 3490133)) (node (node (lf 3422871587) (lf 1035940071326974016) (lf 3422871587) (lf 3422871587)) (node (lf 44535388921925) (lf 8559955859918876213260) (lf 44535388921925) (lf 44535388921925)) (lf 1974385) (lf 9060220952)))) (node (node (node (node (lf 1106053) (lf 128651921014836) (lf 1106053) (lf 1106053)) (node (lf 15369281669) (lf 125351037239360) (lf 15369281669) (lf 15369281669)) (node (lf 5436465223) (lf 8560009907512451268628) (lf 5436465223) (lf 5436465223)) (lf 9445818464107210014928)) (node (node (lf 13758603405) (lf 126450682724376) (lf 13758603405) (lf 13758603405)) (node (lf 3154468903) (lf 9371999951612480929882) (lf 3154468903) (lf 3154468903)) (lf 1794139) (lf 1153061708849987774)) (node (node (lf 83418980840616371454885892) (lf 85769960718364) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12819194011) (lf 1103490770423824406) (lf 12819194011) (lf 12819194011)) (lf 125909316706469) (lf 3195179)) (node (node (lf 2214846487) (lf 1080989262411497524) (lf 2214846487) (lf 2214846487)) (node (lf 15503843527) (lf 1103490773510832196) (lf 15503843527) (lf 15503843527)) (lf 16175177963) (lf 3506533))) (node (node (node (lf 1409392645) (lf 5637668875) (lf 1409392645) (lf 1409392645)) (node (lf 12416508069) (lf 1144042956669141056) (lf 12416508069) (lf 12416508069)) (node (lf 14966972615) (lf 828752502127362080) (lf 14966972615) (lf 14966972615)) (lf 2023651)) (node (node (lf 1433735) (lf 125351037141016) (lf 1433735) (lf 1433735)) (node (lf 8781505959783715651750) (lf 9371999958209550696550) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 999919527894007962) (lf 3547567)) (node (node (lf 18143619768341) (lf 100062001020980) (lf 18143619768341) (lf 18143619768341)) (node (lf 17114325175) (lf 1103509462792863776) (lf 17114325175) (lf 17114325175)) (lf 128108608413863) (lf 3440961)) (node (node (lf 12819095703) (lf 1026920777310011446) (lf 12819095703) (lf 12819095703)) (node (lf 14027366537) (lf 8191020976244990836744) (lf 14027366537) (lf 14027366537)) (lf 69826572574767) (lf 3375473))) (node (node (node (lf 188423) (lf 139646432968715) (lf 188423) (lf 188423)) (node (lf 15637815433) (lf 8634112166567665778764) (lf 15637815433) (lf 15637815433)) (node (lf 14027432081) (lf 828753601907441700) (lf 14027432081) (lf 14027432081)) (lf 17114783927)) (node (node (lf 5436219409) (lf 1144040757645852696) (lf 5436219409) (lf 5436219409)) (node (lf 3691405347) (lf 1103486371437723656) (lf 3691405347) (lf 3691405347)) (lf 140202699612367) (lf 3244303)) (node (node (lf 14698127515) (lf 112155823800372) (lf 14698127515) (lf 14698127515)) (node (lf 13624713411) (lf 1103486373450989606) (lf 13624713411) (lf 13624713411)) (lf 66527500755045) (lf 3391821)) (node (node (lf 87046201075363972919820304) (lf 9371972910223507357750) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 129206509478091) (lf 5903624713299868942348) (lf 129206509478091) (lf 129206509478091)) (lf 131407411994831) (lf 3539321))) (node (node (node (lf 221195) (lf 85765396856856) (lf 221195) (lf 221195)) (node (lf 11745452195) (lf 1080990361923141716) (lf 11745452195) (lf 11745452195)) (node (lf 186922681647124) (lf 999906881764573252) (lf 186922681647124) (lf 186922681647124)) (lf 69826438225983)) (node (node (lf 10134659219) (lf 8486322014807327686684) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957911) (lf 1103469879568367636) (lf 101717107957911) (lf 101717107957911)) (lf 15772459235) (lf 3277083)) (node (node (lf 88521223397525) (lf 139646433132596) (lf 88521223397525) (lf 88521223397525)) (node (lf 15369543875) (lf 1103503966308384816) (lf 15369543875) (lf 15369543875)) (lf 61030076801067) (lf 3440987)) (node (node (lf 12013838499) (lf 1144026463994478656) (lf 12013838499) (lf 12013838499)) (node (lf 1495239061920104516) (lf 8560009903114404757516) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 62129454063665) (lf 85770967187484))))) (node (node (node (node (node (lf 90117) (lf 9060220980) (lf 90117) (lf 90117)) (node (lf 15235113123) (lf 128649974677568) (lf 15235113123) (lf 15235113123)) (node (lf 112713566560397) (lf 909828289194442764) (lf 112713566560397) (lf 112713566560397)) (lf 132507192107241)) (node (node (lf 81000833945388945089052676) (lf 1053928081825431576) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15906201765) (lf 131949449314388) (lf 15906201765) (lf 15906201765)) (node (lf 1827015) (lf 8191291226307494019142) (lf 1827015) (lf 1827015)) (lf 141304358953199)) (node (node (lf 12013723795) (lf 1026906483658850332) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669479) (lf 1103489670777962516) (lf 135802102669479) (lf 135802102669479)) (lf 15504007331) (lf 3277089)) (node (node (lf 88521223348365) (lf 1080983764853276724) (lf 88521223348365) (lf 88521223348365)) (node (lf 125907840311429) (lf 134703463465030) (lf 125907840311429) (lf 125907840311429)) (lf 1630361895557480490) (lf 3277151))) (node (node (node (lf 1335431) (lf 8053489675) (lf 1335431) (lf 1335431)) (node (lf 10847144912192639614982) (lf 1035953265466703936) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7449731147) (lf 6125039690877872898070) (lf 7449731147) (lf 7449731147)) (lf 9445818463007429755056)) (node (node (lf 385035) (lf 100059853537304) (lf 385035) (lf 385035)) (node (lf 7449600047) (lf 1144042956669141088) (lf 7449600047) (lf 7449600047)) (lf 1558295504352788506) (lf 3162371)) (node (node (lf 85771907383428) (lf 1144000075715575836) (lf 85771907383428) (lf 85771907383428)) (node (lf 11946770586) (lf 1103478676064174106) (lf 11946770586) (lf 11946770586)) (lf 9003074085041038983332) (lf 3211569)) (node (node (lf 6375596059) (lf 126451891093556) (lf 6375596059) (lf 6375596059)) (node (lf 1630405) (lf 1103503967784779846) (lf 1630405) (lf 1630405)) (lf 16175177933) (lf 3228009))) (node (node (node (lf 4630814725) (lf 125351036977159) (lf 4630814725) (lf 4630814725)) (node (lf 15637815463) (lf 1026932871938080844) (lf 15637815463) (lf 15637815463)) (node (lf 62128917192783) (lf 6494001599448057430048) (lf 62128917192783) (lf 62128917192783)) (lf 1108019663920054450)) (node (node (lf 927837191354318982) (lf 139646433132568) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11216124835161333678096) (lf 1144042956669255786) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 53332690034767) (lf 3260681)) (node (node (lf 1261025489527685128) (lf 100063611633716) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1144019320927797406) (lf 134702523777060) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 135805726941351) (lf 3227973)) (node (node (lf 53328528793625) (lf 8043699250522946633782) (lf 53328528793625) (lf 53328528793625)) (node (lf 1712265) (lf 6125039683181291503624) (lf 1712265) (lf 1712265)) (lf 110621361578709332299202606) (lf 3359091))) (node (node (node (lf 1368199) (lf 131948912214027) (lf 1368199) (lf 1368199)) (node (lf 1044936279761125512) (lf 9371999943915899535436) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 6107603027) (lf 891813892429758502) (lf 6107603027) (lf 6107603027)) (lf 206716307161192)) (node (node (lf 10805715081) (lf 918820090991247388) (lf 10805715081) (lf 10805715081)) (node (lf 1466515) (lf 1103503963624030216) (lf 1466515) (lf 1466515)) (lf 53332689952801) (lf 3162391)) (node (node (lf 1286173) (lf 1053954470104891444) (lf 1286173) (lf 1286173)) (node (lf 15235375299) (lf 1103503965637296166) (lf 15235375299) (lf 15235375299)) (lf 132506789404901) (lf 3211601)) (node (node (lf 88521290514576) (lf 1080963974181027894) (lf 88521290514576) (lf 88521290514576)) (node (lf 129207314768067) (lf 828743704692031500) (lf 129207314768067) (lf 129207314768067)) (lf 140203773452463) (lf 3383707)))) (node (node (node (node (lf 155659) (lf 5637570571) (lf 155659) (lf 155659)) (node (lf 1315106069256880132) (lf 119853210615872) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 130306155323533) (lf 8191029990041315360788) (lf 130306155323533) (lf 130306155323533)) (lf 141303419363537)) (node (node (lf 112709673787525) (lf 100059182432280) (lf 112709673787525) (lf 112709673787525)) (node (lf 129753781928076) (lf 8486529214475047567450) (lf 129753781928076) (lf 129753781928076)) (lf 2023575) (lf 141304358887615)) (node (node (lf 7748434236364146507923) (lf 85769960554524) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 1103509461987557396) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1876069) (lf 3162407)) (node (node (lf 720662262378037388) (lf 126450683084852) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12027736546106338197510) (lf 134705745166440) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 131407411962027) (lf 3440993))) (node (node (node (lf 1597603) (lf 918834384642424839) (lf 1597603) (lf 1597603)) (node (lf 15503515811) (lf 1144039658134208576) (lf 15503515811) (lf 15503515811)) (node (lf 14027448523) (lf 7674566193072293806102) (lf 14027448523) (lf 14027448523)) (lf 811059)) (node (node (lf 647215) (lf 126450682822680) (lf 647215) (lf 647215)) (node (lf 16040468655) (lf 8855491123045232099428) (lf 16040468655) (lf 16040468655)) (lf 122610245066907) (lf 3252619)) (node (node (lf 84022336846697872777953286) (lf 9371981903129110954012) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 434205) (lf 1103473178908606496) (lf 434205) (lf 434205)) (lf 57731273252903) (lf 3326257)) (node (node (lf 10805829787) (lf 1144042956669141044) (lf 10805829787) (lf 10805829787)) (node (lf 15638077639) (lf 1103509465611436106) (lf 15638077639) (lf 15638077639)) (lf 1941709) (lf 3391851))) (node (node (node (lf 11074117765) (lf 126450682822667) (lf 11074117765) (lf 11074117765)) (node (lf 12416589989) (lf 112158239785036) (lf 12416589989) (lf 12416589989)) (node (lf 12396644407632502292496) (lf 7674593220167616217120) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 8121147495)) (node (node (lf 3288473613) (lf 139646433230872) (lf 3288473613) (lf 3288473613)) (node (lf 16174686383) (lf 1103464381204840456) (lf 16174686383) (lf 16174686383)) (lf 12913153249393756454942) (lf 3195149)) (node (node (lf 85232590831888008332066826) (lf 6442975284) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1441187619047604256) (lf 1103492970386636836) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 9076870068535266394278) (lf 3227975)) (node (node (lf 53328528777233) (lf 8412697182392592056374) (lf 53328528777233) (lf 53328528777233)) (node (lf 1663051) (lf 7674566185375712411656) (lf 1663051) (lf 1663051)) (lf 132507192090799) (lf 3252619))) (node (node (node (lf 9739988966106397196292) (lf 1080983764853276683) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1342097980609806346) (lf 1053962166686400596) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 1794259) (lf 1044936279760633894) (lf 1794259) (lf 1794259)) (lf 2105581)) (node (node (lf 14027071633) (lf 1026906483658752028) (lf 14027071633) (lf 14027071633)) (node (lf 1499191) (lf 1103472078054785036) (lf 1499191) (lf 1499191)) (lf 193520556703776) (lf 3293463)) (node (node (lf 15944730714125) (lf 119852807913524) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042021443) (lf 1103509463463952426) (lf 55531042021443) (lf 55531042021443)) (lf 16175145191) (lf 3391829)) (node (node (lf 2617548835) (lf 981896874993221696) (lf 2617548835) (lf 2617548835)) (node (lf 1053962173263995074) (lf 7453151215494289850380) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 9372026984762365821102) (lf 3506559)))) (node (node (node (node (lf 548883) (lf 126452897726516) (lf 548883) (lf 548883)) (node (lf 1351813) (lf 1080983764853276736) (lf 1351813) (lf 1351813)) (node (lf 8707854109071898083468) (lf 7305631310497920057364) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 132507057660081)) (node (node (lf 10537246853) (lf 119852807651352) (lf 10537246853) (lf 10537246853)) (node (lf 3288719399) (lf 8855473103149164445786) (lf 3288719399) (lf 3288719399)) (lf 14966907031) (lf 140203773386943)) (node (node (lf 46731190542357) (lf 1035913683047972892) (lf 46731190542357) (lf 46731190542357)) (node (lf 1515702) (lf 1103478675795738646) (lf 1515702) (lf 1515702)) (lf 13134550210374361710628) (lf 3309863)) (node (node (lf 990879889489035404) (lf 139646433230900) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1630403) (lf 1103496270666399806) (lf 1630403) (lf 1630403)) (lf 1071986469458690218) (lf 3391845))) (node (node (node (lf 1409359877) (lf 112159246352448) (lf 1409359877) (lf 1409359877)) (node (lf 127005875298467) (lf 1144040757645852736) (lf 127005875298467) (lf 127005875298467)) (node (lf 13893198023) (lf 7674566195271317061658) (lf 13893198023) (lf 13893198023)) (lf 2007267)) (node (node (lf 1433745) (lf 139646432968728) (lf 1433745) (lf 1433745)) (node (lf 12819226791) (lf 1144039658134372452) (lf 12819226791) (lf 12819226791)) (lf 999920078253867162) (lf 3350935)) (node (node (lf 12282159251) (lf 918834384642424884) (lf 12282159251) (lf 12282159251)) (node (lf 11732417495893667069982) (lf 1103490771094913056) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 135805726957799) (lf 3522871)) (node (node (lf 10671579287) (lf 918834384642506806) (lf 10671579287) (lf 10671579287)) (node (lf 15637995657) (lf 1103512766159634536) (lf 15637995657) (lf 15637995657)) (lf 69826572574823) (lf 3285391))) (node (node (node (lf 13221798021) (lf 9060679744) (lf 13221798021) (lf 13221798021)) (node (lf 15637880997) (lf 8486529206778466173004) (lf 15637880997) (lf 15637880997)) (node (lf 132505178595533) (lf 7674728328156437577760) (lf 132505178595533) (lf 132505178595533)) (lf 7986798647)) (node (node (lf 5435957257) (lf 125352379449368) (lf 5435957257) (lf 5435957257)) (node (lf 16174686353) (lf 1103473177297993736) (lf 16174686353) (lf 16174686353)) (lf 14967070927) (lf 3326221)) (node (node (lf 120407194837147) (lf 131948912050228) (lf 120407194837147) (lf 120407194837147)) (node (lf 5570601027) (lf 1103512761596231716) (lf 5570601027) (lf 5570601027)) (lf 9076870067985174806694) (lf 3162443)) (node (node (lf 53330676293649) (lf 1080963973644025910) (lf 53330676293649) (lf 53330676293649)) (node (lf 99740291233317385855918090) (lf 891813890416492552) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 140203907735759) (lf 3449251))) (node (node (node (lf 1122437) (lf 1144040758250029158) (lf 1122437) (lf 1122437)) (node (lf 1400995) (lf 1080989262411497556) (lf 1400995) (lf 1400995)) (node (lf 14698569875) (lf 999903583229689918) (lf 14698569875) (lf 14698569875)) (lf 1941725)) (node (node (lf 1543675923) (lf 85769960456220) (lf 1543675923) (lf 1543675923)) (node (lf 11437512780695877238806) (lf 1103496267310956556) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 7181492323) (lf 3162395)) (node (node (lf 2214830101) (lf 128649974677556) (lf 2214830101) (lf 2214830101)) (node (lf 11953940561512599404548) (lf 1103490772168654896) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 1908965) (lf 3539285)) (node (node (lf 6644097059) (lf 1053954470104891456) (lf 6644097059) (lf 6644097059)) (node (lf 44535388921869) (lf 8781316788803793485836) (lf 44535388921869) (lf 44535388921869)) (lf 62129856913489) (lf 125353386082328)))) (node (node (node (node (lf 1204357) (lf 128649974415371) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 126450683084864) (lf 1368103) (lf 1368103)) (node (lf 6376005711) (lf 8781370836397368541204) (lf 6376005711) (lf 6376005711)) (lf 9445818464107210014896)) (node (node (lf 918820095555379332) (lf 128649974415384) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 4228243499) (lf 1035953265466703968) (lf 4228243499) (lf 4228243499)) (lf 52232909840411) (lf 1153061708313116862)) (node (node (lf 85771907383428) (lf 1144000075715477532) (lf 85771907383428) (lf 85771907383428)) (node (lf 12013887643) (lf 1103509462121775126) (lf 12013887643) (lf 12013887643)) (lf 9003074085041039229124) (lf 3244331)) (node (node (lf 4228128799) (lf 125352379449396) (lf 4228128799) (lf 4228128799)) (node (lf 1892551) (lf 1103496271069052996) (lf 1892551) (lf 1892551)) (lf 15906726117) (lf 3359079))) (node (node (node (lf 2483134469) (lf 119855827861568) (lf 2483134469) (lf 2483134469)) (node (lf 11208532105) (lf 131949449314368) (lf 11208532105) (lf 11208532105)) (node (lf 16040714439) (lf 7231862355198526914592) (lf 16040714439) (lf 16040714439)) (lf 2023603)) (node (node (lf 1695879) (lf 126450682986520) (lf 1695879) (lf 1695879)) (node (lf 1450033) (lf 1080990362460094566) (lf 1450033) (lf 1450033)) (lf 14832853197) (lf 3383707)) (node (node (lf 13745439023113) (lf 1026920777309929524) (lf 13745439023113) (lf 13745439023113)) (node (lf 17114325167) (lf 1103512761327796256) (lf 17114325167) (lf 17114325167)) (lf 131407143526599) (lf 3522881)) (node (node (lf 14966579351) (lf 1053942375476887606) (lf 14966579351) (lf 14966579351)) (node (lf 1908933) (lf 5903633718300100444168) (lf 1908933) (lf 1908933)) (lf 69826438324327) (lf 3408241))) (node (node (node (lf 319495) (lf 981896874993221643) (lf 319495) (lf 319495)) (node (lf 15637880969) (lf 8855473095452583051340) (lf 15637880969) (lf 15637880969)) (node (lf 132505178579089) (lf 828755801064947750) (lf 132505178579089) (lf 132505178579089)) (lf 2023655)) (node (node (lf 9731940489) (lf 131949449314328) (lf 9731940489) (lf 9731940489)) (node (lf 1499315) (lf 1103489669972656136) (lf 1499315) (lf 1499315)) (lf 140202699612319) (lf 3260687)) (node (node (lf 10671579283) (lf 981896874993221684) (lf 10671579283) (lf 10671579283)) (node (lf 14161584323) (lf 1103489671985922086) (lf 14161584323) (lf 14161584323)) (lf 66528037642343) (lf 3440973)) (node (node (lf 87046201075363972919787536) (lf 9371981917422762115126) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 120410282221763) (lf 6051198665889813790732) (lf 120410282221763) (lf 120410282221763)) (lf 131407411994799) (lf 3187075))) (node (node (node (lf 352267) (lf 85766202163224) (lf 352267) (lf 352267)) (node (lf 11879669925) (lf 126451891093588) (lf 11879669925) (lf 11879669925)) (node (lf 1531270608053633044) (lf 1071964475802632260) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 1720444884563640414)) (node (node (lf 10403094675) (lf 918820090991345692) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091751) (lf 1103472078591655956) (lf 105015777091751) (lf 105015777091751)) (lf 15369789635) (lf 3293467)) (node (node (lf 88521223397517) (lf 119853210615860) (lf 88521223397517) (lf 88521223397517)) (node (lf 125907840311491) (lf 1103509463866605616) (lf 125907840311491) (lf 125907840311491)) (lf 61030076604459) (lf 3473755)) (node (node (lf 15235063971) (lf 119852807913536) (lf 15235063971) (lf 15235063971)) (node (lf 1495237412451287052) (lf 828753600296828940) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1657386792662138960) (lf 85766202163211))))) (node (node (node (node (node (lf 155653) (lf 4295393291) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 131948912214080) (lf 1351717) (lf 1351717)) (node (lf 121509793849485) (lf 936849886958714892) (lf 121509793849485) (lf 121509793849485)) (lf 132507192107217)) (node (node (lf 9887797105876965343236) (lf 1080949679992307736) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 15906201741) (lf 1144046255204073556) (lf 15906201741) (lf 15906201741)) (node (lf 1826967) (lf 8781587036667273412678) (lf 1826967) (lf 1826967)) (lf 141304358953183)) (node (node (lf 14161207443) (lf 1035913683047809052) (lf 14161207443) (lf 14161207443)) (node (lf 105015642841239) (lf 1103490770289606676) (lf 105015642841239) (lf 105015642841239)) (lf 15772442819) (lf 3326241)) (node (node (lf 121506840682645) (lf 119854821228596) (lf 121506840682645) (lf 121506840682645)) (node (lf 1026932878448541828) (lf 134703731900490) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 13355938164155175485482) (lf 3318163))) (node (node (node (lf 1597575) (lf 139647037456436) (lf 1597575) (lf 1597575)) (node (lf 10847144912193109417990) (lf 1053967664244621376) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 6375989319) (lf 828750302432985110) (lf 6375989319) (lf 6375989319)) (lf 974947)) (node (node (lf 385031) (lf 112155286831128) (lf 385031) (lf 385031)) (node (lf 11879702699) (lf 8634112179761805312100) (lf 11879702699) (lf 11879702699)) (lf 12765570287405265141786) (lf 3187075)) (node (node (lf 10470203524) (lf 8486529180390187106332) (lf 10470203524) (lf 10470203524)) (node (lf 104465551409306) (lf 134702523695130) (lf 104465551409306) (lf 104465551409306)) (lf 1892455) (lf 3244337)) (node (node (lf 4228112407) (lf 1144040757645852724) (lf 4228112407) (lf 4228112407)) (node (lf 15637995717) (lf 1103509465343000646) (lf 15637995717) (lf 15637995717)) (lf 1974509) (lf 3309929))) (node (node (node (lf 9463472261) (lf 125353386082368) (lf 9463472261) (lf 9463472261)) (node (lf 12416508041) (lf 1035940071327039564) (lf 12416508041) (lf 12416508041)) (node (lf 62128917192781) (lf 828753601639006240) (lf 62128917192781) (lf 62128917192781)) (lf 2007269)) (node (node (lf 1187857) (lf 1053962166686400536) (lf 1187857) (lf 1187857)) (node (lf 1369155863667154960) (lf 1144046255204139120) (lf 1369155863667154960) (lf 1369155863667154960)) (lf 69825498701915) (lf 3293449)) (node (node (lf 1261025489527668744) (lf 112155286831156) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 4362592305) (lf 1103486373316771876) (lf 4362592305) (lf 4362592305)) (lf 131407143297191) (lf 3342661)) (node (node (lf 53330676293663) (lf 8486421108292781178934) (lf 53330676293663) (lf 53330676293663)) (node (lf 15638077577) (lf 828750301493461000) (lf 15638077577) (lf 15638077577)) (lf 132507192090855) (lf 3391859))) (node (node (node (lf 1630343) (lf 139646433132551) (lf 1630343) (lf 1630343)) (node (lf 1044936280432230536) (lf 1080976068808933452) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 5704933443) (lf 909828290939273254) (lf 5704933443) (lf 5704933443)) (lf 25233924214)) (node (node (lf 11879456905) (lf 85767544537116) (lf 11879456905) (lf 11879456905)) (node (lf 3557187621) (lf 1103509461182251016) (lf 3557187621) (lf 3557187621)) (lf 193520556818512) (lf 3211543)) (node (node (lf 18143888236565) (lf 1080976068271767604) (lf 18143888236565) (lf 18143888236565)) (node (lf 8338874188302428700867) (lf 1103509463195516966) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 15638257893) (lf 3244369)) (node (node (lf 10805821584) (lf 9372026953419035902006) (lf 10805821584) (lf 10805821584)) (node (lf 981897982156300482) (lf 7010429357724455305228) (lf 981897982156300482) (lf 981897982156300482)) (lf 9372026984762366017742) (lf 3408255)))) (node (node (node (node (lf 286731) (lf 119852807651339) (lf 286731) (lf 286731)) (node (lf 1351843) (lf 1026940568519524416) (lf 1351843) (lf 1351843)) (node (lf 8707854109071898132676) (lf 6125039689778361270292) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 141303419363505)) (node (node (lf 10537279629) (lf 4295393304) (lf 10537279629) (lf 10537279629)) (node (lf 129754184581260) (lf 8634103167064992415834) (lf 129754184581260) (lf 129754184581260)) (lf 14967005383) (lf 141304358756543)) (node (node (lf 1220629) (lf 1144000075715313692) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925142) (lf 1103512760522489876) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 57731139018789) (lf 3211559)) (node (node (lf 990879889489084564) (lf 128649974775860) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1468229558381068294) (lf 134706147819630) (lf 1468229558381068294) (lf 1468229558381068294)) (lf 131407411765419) (lf 3490145))) (node (node (node (lf 873787397950718084) (lf 918834384642424843) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12282355879) (lf 1053968763756265536) (lf 12282355879) (lf 12282355879)) (node (lf 14027448519) (lf 8191075027137100775446) (lf 14027448519) (lf 14027448519)) (lf 679987)) (node (node (lf 81605370723245044590002182) (lf 128649974513688) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11745452199) (lf 9371999957110039068772) (lf 11745452199) (lf 11745452199)) (lf 122610245001371) (lf 3293443)) (node (node (lf 10256524826167014998022) (lf 8855491083462813499420) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1564735) (lf 1103478676466827296) (lf 1564735) (lf 1564735)) (lf 61029808136231) (lf 3375413)) (node (node (lf 10805829783) (lf 131949449314356) (lf 10805829783) (lf 10805829783)) (node (lf 14027382921) (lf 1103509466014089296) (lf 14027382921) (lf 14027382921)) (lf 1957999) (lf 3441003))) (node (node (node (lf 13221601413) (lf 128649974513675) (lf 13221601413) (lf 13221601413)) (node (lf 11879620745) (lf 1144026463994544204) (lf 11879620745) (lf 11879620745)) (node (lf 12396716465226540220432) (lf 882806692772347936) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 8121147447)) (node (node (lf 5435957261) (lf 1035953265466703896) (lf 5435957261) (lf 5435957261)) (node (lf 1450129) (lf 1103466580228128776) (lf 1450129) (lf 1450129)) (lf 105785658228184424664121374) (lf 3244301)) (node (node (lf 10404368996933625331722) (lf 125351036977204) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1597507) (lf 1103496268921569316) (lf 1597507) (lf 1597507)) (lf 8781695141208057757862) (lf 3260743)) (node (node (lf 53330676293661) (lf 8486484158687564480566) (lf 53330676293661) (lf 53330676293661)) (node (lf 58829979623499) (lf 8191075019440519381000) (lf 58829979623499) (lf 58829979623499)) (lf 140203907735783) (lf 3375481))) (node (node (node (lf 1188959098322862084) (lf 1053967664244621323) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 10994736874783047434250) (lf 8053850196) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1728707) (lf 1071957877524906022) (lf 1728707) (lf 1728707)) (lf 2105565)) (node (node (lf 14027202705) (lf 1035913683047710748) (lf 14027202705) (lf 14027202705)) (node (lf 34638307581975) (lf 1103473177566429196) (lf 34638307581975) (lf 34638307581975)) (lf 1859683) (lf 3326231)) (node (node (lf 1946378261) (lf 6443139124) (lf 1946378261) (lf 1946378261)) (node (lf 55531042086981) (lf 134702523875376) (lf 55531042086981) (lf 55531042086981)) (lf 1908967) (lf 3424597)) (node (node (lf 2885984291) (lf 112156629106752) (lf 2885984291) (lf 2885984291)) (node (lf 1053962173398212802) (lf 7674512144379207122956) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 9372026984762097385646) (lf 9060220939)))) (node (node (node (node (lf 548899) (lf 126450682724363) (lf 548899) (lf 548899)) (node (lf 1876133) (lf 119854821228608) (lf 1876133) (lf 1876133)) (node (lf 1695823) (lf 7674566191972782178324) (lf 1695823) (lf 1695823)) (lf 141303419314385)) (node (node (lf 112710479093893) (lf 6442876952) (lf 112710479093893) (lf 112710479093893)) (node (lf 4228259887) (lf 9371981937213971415130) (lf 4228259887) (lf 4228259887)) (lf 16577716375) (lf 1153061708850118878)) (node (node (lf 46732801155093) (lf 1053928081825890332) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819259563) (lf 134702523662358) (lf 12819259563) (lf 12819259563)) (lf 1603336999258325028) (lf 3326247)) (node (node (lf 1302559) (lf 1035953265466703924) (lf 1302559) (lf 1302559)) (node (lf 15503777987) (lf 1103503967247908926) (lf 15503777987) (lf 15503777987)) (lf 1071986469458493610) (lf 3424613))) (node (node (node (lf 2483101701) (lf 5637668871) (lf 2483101701) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 1080992560946430016) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14966972619) (lf 828753601236353050) (lf 14966972619) (lf 14966972619)) (lf 2007251)) (node (node (lf 1695889) (lf 1053954470104891416) (lf 1695889) (lf 1695889)) (node (lf 16040452263) (lf 8855491124144743727206) (lf 16040452263) (lf 16040452263)) (lf 999920078253801626) (lf 3482023)) (node (node (lf 12282224791) (lf 100061195714612) (lf 12282224791) (lf 12282224791)) (node (lf 12819292335) (lf 1103496268653133856) (lf 12819292335) (lf 12819292335)) (lf 131407277777095) (lf 3309887)) (node (node (lf 12819095707) (lf 100061195796534) (lf 12819095707) (lf 12819095707)) (node (lf 1712325) (lf 5460866824533992112136) (lf 1712325) (lf 1712325)) (lf 62129856897103) (lf 3309935))) (node (node (node (lf 1105927) (lf 8053587979) (lf 1105927) (lf 1105927)) (node (lf 12416589961) (lf 8855464088253328293964) (lf 12416589961) (lf 12416589961)) (node (lf 16174948559) (lf 7674737335355692335136) (lf 16174948559) (lf 16174948559)) (lf 17114783975)) (node (node (lf 3288604689) (lf 1144039658134208536) (lf 3288604689) (lf 3288604689)) (node (lf 1466419) (lf 1103478674856214536) (lf 1466419) (lf 1466419)) (lf 17114587355) (lf 3162383)) (node (node (lf 10537361555) (lf 8053588020) (lf 10537361555) (lf 10537361555)) (node (lf 5033746499) (lf 1103478676869480486) (lf 5033746499) (lf 5033746499)) (lf 1908841) (lf 3195211)) (node (node (lf 87045020344130017658339344) (lf 8634103147273783115830) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 99740291233317385788735498) (lf 5534689831825006821388) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 140203907735727) (lf 3473785))) (node (node (node (lf 1187977) (lf 131949449314311) (lf 1187977) (lf 1187977)) (node (lf 15771984035) (lf 125352379449428) (lf 15771984035) (lf 15771984035)) (node (lf 46734814781461) (lf 909834889216999492) (lf 46734814781461) (lf 46734814781461)) (lf 140753864851676)) (node (node (lf 1812111379) (lf 1144000075715215388) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091763) (lf 1103509461450686476) (lf 105015777091763) (lf 105015777091763)) (lf 6913024035) (lf 3195163)) (node (node (lf 2214830093) (lf 131948912214068) (lf 2214830093) (lf 2214830093)) (node (lf 11953940565910645915652) (lf 1103492971191943216) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1974505) (lf 3359067)) (node (node (lf 11208532131) (lf 1080976068271767616) (lf 11208532131) (lf 11208532131)) (node (lf 42336231399437) (lf 6125039685380314759180) (lf 42336231399437) (lf 42336231399437)) (lf 62129856913457) (lf 131950455947288)))) (node (node (node (node (lf 1335429) (lf 131948911951883) (lf 1335429) (lf 1335429)) (node (lf 56628540203047) (lf 128649974775872) (lf 56628540203047) (lf 56628540203047)) (node (lf 7449747535) (lf 828753600833699860) (lf 7449747535) (lf 7449747535)) (lf 8892402629997261095088)) (node (node (lf 253969) (lf 131948911951896) (lf 253969) (lf 253969)) (node (lf 7449468971) (lf 125352379449440) (lf 7449468971) (lf 7449468971)) (lf 1558297154224275530) (lf 1148553160883421374)) (node (node (lf 85771907383428) (lf 8486484144393913319452) (lf 85771907383428) (lf 85771907383428)) (node (lf 12752142506) (lf 1103512760656707606) (lf 12752142506) (lf 12752142506)) (lf 9003074085041039229092) (lf 3309867)) (node (node (lf 6375612447) (lf 1144039658134208564) (lf 6375612447) (lf 6375612447)) (node (lf 15503777987) (lf 1103503967650562116) (lf 15503777987) (lf 15503777987)) (lf 15906726093) (lf 3424615))) (node (node (node (lf 4630618117) (lf 119852807749643) (lf 4630618117) (lf 4630618117)) (node (lf 15637733541) (lf 1144046255204073536) (lf 15637733541) (lf 15637733541)) (node (lf 16040845519) (lf 7305649331493499338784) (lf 16040845519) (lf 16040845519)) (lf 1859795)) (node (node (lf 1433759) (lf 128649974677528) (lf 1433759) (lf 1433759)) (node (lf 62126769446959) (lf 9372026979807314968678) (lf 62126769446959) (lf 62126769446959)) (lf 14832853149) (lf 3178761)) (node (node (lf 18143619768329) (lf 1035927976698888244) (lf 18143619768329) (lf 18143619768329)) (node (lf 17114325151) (lf 1103473179177041956) (lf 17114325151) (lf 17114325151)) (lf 131407143526567) (lf 3547567)) (node (node (lf 14966841503) (lf 1080963973643763766) (lf 14966841503) (lf 14966841503)) (node (lf 1613961) (lf 828744803935240200) (lf 1613961) (lf 1613961)) (lf 61030076833839) (lf 3441009))) (node (node (node (lf 581639) (lf 1026932871938015243) (lf 581639) (lf 581639)) (node (lf 828759099600830600) (lf 1035940072535146572) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 16174948497) (lf 828759099599880230) (lf 16174948497) (lf 16174948497)) (lf 16577781943)) (node (node (lf 10805715085) (lf 1144046255204073496) (lf 10805715085) (lf 10805715085)) (node (lf 12282388643) (lf 1103490769484300296) (lf 12282388643) (lf 12282388643)) (lf 17114587343) (lf 3293455)) (node (node (lf 14698143899) (lf 112156629106740) (lf 14698143899) (lf 14698143899)) (node (lf 15235326147) (lf 1103490771497566246) (lf 15235326147) (lf 15235326147)) (lf 66528037642341) (lf 3457357)) (node (node (lf 88521290514576) (lf 8855491097756464660534) (lf 88521290514576) (lf 88521290514576)) (node (lf 129206375243971) (lf 6124985642184786214924) (lf 129206375243971) (lf 129206375243971)) (lf 140203773485263) (lf 3219847))) (node (node (node (lf 614411) (lf 85768349646872) (lf 614411) (lf 614411)) (node (lf 11879669901) (lf 1144040757645852756) (lf 11879669901) (lf 11879669901)) (node (lf 186922681532436) (lf 1044943977549987910) (lf 186922681532436) (lf 186922681532436)) (lf 1720444884563640382)) (node (node (lf 12013707411) (lf 85767544635420) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091735) (lf 1103473178103300116) (lf 105015777091735) (lf 105015777091735)) (lf 15369789603) (lf 3326235)) (node (node (lf 121506840682651) (lf 1026940568519524404) (lf 121506840682651) (lf 121506840682651)) (node (lf 15369609413) (lf 1103512762401538096) (lf 15369609413) (lf 15369609413)) (lf 1630363545429098570) (lf 3490139)) (node (node (lf 11476983971) (lf 6443139136) (lf 11476983971) (lf 11476983971)) (node (lf 114912724082885) (lf 828755799320117260) (lf 114912724082885) (lf 114912724082885)) (lf 1657386792662138928) (lf 918820090991050763))))) (node (node (node (node (node (lf 286725) (lf 112155286732811) (lf 286725) (lf 286725)) (node (lf 55528894275619) (lf 8053751872) (lf 55528894275619) (lf 55528894275619)) (node (lf 114912724033677) (lf 8560199054298754662412) (lf 114912724033677) (lf 114912724033677)) (lf 132507192107185)) (node (node (lf 9887797112474236461066) (lf 85769960259608) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 129754184630436) (lf 139646433427540) (lf 129754184630436) (lf 129754184630436)) (node (lf 2023623) (lf 8781650087062056714310) (lf 2023623) (lf 2023623)) (lf 141304358953151)) (node (node (lf 12013756563) (lf 1053928081825726492) (lf 12013756563) (lf 12013756563)) (node (lf 105015642742935) (lf 1103496267847827476) (lf 105015642742935) (lf 105015642742935)) (lf 15772442787) (lf 3178789)) (node (node (lf 121506840682637) (lf 1144034160575987764) (lf 121506840682637) (lf 121506840682637)) (node (lf 1630279) (lf 134704134553680) (lf 1630279) (lf 1630279)) (lf 131407546245323) (lf 3375457))) (node (node (node (lf 1335443) (lf 100059853537287) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 1080989262411497536) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449731143) (lf 7231844335302459260950) (lf 7449731143) (lf 7449731143)) (lf 974931)) (node (node (lf 385055) (lf 5637668888) (lf 385055) (lf 385055)) (node (lf 11879702695) (lf 8855473108646722584676) (lf 11879702695) (lf 11879702695)) (lf 122610379350171) (lf 3195139)) (node (node (lf 1237015) (lf 8634112140179386712092) (lf 1237015) (lf 1237015)) (node (lf 532533) (lf 1103509462390210586) (lf 532533) (lf 532533)) (lf 61029942616135) (lf 3260721)) (node (node (lf 6375596055) (lf 1080992560946430004) (lf 6375596055) (lf 6375596055)) (node (lf 13356277897) (lf 1103512763877933126) (lf 13356277897) (lf 13356277897)) (lf 15906676941) (lf 3342697))) (node (node (node (lf 10000343173) (lf 125351036977163) (lf 10000343173) (lf 10000343173)) (node (lf 15637880999) (lf 1053954470104957004) (lf 15637880999) (lf 15637880999)) (node (lf 62127843418129) (lf 7231871362397781671968) (lf 62127843418129) (lf 62127843418129)) (lf 2023543)) (node (node (lf 1140957193) (lf 128649974775832) (lf 1140957193) (lf 1140957193)) (node (lf 1450159) (lf 1103458883646619656) (lf 1450159) (lf 1450159)) (lf 53332690034719) (lf 3326217)) (node (node (lf 1269787) (lf 5637668916) (lf 1269787) (lf 1269787)) (node (lf 35738356162593) (lf 1103489671851704356) (lf 35738356162593) (lf 35738356162593)) (lf 135805189808295) (lf 3162439)) (node (node (lf 35736342732825) (lf 918834387595395126) (lf 35736342732825) (lf 35736342732825)) (node (lf 1908873) (lf 7231844327605877866504) (lf 1908873) (lf 1908873)) (lf 140203907735787) (lf 3424627))) (node (node (node (lf 1122313) (lf 1026940568519524363) (lf 1122313) (lf 1122313)) (node (lf 1044936280432214152) (lf 9372026965513663807564) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 5704933395) (lf 936849888703545382) (lf 5704933395) (lf 5704933395)) (lf 25233924200)) (node (node (lf 14026940553) (lf 981870486713958428) (lf 14026940553) (lf 14026940553)) (node (lf 3557072917) (lf 1103512759717183496) (lf 3557072917) (lf 3557072917)) (lf 193520556818464) (lf 3227927)) (node (node (lf 18143888236557) (lf 112158239719476) (lf 18143888236557) (lf 18143888236557)) (node (lf 1613893) (lf 1103512761730449446) (lf 1613893) (lf 1613893)) (lf 15638257893) (lf 3342673)) (node (node (lf 10805805200) (lf 1144014369366933558) (lf 10805805200) (lf 10805805200)) (node (lf 1053955576194228418) (lf 7231790286609372577804) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 9372026984762366017710) (lf 3441023)))) (node (node (node (node (lf 548875) (lf 9060483124) (lf 548875) (lf 548875)) (node (lf 15369281699) (lf 1035947767908483136) (lf 15369281699) (lf 15369281699)) (node (lf 8707854109071898132620) (lf 828750302298767380) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 132507191877809)) (node (node (lf 112710479126669) (lf 112155286732824) (lf 112710479126669) (lf 112710479126669)) (node (lf 1433647) (lf 8855464095949909688410) (lf 1433647) (lf 1433647)) (lf 14967005335) (lf 140204310388959)) (node (node (lf 46730922074131) (lf 9371864809538799108124) (lf 46730922074131) (lf 46730922074131)) (node (lf 9076626847213796245654) (lf 1103472078725873686) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1603338648727339076) (lf 3227943)) (node (node (lf 990879889489084556) (lf 131948912312372) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1468229558850871302) (lf 1103489673596534846) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 129207851638955) (lf 3514795))) (node (node (node (lf 1089541) (lf 1026920779659116598) (lf 1089541) (lf 1089541)) (node (lf 15503581351) (lf 1080990361923141696) (lf 15503581351) (lf 15503581351)) (node (lf 14966989007) (lf 8560009908611962896406) (lf 14966989007) (lf 14966989007)) (lf 1666396739890462770)) (node (node (lf 1187975) (lf 131948912050200) (lf 1187975) (lf 1187975)) (node (lf 12819226795) (lf 1080989262948466788) (lf 12819226795) (lf 12819226795)) (lf 120410684874907) (lf 3318163)) (node (node (lf 10256632915856673923078) (lf 9371999917527620468764) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 69823350956087) (lf 134702523744288) (lf 69823350956087) (lf 69823350956087)) (lf 108203214782563847118798918) (lf 3391797)) (node (node (lf 12819112095) (lf 1144046255204073524) (lf 12819112095) (lf 12819112095)) (node (lf 1908935) (lf 1103512764549021776) (lf 1908935) (lf 1908935)) (lf 62129856929895) (lf 3457387))) (node (node (node (lf 11074183301) (lf 131950455947328) (lf 11074183301) (lf 11074183301)) (node (lf 15637815461) (lf 8634058123372137234508) (lf 15637815461) (lf 15637815461)) (node (lf 12396716473473078771728) (lf 1044936279357980704) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 8523800679)) (node (node (lf 2214731785) (lf 1053967664244621336) (lf 2214731785) (lf 2214731785)) (node (lf 1974449) (lf 1103469878763061256) (lf 1974449) (lf 1974449)) (lf 12913288357932668928030) (lf 3260685)) (node (node (lf 10404368998033136959498) (lf 126450682822708) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 4765294659) (lf 1103503965503078436) (lf 4765294659) (lf 4765294659)) (lf 9076843046387410583718) (lf 3293511)) (node (node (lf 53328528744465) (lf 1026920777310273590) (lf 53328528744465) (lf 53328528744465)) (node (lf 99739700883462732043010058) (lf 8560009900915381501960) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 132507192058063) (lf 3408249))) (node (node (node (lf 1188963496369373188) (lf 1080989262411497483) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1433771) (lf 1035953265466703956) (lf 1433771) (lf 1433771)) (node (lf 1728659) (lf 8560199070791429079082) (lf 1728659) (lf 1728659)) (lf 2007277)) (node (node (lf 7674638256168252833928) (lf 1053928081825628188) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11437512784544503578662) (lf 1103478675124649996) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 6913040483) (lf 3490073)) (node (node (lf 1946378253) (lf 125351037141044) (lf 1946378253) (lf 1946378253)) (node (lf 46734412128261) (lf 1103486374122078256) (lf 46734412128261) (lf 46734412128261)) (lf 16175145189) (lf 3473749)) (node (node (lf 2886000675) (lf 1026932871938015296) (lf 2886000675) (lf 2886000675)) (node (lf 1679437) (lf 8191020978444014092300) (lf 1679437) (lf 1679437)) (lf 9372022478413690945710) (lf 9060122648)))) (node (node (node (node (lf 77978150488493595035746308) (lf 128649974415367) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369281669) (lf 1144034160575987776) (lf 15369281669) (lf 15369281669)) (node (lf 5436465227) (lf 8191075026037589147668) (lf 5436465227) (lf 5436465227)) (lf 141303419117745)) (node (node (lf 13758472325) (lf 125351036878872) (lf 13758472325) (lf 13758472325)) (node (lf 7449485359) (lf 8855491117547673960538) (lf 7449485359) (lf 7449485359)) (lf 1108007568218308758) (lf 1153061708850118846)) (node (node (lf 46732801187861) (lf 1080949679992766492) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819259547) (lf 1103489670912180246) (lf 12819259547) (lf 12819259547)) (lf 1603338648727093284) (lf 3162411)) (node (node (lf 2214846491) (lf 1053967664244621364) (lf 2214846491) (lf 2214846491)) (node (lf 1695943) (lf 1103509464806129726) (lf 1695943) (lf 1695943)) (lf 1062978719843958954) (lf 3457381))) (node (node (node (lf 4630585349) (lf 9060384832) (lf 4630585349) (lf 4630585349)) (node (lf 11879637157) (lf 128650914381888) (lf 11879637157) (lf 11879637157)) (node (lf 16040714443) (lf 882806692369694746) (lf 16040714443) (lf 16040714443)) (lf 2007219)) (node (node (lf 1302663) (lf 1144026463994478616) (lf 1302663) (lf 1302663)) (node (lf 16040583343) (lf 1053968764695822438) (lf 16040583343) (lf 16040583343)) (lf 990912328639266970) (lf 3514795)) (node (node (lf 819742003734659206) (lf 981884780365135924) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819292319) (lf 1103503965234642976) (lf 12819292319) (lf 12819292319)) (lf 131407277777063) (lf 3350935)) (node (node (lf 14966579355) (lf 100062001102902) (lf 14966579355) (lf 14966579355)) (node (lf 15638077637) (lf 828743704423596040) (lf 15638077637) (lf 15638077637)) (lf 62129856897071) (lf 3342703))) (node (node (node (lf 73735) (lf 139647037456448) (lf 73735) (lf 73735)) (node (lf 15637881009) (lf 1026932873280389196) (lf 15637881009) (lf 15637881009)) (node (lf 16174948557) (lf 7674755349754201849888) (lf 16174948557) (lf 16174948557)) (lf 2089207)) (node (node (lf 5436088337) (lf 1080990361923141656) (lf 5436088337) (lf 5436088337)) (node (lf 3691421747) (lf 134702523547656) (lf 3691421747) (lf 3691421747)) (lf 14967070879) (lf 3211535)) (node (node (lf 120407060603027) (lf 139646432968756) (lf 120407060603027) (lf 120407060603027)) (node (lf 13356277955) (lf 134702523793446) (lf 13356277955) (lf 13356277955)) (lf 62129454243941) (lf 3342667)) (node (node (lf 87046200935750735069642768) (lf 8855464076158700388406) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 120410416455883) (lf 5682263784414951669772) (lf 120410416455883) (lf 120410416455883)) (lf 140203773485287) (lf 3506553))) (node (node (node (lf 106507) (lf 1144046255204073483) (lf 106507) (lf 106507)) (node (lf 1925291) (lf 1053968763756265556) (lf 1925291) (lf 1925291)) (node (lf 186922681647172) (lf 936856486981271620) (lf 186922681647172) (lf 186922681647172)) (lf 2089087)) (node (node (lf 1812127763) (lf 819740898383806492) (lf 1812127763) (lf 1812127763)) (node (lf 101717107957927) (lf 1103464382010146836) (lf 101717107957927) (lf 101717107957927)) (lf 15504023779) (lf 3244315)) (node (node (lf 1946329101) (lf 8053751860) (lf 1946329101) (lf 1946329101)) (node (lf 13758931139) (lf 1103496269726875696) (lf 13758931139) (lf 13758931139)) (lf 1925227) (lf 3391835)) (node (node (lf 11476967587) (lf 112158239719488) (lf 11476967587) (lf 11476967587)) (node (lf 44535388872717) (lf 7674566187574735667212) (lf 44535388872717) (lf 44535388872717)) (lf 62129856716849) (lf 85770967089180)))) (node (node (node (node (lf 1597573) (lf 8053489671) (lf 1597573) (lf 1597573)) (node (lf 10846928735012479320070) (lf 8053850176) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5302214727) (lf 1044936278552674324) (lf 5302214727) (lf 5302214727)) (lf 9445818464107209818288)) (node (node (lf 385041) (lf 8053489688) (lf 385041) (lf 385041)) (node (lf 4228243495) (lf 1080990361923141728) (lf 4228243495) (lf 4228243495)) (lf 1558297154224275482) (lf 17249067249)) (node (node (lf 10470203538) (lf 1053928081825988636) (lf 10470203538) (lf 10470203538)) (node (lf 12752142490) (lf 1103472078994309146) (lf 12752142490) (lf 12752142490)) (lf 9003056068993060733092) (lf 3326251)) (node (node (lf 2080595991) (lf 1053968763756265524) (lf 2080595991) (lf 2080595991)) (node (lf 15503843527) (lf 1103509465208782916) (lf 15503843527) (lf 15503843527)) (lf 1941739) (lf 3457383))) (node (node (node (lf 2483200005) (lf 9060483136) (lf 2483200005) (lf 2483200005)) (node (lf 12416589991) (lf 139646433427520) (lf 12416589991) (lf 12416589991)) (node (lf 1712209) (lf 7674584212968361459744) (lf 1712209) (lf 1712209)) (lf 1859763)) (node (node (lf 1695903) (lf 131948912214040) (lf 1695903) (lf 1695903)) (node (lf 1369129474381430800) (lf 1144040757646000230) (lf 1369129474381430800) (lf 1369129474381430800)) (lf 14832738461) (lf 3211529)) (node (node (lf 18143619751945) (lf 1053942375476805684) (lf 18143619751945) (lf 18143619751945)) (node (lf 140200551833775) (lf 1103475378200330276) (lf 140200551833775) (lf 140200551833775)) (lf 127008828350631) (lf 3178821)) (node (node (lf 8191210140627843104918) (lf 100063611715638) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15637979273) (lf 8191029983444245594120) (lf 15637979273) (lf 15637979273)) (lf 69826438291503) (lf 3457393))) (node (node (node (lf 1122439) (lf 125351037141003) (lf 1122439) (lf 1122439)) (node (lf 1044936280432230564) (lf 9371981929517390020684) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1080978823360118928) (lf 855785095410728998) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 2023607)) (node (node (lf 11879456909) (lf 819740897712701468) (lf 11879456909) (lf 11879456909)) (node (lf 12282388627) (lf 1103492968507588616) (lf 12282388627) (lf 12282388627)) (lf 17114587295) (lf 3326223)) (node (node (lf 14698111123) (lf 1026932871938015284) (lf 14698111123) (lf 14698111123)) (node (lf 13624729795) (lf 1103492970520854566) (lf 13624729795) (lf 13624729795)) (lf 1621357445551800420) (lf 3490125)) (node (node (lf 88521290514576) (lf 1053942376416755766) (lf 88521290514576) (lf 88521290514576)) (node (lf 129207314784459) (lf 6272559594774731063308) (lf 129207314784459) (lf 129207314784459)) (lf 140203773485231) (lf 3416479))) (node (node (node (lf 1155085) (lf 1026906483658555416) (lf 1155085) (lf 1155085)) (node (lf 15906250923) (lf 1080992560946430036) (lf 15906250923) (lf 15906250923)) (node (lf 1728711) (lf 1071965575314260038) (lf 1728711) (lf 1728711)) (lf 1720444884563509310)) (node (node (lf 14161191059) (lf 981870486714056732) (lf 14161191059) (lf 14161191059)) (node (lf 135802505339063) (lf 1103478675661520916) (lf 135802505339063) (lf 135802505339063)) (lf 15772475619) (lf 3178785)) (node (node (lf 86322065875085) (lf 1035947767908483124) (lf 86322065875085) (lf 86322065875085)) (node (lf 13758931077) (lf 134702926594110) (lf 13758931077) (lf 13758931077)) (lf 1630363545429098538) (lf 3162463)) (node (node (lf 12013854883) (lf 125351037141056) (lf 12013854883) (lf 12013854883)) (node (lf 121510062301387) (lf 8560054939110678544396) (lf 121510062301387) (lf 121510062301387)) (lf 1657386792661942320) (lf 981870486713761803))))))
set_option maxRecDepth 524288 in
private def p31372 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ed23d2c7850f491e0e3d987828e071ecc38146a78fba1a9a3a0c7dd0e811c263ee87088c5f1f2431746b18f8618ba00bc6b1002d1aa635480168d4f1a9c00b46a38d46005a034c0cf00ae01a2676c05b19d9342607b80591a1137260cb8dc88a3b191428e4c9780c6325a11ac063046904de03081368a37191428d45238c8a148a28fc6450a3d148632285209913018c6444dcd8ada152a697c2b71a6901a669780689b9706b467ec06119f9372603c80f502ca05226e3c5050059371635086749b8703740ee4dc180c206b409b4dbf8b560a1a68bc29501aa0d1c15f47199a2e1c62038c0d100e136f62708dbb88d612da6dcc59f05111cd63c287348eaf1cdc3ab46f38fb61bca389c077019600ec04046ad802e1ab43894db780520e126dac1b71b4d36ce0d680c29b630ac42f74daf8bf2113a36dc50d154d088602d8220815b1b6c0564dad8ec2112a6d5c0ed1b5310b40614da781da369621780c29b4710ec0614da181ca030a6cfc5f7089907561a381d49b3b15d43114d9b859a030a6ccc07b1a59365e3a386bc9b2b1bd43a44d9382c607726b5c3551ad533b614c8cec9b2303b46c64d8f8e921d563ee87549b1b0a940614d8b80f20a7c36ac057015a1b543ed86bd00da001c67742d185a2030a689c04d01351d2e0568d1302591b6605686d50db21f6c3e586bd0e9601ac00483889ac302b436a86d90fb61f2c35e874b1ac20e22652cca5031d362603182a7018536160d080791b09361e1768cfa9b0b03dc6c1c2ed1a5936061a282c29aff11640614d7d806202126bdc0d1083e1aaa6bcc41700ae347a1c5c057071535de06884250a561aaa6bac0ad0daa1f6c3b0844c9ae7116c0614d7180ae002403546df8dbe02b26b1c0571ac535be2b485489adb015c09e812c9ad715ec1ea4cad89c632b26b4c6c10ec91aae02b86aa9acf1abc1c74d658daa02b26b1c0ad0daa1f6c35e806c99df33bc1104d61801201b23e2c7df0f8a18ba6abc0571aad357e36087248f7f1efc0384d5d827a356e0678d5980ae01c26abc03500d1355609e80cf052633ea685c0571a15354e02b803700d535461a382c29a37138c2274cfb80ae346c3c28713043e00440038cfa9a37015c36286eb1a3533fe0568cff03b5353e37386f69a03005c0568d010d4d1c763c2871c8e871f2c3a14d4d83ee0a226a5c0f91a611d4639b87508daf1b5c0564d03815a340c0a44cad815a113c65686d49a5f34bc0ea4d4980ae031c040806b1a8f1b04366426b80f609aa6a2c7670e6e1b4a368c71d0f0a1b4239cc7d10e71350e6a1889b12e6044c4774d439a86044408a89149a8722f408b88828d5b1e143564d418736125a672c46319c934fe66284e69a7b19243314d3b8fca1dde3ef87768fa31f4c3e846dd8dba02b23b5c7df0ed534e62ac8c9c8fc31f8c3f08ce09a6f15ac2a74d358862030a699c43d09c134c603081b905fa04da38bc7db0e2d1c3e3e5870e9a5f1c04360c7cb0d8134b602c80ad1a2604c2695c7191a2e0b02365c7dd0d9533a667482c09a5315d430d4d21991e1e42687c70d12571f7438c470b80b63482359c5b112551abe3a880ad0d661b7a352c70b0e261a9435786bd0e9e343a693c6d901591aae05686d50db21a9435586bd0e96343e687806c9a4b1f2c3a54d238e261e143a74d2183de088268fc3550721347607581e49a3701a4002812a9a33020415f86cb1a2f1f743914d158856030a688cd1101591b9e3e586e69a271b9c3e586d89a231b6c65c812a8e531abc3944d0f80120e2a371c7db0dc5343602c8035019e04f4685c0690f7f02b43df86bc8df31ecc37c4cbd997a0afa67bccf70e1534260cf812a9a0f1f6c38546f58fba1bd23a3c7db0e8d34160a580ad1a071bd4680c7dd0dad33fe3df86fe99fb03e409b46e98dd21ecc3884cfb825601a467cc6e319ef1f6c35e46e18fba1b8267ac40107d133ce357871299e31f943d5c7df0f5533be38980ad0d5e1b72676c1ef043d33ae15f8ce9815a1c843dfc7db0da91ad635a87be992332443304c958c923252399c69f0b9a1a5a35cc6b90e65339e0ff82010c85339623c86b78ee2199435b87d68d771aec3f04ce38392139a047c08f08253386324867e8e5f1f7c39746bb8d761f343324cdf8c92199266ec1fb0059336e0e884e699b31db423c4cd78ca219fa398c7e30e611f1e3e3862e8edb1f4c3b646ef8d6e1bba66ac7690eeb1f8c3ba4cd38eea1f8c3e64cd18c5e1de43e987c6999f190c666c02700521422665c59d09760f7c2064cc98cf617ec3f087e30f71331e2728cc58fa21f4c3c54cc38ca20cbc17741f983f207dc1914cc1892612340854ca981fa046a52bc35f19512956219835f07d9294e5298a550aae157452e4a5594ca156452d4a5394ae29542ad8a528003001c0008293044232fe1608cbd8e161f6c3904cbb8e9a32e63d986e8996f02ec01641fb83f207ec3214cb5886a0fb2659c43d018532c60d681de8eff1f6c3bf41e781f204720f0c1e701620782657c44b0e8e32b63ed876099570aac2f64ca988660f92653c1b103b932861ac8ca0994b06c4651c42f09c132861fe842b07c9327e25f8674993b198c2888c9b8f9e1e4e3ef879299330f342514c978a8a322264ac663192719f4648c7cd191f1f8c3f04c8d82120582645c64d0cc932260fe82ad0469) (ReplayFast.packedGroup 6 0x3cde27885109e6b0f342be4f33879a1272798c46308f13cbe1e685829e5b19cc0c74f2b8b4a0a22729c41f1ca50bc632682f10d73199435c87d89e531dc43eb8c8a9e4f131424f4f258f461f9a791c5c70c3d3c8603d82910db9363e20f83550722363c1ea4f1f81da117a78ec05b03d61a8a78dc4231e330d5429683909e2f01f421087529e2b0a7c0d48d269e2707ac1044f118c9e19f2787c0e91db13c360748f0b8362030a3f0c7e10f993c26231849e9e0f157428b8f059936198a741c46b1d053c0e27885149e030fcc1f88be69dff17f477ec6b50fa93bee3e7876b08f13be63b687ac937724fc19389ba9c8b39141c44ef788761a5277ac0eb01ba2fb2779c4191c9e0e3a778c2eb06253bbe2bd8d2a9ddb00c41f980829dd7126c1e74ee9809e0482368c0810da209aa773c54504693b9637c86cf01053b8e0cf80f702913b866b4844c9dbf0abc0614edd8d8601aa76dc0f301ee2f5a205c40b0b4a117a76cc1af01853b5e019806a8e9701643a54ed5833e05246a7812c9da7014c0164ed18cba190a767c0b501661a4c2f5471985220afc38c826a9d9b16a42904ecb852207b41364ec9884e149c1c84ec78afe3b161968ec384d20c72760c77d0fd61dec3d785b10afa189433d4ebf862e383a75ec4bf0132064a75dc4ef0a213ae63248ce4824b11ac259411f824a006c08f4eb78b6219f275ac2af06853ace070845e9d63143c757c7950f593ab62d086229d5713142734ea98ed61e4c287862908ed3a9e1b683fa9d4b15bc28d4e77813239da751c4bb013205640c84ea18b5a19ea74fc65f092d3a7632f830c9d371ebc2c14e998982338274bc27706453a562d885809d2713e42c84e91865a0c7a747c4bb07be12c2746c4eb198a1992745c4c509413a262318cd999b21de2743c7cf0cc93a1625e8e8382b212ca740c7890f161dac3e884790c4e199273fc1d109d539f627e84fb005939ee21f84e49cf311e423b810d06ce39de0c98413038210fc2754e7580fa01ec2c042d185920b42739c6310ce939c62ea80c29cdf1f446454e6d84ee164a735c4f90a39212e13b831c902b2054193884a9cd301f403d8e5e9ccf160c732c6611cc71f443d64e618ef21f443324e5f89e2160a72ec4630945396e32b869c9cb3016c3a78d2519e6349c00682209caf03740614e55897612da729c3551ca30e44727cd9700d939360d880eb1b491f2e02c87cb197604c2725c0371c930344036473589fe1642199c295068e1b7439a83329c8f00dc1c88e459b2e01aa721c045013539060808dc09c7f134c23584b09c7b16ac2084e3b89563232034c347033601a271cc1a505da04aa71bc0cd007a0fdc0424dff8b3637fa695c1ed1a5538d60d681e49c67060c0f04dc7835e07922a0c5071b8d14ee29d85410c85142628486429c631d441c44d0380f60a6c6814e2f925609b2716ccf7044138ae3d18779093938a62e986949c4f118c24e4e2583d6355c711ccf7043d348e69182229c43106c3a94e1f80c206e40614e1d80620fdc0358e1b9a8e020a70cc59d0b2d385e27c851a9c2b16642e385949b6701846d946138c2e184c33a4e13818e00c40354e1183420522707c34305b60c8a706c5a50515382e15481bd1b4d38260de8cb29c0f0d3c1c44e058b92030a697c1b900c234ba701c221002a0e426fcc43d1bf1380618483050c8532ce15b8cb29bff13e42cb4d239a460e3a6fec4ff0a9d37ee2cc85969bf31a4c6f7461587ee020a308c6150c2219d26fbc1af1ad537d607081890812026a6f9c009071137c614985290bea32fc1104def856e17b26f6c06d19ee33b26f5c03500d937a62958d550e15379e2958de5869e0e426f1c6570d2937862cf82869bbf13bc64e4ddd88ae188a695c2911a5609b26edc70f0ec937662ce86749baf1a4c6eac2b70685374e3ba849c9a131b8c6844dd18d8235626e7c03b03da0204368826c9b8733e40354dab86ba0d6c3214d8583461d4a6bec06b19f23422345c2b70d160d0a68cc0cb007634626bdc0811aa21b326bbcd510e4935b609e8d089ad7060c6e14d65844a355669183909aa31b04036407180ae01c268cc0771a3133be02d8cee9a9303646cf4d1f80fa35ea68dc2931aed1a9602e86a49a1b066468647e381a6112a3efc41b1a351f7614a8d508fb701f46b547d3853e36123e5c4211a3d1f2603b8d488f8f12fc0f047c380ca36aa3e0c1991ad91ede0cc8d54871710641c547b580ee35f2036c05700d901be02b806e80d7015c035414980f2052210fc05b043d021603b8084829701e40a5414f80f2053a1c6c05d0719020603b808087a301f41e8438980ba0e221c8c05d07210e3e02e838e8447016c111422780b6089a112c05b044904c602c8130825b0164096412f80b204ba095c05902550f3e03e83ce87a701f41e9408380ee020a043c077010d1ece22283f884db01ec13643d580fa0f520a6c07902991e8e3e987c68f3b1f4c3ce47958fa61e523acc7df0eb11aa63e586a88f1f1f2c3d147538fb63592351c7db0d451cf63ed87528e771cf439d46f18e7a1bc23c6c78f0f191df63c7877c8ee31e3c3b8475f8f1e1d7a3d7c7c10f5d1e7e3e0879e8ebb1f043ae47978f821e5a358c7e30d611ea63f187a88f371f8c3cd47378e6e1eda3d3c7370f4d1d9e39b87668e8b1cdc3a247858f0a)) (q (ReplayFast.packedGroup 6 0x415447f890d12063a6c745507f9cba41f66698662a09f1a7c827507984d2409481b907b0652239c83c88eaa0f725244a690799cba3a6e2788e9b0ef5407e741901ea0ef1adc23e507589d641ce6628666a0e33abc2c150698b5e29f23f0c7e10cc9407e80f9068a0df13cc2dd8584a0db323c82c506b8ace1472834c4bb0249419e22c906586fe104a831c8f10652254a830c7e90cf9417e47a832912ad41761c182190a41416e3e88d3ca0b316cc788505788b2104a82ac32b064e2402829c8e90652252a828c5710a39413e7398698a04f0c9c50e487d822a045c43e501fa03e409a826c2150a41412e32485bb09e63ffc2c250498f9e34f281cce631ebd40ae10a8522a04f09cc0af903907ae0f6c3fb9027205600b2823c6491939411610a851ca0871f3c3304e879d0e1dac3d58477208318a42c1503f9cc63a5281ec94d20770ca4475503984e6057c25d841307b60dfc3fb802ca06f40dc195832711f940de4728329128d4096477832912a11fde81287f6a06b15b42a650338ae2148a818c1d110f11a6e34d86990caa3942817c61f0c460ac42b185eea05b15d46ee502b81da084c146502996722ec42718baca03f0f5c1ed80970122407a813c26f02ba030a80fd01f04de0574061902586560c9c3fc5023864e0cac4835021856217aa80fc15f0fee09cc01647f78fee0ca44014f7981a63de2367c2950d9d340e0d08d029ec715647b14fbb8c9e3eea6b8c0d31ae11b4603b86d09e2b016c78a4ef381a63bca3e5c1a70f95352620e8d489a9f167c6a7501d81d238d201dc03b01093f1e02d8fc69d8316c47604f7383463dca7a9c4bb1ea5102e070840a9e2700d47894615819a1852787c2a91e1d3b5607b8ed49bbb168c6ee4e1d819a38723efc0d70fbd1f7606a87dc8fb7107c3ed43cf882e0f3a7f0c1b71fc1406e0db8fce9f8b00e47e24f9f897e3e7a80cc5571d753b9e15a8ee6a02f0cbc66b4dd7837a375a741c4bd1d051ed606387b49d27166c7494f618d3e3d8271dc1b71c7537d60248df4a02b15ac2a6501384aa096c30e50118a5a1a92807c629094540360ac900b8966190419150098aea0f22803c43d0562030a802c44509c9400e31d831ca003157433346d98db2000c0078e449fff398c3324ffd8c7e153a7fdc4f90b3614727fcc13d0aa13fde3008ff59dfa199a7f9c0d10d4901a609f803300d13fc61a7838c9ca310dc158858d0bd11a9672886a49fdf10f40de869309c13dae0f78f6a9fdb0db47814feb8cba13dc2a44fe984f60c8a3e4c0310f9132ce02f80db19653f9e0f5829f043d390e06d8e429fcb140c0164c918c92324433d43cf86a20fc41e74d6b835a35aa7f1c0430a1a0dca7f0c435095a13827efc1011a613f760dc83428bcf07d411a45e58bca03042f34d4f84ee0a1a0a7cd4f029d3f6e69283889ec7192c2778f630cc53dee2968f7a9fb318d431884969faf05ec04d4fd588c611da35dc6bb0cf505ce0b981d69fa71c3410f4fd183b60ca40eb4fcf895a05827e6c19901aa1d2a790c26b0e3a3c827e5c1a702593f2625d840e9f8b05c47e24fc780f607bc3534fc58192020a7e1c65f06213f0603280630cb6153a7dfc2ed0f6d3ef60f5821e9f7716cc2974fb980ca018431e8639092d3ede2d9832f1e213ed63208fb38c76125a385c2990e153ec63f08d3c9f5f169433a41f382b23dfa0f8c1f303e21ac26c3c74d1a4a32e4693800b0259154614f8d868a9b154431c854c9f5b02dc05781e49f57003c1c84fa98c22184c1324fa78dc604aa7d2c13b18253e8e324867a9f430f7c2c84f9f8b5602642094f9d83d63e027c4c6551f113e6e1aa83ce979b02dc05781e51799394600a80071ca13e662d0851a9f2f00dc03583730e821afa5e6c06100be2f327cac6bd0e8e0e227c9c5a90ce93e4608a847c9c8f355c35e821d0ea530961a78e469813357c1604bcd977e2f345db806100be2ef609c8bbc979b01845df805f17892efe5df813d027e30225dfcc0f02763092374c2270dd204c25dcc06100be2efc5e6813917713e3e25e815903193e3619387ee9f170c9c4094f8980ca018c2e685509f0f12f433a4f8580ca018c7c1c4f70a9d35c6361874d1ae20e222c7c58d0b1e15227c0c29319dd1a9635282209eff0b6c18f4f7d83d63dee15082209ef3112c6a8cd510ec938a634f8e289eef100c7bac35907c91bee32c86968da30a5c0658d268d9f1b3c0a4800500221b42367c6fb0df21c74367826b000e02027b9c49b029d1b4614886d09ee301640d386dc9edf0d8c3214f6d895a295a7b5c299044d188602883848c3b187433586209ed306940984f6789760f5c71f4f65886e16241b183e692231ebc3bd472d8f521cb243fcf65117221fc08a89109173044408b88b89ecb225c475811312dd3d8e3e787930a1d3d862e686550d293d7e32586609ebb197c321462b8c560ba27adc4f10a1d3d660d78ede9d83131476086290c4e3d5e2be8cf10cf53b062628ec11e9d3d5631484750a293d4e1ef84109e8713dc7a14f518ebe1e62758c5b109e23ac42be4f4f898a12727a6c5af09e615f27a5c5ab01320a227a4c379070200b26dbc01b1b6d3d1e62d8c650af631b27a2c7950f7938b6716806c9e87159428d47338caa1cca7a0c77108ed3cfe25f840e9e7b1f3c6454f3b8b5a19f279cce8109cd) (ReplayFast.packedGroup 6 0x13c42c187ad0f621f443b6878d1cf2263c49c855d0c9a198a7acc463013212fc7ac899aa1a725f44c28983126e399e278855d0c9a399a34dc099097e10dc72883ed0caa00a400f836106c6434c18d83190c8619a434d50d38242064249fd0c70132265c4c08973134e26a4231855d21a60d1449f864d0cc643244c650d39302118c4d38099097e0f2c2d6843707da0d647cf843f0bf6434c3dd50c784de026425f8a5504d20f2c8278e7721ba431c4b7896b12f225dc2788583128e1ec43d7877d0fd225b42628e8b19c2405c0a3832d1efe24d2863c4bf01320f2c8708463218e41844c48f5989e2160c3d687b10eda1df47ac50c7897e26744c984f10b061eb43d8876d218d43861e5897d130a261c27885830f5a1f4469e8c8b0aaa156449b897f21bf08c42a650dd813212fc21b83ed004a0d647cf845b0c16030c33a81510c6e063c0d7831e9cef260473b8972a09f413c739831921b70fb40c890d98052435e00f8120a1ab19943e790d38ed61ddc7acc4791cba04340a3819086f702647ac837b0706434605d83ec9eb3191404c84bf1f3e3d64215851b06c60fb2867d0c919150d1619c8344a19312fc8644383897e0dec1c183ed005a02d405f8155219b07940c750cb897e191433a869f013229544c08973135226344d3846306fa3e7c21583ed06c63b544cf906f21931f3c3eb876b218f1e3473c50c5897e191433a869f1e863942841c0eb031d418623184bf211e1de43bb876d0f1239e2812c77d0fd619ea744c3671f3d39de1e589ab097e2634841908f1d120d9c3bb810d0f1239da1a2c6590d390bc63b8879882d3407c13483cb02d20d141789037204a0cac1939023212e23fc8308f431209430e3248e619cc2423a812d02520be42fc8308f43218323b4194894ea17f428c47350bd9e862692856d0ad20f142ce2ad905ba136416c3f3506f8ab63d7a830c64f0b7641bc85987af065a4182859c46309e6193c83787ad0f621e8c3be82d5216639727a1c37d1e85399627b8e64a17716cc2ad8c949cdf06cc080816091ef0cbc49f462f86ce3d0a178c3cb214a39bc1958327206e242c47f90bb1cb6118c196833911ee0b5c32682f10cca1f3c3b5877708f218bc72e50bb84d20f2c2d684371ca216041f684f70f5a0d643e8851b0aaa199a85cc62d08f139be8529079206e295413483cb20c639bc32b8a5504d20f2c85d869d0672237c64587cf0f563d342c190b911d942ee3228269079616b421b8e510b020fb427b87ad06c21f443218c8b05b6237a737c329129239bc7a685810b06253c2d690b989da3b52737c4630f5a1ec43b6877d1cdd3b5632a8e658ace1522317c1151da90d160b4901f04d20f2c31790a520ae0d14856832b064e425c7328902a15b0cac83dc32712150d1681b905f1d2a16c43d687af0f561fa43dd90790c9219f4196907b06520d14475909d8aba17f283dc94d129241ec2788463028e42b283cc8f30652255282bd09f20c53be621b85ea9ccb157474a86491cc939be72e816d08f118be13483cb1cde18bc811832b213a0c9c485890309e215742c186838f5a1f4433346478f9e199a317c3cb206e409431790630d0623cc47584f10aba160c3d687d10cc2322c32388df06721a72341c329129a252483c84f108c605b42c18ef908f118be33483cb0b5a10dc341858107da1eb43d7836106c61f4432182d505b618bc19488f31916237a317c955129a252449884f108c619343174e6f9bc61a6c19e84370d220fb485c836106c60d640488e6f0ce2415a85cc3ed004a3b7a85bd09720bd42d619690b3828e0c7a744ce89211d42c61938a02a15f051c19690ad8f4642ae16a831ea1531eac853c7bb0bf5426e32785b30cf529fe84d8a7ea14b408c81250a386522522850c26504f6098a84cc32b2131427e195909d864e242284dc5b314ed426619388fea12f0cac193890ca12b16c42dd8a78a127045c08a8888a12316c42dd89a082d342240b4507d943a28dc5018a3920fa2842847c4631e9d41f62318f4f0c9241f2846c02d05c6422e2378642a11310dc22982cf07fd420e4c0898d135633562318f4f19aa11da840c4c519c141c627890710a1d39ce714869f1ce540be23781331d3d21ee08b811510f53a6e2628fb087ff15d430e4169859e3a6c80f83ed06b20d8c1b081690c8a146c29082811eb219b41ff861f205e39bc31d8691063d3d66308841282d3407c0b48281210139be32183150d3106fe19e904e82d3407c1f68e9b06c200941378a55051a024406181691eb206b47d9831e82d30f2c80f83ed004a00a400f81231d360a34202826f0122030c0df833d066e05a4811832721060b5c472c32b11ed05a6134902502d2421419488e711e623d446f88e519a7118c6458cd31e9d06fe134831f1efe413c0df82d5024e39bc81183272107415481b832b11fe242c486890308c619242788cd11e9d39be6288169210613c42c183290f5a23cc73788de82d32524470894b12ae41e4262816902da305a628c98111de25444c6893f18a226aa843c0d91ae9421619488e8a10726744cd893b065e0bc274dc2cf203e3a6c840502f882619b4817508187da0d6422b908098a313140e6832f18a14206209866d1b3941e683d89469d37407c1f68319028e0d641b1826907960a042028ecd20f2413c811832b064e))) (q (q (ReplayFast.packedGroup 6 0x405277ccef9209323ac47190d311d93be61948957129a25144a7836d0ab23aa4824472d8e5a160a743ca8b1d0e3be4167869f04e643741f3802520f700a48255079a0aa40da77cca8b1df24154852504b8ade3d2428d852306c608640164e4384ce390c1464ef99d0e09cc54590552096438c195907b079609a4195907904f6438477c507987960cac86e8ef907ce00a483c50e59d0213aa871c27304d241541e5866d219641e4195907b1df33be486dc32712093be6279864b1df141e627b85630a3a146c10c8359196e0f9a825c3cb151609a4743905521b6417c83c827b20964304870c4f70ac6147286fc8e30652251286dce871516415486d90dd07ce3a961b183591d49437621584370c3d436e1398269079619b486587f720be41e482590c109ee158c86acf490a35432e239815f09653d567aa8476a0e31d643b590ca9d0f09a4545905507963a1c7b09071206e0c9c195890311f62414869890aa0e340dc83c90a5207a430472f85590f5a41c43ca83291eb60db44a250d386da3d8a867c3390cb21a62743ca8b20aa40dc7438269151641541e590a5064e0cac48188fb1cbe0db43d687b10f2a1d7c7f683fb040a01fc49f50cd859e188a838c8e311d60db48384e8787962a2c82a8269206e3a1c4a2894d11c225441b68e5f0f5a1ec43b6875f219711f40bb83fa9d0f41e4852905f0652192447188eb06da3a1a85ec65b0a9123de47b89aaa12f0d7c21983e6a113190418f5055897a0564259900b08e60d8413983e7016a02fc65b809321992a2e25d8169201a10160b48405151642f484480bf07da0d8c7d95003842a0a1a7d9c35920992a2e0b48a8b080b10148674cd382c2383a668d0030d312a2e81b9089217a06fc1e58a8b064e425c82a4c5185b60cdc18e4a8ba17a422405f83ed06c205a452a8a8b036a06e47d98322951706fc1e5831d06420b5416d8a8b18a2414c66984f120f242fc82f864908c633448474cd392fa266c4ce8cd3127542260b4908906420c8c31b82db0cea432c345869f06860b241ff5089a17a0584014908907d9425e19590971216430c47f50d186460c740da8160a19f0b3c14450cb8802184c14450bd82d20f6c1eb84bb201605740af87f72179431e04b8288a17b0b441438289012e08340165023a046206a4f0c0b113c141fe32b8642a03f0fb42158412a0031554167861c9cf302fc1a14883839a220a733c4e7198a1982545c1ab03c627860b080b500520fb24eaceaf1e051ee63d687951eb51a6e2dd8a8a87073d7c4d2416982d2407c13483cb101227844ea8e7920020e0c34d9041064e282474a87ad0fa234f42ad8f4314011a6e820832713fe1ee45044383a00239e44ea880904d20f2c34d83450706410419389ff1cce26d2820c3271409400673c89d51012026425f826907960e0c800907f0b0618948205001a04e42f43d687d1064e400450650bd9cbe41861938a0ca04f0c9c5094e79a04e39e44045027870627548138808a09f0c9c515502784d20f2c550907f0b0613c473bc32714512a7616b82e893ab2024858838313a927761be8f9e93ab202404c83cb1cee275481390611471275673b846310122a7404c869b068a409c86489dd0cce157464589d493bb322c4ee4feb8c923ffa1c1c27301320e0c7acc02521a12a7654e880894730c9c51c4dcb88da00b254ec327146d278680f8169101209cc04c84bf14aa09a41e5837b209e27847ac8a9d1fd642f46e590c5864e27fa6e5c099097e09a42788583064e1ec43d7877d0fd227f42628f4f1d163e8c6708461028e16ec1968191031e28047bf865b1b96125a85ec64901320f2c25f904188c643527ffc11519c93fae7f5832714113fae1e5907f064e160c2788a2a953b3fac54e8e79864e281a54ec3cb20fe397c1e58a9d08c639e27f5c327147d3d66139837b15423b54324826907960c9c50684f11df33ffc2c14ed5864e285a550c3271429278680f816904de12fc04c904f101239dc85890dd14aa118c25f809907962a844f0864921a9278604c8aa32192322c4f086650cce192c2aa90df15712a8623183cb15422b0c73cc4c51e9e1de43bb876d0f12139c23c81c1021a3af273bc809064e284249fc2cf05192026139826f14aa09a41e5893f06f6202477c8e771cf23b544ba897912ee3a542d886490f5a1ebc4a387d10fd23ae449a86630aaa156c7f589709dab0f2c83f858309e63b5474a90bc9dab3d0c4d04e79930a260c4c38e950b6219243d687af0fa21fa44a48eb9126e198c2aa855b1fd625fa404c273127e026413490c51cf220241c1c3831f3e10ac1f68363209939e61e5809921960d1473c8a5508c641fc2c184ed0c4a13cc76a89a321c2262a73cc96b130a25ec49b8c8b0f9e43243d59040927f09a41e590c7127e39e486790d30f5641fc3dd896f12ea25e44bb855d1eb1434e2c184f1133a3a544cc50cf92fa26144c189870f73157474a8f590f521ee283fc463013212fc1e587ad0f621db43be8e5d028e0644086847b06ce3e7c21590da9eb316c475885fb06ce10fc7cf4eb98ca20cbc33e4e79813212fc1e58997130225cc4d389ab135219242ae8e79028e41fa73cc191021a3ae249fd0c704d20f2c49f869b068a434c73c896f12ea25dc73389349cf302647ac84631cf224ec8678988a1c343243324e79897e) (ReplayFast.packedGroup 6 0x45ce169845d0c3945c63308c9b99363cda8b7c5a3193d45568aa8f029ba7374c3c8516d815a1e0c265516b83ca45428b4d16119e21a02855c1472155459e193895aa2cb189c24f5163864e26728b0c4f10afd424684885af134935fe1938a2688a311446bf515f9cba4576488857c9b4701946d1515ba2823c228acc3cd07f1455e0ac910aa2ab1dd43c8515386da3f541788516a2a306348a7c18f229b01240904c93992619928a5c43507d145262368642a28f16c48695145879639728a1c3cb06ce10328a0c7790eda3f5289fc3bd04c544f60268190a27711142ff51398b623ae289bc2390a9d3ad61918eb5063d44d62d886510cf544ce21a83e6a2631f543cf8530a25f10fc26084e4a25b0454798512b8ba6115430c511d8cb64472894c22b0a9d449e0f686a90e3609aa892c4f70a3d448e1cd90bca243197488e50e18b42438288fc5a10a4544761cd854e8d6f193435b8fd4998f331c332511b88c63262768c64509ee3b42861c3cd21853c9e2318f26a233085c291511789aa3a0a88aca07064e25da4e4c64d0c962722177c2d70c9a0bba889d10506394446324864d0c96276a887c4f30b5e15fa886c54f0a9208bc2f5510ba2060c7c884c1af03190e0e69e8382a20f0c7c882c2e105c600b2881c18d032203740f2501fa03e1042880c2b10d2d43fe1ac83e69d830f347604ec789e616ec7638f10a1db197411884f70ace152a871c1471931434e77f8d3ca17f16cc2ad85fa9d870b6c7614f438b4e3d0a251c147094542d616d8339063d42c616d8339063941f609b8496a0f73e7c85250498b5a186a81cc3271435288e1938a22a02709042a64cc5998a337a800c63f06393d6669f86649e8313f4107851c9e0b168427b85630a353a9616d8335063939ce21b861c951713143bc87e71d1606fe85a8ce082d305a40df8a39a16225ca202c5bb21a633c478841bf880a2a2c0df83e90cae38a250bc343063910160b484051516285c51c4c739e0a3d6a51cca5507960fa41f5843706c60c9c4fd8a0913fa13140b68a010cb635ba404d0d30ab240e2202c16912ee2a2c1e588090d3e3d844b88a39080a25ba51cc4f3209243aa404c16912da2a2c4b58979098a0f2c0b689711012285e2d290ec90132a2c0b4896b12f2131452a83e907d6030405f842b086e0d8c1ac88090cba35ba404c979128e24d41a1832f18e6404c804416da1a633c40b647999eb63d043cc44058b423a920b4c169037e285a047c4bf011d06fe2d18a8b1eb2101440481bf1ce60b4250bc5a5151605a434f8a1682d316940b44a31822a11e20b4ca8b02d243b41e583e9085610dc5188a3920020c9c83e4a39930226a4861898c946328e44d54405897e101250bc3e9059e43721bdc327146105b62dd864f0cf505a60b68a8b1eb205a41f5802b20f505a62028a8b06f605a404c8211051525ee1b68ea8901310140b48f4a82db2a2c0b6880921da0f2c1f4842b086e25ec50b9015864e287a50bce771542423c3bc877b0f2a1ebc72f832704d2438c4fb497b92f6285c2318e61064e42fc4f64e61864e286250bc327141525ee3248e6120c213c4193901513d520260b68a8b21da0f2c1f4842b086e25ec4cd8967101226124bdca1713122574404897a942f192450b84f11cc2256c80ac36d2002405250bc6491cc225f20b6ca8b02da285c876c40502d243b250bc3cb209e0c9c50b89f91013118c85f416d82da2a2c1e588f5133a261c23190bf12d22024876c2cf1e9542fe1b684770ede1e5c3ae87af1fda0fec72f820500fe09a4145416d82c605b48524ea59d4a43b41f6416d865605b2825c113114105be31886330a9105b60b18a8b209610140b183cb07d20fac06080b5017e00a400f83590136048c0b6826919a505b60b18e5f0f6242fc194877d1cba25140b6816f06da2f9a669c16119a5412e0b18a8b080a058c1f5802900563d64825903c99a7334c19050fd8b5a1872545c5a5151543ee3d2874e9e7b3cf43cc479b8f361f3269cc4ef0c9634e287cc2d70ca61ac287bc2d30c4543d6325893ca1e715c431150f185b6197418750ef89ee197487444af895e190a3b9c32711d51bc63b986f102893d461fd8f510a29403625e900c9edf0d847b750ed885610dc2b88618a1a713cc2dd857ca0f30aec21f8622a0ab10dc0614e878096026a545ce87151641e277cc2cf050d3a1e5459055214a2a2c82a8ef90d3e3d841e590d31d0e242c48284f30c961994824c7cf0f5615f42d68de29d0f2a2c74390551df2434c7b09003064e412447950d39df23a1c7b08a8b0652400c1958955129a2514869894ea1d715647af50e98462153a77cce8720063be2873c01f0135400e1679002a0e30c9c4744ef9951641548528a8b20aa42b47438a8b20aa3be487390e9064e240c486907111f543a647588f520e2238a873c3290656255c4a6894520e313c41b690150aaa0b3c14382890c46084c22e809a9df33a1c5459055079619a4336900b095e3be41958327120623ec1b690e6a02b143c64d8d3c9e7b1dc423e4ef9a12e0f2c77c8f3d11d6238c1b6901511be322c3e787930eb23fb41fd820500fe0a2a79ecef9212e0f2c194894d128a0db480a893120e23cf2873c2cf050e0a24102807f1fda3d441fd50e39fda0b3c1028286a02b0b6c32e831d0c863d9432e8497060e)) (q (ReplayFast.packedGroup 6 0x67c0cb8bba83b3138c0ec528780ae034414880ac9a330d1c14a8d18804700ac011801d2225357e6af8d569f4713147d14dd388c613c41b6850f079a374a942c5b10afd12be2578322a507167c13b8321063a18fc083901b0b2d171627f85c4a503169c291527f81f603fc2594cc98aae16cc3278cc8a4fb0ac48ff527b8ce20632826c59b209949e614f8224a4ef0a4c93ac52b11953596295829f1ac949ce32d9129230600b2808c427202149c6063806ca4df17942f4843d0d3145962b88ffa8eeb1314647877522ca19ea6fec5eb1bfa17b26aac42703d60d3c6aa483f907e1802393c1d90e061c9a936c031010149ae07b812ca4d303dc0a55267886a12b47ba5265893210d47ba4d5f9abe0afa67fc29519fd498e1aa841f072143fe21590fe8e3307b438c526182722f8a92fc7450da549760718e34a4b7468418e4e59a20606b40c64cef808e0482491c5291efa1c543d3855e919739641c8800f002a33ba444c889144222cc0e4890c9113222449181c7119522260e881cd111149661ac9132a4af10a420e84e4a44b166c912506b89ee41aa179c05900b60bca92ac66b050d494e2d28286a4a30f7c72a4ddf8c96377a927c0d1249b3024036524b882e1132924c32f1925491e8ea8496a48b18f425984b706c644ca792cf250cfd1bc6378847ca48710d41f24f458bf63d1428752418b6231cc8ce90dd87e217ea2e4d0dd0b92164291fc79f0fd1484e1f184b08f2f13c43cb87af24261442854d0a90af948f602991d29d671004759523b893630d27f9c2931fe548e63c9876b0a2e0b9c23d5237835603ac68a5235830e19d2919c0d9058211343b3872aa46300cc07a8165019e052c8f7806aa45f107c1aa8388a45b040480d522b834e04c2914c58d2041489e070842b0802026c00f83e49cd7166c2b98e6aa08b167c2b984f92089489627c8592985b171c2c94c1780ca018c81a4c0b89fe39b25dcc061177230b460b813d181530b609d813f18592086410832710a542260ac9088a44710740e98d74a4430874298521f90ae0c9c4125157897a455a90ec3cb0b21486e2c683e6a433081480c52178cae0194030846b09aa125a77ec55d213a20fe77e8662901f20fc193880e8d730b5c35c82f29df73bec33052158d3e1bea909d161040a09a4143521181360a32907c06500c6018432e91e90c7e0c42906ce6d04ee4002736c59f1cd9482e1b3843f079135c620c8d70a40f04e490345c58b3217128f9c56b23e5463634f918c9c7b026471e5155897a45528c2c56d230941762d5905c996706f4659403b819600ea7a9c59d1ea5055e25e8156a41316a47a04e4780b6391a688c0591a210cce0cd83329b0f01646c34d558a5a35547bd520783324742722c13d1ae232e43e08013000a3912902cf610b9a1ccc2b18e0b0c35480e8bc8732a403146c7a08f48a3ff03ac69a51fd8dea3b8a738c5d31ce147ee1558f0c99af131466b51f9816602d42f551f7817a02fc2f5430d861a08e418851f585ba47028f9c2cb0ba218728f8c4c5141d1b3e06586cea3df1bd435f51ed8a86190a8f5c46308f547a632e854ea3cf064c0c780fb1dd147960288120a3c7402c01651e189fa41428a4c02d02aa441a5e2c46d06c92efe32f91488e731ce41a54bbd835e3ad25dbcbbf178a2ef45db45c58b8a164a845c65b211541462d09050a3bf470c30e51dd89c23f848edc1bd063d39ce2298e729f670b747ae415782ae3eca7aec46b1eb9476615282ab0b25475e029851a8c2b00f430a51d58366040409b51d386b200b28e8c0f30259473e1b083e4a343190431f91a0a39b0adc2f751cb87b61032805c4bd08e6055c8059133096d402e25e900b09660f9c0ab8cb6a393054c25951c78cba0b7432151c18cbe422a16ec2dd2381471617c8642a38702cc05a85eea3830b7c0164c938c92324a35dc6490d7546be8d79102a37f197c23782df0c853f0e7f784e103763f0a8dec0991e7d1b6602e86d8a37704d474f51b9942a131450f51b781fa03fc32151b5816a02fc0f251b39dd206428d7c1b1031938f625f8e3ca01712f42584fb388e612ca707c4f90b3e09dc2c98fb302b212f48058321056e1a4c0de8e0e9f6746bc7d951b1865e34ea8d7c59f04ee026410a828aa35b023414451978d22190a7d9c27709f2167c2cb8593086e3ecc1f24eb7a32e3ada8d5c55d065e32524f2c6490c9a27928d4c3271379469e2ac855d1341469613491a4a2ab056425b4c99a2aa32628d2c3cb0b05468e05980b1068546861b29104a33f0fc47bc519d89e215f28cdd1110cc146661548342a32f3b148b05195864e26ba8c9c32712f1429e3c990a6a32309a48b0518f867a054418f518d8676175434b51018676440418e50fd8aea43f2250c57d122212828c5c5f919d13f9632d86430a023f92894c503225146260ac831e837f118c3e787cd0eee323c0df849e8fc319243f0518782b2461c7414aa1954226128c3c4d71d69461632e8231230714041ca854ea3030d0c15b82b30a991e8e16b86510f4545fe2d184129e7b0db479e8fec9a7713147938d3b19ad33c62d8913519e215fa8bec327127545ee6a2844a85e30db47f682f11fa945e634f85cd1ec2186c70586188f731ee48b04c9b9936199a8bbc4c10b5a1a72790c2911e4145d606c85f7052e33a28b7c69f22dd) (ReplayFast.packedGroup 6 0x2fa402e853717e2031405a80b1016608045da80e701c636845f68bd917c210642fc829119d206749a88bee840307b4102854517d214dc5f88525018a02d401a806d1ca61af435f86c517d61c5c10087090e522f841488ecb04160b042bb92e90bf20d645f683fd07cd08060768bed006a14941008ef317d108060768bed006a4d0c29282050d7a1b1468387a504022f742a2853917e62fc42f9855f07464ba2100c1ed053208820ffc0e5176a00d40748bd901da2fb406280b3033204f46868bdd03fe339c11a82eb00d633e498341ff818a03945da80ed17da03a45ec8d0d17ba04f40cc8035016608045f481ff046a0bac03586bd0dc604ba100c0e917b203945da80ed17da031472241ff818a03945da80ed17da03a45ec8d0d17ba07fc1008ae908fd339e574841908362fa46738bee9a1b01ec09e819905323894686855105d6106c20e8be526362fba9b2c13d26c704dc5ea5361852209aa720c1a7034606745ea8bd71c822f629a5d34b17694d7e1598ae9004e041c9af86432382196c11a535f804e0acc29e933504694d763a39335192e32245f48525071d32b620d8caca6b70ea45f6535997c608e45ed5357a63e2f6a6d0c05f1b414d560cd82950ea54d4e03d829b1a4d33de67b82249b230a4c14c8be11b222f7a769cdab1da54cfe5f1830117a937a602f80e3077a06c45f383b107862fa45f6834f08320f1c5f8933f087a030c14782b1056a2f7c6f48bdca6a306642428bd4a69f4c5c5f84f8183d60a4c20c805d01b210f421b8bef17d601f49a78bd9033a138c7c087530a561d845f8841908960efc780534f80fa106402e934f0e9e34946798d27043e069c0d182eb17aa39045eb534f86aa0f1c9a6c3910a562fc29a5cbe101b200d403686bd0e8e33045f98437245e2faa9a4c0e31dea2ed49a3c03526854d1601a8e52a687034c0365341852a2f9287dd0fb07214cfe1de8be7069e2fcc92685f317c2093499b533d97c24cee12a8be29b5f03646d74785a49a2fc498b878517694ce61808be2a66f149c9748ec921f743ec2af44a9886a12a299ac2fb17c54c869969320a66714b42138d250e1e4cc61c8932f802a3dea996c0d926570a84808532997ce43fe1fe90fea64f12b452a532580f601e4991cbdf06322f5a97ec5291c5a4bf2990cbb5263f09445f1531d89262fba716c003001a38b298cc07d082e1b52717cd591769327e1f78ae91c5e2f940d081a517ae2f549168c9f0d123f82717c435013a029c3498df9239a17c42bb858d089a2f7c7178762a49b493414b85f701b20b02926c52708321c94692838e99832f8414b80d920222f74660910b84722f8a660cbe1052e17dc06c8bdb006a49323c2c29701b240445ee85c1848e2f8a0a6d31d17b2370401480f10206040498c8bd717c2068c0d08bef17ca33046e38be91bae02d477a91a317e617dc33b84d503c2058c88584bf07ca2fac91787490e9e349437a87850eca05342e083cd1a914c760cb91d517ad4c6e6eb8bf2a63347545eb8197203a2f6298bc25b17c54c562f985f517da2f8415487c2a62714b41a7842707211c9e1a3819b0e4d121e34f80c31ce238a4217861e88ff121c23f864299cf12342488ce6a623179c133530f95aa0d1c56c530d91ea230a985c2dd1d39472625e91c8a6131a7c9474d5181a635449255307827a04ba982c34f1d914c0e5d98ba50a5a2d92980c05307094bfe0248122a577013432283592575492e1f8924aa5fb0a8436a4b5d96ba14a42958ba696bb2d9c2938b5c9a8b351422650938e96361c825c0130711244e19181b5063922064408913022a23b247ad093209623d297dc63f0b160c8a97cc2051a9d33662318cd909394bde0d881e4a5eb111427550ef873643ba979c0d90e314bc634f84570b4618628aec3cd22ba1272977c5ab193d4bb60188d9724e14bae122854e9ffb18ec7fe52e997b614345f352e782ce075a6cacd951ee5169e2d3851aa5cb09f41548323036a030a758c413081e0d9c1e58eb0a5c74b841399112a5c300b40af9106a5bf13e4014827705c639b46ff8323086e057c1f252dd84ee353c14580df01354b6e26a8de2a5b30db47ad52d7886e37ba968d2d112ed4a9e4d692a7150543a63198631073643a26cec6690cde367296ad1a7132a156c4cc52d381e63f2a968c36d12cd4b3e06980d116ed4b362018d12a59701bc6cb922ea5930c9c45852c781b20afa962c575059e3772961c2e71bbd4b0657292bf84a62b5a95ecd9700dd405680a89909cc339844c452bb88060e1295cc4071a254ade0d291d0a56b034c6a952b387e63de287bc4dd1c5129ee2ba90f6923310f42a448d18ab62342479c919022a23ca53aca751506155c53d52b194462652957c943064e26fa956c5d50c354aae73b899a94df156c2ae8a6e94e729cc2ac8a78a1ef19a4337845d21ed4aa622e8622a54f045446d44a1879a1282952c59f254713fc2c950dd8b5e43747a652a189fe175c2c9529f811a0a3294ec2bb0f2d12a61b084a907d9410e7549042a53713fc94d50bd873642f294dc39b0bae42f62b690bca53309cc19152978ada098a94ac215252716a428e529181c6077a8fad1f50059481634f85cd0ac616849028618a3f710f48fd528f8cae137c34c528d8626097a8edc1b723b54a2e32a85d70a954a2623591ce9777)))) (q (q (q (ReplayFast.packedGroup 6 0x2f6c5da80351aa20e145f343d581460f545f98757852e4da237ecbef1ee62faa354c75702610f56051828f01e2009c1ea843b087a10dc5f48bef17d61aa411a82eb0dfa2f549158757997648ba37ec02701460a3c354823502020c1c7bf46a987aa10ec5f4843717d60d5421e8bef014602ac078802900360084574852507221d2437a91051ee60f4c0848bd6892b0b4c2f443d5851e008400880c3014600a400d802715d2441423783d3046a17a42f782d306724d045f043d38a7a47b2051c09f051e03c4014801b004200445ee82a1053e0a4c14c8bf317ca2f845ef8d8b17da028c78780c31b422f645da910506322f5c1e98fe905a22f6c76785eb0bd200d45f7869109c60f54082847317aa0fb409e8beb1aae47bc7b943d58a4a02ac04f8ae90c8614ec5f48e531ef22fac1f78f6487a72f7414c8bdf053e2f9418c80290042006c88282a117e6009c574858b07a62fbc237908d092a042a1e9cbdd05322f7c1508bf30b1a2fac2bb829f17ca0c645eb80211b162fb405580f109363dcc37e875707aa0f4c1aa8f01014b0e8c5f440a397ba0a845f9843717d610ec5f48355087a2fbc010829917be0a4c5f0829f17ca02ac05280a301e200a400d910506322f5c7b986f71a4a3fa45ed81eb0d5200d45da82592699362e1508bf3002210c46c84cad814e06a40a682fd17c91cde0ce8cac8b8714a415082210e2a1d9c39b85c29b0f10742138bed0f862fa26bbc1a500b21f4c35e800b0ea60a7c14a936917b935b601a8d65846e2f6a67cc2ab1b411ba6295825b17e11b561558d3480df1c5468387510d7a0e44004806e843b096480941bb9b0e0e22038ccf31ed500466b28bed0fa6004420d8bef00e235dc5da401180222ed4038c1bb0dd100460088bd91aca2fb43e9807117ba087403c800300162f5c0d981b517aa2f9409e8dc31c7108766b28bed0fa608740388bdd032a4ddc36a40119aca2fb43e9821d00e22f740ca8011035606bc5da8bd71b162f923e9c0d301ae4d9a10ec1bb17d208741d88bb4843b1f4c0388bdd053e08745f2937919f235b23e9c52503762fa40388bdd032a02fc05e83af07462fc45f392fd006e2fcc6b1807b00fa01e45ef8beb17ae39442c681b5261217ba0ddc07117ba1f4c5ea81b917ca0a7c6b28bed035a2f6406b8de7176a1064352852d17e635945f687d317aa06b45ec80d7083206cc5eb8079032a01c45ee805b03722f9414f87530ec206ec5f784e31bce2ed422583ef195a17c40568783017e02f429285ed0cee133424c849b17d6358c7ba803717cd379e6b28bed08321f4c5ea81b317ae01e40ca807117ba016c0d68bd901ae06e45f2829f1a4e34941e383bd17e2379c5f347d39aca2fb43e98bd901ae10640388bdd00b606549be8be5036a2f5c03c934f1ace01c45ee829317c235945f687d317b2106406b8e4526754d3e6b28bed0fa62f6420c80d71c8a2ed4038934f17b94df66b28bed0fa62f6420c80d71c8a2ed40388bdd053e089c9a7c52b269d1f4e6b28bed083201c45ee8011035606bc5da8bd717ca034c3e9533ba6762ed26b2cd6507862ed27f3c2ed1fcd4dee98b8bb49acb35947fcc3c117e135960388bdd1ff24dec0678bd9035a2f540d78be526da0bb42958d65002a348a9bdcff900e22f740ca83a917d214ac4659377853e2f949bc937719f333e46ac5379835e06e45ec813d17a94bf615092fc9ff302846bb8bef084a4db26bbc07117ba06540dd81bd03622f545f28ff917b101c60ca807117b237a40d581b1035e2ed45eb8bef17ca01e45f1823f04722f845ed80d1052a00d49b78d7680e301c49b54d7797da0ea45f484251ac501c6038813d17aa2f8c11c8bdb006a08fc5f081b917ca033c6bb8d16a6eb0354068936797b237a45da407197c609149bc80710dc64d9c9ba8bd8a6f301c43719376a6eb06540d681ab26e94dde0ca81b9036a4dd65ea8edb025901c635e807126d54cde14b933680e301c49b44d6d835e06e40da8bd91ada2f529b9d33517c94dc6069936f8836358a9b6c3a917d14dae4918bb4a6d34d445f05367a6a24d9a6b6cd6d17ad4d9e5f08d5f976a2f941a38295019e442c6af8bdaa6a308fc5f153378bea0b0a98dc03707462f9a2e1c2a1082a10e421684330b862fbc5f68beb01a64c64264844e8403034c6b141ff853a2fcc1488be1040207fa2f3c0ab013e0a3c1aa931b0a4a179c5ed80351f2a01b298dc09f1ca600d49ac4fd1888a3f42983c0e91b654ba620b835107a1421e15a8ef3887617a21d9c3b317e138965f3834f266d0926120824917c249345f84de98022248e1228be280230044374c3b117d100466f48bef077a2f9c4918bdd262e2fc4071805f0a560d3c21283910e9e349467987650e162f7c158801117aa06b46d991ff086e2fb45f5933b17c2088e06c85f9249500465ee931717e214ac1de8be7069e37a45f7842507221d3c679870b17be1d3465c892300220bb45f18be504a209540d78bdb0dd22f82008c223002248aa491c3bd262e2fc45ee8bf31c4a4c7c4914e25a62e2fc42fa933c92472f6c97489229a1b095c5f146e98562038c02f927d17da3e040614227834a016417686e91a4e34b43878011044d1ba6005800d0dd132fe2fb80d9051e0acc1578bdd17be32fc3854ce78bee421a23fcbd5060e2f92100c07b0a8a) (ReplayFast.packedGroup 6 0xece6af8bdd020a2f540d3812b17d2028c175935117c22f8c9ba824504722ed45ed803500da1b1c1d98d630ea214947d54d5f9b862f646af8be102562fa46ca8bf30a5a04145ea80a317c6376c0678d909bb7069c4654dc39a222f5c0aa8d5f17c203a400881dc9b2b357c5f08d1117ae00446c38d9517b203a40aa81dc9b0f34445eb80291b0d36566af8be105561aac0828bd5034e028c078874b027a49846c8c2551769362629688ca9abf4dd40828bd5034e04ac5f48d1117ae028c01488cb0a5a2fcc6af8d8780f601f45ef8beb086e16340af83ec9abf04145ea80a3034e2f8c0788ef11a5934460108105028e00a400d91051a211f2e0958be9020a2f540788021002203143e980c317da10bc2158bef0f962faa688c46f021530265da813d1abd248e4918bdc9513375c5f2491d820a2f5401080111c1603b45f28d8905da2f723abc5f10bee37e45f94735806e1f4c6a8844d17d60fbc7b6412b82563bc45f146fd86322f7a1d9c0a319122f7c03d8d62825704145ea8059014604ac20a8439086610b421d8bef17d62fb45f981a700fa1f4c36f876707460ebc5f38bf10be6492a095c3b319721b0c1d88bb50dfa2f740958be107460f567258be682570044574812b054e36243e18d8707aa2fb237ec3b1176a0ecc65c86c30dd633cc051858b0dfa2f84050812a8dfb028c29cc53900d9162e7248539800e087a1d9c10517aa14e40828bd501e204c2095c10517aa016405180f102560aa41528be517be069403d83b31a4e1f4c9ad412b820a2f5405180f1004200440618da1018a03a45da8bd9027a06640958d111972000c76e453b97aa14e60d3849589062fba249d35117b90f5620b8bf317d6151439a849487671b9c098432585da087a082c10507662fcc15882b702020c921d9c10507662f8408082a9054a0c9608183248767072c1d98bdd09262ed402b810117ae04141598be5055a2f7c9ba83d5016601e405180f10022109c36e8d030e52058c29c834703ba2f6229cd3750e324cdc29c4493820a0ecc5ee82b3055a2f7c5f28de917b20d1c9ba871904762f6a1d9d37507aa04045eb807909262fbc214853b176a1bf45f4858b0a520eca2c5d3750b151bf69ba852d0b173e749ab453b87aa016c0808bd700f2028c6938d250dba33cc29d8be90a5a4cc229dc3d502022f5c03c80a31ac64bf401b8bf1074a2f9a249d3750146124c20e842717da2fa41d083ad07562f9c5da8bf10bea12e66048e4a89274dd41ea805b02022f5c03c80a31a4e124c9998be887ab0414059810117ae028c010809d0346065c0d08bef17b22f947048de905662fcc5da8bdd092640445f44105820a072e2448be8820b04145f980210022072c06180c507aa2f740808bd7014614b421384b917b2065c46544b9818a08966f4901117690416080810502062ba411284b925f6190a25cc4b90022162c5f283090685089625c80210022072c06180c50b162f941ea8bdd020a040c08080a300522ba48e685eb0a4a14ec2f88be90dfa2fac3ab83e707de116c6eb8bed05d610642268ddb04491bf601080110396030c06283d517ba04045eb80a3083e232c0cb8bd91bd21a945da44b9804200440e580c3018a162c5f283d517ba016c0808bd700f2041408180a301e200a457486910d26190c5f781a30dfa2fac21084b88dfb16243ab41cb83961bf225cc0ad0df23dca0e5c3d50202041400887d30d562fb4217842b0972072c5da80cf1a3a2f620e5cbd70fa62fb42158beb085e2fbc24d842d17e637a45ec818b01aa2f840e582590a99072e6f48bd917ba1f4c5f6842d17d214b448e81cb15111bf620a858b17ca028c37e8be305fa053237ec41507aa2f7402d810117ae01e405180ad0dba349c37c8cf31a4a1bf45f98d9108662fa4296932f082a0e426c8c10117ae01e4051841507aa2f7402d80ad0df21bf45f98d271a4a03c45f58f7317de10e478c8be88dfb03c421e84370df91d5e1f683e7097612ca355c021002203143e980c308622fb22c5c101065a040c18f43d5a6720f522a3c0351ac50f560828103004e2ba411a83d517d214fc2a3864287ab2ba40828103004e08d41e98bf30a4a04045eb80a3070e0f544918bb50d56162c0d18bef086a10bc5f58bed0eae3302355c42701e21f4c5f6842b085e2fac5f783551b2a0e422c5cae907a6248c5da8bf3084e149403c86aa87ab2ba40828103004e08d41e98bf30042004406183d5176a09240738bec87ab008400880c3018a2ba40828103004e08d41e98bf3084e14940808bd700f2028c1ea86aa8a732fc411e8bda87ab008400880c30346065c5f78bd91dea3c3466040a3804e2ba414780a30b162fcc6c8823507aa2f54081810507a50f56147802100220f542c58bf3004e028c6c882350bb2030c292853917d202ac05380f11b8601d45da812d027a0e3c5f18bd90ea208e4363934917b5370e14780270146364411a85250a722fa405586ed0ea20e3a6c8c0a326a22f8414a93728eaf2fa411a82370a4a08745ed9345176914e61ea80a315d214e45f587350b162fca39ac0271dce16248df458b8eae028a29cc0a30a724dcc16f83d515d20a8c14d8bf317be162c8e0453987960f54051828f0052006c0138011046a3b9c39a853917e63a4c2ce8bf105460a5c5f28be1262a1f0c11b824117da)) (q (ReplayFast.packedGroup 6 0x1d943ef81e517b110e614882c0844b32b40d38bd482132f84084822482574d945ec41098926042400885290a562fcc5f482ab1b4504261dc8bb50256018c032810917ba2fa45f1824b17b607ac01a806d0d7a1d1c683822101560e3a11bcfb90a9d04ae249823717e60ee45da8011054210e46c68bdf02561c2c68386bd0a722fa421386a48a730ee45da931b00d910e615083b9176a004406084150a721a945f487c3087210cc5f68bef17d617cc98c85c3034606a40f78bd70dfa2f9229cc3b9025508de1dc8bb50022028c1558bed01861f4c20a843b086e10f45f48beb17de35e403e874f1a4a33cc729803517b608dc5ee8f150e162f945ef8319062a3fa2216c02d06ae0d7c5f3924b17d50ee699e931f07722fcc5ed8923262e2fc49ba81eb1be10ee602f853917da039c00883b9085a030c9ba8de917b20ac415b8bdf17ca0d1c98f871917b50ee629c8bed01ce37a45ec805f00222fa436c83b917e610c406182b505620adc5ee8bdf17ca1c2c38787251a2d0ee65f4853917da4c5c5f885f5263e0ee471246d981ce4c5c5f8805f002214ac2938bdd17e60ad469a453992464c5c5f885f91bd22f6436c8bd50a721b945f486e90e561d9c3ef931c8dd337a45ec80710fba2f946988be28dcb0a4c20c852b1b5e1d94692870f1c051b661499375262e2fc46f48bd903320ec45f4841924e91b5621b8cf88a7337a45ec84e3090a2fba1e9c4191bc90ece5f48bdd07662f6c36a8bf3265a49341e943b3852601743e9841526422fcc21b843d17d62fbc03e835507663f6c69343b380e200440ce81a717b22f546f48bb5245e1d3c3a88cf30d8e0ecc29c46d585763e049a541fd97e610f45f781e900ba1f4c20a81fd17be3c8423f8e408d572f842fc9375087610cc5f98beb0d5607d40fe8bdb1dde2f7a355c43317d610e45f7843b17e64dd4038823508fe1aac9b5447f834e06a423f46ab80ae01f414b841519ce358c780802f06ae32da347c0350917031403643b385d604da152cbf10a6a2fca124c4f90a41089e09b848109164712112cd0d17e1053e1da8be682572ed4084c0cf17b21f4c5f680111a39041e0ce8f16814703b436a40a197b22ed409e80a1015202ac051806317ba041c5f28dd705d633ea083c0a10152018c082c55117b9028e00880a30556369a051cbd9176a2f840838bdd18122f645da810717ba105400880a301861a4c0828fe117d6107c5f4854508ba37ba082cedb020a2f5a083c7b71f7e0bac544410581523fbc24c814f0f81028e15a82b717ba3efc5f2407195d200a40958be91a222f5c083810900e210542138425083e2fcc5f78beb095a0fb42c486430d1e3f82038cd1117ae04145ea80a301e2008400883b317de01c41128bf31b0e10f4061822717da3bd46da80e717b22f845da813d1f99089e03883b317de08945f98d870d5609245ee812b17d204145ea80a301e2089c5ec81991c8a232c3a58bb50dd24982113c071044a2fcc6c383b317de1aac1248bdd02562fa40828bd500b2028c0108de923f62ed45f08d61044e1d3c3a88cf30d8e162c0948d58844f04ac5f4824917ba00841128bf307662fbc8fd8be11bd22ed47f9852b17e214940828bd50146016403886ab1b0e35840d28be51bf2180c21e8d1117ae00a4917838917d600542568c9f07c9089603883b317de04ac5f4824917ba14b4355810517aa028c4658199044a2f62038c24917ba04ac5f4810517aa028c36c80710dca2fcc296822717ca0aa41578be117be32fc3858bed0e2a1d4478d931317d632845f34071818209245ee83b317de04ac5f4810517aa03c404e87d326ea2fb45f0891d05560a940988bf317be1bac29680708dcb09245ee810517aa028c07882b705622f945ef81a505da366236cc24917ba0ecc5f78d1117ae04145ea80a301e212b45f5807d0db21b945f982b717ca06946c146e58db234445eb83b317de12b45f5849904922f740958be9020a2f54051852d044e363c5f2857b055e2f7a36cc0c107662fbc0828bd501e202743e9937517da2f8448e82ab054a04c45f98bdf0dca1d5436c43d3a6f62fc2124c249055a2f7c03d80a3054e2f849ba810517aa01641598be5034a349c37380f107a62f643a587c124c209145da46d99a222f5c0958be9093212b43ed8bea87a70924059801103c909261d98bef1a222f5c0848107020a2f5405180f1004e2ba4355824917e60f4c6c3823505d634b40d2935f17c9092636c8249176a04ac5f4935119810926095824917d11b661d98bef0d5604145ea802100222fb4726842f17b2030c0cc80e7176a04f40958be901461b62355c021002203143e980c3085e2fb21d9cd5f17ba0ecc9ba9368876734445eb83b30d560bac0138d5f17ba0acc11a831917be01ec292810517aa069c0958be900b2028c6b346ab9abe2f741d982b3020a2f540d38d1117ae028c07886ab1a5a01ec37e46ab82562fa49ba86ab0f962f846ca8bf28767357c5ee812b17d2008400883b31b2203143e9937517da2f8436a82a717e61f2c6cac52704862fc26c8cbe51b2204ac5f480f1020a2f541d9922b0dda1d443738d5f17ba069c6888bd7020e016405180271a5a4d4c0078bdf07220ab42928e9d046936461d9812b17d203c40828bd524561bb43a88d5f17ba069c051823f17c20e249ba800f1a59) (ReplayFast.packedGroup 6 0x2fbc5ec8ef5020a1af43638d070ece01c45f4932d17e6375c1758ced0df901c6002812917aa06645ec8ef5034e2fbc0cf8bd7001602bc1dc8bb500e22ba4246812b17ce1cd42fc85f7054a1d5a095c05306ae00b424881fa820b001406283b91c5d003600680048023002c992812917aa00140748bd90332003606283b9176a015c3df400b82522f5400280c507722ed45f281a500162f840748bd9027a04149b4800b800a03141dc8bb500ae04a45ea8be5034a002c693870f0ea61af40068bdd05da162a006c1cb02522f545f281a507722ed402b8005018a002c3a986bd001a2f9c008802f006a2f6c0fa8005016602bc1dc8bb500e208d4292802d23a60d5c5f58d1f17d100460948bd517ca06941dc8bb500ae0014062800b0ea61af4199400d87722ed401b80108017072c5f2812917aa0014057807100f601f4001800d17be2fac0058bdb03ee48f45f380110d7a341c192910b17b9004600280c507722ed4038801105f201ac77a812a80170aec0948bd517ca069400280c507722ed4102800b17b23bd417b8bdd05da053c13083bb17cd0bde0028be500162f6477a83b9176a000c0628be3048e2fc42fc806d0d8a1ca46c0400b87722ed4005812917aa0014062813d1aae1af437187c083972f940e58bdd05ee002c00182eb02522f5419986bd0dc63da2199c3b9176a0c0e245800485ef0bac0948bd5034a001406283b9176a015c3a986bd06060bdc17c8be68607001406283b9176a015c5f68ef501da2f641998be085ef04a45ea81a507722ed400280c5015e01c45748be305ee0c0c0fe854717b507f60fa8ed2839704a45ea8be5034a001406283b9176a1544175812917aa2f940d28005018a0ee45da813d17b23bd40748be1029e2f9c1d18be9044a000c0068e231c91053e01b82f91ac61af40068d07043d04a600282cd0251053627184ce8253072c5f0812917ba0a4c0a686bd0e8e341c0fe814f044200541c641fd829a1af43a38be102522f7414983b9000a341c0388bed01de10641c48015043e05f61758dc0829b01c4008813707722ed45f0812917ba001406280af00e22ba4175865f02fa2fbc247868f00da2f6c01b814d03f63b4c5f3417d85260ee45da8005084a04240ce8bd91dea4d0c2c580091c621c52084c005018a0ee45da80571196053c0848bec825301c40089339026d04266b0800326850016084800517d214ec00281ca821305f45f68129000a2fa4032810903fa2f7414983b9176a4dd4038801107662f7c1cf8be7006e0be46b186bd00fa00346838beb043e10cc1758edf17ca0bb49b1439f87662f7c094800517d2019408481fd17ba0a4c1dc8bb526ea015c008839f1a4e01f45f5843301860ac45f983d50a4a38b21eac00517d207f45ee83a5102a14a45f843b3825204240fe8bdd05260ee45da937500ae01ec693839f87722ed40be8bed0d820be45f3800501490be601b934282fb00149b6414d80e2004409b82f917c504a60028be902522fbc20d935a825300142418be8800b04a40548004825307f45ee814d17da053c084829307722ed49ba86a4804b0bac038801102524d8a002c00500c205f420f802517d505f60a68bed021207f45ee829326ea232c0a7c52b1ff100960a68bed002234540a68bed021207f45ee829307722ed49ba901117e63fe4158852b17be1c2c38a8d070ea21af41c680091c9100160a68bed021207f45ee829307722ed49ba8bd5004a14940a78bf30d4a10945f780a1000a2f947d68e08800b0bb493c87111a0e32e435e8f69000a39220a7c3b9176a04240fe8bdd05264dd48084025821207f45ee829326ea00945f984271b1100965ea814d17da04240fe8bdd05260ee45da82bb00223fe42aa852b102a3fcc68f8d1b17d62fbc050802517be1c2c68386bd1c96053a012d27d1ca21634012860b1bba44ca0a6c387021207f45ee829307722ed49ba8011265a0ecc20c8bf30d4a14942958bf1029a2f7c15880c300c22f540be822500fa2fac2ba8e5082fb06940be8be4829b07f45ee83b9176a0424149841926ea1a942958bf10a4a4cb45f98387076605345f282b7073e05f470f8bd482fb01c40088ae9033e069c0cc8bd717de2f646fc86090c0619d40be84a702c10e7e0fe8bdd00f610641dc8bb502120a4c9ba822580ae35820a6c1fd17ba07bc03d841907722ed4084829326ea015c6b0841907722ed408481fd17ba0a4c0a6821f0e2a341c35e8e49001238c20a6c1a517aa04240fe8bdd05260bac0a641fd83fa0ad45f98109044a2fb42fb841d055a2f7c03d82b317ca0a3c031937507722ed41cf8bdb03ea1e145f4849507722ed402b807103524dbc3a9802f0ec210b21cfc03503da01b435e871704d508960fe82ad17be0ad45f9810926ea0ee45da85c117e217d48858bdb1a5610e42bb857b0e4a2fac36090ff07a907f6031801103fa2fb468a8beb073e08945f4439f83fa2fb403180111b5108960fe8bed00c600441128da517dd08960fe8bed00c63fe420f810907722ed400880c308622fcc29382971a3e08945f141fd80c6042415d83b9176a00442e08bf101860e7c3558be9249a2fcc0fe843d086e08d45f78beb05d611fc99f86a9245e00143a886c726850e7e5f88493073e2fa2249c52507722ed408485f9002249345f9843d086e2fbc5f58d791a4a))) (q (q (ReplayFast.packedGroup 6 0x41ea098c9a9158226344a889731ebe1f5c3c6889b03a2336c97a8963026204340898ebd11dd04c67af87cd191e192c6728efb085a13442338fb702612fae15e85b70bf92b062f88ac113512fa62d690ec97cf0d243004be5857610fc3004be385b63a4249fc5ab0636431c88249198b4215bc95448f7822643922b4c9a90b4a15542b4899f1ebe1f3c3c98ebb040a0a3404c896312f625ca3cec4c517b513a674190a4843b1a7c7d741cb898226ac324889b131a254410e81cb13560b3c4d481d119be1aec3eb85ad0f1a187421f84e8843b15d40e5c9ab134e08744cb89a90396155482d8565133d072e4d489a713561e744cf81cb20b51e7632d839b09ee3e0c2a482b517b908764d3821d0aba26a210ec9a70f3a267c32d856d0736246431f84ed11ee24fc28782c706ce42945ee8433043a461c1e491db194523de3ce899f073626ac3c88c8f0cfe19ec2d6843311ee254248cc919221924fe2888205113626344b9848d12c616ac1468099012223bc08f81c90226329c60c479d931a26ac2ab909b0b6613bc664893f0fca1f9c22187930f3a3aec28785310086381c0f587490e1208225f0c57309252f7e77f866297bb10f42f54bdb8652260474188ee97b30df45ebc57320552f567a18962976b479c1464ae982263bea562c6451f252b0656089a6958710c40524ac18aba072c08289968e4f03543934abb9102322418e4ab7956e2aec2dd8ac0956f16c42d98ab6957f2afc56285af15852a4626b91c89513169410a90e11ff636c4801493f89de426c91f8fba924716c48538f5a923b165c2c88917856217b20fec5b303f9232e07481e491773114618813d17a1220615982348fb741b43c847d389de12323e5c2051a7109262cd82488f8713542358e8e8f8310642264371807a0dc492f80828f7f13b43128f3b0b25163e02e858e8f6f15046fd47278e4e1f723c2c62107911836306818f02b23fba3abc4191c891d2e0cc81d68c1b12f47f746078c1a181c33a4735827e48c238ac111022a23f2388c5e10d291c2e1be92808dfb220437e8113022e226237ec8bb022225c2375c5b122c11ba632a86988db3108477546afa68610647ca46ab831e01240c6404b809e012c0c846a99c9e48ba07fc0ff1b951a9613b92df1c1e434234dcdb1239a0c72347c0fb02c118ae07d81ab02c1026e06e80490135182651083271325180e32b869f0d2d179e21b8f768b8716747d045c18aba32522c7d305084e1aba2bdc03d0192059c772814a8aa339f428f45478b3e09dc145453b888a17ea29cc7930e5e18ac288450195221a6c54644cf8b4a084c49f44958b8e1a5a165c69f05964ab2249d2011e8239f47a491188923172c702448d86da143a23fc2cd04c110e61cd8433846240d2216c66702821bbc3eb43d58a020e742a443b98c4e11e21d9c39b1f050e7e2d5828c8667137c8dd43258052007c08d43038606044c08a88f08607245c088897485ef018c15a905485db10ac67a42a5886a3c2a110c1ab252107fe01483e483fb155c2778f448397267c2ad89a68327018c0fe414f86ce0f2c71e412f84ee1712095c59f04ee165a094c3df1c3104262d591bc820b16a410a906a8157106c0d48752814b0adc76c40a182e23462038c66d0325009606b8e20801b01348e9400b8bca17b421b8596800b01c45ee935101420bac0388bdd02522f541dc8bb5004a2f6409e800b015600140628be101de0a5c148800d17e62f7c5f48ff91912179c2aa85250a862fac612858f265102860948bd507722ed40128bd9027a002c00280c501422f84148829517be2f946ac83190d7a34245eb40a180e22f74005812917aa00140508bdf03fe3592050c0a117ca01c45ee812917aa0ee45da802517b204f400280c506322f5c6b68d7c814300140768bed00e22f740948bd507722ed40128bd9027a002c05580a7018a35b403586bd1aee3e9a038cbe300160a7c5f282a117e600140578d8b17da04a45ea83b9176a00945ec813d0156029c062807117b600d46ab86c30d8e1c0c3b380a11bae2fbc27187df1fa23de2050c00b02522f541dc8bb5004a2f6409e8005018a01c45ed8d570d7a1b8c05382eb025d01c6005829304962f82012c00b000a03a45f0829517ca0a445ef829717e60a4c5ee80ab004a4d7435e4025800a03a45f0800b05262f749a49358801b002c14a8be505222f7c14b8bf305262f7499a8c9680170014005800d17d201c40128ef480e3002c1dc8071000a03bc006936c80e3002c00280ed17da00345f4802588361252006c12917aa00141dc8419084e10945f68ef517e602845f7400b801a2f740058be305f60c4a008c1ed26c100361dc8bb5001a2f6c0f58005018a002c03886bd1a0e087c012871700222f849b08bdf044204a45ea93250632391c0cf8bd6804b00345ed81eb00e21af4683821f0016001406283b9176a015c01293250ea501c60068bdb07722ed401a8302801b003403886bd014a1c543a883b9176a00140948bd5027a2f6477a82f917ce0e8c5f48df326850296002812917aa0ee45da800d027a2f6477a80710d7a0be45f38105043e009408480a4820b0ee45da8007268501c600583b9176a04a45ea800d000a031402b8d07264a1d4c012819f19da4c8a006c01117c2002c0948bd5000a0ee45da9325001a067c0d3819917ae) (ReplayFast.packedGroup 6 0x34d4095859f20c6002c69f8d3111d5022614c8e6d1a6a07fc2c4812b04ee1fdc1a180c3063a0c84171808902c134d62ed85cb0cfb1ef4831429983fe09dc31f84ff063a244c1a182b71abd07fe13b859f0fee0b6c628831d066a07fc6a7854701be030c2c4850509fe1ef48318491053216522c4c12b086e39b20ffc27705b60c7419a8c510b3e1fdc2c4812b1cda10dc06181ff20c6002c69a821511d507fe13b87f705a2347c048808903fd1626102827705b60c7419690b70b3e13e427f88eb11da193c2c485950b5a19f43f287931d761564856458989fe16246afc8ed215a1ef483182770b3e1fdc2ca92251cda23ac31f86390a0a0c744898d5f11be42c419a87cb053309dc2cf8d4f05a20f641f092dd00360a626afc55905d6377c1028d4f05a20b2421a8e2906851ef647682770b3e1fdc2f88d611abe18fc27c8e97063a244c47590ad0f7a16b42d98595216e0cec6ef82051a9e151c06f80c307b20f8496e801b02c1359615d92f89ac3156c8564d5f825639b42d688ed20c634c447587bd9abe17f43de87d121d642b26afc2bb1a9e081469c90ac9a7f238460585d7216e16b469a82db11be3ae43f387d10ca234fc2ae90ac9a7f198c8564d359816175c85b85ad04ee0c7419685c1215934c610a8d4f0a8e092406f92cc91f7437c19388fa8533334c05f83e481130b3468f80891a9e02bc1f18cc1220a057c74b41ff816a02c405981ff19a507be0f7829904d934b6140928c9a5732242c94d1f84ee36e268dc4372435042e0af84730215346603c8d849a0b01e46824107882e035c0838dac8973034425c457d87e215f2665cccb225e3a3a442d06f1cc6443a440c3071101045e1818885022e2272688d1051d691e761bb879c9a1b32ec2214d098066033c09f806a957f01ec1488d26956f2adc55f4cfb9c0e00dc95e41d38b52074a67cc277244933d631d863f0a95339e04c85ab203d339632784c50cfd338e222860099bb15ac40b4cc9869e1aba351c6a30e0e082a5f9c43707c9246e10a82cf223e2fcc4a8828c822323d4986891b022225e2138c2710b29331631f863d0266042a660c20d042600b2479c76b1e61230646088f3022604444bb48c19182221c08b889e997f323c7884cad8c7e0b7c86a4ca3940216ec5014a1d848a0c4248fc29f0536316a47dc32b11f5231e1638d9a885b10b450e891f038e231a650c2152065327e2b88215223d325e513832713310f1630d83c50c3d30b62e392da9813137477b4bf9864e04c2064c19701912b0e0758ac28e6b065c39a4bf38b4243ca5f8c56d21d12fbe03d92868b9316642e4481b804e206a40bc8170e651b3e0d086ce97db107c7cd4beb87e24ba25ecc5ab17b12f9e20c8e06892b1a7c24a43d58cb60f525edc545210d2f560d68d1c958313fc94549ab89f241324d4c03124e1269e32d9182933f10ac7594997886e48a24c6c57522e526062cc8c2c8137060c04d462b82f218aa4b9c59b1c2d258e32b90f692a3038495c48ef886a477244dc43d1f85220e20e91749037006c8054819a22e461a40bcf8922f11f660688e528f3b12ec8e5473b8d3e44aa317c5a9200516d604590668ad34c4413244e981ba344a261c0dd1fad124e0278cdc819303249734443833e49aa216c42d03920744483442d910622b21a5c36d2085072e8398ce2826326a44c681cb092615542168131134e20641a584c109ce1e2c3e886650c96110a1a5c98d0396195c4a889a90262269c34f84930aaa10b47b08699133e0cb432585590cca265c3eb87d90b421e3439d84eb20f20d2a0e5c9a9131a25444d581cb0f3a26ac216898d09ce33144d44493898604c44d384931356195c87b869f085a26a44c688190cce42943eb85a50f1a463419e84eb01860b4421f89190c4615a44cb44c38262269c24989ab0cae1a7c21689a9131a1ccc34c899f0982192c7334493935226344a8867703961e744d4842d131a34fc69e4443933e169490141d38ade124a0e2c64b0cc904c60e98443038a13a426181c1026216d2274cac11352191c4c684e90c5d07164c68951038a130c317843f088a258c40b84e711361e2240bc98d12a213042638bda8987206c40b4443931a2544221881b09ca13042618bda8c5f2b044d4898d12a218bc224c34920e9074e4c689510892074c40d84ea8263254415e81310c5f2b044d4898d0cce3fdc3e784e9887e111444d8962826325444c689730be2191440d8817039a23bc2d4813108c6260425e86750d4213542744131935225cc5608131133e199c3e7876b0b5218bc23b481b958241cc4d445b5958226a421685b520e6205e098899f131a4bd45ea45b59036205c36b86cb085a2b044d4898d132e16d421f844512c6199c3e7889b932e2b044b98ea91d1242922dac131133e2b044c6897312a213ac1948789214a25ec043856d12c602645fc442d92a226340e8889a826325444c6842d038216d40e28be703a604c25f3c95113522b047af87d50d6a2faa2dac98d12a226a44b98ac1085a2f9c4b181cd11de3d7c3eb878d0faa1e7c32584430b6a16ac2728425013214bc31490c8885b26a4560898d12e63d7c3eb878d0f9e4bd44b1842d06ce0df4754899697cf3d7c3ea86b5088a2f9a098c817103602b43c18d270dce04c2216c98d13522b047af87d70f1a4bd44b184eb087e)) (q (ReplayFast.packedGroup 6 0x1af4724401980c6018402a8821017202dc057880f03ca074400c843f00420434275878b1d021f440e288608043008427587890f161dac3e8866719be14ac4398861242e21a489688128043019402f8fa51791006600c8055101e074405b80af03ca018c05c806500be00845e48bc707762f3c29588610fda1bc2010c01900aa203c0e880b7015e079403087f702c602ec032813b0396046438387090e8e1bcc35f89a90042305462a8c5317ee48bc0bf8c5718663ddc0cf80f70281008603280212686002401a814518263ba461e414588320e2208cc0610276015440781d1016e02bc0f28063004204640a28015000e07ac3578c151dd230fa0a2c063101e02dc05781e500aa074400c806102760464010814503e23ba460a8c1108320eec0c4852b183107c661f8419031230ec29583bb1881062641080b91a46127443041459e26018a08cc0650042304c7748f131879006602a880f03a202dc05781e500c2019402f8021003204645e4813b0a1d046602a8821046e017c03283670792155433387d70f1a1bbc3e6880f03a202dc05781e500c601843fb816303122f2c0a280f300822f9c3a4874d0e1232e408c847519b60454915864d04a607c41048bc082331b8402a83270231062601b834f00aa208402f806506ce0f242aa86670fae1e3440781d10d5e13aa031c06100aa02dc057806500c6017c40781e503a231245e1813b181a062462587ef188e1fc601b8cc88fdf00848f24189816e02bc0f2806300ca31244078821087e0ed462381890d7a1d1c7f8864b1d19062605b80af03ca018c1da8c4700be2f0c59587f7017626a47258bf518860624309845f133e38f224fc55b093d1a2e24c83e4828312640a5406180aa1a2c0318061028202dc05781e5184505060a0805501723e2a3f6c1151025050602a868b016e02bc03280610282079461441419042192c33287d70dde05040a18033016e02bc29581e500c230bc1e083bb18563324613468b83a2203a287c121182502e6410856d00ca018c2a685ad01723e247e08fb909821aec90f40b980c601942a68055017219542a784ed1f0a143c3f992171f72203c7f784c103a2483c7ac864d105d02e603180650a9a02ec05c865b1bf9143e03180650a9a16b402a86550a9e143c3fa92171f72203c7f784c103a2483c7ac864d1061143e2ae86670f9e1f543c986b500ca017c2ae850f241617ea24fc64b0b5e2f7a1cfc099073d027604e806a893b3ca423e4237839608dc3f743f9833a075a11bc021003204845e641cb864e0152089c4ef22610156089884f00aa215c42987f1106e072c3b887d70cca199c32585551f1221220e5c05510ae485c41d912d1005044e02a8857022608dc42983f9242e20ec40786670fe220dc3e787d703961dac3bb878d0ff23cc47849005021a051c41984bf235d0fee2d785fa87f3156c424865507f108de089805510ae214c32b82370ab60fe4424423780aa215c90b883b1f5a1fc43338bb9106e1f3c08688f28227214c08988490ada044c424805510ae1954260806500c608da1fcc06500c615542ae8f8310890f562e1863d1d1d044e325805510ae485c41d88370fe23ffc4014055817602e403280610042006433b80550be2203c7d687f1106e0f5426084c5107611ac24b865b109217b42d98e830ff204740e4811318350f5602a88530c9219943e68c8f213619ec2d68c1710910a8e27785570a1d01561fc880f00aa13042628e83107501564278853101e19241fc83fb0cca1f5c3c687cf0ed620dc3f88fad0cee1fb405d80b700aa1f8435d8f59198e0a8c92b819b039e35d424e84e11f1e019402f810d07a9127641b87f100423ee45dc810d1dd211f4828836d10890fee22b8833087e192441b8665198e1f3c2608fb907820ed47e08f99109221142ac897a87f3213c3fc8853101e0fe421f87f1106e072447b43f990a61924032805f0cca1fc441b87cf02261dac1eac47d06ce40221dcc05122790d762cf82771d2e0c8431b863f05b606f41ea435ba16e13041ad835d130e056425e84d308d6135c8aa83b907ce167c13b8e97064218dc31f82db07ab19d43458e6c87730f2c25e815906ce20941ef837f0b5602641be8131220a4b8c0c7899d06463c3c134828d1cbe08144ea435da16e0d9c1ae897908c6450404c84bf0932130424e849f0796051c652810886bb42dc260836712d20d744ce8e0f12f204c423183cd228212721aec35d08c625e21aec4c106b625e42858969216e0d9c1c2809300a6151c09883cd1ba613c424e915d0ef61d743d783f91cbe17cc1348e0d135d0d6e85b836706b60d741bc837706b204ac4bc899d12d245540988987079a13c4231849d22ba1de43bd85ad0f2a1d743d783b91fda0fec72f89af040a01fc1348e0c87730d74095897902620ee46e989a50aaa0f526b3c31b0c8535862be85fa9abf0d049844d3f8672125269ac3f30f6906ee849800f0375041e27181069a63109c1c74bbf86da3c1a3decbbf23e91c66321847388e611c4016467d883a17dc22743b989e616bc8ae42998ed60ee20ffc64b0b5e43ac4428ddf17be1f5438c86b501b217ea044c08903fe13fc3de90630b8e357a0ffc08904ee39b44c085d70cf9022613b87f7053204ac04480b112260b8c0ff82cf1a3e353c66083dd1d0d07fe13b82991cda) (ReplayFast.packedGroup 6 0x15548774d6d842e083c0164d518cca1f3c3b5872f21720ba25fac5a917e9345605980c108bd2a260a185a1108a15545444d118aaa098413382fb106d2a2616785a119420ed430e8a89087610f48174ccd8c8a13e48df4cc192a2344c06f91de994b44cc0b44c779d0e0a22548c45b08a6030a51ac4f322b9242666691b686b73ffc88b8a0c8287050c1ad89630cb2357c168869f0b4a22cc8c68908934f16b490a490988ba121a481c2cf1a9d0d6e4848e611212240c8b1890306b6192c48483272076225c0e88f5909821314741897c92070d6c3258909145627fc4a688a91ffe0cac3328a0d12061f3451a81f286b724241ad92b092130d6c2ac89a70ab20d6c548890914352a462ac835b152231dc0e88cdf0fae1e3475583270c923d6426090c11d0625fa63bc32711312a462ac835b14020d6c2ac88ab05b615641ad894f0c9215647ff832b19be283c48287cd231228d67418c8f065a3a624d3ca33064e2692484c327131523ce16782771e9522ce2aa85a505a2188a44dc46b1521054e86c811f097a206c0a9914e89c302c405a84e08ddf115422e80c28ce709cc1434627866a0cdc06145e394323e8c50645cd8cde19a4311453f8c7a14fc24b44d78c92131466343998ce619b430d435b8286155432e823107362fc421c839922523ff42d685cd0ba2178c26084d7018601d422e83c90d760d6c0618075028611741688555079209845e58db7012203bc0e084c1064e282451088b3022a3ce226bc4d71135178e21c85d10aaa30ec31e823107320e6c81791bb11e6030c168807308ba098402983c88733173c1cc854c88ff06f40614143828611fc2ae8559194a28ba0a1c14308fe10ce2ae90630aba427a199c32b1211050e2aa8231134e197c23f855d07362fc461d843922523ff431e84ff0b5a189c4c7895312ea04c444e81430c9226bc21985e30666030c03a8339059a20dc10982608287074432f86651eb21f3c3eb84c10ed61eac377878d205e125c8ce84eb1d062f3c0938983005e050c6a88fd48c4f11fc2ae8555087216b461d84ff0c7a410423f855d1982189c3248c771a220c9c5188a350ede42c43d791909a2315746564cc18aba19943e787ab195a0c9c7ff8a35142646741e59154995b0c9c4574ca5864e469a494c32b12513206820897498ef465451e4c5786ee103262acc3f1205314e193903c989343144b74c43912e310619388a88eeb16b4605813088ff11fc50c847f064e2622119c23323d111fe23f899908fe35fa39cc5e30bc2030a23fc55b25621dcc16d855504621ce421990b1216a463c8c2847e8e731dcc3ba91630ee60b6c2aa8cdf0f9e1f343d58c8f0e720cb40f9831d04d230ec21c84ed09fe16b42bf8fa315191ce639c81d118851dd611882db0aaa46143ba8433216242d48c7847f84de055460680c300ea11fa3bac2db1456310462487cd065a07cc18f8a0d028e312c3ba47399926337c2fa87389887310c46a4c4b8b5a10e2624cc431455311e14a80aa8ee730fc3b98902988710e42d68c929883337c5154c3f86520cac4a64433873217842194c3d81f20c3a61dc231224130ce2368bce985f4bcc2fd478b897e1e2a615c099097e063a60bc205182d128e25f84a28bb317642ed80c298530b6c0db831e984f39bc18840b78d3e02da611d26f0d2d306e3c887a922c1305e1b38f06980713740614c01982e300c1f983f11801300e63a83f71805305e6028c8107ea31da388c65709ba1c4260ac1cf19d52f965f28f9e982706e424b4c11836a442200cc019200d1c6600c871888e7006423947bd80321ef2249c0190925303600c8cc0918f006446341d38032074a5fbc0191a212fd600c920097c300646564ac380322b0a49fc019127d154600c8550854b006415240ff803203fa5e7c0191fc9124600c8490979b006468a400d803200325e5c0191da52f2600c923c8147006405140a5803202925e3c0192615121e00c8486978700649724bc180324b8a5dcc019238d2b0600c92e093ab006473e497b8032423247bc019240923ce00c927290e7006493e48698032444a430c01924b5215e00c91fe90a7006491b484f803239c2424c01923f5211600c8be0907700648f1483780324522419c019234120c600c91d2905f00647d942dd80320b72228c01908a1209600c910490430064883481380323d22407c0191e19200e00c8ede8ff3006478742d180320b423fbc0191cad1fd600c8e4c8fe7006470440c38032030a016c019005902de2e38277016d1fbe2d28816816f02dc34a47ed82b242d23dbc0bb1cd91e2e00c80991d7a3e7c71e923703211c1e13482bb1e951bc62ae82368dc318a424645c98032171c2d1869f0c6218cc16784950d2a26042e4861f037a0abc6b944a3813238f40c883cb094515062d580990515143e35a929d0bf90b661188ac0816f385405b8980846f25ec323408b803249440af8e8f07be166418c87b70b2a382422d808b1f9107c613b90010255072e8449154838b19048aa412982520c6492841298b3a0f7c094859509fe37e20c4ce8f0c7a12ec1ef8129063212d20a0c01908e6484c01641198c8602ee00c8540817312ec6ec40b78a0a490a057c08d1a3d01962cf867480c700648068e8504e611ca030c2d90f89017e65c8d7080ab167c2c9401980aa00647c640219a0e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12fc167839f1ce608346068029003620dc8d180fe8317013c0c5415389be378a07fc0290036056c0aa82e317ee0c8c0d78281031d018e00e85a500e61554167837f01fe018c05980b1016a11740468a7b00ea2634459828d05120c4c336869f0686083413291c3106e150c2a28029079246cc18d819281ff0b3c2d28105042a1532031c01d06fe155416785a500e608bc311861d0d3e16b407f854d040a018c039911102a61992031c06302b210f46eb8db10641054e3e68c8f05e2054c098822b249225342ac894e85e301cc48d89191f4627342ac89ca82a71f34647832702a615642f1904e82a7286c3f78a3281ff0b3c2aa822f0c3a173c8f985a50c4619b42e6801d06fe03fc00e82cf0aaa18742e791f3018605442d286230cda0dfc03181b102a60632115c98712f225a4178899c81ff0fa406181510456083432d839b06ca06e40de8c1101fe125a1b2c15b06420a048d9422b80e6155494685430a8a14f42aa8073251a08ac189826712f611b41de8364845f155403985a5003a0b3c117854d041a11541bf85b50186284c13784cf097a20640ac82e322d5133e0399111087e0fa4267832d0ba2140409885ef0ab2262c4d284c512fd17be4ce88ab132914062808559064e286c8f88a328a0301cc88886650f9a1cc4647904f1926140426b8919143220ec54d44cf906e0c7423683930c7e133a2dac55500e6169400e82cf0a9a02f40a889d50bde0e642da81af031e23ac48982e322a1174666387e10c1116d60a880730aaa056c19088eb23651536946839599120a1a117c455003a0dfc2aa822f02a2196c1cd889b22520fa41ca81b9037a125c31a863d08da25ea1cac31f076a20ca117c2cf00e6155406185d1045e09bc2a68cf5251a0e5419181551819133e1da836486ff024c267401d8b4a01cc00e80b3016202d422e88b30cda1a7c1a1837f0b6a0244209840f06ee2f041f6437f803a02d422e80b111661a7c2aa8816803b222400e85a50aaa115416792c51ce619b4206840f06ee0dfc22a8555059e18742e78073017e03042d2873b068621a4475cc891a5922262aa801d0b4a1cec40bca8911d500762aa8a890b4a222440b869f258a23e433287cf0f561e4c167861b0b5a0b2c039801d0a3e08d4134928d040a40dc47d90a51fda15fc61f84f312492a260828bd90a452226167855511d6115c30e85a515120b3c2aa88eb08ae18742d692c50cda22241068213152642da444c11f00e60c4c167855511d6115c30e85ad258a19b40f085a5251a0a34133822b012e2a4c4448c0f18720ef443f850d18992a4e22b85a519261aec19684c102b605a462b802c91d7155416785a500e60c4c7218205216e192466f87cf0f2640dc47d90a51fda21fc61f8d5111d505760ae8a93096a19048ed4a9382ba12da544d1cd0bde36c40ad80bd06420c740b0879d127d29e61938970803b0074106921090430cf40adc029003621a4410826f02b6030a509c69f0b4a1554168884f0c3527661d184968c071a7c947884f0c05275619e930891f301cc326864b11f20cac49e49d18c9a43d24e7c4631e6524660398918923701cc4ec855913b524664e88559139d20ee1978eb90b7614a417781308fdf3e8c5074619913611ac0ab907c8a9b15542a6861d045e1bba2cdc04f00591546377861c8767196c1d945238b4a0b3c65082150a460a3434f8cc08a47169448d451f98ee0a1a247cfd513050cfe1739076861b15543f74307822a19946a887cf0a1a1dac7c84263a2fa26e2107c5a91089050e048840e8217174c30c4073828608540858339041e24640a18a13021601cc1bc838105ba196413183111d3a08a4122823f1a22418c2ad90c0841f042c19c820e842f0e8c817420f8286042c107838106f20b7432c8263061a085a131c6590c8a04cc42289d50cd641fc2478698842f050c0858a131232166c107838106f20b7432c883b062219ac42282170d3a2f6c81742178286042c107838106f22f1c16e86590622091411f822906ce130426a8d111efe051c193832b206e456c47f420f8286042c48c8a130672083a039c20f0aaa085c09982fd060e15440398262842f083c1a0833f0b36155428f92810a4618f4335821709ba030c03a85a71e3e120c1e445a784ce0bec13042178cb21a547798e9e841f19641078133108a19ac2428698841f166c32c855514f2085c107830d0c7e2f8416e85a70cd60e4c34c8bc509aa452a53cc51f0a4618fc335883a9233042c0a1869f1abe258c2ea80c305a70b4c48c4a139ae6050a41dc659062208b461145d5867e175490a44fd8c8a3d7427e883a92e716a45eb48ab8b76324a3b8c2db1d8d042e0a182151512050c2cd8d730bca25cc085855b0ee2166c2aa870b09f604c44c58961134a16c42228ec112fe16a4291884510360ed408f86fd18411dc60a18d730aaa042c2ad83270b52148c1b388ab14023e443b887d719be28ca085ca8902861554385859b12e613ec31f85a90a4621141b38133142625d44c789af0216260c5498cd49427050c2d4884502661554291836715121c2c2cd897309f618fc6b98327021629e432586650f9e1dac5028fd51425042e40d811f02152a4e4b28131079a260a53cc9a114f22af45498feb11ad25ce0a185552529166e32f86450aaa166c7fd8973199a3d0416d8bca9ae7) (ReplayFast.packedGroup 6 0x56492245238b4a3372280c6e1247113461028510860f3cc47ea810d060d0dae1b3836a899f13c463988e91e6d132619588fe88f31a7c34c447585a24a7c06144499cd2467472f829d224d09ae41b826b00590fee08285710a450e36168861e86ef16ac228840c86eb00ac1678c0d0b4a19ca1b5c20503250d962b7870a86a70ca4193887886970ca4838433f864e25b2199c5eb02b24542181ccb502d10a6643d8715114d09ae0aa8c1117ed08267cf88310211064e5f2839e80c301844dd80610326081e41d88e51261064e00e8061040e199c3e7831303261eac3c9801d22fa13c47ad8f3706ce08142a18327126a1234499420780c2007449888a3040e00744de86670fae1e343ea86b50f9e1eac3b58829104e26dc4da811508fa0a646a8847904d60d9c10286290a8626ca103c12513720c4c33387cf0faa1e4c40d4061841201841038061062604c4181819314490c0e03088ad003a193433087cf0e5e280c08a8fff06962a7450889f3040a226c7b388c7073d09ae80284450a764bd40ce860124ae0a5c60a420980c22fe2103c907065604c20ffc9e9079a27ea08bc117060622fa030c31303260182092c215020a1532030c0610666314c0308333003a049464b83651916195c0ff8707064e310c730899507360dd20ffc65719161f5435a81ff0736310c1ba8e6083ff0c9c4af89950b5e14ec730412586260b3c2d2857518e204940ff839b18fa017464587d70f1a0c9c40888971312267466d84c90892220c92441ff864e1402092c57519ba1a7c1658623078615a2030c33303fe00741938c8b0f9e0ca4326834b0f261f54189806111c616ac40d88f10a1e16bc47681e10a7a15b4627406186260c9c326834b19161f3c3d587930faa23e4030881b099d018664587cf0f56193447c831318e60dac8b88043069613c43ea86b50f3e081c1358525024a15b41cd8c7d071a1d24193870912b60824231806084d71934193896110320c9c4b285af110a0fec29781ed04d60d4c5f3433383fe0ccc00e864d0cc21f3c3d5876b0e5e22a44a68c5505ae04541748f31067e08145068a3106ce3a0c25e846b113605648aa86290a8644cc86c9102866707fc326801d062619843e787931eb60ccc1bb811f0ada307c43d8475111a2ba447043778cb6007432686610f9e1e4c79b82051eb60d9c3d5876b06960c4c2788543128a229416b81150ada0e6c3e28f31183e11844f590d922aa44cc30c4333803a193433087cf0f263cdc10281ff06ee153432686610faa0d2c11788fb0b5623ac19943778c9a19843e787931e6e08147ad83670f561dac3e6834b09e2150c4a288a513e2045487c8f3108c227ac8aa9117079620244fc43538ea21c7a103c2cf0b4a15d434f90490f2d07fe00e81ff1892193433087d70f1a1f3c3d587931eb60c9c448903709e2193447c895912da074497a84eb190210fc2be82cf21f907fe32686610f9e1eac3c9831313fe251c2788f5b1e6e0cac1b3820511fa150c4f4864d0cc21f3c3c98f5b128e0b5c27887c506a63cdc1028043040e20e441a87d70f1a1f5435a89fd03fe14942b6839b18fa159c1c68a050e921d341bb853b200a4bd4353878324ae067423484d083ff28040ff854d14090d9619383648a0314042f7491989be300a199c33312a523e68b884f111d231ca0c9c573032523ae2d7850e91d308141b3854291bf023406148ab8dde188a444c571223d20ee193832911bd20ce193893c8a9b169416785750a99206e2ba8566903313cc2de92208e0f2214383849e8d73193435c4817866e30a229fc6390a7d1fbe2b68c3a8cfb036433e4757818e49b20a6c41b0299076606b81d88e8b033c3ab43b38aca0eca354c69f1859182632b8c088bd700a440d45e3806e1aa22c5c2930b15174606a9354804b0674012414d833a05322dac59f25b907660ce81d88acf0b3c2d28f370f2e08142d68267078618722a1c541234a38f229ec329206223a2280c32f13390d964ce893b13320d944a644cf92ca2514499836512d1128e2b3912488db1bc44fc44559226285a092c4bd02490dde32686610faa1ad43e787ab22e213c42d89147185e4a121adc33d0676030a092c655073611ac092430d867a476c37442638ada4bac1e4401d803a01cc2aa821524124a5408289730c7e2aec189913e83270854904810512e616a42a682c7046a44fa00ec01d00e6064c13191a91281098e0c980730aba098a183c3670945064e00e8193060e4b54193830c860f064c00e855d0ab6288c96a41938326193400e807306b619943e787d70ed61ddc3c68c97060e0e6c32d8376860f19344a98a05060e22ba1bbc327131e22744ba8cdb098218644c18f3108c63f54086836706da128c4b2435b8aba39842ae8c4319161f3464787cf0ed6064c32680730736196c1ba894d144a27fc896835b141a28ac74184c122690dd63eb878d064e07444b792f509ce257c26085ab01321864864846312f90d962d89248861b289c2ac8a2e83270c342ad822f020a064a186c01d20c6007484f412589aa491c0924017802e1d141ba42f18b622aa20c9c01d032508be860832b21b508ae656889c832710cc3b940ff886217aa031c293249d00762aa801d00c603fc22b8109059e4b147a5861d1ce61a7c6d840ff80c6007422b8f9f06ee01cc18681090aaa)) (q (ReplayFast.packedGroup 6 0x74444b451b8a36147402987bc93732a448bf48ab8b662ab2314d1d90c51228e7cf810906ce0f2c66a414f9246053c854448189023802444c2db059e169468f884b1d2e09dc04683370a0a228a057c2db1096260474b83350a0a222416680ae8a0b14140aa80bb181a024c2a345518aea1542357c3550d5d0fae7b783ea8fb715d445542a38fb60a8a138c9ad0aae268a0a1c271028526de16d884a936b348415149a594760c9c4d6498d94d20db4543498185b60ce4425497b8c4e056a443c375005916762ce8e8f07be221a4b6c613081d1a5621e861c828309d40a0402384e6008a2a6c5b10a99166634f85c70b32125434a81bd1521253e7638130928f35a46ac4095897e0254832493f82aa0c8a443c8870b2124060308089013212fc480808900c202642a349018426479c8da82771a3e0f743fc886891fb351c4d448f986da3d5423e4141897a055c0a048ed88d6332a047c459011d238686c91e5203d21ee102832d0f7e1442219cd4b1fbe0632044c08910f610ca3e5c2770c0e1f2c48a487b80c204bc0448559045d1f2e1ee887a8113018447e8089253614043e5822e90f70b8c60645018b3a09dc2a3809701220f74412886912260d6c2ee820787b21652044c8fd00c2022428082068c0f09dc6a7854707ba025c4128869018223e2280d0b70c9a198c3ea86b520ae09dc1ee838d0b8217f419682bb109624fc190438d8b5a16cc605822e811323f403080890d3e09dc4768e15067a0cec1ec838c899309dc1ee920d10960c84303893e811321ec030812f2222198c3e787d70f1a022485b91110cc61f34647832700c2132448084c51f4614047d840898eee1dac82f80610112252c4a38949129e2382480c32b120121ee47e808b00c109c61ef84bb0b3a11ac7b38dbb1d1e06dc43d840f0122030c248827090f7167430582711521172e13b84548b87171c43d43d589820f520a1c5ab09760f7c05c86350c6612c472a85c3036e172c2488a910285255e2d68c0a92433e8c4908f4e81170f7c09581f10c7a022a478c8f1130625d44c7894f9e623c9c0b28eaa922b09dc60585db08a9241675d8cbf0f2123f647d88fd064e23f403080898652022247ec8fd065624142ac855d003a254c486c12f129d241647e832b00c2241439b820512ae34e494d894e920b1cdc1028d3d0f9e1e4c28b836d206d23f647e8737040a01844868d392536241247ec6490e6e081447e801d1a7a32743e784f10262128c48a48fd8e6e081469c88fd0aba415c097890491fb1cdc1028d3d0f9e1e4c28b836d11f924f634f85988e6f1cdc1078c53041e315439bc8fb0e6e01cc11b90368b331664791447b86da11ea498c6591a7d24be27f8bb8924b13fc3f7473791f601842cf8d4f04ee0aec81b836d1ec608bc95092a5025e42dc2d690570c923bf21eec50507b906262ac92c28253035c39b408b811604a40c4457b832e15ea47cc0df178523b613b928319a122b62d6853a866712f419944a38f26128a444c59f04ee39b448985d90cc1140619685ad241913762d88d6089470db4280447586da145a107c8ad041e197427b84a30aca08c41d1854e84931374463420f849216a4456820f216a0554422420f92e6092423a88ad1c1e0b6c4768367041e009c0aa85b506460cb41348573252613b447c810d198911d612488ad08ea414431f856f0b52175439d918f11c911d6124916503a617ac8f088ad1112074c2b785a90b6a0cdc19a84750dde0b3c30e8d33087640ba490c5ad24390fee2d68344849322b447683fb0492429411786670f9e1f343d58c8f124242c4134888520ad0fee12483fa9243429485b8771045d246e3358844921716cc49743b384620eca2dac38106f220da247c48f12e9092612485b5009a151a483c1b7018520ee34d883a91ff309c18f48f98cce1f3c3b587ab08fa206c2bf8c95150113f63228f5d09f613f2476c5551ff60072475c08d210523a6228841283df33b468781ee916b306c79b40b784ee22d405b45df93ee28dc1e68a148a1307ec28445dd8bbe177406148e58b4a11d2204c5a501660b24157851f0512102430f48e394da0db452848db897e339a467c46b20fd23261da8108871b168c34f85c715220e32462cf6f082122fe3d7919c917b0db464c48b58c7226021f2c5930b2a14141f248b19d2e05fc2a348ad9cd60182453ca910819228e2488592910f10f448e454d8bf610fc2a6487b8aea4bc243cc4ff2245071e0e3887903a2248243cc8b1038e242a41dc2d10c3920d62d68f5690630cbc55941cd839a221a060c0c11cf1206e40d909514fd143e2ab850e904f02cc05a85ec90372a148348a808a6f14dc133481994e62a0a0e3c1c9038e287a404c55711b5073646481cd11611e6e31d8641037a304a1eec3dd1c310bc62d782f08f070ef41dd826487c30f8471f453f8a7e1c1a397c4311e3d1c7e31d86411a811c562ce86608e170f746ff4707a11630cc01645378a6e0972370c41707e60f42359c2011ac6031c60246738ce614a42958c7e8ce7318c2938c6c8cc3002c2c946298c3232ac0058505196d186605d85928c0322f446788c522a622d22f7c0b3017a077a002c033006200120edc0cf03b515f62d786b28ad303ac22f45678f36198a2a6c7930f563d6c8a1919c88f3196423c453d93da0db44fe452f897a) (ReplayFast.packedGroup 6 0x1b44618803118ca040404283ef07ee04dc6308309251207ec5e4400f8006318c634800f18ca036c5e880e718ce31a41d3834d18c10e9e20d8037233d0d36632807d01ba311406f8c5d00ba039c633834d18b60a4409485f9077631aa1a6cc6501b6039c633834d15510e965e8934718b10d361aa80e718ce106c7ca400f81ba31140ce80df18ba01740738c670836031400786bd0d8e1b043a38767157e0e94225867d18b60d341f78d1b18d9003e06e8c45033a037c62e805d01ce319c20d80c516ae003c225844f1b5e19f41f785f118d631b42458c5b157e0e9c69283a48917346c72885331edd0e9e1a783bb18c10e960738c6708360e22007c0dd188a01740738c6708361d943b08d25074a00940078388874b037c62e80db17a2039c63380b516ae0a5414b829118be31b462d858d074a0f9c1a68f6f07161a44292869a874b036c5e880e70b36319a001c0e718ce31a420d8003074a31941af83a717f6036c06f8bd118ba0a5c148848b18da316c3b28d1b0d82166e20188ce874f31a400183a518ca039c633841b074e1b3436986c10ece122c62e80e901ca2f2a1d3cc6900060e94632835f074e2f4407280e318ba311414b829118da316c68d858d07de295401d8fc50976316460e927f03ee166a1d3c3a518ca039c633841b17c2317407483a697c3122c3b284818d8226a21d3c0e718ce106c06283a70d8e1d9c240453582ce30d21d3c0670a690e960738c6708360e943b287630d821d541d38c5d01be03a40728bfb17972f4429ac5351c250e9e0738c67052a0a4462f8c5b17962fec5f08c6113520e9c5e84be1879e126c5edc31918692f2e62d80e718ce036c554cbd1268e295e1408c58919f0be463043a581ce319c062844b07e60fc45fd8c6101be2aa462e400381ce319c634841b04062fec06d80df01ba2f4462e80031b5e122c6358c65074a1f8c630400397a231140738c67018a000c29ac4891175122e0738c67018a112c1f7848a8007015c3b287610d820094001806a8917295c0738c67018a2d5c227867d1b5e17c46368c6b0a6a3d9446788268407039c6338c690836031403b8203186201640d387530915080e0738c6718d2106c06280b50166080c62280e3260e2f4462e803100da3de436383f70ece3184554cdaf074a31aa368cbd10062039c633841b2565080e03b80e718ce31a420d86d104060092368c0e718ce0314245c7610903112c211c3f707463182101c05700ea2f42096cc1d08463192073c0e101ce2fec5e88203025a384a211c16302ce30d407d8fce825b03ac6228bd70752318c36187030d7a1b8c101842318da039c5e8805701d631140708bfb01da31740628481083e273463284851862110c0968c3501e23f8480d869302c6075462f44818d7a1d1c36080cb18b60e24703922f069a318463283fd1a35080e0738bd100ae03845fd803100ee03ac62280ed18ba02c45ab88bb027e2f1c60e80f90912121463189cd18d2067424586bd0d821d1c2e880cb1c0e0e2462f8c5b18c20d34240820300a200b2211c0e717a203845fd803101d603143688c69084601ac3abc4851175108e1d48c63084e1b4463480ed18ba0a5c0738bd100ae03845fd807701d6311406286bd08461d4c0cb8c348da32f2c63080ed18ba039c5e8805701c22fec0758c450852067436886c11c9511665e88e13117612245548c6288471afc36586bd179631840768c5d052e039c5e8805701c22fec018807701d6311406284230ea60664618808507ea319491681630ead108e213842318c6319422c8f6c979703ac6228bcb17af06740cc8c6917a712146184bcb8742318c21380ed18ba0a5c0738bd100ae03845fd803100ee03ac62280c501621b443608d0b1a1222ec5e38c1d026647925e3cc4517a222ec09f8cfd18392c2e5858674829f13c404c8eb1087e053a5e2ca911f912f0e102916497830a943fa810886bb056413b835c977b08541074bb980e63ec22a5c54b0a9e10ec81041418b3e0a346f08093028127764ee8bb907fa25ca5dcc37d1c791c2e707870a8a3f476428f435d86ba40324d1c3cb02561414536437b86f6268a574c26f05112af62d58451012a08224f3c4510211266e2f282b519121982329c6530c9e279a296c4ad248509c6138899a8227192c08990ea80df01cc1894007884e14b40378f7b002a001c95e8390956732cc30645bd8b7a0f42556c5f308992aa6703838f18f614b46304a5d94ba299484d8a68953b3a4c52b8e64922743b403048698b5a272a385c4f920ba191404582771cda04ac3858869104a4b5c74b8913122a323449749058b7624122e5c9810b952a6e19689b6952700748234a89803a451a543c27719a50016002806a950720bc09b4a7f80ba01f420f8d2694e70a4c7de43738aae0dca4dac9b5213529b674b863f025528ae31b83228a1f16bc28745cb8c8a022c27c8cf904ee41741ee8869104a0adc74b89130b9632348cb4a2587ee32bc1e949218f9e1f343bb8c8f1241032e0658abe8fc7105c1f887e2944703646744a1b8dc61d1c212904b1f95285e5de831e942b015c02e8bd2864b0c9408d82dd1879284e0d28d628bdb10c42f642df85be333a4e6cc63084a31a24e5c073192926f63fb828c923b10c448e49ab935639ac66683791ad926ee27c8660881f2a4420747bd929a))) (q (q (ReplayFast.packedGroup 6 0x318201cc0e718ce04b4634800f188a138c20d80c5007205c41848c61016a45ec04140b5814e039c63380b507de0fcc7ba8c6481cb03d40a4400f801e1b3405880b3016a1fdc5fd80e317a200c405380e718ce031471b8d35010a318463283ef1ee9003e0728c1d016202cc05a87f717f6038c5e8812d18d234943608e13027630c42448c63001e48bc0a640e5814e04b4634862b186a068c00180b1016602d43fb8bfb00ee038c5e8803101d231740738c67025a31a420d86b3052a0a4462f831518b5029e24c80a701ca30d409b8bfb02ce05ac6228c1d01c603a407e804f04b903f60018499014e039461a813717f605ac60e80fd024504de001849901ca30d4053816301ba31140b28c1d01fa4bfa072c0e718ce04b4634841b000602c418b8c5f06360b6c0d48c5b01ca2fec06d80df01ba2f4462e8c4517de138c1a38703178e076a072c003014e058c18d8c5b00f60c5c62f891f025a31a40d480e517a2038c6228171183a011c65440e581ce319c0968c69083600c410040a781ce319c0968c69018a04dc5fd807701ca311407180e917a2317402b8031014e003c6318203091230c42409269186a122c0408c5f188e1b22240c4810ded122e18b8002840704b40078c6318d2069c081c4891861029e0728c4501c604dc5fd812d18d2040c05382030da2318c0a6c14d18c9040e0738c67025a31a420d813717f6039462280e317a2132c240878081cb04dc5fd80e718ce04b4634841b0006031405884e3033a039462f810318620c2463084cb0f021b9c903848a86130fdc8bd861481cb04b4634819d01ce319c27181c1026e2fec06284cd03ae07641a38c5d01ca2f4445d84890612318a266c12d18d206740738c6709c601dc20d80c50dfe1c143bf8767099a1f7c22586770cf217c41f98c6d23f231942c6891f04061d4c02e8c62826f039c633812d18d2106c00180b101be037462e8c4509c6067422c810318be0d1c0ec86ff0efe132a081c103060a04da22cc0e718ce04b463480dd188a138c06d80c5186222ec3a587010d8211622cdc3b118c514d61de8bd08a671cd461a41e987ee07a2096c533025a0efe2418c62825b0efc63080db17f600f40738c6707ee2f9c3a487550d9604b2299c3bf18c2039c6338bd109061fc463143bf81ce319c1df84190746318a22ccd5b17a10efe00180e718ce0efc241848518c630c422c83bd17a235c465c8443062e30d222cc00308b2038c2998c4488b3000c5e8813b0915048e0b18122877f317c05a80b308b231144078c5d052a0efc5fd80e317a200c403b80c5090a284c618445998be000c062819b08b22f440728c5d052a120c2428c63186206ec299c1390917307407e91e488b3039c1a68c66877f039c63380db01ba2f44622834d89060d3463143a5882e3192096c0db17f6038c6228fc5183a03140588083025a058c0b3849903f71a3c61a400381ce319c06281fb18c60e945fd800301ca31741df8c6107ee0f1c63585f90f82113e3b284239a4a2f9a1dfc3bd00070e945fd8bd103d2000c1d28bfb01ce319c1fb8c61016a02cc0fd8c63077e31144078782877f2f44073834d18cd0e9e61a926718c904b606280b11f8a020c5f6812c874b039c633800303f6318c06d8bd101ba31141a6c4850e8a30c20fdc4830005032e20e8aac8007039c63380b5016202cc634841b0006138c62280e30fee03a45e88bfb18ba003c63180cb075e039c63380c518d626a42fc8ee08197000c0078c63016202cc05a80e718ce31a42718c450fee108c5fd400f816202cc05a80e718ce31a42718c450fee2fec0718bd1006203a462e800f18ca07ec22280cb18da09b614b924e83f702c405980b501ce319c2718c450fee2fec0718bd103d323f43da400f81ce319c2718c45016202cc05a87f717f6038c5e88d350d9a3494917400398d2000c631800f17f607ec62280e3029a1b44632414d81c62f44018814d01ce319c20d8f79019703a462e80e317a201dc02e80e718ce106c06280b501622d5c1f783f7074e3d946308c5b06b23dd414883e70aee032c38d892b0e3a1b0436b8f71074a068c6188053186a040454140cb852201741368ecb03d231645e484810196068c0d38c35020230c20fdc07700ba039c633841b018a06741a68129004a349c3b081fb08962f441fb80e518c231742fc83bf18d50d360a680e718ce106c1848bd101ca317414a829118be316c1a687630eaa1b2c2278c6506aa0fcc36c8bda889f039c63380c5074e0c6429a8086874f0fbc1fb8d1b06b231821a6c0e718ce03145ab844b089e36bc1f783f30be231ac2458c648613031401881fb0d9a05d60ba808083f7019c0e080e718ce34943608e13117604fc60e80f917ce4794630414d80ba039c633841b018a31b40fd8c5d01d231140a68c6506aa0fcc22581070eca1d8c1a687550b79053663681fb18ba03940748c4500ba039c6338309074e1f7c3b28761069a1dfc2df814c874f07ec62e80e9188a06740738c670836031405a85b70b722894630834d0eca1e0422584cd07de12647ba434d9a4a34c2184cc45033a31b403b80e718ce106c0628129004a349c2f986bd1a4a31ac1dd845883f701dc02e80e718ce106c06280b501622d5c14b85f70cfa04a43b287630ec2311436086cb0ea602ac68c80e3074a069c62f8c3517a2) (ReplayFast.packedGroup 6 0xf0c5e880cf008e30740198c35007201ac3608047183a1bdc6e4414d80720aac15b8c5d18be052e06a81d48293126c0a54139a56a35a43f1411d836a317a081c3ef08060e9422540c9818e00e470980c90d8631a438183f880cf1bcc77140478072011c0818c61023a047c0b1806707de10045fd803d0247048c09bc3c317a1048e70980c71c35019e023811d0856000c22f806717f6047c0b1803907861f245e840678be2047c023811d0856040c6308b571bea060c0bf840b188a184433a8613186a065c635860b18ba01e463680d5052e12e42c78066823b31940818c61008e00e41e183a917a2318c20f8cfa82070ed402340f7887a030a064c0d7007200c470986bf0d861b2c38180831dda03241f783a680bf035c01c894680a32f4401c8dd0808f319c01c805100be318407b8bd10762011c6318cef024603e461a8c3101fb34345f340f7823e00e402f8c61256a1b0c3818c4501ae058c70e8bfb02fe30d40cb81d709c60d34634405f988a017c09b8c3080bf0e8c63183bd0e8a2f42028cc670072000c07b8c6100a20ef41d18bd118c603f4653811d03ce31a40788c3100be3f2a07ecc6717a2034c631803902c6060c0bc8bfb186a00c470986bd0d7e1bcc36580831dda0fbc63291e5026e03c4618819f1436052c9328c6881ef03dc5e883b1078e318c635834f0832047c0b1818317f600f41fb8615025a033436683d30e860dca07bc1e10072058c0c18e1d17f503361a787491a4a1d043b28fe318b2093462e80d90bf21f02053c0a711a2234a053c5591011019e63183ad17a100e607b8bfb019a2f440538c6700ce311400180fd194e0ea41da8c63139a00e463040fd82c6019c62280a718ce03dc5fd80cd17a200c40638b5701fa06141da8c611f520f041d489a918d6099463186bd0d7e0d3c3a386cb1d92020c63683ef0e5d03f60338c45019a2f4460e813b1862029c5ea8c6681ef029c6338067188a03dc0c18c1d019a2f4409d8bd5186103de0338c450006077c0668bd100ce31140d68c31027638cc60e40cd81fa029e053806703c23112053c0a700ce31140018183183a03345e8813b1c6a30c2066c0cd18c6029c0338c4501ee30c41de8c6102f630d40b18be723fa1d2207bc06724ba3112073cc63245e0e3c63285e70ce503361d880a700ce31140668c1d1ad6029c0338c45019a30740c18bd10746318401b80d300ae000c6188ca7075e31a4635841b034e07740d581af186a317c03c80e718ba0a548c540e784fa036e48f9370819b2f4409d8102814f029c63083bb17f6019c6228149035630d40a6813918622f4409d8c1d01ee06bc62f80e701b60164066811f02c6340c8508c5a829b029c1de8c608293039c03388cb188904e60738067203a311209bc0f923c904b60668d450105039e053878318c1029e5fd80a703d22f42053c3c718d6029c5fd824d18b20fdc07387431fc60d3c2cd40e787ee00f406686cd0109036e20e841b18da212463440a798d62fec1fb8367019a019c622800318ba17e40538c350356036c22687630d96364c30a40db887e019c622841d0832105c20d8c6d18c63194634835f0a5a4c9c3e385870825029e2fc83f7019a019c6228003014e088c6a4844d18ca31b420a841b014a31a462f82a50bde0ac40b186cf18b5029e1fb803d019a1d8c365808480cf019c5e880a7186204e460e83b1077a011c1e18c6318c2319c1a78419078e035c6358123186a03dc0738bfb02ce0fdc184861501b615ec09684e30da6336462e87670445039e0538c31027230740338bd1008e0ef463083c318ce0ec4631834f024630d407b8079078e10640cc8059002e039c096c0a7186204e460e806717a2011c1de8c610786319c1d88c63069e035c0918c3501ee0f1c63584190332093462c8fe30e7e1d0c3798765089607240a4401798d6039c126827d002e316462d836d06de07b435140e781ce31aa00bc24d04fa316462d80430a1a07b400b412381f6048206dc3f706e1029e0338bd1014e0f1c63540a7814e019c5e880db01fb0f0c63340db81ae06cc24483bd090a318c6308c69139a2f9c2718d250eca36bc3ef844b18ba17cc1f88c6d0daa3192053c06717a230d40538c1d077a31841e183b118ce036c63140e798ba097c2fc8a2305220a0462d40db97ce1d2437a8dc8814f019c5e8808781f233ba033c1c100ce22ec244806703821d5c4e68c63027e307445d80f9019e479463080371c9e381a01cc34f25da0e22007c29504fa3172001c0b1000618ec0078c4500722fec06d8bd1010e058c053813f178e30740248324814f00e45fd80db17a2037c62e812d18d2003c62280e718ce031405a80a718b502d602b819d08362afc3608d5a814f00e45fd80db17a2015c06f8c5d025a31a40078c45033a039c63384e30836000c31f863b0c8203145ab8d67062a30d462f8079068e33fa043c03917f6037c62e80db17a204b4634800f188a06740738c670836031404387010e061b045f78c5b014e355c52b40a7800600e45fd80db001e02c416d8bc6810f00e45fd845901be317406d812d18d2003c622819d01ce319c2718003018a02c40ec81d7068e317c1828bc6807304b4634800f188a039c63384e30836031405a844b0ec61b2c0438039183a003c62280a70162058c0b381fa816b039c63383f7016a)) (q (ReplayFast.packedGroup 6 0x16ac0a7411b8736196c24b8fd90e3e18f4383410389a63a0a07ec5d91815035e4ee8bbc817302e406b8bbc81b713e4095821104324b7c1f1802c81af02e44ee9056819b133c09840b9931e036c4cc89a121d61f5c3c687cf0eee1dac4ba91a7046e259406680fd135e1a8406b8367091e11ac2ce86330171035e4ba80d711da23c207ec975234e08dc4b289a121d61f3c3bb876b0f86123c1b380d720ad036e4a980db0aaa00740398879128216b42eb9249135d036e0668975133208dc4b289251201035e03380991ea6260a066c9751332199c3e787ab0f2608dc4b2813109e23cdc7ad820506ce150c82b40cb88c62482064c131003a31ca05ec5ad1169012602480fb02fe046a056c2cf0d3e40b204fc32d065e027a052c89f192a46ac196809f936e222a04ec5d5242a168c1a088a680d70cb4761406788c60c1a02fc64b0ace14c2028d2d504e100e60498288802f0cfc4fe400f8dde0b44756400d897a0d72002c64b0ca5000e0238c1d002e2f44019800f001a31140028c6500fa00e400183a9075e0e8c6338c6b18c2034c95a813907e20d447cb86bd0d8e143439e876718b20f3c11180cb18ba31b413d8483087602946348c5f098e036a00bc3b1001f003c1e18bd1008e3074019800518ca318c01c92ca801f00346228c67001e0144069801680a300146328c63245e1d44363800d188a003c0238c1d00723b5c00bd25d17a1003e0078c31000a31946318017245d011621e86932399005e0238c1d01e600146328355083e00e400187490e9a1d5465c83d11f96110c95b8c69186a317c3f983191e8d003e0238c1d186200146328c63083e00e40078c67002e31841e18bd10082381c3a6875119721b1c04e91d0802f30c400783b518cd003e1f7800518ca003462283f307e22fec630804d09d2130c0b18c35001e034c29a400f808e307401c83bd17a200cc03580670d790036006804518ce138c0028c650072005c631800f18c204e41d88bd0802f005c0078c60802f00146328355001a011463384e301ae10841f8844b0eca34940a2400f808a003c5fd800d18ce138c06b819d0072000c1de80510e021d9400b81d6808b00340ce800518ca011c60e8039076a3184020804507860ea45e88c63019e01ac3608a7e808b04dc04f8047183a0ed46308041000a31940068421007201ac35e83a918c6309450d8c310782011402f8c6b18ba028c339405f800a31940d9923b029901160018295052e317c6978c6c802f058c0818d12801b003463440138fba1744390400f808e30740b8814a801b120c631800518ca011c60e8485245e02f46184005808e30740028c45001e2fec0b8814b0752003c5fd8005188a011c60e8171029600346308041007204741f78122801f004c2008c67000a311400b8c6909c6106c0078c6301ae0fbc22583b100be2f4200bc3bf001f001462280130802319c06b8047183a017420c80c9186a01e40cb800f015a1be46e4400f808a005c001828f018606f462f800f123d03260228017002610046338419000a311406b8039000606dc061828f090a30c40cc81ba808b004c2008c67001a318420c8005188a035c1f78c6909c6113c2254017802610046338419000a311406b83ef008e307401c843507ae31a400b819d09c6075c225816302ca1d8461a8a1b1cde30c2009c01318ce0014622800d18c2011c60e8045090612146318c310832381c05eccbb240d01160028c450026319c06b8047183a00e4634819d09c605cc00bc0450dfd004e0028c4507520472002c047183a0034630804100062d5c0028bfb002e10ac20083a908be318c1e183c118d6004c05e80cd18da032498240cd880210ac3058605092248d487383e681932f4401c92bc8027005c21583a918c600346308047183a00e400182a510a636cc63489cd186a30c407a8012802f005c63340a989320fb200bc00d18c200e402286bd256a005c5e84045801a31843a386e317ce318c24180c918d1005e0028bfb001a31840238c1d007201141d883c718c631ac02e834f17ce106406683ef098630d403c80f501fa005c61881a3090a31a2002c047183a00141e1814b02c605ac1108c34800b01fc0068c6100722f440638005090631a40648cb90d86354a002cbd1001a31840238c1d0072318c00286bd0e8e1b8c70380a9139a47445e940139f961bb43a88e06801b00340098bfa829b011c60e81ad036614cc622414b82962f4401c87c882970ef46338c61007238745e8859b0c2a108c36640e788320fdc09640c9808e307401c848925a630c2006c3a318c6013420180031a260d640238c1d00720ef41da83bb17a2319c63583850066034c20c920900d6014400686bd0eca03c43a3814b01ce30c4242815680270d6401c800300ee0e8c1de83b50776318c5e88a1518ce31ac0698e130832014435e87650e8e0e241c780130ce6052c21b8c31090a31a40648c45029a36ca064c047183a05c427180c8829b029414780ab18bd052e01c8d71197210640238c1d00061d1422192b71f96311461a8c5f18d20a9429687f305520fbc6368d9f18b9047609b816718c6011c60e81850d7a1b0c3a38703023a058c0b88bfb244e25442568c61139a381a08ec42b0072000c1da8c6108be0f04635930518da183c5eb814d18ba2f340a5811c830b011c6848c1c82cf) (ReplayFast.packedGroup 6 0x15740c241899a7a1f3464783271266255c75c40559202018494d805500d60624193853c83133d8c81c405580c24a6c02a8061120208440c481dd046e15642ae8a2e83bb018428589c9140a077450084451a72359441f418980c22404108832700c227440c291a7088a08dc41f897105764be469c405580c2240410880890a164a6c529818912b227440c289610cc613bc69c87cf0faa081435a911704ee353c4ad82bb08c617f43e285ad05aa01542828322831324040c48327136506262858061253624041088a530112193433187cf0ed60c9c4f489f1222e27ac0c48f3084231aa405b42038bf645dc27241fb960e2bfc2fb8b0c839b137c12441c79a9a0a320d5d0ad01121dca015c02b0b3e141c13a81aa805b00b441292988357164c5f985968267230460740b3838e0732013c97301660ce4013838106f20b7432c8813026611bc18889d9045a2462013c1ab0672080c4d590b1004e196413c891b184502ce0d5837d0672080c4d586590c8a02cc611866b0ae621147a091bf0a32083c0fd41ab87020de416e86450736159427b81ab0e0d080e34f82d30c0507ee2da90ac83db2c0433a40f7836203da0f4c36722b1079e2ab89a483bf029c028811503bb20645378a74814f029c46b88cd03b715741bd41d9909e030c34b82a90c3d05e60bc811e83af0c9c03541d589f201544dd88270a3d04e60ac8138839304c400e8f36838b0b9c04f41c180e6198a0cfc19f0e1506ee29c87ce815b02b465241b58aee2a220d5c5030465065e0138374830b02e44d640e7807a039a0c0c2db01b61a92010c035004229ca08cc0731a7903060c08d1e813b13cc79a406b80d6262c060898f013a061408c409d8182263c035898b013a04144c4855d1321047689c87751d71019e3b5877700cd027608e809d12960d2c09bd0b1216a0b6c8c78155026d027604e89891202264208ec1971326252c060898f00d6262c1a589dd1312047409884ff122a09dc60586070256190431b863b05c60b841ee85db1792124c3c541979326252c060898f032e04c41a589dd023a26220cbc0c1129602bc1a54119820a2622060c06b131604bc098809d131213c4035898b0a46264c4a589910c92007469e8a9301921f3c10283670f261eac060895d0a864212060c48d002d02760358105131501ae03589910ab600742ac898f04ee18bc4c4406b8a4a252c04e899313220e0c3e68c8f00d624e475c90170b5a1304030859f04ee33e49068e6d1312030431e808912023a141f2406b832e263c2d28525013a26441c187cf0f56264c4a5806b02622a6c4e585ad05b609dc67c8e6d1d2e262431e86330c7234e4102828b06960554049811880d713cc2dd857f00d632520cbc525013a26441c187cd191e1f3c3d5899320b22a6c16d894e82a7258c34f85c7092a054c20482d10b3102764c8864b002e198c3e78793013a25743e98bbd131102764c8864b0cc61f3c3c98197131e169482989dd097e02644c482cf051a13bc48082050baa19642898f3706ce04c42e384950b3202741a083d905a1067e4ee85ca832f26440cb8989033e2f644ae419f87de2ef20cbc99121d634e43e787d5040a1e4c0cb895d0fa6005a0cbc5ab0a02143c098418592ba26443788016821716942aa810b116505ce1648ae882e3036c73541678b66156c8694165a12217f20afc3c104c90576039805102ba0dec08a80a682bb01cc53a414f9182022443f414d8bba1eda0a5d2c9013d02b600c8302813f227c04f8897014b2f645de409f814a027c45080ad02962272056c0ad013e1aa445040ad829a227404f88a1015a02da0a6c09f1142052e4c08901111e227c2ae82371121029644f801d0c8e2234098801d0f560d4c3c98f37040a3d6c1b384f10a860534447409f913e223404f814b111e029444c8f63029b0db444840a584ee227c09792a5113a16b42ae80a4829724040458bb91126131444a40efa3ae147204bc2db11fd012e33a8637063900662d184bb0296012c0ae8097059e03bc1468287012209bc00c8a910c3d03be02585a30976025c33a863522aa022c0ae814b01de09bc1408bc481df0b3c31b85a305120c7404887f30c3e114c313814c812f025c334804b0976053c0ae80ef0116026404880c31d4a053603090ac81df0b3c0a58453087a0ffa04bc04b097619a40a7809701de057c0ae85a304e609bc0168a910f3903be72a8641253211ca025c14b0b4612ec25683d7009605340778674829b18dc16791db063e0c8c401809108b60532077c2cf00960f6c2d18c0d051a495404b82730059012e02583df029612a41ed83d7095a12ec2d1802700360b8c56091db0646200c168826f0122116c14689b9205a19a434f8bf703c220bc32f813301de14642848251047643c2025c3df02960f6c1eb84ad079613042d184bb01323a8c615810d038206c4168839f1e9607e4025826904de20dc4128bc1152226e419687db0aea29ec1b385510d3e20ec2d6870709da059423e876f0ed21dac3d78c8f0f12161434084e71545059600b84e70f121e1c3d58c8f0b0a1a04540414b829612ec86584b10c6a11c40a78097110d053e25d815d0b463f244b68ae9152105362d18289051a45fc1398bc88297022c0b4414582b216c4375919d04d20f2c09cc1c5064504de139812384de2af208ec5b1097e)))) (q (q (q (ReplayFast.packedGroup 6 0x9e0138bd9004e02dc4c18a8f035a240205bc5c303820182013c027016e06cc0e0d0b104de0b6c19c869f0b4a485423c85d323b60b443ed40b7807e018405b8a8e804f009c03080b70367409c4c141a183122a840d98bbd0342277484c41b383122a840d09061034200fc2ae81ad064e27ac11b89fa835b42c41378273216a0b6c84c918f02aa2af20d0c985035a06cc15d80a512fa00fc0d681c1014a25f40d0897f21d63d8c3e787d50f561ad40e889810261074644290dd04d236fc4ad41a1835a02944be89490ada461416c809f026201ac0e886670f9e1f5c3c9878d1eb64bd41b3895b11b606820e0c0a512fa081469c897f0ada070416c8c9b0261070694d8060835b00742ae855b035a25f44bf8f430caa2a720d9c98503661934325893712fe0ecc21c897d0b5a3fd484e41b3930a2f7c2d681b300c204c424f843912fd06ce4c2883f208a25f40d9895b130224020d9c44500d506b600e855b0bae25fa0d0c32911cd062676a898682e305c4214841b190905c6641841d190d04ce0d68872823b0bf41894101820206cc113848916e504664608073029d03f61538c8908a903be217890681b701dc29584191f3902ce5508fd50ede1d744d287b3202902263108c0080fb047c0f080b3026501ee4888f2e80f3019c45187891cf501de0ee80770f9e01e40e0864b102a2494077407980f601e4044407b80ee1f3c64581dc80f30c9c400407781fa036c3bb80ef03ba01e403e807700f6397408e81710232219c0ea832b04ee24043ff807301323d2c5ff825717f905c603e80790eee3974077885b100e0cac00687fc823b01f403c87771cba047428580ef02e2216a08ec07d00f21ddc72e89dd023204744064119811603ba06dc11900fa01e43bb80fd1cba0fbc06d80ef03ba083c39b800d10cd036e1f78089064e1ddc077881101b6075208cc759046603f60448327101503be07781dd003a03f43418e6881fb2fe404440ef81de21b407e89dd214903f60ee80ef177a21b2077c1dd003a1a0c0d081dd00c2092440a80ef043239d45f4887081df02241248815023203f40c481dd00c2197400e807d00ee01ec32290e10ac60b6c07783eb18de0a0460340ef8b4213dc2b180ef1e0a438432281dd00c2197400e807d00f60b6c6d58719194a07dc637411983ba01840d08249102a01e403e824d10de21dc08c87cf0eee0b6c768846b10d63974431424d83ba0184124881500fa01ec138862503821f3c3bb8279049a16b42c0427980f201f400c88671cba217a138c07d00f6160a126c91303b9092603e807b0499068612481a0849b13cc2c1424983ba009c03041a18342205414787cf0f560774030807d00f621b444284f3067221bc4d3858483430a3c3e780890312077403090b503ba022403082db1da211843bb807900fa092426084ab094a0682124c1dd00c21eac3bb83450b5a09340ac8248849b39d4811424981120c9c0ea423380fa01dc75341d580f201f4119419f84ee067c0ea42339016397440640898112093210cc1dd00fa01ec81f81188113022410c885103ba01f403d82710f9e1f343d58c8f0492216474a884d136e0cb44e590590465092613887cf0eee022403c807d0fda092213ac0730ccd022640281dd00c202244238e0f06561fea044c1dd10521934030821910a201e403e80890aba198c3e78777001a092641e8e5d107108660ee827504322f0c423803f049222243fd4219909a0a3c3e787770f5639a410c884684eb077413a884d003a09e4423828f0f9e1ddc10cc1dd00c209243fd807900fa0b6c4ee8839041e397410c84fd10790a3e0ee801d0ccd09e679b8eaf1cd109d642082490ff6077413a8847007e0b6c498800d1096216441e832d098a2ee213ac2491c1e1fea138c1dd1916199c039882884bf42d425390ce82e305c442e424d8ff6092619588048467255c40a41dd83ba208a111c0b70d3e172497741dd864e21520ebce9704ee0b8c190833d02990686193880c83130c9c40840fd90a20c9c40e402b811a024c04c800d02a2055413b8d4f01fa00ac05d8628823b0cac3ff405583a23aaa01fc06100aa06240d081d7007e04bc0ee82231a7a1f341938c8f046e02e408e8934844701540c481a100c2075c01f812f0aba0c9c05c41dd864e26bc378897883af3d8c1b69193002e43ac3e68c8f00c202241938935064e0cbc66b800d12d500fe0d0818900aa00fc1b68a78807f0184044803f14fa276c35b800d152900fe419881522220c9c4b8849d19be49243e787cd0f261dac39888f908ee00fc316846708ca330c1798f7d03d61ab20d0c18900aa01840d08a09046e15642ae8a33025e28f20d0c18900c2068400b81d7140a157469e87d504ee1ad40ee88ad2549075e0d08061025e280469c8205120601820d0c649031201841b68f630de2337c3e790770f261dac47c82e7121a02e20c4c05512020184044818913f227b44f48cdf0197167c00689eb098a032c31f81be8313075c02a890103120684110c32712d10686044890100c2068452289c10ab20cbc7d884c5001a29020d0c90100c2022466f87cf0f9a1f5c3bb8c8f0f1a08844e2882b105a00344e184c51f463c9c26b8eab19ca42cc2df81a12445088666f87cd191e02244808061065e335c193800d12b50626030812f00aa240419389690312) (ReplayFast.packedGroup 6 0x1644150830305d603b40b2899f018e2bd203ec5e5156e2eca023c11d01be0b3c023831306f618dc07e80030a5214ac5c68b83087632aa023c11d01be18dc0a581e700fa011c09a81b5162a3a7412081af15ae04f459740478c8a0b3c0ef86690ce219bc0f690d9058e0b3406f837b118e0e5c5c1852b0a4e011c5c682f7048217b4084878483cf0b3c163811d01be0dec319866f047e06d4463839716ba002c13b85e4836b18c431b8135066e0c4208ec0df06f60b3c322811d00a2079c73b411d97160b3c06f86310c6e19a4856918f2202053416688c718462464304811d1fb1037e16780df0c66070433791d904ee1982076cbad05d603b20b2c1eb1c4637aa076cb8b049609547de8ae51a0e00d435e934281bf07041678645003a17945d9881b01be09ec5a880ed02ca0184175827517161f3c3c987d3047e09545b28ae505423ef438686cb0f6a09f457a4165869a16ec2d78ab081db00740e085e5176619140768165154903b600e8269038217945d9881b057619c4337806104ea1f3c3c987ab01da3d6c96c8e5f06ce06d41e5827d082103b609883271459037e16781c1003a17945d9881b057619145b580df01da04c45528ab9156a192469e883f0f9e10fc251832b14b2249c2a08c171f3d03b60e0864501da05961788aa681db070440d801d00c209d43e787d50f261ad496c81b503de03b40b2818483df00742bc806104ea1f3c3c98511040a3d6c1b387ab0a8506d652f81b514b503b6494832b0af9037e00e81c10ce21914334866f01be16ec27985af1562018413a87cf0f261eac7ad92d91d760d9c53382050a86047c47a8b0a81bf00745b581c10c8a04c41a6806104ea1f3c3c984a306560a7407680df03de3d9c17241ef94c216cc53140ed80c200741758b6b054e07bc5b240df818603b406f8af4853b0704098832b053a226c172429d921624b2076c29d0186368406280ed15ca373c5d680312032107409642e58c8a07041a6834b08c60b921a6c8ab15550b96098864b003a018427782750f9a1ac41728c9c86972a642d98a96867f053c0f6424b96a2092c5c5407b80f63c9a03cc4c500f10c262628308864b1eb418dc4630f45067e707819e8613118c79240bb811a024c4db82db0c4e3a5c2c4815501750c1e2d882138f5a1f9c75b41c183820c1c184831b0a16018413a87cf0f561e4c00e90a525b2084c47d431b838240da184c1c105e50c1e0e09045130206aa109d0a50ee63d6c2788339216209bc1b382690afe397c2d683cb068a1bec40b866d06ed07060e08061029b09dc2cf81d70516347c16682130299075e0468093029b075c0aa81510299088e0068222838326040e043059afe02e2101c2cf0b4a46b424341c18382035c13a87cf06721f5c3c687d50d6a1e4c0398657060a005c0a18c81064e080c098896f088a07247ad836b12b10c1603982750f9e1fb485a8147216209a419c87d70f1a1f5435a87ab0eee195c33b830500d606140988203088a009c0338f0912be13041fd9160860b1dac3c98327004e118c798806714620b9c4548f370c010c0e1898b8a85e702943b942e1864e061216ed06112f90b2631c863b10961a4473642a98d3210f434b42178ada447210acdab118901362b882170ae2003c02685a923b6041464f862f059e0854137828d05521a5441d42a9885e23944a842178c7e4a52026c1250c8a15c490485a905b6146c27d8c9f059e0854146804d042e221a117c2752335083e00c80ad02d23dbc32b88ee83ff1f3464787cf0f5608bc85b8ec72149064e27c92df17e9050e16c8a01020a05060a08a05028627a41078a0704ea1f5435a87cf0f5601cc16c8a0113fe40dc00b853b0b5a064c6058a09140642c43f6826903fe397a0c9c2d91402050450285ad0b620aa20a1c193028627fa0c9c20f140e09d43e7879300e640dc04c819306ce145c7ad82050a8e280a0c9c141140a083c50382750faa1ad43e7879300e60b645008f9f032610fc10285fb1e6e0b220eac0d90836075216cca0705b202944ff42d9841e0bac0a08a0509de155c50382751a721f5435a82d900be42742fd80d914e60a4c65e42d985b228240a08a05041e16bc4c08a0285b30504502820f140e0b4e2d9855709de0bac13a805f2166059c69c89cb0faa29cc3cf86b50e1e3eec85f841901b208ca164c5ad0553302c501414182820704107c2ab02870294503414182820814164821513fd050600b8a0905a613144fd84c1140e05040a189ff06ca083a0a1c2a91412280c5038a01007e43ac3e787cd0f56323c3b8414182861cdc0a084bd11360f8416842d3940e0aa450487e10d760cb42d6920d19450b2650382a91a722802154c2a905920ce439942c9855223dc155c9ff007e281a154c2a9025e280a154c5771412169408289ff140e192400e80610cc61f541678c4b0f2d01de1138fd2802701dc00942a580ee288a148c0770b1d009603b8024844b01dc11240ab80ee02aa147c07722d9080603b8200825301dc094427980ee3402138c0771ac5093603b8882849301dc78e423380ee3c52113c0770d4d086603b86de83ef01dc36b41dd80ee1d4a0eac0770db9074e03b8ce883a301dc67541ad976e052a0d0d2a306f502c633b8027831206840138aa0801f16842b782cb0e761a7c0e9800f0162208205bc03100c5)) (q (ReplayFast.packedGroup 6 0x169c180841715b22b2c14a81a503a5002600481e70ada011c00380d3001214943378bad01fe2ecc2a28ba507922e2c11c80e081ff03fc5a88239171503fe01a85f704d903861468b51257600d47248bab1b2e35e2069c009008e15b45bd400981a6011c004823916d9034e069804700122b540038b770a4a2d049a386c504621e9407f40d3808e002456a800716ee034c2aa85250cde17cc5be854516e60f240708239168200d472981db16e903860238b6d0013149400380e1001217d42fc8baf0a8a2e1c003855517420f2402392cf0cde08e407680351ca62ea40edd2bb051900260708525000e08c411a829703b608e407f8047259e14943d087a70e8e1b1c0368deb001203b45a9838b0a8a2d220edc235052e1494070800704622e1c0ed8b8d0f421e9c2a287470d8e2e0c9a18009071508d607080070462011c96781db0f1e1c9416041db8a4a03fe2b0803f0abd03b65a68239170d0386118800715c217e40c280d90a4a086c32280e10382279401f855f13ae1e3c33287250f9a1cc419382ef052a0b0a070c00715c217e402386450cde158455787a10e8e2b5c11c823f07460a3456e92bb24c62b7a050c6330cde0704039801d133634aa01dc55703b5001e00380470cde0284076803b08620ad4146828701c208d413b80fe84831434594423f95a2143456d42358c6219a41ad8698807703b41d480a10076155400380470c6618c433786350a92099c1438c8906023a7a076c3a9014200ec2aa8007008e19bc0768267046a0ab414342358aaa18c43198549008e19bc11a82fb072908d62aa86310c661524023866f051a0a1c0708c8901de3dfa076c0a1056a03b2050c03b0aaa001c05040ed800e00ec076842f0cd208d494791f70bda011c01d8555000e099c4928312846b011c003866f0186038414640ed8c8a06f415b87f31586114424280e10c1a046439b811f15ee03b40a5403b800e011c01d83a9076a0f040da8b9f15ca2dec5d28e490d7a1d1c7f88e070a4a10942138bb11bf22eca01dc03b07822b920f3cae5018b091c56b403b8076149402386330c6203141d483b50782153c5d2816f173e2dec15a834f01a237ac35e86c50e8e1ca41c8842517621fd40f38b38818b001c1e08b50807719a4318803b0d32001c023866f051a267c06286690c6200ec34c85e5000e0f040238ae516f62d445cb8bb11766034401a8295035210a413841f595b62b745688d5515a507be0238b7116e62d046aa8b54818f011c06880c715dd02860238260807710bc0038047014206d41e08b9f15ca2dec5a880d103de03ac22f83ef00da1afc365803b15ea267c5d583a90bc62e920f7c04707822dec572800701a202840da8b3900da1b1439481e7808e2dec68b8b96836b059456d804315a102861d083b7000e011c5728b7b16a22e5c5d280d1006a02843fa8d1500da0fbc20386bf15ea1b2c01d40a195ca00d40238b7b052a19c432286690cde2ce40cd81b5083e2eac95d835907fa2bd431080a1161506d6572804716f603441384007876a001a0a7cb5d26050316319866f123a1642003c0070aaa03143198631075244dc0628007075206d411c81e700e60dec0ba8ee9023e03e40a741e7862603120dac5550c8a079c0ef4175960a14ac57e414f80e6155433886330c6218dc11c8ee90a9e0c4407d88eb06f62d742188def056e0d0406140078752001a099c3270285001e06280470ce219a43378175036a2dec5cf8ba5006e0d3c0f78b0b000e2c6c11c81330d7e3922099c04716f603445d286710c8a18cc318854f16ca4cac5d9813316d637b47e382eb01e237048ea9151029d04ce21889170266070459c813f029507be0238b7b01a208e408f8b651dd2058c72480f10d7e3f1c3658b6b01020a0457a4007974a079c003823916c9001e09d804716f6034476b86bd14362ec437180f3000e38e45d98df9172d079e3198631226d06d612980c482eb03141298ae4818b03141da8b8082bf0a4c67b8e48818b03140238b6d15ae2e340af8b8b1c961af43a3930507522e0a0afcad7018a08f400183ab008e2db40688b8d26562e0a062c04702be0ea421886330cde0ad40628281133e165c0f385e8818b0ad40fa823d075206d402386370cd219bc14489971ca20c345e680c510ae011c5b68ad715e22cbc72580370d7e1b2c0ba41b5836a08d40f3c525008e2db456b8b83170a00dc3ec41b586ce19c433784110c8a08c45c58af1170a0fd45294165806e00d45a34135804a1af208ec63723b62e2207ec751043103b6564813d15f1012e33886450cd219bc08f833e808f0b3c07680470cd2012c07e81b9037a0e6c7ec40fd858e231c38883428097012c023863304ae08fc88e404b858e0b34023866901fa011c07682c7026a2dfc33886330c6218dc334866f0c6a047448a831f009609ec5a18165036a4a5c1218b8b0a1a2e0485e8bdd23aa27620dac6330c62090412c854a82cb19144188a28823b18dc08e41358c6e4abc08ec84b00c103f648c86e881db2fc402340df8bca2adc5c64047808e093c12c825716862b5c01a807d87820eec1d78b83170e33245c0404781be0b3c319866f023a011c5c5824b04aa2b9401a807d23b203b465585ed087610dc5d68ba50d5e2eaa076c633023a0b3c33780df008e01f41258b8b04aa2b9411f8b651766) (ReplayFast.packedGroup 6 0x2bc203bc6710cd219bc0f6848500ed00c620d803080ef000c3188637162a0c3c079813b1c72052c5bf81c1035e3752012c0630d8a1ca4003800900160004008804704ca15b40018293259e015c01282be80c7001c0048001008e2e1c17c8783170100c602b86710cd219bc68c8b2502f207b4019807c804b0af436287290d7a2e1c59785f7004a345c5c68b891bf22dfa008c0470012004412e8265040a15b40c28327030a28ec0a188af145e04543258d508023002c00380090002004401881850c8a0c4c175802105c228ec0a18a27115e01cc13a8115037500c602392cf165600bc03686c50e521f745ac831305fa2c4409e822a805f19140178033006e00c457e8b5b15da048408f8049185636da02fcaed1c662bf2008c185008e001c00092cf001600240088261002601b4362803d8e5203fa009c3bb02c9004600882530012004c5b28007008e0004967831300e64a9c57e811f02c6060c5768035806235ea009c011008e001c00092cf00160a4c16087250d821c3c778858a802300040058009000619c4334866f002207b401980628023047c0c180b715e1000601a8ac90022000456d800b00122b4c149805b000e2b8406c90d9023e058c01e8ae300262b9c20e805f07de0fc41fb8adf158e490c296914d0306126456680f101f22eec682401380ee001c570800915a6016c005829300022b6c00880351592047c01e8ae302c62b5c319863115ba098c20c80e71bf22b1c56c818300262b3a03bc00715c20024569805b00160a4c0008adb002200d4564811f007a120c571405f8022002c0048ad30526001c9198ae0807b058c20d8129159e060c56383f7007a04b201ac011030a002c0048ad30526016c0038ae101b24a9c0e0805f006a106c03b8c930352074a03bcad70002002432286330c6216b46e68076806b00440c292a70382017c56b80010012191401a86bb00ef077c57283af04a607d202fc8dd022a2a1201ac011254e0024023856d15ca01bc1324011800e2b840008adb00222b7c1f88351082e19bc338840d001617e4572856d0bee2b9c0048ad30526016c06c804715ae094c0da8ad100a22b2401a8acf020e2b8c6fc8ad9261e066c0e8405183d6016c32282e712b2257c04f92d112c2043c0e0807704f225a419890ba806b001c000866f0ce21034023809b05190046005800715c217e4572856d0bee2b9c7288011008e19bc14340118016001c57085f9258100060038ae1001600042fc803515c900060088051158e001c5708645041a00041f783f31b6e2f2456f4001808e19bc028800715c2002c06c8ac700122b4c14982c10e461b2c3958767051248cc0428d49082e00045738adf0a4a3942028c0112582001c57092bb15be105c008800b00122b4c14980d90c8a17e491982c107de1c949808d2506ae2b742959262806b4afc008c009008e0eec130400b800e011c5bb8ad5259e002c35f86cb0d7a00245aa801100a2017c0b180831682098401a804707760ebc5b88b730c2a0d3c577824901e24532041c14b008e2db4129806f16f5017e08f8051800e011c5bb8ad500122d5496780110c8a19bc57f805100be04645bd8b6d04a60a3202fc04715de058c3e44051808e001c5bb8ad500122d54967804715fe0044322814b0382014408c811702222dec0b3856d0df901460238aff00161af437186c100a22c4c2219207164605ec5964051808e2db40288163008e2bfc3798b2324f603d406e8dc71c222dba008c00b0d7e1b2c36086bd00ae011c3388b6d00222bfc09f813b165a2c4c028805f01ba371c5b7829f01562de472c8ca680bf011c5918aff0ce21914577819102d6046430a8b7b07762dc2028c0470c663f7c080848516de10641198b788023011c32290d9023e058c0088aef006218540418b7107de1882008c11f008e45340c180f9165a04f4589400b808e191417c8b71135201b4577803315fe436408f80990c4100260238007018a4b3c0048645001600445d6805101da37ac362872904722ddc337828d050e32242d3815d17262c1c68b811f03062cd2028c00700162e1a008c247170d002e005824701a6011c00380c5259e0024322866f002232242d3830100be0144050815d014e0a3407085f901be28ec57d8b45068e047c0c18b2881c3011c57f8b13023e060c09e8b2c81bf4d1c36287290bf203fa02fc047000e4b3c02b8b7b16a22e5c58d8035052a06941268bb31ca22eac20b82708023011c33780d3050d002e0698047000e0314967800904ce002c6448b6d16862da46f586bd0e2e0042005c555043608b45a180df1bd61b1439486bf0e121af43a3804716da06540e08035008e2db4319866f0bee2e340058917132e10ec5c28b831af2017c08984f50415037e5a18deb0d8a1ca435e873d008e2db411686330cde038406f85770cc206542fb8b8d132e2e145f583bb170106560c280ff864e0b12070c229045a26940238b6d0bee2e345a18deb0d8a1ca407092c7168600d40238b6d0c6219a4337828d050e39445c284170402065407f8b7f05520d1c3fb8b2e81ff22046fc8b15034e2e22070c04716da0a5419c8b7e81a70024023823916da08e411e8b8b014217e44d240c5818a08e456b40c58012031457280a10c8a011c56a800715c217e4557887501b219bc133823f051a0a1c95d8c8915be))) (q (q (ReplayFast.packedGroup 6 0x4e003804717662c6c5bd8bad174a2e7c59c8297083a016406c8be7033203f2008c3b10001002600083c3000200241e38007008e00041d88ba516e62e9c58c8ba3174205c42fa829700b2069c1524009870e3f62003c001000e094400083c7008e19a433783c30c46004432280070c660ef431883b104c6077c5bd824516ca0a4c5d28b9f069e010400492a7175a106406c8b5111820a1c7cf8e5100a20fc45d5401180020ec4001801119de03ec03a80870c6e3f643f9831e802300040038245001219c431986310cd219bc58583c307620ef4131817506f50026003806f0002001c00480e304b600445d880131b8e2e5a009c1a900020944023825b048a2dec5a88b65077a0f0c1d8829500b607ac5cf8bad174a010c06c841b03aa0d3c0fb8cf3044e3f9c7de80f102fa2c6a008c0010012002e07192f6801307042d68009098200440098c9102221214005401380de001a008c009000e00041e38011023e33bc07c800a802319a4337867100de2c2a005c007000218c431b8ab3143a0c4a004c0070002011c33886690cde00241e183b1078e3f641288245010e2bec57e8aff15f22c245838b05161603540ce80da80130024338810d031a058c0e080070002011c32286330c6219a433783c307620ef41e386231fb209441318245086647540ef8b65172e0bac5d88b7b16722eb45d2902916a207ac1a387270836348c50c82d31441002600083c3023e000402386710cd219bc1d883c70c463f64093800915fe2be45848b07160a2c2c27186e50bf201cc03586b913a5002632281192052005c43e806a800f00040238b6d00062e2c1e183b1077a17345c38b83170203642fc818517ce00f43a74003878e000600180070002011c334866f1b3a15d453d842f0016186a001c637063e00240038003095a0004008845705da08447f040118006002495d8007095a10d40db8001008e18c4334866f1fc224f40ec914b011e2782004c001008e19bc00482888007000400180098aea001c00080470cd219bc311861b08ba0ac40774003800e18dc00080110c6618c40018d370cde165c00480450639000e009800100061174003842f0982011c334866f0782186c15a80c306260472009c00100061174003842f045a030c003863723b500461d4800280170adc23f4007800e000c00085f1008e19a4337845d07820ea41da861b00162de45ce8e4b0d8a1ca47ec804716f234bc5ca87dd17aa2cda005c0470cde19a41e0861b076a0ea422b845d0be23f64697800b16e22dcc5b78037069e10940d483890e921d4437a86c700da033c0638b2d1962026c0b1817b15fe0394591400b801610940088b8f1c0e365c7254011884a03440d482950449002e5cc8b91052a12e2004c047000219a43378d28800f001c00183a91fb1001e571804715aa000c00086690cde122456e805d084a11741e083b50c362b6c7038d2f0ea22b6414a81a9043203545ea8ace800700040238d9c8003000c0088047000e0004967800b0012004c00a803300da1b14394802504c215542b68021166a2d3409f81c48043011c967803300da1b14394802f16560084594402f8bee191409f814b013e070411787cf0f2600bc46a88b900d23252017c14b0382011c68b8c950222230c46c87d3073e22da012c253004a17e459c8b6505260d2496340258c8a2cd45d6813f0bea04640a58163038201cc01f80691926235200ac01300060044023800700024b3c00580090ce200541298025160e047c77491e701f60a0451540258ce219a433785f90bee2ce45858b651766047c77491e701f20a040468b1b16d63efc09e80b5172e1fcc5d840158026000c0088047000e0004967800b001209842b68015005e2cf457e806d023e1af435f81630de61b2c3898aed229a012407c8b211dc62c4200ac015023e008457d4015852600542fb80470ce218c431b866f00422d4c57d802506260c4407c914d1769009659480570ce210cc6fc8b0f169e04d46ae401580622d82009c001000e004c00a8025160d005600a800b000e00240098b610006000432281df175a094c018c02116990056003800900262d840018001001614940128015160d009602392cf023e058c0c1803515e5004e0048633042e004a00ac0331de2057a009c00b002217dc2fc8003008e001c00092cf001200541308013004a2d9c0108b52804b011c967806d0d7e1b2c35e86f3004a2cf4018805f15fa1c4c0b1811e80632cf4023866f0062058c3898aed01ba05ec59080f5050e0ac472880f716be2d8c0d181488063191443f88c102261bf2012c047259e01b435e80570c8a0a4c012803100422bac57d804b10fe230469c86fc80970374683817b163e012c59f82b11ca203dc5a58b4f03463c5a025cef119d900c603686bf0d96008457d81770101009603686bf0d96047c0b18081023e060c57580219de2008200ac6710cd219bc1298b651766005435e89a900da2bd40198e3316150056149825300ae00545d8841b015634640ee8b97164e069c7ef8b1a802b1cf4683829304a618c433481b11bf210f418982eb19da087c5b580150562245c7288c230fee2eac2bb86e115e9000e0088047000e0004967800b001218c431b82650ada2e1c00185f705262e3403186bd0d7e1b8c365802500622e246fc830b0096058c03b818324da) (ReplayFast.packedGroup 6 0x1cc1b684a3019100260048019002229240e08a4d05a6291432482750fa20b6c1838a47136e008460540098022320481b8009002a001c0a18bf90286070413a87cf0f5605148c94015a06e002416d81c104ea1f3c3d587770f2601cc00a801b10ca2a042788f5b079a3cbc021836904d21124191846921c5006e13a87d50d6a1f3c03980651471005681b800904ea1f3c3c980731e6e144475d8a7709da1fba004c2db04ea1f3c3bb879300e63a5c004800d028e01f410280070796403c288401180e609d43e78793002a081400c805508ea01cc13a87cf0f263cdc3e68c8f11f6006c00881c9064e27ca02ac07304ea1f3c3c98015040a3cdc3e68c8f0032050c81b801b064e0044098401b838201541938143003627e202ac073038225e411b8968802b006439b85a5059e0a341438015010a005c0a181c104ea1f5c3c68007064e25e402a809e802b006439b85a5059e0a1c1bf8014810b0b6c13b81f3066637dc8ab401585b609dc00d801500c7001c2f5812122ad006e0398236802b09d43eb878d0f9e1dac0e08f310036045400a401b92d201ac04f80551289006600c890104ea1f3c3b580730b56006c25f809905b6018c0868539040a22c42a0839f04de01b47bf8c2b066e1fe409989e711d20f5c1b391eb000d01b625f815502b22382031c4bf01323af40c881511196015e0a88155013216ac7a581c70245006e00d801900da070481b890104ea1f3c3b585ab1e62001c25d80248037006c0e080191202015c088806315360212031c87d002d015e00c890104ea1f3c03980630a71006e22b811f120209d43ea80730b5607842ba82cf0c3a16b43cb8d43085a306200cc90104ea1f3c3c9801b039208143d5813109e201cc7ad83670a86006400381c105b642dc0ff865d0462025c1968e9b00d500660e084bb120209d43e787930036072410287ab026213c40398f5b06ce150c3ea86b50b56006405c854d20bd006e045890100360b3c05080570b5609dc7528c511a3e334c048897b0922081a02bc5d50cb2166200dc0a1120202e413a87d50d6a1f3c3c9807304ee0b6c7528c510646022c4c083dd150e323400d80570e2a13b428882051b7e0aec84e838d216d028648088f3015d021613a87cd191e01cc4e58ce11d3616b4042408f933a01ac1979080810f06bc3fc89bc810b0f54003408393c6277c76089c680bb0174677408182b212f40ab915080fb141409540778e661a6434b837b098216b451a40458b4a011203ac1d70a8d01be63c8c75093630da036c327053101a62f5852f17e901963d5879309e213747ad4063840a240a001d0050a76338c214829700050006000821480bf0004107405d8002242202dc00105bd016600084c880af0004497405180020192025c0011edd0126000853e808f000410e404580023e1a020c001179d00f600084ae806f0004977403580023d72019c00122dd00c60008daa805f000433a40278002190a012c0011b89005619388a48007401497a8003033a0742008c59f04ee26dc05d887b0515002605d8546800f009c0088007002a4182003c0111542001c03080091c1e25f2008caa1007e001e00380110aee0134012402b8b4a02640b984bf05b6103c0a88337063d009616e8011154209d43e787ab0f2601cc3248009099e009496c916713d500960a0832712d5004600a8aa100e609d40038009002228345088143141623cc11b80ca80230024003801111e62fe2010c32d10d1004600a8aa104ea1f3c0398021004a293c0088130804b001c44480088043001c00488891519004e707804c800f2a8400480d7002625f455080b103121924009800700c209d43ea86b50f9e1eac00e8021004a260c920895a804b004c003813080432a8405881890c92004c003806104ea1f3c3d58793003a033400440138162409c55081890c92001c03082750fa20c9c5068a110b620b6c109400783662a84010802b0062004c01780070b8242ec2d68c0b141d001e33b8aa1065a001a009c327004a2a840188d3d0f9a323c0158949005e24dc8d58fb70b5a004a018c009029a0622015c01505b9009655080150aba00945064021840a005455081c103121924010802b064e25f44b58bbf12b50096550855d004900ae00a8021005600be057800880572a844808025864e25f2010caa1038206243248015001228340a18f071a720db450789eb015e1f2a00acaa101ae0022009cc0b12fd00462518a6a801716b42d981a08013002419590a280134264473400780c209dc2cf83210c0e151c0158736800703640e784ea8003001c00080470cd219bc1e28003001200040088251001500460038001076205bc33886450cd219bc5c581df010e07b2005c00107620ef4003801100162eca008c00700020ec40b783bd0786011c32281df048a021c0a781fb15f61b6c581400b80022e945cf8b51048a35545b2400980060044000800907860ef4005800702de011c33786690c36004c010801517362dc458b8b31173217dc20c829700b206641524021800e00040238b7d175e2c745c68b3b174e036420c8199048a49dc5b340158002011c00a8b6d048a09440f740158c8a029c14b85f50042035400a8b190a4e0a440e18a9e8043000459a8b33165e10641a7852704a2090487d401580b217d414b80d503320a445d0841d0549)) (q (ReplayFast.packedGroup 6 0x18425d85ab005e17c4350403389320fbc01f8015016e16cc01980c500760184045800b014a00940fe89b505461ee42228441088e06a414d828e807f01842f88033018a02940058025002a0e6c035844512461554047865b020614bc8864033807e06140828032807f2f642b8800d024a06047fd403397b216a400a85f1033e009405b85b300c200cc003802b007900ce05b846b00660f2c8aa808e806705b42608e85011d00ae279864f013a0f3423187ad22be42bc2024027807a3b040308079011d0036047804100220054007806b007a00340e58007004e0c8418e814705b646c401f4027801e00340e580070022010401e806b004a013406284f1002a09a4013803f0ca20cbc18490ab1a75009e007800d0396001c008803d00d6009402680c509e200547bf802b028e01ec030400d801e009402680c509e2004400a83cb015a05a41b1835f09823f840b6831f1efe02dc31d803f1ade194441a400b84ee002c0c2800f011e07c49068321086e05441688491011a3caa005c08f0016268c006400b8082002c0a6801480171f942cf827700163ae4013803e801b003400387930eee00cc00a803d211e01aa019ce0f018a4a6c03a9219016d0036006808e8023011c00880490aaa1a7c01986570ae201140078223018a001c34c8025098202ac6e980c6808f004434f81430cae00cc02d8045001e088c003802508c601da008c0110592011c0a98210802301242b880110355012634f80490b4a4332024c5a505962754377403589aa001a014c4850175003e01485a51df200a4007833d0676195c101808e801f00d4014832d001e01242b88192809300c42e280b7018a13bc102864f00920c9c02d82d906da14540478791001a323c048867e809313bc052806b0a2a023c3c8800d191e3394003400f840a00d4014800f065a009402680c5011e012405b806f028e056402e800680df00940378007006210141e680c7014101be2788139097a0f2c0c7840500fe00640588f50809300d404780290092056409c900d0646425c0de82db0ad64602024c035040a009402680c5000e01240a3805d8156032c23188bc8093023c014800f06460124049818a80a70b8c49f404985b620942b5839d0f36460201ac029001e023c6158f4b006e0c5c30b80d080530b3c18c800f005230ac0474029811e15d413b831504e60c64157800f0b4a0dfc0148281031e19b425e83990fb63fbc05f833d0372046c34d402986fe15d418a827300520cdc0dc81bd251a012455d402984ee1694146808d005215d402680c506320abc007834311ca1f6c2a885a70cda1fcc21b85cf0102440c8a8805d0196001c6db82ff01560db40374029867a0332007c2cf0052031400781af0b4a023c01a82f500a6347c144828d004a0c6410281e504a603ac0688623019619b488180ab021a3cf2029c08f035e02340f240358626003a014c1af0026078c06e8d1f0099003e04780cf065a1694007833b056e0abc19a81730c3a3d2c9298039024a061c04d817b0aaa08140fc80c504d615ac01480b70c3200944828031802a0c9c00e400f819e06bc2d281e5236a037404382891a3e0814134802500621a7c085800f0c3e02f406240319a3e169414483152346004c06880cb006213842978034806305a432f8c0100a600c41c240d191e6017c08440cf835e3472066c5a50676195c24340cb80c20326193805a818f0c9c0304083820a02da012cbf90049000e0018082818b000c9554077800601da005c003001502ce00180b28177000c0d640b98006052a05bc00306f502d60018a5c8163000c4c640af80062692055c0032229029e0019014814b000c96840a18006177a04fc00311c5025e0018ab68123000c8dc408f800642b2045c003103d02160018a1e80e7000c51d40658006292a031c003138d0186001896680b7000c4fb405580062992021c00314a101060018954807f000c4a1403d800625da012c003146d008600189be803b000c51f4019800629a200ac0031361004632c833908f2205c399869f05b60c7c00780471c76097c02d81608013055c0034003814a00840048c41001200440018772802300840e08009209d000e00480210c92000c00680071ffe3122001c015002200740048cdf0fae1e343ea86b500420c9c1828e6113de210c001401186fe018466f801105b600640314015802a12fc2d581c10049009e44480ae8043008400482f28043035c0e08021001226740358cdf0fae1e3405c86a1006e257c3de92f480430704035800901ae25bc4ce8cdf0f9e1f343d58c8f06fe065c0108131002a01844af82db21861dc4003899508e617ac0204021801225340068889000e023c49d401b804e162409591cf025609dc01e40198fa200242628a8b037e29c41e68a42802b018416d805f005500460048e608007111473f8002801300fc0398009046e004400480150b3e09d43e68c8f0f9e1ddc3c9807300320b6c4db82771d2e0cb40a389cb0f7e16b42ca83cb1cba001c00684d10e6d005600881c1001209d43e787770032006c16d8e97028e0ca4487800d00fa451400340118032004413a81c1001200543e882db0042010c02a8221003501563248306808702e419389f480432fe44f9401584ea1f3c3c98073091a189400a401b83820044004801908da28f200ac2750f9e) (q (ReplayFast.packedGroup 6 0x3cfa004c007236a30aa003c003001e001c19e833b002600342bb800b0022005401f80330082237c0c781910ad20c4c86c80cb22660222003c003001a15dc00580110026005401f8033000e007c004803d005a0f9c8da86aa802b031406583cd064e01cc042814308c60db43d9875b0f2a1db47f682e708f5003e00180150032073400740198cae000a007c00f04d209bc139801504fe09f400e80030d32006434e401d8006004415d8013018a003427885770cae007434e85ad0afe1eac05787bb0bfa17fc01d843f059a178404a815b0411007601b801d185601b4038401d81d22f0200ac015073e026402b84bf063e06441718ee8802b0034001800b0026031400a801c8037130400d401d8022396c260803500370c9c02d814306da016200ac00f04d2004c062800d09e2002c2d6857f0f621df400a801900260314006800f0b5a09bc2bb800300160c7c31d8699004e130400d8033008a00bc39c828505063cb407183130a6d006e27882690afe1ec43be832700b6273c0a140198026031400684f1001e09a42d6857f0f621d7c001800b002219b43448017063e19040038327014e02bc02d844522b20db415540178026031400684f10afe1ec43be800b002b051c01f832700b6446c0a1400f8026031400684f10aee000c005805306420c740a38151007e18ec0078f4b002a19ac92a803905120814606808d098605fc00b869d0b5a008c39c80b700320d9c1c9886080333c0c3c883270f52027402d40178d12005c15c8918802f08e411d8028802b1a6434b84c10b5a019a007c00300220aec18e863b064200fc0a8800d00160b1c46382cd12321a7439c8437014602dc0848048801b000c0a68024800315040008c0c800b0024003803d0059000e00e8013018a00140128003006600fc018800d001e0c847bf831f04d2190431d863f008e001c1e59097098205b472f8015016e1ebc0108d6f0fd21944750400d800a000c019803f0d4200bc0068321063e0a1432082e30322011c00390d7226500360028003006600fc018832d001a0a1418a818f142e06bc00b801f236a36f200bc0250796101405b865d009646d41f3400d865a0094019803f0646190431d863f05b6011c00383cb212e01846eb84050566154c05b4005800600cc01f827700a20c8400786a080070014001800d04ee0c8400780ae801b0074002803100260314012800d001e002c02f800b064209a47bf84f1002a397c01083250285003605780038be2006401880050026031400680250b62000c02183cd233a1eb43ca876d013e005c7f691eb05ce002a001c0250b62004c06284f1098a3b040328463000609a4678916917c6018a001c4c50be20c84191832d05aa0b6c792865100050036002827714da3a5c190863f05b61624736868b056e375c1af8fdd1f690016005805d000a051c0188013018a0034005801b004a13c400c8025098a000c32882d700563b0489a87e50eee3c24032402b80aa0f3471584631901006e005800d006213140a3801b03e248341e585ad1d161df419387eb0cf61944010401b800a0074005800d00620544193805b00564664060400d801a006c3bb8789006200142629005015d00ae35080af00a23b04012401b801a051c0188e8b00560f2c03e8024801b00140a380310026031400680198d4200da006c2db098a0194784877b0efa1ebc3f580b50cba003401284ff0035003602a80190dd63b143404005828e0034065800f0062004c0628015010a001401284f100561de43bd87af1e5e09a418e800b05b602ac18d8020800b1314007812f03e248344db80b7079616b400290251d1500ae1e68e8b2236005a00ec037001a1a8200ac3270015004e082804d002a004c0058e0f004a277405b809701920c9c00e802b0285019e25080c880c30c8c19081bd1d7d013600a801300661a845624023886e013200ace0f0026009400580150045017e1e680c8802b27740648327020a02dc0398085088a16bc00a40498092032202cc3cd015e02ac713877b014e1d743d940238016383c01289dd007e00cc56280230082011434686890d0a0c8418f826904de190416a863f0186011c04683cb212e49640c88e651d9a043405b820505d213cc3964023806600fc00f8009000e18f41b080228093012404e87ab0f7602bc89d80a6809316bc05740238b5200b46b683b90a41007e01f80330091003600784bf00b2008c0088099001a018402f8169015a0b8c7f0801f04121fd46154061813216ac22b8f3e803301542d8801880bb0c9c042404d89320fa2003c4b3000d012625a8006808f12dc003404589b6001a020c4d9000d00fe0ac8006807b11c40034033897a001a013c011184500362d281728017023c0069117011e00f4006802700d600440c2800b008200cc4648e3c8067001c01289dd018a019c3c48099097e16ac1e580331cfe02e2019c463087e104c1b38fd50f321dbc2f988be804f002c0068011004e03140198061004a001c1e6803d014a02ca019c00d222e023a013c08300c200340088185001600942d7806b088a005400380271e9a443c1e582690272023a013c00b004a01840068011030a16bc0358445002a001c3d587bb0a761554034808e802b02743d8875f03d225ca006c015030a002c00640158066001c00a800b004a009c03540338066) (ReplayFast.packedGroup 2 0x11e000c0088001000a42c413490b5007e00340058013018a005c2d6801b0689001600181370003000c00780070b56026425f80370d0e00140aa8319062e0002002c009000e12fc04c81911856000c00780370d1a16ac19e833b001a15dc04380c3009e03ac86c80050152)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31372 : (runProg 6 (evenMask 217) (s31372,get4 s31372 0) p31372).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1.H4 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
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
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h64 h69 h84 h86 h90 h93 h96 h100 h107 h108
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u108 (R u107 (R u100 Z2270 100) 107) 108)
  have u112 := (R u108 (R u107 (R u100 Z2273 100) 107) 108)
  have u124 := (R u108 (R u107 (R u100 Z2276 100) 107) 108)
  have u76 := (R u108 (R u107 (R u100 Z2277 100) 107) 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s31372 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4255 u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z853 65),(R (R Z5612 u96 96) u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1954,(R Z6993 u28 28),Z1954,Z1954⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨(R Z268 u22 22),(R Z4746 u76 76),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u86 Z1108 86),(R Z5785 u106 106),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z7754 u28 28),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u65 Z424 65),(R (R Z4984 u96 96) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1375,(R Z6130 u28 28),Z1375,Z1375⟩,(R u121 Z2547 121),Z3471⟩,⟨⟨Z687,(R Z5393 u90 90),Z687,Z687⟩,⟨(R u100 Z1754 100),(R Z6538 u28 28),(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R (R Z2743 u54 54) u61 61),Z3753⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4306 u90 90) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z940 u20 20),(R (R Z5637 u96 96) u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1992 7),Z7166,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2929⟩,⟨⟨(R u7 Z306 7),(R (R Z4798 u76 76) u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1148 7),(R (R Z5848 u112 112) u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R Z2319 u46 46) u61 61),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R (R Z5040 u112 112) u124 124),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z6242,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,Z2611,Z3545⟩,⟨⟨(R u7 Z719 7),(R Z5409 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1845 100),Z6634,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u126 Z2809 126),Z3793⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4443 u96 96) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1002 84),(R Z5709 u106 106),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z2033,Z7409,Z2033,Z2033⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4866 u76 76) u106 106) u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1205 u20 20) u22 22),(R Z5869 u124 124),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,Z2401,Z3353⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z5324 u90 90),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1598,Z6358,Z1598,Z1598⟩,Z2656,Z3633⟩,⟨⟨Z758,(R Z5454 u106 106),Z758,Z758⟩,⟨(R u108 (R u100 Z1861 100) 108),Z6779,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,Z2849,Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4570 u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1019 84),Z5747,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z2083,(R Z7589 u28 28),Z2083,Z2083⟩,(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,⟨⟨(R u71 Z364 71),(R (R Z4939 u90 90) u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z6010,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,(R Z2451 u112 112),Z3413⟩,⟨⟨(R Z647 u69 69),(R Z5368 u90 90),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u65 Z1703 65),Z6430,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z2691 u20 20) u36 36),Z3689⟩,⟨⟨(R (R (R Z807 u76 76) u96 96) u112 112),Z5505,(R (R (R Z807 u76 76) u96 96) u112 112),(R (R (R Z807 u76 76) u96 96) u112 112)⟩,⟨Z1911,Z6890,Z1911,Z1911⟩,Z2868,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4274 u90 90) u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z885 u20 20) u22 22),(R (R Z5616 u96 96) u106 106),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1965,(R Z7043 u28 28),Z1965,Z1965⟩,Z2909⟩,⟨⟨(R u86 Z285 86),(R Z4750 u76 76),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R (R u86 Z1126 86) u94 94),(R Z5818 u112 112),(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,(R u108 (R u107 Z2224 107) 108),Z3245⟩,⟨⟨(R u65 Z431 65),(R Z4988 u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1386,Z6158,Z1386,Z1386⟩,Z2556,Z3489⟩,⟨⟨Z696,(R (R Z5397 u90 90) u112 112),Z696,Z696⟩,⟨(R (R Z1787 u36 36) u43 43),(R Z6558 u28 28),(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,Z2757,Z3759⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4319 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z945 84),(R (R Z5641 u96 96) u124 124),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u7 Z1997 7),Z7195,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z315 7),(R (R Z4832 u76 76) u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1163 71),Z5856,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2332,Z3321⟩,⟨⟨Z499,Z5048,Z499,Z499⟩,⟨(R u62 (R u30 Z1516 30) 62),Z6294,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,Z2620,Z3550⟩,⟨⟨(R u7 Z725 7),(R (R Z5413 u90 90) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u108 (R u100 Z1849 100) 108),Z6654,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,(R u126 (R u86 Z2816 86) 126),Z3801⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4450 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1006 84),(R Z5714 u106 106),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2050,Z7416,Z2050,Z2050⟩,(R u57 Z3019 57)⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4887 u76 76) u112 112) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u86 Z1212 86),Z5958,(R u86 Z1212 86),(R u86 Z1212 86)⟩,Z2411,Z3372⟩,⟨⟨(R Z620 u29 29),(R (R Z5344 u90 90) u96 96),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u30 Z1620 30),Z6374,(R u30 Z1620 30),(R u30 Z1620 30)⟩,Z2660,Z3644⟩,⟨⟨Z771,(R Z5468 u106 106),Z771,Z771⟩,⟨(R u100 Z1867 100),Z6786,(R u100 Z1867 100),(R u100 Z1867 100)⟩,Z2854,Z3839⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4630,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1023,(R Z5752 u124 124),Z1023,Z1023⟩,⟨(R u57 Z2102 57),(R Z7594 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u71 Z368 71),(R (R Z4945 u90 90) u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1312 u28 28) u58 58),Z6030,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R (R Z2479 u44 44) u64 64),Z3427⟩,⟨⟨(R u30 Z655 30),(R Z5372 u90 90),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1718,(R Z6454 u28 28),Z1718,Z1718⟩,(R u100 Z2698 100),Z3707⟩,⟨⟨Z811,(R (R Z5598 u96 96) u106 106),Z811,Z811⟩,⟨(R Z1921 u69 69),Z6894,(R Z1921 u69 69),(R Z1921 u69 69)⟩,Z2874,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4291 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u86 Z897 86),(R Z5628 u96 96),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1975,Z7074,Z1975,Z1975⟩,Z2916⟩,⟨⟨(R u86 Z289 86),(R (R (R Z4789 u76 76) u90 90) u106 106),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R u7 Z1132 7),Z5827,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u107 Z2232 107),Z3255⟩,⟨⟨Z452,(R Z5015 u106 106),Z452,Z452⟩,⟨Z1393,Z6182,Z1393,Z1393⟩,(R (R Z2582 u54 54) u58 58),Z3503⟩,⟨⟨(R Z703 u94 94),(R (R (R Z5401 u90 90) u112 112) u124 124),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1791 u43 43),Z6574,(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R Z2766 u125 125),Z3775⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4358,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z952 84),(R (R Z5645 u96 96) u124 124),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u71 Z2013 71),(R Z7217 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4836 u76 76) u96 96) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1171 71),Z5861,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R Z2342 u125 125),Z3327⟩,⟨⟨(R Z519 u43 43),(R (R Z5314 u90 90) u96 96),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1572,Z6318,Z1572,Z1572⟩,Z2635,Z3572⟩,⟨⟨(R u71 Z740 71),(R (R Z5417 u90 90) u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z6702,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,Z2827,Z3808⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4459 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1010 84),(R (R Z5736 u112 112) u124 124),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u100 Z2057 100),Z7458,(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u7 Z340 7),(R Z4891 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u86 Z1224 86),Z5974,(R u86 Z1224 86),(R u86 Z1224 86)⟩,(R Z2427 u43 43),Z3378⟩,⟨⟨(R u93 Z628 93),(R (R Z5348 u90 90) u96 96),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u1 Z1666 1),Z6394,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2664,Z3651⟩,⟨⟨Z777,(R Z5489 u112 112),Z777,Z777⟩,⟨Z1894,(R Z6808 u28 28),Z1894,Z1894⟩,Z2858,Z3860⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4691,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u86 Z1053 86),(R Z5775 u106 106),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u121 Z2126 121),(R Z7695 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3205 126)⟩,⟨⟨Z387,(R Z4949 u90 90),Z387,Z387⟩,⟨(R Z1364 u28 28),(R Z6062 u28 28),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u57 Z2512 57),Z3439⟩,⟨⟨Z663,(R (R Z5377 u90 90) u106 106),Z663,Z663⟩,⟨(R Z1734 u36 36),Z6502,(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R u84 Z2705 84),Z3713⟩,⟨⟨(R u1 Z825 1),(R Z5603 u96 96),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1925,Z6899,Z1925,Z1925⟩,Z2878,(R (R Z3998 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4298 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u86 Z909 86),(R (R Z5632 u96 96) u112 112),(R u86 Z909 86),(R u86 Z909 86)⟩,⟨(R u7 Z1984 7),Z7080,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2925⟩,⟨⟨(R u86 Z293 86),(R (R Z4794 u76 76) u90 90),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R u7 Z1141 7),Z5834,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2295,(R Z3260 u125 125)⟩,⟨⟨Z465,(R (R Z5019 u106 106) u124 124),Z465,Z465⟩,⟨(R u93 Z1487 93),Z6206,(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2596,Z3519⟩,⟨⟨(R u7 Z710 7),(R Z5405 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1797 100),Z6602,(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u126 Z2800 126),Z3782⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4431 u96 96) u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z998 84),(R Z5649 u96 96),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u71 Z2021 71),(R Z7401 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z328 71),(R (R Z4862 u76 76) u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1177,Z5865,Z1177,Z1177⟩,(R Z2347 u125 125),Z3339⟩,⟨⟨Z547,(R (R Z5320 u90 90) u112 112),Z547,Z547⟩,⟨(R u93 Z1592 93),Z6342,(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2649,Z3616⟩,⟨⟨(R u71 Z748 71),(R Z5437 u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1857 100),Z6745,(R u100 Z1857 100),(R u100 Z1857 100)⟩,Z2834,Z3826⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4467 u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1015 84),Z5743,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u100 Z2069 100),(R Z7491 u28 28),(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u7 Z344 7),(R Z4897 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1250 57),Z5994,(R u57 Z1250 57),(R u57 Z1250 57)⟩,Z2441,Z3385⟩,⟨⟨(R u93 Z635 93),(R (R Z5363 u90 90) u106 106),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u65 Z1692 65),Z6414,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2668,Z3672⟩,⟨⟨Z782,Z5498,Z782,Z782⟩,⟨Z1900,Z6886,Z1900,Z1900⟩,Z2863,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4735 u76 76) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u93 Z1060 93),(R Z5780 u106 106),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z7745 u28 28),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3231⟩,⟨⟨(R u65 Z415 65),Z4961,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1370,Z6110,Z1370,Z1370⟩,(R u121 Z2538 121),Z3446⟩,⟨⟨Z679,(R (R Z5381 u90 90) u106 106),Z679,Z679⟩,⟨(R u100 Z1741 100),Z6522,(R u100 Z1741 100),(R u100 Z1741 100)⟩,Z2732,Z3737⟩,⟨⟨(R u65 Z845 65),(R Z5607 u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6944,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z2897,(R Z4070 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4262 u90 90) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z856 65),(R (R Z5613 u96 96) u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1957,(R Z6995 u28 28),Z1957,Z1957⟩,Z2905⟩,⟨⟨Z269,(R Z4747 u76 76),Z269,Z269⟩,⟨(R u86 Z1109 86),(R (R Z5786 u106 106) u124 124),(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z7824,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3242⟩,⟨⟨(R u65 Z427 65),(R Z4985 u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1376,Z6138,Z1376,Z1376⟩,(R u121 Z2548 121),Z3472⟩,⟨⟨Z689,(R Z5394 u90 90),Z689,Z689⟩,⟨Z1757,(R Z6542 u28 28),Z1757,Z1757⟩,(R (R Z2744 u54 54) u61 61),Z3754⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4307 u90 90) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z941 u20 20),(R Z5638 u96 96),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u7 Z1993 7),Z7189,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2930⟩,⟨⟨(R u7 Z309 7),(R (R Z4800 u76 76) u96 96),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1149 7),(R Z5849 u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R Z2320 u46 46) u61 61),Z3317⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z5041 u112 112),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z6250,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,Z2612,Z3546⟩,⟨⟨(R u7 Z720 7),(R (R Z5410 u90 90) u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z6642,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,(R u126 Z2812 126),Z3795⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4445 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1003 84),(R Z5711 u106 106),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z2038,Z7412,Z2038,Z2038⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z4867 u76 76) u106 106),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z1207 u20 20),(R Z5871 u124 124),(R Z1207 u20 20),(R Z1207 u20 20)⟩,Z2403,Z3355⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R Z5325 u90 90) u124 124),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R Z1604 u96 96),(R Z6362 u28 28),(R Z1604 u96 96),(R Z1604 u96 96)⟩,Z2657,Z3635⟩,⟨⟨Z765,Z5456,Z765,Z765⟩,⟨(R u108 (R u100 Z1862 100) 108),Z6780,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,Z2850,Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4579 u106 106),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1020 84),Z5749,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u57 Z2089 57),(R Z7590 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z365 71),(R Z4941 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z6018,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,Z2463,Z3422⟩,⟨⟨Z652,(R Z5369 u90 90),Z652,Z652⟩,⟨(R u65 Z1704 65),Z6438,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2693,Z3690⟩,⟨⟨(R (R Z808 u96 96) u112 112),(R Z5506 u124 124),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1914,(R Z6891 u28 28),Z1914,Z1914⟩,Z2869,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4275 u90 90) u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z5625 u96 96) u112 112),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1966,Z7050,Z1966,Z1966⟩,Z2912⟩,⟨⟨Z286,(R (R Z4784 u76 76) u90 90),Z286,Z286⟩,⟨(R (R u86 Z1127 86) u94 94),Z5823,(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,(R u108 (R u107 Z2225 107) 108),Z3246⟩,⟨⟨Z436,(R (R Z4989 u96 96) u124 124),Z436,Z436⟩,⟨Z1389,Z6162,Z1389,Z1389⟩,Z2560,Z3498⟩,⟨⟨(R Z699 u94 94),(R (R Z5398 u90 90) u112 112),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1788 u36 36),(R Z6562 u28 28),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2758,Z3760⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4325,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z947 84),(R Z5642 u96 96),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u71 Z2007 71),Z7197,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z316 7),(R (R Z4833 u76 76) u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1165 71),Z5857,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2334,Z3322⟩,⟨⟨Z514,Z5050,Z514,Z514⟩,⟨(R u62 (R u30 Z1519 30) 62),Z6298,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,Z2623,Z3551⟩,⟨⟨(R u71 Z733 71),(R Z5414 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1850 100),Z6666,(R u100 Z1850 100),(R u100 Z1850 100)⟩,(R u126 (R u86 Z2818 86) 126),Z3803⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4451 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1007 84),(R (R Z5715 u106 106) u124 124),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z2052 u36 36),Z7418,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z337 7),(R (R Z4888 u76 76) u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1215 84),Z5962,(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R Z2423 u43 43),Z3373⟩,⟨⟨Z621,(R (R (R Z5345 u90 90) u96 96) u112 112),Z621,Z621⟩,⟨(R (R Z1631 u28 28) u64 64),Z6378,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,Z2661,Z3645⟩,⟨⟨Z773,Z5482,Z773,Z773⟩,⟨Z1871,Z6788,Z1871,Z1871⟩,Z2855,Z3854⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4639,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R Z1044 u22 22) u29 29),(R Z5764 u106 106),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7595 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u71 Z369 71),(R Z4946 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1341,Z6046,Z1341,Z1341⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z3428⟩,⟨⟨Z657,(R (R Z5374 u90 90) u106 106),Z657,Z657⟩,⟨Z1720,Z6486,Z1720,Z1720⟩,(R u84 Z2699 84),Z3708⟩,⟨⟨(R u1 Z814 1),(R Z5600 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1922 u69 69),Z6895,(R Z1922 u69 69),(R Z1922 u69 69)⟩,Z2875,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4294 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u86 (R u84 Z902 84) 86),(R Z5629 u96 96),(R u86 (R u84 Z902 84) 86),(R u86 (R u84 Z902 84) 86)⟩,⟨Z1976,Z7075,Z1976,Z1976⟩,Z2920⟩,⟨⟨(R u86 Z290 86),(R (R Z4791 u76 76) u90 90),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u7 Z1135 7),Z5829,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u107 Z2233 107),Z3257⟩,⟨⟨Z453,(R Z5016 u106 106),Z453,Z453⟩,⟨(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124),Z6190,(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124),(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124)⟩,(R Z2584 u58 58),Z3505⟩,⟨⟨(R Z704 u94 94),(R (R Z5402 u90 90) u112 112),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u107 (R u100 Z1793 100) 107),Z6582,(R u107 (R u100 Z1793 100) 107),(R u107 (R u100 Z1793 100) 107)⟩,(R Z2767 u125 125),Z3776⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4426 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z958,(R Z5646 u96 96),Z958,Z958⟩,⟨(R u71 Z2016 71),Z7302,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u71 Z321 71),(R (R Z4837 u76 76) u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1172 71),(R Z5862 u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R Z2344 u125 125),Z3328⟩,⟨⟨(R u107 Z535 107),(R Z5316 u90 90),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1574 u29 29),Z6322,(R Z1574 u29 29),(R Z1574 u29 29)⟩,Z2644,Z3579⟩,⟨⟨(R u71 Z742 71),(R Z5432 u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1854 100),Z6710,(R u100 Z1854 100),(R u100 Z1854 100)⟩,Z2830,Z3823⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4462 u96 96) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1011 84),Z5738,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z2059,Z7463,Z2059,Z2059⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 Z341 7),(R (R Z4892 u76 76) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1227 84),Z5978,(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R u107 Z2438 107),Z3380⟩,⟨⟨Z629,(R (R Z5349 u90 90) u96 96),Z629,Z629⟩,⟨(R u1 Z1668 1),Z6398,(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2665,Z3661⟩,⟨⟨Z778,(R Z5491 u112 112),Z778,Z778⟩,⟨Z1895,(R Z6841 u28 28),Z1895,Z1895⟩,Z2859,Z3861⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4706,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u93 (R u86 Z1054 86) 93),(R Z5776 u106 106),(R u93 (R u86 Z1054 86) 93),(R u93 (R u86 Z1054 86) 93)⟩,⟨(R u121 Z2128 121),(R Z7738 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u1 Z389 1),(R (R Z4950 u90 90) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1365 u28 28),Z6082,(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u57 Z2518 57),Z3441⟩,⟨⟨(R u30 Z664 30),(R (R Z5378 u90 90) u106 106),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R Z1735 u36 36),Z6506,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u100 (R u84 Z2708 84) 100),Z3715⟩,⟨⟨(R u1 Z827 1),(R Z5604 u96 96),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1928,Z6900,Z1928,Z1928⟩,Z2884,(R Z4026 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4299 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z917,(R (R Z5633 u96 96) u112 112),Z917,Z917⟩,⟨(R u7 Z1986 7),Z7081,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2926⟩,⟨⟨(R Z295 u69 69),(R (R Z4795 u76 76) u90 90),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u7 Z1143 7),(R Z5838 u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2310,(R Z3261 u125 125)⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5020 u106 106),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u93 Z1490 93),Z6226,(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2607,Z3521⟩,⟨⟨(R u7 Z713 7),(R (R Z5406 u90 90) u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u107 (R u100 Z1799 100) 107),Z6610,(R u107 (R u100 Z1799 100) 107),(R u107 (R u100 Z1799 100) 107)⟩,(R u126 Z2803 126),Z3784⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4438 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z999 84),(R (R Z5650 u96 96) u124 124),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u71 Z2022 71),Z7403,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z329 71),(R (R Z4863 u76 76) u106 106),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1182,(R Z5866 u124 124),Z1182,Z1182⟩,(R u126 Z2382 126),Z3341⟩,⟨⟨Z548,(R Z5321 u90 90),Z548,Z548⟩,⟨(R u93 Z1594 93),Z6346,(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2651,Z3619⟩,⟨⟨(R u71 Z749 71),(R Z5439 u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z6749,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,Z2836,Z3827⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4523,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1016 84),Z5744,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2072,(R Z7568 u28 28),Z2072,Z2072⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R u71 Z361 71),(R (R Z4901 u76 76) u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5998,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,Z2443,Z3386⟩,⟨⟨(R u93 Z637 93),(R Z5365 u90 90),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u65 Z1694 65),Z6418,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2671,Z3674⟩,⟨⟨Z783,Z5502,Z783,Z783⟩,⟨Z1902,Z6887,Z1902,Z1902⟩,Z2864,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4738 u76 76) u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u86 Z1103 86),(R (R Z5781 u106 106) u124 124),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7747 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u65 Z418 65),(R Z4980 u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1372,Z6114,Z1372,Z1372⟩,(R u121 Z2541 121),Z3447⟩,⟨⟨Z680,(R (R Z5390 u90 90) u112 112),Z680,Z680⟩,⟨Z1744,Z6526,Z1744,Z1744⟩,Z2735,Z3738⟩,⟨⟨(R u65 Z847 65),(R (R Z5609 u96 96) u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6961 u28 28),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R (R Z2899 u54 54) u64 64),(R Z4071 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4263 u90 90) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z864,(R (R Z5614 u96 96) u106 106),Z864,Z864⟩,⟨Z1959,(R Z6996 u28 28),Z1959,Z1959⟩,Z2907⟩,⟨⟨(R Z270 u22 22),(R Z4748 u76 76),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u86 Z1112 86),(R Z5787 u106 106),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z7826,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3243⟩,⟨⟨(R u65 Z428 65),(R Z4986 u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1379,Z6142,Z1379,Z1379⟩,(R u121 Z2550 121),Z3475⟩,⟨⟨Z691,(R (R Z5395 u90 90) u124 124),Z691,Z691⟩,⟨(R Z1763 u106 106),(R Z6546 u28 28),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R Z2745 u61 61),Z3756⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4310 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z942 u20 20),(R Z5639 u96 96),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1995 7),(R Z7192 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z312 7),(R (R Z4827 u76 76) u96 96),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1158 71),Z5853,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R Z2321 u61 61),Z3318⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),Z5042,(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z6254 u28 28),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,Z2613,Z3547⟩,⟨⟨(R u7 Z722 7),(R Z5411 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1847 100),Z6646,(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R u126 (R u86 Z2813 86) 126),Z3799⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4446 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1004 84),(R Z5712 u106 106),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2044,(R Z7413 u28 28),Z2044,Z2044⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z334,(R Z4879 u76 76),Z334,Z334⟩,⟨(R (R Z1208 u20 20) u22 22),(R Z5872 u124 124),(R (R Z1208 u20 20) u22 22),(R (R Z1208 u20 20) u22 22)⟩,Z2404,Z3357⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z5341 u90 90) u96 96),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u30 Z1608 30),Z6366,(R u30 Z1608 30),(R u30 Z1608 30)⟩,Z2658,Z3641⟩,⟨⟨Z768,Z5459,Z768,Z768⟩,⟨(R u100 Z1863 100),(R Z6783 u28 28),(R u100 Z1863 100),(R u100 Z1863 100)⟩,Z2852,Z3835⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4585 u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1021 84),(R Z5750 u124 124),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u57 Z2091 57),(R Z7591 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u71 Z366 71),(R (R Z4942 u90 90) u106 106),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u30 Z1293 30),Z6022,(R u30 Z1293 30),(R u30 Z1293 30)⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3424⟩,⟨⟨Z653,(R Z5370 u90 90),Z653,Z653⟩,⟨Z1706,Z6442,Z1706,Z1706⟩,(R u100 Z2695 100),Z3691⟩,⟨⟨(R (R (R Z809 u76 76) u96 96) u112 112),Z5507,(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,⟨(R Z1919 u69 69),Z6892,(R Z1919 u69 69),(R Z1919 u69 69)⟩,Z2872,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4283 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u86 (R u84 Z891 84) 86),(R Z5626 u96 96),(R u86 (R u84 Z891 84) 86),(R u86 (R u84 Z891 84) 86)⟩,⟨Z1971,Z7069,Z1971,Z1971⟩,Z2913⟩,⟨⟨(R u86 Z287 86),(R (R (R Z4786 u76 76) u90 90) u96 96),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R (R u86 Z1128 86) u94 94),Z5824,(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,(R u107 Z2226 107),Z3247⟩,⟨⟨Z440,(R Z4990 u96 96),Z440,Z440⟩,⟨Z1390,Z6166,Z1390,Z1390⟩,Z2576,Z3500⟩,⟨⟨(R Z701 u94 94),(R (R Z5399 u90 90) u112 112),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R Z1789 u36 36) u43 43),(R Z6566 u28 28),(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,Z2761,Z3762⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4327,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z948 84),(R Z5643 u96 96),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u71 Z2010 71),Z7199,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z317 7),(R (R Z4834 u76 76) u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1167 71),Z5859,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2336,Z3325⟩,⟨⟨(R Z515 u43 43),Z5051,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1553,Z6306,Z1553,Z1553⟩,Z2632,Z3563⟩,⟨⟨(R u71 Z736 71),(R (R Z5415 u90 90) u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1851 100),Z6682,(R u100 Z1851 100),(R u100 Z1851 100)⟩,Z2825,Z3805⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4455 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1008 84),(R Z5716 u106 106),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z2053 u36 36),(R Z7445 u28 28),(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z338 7),(R Z4889 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u86 (R u84 Z1220 84) 86),Z5966,(R u86 (R u84 Z1220 84) 86),(R u86 (R u84 Z1220 84) 86)⟩,Z2425,Z3375⟩,⟨⟨(R Z624 u29 29),(R (R Z5346 u90 90) u96 96),(R Z624 u29 29),(R Z624 u29 29)⟩,⟨Z1659,Z6382,Z1659,Z1659⟩,Z2662,Z3647⟩,⟨⟨Z774,Z5483,Z774,Z774⟩,⟨Z1879,Z6790,Z1879,Z1879⟩,Z2856,Z3858⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4679,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1049 u29 29),(R (R (R Z5772 u106 106) u112 112) u124 124),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7596 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u71 Z370 71),(R Z4947 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1358,Z6050,Z1358,Z1358⟩,Z2507,Z3430⟩,⟨⟨(R u30 Z658 30),(R (R (R Z5375 u90 90) u106 106) u112 112),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1729,(R Z6494 u28 28),Z1729,Z1729⟩,(R u100 (R u84 Z2702 84) 100),Z3710⟩,⟨⟨(R u1 Z817 1),(R (R Z5601 u96 96) u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1923 u69 69),Z6896,(R Z1923 u69 69),(R Z1923 u69 69)⟩,Z2876,(R Z3923 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4295 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u86 (R u84 Z903 84) 86),(R (R Z5630 u96 96) u124 124),(R u86 (R u84 Z903 84) 86),(R u86 (R u84 Z903 84) 86)⟩,⟨Z1977,Z7077,Z1977,Z1977⟩,Z2921⟩,⟨⟨Z291,(R (R (R Z4792 u76 76) u90 90) u112 112),Z291,Z291⟩,⟨(R u7 Z1137 7),Z5831,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u107 Z2234 107),(R Z3258 u125 125)⟩,⟨⟨Z456,(R Z5017 u106 106),Z456,Z456⟩,⟨(R u93 Z1484 93),(R Z6194 u28 28),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R (R Z2585 u54 54) u58 58),Z3506⟩,⟨⟨Z705,(R Z5403 u90 90),Z705,Z705⟩,⟨(R u100 Z1794 100),Z6590,(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R Z2769 u125 125),Z3778⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4429 u96 96) u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z969,(R Z5647 u96 96),Z969,Z969⟩,⟨(R u71 Z2018 71),(R Z7322 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u71 Z322 71),(R Z4855 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1174 71),Z5863,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R Z2345 u125 125),Z3335⟩,⟨⟨(R u107 Z538 107),(R (R Z5317 u90 90) u106 106),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u93 Z1590 93),Z6330,(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2645,Z3611⟩,⟨⟨(R u71 Z745 71),(R (R Z5433 u96 96) u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u108 (R u100 Z1855 100) 108),Z6713,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,Z2831,Z3824⟩⟩,⟨⟨⟨Z88,(R (R Z4463 u96 96) u124 124),Z88,Z88⟩,⟨(R u84 Z1013 84),Z5740,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u100 Z2062 100),Z7469,(R u100 Z2062 100),(R u100 Z2062 100)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u7 Z342 7),(R Z4893 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1235,Z5986,Z1235,Z1235⟩,(R u107 Z2439 107),Z3382⟩,⟨⟨(R u93 Z631 93),(R (R (R Z5350 u90 90) u96 96) u124 124),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u1 Z1672 1),Z6406,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2666,Z3663⟩,⟨⟨Z779,Z5495,Z779,Z779⟩,⟨Z1897,Z6884,Z1897,Z1897⟩,Z2860,Z3862⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R Z4721 u124 124),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u86 Z1056 86),(R (R Z5777 u106 106) u124 124),(R u86 Z1056 86),(R u86 Z1056 86)⟩,⟨Z2145,(R Z7742 u28 28),Z2145,Z2145⟩,(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩,⟨⟨(R u1 Z392 1),(R Z4951 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1368,Z6094,Z1368,Z1368⟩,(R u57 Z2522 57),Z3443⟩,⟨⟨(R u30 Z666 30),(R (R Z5379 u90 90) u106 106),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R Z1736 u36 36),Z6510,(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u100 (R u84 Z2711 84) 100),Z3733⟩,⟨⟨(R u65 Z840 65),(R Z5605 u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1931,Z6933,Z1931,Z1931⟩,Z2885,(R Z4038 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4303 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z935,(R (R Z5634 u96 96) u112 112),Z935,Z935⟩,⟨(R u7 Z1987 7),(R Z7097 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2927⟩,⟨⟨(R u7 Z304 7),(R (R Z4796 u76 76) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1145 7),(R (R Z5841 u112 112) u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R Z2316 u46 46) u61 61),(R Z3263 u125 125)⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z5031,(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z6230,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,Z2608,Z3524⟩,⟨⟨(R u7 Z714 7),(R Z5407 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u107 Z1805 107),Z6618,(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u126 Z2806 126),Z3787⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4439 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1000 84),(R Z5651 u96 96),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u71 Z2023 71),Z7404,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z330 71),(R (R Z4864 u76 76) u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1191,Z5867,Z1191,Z1191⟩,(R u126 Z2384 126),Z3351⟩,⟨⟨Z551,(R Z5322 u90 90),Z551,Z551⟩,⟨(R u93 Z1595 93),Z6350,(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z2652,Z3620⟩,⟨⟨(R u71 Z751 71),(R Z5440 u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z6754 u28 28),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,Z2838,Z3828⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4531,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1017 84),(R Z5745 u124 124),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u100 Z2075 100),(R Z7578 u28 28),(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z362 71),(R Z4902 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1276 121),Z6002,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u107 Z2444 107),Z3388⟩,⟨⟨(R u93 Z641 93),(R (R Z5366 u90 90) u112 112),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u65 Z1695 65),Z6422,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2677,Z3675⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z5503,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1903,Z6888,Z1903,Z1903⟩,Z2865,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4744 u76 76) u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u86 Z1105 86),(R Z5782 u106 106),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z7752 u28 28),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u65 Z421 65),(R (R Z4981 u96 96) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1373,Z6118,Z1373,Z1373⟩,(R u121 Z2542 121),Z3449⟩,⟨⟨Z682,(R Z5391 u90 90),Z682,Z682⟩,⟨(R u100 Z1750 100),Z6530,(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R (R Z2740 u54 54) u61 61),Z3739⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5610 u96 96) u106 106) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1951,(R Z6972 u28 28),Z1951,Z1951⟩,(R (R Z2900 u54 54) u64 64),Z4079⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4271 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z873,(R (R (R Z5615 u96 96) u106 106) u124 124),Z873,Z873⟩,⟨Z1963,Z7025,Z1963,Z1963⟩,Z2908⟩,⟨⟨(R Z271 u22 22),(R (R Z4749 u76 76) u124 124),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R (R u86 Z1124 86) u94 94),(R (R Z5788 u106 106) u124 124),(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,⟨(R u108 (R u107 Z2223 107) 108),Z7831,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,Z3244⟩,⟨⟨(R u65 Z430 65),(R Z4987 u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1384,Z6150,Z1384,Z1384⟩,(R u121 Z2551 121),Z3488⟩,⟨⟨Z693,(R Z5396 u90 90),Z693,Z693⟩,⟨Z1765,(R Z6550 u28 28),Z1765,Z1765⟩,Z2748,Z3758⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4317 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z943,(R Z5640 u96 96),Z943,Z943⟩,⟨(R u7 Z1996 7),Z7194,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4828 u76 76) u96 96) u106 106),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1161 71),Z5854,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2325,Z3319⟩,⟨⟨Z493,Z5047,Z493,Z493⟩,⟨(R u62 (R u30 Z1513 30) 62),Z6286,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,Z2619,Z3548⟩,⟨⟨(R u7 Z723 7),(R Z5412 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1848 100),Z6650,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u126 Z2815 126),Z3800⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4447 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1005 84),(R Z5713 u106 106),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z2046,Z7415,Z2046,Z2046⟩,Z3018⟩,⟨⟨(R u7 Z335 7),(R (R Z4885 u76 76) u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u86 (R u84 Z1209 84) 86),Z5954,(R u86 (R u84 Z1209 84) 86),(R u86 (R u84 Z1209 84) 86)⟩,Z2405,Z3359⟩,⟨⟨Z599,(R (R (R Z5342 u90 90) u96 96) u106 106),Z599,Z599⟩,⟨Z1614,Z6370,Z1614,Z1614⟩,Z2659,Z3642⟩,⟨⟨Z770,(R Z5462 u124 124),Z770,Z770⟩,⟨(R u108 (R u100 Z1864 100) 108),Z6785,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,Z2853,Z3837⟩⟩,⟨⟨⟨Z141,Z4627,Z141,Z141⟩,⟨(R u84 Z1022 84),Z5751,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u57 Z2093 57),(R Z7592 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u71 Z367 71),(R Z4944 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u30 Z1305 30),Z6026,(R u30 Z1305 30),(R u30 Z1305 30)⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3425⟩,⟨⟨Z654,(R (R Z5371 u90 90) u124 124),Z654,Z654⟩,⟨Z1712,Z6446,Z1712,Z1712⟩,(R u84 Z2696 84),Z3696⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R Z5508 u124 124),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R Z1920 u69 69),Z6893,(R Z1920 u69 69),(R Z1920 u69 69)⟩,Z2873,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4286 u90 90) u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z894 84),(R Z5627 u96 96),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1974,(R Z7072 u28 28),Z1974,Z1974⟩,Z2914⟩,⟨⟨Z288,(R (R Z4788 u76 76) u90 90),Z288,Z288⟩,⟨Z1129,Z5825,Z1129,Z1129⟩,(R u107 Z2228 107),Z3254⟩,⟨⟨Z444,Z5011,Z444,Z444⟩,⟨Z1391,Z6178,Z1391,Z1391⟩,(R (R Z2581 u54 54) u58 58),Z3501⟩,⟨⟨(R Z702 u94 94),(R (R Z5400 u90 90) u112 112),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R Z1790 u36 36) u43 43),Z6570,(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,Z2764,Z3763⟩⟩,⟨⟨⟨Z35,Z4346,Z35,Z35⟩,⟨(R u84 Z950 84),(R Z5644 u96 96),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u71 Z2012 71),Z7200,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u71 Z319 71),(R (R Z4835 u76 76) u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1169 71),(R Z5860 u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2339,Z3326⟩,⟨⟨(R Z518 u43 43),Z5053,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1560,(R Z6310 u28 28),Z1560,Z1560⟩,Z2634,Z3564⟩,⟨⟨(R u71 Z739 71),(R Z5416 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z6686,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,Z2826,Z3806⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4458 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1009 84),Z5728,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R Z2055 u36 36),(R Z7451 u28 28),(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u7 Z339 7),(R Z4890 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u86 (R u84 Z1221 84) 86),Z5970,(R u86 (R u84 Z1221 84) 86),(R u86 (R u84 Z1221 84) 86)⟩,(R Z2426 u43 43),Z3376⟩,⟨⟨(R Z625 u29 29),(R (R Z5347 u90 90) u96 96),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u1 Z1663 1),Z6390,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2663,Z3649⟩,⟨⟨Z776,(R Z5488 u112 112),Z776,Z776⟩,⟨Z1893,Z6791,Z1893,Z1893⟩,Z2857,Z3859⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4683,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u93 (R u86 Z1051 86) 93),(R Z5774 u106 106),(R u93 (R u86 Z1051 86) 93),(R u93 (R u86 Z1051 86) 93)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7676,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R u126 Z3204 126)⟩,⟨⟨Z386,(R Z4948 u90 90),Z386,Z386⟩,⟨(R Z1363 u28 28),Z6058,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u57 Z2509 57),Z3437⟩,⟨⟨(R u30 Z660 30),(R (R Z5376 u90 90) u106 106),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1730,Z6498,Z1730,Z1730⟩,(R u100 Z2704 100),Z3712⟩,⟨⟨(R u1 Z823 1),(R Z5602 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1924,Z6898,Z1924,Z1924⟩,Z2877,(R (R Z3986 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4297 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z906 84),(R Z5631 u96 96),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u7 Z1981 7),Z7079,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2924⟩,⟨⟨(R u86 Z292 86),(R (R Z4793 u76 76) u90 90),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R u7 Z1139 7),Z5832,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u107 Z2241 107),(R Z3259 u125 125)⟩,⟨⟨Z459,(R Z5018 u106 106),Z459,Z459⟩,⟨(R u93 Z1485 93),Z6202,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R (R Z2586 u54 54) u58 58),Z3517⟩,⟨⟨(R u7 Z707 7),(R Z5404 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u107 (R u100 Z1796 100) 107),Z6594,(R u107 (R u100 Z1796 100) 107),(R u107 (R u100 Z1796 100) 107)⟩,(R Z2770 u125 125),Z3780⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4430 u96 96) u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z997 84),(R (R Z5648 u96 96) u124 124),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u71 Z2019 71),(R Z7354 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u71 Z327 71),(R Z4858 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1175 71),(R Z5864 u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R Z2346 u125 125),Z3337⟩,⟨⟨(R Z540 u76 76),(R Z5319 u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u93 Z1591 93),Z6338,(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2646,Z3613⟩,⟨⟨(R u71 Z746 71),(R (R Z5436 u96 96) u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1856 100),(R Z6738 u28 28),(R u100 Z1856 100),(R u100 Z1856 100)⟩,Z2832,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4466 u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1014 84),(R Z5741 u124 124),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u100 Z2068 100),Z7474,(R u100 Z2068 100),(R u100 Z2068 100)⟩,(R u121 (R u107 Z3056 107) 121)⟩,⟨⟨(R u7 Z343 7),(R Z4895 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1239 57),(R Z5990 u28 28),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u107 Z2440 107),Z3384⟩,⟨⟨Z632,(R (R Z5351 u90 90) u96 96),Z632,Z632⟩,⟨(R u65 Z1689 65),(R Z6410 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2667,Z3670⟩,⟨⟨Z780,Z5496,Z780,Z780⟩,⟨Z1899,Z6885,Z1899,Z1899⟩,Z2862,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4727,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u93 (R u86 Z1058 86) 93),(R Z5779 u106 106),(R u93 (R u86 Z1058 86) 93),(R u93 (R u86 Z1058 86) 93)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z7743 u28 28),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3211⟩,⟨⟨(R u1 Z398 1),(R Z4953 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1369,Z6102,Z1369,Z1369⟩,(R u121 Z2535 121),Z3445⟩,⟨⟨(R u30 Z669 30),(R (R (R Z5380 u90 90) u106 106) u124 124),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u100 Z1739 100),Z6514,(R u100 Z1739 100),(R u100 Z1739 100)⟩,Z2719,Z3735⟩,⟨⟨(R u65 Z843 65),(R (R Z5606 u96 96) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1937,Z6941,Z1937,Z1937⟩,Z2888,(R Z4058 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4305 u90 90) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z938 u20 20),(R (R (R Z5636 u96 96) u112 112) u124 124),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1990 7),(R Z7135 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2928⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4797 u76 76) u90 90) u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1146 7),(R Z5844 u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R Z2318 u46 46) u61 61),(R u126 Z3292 126)⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R Z5038 u112 112),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z6238,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,Z2610,Z3525⟩,⟨⟨(R u7 Z716 7),(R Z5408 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u107 Z1808 107),Z6622,(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u126 (R u86 Z2807 86) 126),Z3789⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4442 u96 96) u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1001 84),(R (R Z5652 u96 96) u124 124),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z2030,Z7406,Z2030,Z2030⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z331 71),(R (R Z4865 u76 76) u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1203 u20 20) u22 22),(R Z5868 u124 124),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,(R u126 Z2394 126),Z3352⟩,⟨⟨Z557,(R Z5323 u90 90),Z557,Z557⟩,⟨Z1597,Z6354,Z1597,Z1597⟩,Z2655,Z3632⟩,⟨⟨Z754,(R (R Z5441 u96 96) u124 124),Z754,Z754⟩,⟨(R u100 Z1860 100),Z6761,(R u100 Z1860 100),(R u100 Z1860 100)⟩,Z2843,Z3829⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4567 u106 106),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1018 84),Z5746,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z2080 u112 112),(R Z7588 u28 28),(R Z2080 u112 112),(R Z2080 u112 112)⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R u71 Z363 71),(R Z4937 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1277 121),Z6006,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u107 Z2446 107),Z3390⟩,⟨⟨(R u93 Z644 93),(R Z5367 u90 90),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u65 Z1698 65),Z6426,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2689 u20 20) u36 36),Z3677⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R Z5504 u124 124),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1905,Z6889,Z1905,Z1905⟩,Z2866,Z3875⟩⟩,⟨⟨⟨Z247,(R Z4745 u76 76),Z247,Z247⟩,⟨(R u86 Z1106 86),(R Z5783 u106 106),(R u86 Z1106 86),(R u86 Z1106 86)⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z7753 u28 28),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u65 Z422 65),(R Z4983 u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1374,Z6126,Z1374,Z1374⟩,(R u121 Z2544 121),Z3469⟩,⟨⟨Z683,(R Z5392 u90 90),Z683,Z683⟩,⟨(R u100 Z1751 100),(R Z6534 u28 28),(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R (R Z2741 u54 54) u61 61),Z3750⟩,⟨⟨(R u65 Z851 65),(R (R Z5611 u96 96) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1952,Z6980,Z1952,Z1952⟩,(R (R Z2902 u54 54) u64 64),Z4091⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31372 ok31372)
