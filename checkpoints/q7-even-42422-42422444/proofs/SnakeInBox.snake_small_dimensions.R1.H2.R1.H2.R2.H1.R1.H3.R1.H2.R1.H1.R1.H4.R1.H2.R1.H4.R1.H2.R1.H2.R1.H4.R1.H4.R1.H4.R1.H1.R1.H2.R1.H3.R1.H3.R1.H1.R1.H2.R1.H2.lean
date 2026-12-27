import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s40473 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3359083) (lf 891800694129475616) (lf 155653)) (node (lf 55528894308389) (lf 6715389554328785485864) (lf 55528894308389) (lf 55528894308389)) (node (lf 127008023044291) (lf 1053942375477100598) (lf 127008023044291) (lf 127008023044291)) (node (lf 13282196226605860044840) (lf 1130525562193559572) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 80999653353768227677749252) (lf 7895963151853741735960) (lf 972874283515314224) (lf 80999653353768227677749252)) (node (lf 92919873962120) (lf 1144006672785293352) (lf 92919873962120) (lf 92919873962120)) (node (lf 6375989319) (lf 954875277229064268) (lf 6375989319) (lf 6375989319)) (node (lf 1085498367919390896) (lf 1130507971483648042) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 117108525670533) (lf 9371900836136794882072) (lf 117108525670533) (lf 117108525670533)) (node (lf 3959873587) (lf 9371909854331165917228) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882073) (lf 9150639019429028773972) (lf 66526426882073) (lf 66526426882073)) (node (lf 2007277) (lf 134704670769240) (lf 2007277) (lf 2007277))) (node (node (lf 50031738740763) (lf 8855247889082935050268) (lf 50031738740763) (lf 50031738740763)) (node (lf 1126004372998078618) (lf 9150548929844295155764) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123710025179345) (lf 8855473108646722584676) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244321) (lf 8781343815899115896854) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597587) (lf 3424627) (lf 8191210142822503530532) (lf 1597587)) (node (lf 125906229502117) (lf 8412526037910170271784) (lf 125906229502117) (lf 125906229502117)) (node (lf 118761216065672) (lf 9150620988537844842550) (lf 118761216065672) (lf 118761216065672)) (node (lf 15906726093) (lf 1130534358420930582) (lf 15906726093) (lf 15906726093))) (node (node (lf 253963) (lf 8855211858086892765208) (lf 7969930293024530235454) (lf 253963)) (node (lf 15771984035) (lf 9150666016837537234984) (lf 15771984035) (lf 15771984035)) (node (lf 5839167571) (lf 1080976068271882316) (lf 5839167571) (lf 5839167571)) (node (lf 2056419) (lf 1130517867491098672) (lf 2056419) (lf 2056419))) (node (node (lf 84023517546408279781031942) (lf 8486511163792654336024) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 134152566751396) (lf 8855473077860397006892) (lf 134152566751396) (lf 134152566751396)) (node (lf 136904298930389) (lf 9150593984532266614870) (lf 136904298930389) (lf 136904298930389)) (node (lf 9408965512754617893054) (lf 747672311913824264) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1946378253) (lf 837755298638151708) (lf 1946378253) (lf 1946378253)) (node (lf 4228259873) (lf 8855464075059188760628) (lf 4228259873) (lf 4228259873)) (node (lf 15369789635) (lf 1130480481410842632) (lf 15369789635) (lf 15369789635)) (node (lf 3178801) (lf 7674638250666331865110) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11074084997) (lf 3473791) (lf 7674701312056231444522) (lf 11074084997)) (node (lf 12282306727) (lf 837761895707918376) (lf 12282306727) (lf 12282306727)) (node (lf 15705145547) (lf 8265096210403906191418) (lf 15705145547) (lf 15705145547)) (node (lf 69826438324303) (lf 1130494776672829472) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1812111379) (lf 7527091320773662916632) (lf 972886378143219782) (lf 1812111379)) (node (lf 130303739076749) (lf 8264961094718503436332) (lf 130303739076749) (lf 130303739076749)) (node (lf 1098997070630109380) (lf 9150666036628746534988) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 8523800679) (lf 1130534361105285182) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214797335) (lf 9150666008041444212760) (lf 2214797335) (lf 2214797335)) (node (lf 135802505322647) (lf 8855256909476329340980) (lf 135802505322647) (lf 135802505322647)) (node (lf 745549) (lf 1080987063388209242) (lf 745549) (lf 745549)) (node (lf 3318163) (lf 7969687071156861091852) (lf 3318163) (lf 3318163))) (node (node (lf 4228112411) (lf 8265096193911231774748) (lf 4228112411) (lf 4228112411)) (node (lf 8338874188302428700867) (lf 837769592289312822) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 130307497435301) (lf 1130525561388253192) (lf 130307497435301) (lf 130307497435301)) (node (lf 3162439) (lf 936831192845123606) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9740061023700435124228) (lf 7822122132363240767512) (lf 8191210149419573297200) (lf 9740061023700435124228)) (node (lf 57727112241161) (lf 8486457129393218813992) (lf 57727112241161) (lf 57727112241161)) (node (lf 112713566560397) (lf 9150593969139103825978) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856913457) (lf 1130512369127571492) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 83417800140907063963435012) (lf 9371783742546483036184) (lf 1071975465952804952) (lf 83417800140907063963435012)) (node (lf 1450033) (lf 8265060173910305767468) (lf 1450033) (lf 1450033)) (node (lf 135804250415303) (lf 1144030862041104468) (lf 135804250415303) (lf 135804250415303)) (node (lf 9372063017957162926262) (lf 138001997692998) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 119307280507029) (lf 7822194192156302082076) (lf 119307280507029) (lf 119307280507029)) (node (lf 8120623129) (lf 9371864822732938641460) (lf 8120623129) (lf 8120623129)) (node (lf 105785658223678075989245982) (lf 1144046255204073562) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3260687) (lf 8781623033578455236620) (lf 3260687) (lf 3260687))) (node (node (lf 2617548835) (lf 8634085118581622439964) (lf 2617548835) (lf 2617548835)) (node (lf 14295801989) (lf 8265096208204882935862) (lf 14295801989) (lf 14295801989)) (node (lf 1108016365720846534) (lf 1130517865075179532) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3211615) (lf 7674755346455666966554) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 548871) (lf 3539307) (lf 936836690403262496) (lf 548871)) (node (lf 99517145063587) (lf 8264916056523206393896) (lf 99517145063587) (lf 99517145063587)) (node (lf 13356277897) (lf 8412724203990356328502) (lf 13356277897) (lf 13356277897)) (node (lf 1630363545429098538) (lf 1130488178931875862) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 112710479093893) (lf 8486258962213521129496) (lf 1071953475720249392) (lf 112710479093893)) (node (lf 58827831877675) (lf 8855446054063609479208) (lf 58827831877675) (lf 58827831877675)) (node (lf 62128917192781) (lf 8634031101774372962380) (lf 62128917192781) (lf 62128917192781)) (node (lf 974947) (lf 1130517867088445482) (lf 974947) (lf 974947))) (node (node (lf 7822122132367603810436) (lf 8486466127796380549144) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12148170915) (lf 1053936877918961708) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769369) (lf 9372062998708729348180) (lf 66526963769369) (lf 66526963769369)) (node (lf 1720444884563640414) (lf 138003608305758) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 85232590957988797898440714) (lf 7527091322972686172188) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 4228341815) (lf 1035926877187555380) (lf 4228341815) (lf 4228341815)) (node (lf 123709622460577) (lf 9371999957110039068772) (lf 123709622460577) (lf 123709622460577)) (node (lf 3227943) (lf 7231844335302459260950) (lf 3227943) (lf 3227943)))) (node (node (node (lf 872488965) (lf 3408249) (lf 8781442903887011250214) (lf 872488965)) (node (lf 8412526040113757855906) (lf 9150395800859894513704) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 58829174317131) (lf 9371999931821271629878) (lf 58829174317131) (lf 58829174317131)) (node (lf 16175177901) (lf 1130496975293464602) (lf 16175177901) (lf 16175177901))) (node (node (lf 1140957193) (lf 7527082313574408159256) (lf 8191327250706466537534) (lf 1140957193)) (node (lf 1417261) (lf 6862999537914772619308) (lf 1417261) (lf 1417261)) (node (lf 14430150867) (lf 8486511192379956658252) (lf 14430150867) (lf 14430150867)) (node (lf 1859763) (lf 134701986414640) (lf 1859763) (lf 1859763))) (node (node (lf 118209782145171) (lf 9371954879332323426328) (lf 118209782145171) (lf 118209782145171)) (node (lf 1499191) (lf 9150638997438796218412) (lf 1499191) (lf 1499191)) (node (lf 136903762026649) (lf 8855473100950141190230) (lf 136903762026649) (lf 136903762026649)) (node (lf 17249018097) (lf 7969849198544423469064) (lf 17249018097) (lf 17249018097))) (node (node (lf 88521223397517) (lf 9150422815860589019164) (lf 88521223397517) (lf 88521223397517)) (node (lf 4765294659) (lf 8855473082258443518004) (lf 4765294659) (lf 4765294659)) (node (lf 15504007331) (lf 1130491476527284232) (lf 15504007331) (lf 15504007331)) (node (lf 3375413) (lf 7305766419586253045782) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221601413) (lf 837769590141796359) (lf 7969885246033140170794) (lf 13221601413)) (node (lf 127005875298467) (lf 8855274917277769089064) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388921925) (lf 9150539925943575281722) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203907735787) (lf 1130512368859136032) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12013707411) (lf 8264961083723387158552) (lf 936859780147445834) (lf 12013707411)) (node (lf 1062946280693858444) (lf 8855256905078282829868) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1098997070629994644) (lf 8412679184486756958292) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 7986798647) (lf 1130522266879852612) (lf 7986798647) (lf 7986798647))) (node (node (lf 5972893719) (lf 6641584557038233780252) (lf 5972893719) (lf 5972893719)) (node (lf 1107989974220161174) (lf 837768492777685044) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 794653) (lf 1053967664244621402) (lf 794653) (lf 794653)) (node (lf 3211529) (lf 738667311682322444) (lf 3211529) (lf 3211529))) (node (node (lf 6375858207) (lf 8855392004271011168284) (lf 6375858207) (lf 6375858207)) (node (lf 11953868503918561476612) (lf 8633913996089433210934) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 9003074083391570215076) (lf 1130484879725854732) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293511) (lf 1071939182069088278) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11342520453) (lf 8412417942723020161048) (lf 7674737344151785357360) (lf 11342520453)) (node (lf 3288670217) (lf 8412679160297501147176) (lf 3288670217) (lf 3288670217)) (node (lf 1062963875027697860) (lf 9371972912422530613306) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1657386792662138928) (lf 1130534359360454692) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 99516071190675) (lf 8412634115505134338072) (lf 99516071190675) (lf 99516071190675)) (node (lf 62125695672337) (lf 9150503889449974857772) (lf 62125695672337) (lf 62125695672337)) (node (lf 9076798002144061571270) (lf 8855446078252865290324) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153058410315284696) (lf 1130522267282505802) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 88520954912905) (lf 8855211860285916020764) (lf 88520954912905) (lf 88520954912905)) (node (lf 8120606761) (lf 8412670159695316156468) (lf 8120606761) (lf 8120606761)) (node (lf 17047486687) (lf 9150612004428334268512) (lf 17047486687) (lf 17047486687)) (node (lf 3195157) (lf 765693307493105684) (lf 3195157) (lf 3195157))) (node (node (lf 11476967587) (lf 8486529180390187106332) (lf 11476967587) (lf 11476967587)) (node (lf 125907840311429) (lf 9150539923744552026166) (lf 125907840311429) (lf 125907840311429)) (node (lf 1108016365720617126) (lf 1130534357749841932) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3514795) (lf 7674638256163890004000) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286739) (lf 3375473) (lf 8781623044573571514400) (lf 286739)) (node (lf 125906229436579) (lf 9150359772062875484200) (lf 125906229436579) (lf 125906229436579)) (node (lf 14564335813) (lf 9371954895824997842998) (lf 14564335813) (lf 14564335813)) (node (lf 131407411765419) (lf 1130496975025029142) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 112160656171140) (lf 9371702677753190219800) (lf 7969885257028256448574) (lf 112160656171140)) (node (lf 10994736881380184383498) (lf 9150611973642008690728) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 101553901350691461298487312) (lf 963882476483821644) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2056437) (lf 138000118644778) (lf 2056437) (lf 2056437))) (node (node (lf 1237015) (lf 9371909843336049639448) (lf 1237015) (lf 1237015)) (node (lf 12282388627) (lf 8412724198492798189612) (lf 12282388627) (lf 12282388627)) (node (lf 119311441764505) (lf 1053959967663145046) (lf 119311441764505) (lf 119311441764505)) (node (lf 141304358887615) (lf 5903633718300100444168) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10470252690) (lf 8264961085922410414108) (lf 10470252690) (lf 10470252690)) (node (lf 69823216705567) (lf 1144013269855060020) (lf 69823216705567) (lf 69823216705567)) (node (lf 1153045214564843680) (lf 9371999958209550696550) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3195179) (lf 8781370837496880168982) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1409392645) (lf 3539321) (lf 909818391173873702) (lf 1409392645)) (node (lf 8412526040113757855876) (lf 7896026211044618059816) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 99739700883462732043010058) (lf 7896125300132025040954) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8855504637150434525356) (lf 1130512368456482842) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 2214731785) (lf 8264952076524132401176) (lf 8781650082664010203198) (lf 2214731785)) (node (lf 26941055082509) (lf 810742496966901804) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134419) (lf 9371954907919625748556) (lf 14430134419) (lf 14430134419)) (node (lf 2007269) (lf 1130511271360757822) (lf 2007269) (lf 2007269))) (node (node (lf 117659959230615) (lf 9150611964845915668504) (lf 117659959230615) (lf 117659959230615)) (node (lf 3691307031) (lf 7527091336166825705524) (lf 3691307031) (lf 3691307031)) (node (lf 16711884953) (lf 9150639020528540401750) (lf 16711884953) (lf 16711884953)) (node (lf 3162371) (lf 8781623031379431981064) (lf 3162371) (lf 3162371))) (node (node (lf 87971467575436) (lf 8265060165114212745244) (lf 87971467575436) (lf 87971467575436)) (node (lf 13624713411) (lf 9150639001836842729524) (lf 13624713411) (lf 13624713411)) (node (lf 1876069) (lf 1130500272620437512) (lf 1876069) (lf 1876069)) (node (lf 3522875) (lf 855766399552307222) (lf 3522875) (lf 3522875)))) (node (node (node (lf 7231862348606289805445) (lf 1035945568885194763) (lf 909820590197129258) (lf 7231862348606289805445)) (node (lf 2751782949) (lf 918826689000734760) (lf 2751782949) (lf 2751782949)) (node (lf 42336231399437) (lf 1008908577555562554) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114734831) (lf 1130525562998865952) (lf 17114734831) (lf 17114734831))) (node (node (lf 14161207443) (lf 8855256894083166552088) (lf 1071967769371410506) (lf 14161207443)) (node (lf 1958065) (lf 837764094731173932) (lf 1958065) (lf 1958065)) (node (lf 48934106488855) (lf 9150548947436481200212) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130775) (lf 1103512763743715396) (lf 16712130775) (lf 16712130775))) (node (node (lf 48929945329673) (lf 756690505345335324) (lf 48929945329673) (lf 48929945329673)) (node (lf 450613) (lf 7896125296833490157620) (lf 450613) (lf 450613)) (node (lf 1826911) (lf 1053968763756265562) (lf 1826911) (lf 1826911)) (node (lf 3178765) (lf 792710507210866700) (lf 3178765) (lf 3178765))) (node (node (lf 6509830169) (lf 8855401011470265925660) (lf 6509830169) (lf 6509830169)) (node (lf 15369543875) (lf 918834385582129206) (lf 15369543875) (lf 15369543875)) (node (lf 61029942616103) (lf 1130493675819008012) (lf 61029942616103) (lf 61029942616103)) (node (lf 3260747) (lf 6494019610548032061466) (lf 3260747) (lf 3260747)))) (node (node (node (lf 221195) (lf 9150287705672744402968) (lf 7674755358550294872112) (lf 221195)) (node (lf 89464347790445215167578120) (lf 9150548923247225389096) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 1062963875027648652) (lf 9371981919621785370682) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 132507192107185) (lf 1130512369261789222) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 117110136283283) (lf 7896161310237346398232) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879686313) (lf 8265096202707324796972) (lf 11879686313) (lf 11879686313)) (node (lf 9076798002144061472918) (lf 8855464092651374805076) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140754200461528) (lf 1130534361910591562) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 7969714099905612644488) (lf 7527082315773431414812) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 991257) (lf 9150539922645040398388) (lf 991257) (lf 991257)) (node (lf 6510338129) (lf 9150621011627589025888) (lf 6510338129) (lf 6510338129)) (node (lf 3227927) (lf 8781505944386189901844) (lf 3227927) (lf 3227927))) (node (node (lf 15235080355) (lf 8634112140179386712092) (lf 15235080355) (lf 15235080355)) (node (lf 56630687883331) (lf 8486466144289054965814) (lf 56630687883331) (lf 56630687883331)) (node (lf 57731273498665) (lf 1130493676355878932) (lf 57731273498665) (lf 57731273498665)) (node (lf 3457381) (lf 8781442900588476366880) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 747687705076613156) (lf 1204357)) (node (lf 99517145063557) (lf 7822230227550390878248) (lf 99517145063557) (lf 99517145063557)) (node (lf 118761216065732) (lf 9150611981338590085174) (lf 118761216065732) (lf 118761216065732)) (node (lf 9224435015574619766954) (lf 1130514567211335702) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 139275) (lf 7895981166252251250712) (lf 7674755366246876266558) (lf 139275)) (node (lf 102815948431523) (lf 9371981909726180720680) (lf 102815948431523) (lf 102815948431523)) (node (lf 132506252353741) (lf 1008918473160212556) (lf 132506252353741) (lf 132506252353741)) (node (lf 2056439) (lf 1130511270421233712) (lf 2056439) (lf 2056439))) (node (node (lf 84022336846697872777953286) (lf 1080947480969560088) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3557187621) (lf 9371954890327439704108) (lf 3557187621) (lf 3557187621)) (node (lf 16711885015) (lf 8412724221582542372950) (lf 16711885015) (lf 16711885015)) (node (lf 9445881521099734106334) (lf 7969714090555602108424) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1286173) (lf 9150404801462079504412) (lf 1286173) (lf 1286173)) (node (lf 17114325175) (lf 8855446060660679245876) (lf 17114325175) (lf 17114325175)) (node (lf 7181475939) (lf 9150666053121420951658) (lf 7181475939) (lf 7181475939)) (node (lf 3375405) (lf 7674611229068567592982) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4630683653) (lf 3359103) (lf 7674638261661448142890) (lf 4630683653)) (node (lf 10847144912192706764806) (lf 8486322021404397453352) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 129206375243971) (lf 9150503897146556252218) (lf 129206375243971) (lf 129206375243971)) (node (lf 62129856929871) (lf 1130525562596212762) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 5436088337) (lf 8855247886883911794712) (lf 7969903275824812474438) (lf 5436088337)) (node (lf 97318390292645) (lf 9150395803058917769260) (lf 97318390292645) (lf 97318390292645)) (node (lf 5704818709) (lf 8634112166567665778764) (lf 5704818709) (lf 5704818709)) (node (lf 8523817079) (lf 1130522266477199422) (lf 8523817079) (lf 8523817079))) (node (node (lf 13745439023113) (lf 9371981900930087698456) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015642841239) (lf 8264961099116549947444) (lf 105015642841239) (lf 105015642841239)) (node (lf 6107521051) (lf 9372062999808240975958) (lf 6107521051) (lf 6107521051)) (node (lf 3252619) (lf 6493929530858903093260) (lf 3252619) (lf 3252619))) (node (node (lf 2214846487) (lf 8855355975473992138780) (lf 2214846487) (lf 2214846487)) (node (lf 14161600707) (lf 9372062981116543303732) (lf 14161600707) (lf 14161600707)) (node (lf 1603336999258325028) (lf 1130514566271811592) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3547567) (lf 891795196571336726) (lf 3547567) (lf 3547567)))) (node (node (node (lf 581639) (lf 6198808653873847435288) (lf 1071950177185366058) (lf 581639)) (node (lf 26940786663433) (lf 9150503887250951602216) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912724082885) (lf 1080966172667232314) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114718439) (lf 1130496975964553252) (lf 17114718439) (lf 17114718439))) (node (node (lf 29139004497941) (lf 7896044216647034552344) (lf 8781650092559614853200) (lf 29139004497941)) (node (lf 1564839) (lf 9371783753541599313964) (lf 1564839) (lf 1564839)) (node (lf 103367511405016791359471638) (lf 1035944469373599828) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17114783927) (lf 1130517868967493702) (lf 17114783927) (lf 17114783927))) (node (node (lf 5972959257) (lf 8855193845887406506012) (lf 5972959257) (lf 5972959257)) (node (lf 450601) (lf 8486421107193269551156) (lf 450601) (lf 450601)) (node (lf 69825498701855) (lf 1080992560946430042) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326221) (lf 882782499758440460) (lf 3326221) (lf 3326221))) (node (node (lf 15033704604) (lf 1080949679992815644) (lf 15033704604) (lf 15033704604)) (node (lf 14295867589) (lf 9150503894947532996662) (lf 14295867589) (lf 14295867589)) (node (lf 108203214782563847118798886) (lf 1130507969470382092) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244369) (lf 8191210137324945391642) (lf 3244369) (lf 3244369)))) (node (node (node (lf 24740152582149) (lf 6715371531134182948888) (lf 8191291214212866113584) (lf 24740152582149)) (node (lf 97318121808009) (lf 1035920280117788712) (lf 97318121808009) (lf 97318121808009)) (node (lf 7449747535) (lf 9150666026733141884986) (lf 7449747535) (lf 7449747535)) (node (lf 132507057660081) (lf 1130525563401519142) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 99516071190661) (lf 8486457120597125791768) (lf 99516071190661) (lf 99516071190661)) (node (lf 131953275011240) (lf 9371900847131911159852) (lf 131953275011240) (lf 131953275011240)) (node (lf 66526426882133) (lf 8855473099850629562452) (lf 66526426882133) (lf 66526426882133)) (node (lf 2105595) (lf 138002668781648) (lf 2105595) (lf 2105595))) (node (node (lf 972865490711117960) (lf 8264952078723155656732) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1414164371814629402) (lf 8412679166894570913844) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6510288977) (lf 9371999954911015813216) (lf 6510288977) (lf 6510288977)) (node (lf 3195163) (lf 972858890352525332) (lf 3195163) (lf 3195163))) (node (node (lf 1351717) (lf 9150638988642703196188) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768159698950) (lf 9371909859828724056118) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642341) (lf 1130507970007253012) (lf 66528037642341) (lf 66528037642341)) (node (lf 3424615) (lf 8191210140623480274976) (lf 3424615) (lf 3424615)))))) (node (node (node (node (node (lf 286725) (lf 3391851) (lf 7674755349754201849888) (lf 286725)) (node (lf 55528894341157) (lf 7527046293573482151976) (lf 55528894341157) (lf 55528894341157)) (node (lf 126458200121538) (lf 1080963973643976758) (lf 126458200121538) (lf 126458200121538)) (node (lf 1925227) (lf 134700107366420) (lf 1925227) (lf 1925227))) (node (node (lf 81000833945388945089052676) (lf 756688306322079768) (lf 8781623053369664536624) (lf 81000833945388945089052676)) (node (lf 96768366002312) (lf 8412724196293774934056) (lf 96768366002312) (lf 96768366002312)) (node (lf 7449731143) (lf 8265096220299510841420) (lf 7449731143) (lf 7449731143)) (node (lf 9445818464107209818288) (lf 1130511270018580522) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 117110136348821) (lf 963853889181499416) (lf 117110136348821) (lf 117110136348821)) (node (lf 3959840787) (lf 1008900880974168108) (lf 3959840787) (lf 3959840787)) (node (lf 66526963769429) (lf 9371999948313946046548) (lf 66526963769429) (lf 66526963769429)) (node (lf 140754267570412) (lf 138003205652568) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 85231410240267290920763402) (lf 9150395794262824747036) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1126002723126591642) (lf 9371909858729212428340) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 123710025179297) (lf 9150621013826612281444) (lf 123710025179297) (lf 123710025179297)) (node (lf 3195173) (lf 6272613643467817746454) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597603) (lf 3539315) (lf 972867686445547556) (lf 1597603)) (node (lf 125905692565637) (lf 8486313014205142695976) (lf 125905692565637) (lf 125905692565637)) (node (lf 118761216049288) (lf 9371981917422762115126) (lf 118761216049288) (lf 118761216049288)) (node (lf 15906726061) (lf 1130491477735243802) (lf 15906726061) (lf 15906726061))) (node (node (lf 253959) (lf 9150359763266782461976) (lf 8191291221909447508030) (lf 253959)) (node (lf 15772115115) (lf 9372026945722454507560) (lf 15772115115) (lf 15772115115)) (node (lf 6107603027) (lf 1117004865827717196) (lf 6107603027) (lf 6107603027)) (node (lf 2056403) (lf 1103500667773452336) (lf 2056403) (lf 2056403))) (node (node (lf 100615582834835) (lf 8634085116382599184408) (lf 100615582834835) (lf 100615582834835)) (node (lf 134152566751380) (lf 9150620983040286703660) (lf 134152566751380) (lf 134152566751380)) (node (lf 123709622493337) (lf 9371954913417183887446) (lf 123709622493337) (lf 123709622493337)) (node (lf 17249067257) (lf 8781397851398063046664) (lf 17249067257) (lf 17249067257))) (node (node (lf 18143888187405) (lf 8264979100320919928860) (lf 18143888187405) (lf 18143888187405)) (node (lf 401441) (lf 9150611980239078457396) (lf 401441) (lf 401441)) (node (lf 15369789603) (lf 1130484879457419272) (lf 15369789603) (lf 15369789603)) (node (lf 3211569) (lf 792716004769005590) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221568645) (lf 3506559) (lf 7969849217236121141290) (lf 13221568645)) (node (lf 15503532199) (lf 8264979106917989695528) (lf 15503532199) (lf 15503532199)) (node (lf 128656552321218) (lf 8412670162993851039802) (lf 128656552321218) (lf 128656552321218)) (node (lf 13503521126143666995278) (lf 1130496975696117792) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 1812127763) (lf 7822239225953552613400) (lf 8781623065464292442182) (lf 1812127763)) (node (lf 1062946280693907620) (lf 8412535047308448284716) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1098997070630109332) (lf 9372062994310682837068) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 8523800663) (lf 1130512371275055172) (lf 8523800663) (lf 8523800663))) (node (node (lf 48930482233367) (lf 9372026936926361485336) (lf 48930482233367) (lf 48930482233367)) (node (lf 135801968320663) (lf 9150404814656219037748) (lf 135801968320663) (lf 135801968320663)) (node (lf 745501) (lf 1117015860944044122) (lf 745501) (lf 745501)) (node (lf 3350935) (lf 7969714092754625363980) (lf 3350935) (lf 3350935))) (node (node (lf 6375596059) (lf 8412670146501176623132) (lf 6375596059) (lf 6375596059)) (node (lf 1613893) (lf 8264979114614571089974) (lf 1613893) (lf 1613893)) (node (lf 1099008066820260036) (lf 134699302060040) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3211591) (lf 8781587010278994346006) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9740061028098951421958) (lf 7895909108658213191704) (lf 855780693203468336) (lf 9740061028098951421958)) (node (lf 3288670245) (lf 8634031081983163662376) (lf 3288670245) (lf 3288670245)) (node (lf 130305886871693) (lf 9371954898024021098554) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856716849) (lf 1130514568150859812) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 83418980840614172431630340) (lf 7822338305145354944536) (lf 1071978764487688286) (lf 83418980840614172431630340)) (node (lf 3288703017) (lf 8412634126500250615852) (lf 3288703017) (lf 3288703017)) (node (lf 119311441649815) (lf 8412724220483030745172) (lf 119311441649815) (lf 119311441649815)) (node (lf 2039929) (lf 1130534361642156102) (lf 2039929) (lf 2039929))) (node (node (lf 88520954929289) (lf 774704903854850076) (lf 88520954929289) (lf 88520954929289)) (node (lf 434217) (lf 7896161325630509187124) (lf 434217) (lf 434217)) (node (lf 140202833862871) (lf 1144050653250650202) (lf 140202833862871) (lf 140202833862871)) (node (lf 3293455) (lf 1071933684510949388) (lf 3293455) (lf 3293455))) (node (node (lf 2885984291) (lf 8855446047466539712540) (lf 2885984291) (lf 2885984291)) (node (lf 15369543813) (lf 8412670160794827784246) (lf 15369543813) (lf 15369543813)) (node (lf 1108016365720846502) (lf 1130525561656688652) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3277151) (lf 7969930273233320935450) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 155659) (lf 3244399) (lf 8781587015776552484896) (lf 155659)) (node (lf 125905424130211) (lf 8412490009113151242280) (lf 125905424130211) (lf 125905424130211)) (node (lf 14564335815) (lf 8634085132875273601078) (lf 14564335815) (lf 14564335815)) (node (lf 1630363545428901930) (lf 1130491477466808342) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 112711552835717) (lf 8633832914803465977880) (lf 8191237178713918963774) (lf 112711552835717)) (node (lf 58827831861283) (lf 9150593959243499175976) (lf 58827831861283) (lf 58827831861283)) (node (lf 12396716473473078771788) (lf 8855392030659290234956) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 974899) (lf 1130522265135022122) (lf 974899) (lf 974899))) (node (node (lf 7822230218758660702340) (lf 8634040080386325397528) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12148170899) (lf 1080958476085837868) (lf 12148170899) (lf 12148170899)) (node (lf 123709622509781) (lf 1008923970718351446) (lf 123709622509781) (lf 123709622509781)) (node (lf 1720444884563640382) (lf 1130534363252768862) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 85232590957989897410068490) (lf 7822239228152575868956) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8523341883) (lf 1053941275965472820) (lf 8523341883) (lf 8523341883)) (node (lf 1153045214564909264) (lf 9150666049822886068324) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3260711) (lf 7305631311597431685142) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1409359877) (lf 3424633) (lf 7969849215037097885734) (lf 1409359877)) (node (lf 8412490009117514285188) (lf 9371756729744811786280) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 58829979623499) (lf 9150666024534118629430) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906676941) (lf 1130500273828397082) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214731789) (lf 7822230218754297856024) (lf 972881980096708670) (lf 2214731789)) (node (lf 26941055131685) (lf 7527082324569524437036) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916739) (lf 8634085144969901506636) (lf 14295916739) (lf 14295916739)) (node (lf 1728691) (lf 138000521297968) (lf 1728691) (lf 1728691))) (node (node (lf 100065759912082) (lf 8486529178191163850776) (lf 100065759912082) (lf 100065759912082)) (node (lf 3691405351) (lf 9371999926323713490988) (lf 3691405351) (lf 3691405351)) (node (lf 16711950553) (lf 9150621006130030886998) (lf 16711950553) (lf 16711950553)) (node (lf 17249018081) (lf 8191210127429340741640) (lf 17249018081) (lf 17249018081))) (node (node (lf 86322065875085) (lf 9371783744745506291740) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033730115) (lf 9150620987438333214772) (lf 5033730115) (lf 5033730115)) (node (lf 15772442819) (lf 1130493675550572552) (lf 15772442819) (lf 15772442819)) (node (lf 3359035) (lf 7674701301061115166742) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074183301) (lf 918836583665713159) (lf 891806191687614506) (lf 11074183301)) (node (lf 15503646887) (lf 9150422822457658785832) (lf 15503646887) (lf 15503646887)) (node (lf 5436448843) (lf 9371900854828492554298) (lf 5436448843) (lf 5436448843)) (node (lf 16175194347) (lf 1130514567882424352) (lf 16175194347) (lf 16175194347))) (node (node (lf 14161191059) (lf 8412535036313332006936) (lf 8781587038866296668234) (lf 14161191059)) (node (lf 1450155) (lf 9150404810258172526636) (lf 1450155) (lf 1450155)) (node (lf 1761367) (lf 8486466160781729382484) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 1130525565414785092) (lf 7986667575) (lf 7986667575))) (node (node (lf 18143619751945) (lf 6715371533333206204444) (lf 18143619751945) (lf 18143619751945)) (node (lf 1107986125593821334) (lf 8264979113515059462196) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 696397) (lf 1080989262411497562) (lf 696397) (lf 696397)) (node (lf 3227913) (lf 765688909446594572) (lf 3227913) (lf 3227913))) (node (node (lf 1318945) (lf 9150539909450900865052) (lf 1318945) (lf 1318945)) (node (lf 11953940561512599404548) (lf 9150422830154240180278) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1099008066820014244) (lf 1130485979237498892) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3342663) (lf 7010483408616565243930) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11342651529) (lf 8486204919017992585240) (lf 7969885249331675054128) (lf 11342651529)) (node (lf 7046832169) (lf 8486466136592473571368) (lf 7046832169) (lf 7046832169)) (node (lf 936861435992506508) (lf 8634112156672061128762) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1657386792661942320) (lf 1130496976098770982) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 117108257235091) (lf 8486421091800106762264) (lf 117108257235091) (lf 117108257235091)) (node (lf 7583703081) (lf 9371864818334892130348) (lf 7583703081) (lf 7583703081)) (node (lf 8191327264458147414166) (lf 9150593983432754987092) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140754200477940) (lf 1130525565817438282) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 119307280490633) (lf 9150359765465805717532) (lf 119307280490633) (lf 119307280490633)) (node (lf 8120606745) (lf 8486457135990288580660) (lf 8120606745) (lf 8120606745)) (node (lf 139653010940118) (lf 9371972933313251541088) (lf 139653010940118) (lf 139653010940118)) (node (lf 3227925) (lf 7674638249566820237332) (lf 3227925) (lf 3227925))) (node (node (lf 12013838499) (lf 8855464061865049227292) (lf 12013838499) (lf 12013838499)) (node (lf 125908377182341) (lf 9371900852629469298742) (lf 125908377182341) (lf 125908377182341)) (node (lf 9076870067985174806694) (lf 1130485979774369812) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375461) (lf 7969786161343779700768) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 548883) (lf 3408241) (lf 8781650066171335786528) (lf 548883)) (node (lf 99517413531813) (lf 9371720700947792756776) (lf 99517413531813) (lf 99517413531813)) (node (lf 14027366537) (lf 8486529194683838267446) (lf 14027366537) (lf 14027366537)) (node (lf 129207851638955) (lf 1130500273559961622) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 112161729912964) (lf 6641602569237720039448) (lf 8191246185913173721150) (lf 112161729912964)) (node (lf 10994736881380117200906) (lf 8634112146776456478760) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12396716473473078771728) (lf 8486466156383682871372) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2007267) (lf 1130534359763107882) (lf 2007267) (lf 2007267))) (node (node (lf 30238247673875) (lf 1008889885857890328) (lf 30238247673875) (lf 30238247673875)) (node (lf 12550824099) (lf 8634085127377715462188) (lf 12550824099) (lf 12550824099)) (node (lf 15101272279) (lf 1080981565830021206) (lf 15101272279) (lf 15101272279)) (node (lf 140204310388959) (lf 7010438362724686807048) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 12483526811) (lf 8412535038512355262492) (lf 12483526811) (lf 12483526811)) (node (lf 12819325111) (lf 8412724202890844700724) (lf 12819325111) (lf 12819325111)) (node (lf 1153045214162190496) (lf 9150666050922397696102) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3244331) (lf 7969741119849947774998) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483134469) (lf 3187075) (lf 8781587019075087368230) (lf 2483134469)) (node (lf 1368103) (lf 819747497198403624) (lf 1368103) (lf 1368103)) (node (lf 99740291179273090748661770) (lf 918836584605384762) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1957999) (lf 1130514567479771162) (lf 1957999) (lf 1957999))) (node (node (lf 3288473609) (lf 8412526029114077249560) (lf 1071961172301643838) (lf 3288473609)) (node (lf 1351106279510458404) (lf 8264952087519248678956) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 963886882651390098) (lf 8486529206778466173004) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2007253) (lf 1130512370872401982) (lf 2007253) (lf 2007253))) (node (node (lf 117659959222418) (lf 8634112137980363456536) (lf 117659959222418) (lf 117659959222418)) (node (lf 34638307680295) (lf 7822239241346715402292) (lf 34638307680295) (lf 34638307680295)) (node (lf 9150593986187843240088) (lf 9371999949413457674326) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 3187075) (lf 1071931485487693832) (lf 3187075) (lf 3187075))) (node (node (lf 86321998758028) (lf 8412634117704157593628) (lf 86321998758028) (lf 86321998758028)) (node (lf 14161584323) (lf 9371999930721760002100) (lf 14161584323) (lf 14161584323)) (node (lf 57731139018789) (lf 1130507969201946632) (lf 57731139018789) (lf 57731139018789)) (node (lf 3350935) (lf 8781505945485701529622) (lf 3350935) (lf 3350935)))) (node (node (node (lf 73735) (lf 1080990361923141643) (lf 972870984980430890) (lf 73735)) (node (lf 22542605918217) (lf 8265060171711282511912) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436448837) (lf 1026922976333479994) (lf 5436448837) (lf 5436448837)) (node (lf 140203773485287) (lf 137999447556128) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 14161240211) (lf 9150404799263056248856) (lf 972891875701358672) (lf 14161240211)) (node (lf 1400999) (lf 8412553061706957799468) (lf 1400999) (lf 1400999)) (node (lf 52232641372183) (lf 9371909876321398472788) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130743) (lf 1130534361507938372) (lf 16712130743) (lf 16712130743))) (node (node (lf 5972893717) (lf 8264898035527627112476) (lf 5972893717) (lf 5972893717)) (node (lf 3691421737) (lf 918833286070501428) (lf 3691421737) (lf 3691421737)) (node (lf 53332690034775) (lf 1080990361923141722) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195149) (lf 8191210129628363997196) (lf 3195149) (lf 3195149))) (node (node (lf 87046200935750735069642768) (lf 1008892084881145884) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 117111747289283) (lf 8265060179407863906358) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731273252903) (lf 1130494775330652172) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342667) (lf 765696606027989018) (lf 3342667) (lf 3342667)))) (node (node (node (lf 352267) (lf 9371648634557661675544) (lf 7969903263730184568880) (lf 352267)) (node (lf 97318121824421) (lf 9371909852132142661672) (lf 97318121824421) (lf 97318121824421)) (node (lf 5436465227) (lf 8855491099955487916090) (lf 5436465227) (lf 5436465227)) (node (lf 141303419363537) (lf 1130514568285077542) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 86321931657349) (lf 954846689926742040) (lf 86321931657349) (lf 86321931657349)) (node (lf 16174686381) (lf 8412670155297269645356) (lf 16174686381) (lf 16174686381)) (node (lf 9076798001593970114710) (lf 9150611997831264501844) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2089211) (lf 1130522267685158992) (lf 2089211) (lf 2089211))) (node (node (lf 972865490711134356) (lf 7822230220953321111580) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 8120508441) (lf 9371900851529957670964) (lf 8120508441) (lf 8120508441)) (node (lf 53332690018385) (lf 9371981940512506298464) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277079) (lf 891794097059708948) (lf 3277079) (lf 3277079))) (node (node (lf 12013887651) (lf 8855473069064303984668) (lf 12013887651) (lf 12013887651)) (node (lf 12027664488512300269574) (lf 8634040096878999814198) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 66528037642343) (lf 1130494775867523092) (lf 66528037642343) (lf 66528037642343)) (node (lf 3539301) (lf 7305766425083811184672) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1335429) (lf 3539313) (lf 765702103586127908) (lf 1335429)) (node (lf 125906229469349) (lf 7896017203845363302440) (lf 125906229469349) (lf 125906229469349)) (node (lf 972891882010476680) (lf 9371972910223507357750) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 9224444022773874507946) (lf 1130517865746268182) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 139271) (lf 774702704831594520) (lf 7969903271426765963326) (lf 139271)) (node (lf 129204227498147) (lf 8855491090059883266088) (lf 129204227498147) (lf 129204227498147)) (node (lf 16175079633) (lf 1026932871938129996) (lf 16175079633) (lf 16175079633)) (node (lf 2023651) (lf 1130512369932877872) (lf 2023651) (lf 2023651))) (node (node (lf 84023517438318590189256710) (lf 1116976278525394968) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3557072917) (lf 8855464070661142249516) (lf 3557072917) (lf 3557072917)) (node (lf 14564384921) (lf 8486511197877514797142) (lf 14564384921) (lf 14564384921)) (node (lf 9445881521099734106302) (lf 6272640657369000624136) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 18143888236565) (lf 9371765730346996776988) (lf 18143888236565) (lf 18143888236565)) (node (lf 139650796044470) (lf 9150593965840568942644) (lf 139650796044470) (lf 139650796044470)) (node (lf 7181492323) (lf 9372026982006338224234) (lf 7181492323) (lf 7181492323)) (node (lf 3391789) (lf 765694407004733462) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630814725) (lf 3383707) (lf 7969786166841337839658) (lf 4630814725)) (node (lf 10847144912192639614982) (lf 8633895973994342301736) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 128656552321218) (lf 9371864826031473524794) (lf 128656552321218) (lf 128656552321218)) (node (lf 69826572574823) (lf 137999044902938) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5436219409) (lf 9150395792063801491480) (lf 909835983359918150) (lf 5436219409)) (node (lf 97318390292621) (lf 9371756731943835041836) (lf 97318390292621) (lf 97318390292621)) (node (lf 119311307530389) (lf 8855473095452583051340) (lf 119311307530389) (lf 119311307530389)) (node (lf 8121147495) (lf 1130525565012131902) (lf 8121147495) (lf 8121147495))) (node (node (lf 1677910037) (lf 8855491081263790243864) (lf 1677910037) (lf 1677910037)) (node (lf 100617327796375) (lf 8412535051706494795828) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232909840411) (lf 1026943867054456922) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260675) (lf 8781325796003048243212) (lf 3260675) (lf 3260675))) (node (node (lf 4228128799) (lf 9150503880653881835548) (lf 4228128799) (lf 4228128799)) (node (lf 15235342531) (lf 7527109351664846848054) (lf 15235342531) (lf 15235342531)) (node (lf 1603338648727093284) (lf 1103496267042521096) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3178821) (lf 7674755344256643710998) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1122313) (lf 6346382606463792283672) (lf 7305766433879904206896) (lf 1122313)) (node (lf 57727649128487) (lf 954855486019764264) (lf 57727649128487) (lf 57727649128487)) (node (lf 130306155323595) (lf 1116994970223067194) (lf 130306155323595) (lf 130306155323595)) (node (lf 1144046262788374758) (lf 1130500274499485732) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 46731190542357) (lf 837753099614896152) (lf 1071971067906293840) (lf 46731190542357)) (node (lf 1958055) (lf 7822338316140471222316) (lf 1958055) (lf 1958055)) (node (lf 119311441748167) (lf 1053958868151517268) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577781975) (lf 1130522267014070342) (lf 16577781975) (lf 16577781975))) (node (node (lf 5972893705) (lf 9150341751067296202780) (lf 5972893705) (lf 5972893705)) (node (lf 450585) (lf 8633995059783214399540) (lf 450585) (lf 450585)) (node (lf 69825364451415) (lf 1117021358502264922) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162383) (lf 891789699013197836) (lf 3162383) (lf 3162383))) (node (node (lf 15033704600) (lf 1116978477548650524) (lf 15033704600) (lf 15033704600)) (node (lf 15369609413) (lf 9371864823832450269238) (lf 15369609413) (lf 15369609413)) (node (lf 127008828350631) (lf 1130512367516958732) (lf 127008828350631) (lf 127008828350631)) (node (lf 3342673) (lf 855768598575562778) (lf 3342673) (lf 3342673)))) (node (node (node (lf 42333143965709) (lf 6862945483724127797272) (lf 936845486496284720) (lf 42333143965709)) (node (lf 792726454291169416) (lf 1053934678895706152) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 5302214727) (lf 9372026955618059157562) (lf 5302214727) (lf 5302214727)) (node (lf 141303419117745) (lf 137999850209318) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 117108257235077) (lf 8634031073187070640152) (lf 117108257235077) (lf 117108257235077)) (node (lf 1466419) (lf 963864884297777196) (lf 1466419) (lf 1466419)) (node (lf 48934106603545) (lf 9150621005030519259220) (lf 48934106603545) (lf 48934106603545)) (node (lf 2056429) (lf 1103512764549021776) (lf 2056429) (lf 2056429))) (node (node (lf 1269787) (lf 8412526031313100505116) (lf 1269787) (lf 1269787)) (node (lf 1414164371814563866) (lf 8486466143189543338036) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6510223393) (lf 9150666047623862812768) (lf 6510223393) (lf 6510223393)) (node (lf 3244315) (lf 1071938082557460500) (lf 3244315) (lf 3244315))) (node (node (lf 55528088969251) (lf 9150666010240467468316) (lf 55528088969251) (lf 55528088969251)) (node (lf 14430036163) (lf 1008906378532306998) (lf 14430036163) (lf 14430036163)) (node (lf 62129454227497) (lf 1130512368053829652) (lf 62129454227497) (lf 62129454227497)) (node (lf 3457383) (lf 855771897110446112) (lf 3457383) (lf 3457383)))))) (node (node (node (node (node (lf 548869) (lf 3441003) (lf 7969903254934091546656) (lf 548869)) (node (lf 88255274378863047984037892) (lf 7822194198753371848744) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14027382981) (lf 1116992771199811638) (lf 14027382981) (lf 14027382981)) (node (lf 61030076604459) (lf 137998642249748) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81000834017446539126980612) (lf 8264898033328603856920) (lf 999895881279586352) (lf 81000834017446539126980612)) (node (lf 96768365985928) (lf 8486511172588747358248) (lf 96768365985928) (lf 96768365985928)) (node (lf 7449862223) (lf 8412670172889455689804) (lf 7449862223) (lf 7449862223)) (node (lf 1153054011731607728) (lf 1130512369530224682) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 117110136283269) (lf 8265105198911463276568) (lf 117110136283269) (lf 117110136283269)) (node (lf 12282405043) (lf 1026915279752085548) (lf 12282405043) (lf 12282405043)) (node (lf 53332287332377) (lf 9150666041026793046100) (lf 53332287332377) (lf 53332287332377)) (node (lf 2089087) (lf 1103512765085892696) (lf 2089087) (lf 2089087))) (node (node (lf 85232590831888008332066826) (lf 9371756723147742019612) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9224227823600260169882) (lf 1008905279020679220) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 141302345490641) (lf 9371981942711529554020) (lf 141302345490641) (lf 141302345490641)) (node (lf 3162407) (lf 6493974572352735019030) (lf 3162407) (lf 3162407)))) (node (node (node (lf 106663500726404) (lf 3252619) (lf 765703203097755686) (lf 106663500726404)) (node (lf 125906229436549) (lf 8633886966795087544360) (lf 125906229436549) (lf 125906229436549)) (node (lf 1663051) (lf 8855491097756464660534) (lf 1663051) (lf 1663051)) (node (lf 16175177957) (lf 1130493676758532122) (lf 16175177957) (lf 16175177957))) (node (node (lf 647199) (lf 9371720692151699734552) (lf 936853183077679166) (lf 647199)) (node (lf 129205167022243) (lf 9372062974519473537064) (lf 129205167022243) (lf 129205167022243)) (node (lf 5704933395) (lf 1144026463994593356) (lf 5704933395) (lf 5704933395)) (node (lf 2056371) (lf 1130522265537675312) (lf 2056371) (lf 2056371))) (node (node (lf 118207768879251) (lf 8855446045267516456984) (lf 118207768879251) (lf 118207768879251)) (node (lf 1098977826827436180) (lf 9371981911925203976236) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16711885013) (lf 8486529212276024311894) (lf 16711885013) (lf 16711885013)) (node (lf 17249067249) (lf 765686710423339016) (lf 17249067249) (lf 17249067249))) (node (node (lf 2214830093) (lf 8633913981795782049820) (lf 2214830093) (lf 2214830093)) (node (lf 175926021586976) (lf 9371972909123995729972) (lf 175926021586976) (lf 175926021586976)) (node (lf 15772475619) (lf 1130485978969063432) (lf 15772475619) (lf 15772475619)) (node (lf 3244337) (lf 8781442895090918227990) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10000375941) (lf 3539327) (lf 8191210146121038413866) (lf 10000375941)) (node (lf 127005875314855) (lf 8486340035802906968104) (lf 127005875314855) (lf 127005875314855)) (node (lf 15705137346) (lf 8486457139288823463994) (lf 15705137346) (lf 15705137346)) (node (lf 13503584177088541540430) (lf 1130500274231050272) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 10134659219) (lf 7896026202248525037592) (lf 1071965570348154950) (lf 10134659219)) (node (lf 1062946280693907596) (lf 8486322023603420708908) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9002984002601856041108) (lf 963886874530332756) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523800631) (lf 1130517868833275972) (lf 8523800631) (lf 8523800631))) (node (node (lf 1677910025) (lf 9372062965723380514840) (lf 1677910025) (lf 1677910025)) (node (lf 855784546461073558) (lf 9371765743541136310324) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 794709) (lf 1144037459110920282) (lf 794709) (lf 794709)) (node (lf 3482023) (lf 720652913172807692) (lf 3482023) (lf 3482023))) (node (node (lf 4228112407) (lf 8486457122796149047324) (lf 4228112407) (lf 4228112407)) (node (lf 55531042021443) (lf 8412553067204515938358) (lf 55531042021443) (lf 55531042021443)) (node (lf 1099008066820260004) (lf 137997836943368) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3227975) (lf 972859989864153110) (lf 3227975) (lf 3227975)))) (node (node (node (lf 92919001325701) (lf 702645110793535512) (lf 8781505959779352690736) (lf 92919001325701)) (node (lf 26940786647049) (lf 8855392010868080934952) (lf 26940786647049) (lf 26940786647049)) (node (lf 130306155323589) (lf 8634103149472806371386) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129454063665) (lf 1103496268921569316) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 83418980840616371454885892) (lf 918817892907712536) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 62125695672361) (lf 8486421102795223040044) (lf 62125695672361) (lf 62125695672361)) (node (lf 122609976631495) (lf 8486511196778003169364) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121032793) (lf 1103496271471706186) (lf 8121032793) (lf 8121032793))) (node (node (lf 119307817394327) (lf 8412490002516081475612) (lf 119307817394327) (lf 119307817394327)) (node (lf 434201) (lf 954862083089530932) (lf 434201) (lf 434201)) (node (lf 15034212566) (lf 8486529217773582450784) (lf 15034212566) (lf 15034212566)) (node (lf 3326223) (lf 7969687075554907602964) (lf 3326223) (lf 3326223))) (node (node (lf 2886000675) (lf 9150593952646429409308) (lf 2886000675) (lf 2886000675)) (node (lf 125908377247941) (lf 8634031089679745056822) (lf 125908377247941) (lf 125908377247941)) (node (lf 1071983720075411622) (lf 134699570495500) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3318163) (lf 972862188887408666) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 286731) (lf 3285391) (lf 8191327234213792120864) (lf 286731)) (node (lf 99517413499043) (lf 8633850937998068514856) (lf 99517413499043) (lf 99517413499043)) (node (lf 14027382921) (lf 8855446061760190873654) (lf 14027382921) (lf 14027382921)) (node (lf 1630361895557480490) (lf 1130493676490096662) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 112711552966797) (lf 8855193843688383250456) (lf 8781532989073698357310) (lf 112711552966797)) (node (lf 10994520700901422022666) (lf 8486529186987256873000) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 12396644407632502292496) (lf 9150539935839179931724) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1666396739890462770) (lf 1130525563669954602) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 7822230220957683957892) (lf 8855401009271242670104) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12550856883) (lf 1116987273641672748) (lf 12550856883) (lf 12550856883)) (node (lf 14564384981) (lf 1026938369496268886) (lf 14564384981) (lf 14564384981)) (node (lf 1720444884563509310) (lf 134706147213416) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 102814874558611) (lf 7896026204447548293148) (lf 102814874558611) (lf 102814874558611)) (node (lf 8523341879) (lf 1080962874132348980) (lf 8523341879) (lf 8523341879)) (node (lf 1013431976446263456) (lf 8855491124144743727206) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3309863) (lf 7969714098252183502870) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483101701) (lf 3449251) (lf 8191210143922015158310) (lf 2483101701)) (node (lf 8412526037914533249156) (lf 7527091329569755938856) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 58829979639883) (lf 9372026953419035902006) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906676909) (lf 1130507970409906202) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288473613) (lf 7896017195049270280216) (lf 8781623061066245931070) (lf 3288473613)) (node (lf 26941055131661) (lf 7822230229749414133804) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916691) (lf 8855446073854818779212) (lf 14295916691) (lf 14295916691)) (node (lf 9224480056518695862450) (lf 1103512762401538096) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 117657945956498) (lf 8634103130781108699160) (lf 117657945956498) (lf 117657945956498)) (node (lf 4228309031) (lf 9150666019036560490540) (lf 4228309031) (lf 4228309031)) (node (lf 15101272217) (lf 9371981935014948159574) (lf 15101272217) (lf 15101272217)) (node (lf 17248952545) (lf 8781505937789120135176) (lf 17248952545) (lf 17248952545))) (node (node (lf 88521223348365) (lf 7822338307344378200092) (lf 88521223348365) (lf 88521223348365)) (node (lf 5033746499) (lf 9371981916323250487348) (lf 5033746499) (lf 5033746499)) (node (lf 15772442787) (lf 1130494775062216712) (lf 15772442787) (lf 15772442787)) (node (lf 3391803) (lf 7969849206241004863510) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221666949) (lf 102260621656071) (lf 7674755355251759988778) (lf 13221666949)) (node (lf 1035927981128999074) (lf 9371783751342576058408) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 44535388921869) (lf 8855401027962940342330) (lf 44535388921869) (lf 44535388921869)) (node (lf 140203907735783) (lf 1130517866417356832) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10403111059) (lf 8486322012608304431128) (lf 8191327257303536304202) (lf 10403111059)) (node (lf 1450151) (lf 9371765739143089799212) (lf 1450151) (lf 1450151)) (node (lf 52232775721031) (lf 8634040113371674230868) (lf 52232775721031) (lf 52232775721031)) (node (lf 17114800375) (lf 134703328591940) (lf 17114800375) (lf 17114800375))) (node (node (lf 2214797333) (lf 7527028272577902870556) (lf 2214797333) (lf 2214797333)) (node (lf 1107989974220062870) (lf 8633913994989921583156) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 696349) (lf 1117018059967332442) (lf 696349) (lf 696349)) (node (lf 3293449) (lf 7010555458514021908492) (lf 3293449) (lf 3293449))) (node (node (lf 2214830105) (lf 9371900838335818137628) (lf 2214830105) (lf 2214830105)) (node (lf 13758931139) (lf 9371783759039157452854) (lf 13758931139) (lf 13758931139)) (node (lf 1892455) (lf 1130488178260787212) (lf 1892455) (lf 1892455)) (node (lf 3195211) (lf 7969714100451206758426) (lf 3195211) (lf 3195211)))) (node (node (node (lf 92369178402948) (lf 8633778871607937433624) (lf 891809490222497840) (lf 92369178402948)) (node (lf 57727649128457) (lf 8634040089182418419752) (lf 57727649128457) (lf 57727649128457)) (node (lf 1062963875027697804) (lf 8855473085556978401338) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1657386792259289136) (lf 1130500274633703462) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 99516339626131) (lf 8855355973274968883224) (lf 99516339626131) (lf 99516339626131)) (node (lf 7583703057) (lf 7896161321232462676012) (lf 7583703057) (lf 7583703057)) (node (lf 9076798002144061571222) (lf 9371954912317672259668) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153058410315284696) (lf 134703731245130) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 119307817394313) (lf 9371720694350722990108) (lf 119307817394313) (lf 119307817394313)) (node (lf 335897) (lf 8634031088580233429044) (lf 335897) (lf 335897)) (node (lf 17047478486) (lf 8634112177562782056544) (lf 17047478486) (lf 17047478486)) (node (lf 3162391) (lf 792714905257377812) (lf 3162391) (lf 3162391))) (node (node (lf 15235063971) (lf 9150611967044938924060) (lf 15235063971) (lf 15235063971)) (node (lf 8412670172895966150788) (lf 963870381855916086) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129454243941) (lf 1130488178797658132) (lf 62129454243941) (lf 62129454243941)) (node (lf 3391845) (lf 8191147090228696973344) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 548899) (lf 3441009) (lf 1071944679627227168) (lf 548899)) (node (lf 95119098552453) (lf 6715425583125804515368) (lf 95119098552453) (lf 95119098552453)) (node (lf 14564237449) (lf 8634103147273783115830) (lf 14564237449) (lf 14564237449)) (node (lf 9224444023324234498250) (lf 1130507970141470742) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 112161730035853) (lf 7527046284777389129752) (lf 891817186803892286) (lf 112161730035853)) (node (lf 12550774955) (lf 8855473075661373751336) (lf 12550774955) (lf 12550774955)) (node (lf 15101206733) (lf 9150548943038434689100) (lf 15101206733) (lf 15101206733)) (node (lf 2007251) (lf 1130507971886301232) (lf 2007251) (lf 2007251))) (node (node (lf 30238650343447) (lf 1026904284635807768) (lf 30238650343447) (lf 30238650343447)) (node (lf 12550824083) (lf 8855446056262632734764) (lf 12550824083) (lf 12550824083)) (node (lf 136904298930391) (lf 1117010363385856086) (lf 136904298930391) (lf 136904298930391)) (node (lf 140204310257855) (lf 7969669054559328321544) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 102265051635858) (lf 8633895967397272535068) (lf 102265051635858) (lf 102265051635858)) (node (lf 140200551866551) (lf 8486511179185817124916) (lf 140200551866551) (lf 140200551866551)) (node (lf 1859683) (lf 9372026979807314968678) (lf 1859683) (lf 1859683)) (node (lf 3260715) (lf 8191102048734865047574) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4630618117) (lf 3219847) (lf 972868785957175334) (lf 4630618117)) (node (lf 10846928731713944436742) (lf 8264961092519480180776) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 99740291233317385855918090) (lf 8486421110491804434490) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 62129856929895) (lf 1130517866014703642) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 5435957257) (lf 8486313005409049673752) (lf 8781623064364780814404) (lf 5435957257)) (node (lf 1351104630041640972) (lf 8412526040109193527340) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5973385285) (lf 8855464088253328293964) (lf 5973385285) (lf 5973385285)) (node (lf 2007221) (lf 1130514569895690302) (lf 2007221) (lf 2007221))) (node (node (lf 1253401) (lf 8855473066865280729112) (lf 1253401) (lf 1253401)) (node (lf 34638307581975) (lf 7896026217641687826484) (lf 34638307581975) (lf 34638307581975)) (node (lf 6376087627) (lf 9150666042126304673878) (lf 6376087627) (lf 6376087627)) (node (lf 3195139) (lf 7969660049559096819724) (lf 3195139) (lf 3195139))) (node (node (lf 87971467526284) (lf 8486421093999130017820) (lf 87971467526284) (lf 87971467526284)) (node (lf 15235326147) (lf 9150666023434607001652) (lf 15235326147) (lf 15235326147)) (node (lf 1603338648727339076) (lf 1103489669972656136) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3440961) (lf 7674737329858134196246) (lf 3440961) (lf 3440961)))) (node (node (node (lf 188423) (lf 1144040757645852683) (lf 8781623050071129653290) (lf 188423)) (node (lf 57727112241189) (lf 8412634124301227360296) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535388872717) (lf 1035930175722438714) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943847) (lf 1130534359092019232) (lf 16040943847) (lf 16040943847))) (node (node (lf 7748434236364146507923) (lf 9371765728147973521432) (lf 8781623070961850581072) (lf 7748434236364146507923)) (node (lf 1564843) (lf 8633913990591875072044) (lf 1564843) (lf 1564843)) (node (lf 103367511432038939215151174) (lf 1008922871206723668) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17114783975) (lf 1130514570432561222) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214797321) (lf 8412471988117571960860) (lf 2214797321) (lf 2214797321)) (node (lf 3691421721) (lf 8265060178308352278580) (lf 3691421721) (lf 3691421721)) (node (lf 69825498701915) (lf 1117019159478976602) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244301) (lf 855760901994168332) (lf 3244301) (lf 3244301))) (node (node (lf 123705863938201) (lf 1026906483659063324) (lf 123705863938201) (lf 123705863938201)) (node (lf 125907840311491) (lf 8412634131997808754742) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029808136231) (lf 1130496974353940492) (lf 61029808136231) (lf 61029808136231)) (node (lf 3178833) (lf 7674638252865355120666) (lf 3178833) (lf 3178833)))) (node (node (node (lf 614411) (lf 6346436649659320827928) (lf 909823888732012592) (lf 614411)) (node (lf 92919941079177) (lf 1008898681950912552) (lf 92919941079177) (lf 92919941079177)) (node (lf 5436465223) (lf 9150639005135377612858) (lf 5436465223) (lf 5436465223)) (node (lf 141303419363505) (lf 1130517866820010022) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 99516339658901) (lf 8265096191712208519192) (lf 99516339658901) (lf 99516339658901)) (node (lf 16174686377) (lf 8855392013067104190508) (lf 16174686377) (lf 16174686377)) (node (lf 1777753) (lf 9371972926716181774420) (lf 1777753) (lf 1777753)) (node (lf 2056427) (lf 1130525566220091472) (lf 2056427) (lf 2056427))) (node (node (lf 972861642219094152) (lf 7896017197248293535772) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 34638576050203) (lf 963869282344288308) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690018337) (lf 8855491120846208843872) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293463) (lf 936830093333495828) (lf 3293463) (lf 3293463))) (node (node (lf 15235113123) (lf 9150620974244193681436) (lf 15235113123) (lf 15235113123)) (node (lf 12027736546106338197510) (lf 8855401025763917086774) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 62129454243881) (lf 1130496974890811412) (lf 62129454243881) (lf 62129454243881)) (node (lf 3359079) (lf 7674701306558673305632) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1597573) (lf 3359091) (lf 7010555471708161441828) (lf 1597573)) (node (lf 125905424130181) (lf 810740297943646248) (lf 125905424130181) (lf 125905424130181)) (node (lf 114362498449544) (lf 8634112154473037873206) (lf 114362498449544) (lf 114362498449544)) (node (lf 16175177963) (lf 1130522263792844822) (lf 16175177963) (lf 16175177963))) (node (node (lf 253969) (lf 8264916047727113371672) (lf 909831585313407038) (lf 253969)) (node (lf 129205167038635) (lf 9150638995239772962856) (lf 129205167038635) (lf 129205167038635)) (node (lf 131956429430988) (lf 1035940071327088716) (lf 131956429430988) (lf 131956429430988)) (node (lf 2023635) (lf 1130514568956166192) (lf 2023635) (lf 2023635))) (node (node (lf 84023517546404981246148614) (lf 1143997876692271128) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1387137825643986964) (lf 9150611975841031946284) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 136903762043033) (lf 8634085150467459645526) (lf 136903762043033) (lf 136903762043033)) (node (lf 9445881521099733975230) (lf 6494001586253917896712) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 18143888236557) (lf 7527109337371195686940) (lf 18143888236557) (lf 18143888236557)) (node (lf 516145) (lf 9371954894725486215220) (lf 516145) (lf 516145)) (node (lf 15504023779) (lf 9372063010803357253738) (lf 15504023779) (lf 15504023779)) (node (lf 3440941) (lf 7010555464011580047382) (lf 3440941) (lf 3440941)))) (node (node (node (lf 9463472261) (lf 3408255) (lf 792726999885283370) (lf 9463472261)) (node (lf 100616656707747) (lf 8855256902879259574312) (lf 100616656707747) (lf 100616656707747)) (node (lf 13691871426) (lf 7896161328929044070458) (lf 13691871426) (lf 13691871426)) (node (lf 69826438324327) (lf 1130534358689366042) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1204243) (lf 9371756720948718764056) (lf 936857581124190278) (lf 1204243)) (node (lf 95119232770189) (lf 7527091331768779194412) (lf 95119232770189) (lf 95119232770189)) (node (lf 117112149942421) (lf 9150621000632472748108) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147479) (lf 138001460822078) (lf 8121147479) (lf 8121147479))) (node (node (lf 48929945346069) (lf 9150638986443679940632) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015642742935) (lf 8486322028001467220020) (lf 105015642742935) (lf 105015642742935)) (node (lf 794715) (lf 1035951066443415642) (lf 794715) (lf 794715)) (node (lf 3285391) (lf 6272586616372495335436) (lf 3285391) (lf 3285391))) (node (node (lf 6375612447) (lf 9371864809538799108124) (lf 6375612447) (lf 6375612447)) (node (lf 14161633475) (lf 7822257256844736544822) (lf 14161633475) (lf 14161633475)) (node (lf 130307497681061) (lf 1130517864806744072) (lf 130307497681061) (lf 130307497681061)) (node (lf 3195205) (lf 7969903249436533407766) (lf 3195205) (lf 3195205)))) (node (node (node (lf 79790579942186610048679940) (lf 6641530511643681980440) (lf 7674701315354766327856) (lf 79790579942186610048679940)) (node (lf 2751782921) (lf 8265096200508301541416) (lf 2751782921) (lf 2751782921)) (node (lf 114912724082829) (lf 1144016568389943354) (lf 114912724082829) (lf 114912724082829)) (node (lf 1974385) (lf 1130507971080994852) (lf 1974385) (lf 1974385))) (node (node (lf 46732801155093) (lf 8264979098121896673304) (lf 999917871512141912) (lf 46732801155093)) (node (lf 1958079) (lf 7896125292435443646508) (lf 1958079) (lf 1958079)) (node (lf 122610110881991) (lf 1080980466318393428) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577781943) (lf 1130525565549002822) (lf 16577781943) (lf 16577781943))) (node (node (lf 88520954929301) (lf 6641602571436743295004) (lf 88520954929301) (lf 88520954929301)) (node (lf 991287) (lf 8855355988668131672116) (lf 991287) (lf 991287)) (node (lf 105784551419033653416149022) (lf 1144042956669141082) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211535) (lf 7674755338759085572108) (lf 3211535) (lf 3211535))) (node (node (lf 123156108116120) (lf 1144000075715526684) (lf 123156108116120) (lf 123156108116120)) (node (lf 13758931077) (lf 7896161326730020814902) (lf 13758931077) (lf 13758931077)) (node (lf 131407143297191) (lf 1130514566540247052) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359063) (lf 8781505947684724785178) (lf 3359063) (lf 3359063)))) (node (node (node (lf 42333143932933) (lf 7527028270378879615000) (lf 8781587024572645507120) (lf 42333143932933)) (node (lf 96768366002340) (lf 1080956277062582312) (lf 96768366002340) (lf 96768366002340)) (node (lf 6375989323) (lf 9372062984415078187066) (lf 6375989323) (lf 6375989323)) (node (lf 1153054011731837136) (lf 1130534359494672422) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 117110136316053) (lf 8855392002071987912728) (lf 117110136316053) (lf 117110136316053)) (node (lf 3691421747) (lf 8265105209906579554348) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769431) (lf 9371981933915436531796) (lf 66526963769431) (lf 66526963769431)) (node (lf 2105589) (lf 1130534362313244752) (lf 2105589) (lf 2105589))) (node (node (lf 50029725442067) (lf 8486313007608072929308) (lf 50029725442067) (lf 50029725442067)) (node (lf 1414162721943142426) (lf 8634040095779488186420) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332287299617) (lf 9372026976508780085344) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277083) (lf 5903651740395191353366) (lf 3277083) (lf 3277083))) (node (node (lf 29140078370853) (lf 9372062967922403770396) (lf 29140078370853) (lf 29140078370853)) (node (lf 15503777987) (lf 1026920777310224438) (lf 15503777987) (lf 15503777987)) (node (lf 66527500738601) (lf 1130514567077117972) (lf 66527500738601) (lf 66527500738601)) (node (lf 3178857) (lf 8781505950983259668512) (lf 3178857) (lf 3178857)))))) (node (node (node (node (node (lf 286727) (lf 3457387) (lf 7969930276531855818784) (lf 286727)) (node (lf 95119098552483) (lf 774711500924616744) (lf 95119098552483) (lf 95119098552483)) (node (lf 14564253893) (lf 1144014369366687798) (lf 14564253893) (lf 14564253893)) (node (lf 1630363545429098570) (lf 1130534358286712852) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 95118293049477) (lf 8412471985918548705304) (lf 8781650074967428808752) (lf 95118293049477)) (node (lf 1400875) (lf 8634085125178692206632) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 8486457149184428113996) (lf 1712209) (lf 1712209)) (node (lf 1153054011597390000) (lf 1130514568553513002) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 6641530511650192507012) (lf 8412679151501408124952) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12550840499) (lf 1035922479141044268) (lf 12550840499) (lf 12550840499)) (node (lf 66526426865689) (lf 9372026969911710318676) (lf 66526426865689) (lf 66526426865689)) (node (lf 69826438225983) (lf 1130534362850115672) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 85232590957989897477251082) (lf 6863008536317934354460) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1564735) (lf 1026919677798596660) (lf 1564735) (lf 1564735)) (node (lf 123710025113761) (lf 9150639028225121796196) (lf 123710025113761) (lf 123710025113761)) (node (lf 3211559) (lf 7010483406417541988374) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1089541) (lf 3375481) (lf 792724800862027814) (lf 1089541)) (node (lf 6641602578041397330052) (lf 8855247895680004816936) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 50033081294923) (lf 9150639002936354357302) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175177933) (lf 1130494776270176282) (lf 16175177933) (lf 16175177933))) (node (node (lf 9961593097067841011718) (lf 6715425574329711493144) (lf 8781587032269226901566) (lf 9961593097067841011718)) (node (lf 1053944578930204834) (lf 6715425585324827770924) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 6107619411) (lf 8412724216084984234060) (lf 6107619411) (lf 6107619411)) (node (lf 1859795) (lf 1130525564072607792) (lf 1859795) (lf 1859795))) (node (node (lf 118209782161559) (lf 9150593950447406153752) (lf 118209782161559) (lf 118209782161559)) (node (lf 134152566636692) (lf 8855491092258906521644) (lf 134152566636692) (lf 134152566636692)) (node (lf 14564368537) (lf 9371972927815693402198) (lf 14564368537) (lf 14564368537)) (node (lf 17249067233) (lf 792708308187611144) (lf 17249067233) (lf 17249067233))) (node (node (lf 88521223397525) (lf 8855274910680699322396) (lf 88521223397525) (lf 88521223397525)) (node (lf 1597507) (lf 8634112153373526245428) (lf 1597507) (lf 1597507)) (node (lf 15504007363) (lf 1130488177992351752) (lf 15504007363) (lf 15504007363)) (node (lf 3309873) (lf 7231979443291280621590) (lf 3309873) (lf 3309873)))) (node (node (node (lf 11074117765) (lf 94564040146951) (lf 8781505956480817807402) (lf 11074117765)) (node (lf 12282290339) (lf 8633913988392851816488) (lf 12282290339) (lf 12282290339)) (node (lf 1679437) (lf 8855392020763685584954) (lf 1679437) (lf 1679437)) (node (lf 132507192090855) (lf 1130507970812559392) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10403094675) (lf 819738701105381400) (lf 7969930299621600002122) (lf 10403094675)) (node (lf 1062944631225090188) (lf 8633895976193365557292) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1098995421161226388) (lf 8265105231896812109908) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7986798679) (lf 1103500669115629636) (lf 7986798679) (lf 7986798679))) (node (node (lf 48929945346057) (lf 6346436651858344083484) (lf 48929945346057) (lf 48929945346057)) (node (lf 1107989974220161190) (lf 7822257255745224917044) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 794701) (lf 1035953265466703962) (lf 794701) (lf 794701)) (node (lf 3178761) (lf 7010501415318493364236) (lf 3178761) (lf 3178761))) (node (node (lf 6375596055) (lf 8634031075386093895708) (lf 6375596055) (lf 6375596055)) (node (lf 55531042086981) (lf 8486340043499488362550) (lf 55531042086981) (lf 55531042086981)) (node (lf 1099004218327990436) (lf 1130534357481406472) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3260743) (lf 8781623039076013375510) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10268778629) (lf 8264843990133075312664) (lf 7969876242132420296752) (lf 10268778629)) (node (lf 7046766629) (lf 9150539916047970631720) (lf 7046766629) (lf 7046766629)) (node (lf 114912724033677) (lf 9150611983537613340730) (lf 114912724033677) (lf 114912724033677)) (node (lf 1657386792662138960) (lf 134701181108260) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 86321931657363) (lf 8265060162915189489688) (lf 86321931657363) (lf 86321931657363)) (node (lf 7583703085) (lf 8855355984270085161004) (lf 7583703085) (lf 7583703085)) (node (lf 122609976533143) (lf 8634085149367948017748) (lf 122609976533143) (lf 122609976533143)) (node (lf 1693419988264484952) (lf 1130517869235929162) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 119307280507017) (lf 8486276978811053899804) (lf 119307280507017) (lf 119307280507017)) (node (lf 991285) (lf 8265096207105371308084) (lf 991285) (lf 991285)) (node (lf 139653010940118) (lf 8855464099248444571744) (lf 139653010940118) (lf 139653010940118)) (node (lf 3178773) (lf 7969714097152671875092) (lf 3178773) (lf 3178773))) (node (node (lf 11208532131) (lf 9371954881531346681884) (lf 11208532131) (lf 11208532131)) (node (lf 117111747289221) (lf 8855392018564662329398) (lf 117111747289221) (lf 117111747289221)) (node (lf 1108012517094375590) (lf 137998105378828) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3490145) (lf 7010555469509138186272) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 548875) (lf 3309935) (lf 972865487422292000) (lf 548875)) (node (lf 125905692565667) (lf 8855211866882985787432) (lf 125905692565667) (lf 125905692565667)) (node (lf 14564253833) (lf 9150593966940080570422) (lf 14564253833) (lf 14564253833)) (node (lf 130307900334251) (lf 1130494776001740822) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 94568470126724) (lf 9150341748868272947224) (lf 7674737351848366751806) (lf 94568470126724)) (node (lf 10994736873683535806474) (lf 8855464068462118993960) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 12396716465226540220432) (lf 9371900864724097204300) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2023669) (lf 134701583761450) (lf 2023669) (lf 2023669))) (node (node (lf 7822230220957885309060) (lf 9150548914451132366872) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12282388643) (lf 1144008871808548908) (lf 12282388643) (lf 12282388643)) (node (lf 136903762043093) (lf 1035945568885227606) (lf 136903762043093) (lf 136903762043093)) (node (lf 1720444884026638398) (lf 138004682096744) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 102265051635858) (lf 819740900128636956) (lf 102265051635858) (lf 102265051635858)) (node (lf 69823216705591) (lf 1116991671688183860) (lf 69823216705591) (lf 69823216705591)) (node (lf 1153045214564909216) (lf 9150639029324633423974) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3408169) (lf 720658410730946582) (lf 3408169) (lf 3408169)))) (node (node (node (lf 4630585349) (lf 3473785) (lf 8781505954281794551846) (lf 4630585349)) (node (lf 8412526040113556504708) (lf 7822239234749645635624) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 58829979607107) (lf 9372062982216054931510) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906480301) (lf 1130511268944838682) (lf 15906480301) (lf 15906480301))) (node (node (lf 5435957261) (lf 810731501850624024) (lf 999903577860980798) (lf 5435957261)) (node (lf 24741897609229) (lf 7896017206044386557996) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430134467) (lf 9150593979034708475980) (lf 14430134467) (lf 14430134467)) (node (lf 2040053) (lf 1130534360165761072) (lf 2040053) (lf 2040053))) (node (node (lf 963870386017198226) (lf 8855464059666025971736) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 4228309015) (lf 9372062976718496792620) (lf 4228309015) (lf 4228309015)) (node (lf 136904298930329) (lf 8855491115348650704982) (lf 136904298930329) (lf 136904298930329)) (node (lf 1157564758855909600) (lf 909801898499457032) (lf 1157564758855909600) (lf 1157564758855909600))) (node (node (lf 87971467575444) (lf 918820091930968092) (lf 87971467575444) (lf 87971467575444)) (node (lf 13356277955) (lf 8855491096656953032756) (lf 13356277955) (lf 13356277955)) (node (lf 8634112179769926238370) (lf 1130496974085505032) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3473723) (lf 8191210135125922136086) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13221798021) (lf 1053944574500093959) (lf 7969903260431649685546) (lf 13221798021)) (node (lf 1384489) (lf 7822338313941447966760) (lf 1384489) (lf 1384489)) (node (lf 5167996997) (lf 9371909862027747311674) (lf 5167996997) (lf 5167996997)) (node (lf 16175194343) (lf 1130522264463933472) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013723795) (lf 8633895965198249279512) (lf 8781623067663315697738) (lf 12013723795)) (node (lf 1564849) (lf 7527109346167288709164) (lf 1564849) (lf 1564849)) (node (lf 52232775720983) (lf 8855401042256591503444) (lf 52232775720983) (lf 52232775720983)) (node (lf 16712130791) (lf 138001863475268) (lf 16712130791) (lf 16712130791))) (node (node (lf 1677893641) (lf 7822176177757792567324) (lf 1677893641) (lf 1677893641)) (node (lf 9076653868811560468630) (lf 7822338320538517733428) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 630813) (lf 1144039658134208602) (lf 630813) (lf 630813)) (node (lf 3326217) (lf 7674638245168773726220) (lf 3326217) (lf 3326217))) (node (node (lf 6509830173) (lf 8634040082585348653084) (lf 6509830173) (lf 6509830173)) (node (lf 14295802051) (lf 7822338321638029361206) (lf 14295802051) (lf 14295802051)) (node (lf 61029942616135) (lf 1130491476795719692) (lf 61029942616135) (lf 61029942616135)) (node (lf 3244363) (lf 720660609754202138) (lf 3244363) (lf 3244363)))) (node (node (node (lf 106507) (lf 8855139800492854706200) (lf 8781541988576371720240) (lf 106507)) (node (lf 7046766601) (lf 8855401018067335692328) (lf 7046766601) (lf 7046766601)) (node (lf 1062962225558880396) (lf 9150620990736868098106) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507192107217) (lf 1130507971215212582) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 117108525670547) (lf 9150503878454858579992) (lf 117108525670547) (lf 117108525670547)) (node (lf 11216124826914660876304) (lf 954857685043019820) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 9076770979996205891734) (lf 8486529211176512684116) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905708437720) (lf 138002266128458) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 720660063086346376) (lf 6715425576528734748700) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 991273) (lf 8855392017465150701620) (lf 991273) (lf 991273)) (node (lf 1843297) (lf 8855473106447699329120) (lf 1843297) (lf 1843297)) (node (lf 3211543) (lf 855765300040679444) (lf 3211543) (lf 3211543))) (node (node (lf 12013854883) (lf 9371972895929856196636) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 8265105215404137693238) (lf 1630279) (lf 1630279)) (node (lf 66527500755045) (lf 1130491477332590612) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424613) (lf 792721502327144480) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457393) (lf 6494001601647080685604) (lf 77978150488493595035746308)) (node (lf 125905692598437) (lf 7527082322370501181480) (lf 125905692598437) (lf 125905692598437)) (node (lf 14564335753) (lf 8855464076158700388406) (lf 14564335753) (lf 14564335753)) (node (lf 9224444023324234498218) (lf 1130512368188047382) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 918828892453707908) (lf 7822194189957278826520) (lf 8781541996272953114686) (lf 918828892453707908)) (node (lf 15772000427) (lf 9150620980841263448104) (lf 15772000427) (lf 15772000427)) (node (lf 16174948557) (lf 9371909871923351961676) (lf 16174948557) (lf 16174948557)) (node (lf 2007219) (lf 1103489672657010736) (lf 2007219) (lf 2007219))) (node (node (lf 47832447000599) (lf 1053925882802683928) (lf 47832447000599) (lf 47832447000599)) (node (lf 1482805) (lf 9150593961442522431532) (lf 1482805) (lf 1482805)) (node (lf 123709622509721) (lf 1144031961552732246) (lf 123709622509721) (lf 123709622509721)) (node (lf 140203773386943) (lf 7010483398720960593928) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12483518610) (lf 8855256896282189807644) (lf 12483518610) (lf 12483518610)) (node (lf 17114325179) (lf 8634085131775761973300) (lf 17114325179) (lf 17114325179)) (node (lf 6913040483) (lf 9372063008604333998182) (lf 6913040483) (lf 6913040483)) (node (lf 3326251) (lf 7010528442413815775254) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2483200005) (lf 3416479) (lf 1071947978162110502) (lf 2483200005)) (node (lf 10847144904496058220550) (lf 8412535045109425029160) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 99740291233317385788735498) (lf 8633995063081749282874) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826572574827) (lf 1130522264061280282) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 3288604689) (lf 8633886957998994522136) (lf 1071964470836527172) (lf 3288604689)) (node (lf 1351106279510409228) (lf 8633886968994110799916) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 48933972254741) (lf 9150611993433217990732) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023543) (lf 1130517868430622782) (lf 2023543) (lf 2023543))) (node (node (lf 18143619768341) (lf 9150620972045170425880) (lf 18143619768341) (lf 18143619768341)) (node (lf 65425170161703) (lf 819754094268170292) (lf 65425170161703) (lf 65425170161703)) (node (lf 6376087579) (lf 9372026971011221946454) (lf 6376087579) (lf 6376087579)) (node (lf 3219847) (lf 5903633720499123699724) (lf 3219847) (lf 3219847))) (node (node (lf 2214846491) (lf 8633995046589074866204) (lf 2214846491) (lf 2214846491)) (node (lf 13624729795) (lf 9372026952319524274228) (lf 13624729795) (lf 13624729795)) (node (lf 1603338648727339044) (lf 1130512367248523272) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3522881) (lf 7969885235038023893014) (lf 3522881) (lf 3522881)))) (node (node (node (lf 319495) (lf 1080992560946429959) (lf 8781650071668893925418) (lf 319495)) (node (lf 3288670247) (lf 8486421100596199784488) (lf 3288670247) (lf 3288670247)) (node (lf 5167947789) (lf 1053944574500356154) (lf 5167947789) (lf 5167947789)) (node (lf 17114718443) (lf 1130494776941264932) (lf 17114718443) (lf 17114718443))) (node (node (lf 1220629) (lf 7822257240352062128152) (lf 999913473465630800) (lf 1220629)) (node (lf 1958059) (lf 9150422824656682041388) (lf 1958059) (lf 1958059)) (node (lf 103367511432038939215151126) (lf 1026937269984641108) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114783959) (lf 1103496271203270726) (lf 17114783959) (lf 17114783959))) (node (node (lf 48930482233353) (lf 8486258964412544385052) (lf 48930482233353) (lf 48930482233353)) (node (lf 8120623157) (lf 8412634130898297126964) (lf 8120623157) (lf 8120623157)) (node (lf 69825498701911) (lf 1144040757645852762) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293453) (lf 8781505939988143390732) (lf 3293453) (lf 3293453))) (node (node (lf 10805805208) (lf 1053928081825939484) (lf 10805805208) (lf 10805805208)) (node (lf 125908377182403) (lf 8633995060882726027318) (lf 125908377182403) (lf 125908377182403)) (node (lf 108203214782563847118798918) (lf 1130500272888872972) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211601) (lf 792718203792261146) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1155085) (lf 6641584554839210524696) (lf 7969930285327948841008) (lf 1155085)) (node (lf 97318121824393) (lf 1026913080728829992) (lf 97318121824393) (lf 97318121824393)) (node (lf 6376005711) (lf 9371999934020294885434) (lf 6376005711) (lf 6376005711)) (node (lf 132507191877809) (lf 1130522264866586662) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 117108525703317) (lf 8412670144302153367576) (lf 117108525703317) (lf 117108525703317)) (node (lf 132503030833321) (lf 9150539918246993887276) (lf 132503030833321) (lf 132503030833321)) (node (lf 53332287348821) (lf 8634112170965712289876) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056379) (lf 134704133898320) (lf 2056379) (lf 2056379))) (node (node (lf 972865490711134344) (lf 810733700873879580) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1414164371814629418) (lf 8265105214304626065460) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332689952801) (lf 9150639026026098540640) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326231) (lf 8781587009179482718228) (lf 3326231) (lf 3326231))) (node (node (lf 8338730055520019054755) (lf 8855491083462813499420) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027736550504854511622) (lf 9150548930943806783542) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 66527500754985) (lf 1130500273425743892) (lf 66527500754985) (lf 66527500754985)) (node (lf 3408231) (lf 7969849211738563002400) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1335443) (lf 3391859) (lf 792723701350400036) (lf 1335443)) (node (lf 99517413499013) (lf 8264952085320225423400) (lf 99517413499013) (lf 99517413499013)) (node (lf 118760544960648) (lf 8855473083357955145782) (lf 118760544960648) (lf 118760544960648)) (node (lf 15906726117) (lf 1130525562327777302) (lf 15906726117) (lf 15906726117))) (node (node (lf 647185) (lf 8412490000317058220056) (lf 8781560010671462629438) (lf 647185)) (node (lf 12550758563) (lf 9371999924124690235432) (lf 12550758563) (lf 12550758563)) (node (lf 1728595) (lf 1053954470105006156) (lf 1728595) (lf 1728595)) (node (lf 2023603) (lf 1103496269726875696) (lf 2023603) (lf 2023603))) (node (node (lf 84023517546408279848181766) (lf 8412724187497681911832) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 99517816152213) (lf 8634112148975479734316) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101272277) (lf 8855446079352376918102) (lf 15101272277) (lf 15101272277)) (node (lf 9445881521099197104318) (lf 7453232278088559411208) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 15944730714125) (lf 7822257242551085383708) (lf 15944730714125) (lf 15944730714125)) (node (lf 516129) (lf 8486529193584326639668) (lf 516129) (lf 516129)) (node (lf 15772459235) (lf 9372063014101892137072) (lf 15772459235) (lf 15772459235)) (node (lf 3522861) (lf 7305703369191469744150) (lf 3522861) (lf 3522861)))) (node (node (node (lf 10000343173) (lf 3441023) (lf 8781442906086034505770) (lf 10000343173)) (node (lf 127004935774371) (lf 9150404808059149271080) (lf 127004935774371) (lf 127004935774371)) (node (lf 128656552321218) (lf 954865381624414266) (lf 128656552321218) (lf 128656552321218)) (node (lf 61030076833871) (lf 1130493677161185312) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1543675923) (lf 6863008534118911098904) (lf 8781587036667273412678) (lf 1543675923)) (node (lf 97318390243469) (lf 7822239236948668891180) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311307415701) (lf 9150639015030982262860) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121147447) (lf 1103512763341062206) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143619768329) (lf 9371999915328597213208) (lf 18143619768329) (lf 18143619768329)) (node (lf 135802505322663) (lf 8633895980591412068404) (lf 135802505322663) (lf 135802505322663)) (node (lf 745557) (lf 1053965465221333082) (lf 745557) (lf 745557)) (node (lf 3293443) (lf 6493947545257412608012) (lf 3293443) (lf 3293443))) (node (node (lf 2080595991) (lf 954848888949997596) (lf 2080595991) (lf 2080595991)) (node (lf 15235375299) (lf 7896044233139708969014) (lf 15235375299) (lf 15235375299)) (node (lf 125909316706469) (lf 1130522262853320712) (lf 125909316706469) (lf 125909316706469)) (node (lf 3227973) (lf 909809595080851478) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9739988966106397196292) (lf 6715317487938654404632) (lf 7969849220534656024624) (lf 9739988966106397196292)) (node (lf 7046766631) (lf 8412670153098246389800) (lf 7046766631) (lf 7046766631)) (node (lf 130305886871749) (lf 8634085135074296856634) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856913489) (lf 1130511269615927332) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 46732801187861) (lf 9150422813661565763608) (lf 8781650096957661364312) (lf 46732801187861)) (node (lf 1071961176731369638) (lf 918828888023990316) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 122610110881943) (lf 1117009263874228308) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577650871) (lf 134703462809670) (lf 16577650871) (lf 16577650871))) (node (node (lf 84122774184073) (lf 7527046286976412385308) (lf 84122774184073) (lf 84122774184073)) (node (lf 8120623145) (lf 9150503893848021368884) (lf 8120623145) (lf 8120623145)) (node (lf 105785658228184424664121374) (lf 1117024657037197402) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244303) (lf 972854492306014220) (lf 3244303) (lf 3244303))) (node (node (lf 1335331) (lf 8412724189696705167388) (lf 1335331) (lf 1335331)) (node (lf 15369674949) (lf 954863182601158710) (lf 15369674949) (lf 15369674949)) (node (lf 135805189808295) (lf 1103496267310956556) (lf 135805189808295) (lf 135805189808295)) (node (lf 3490135) (lf 891797395594592282) (lf 3490135) (lf 3490135)))) (node (node (node (lf 42334217805837) (lf 7822176175558769311768) (lf 8191327243009885143088) (lf 42334217805837)) (node (lf 792726454291169416) (lf 1116985074618417192) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 7449731147) (lf 7896161338824648720460) (lf 7449731147) (lf 7449731147)) (node (lf 1153054011731837104) (lf 1130500274902138922) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 99516339626117) (lf 9150539907251877609496) (lf 99516339626117) (lf 99516339626117)) (node (lf 3959857203) (lf 9150548925446248644652) (lf 3959857203) (lf 3959857203)) (node (lf 53332287348761) (lf 8855491114249139077204) (lf 53332287348761) (lf 53332287348761)) (node (lf 2105581) (lf 1130525566756962392) (lf 2105581) (lf 2105581))) (node (node (lf 50031738724379) (lf 8633886960198017777692) (lf 50031738724379) (lf 50031738724379)) (node (lf 1126004372998078634) (lf 8855401024664405458996) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 12986944728738332016672) (lf 9372063005305799114848) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3178785) (lf 7010456384819777716246) (lf 3178785) (lf 3178785))) (node (node (lf 55528357437477) (lf 6641602578033813061672) (lf 55528357437477) (lf 55528357437477)) (node (lf 15503909063) (lf 1035927976699183158) (lf 15503909063) (lf 15503909063)) (node (lf 66528037642281) (lf 1130517865612050452) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309929) (lf 7969885240535582031904) (lf 3309929) (lf 3309929)))))))
set_option maxRecDepth 524288 in
private def p40473 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ec77e91071e16273c29d8e210df61be475782e90166371c0b1867f123134ce05182d51d261bd41678eaf08820ab405d9190939f154404e809b234a028c16a8e9300e61bd437986a30d3204448bf91a902321dbc39b877903060614144853b1de244d477184f309a6273c4858d3303aa155468e51a986620b6473e51a787560614218877d101a1f428d2ce550746468e1678eaea3431a9434c8802a33f1bdc0c9519d8e661d1c02e519b818a04aa8b9c119046a1dcc406878a95b3046402e876d108f20cc3a3476b906a1da2051c0a305b20b3c73e82571d5d028e05182d51d2601cc37c86f70dea1bcc34c86910ed6211c5848ad105160e6c19482d9059e39f475782350f121ce43af91990746395456c8afb024e226c0ed837122e62c3256cc6f3161e211c265856d1e1645ec2ab80a716060bb405d8b0b09363bf24b6c40d09d11dae3b586f90dee1bcc34c869107360b3c7579199074639544b68b01024e22940ed837122e62cba4b6c6f30dee2b640728e3d02fe25b437a84cb0ada3c2c2a9853b16323bc40ea8445004204b28ccc6f70de60b648cbd1710735463641d881c965302e477e489f88ba11023b5d18d01462ca444f86f70dea1bcc1c3839b06520cf416782d51cfa03947578e9300ae079411a8e3d00e61e1c3c487370e721e443af828f0b321dac785917b0a76029c77880bb015a11048c8cefd08ba37a23b5ce7d00ae1bcc1d1876b1caa029c88380bb1df9463605186f31c42463478582d50ada3a4c265919122ff02f4061917ea32b441c77e518d9c42028c37b855b231a14ec71e819705aa02f4749919180aa1bdc379839b06520b640908e7d0eea079411a87410f19463637b86f51de214dc71e8aa9832e0084222480385b20d2a3b5d17b085a1c3c3038731907a0f1641b880284631e3405387410ec507ee1d18eae81cb1bdc8c540a3a322463472a80a31c7a06fc7108b29113e093c0fd80e502ba04ac19e8e7d04a209747348dc7009601b2072c24f0d4a1a440728323045308a400d823081cb1bdc352869101c907ee12781bf1c421bdc35286910032007c062822b01cb39a419282011562060455440a3a31a395405180a1013a2ca444f86f70326065c0d381990352006400f80bd019a381c6f48e21006202043a887550e661ce4398876b2322093c1158e69040207ec07080e5002e04f409c83c51e0e371c20a8ed2a31b1bdc0db81b92319464e0f28234a323028c05086f70de60b6416a918f1cfa3a4c78581e50ada15a4265839b065208d43c3878b0e6e1cf43c88773051a464471e8197017a03340638e211c0e06e408e8e55027a160c78351918df21a6434881bf0302388426f81270dda226c1b88b0ca31f1bdc0e381c3231b388471e918b819a065a8c4c0a70f42461e419875aa30b06640cd819d1c0e37a48c1c045011d45ee37a848108fa45e677191351de12ca659486f90d321a443754817908219a43a2c745102d45d635c870b21fb43f43734b29a2ea1bec37c86a10d22170c594917b22f2104433e517b9e1e1a4437d86a10b861a642f9917b080e17828bcc6f5164e2c2c1ed83d122f22b9a8bdc6f5163e2c1c1ed83d122f22b92594c6a10d221bec2e18b0d0dea2ca41ed83d122f545f63508699230545d68ba917ca30709142f15181803a008c113517fa2ae38f28bec6fb0df21bd435086990d22170c37483db07a22ca4586917b95d245e6221842b1de145de351869107be13028abc6f7032d227e8ab889f163945d678386e51e1d45c635286990695455e8ab8b0522ea14848b851758df21a6434886eca2e714543764ab58dee1bcc1cd489f960a1a94348837106ce227c55a832301fa45c629f8af2a2df1c94326871aa2cb1acc8b241ef83de07c4356516d8d5e1494374516b8d661c0a8b4c1270695459e35c870ca2cb0f64260516381ea458635a830506451bbe35785190ddd457e3699142a2bb1b4c8aa5157a2ae2c428adc6af0e521ba28acc3671569455e29e8b04a2ab1abc377515383d600928a8c0470455453e362870ca29b03d435783070645452e07b81aea2931acc254851101ee130a8a3c6b3060e03f4191482190421a328a2c6af0d9e1baa8a1c6af0dd11f7641d87dca283007c01085ae907320e441d8810a27f1ac4260513d8e461baa89dc38105aa0e0a272c4e709ca035289cc27900d944de1db843ca26b0edc2224cb5996a44ce89985ed0bf232f2899ccc10bde32ea65accb7196a17cc6595131949e32342fe8c848de31cac378512f85de1e1441987a087071bdc1c1512d89ce1592895c7c7225320343b941ed860e0c820f5c1eb03da1ab2893c16303ad449633e82d10d0d448e06584b2a2431b3c377511f8de6441c885511d818a042288dc52b0de1446635786f0a22f1abc36686eca22b1bcc37a86f718ed444e1f9848d22231f04887c8330fa9443607484f1841a0092275c4f10d3a13aa2c2c5850e05442e6dc853b1b81442635a821b0b95441e2c38568a20b08941088024a20720a43f6c8370fd91a563518695220318bc38150ff8d561a74122834aa1fb209c87dc83b107143e6353869d0bce43de16d85e0a1eb43d467484f91a3d43d627e8503199d43ce25584ad004943c610b8221144d43be173866ca1db0c041c48376a1d742c484985d5205943a61ae90e786de28f2872c2e70565) (q (ReplayFast.packedGroup 6 0x1a8c35086990d22104c20b85c309d204c40968329003e031411c827d064639ac15e822e9d330b5474647fd8176026c74c8e791dea25b420b87851dfe3c2439986e50cc21ff43004e998176026c37c86a30d321a44272896d1cea39c420b8e7b0dd639dc27486e5099a34aa4b6c1e5046d139605d809f01361e143c687330e821ff43e484e51db2105c76d8ee10dca198430044e587ea0fdc1d484cd09ca104c20b8ec889cb3b1420a8ef28133093c16c80091cda015c8e1896d237e02648cc80e505aa38ac73f81e50506473475080b91c8a058c2728ea723a608dc3c687410f9246f474d83f507ee0ea42668e99082a3a928dece6d23a61bd43508699226a3a742f186050a763542272c0e500ae1a948de87c90e821e348e582370652175409581311d36031427251cf875a0fd28e6c03d03ca039471591cf0f0e1e3439b8741239a1f2475391d7a386015c379889f1d3a15b48e884cb23ab3a6c2ea83ad07f1473e02b91d4a39b470c3c887cd113e3a74302853b051e10d415484470125227e37a889ea32f1bdc3799196a38f0eb426983f8a37f25b416c8e6d0012473c16a8e7f237e471c8e651bf83ca015c12791bf23ab08dc8e9c5d11d5547463799170a37f039471591c300ae1bcc3c4878d0e721d043af87c9014e46fc0e18e451d4e441c8de8ea0a39f01cc8e451cd9c26470c02b824f014e1d7c39c87890662472e02b919323930b5473f51c7a37e45f48e2cd331c8925b637b86f312da0e6a8dfc1b7037238ac0728e12a2e3139c2b6496d85b200248df8ea11cda0b5473f81e5049e015c19482350f121ce43af8dd700de470c352869922e2029c0558e4512da0d2a8e1c6f508fe120c8e0ce9d226a3a6a4b6cdd700de1bcc8838ea7090a029c0548db102c61bcc88380e50d461a6489381db03661624062896d025945c6379917101ca38ac0e181b71d4e441c72251bf9cda0b5473f81e5049e015c19482350f121ce43af8dd700de02bc23c80a722e2039471581c31d4e1e343a087c9237b11e402b86f30ada132c2738e9b0baa0fda8ddd1351db946e671891351c6546de02e8001023146d63a991b3906a1e8a8d8d1a7014d46568ca80a6a35f20943b851ad874639228d5c88d0c6e22428d4c6fb0df219fa8d3c771234b20943af51a38746388a8cac761225204623d3c7410f4d46461348da6a31f00141fa518780e201cc714517f817602cc6de517d9c5606fc70951739c5206fc7085113835a460a4e7c0a711b7461c3a3414f964e18ec58f4009a346053c00486fb05c20b54161484789d204b23e8c0570dee1bcc053875f0e720e6c3c48329046907ee194839a829f0b640fd87d100120afc75791131b8e02cc15e8e931cfa079446d814f0dee1bcc8b9839b1cfa015c352869906520d2c11a89cf108e1e128b9c19903ad444e3e88009057a3a4c73e81e511b6053c0cc919f1c7a07ec0eb8057026a058c710917f066206fc8b941fb83f6395246dc7d100120afc75782d904ae39f20a7c7d100120afc75788db1b8e09a40a781350fa207ec72a8d331c7a2ad419488db1b8e014c00482bd1d26444c399876d0f0a464c73e833d1c4245fc896c1bf0231444e0a78ab50fa2002415f8eaf11b6371c05981fb1caa1a9434c8747139e200a0a7cab506521f4400482bf1d5e236c6e3805303f6395415e8e9305b239f412c91930f0a1ccc0a74d338352467a0a7c2690166014c3a381d7035a381c015814f00b9273e029813502ba01740158e0691b71bdc379839b0fa2002415f8eaf008e07ec72a82d91cfa095c15e8e9303ca015c03982a90df61be437a86f30d4a1a643488329069603940b182351c7a01b43c28787042e1ccc39b8f0f0dd619fc8be87a10ef21e441479127035a02347038441196a0304778842b030a02748c782ef1e1619948ca41fb8fa2002415f81fa8fa30024174c2cf0145054e41a877881471bec16a82c480130b5474991a5059e3abc05182ad1bd20aac734804700e6023c04981ad1c0e06a471e8153033200220a9c0471d5e1bec37c86a10d3204d40a9814f1e0e371c20b841500da3c3c33f8efd08d2103c13a866501761f4477185e11cfa174c6a9400981460b5474991a5059e3abc1568de9055639a4023808f035a381c04980730de6030417480091c4201540df91a902321dbc3b887370e721de43af8185014e1f448bd8ef11e1611cc8ca400985d2028c16a8e93234a0b3c75782ad1bd20aac7348047011e024c22380730de600243e88ef10a763c2c8838efd11b6132c4e784e71dc5273e23983ad00b20fcc3e087330faa123c3328f0e91b71bcc2b647d1888e1bd4379913508c211747718ed31dfa016423a83a903123c2c2b4856d0ade132c889477d90661f020c4c47500b2070c053875b0ebe1ccc39c87d50f8a12342a983f280133abc1568de9035a381c06080730dea0024778913508c211747718efd00b211d40c48f0b0386061405387790e7b20d43ae41898dea44d437985690b061062004ceaf055a37a40d68e070182111c03986fb0df21bd44e78efd0d0611cc004918f1e16236c3e8873d0efa062414482e71ab1236e03986f7086a10c414483ad11b63b8c0ea912c801306143bc877d0e6e1cf43ae87d1014e002421849cf888e1bcc88384671e163b4c8bd81c3234d0ba68d282cf1d5e028c3798d331de2) (ReplayFast.packedGroup 6 0x4628fdc0b3015a36828fcc2b1055a39628fbc7810e9720943a541fb80ae09640fd51f58dea11fc24191f39ce644d473851f180aa029c8d38120a3df1bcc26584d30ada39e28f6c0bb014d1eae41d87aa8b1316240ed51eb866230728f4c6f5226a11046ed845d1db1479e2e78d8c9bcf1bec37c86f50d421a6433f85e305ce36342e88de71a6638ea8f2c1e1046d46ce3c891b305dd46661558dd08e671bd43798c29184a18ec60e4099813246620fdc02b00b9026616a8098813739cc2ea8ed48133026c16c8733013207ec73951b5a36a02128c4c8350ea544be8c482ee83f70b6400486f5226a477a04cc00905b2026c39981fb0132093c897800923c717542e88ee0a3c31bd47138e330baa44d4718473381ca026c16c80090e66389c2e88e3aa3bf39c48eec5cf1cf51cce00481fb0c0a026c29c86fb0df21bd43798732a3b743ec3f551cd9db2474477a518d9bb647446f147398b6e1cde346918d0fd51cce6ae863b0cfe35620fdc0e5230e026c0048099049e0b6437b86f50de639ac71480570baa3a1489a91d1239a3a1c746847f038614ec053875d0ebe1cdc39c87790f9a1e2439991db03f608d28edc2a90dea175474291351d0e11fc008801503c206142188e59033201fc6ea880b808e023a399c05708fe029c3ae87370f9a1d6c39987a10fa20bbc00a8635086d026e07280090132093c16c86f5013644d48e8880b05aa39ac7468e291d0e12148ecc075239a015c8e88e8d0dee1bcc0e180a70ebe1ce41cd8789065208e28e6c0bb01663a242068daea37b0aa403a80570eba1d7c39b87390ef21f343c48237002200540c284310332111c03f80951ba9202e04d91d101ca002404c824f05b2202c8978605239a389c8de8e78a39b01cc02b81e512da1e1e1478787106a1e428dec00905b2093c04c809b225e181437a86a10d3214ec8d2c5e31aa145fe1b38b8aa25f01cc8e886f5226a03947198e731dd6070c0f284850fa202ec0598ee7081a36e2405c2e71015215e8d2878890174744072824f225e11fc302864310161ce43c488571cf2015c4b64857849e1bec37c867f0dea215c6ac896d0a76389a897c2ad05560aa403991d10dea44d46ee8e731cc63bac02b896d008e12143c387890e6e1ce43bc875f1016190c14486f5226a0394719808f23a2066477584850386029c0c180b70182392c8898dfca23f18dc6ab4ecf9ce636e44b680b3225d3a660538083164b1d6c4198750963f01240494967807a023a3fec96712fa080c4f447418dee1bd43798c710c6e31aa04fc03d007e06ca04dc2d909ca1a6435085eb0012026412786fb0df2026c16a809f1baa39ac74280ad09061d046d7806b0ffa1a0c7448663237a24d23fec6fb0df21a8c34c86910826105c33f8e910dd23a2c260866119f224d42838d928e8300a44298061046e1d1c00a87330f820fd204fc0e50136028c16a918705b21a6435085eb0012026412786f50de6027c3fe8e990e82110424b8ecf055a2c7c5928b218c6e2c82767c4e51ba6376c6d0896d0906214a74cc24f00d63a623fec24f0de602dc05980ad1b9e368488387fc813f027c05d80ad1bc1026e16c86990d4217ac0728099049e002404d82d5230e3b3c88f917f013d447e44f87418dea463c3a080b7016636a46d38db9223e18146a8518f88fe120c76a474189ca1bdc37a87411ce238c476a896d0c0a1e246358d510e72060477c4741a31e25b43c688530e8236e43e491cea31f1bdc37a8e271ce618141d68c6b1aa20fd40c087438f96029c3a1876490a71e143c687330e821d1c3e488529d9f0b6416a84e50d321a842f580e5001202641278e6b1d0a36bc24180b31d9e227c74383ad07ea1f043e487330e821d1c3c68061000608da77cc75f014d3b3e37d86f90d0645fc37b91871c523a147448daf0906198c6a98c6d03023b26053875b0ebe1ccc39c87470f8a214e8c7806081370b6427286990d4217ac07280090132093c37d86f90dee1bd4379806b01363a6476486831d9e214c6c68d5318da36543208ef9082a0b547148e851d0606041d491cb814e0fd43af91bf904a1f128dec6f90d321a4437583711b253be637c86990d221ba46c982d51d221b947454ecf8cc6198477c4ec980d6026400486fb0df2104c20b867f1d92198416a8e909d931a6437c86910dd21a8c260893519f2364c28382d51d153a6627286990d4217ac37d86f90d461a4404f8413082e19fc26086e91d92198449a8e9919f2364c3d085070e6639dc3c2896c9d9313947708ecf1cf6120c1d4896d07ea1e9e3c687e50f91027e03984e50d321a842f586fb0df21a0c04f87a712da1e143c487330e721e843af8e990cc63b6471a8ef50906070c0534e998dee1bd46c68c6d05120bba3d3c0730dee1bd473a8e271cf211e433181c31b1a31b405382890ec61e9c17744e580ae0164738409f80e61bdc37a809f08f2198c6c68d5318da0a2417787a10e661d6c3c280a712da0604713409f8de639d476c896d090646f204dc2d90d321a842f580090132093c379809b013e02dc05d84e51d323b2473a8ed912da46f63c687410f920fdc77fc4cb0ad93b2637d86f90dea1bcc883867f113e394c72586610c0a363274cc6f31de6441c16a8e4289cb02ec04d824f0ffa3a642728ec91de70b547444ec980d600f412786fb0d4a))) (q (ReplayFast.packedGroup 6 0xb6416e8e291c4e00243c382ad1bcd20ae416882a956b1d8c05347a38dea0c0c3d18a250d4a1a4419180d7029a1bdc52386f3153e0e2c53682cf1b360e6c907815d067a0ca416a8e2b1c4e075c7148787035a0ab46e64a6d9c5a039470a47a3862e053437a86f70606291c3798a9f0f4638246998197003e00640638deb06363834113838b05d238523d1c6f506061e8c1b2888a8f4703940a683030d221a6437c86f50d4605940ae86ed1c6e130c54e8a6306ae13e451d812714d9053637a86f70606291c3798a9f07161bd437b8303148e1a44352814d1c46039490791571c1637bc00c87a3169a0c8c41e8a25106e0bfc3d683788f471bd4445806d027236a20a6c7a30dea0c0c0a6888b18ea1bdc52386910d4a2d3455a883d106e1eb491b80d706462cac51252378dea0c0c53d86f3153e366c072812714da156c8d0c56d1c71053663a8303026a05340aa8d9b01ca37b48b3cda7222b00fc0364d9b9c12483c6f547df8fbe1fa44214c758f461bdc379839b18cb04448d04b4d8dea29ec3798a9f0df22d3454e91670aa215542ad8a8714da145c2c74b4d8de61bd454f86910d321be4376851d0a5e29b41bd8a868f471e8c7234b2b85fe0de23d1ce2d01ca1bd437b8303148e1bcc54f86a50d321e8c910834914751e8e37a86f3153e385453d86910d4a1a6437c87b10f7221140a08349111628ec8a7835d0ab62a74536851d0dd90c0e1818b2b24462d3463287a3156f391c1d18e948f4731940728e1500aa3a5437986f50dee065c0c98d330042031c0cc8dd91bf201bc056803101021d4c41a875d0f462adc16b844505de3b0475a866308fe3adc0539107038e3aea55bc6910d4a1a6437d86f5058a0d241918ac706a22ada632c0e51b35317e37a86f7222a315c63a8c5f18ca31ac2aa85ef1e11366e35286990692364637a86f7248248fc88a4d8984820d1a3c3c0571c52461c0f2878723252d3691b8b2b8606488c5a686910d4a1a8434c86f30df61bd491d8e2d16560bdc920838b1b360d1c13982451c7617146c885ed1b112cae91d8e2d169a1bcc37a838b165549061c486f30dea0e2c614523b81ca1a9434c8349169a1bcc37a924105ee2cac563838b24763852920c6a50d320d245a686f30dea49041c5838918514906352869906921a4437c86f51c2a48ec5639241042e1bac75e8c15184e17e461252418dea1a4435286990df20c8459f836706ca309c46786ed0a5214bc91ecbe50a8a302a91dc6910d4a1a6437c86f506620d441ae8e6f04e60c8491c4b4d8dea1bdc1788ad48607488c91d8303247a2d3291fc38d17912d3671691150d221a9434c86f90dea1bdc1c68bc9068e09cc19086eb169a0d9c63a523d8d221a9434c86f90dea1bdc072834917920d743758c74a4770c0c9119237055248a407291150d4a1a6437a86f706922f241c68e9524763a0291bd223245748ac71647698df21bec24c86828ecf0e348c94303a4460c0a1bdc6c30aae1c32181c7671c5a455c3b387691c5a039470a8055055248a474092371cde464c3c687e50eea0dec18187b10f72211405e80c71bf204ec08c811d038e1b0c3865237855248a474080e50d4a1a641a492371d2a48ee1568dd9074634cc72352378d221a9435086fb0dea09cc72e83210b8a2cfc1018c148ed31d9c91b8769244603941988e14a46b3ad423f8ec0a4531bd437b92348ed303949118e1500aa0aa437a86f71cde48ec72e827503ce09cc6d982a71d2a489c0a28e8101660ab402e8dd90e92489441a8df90ed202fc1a89228a477455c352869103f20c8491186990df21bd40638df906360d7491cc6eb176148de3b38e2d06522ad291ac2a7003e455a919c1df054d0c0e3b38302a45f031c0cb47678ece0e241c5922ea46300bc030522f8de61bd4614922f1c4a1a4435286a10de61bec37a8321176617141018d88a45f0e1c3528699068e09cc915c39d1c551d9e1c480e5070e0e2c1bdc6a50d321bcc37a834918510c0e1bc837b06060c0417f922b24460aa47168db301ca38549168dd912ce48940d48df91c8e04dc0728e1512ce06a472381b9244a37e402a81190eda1dcc419880d0ece1e2c9149193006e39bc13a8e5ca45b0abc1568e5d04f23a52915c6f7244638b40728e15245a391c0cb8d33018e37646fc80a9027248aa916c0e51c2a02c409f922ba44e014c02e87470e9220cc41a87850ed2464c73792291bb20abc1568e5d04e63a52914c6f7244a37e407081990325489637b9224a44f1bdc014802b1bb237e4912c0c703560652911c2dd059e0262910c301071e0de26e4c13f027237bc6998dc8a43b119c04952138ed220d43a44a1385c21bcc37a921305ba002490e8a13141a18dc8d48a0ea43f38a43028e32a43b0b6412b826b1cf5486e0b1806ca217442c6d3521984ae39e2580c6f30dea2cac5878b0115d6134c2158ed4a42f2c342ad8afea42b000c030521385c20b7404c51f3890211f48f9521184ca395a907c0c722ad4836906920f1b92066c6e6520f834606746f6520d9bde388c0cf8dcea417392c0dc8e18a3f3390c0db81b91c5203947085199a3f246646ea5209890611fc23c91e9231e103477352078dea3a1c89a8e848fa307943e852058dea11048f484470052020a901c1e50baa08ea900c057232608e42ea8e84a3ff20943c451fd8272) (q (ReplayFast.packedGroup 6 0x3a9c16c8099243239e42f585d514894a9678592a505b239e2952c48300e2014c0f282cf0baa4b2c1184f09a4ee01c40e083751e1149de05480b525493c2678586f5226a3b742418053014e1d6c4198751259e3a9c7848c7b1dea227c9618de298f71bcc37c86fb0dea1bdc24386630d0631ec31e8c729e1349dc78452cf8dea44d47858edd0906014c053875b10661d1c3af88250f8a1e241668f0b1dba120c0298e7903ca175411d83f507ee0ca419a80050996387c02f92cd826a04c2764c1890a6e3c2c37a92b3226a3b7424180711d1a0b4c73c85d5259a0b5475d81c11d914b3629b8e8d01660b2c7534ec985a639e437a91351dba0b2c76492cb84b23a9a964ce791e161a8434c86f50dee3b74963c5eb258b175463552c3855a4a2c95e52c18dea18dc31d874102fe27c2760c0091d814afe0298e7d1d5e3b4c12c9230a57b00a404252bb8ba23bba950c0b325414ae61ce8e9ca4c73bc435086990de61bdc93152b784b21f42931c5eb013631c2631cee70de61be437b85911c9615dc6314ecb865a39ca0c4c07100a61bd40c48537256644d416b84451dba3a341d88ecb005e498c77a889f1bc602a416882db1d4e39e415681e504b20a3403092b58e961e4a931c07100a602d423a82d105b60b747538e791d7609640e09262a56714dc29c8eeaa39f11cc02991cea563014c1fa52af816602a46eb52ad816612042e99276a557096411852a1859e3a72938c3a11c953a661f9805f164b132c09a812c8313062416e92a11d7506260bf818100e2014c74c8189090e0b4416e82d724e23a049348e95015200a41568b250101062674c80710df61bd49558441088a111c1d383b108e201dc16e927103124a3a955ce990a760b7475a52a186ea0b5c7464e9986ea3a6416b928c9d330dd429d817f030201c402986f509024aac24382d71d0e4a8422080a90052111c74c52ab8a761bd49548441088a111c1d392ab05ae3a22955c071031302d40c452a985ae3a1a953cf0b09a63882952cde3113e3bd2951cde9113e3bf2938cebb1d6e376429d9270a5433a346ea8e890a76227c743529f9dc639248c78479033a47a294ece151c324a6e93d9280a4c31d8440687e31d023a147218e8d1d261c1c2af85770aea4982928c70724a1461672a8ec1230a0dd4154818b00220a3294cc765014d4a5e70f853b1c314a56785853b22f14a4e710847f1c314a46903847f1d2545e637a9178a51f1bd47598ebb226a14ec75a528da40e14ec7464b4da30e1bcc37b928d18ba062c0618b4ca51b49041ba8e111d1a1c1c2698560a517111c22052898092023a943c13900bd4a1609c811aa507014c09f811aa43f035c90f8e3ca503181421b527f8aee48ea93ec6050a72315a93dc375002600540c5842f052549e61cf8e44a4ef09b4764c0531d9149d689a8eeaa31f463c771847b1de149ce3ad80a6a4e3227c75a526f80a6018a936d1871c52079411851b98dea11f424091b8a4d70e8474e52698dea11f42408eb524cf44d475951bba3763baa932c3a11c85498e053875b10661d1c03052619d16102c744525f8de63a0474387070a76355a92ec60518ad08c61188236a4971bd423f84832495207e41b881f0d191d5e04087570f19496e3ea848ca49b1bcc37b924d07120e3462e525980a6094c016805ca4af1d2c3d249cf939e018a92ac13f0162096456c5253873e3942928c6051dd5493e014802b1ba648946f951f38dea47ca8dbc39f1c152b66029917b0fca1e3411a801100062b628bdc0530e9a1dd48db4485890a45ea42bc8570471493637986f7180e0e2c5e0524b9c9644d4724524984c23af2923c47d014d491674a83351c251cf600b80a70e7a1cd2920d2411c790ae60f482b8a487137c096524186ea3a4a3dfc8250f7d48fe1658e6a8f971ecc3e54b25964a029a909c0a72426123291dc0a70926484e887875a81c3484c07052399cfe0dd474a42b98dea1bdc15c82a6948f2a7c52352378096468e0f38226a323014c054808100be1d563a58754a2cf030c08c4e4f82a2051c6f54de78df60b2416582c69b9320f43d6c8370f59366e37b819322ae031c0da807701ca37246f5814b1c15035e06b80e506061a9434c814d90060d2206bcde701ae37b40a6824f1b36459a6f3cde71c56035c6f6814d1c9e05a48c84e4f9bce468c7154de781ae37b4181814d049e1a9434c8de7007e01b40af82cf0691379e6cd8da69b7f1a9434c83468eb31f6c3d987589b37366c71d47578fca1d5a6cdc26f0299035e0a6836301ad319615f880a8a3b0b3c71540d781ae1a94348832318ca053437a851d06de2ec25d9c52d0a36159a28ec6f517161bcc5d986910d321be4376851d0a5e2df42b3855b1c71319606b86910d4a366c1918c649b370d8c0a64c75813e01b2632c14d0d221a6437c86f5116e0dcc91c4b4d9c3e1c1c7104b2b814e236e46d805e832b006401e81b503292a7e54f8e0b02ae369254fc147028636a2523ce1d1c9e04fc6df47a38f8a1e1e1d683f2860736440a686f70de60e6c34886990df21bd41b7835906da309c6148c01119e1bb428e852f17e6159c2ad8eba829b1a4435286f50dee0c0c0a68197018e1e1c51d8351064628923c3c7a302221a9434c834918ca1e8a0a6c6f30dea0c0c54f86f7148e0e2c0a68e2d059e0e6c715832905aa) (ReplayFast.packedGroup 6 0x481602981890de615b426585690ade05f41f782d11d82495421d84830d321a842f58071240a4a4e241874122230fdc88884928877120c1f786f50eb61d7c41988250faa1f1424683f307ee111c1d3843b013549560be83ef05a23b0424186990d4217ac0c486f30ad215bc2b684cb00e2014c1d683f30f821f1441988250faa1d7c249848d0856473c902c181014d473e32e86f30dea1bdc63b863b186d2a8e54a8a9b0c7a2a8a774c75f104a1f143ad88330faa014c37983ad239e0fcc2ea84cb1cda159c3318ea498db175463d8e6c986f1bdc3a08c6c82fb062435286990de61bd437b838702fa02c405980a9016a3b0c61b83751dd20b348f49205220e392c7248e4123a20b441a78e0b1caa0cd43028bc8a40b0e1c2a886a50d321bd437b8ee7239a4b3473a834f066a0b445e486051df93ba60c4817d016202a405a920501663b0c61b837500b61bcc37a83ef0ad20b34774889f088239342308583083548163798de1220e373a774c3ef0d421a6437986f50dee0b442f58291220e392c72a8e410c0a4b12148cee71dfa18141484ec38de639148838ea0986f1bcc3aa91070596390a3aac2cb1d110a461f786a10d321bd437b92c71ce905f60c486f50eaa0dd41488425226a05f461b8ec3059a4b54769c47905b645e2761c6f5031211141d891351d861bcc2b483a70882111c7388ed305a23a6c12c802f00a601843a488350f7a14fc1e44ed38dea110489a842502f61a8434c86f30dee45e42f5847923d23b6403b910709324a7c0d889a7258226aa61bc17d03120a443aa848308ea30dc16d8ec58dea11141d886f30ad21104168849500a639d47508ec504b200bc030874710661e147694c378dea06243798569084f110424a8efc82fb062437982910ad215bc2b684cb0dea11141d883a70882111c89a8755038201c402980a70eb61d7c41988250ea21f543e2877125263b0c017817d1cee0b3474d848d23d20ab4042417d85221bd40c48445076244d437985690882111c1d3856d09961d5403881c100a6029c3ad88330faa1d7c41287c525263b0c017875d106a1cd43a8856f03ca005c0be848d24090a463aa83750382062403880530de649542b684cb24d60a4476a91d109ba386477480c3028e046c3b9880d0f2a109c16d8ef108f23b9c8838e4b07420b3474e44279c320e1c35286990de61bdc739834f03ca0cd41498bcd15b2190412c8ef105a23a72148c1890eaa495493586f30ad20dd40e080710dea1bdc23f8473084e10b461b92a305b63c1c77e8773093220346398795059a0a441738eaea5471bd437b83870d4a1a6496882d1231e4a8c73e91d1066a0d3c5e452d1870e1a9434c92d125ab1bcc76c8e9b220e0e8472452cf89321a1a935c6f307de11ec23a918f1dce441c72582d124d549560e0818900e2014c37980a70ebe20943b892550a723b548e88e190ada030c26584dd0236051c7744f078de615b426580531dc64a8c26e80c30236051c78352cda39a386a965c0530b9a08c412c92b384c23aaa951cee323a2388229bc1c100e214da92ac75500e2070402980a70ebe20943e2875d106a0dd40c486f30ada132c1f9877900e2004c2a18182a36b011c04b4ed3865a464a752c56f09251d560e0818900e21bd437b8ea5084a44d42208445088e008c1d89255254a0b4c16b82a705960aa43aa91791ce23a6c761847904b200bc8f491b525991d5624184751da64a8c95f802f0eaa0212952c6f50de615a42208425240e11d424a8e88a4ab1bcc2b684cb0dea11141d883a7226a014c92a82d305ae0b2c053875b0ebe20cc41287470f8a4afc94992d51ce14a4e02983f2a4ab1bd422283a7084a014c903874325513a960e081890de61e1c9678ea50906463c23c847f2522474477382d32526441c8fa83351c9649541658e9c9d4b07040c4807100a61bcc053875f104a1f143b88ea505a63a1c9598e8523a238442b680c30996137408d81471d153a9696780710382014c053875f104a1dc40c486f325a60b2c9528e770a723b548e892cb1c3139de02986f31ce24744707856d0186132c26e811b028e39da08fc053248a3a947098147023d4b563af88250f121d6c41987a10e8e014c37a86f71d36096496682a9054e007c0ef81e9046a3984194833524b2385c09a812aa59b1bcc17783a10cc639248838ed8a54b01c40e08053014e1d7c41287890f8a1d6c419874707de4a94739809b1d3a096411b8239002a000c194833507f2017470c84cb25994a960388053014e1d7c41287c50de60eb495252d380e2070402980a70ebe20943e286f31d0e39ac9698e8523a24b2c70852d380a61bcc1d685d51dff3bfc1fc52cf83121e1c1c386a50d323a4c77882d3259e463c21692d1a3a20d3c6c852cf9d260b4c73e81c100e2014c37980a70ebe20943e292b31dc6474471092cb8ada030c19a84cb23e14ace1d692a980a61bcc952ceff07e53b261658e928f0f0b6c379856d03820b443c38ec923a2137416b8e6b1d1639fc708814704b20cd456c4ec99d9249de23d92a88f0f07040388053014e1d7c41287c50f0e3b2490cc6f30ada132c0e0807123a20b5c73585371c213b2616b8e848f0f1bcc2b684cb00a61e1c954453781860cd48f841898d421a6437a86f7031214dc78592b3226a3b7476492771e123aec9528181059e)))) (q (q (ReplayFast.packedGroup 6 0x1bcc37b82d118f60704038805303120b440538761101a1f8c0be86f30dea1bdc0d083ef226a3b248d6837518ae494462e51ada35a07040be8707232e157c1658e8902fa1a6437986f908163a2c8a184fd1ac546163508699074e178c2014ec9838201c402980a70eba20d43e687910ef205f4764917906ea079493d8431030e0a34223807f03320aa404a8de8834305f435086990de61bdc2f592d90342175462a8d5706ea31b638391ac83431d7441a87910ef207040be80711d920dd40f2818703160a348c280c10552381c0d091131bd1123638391dd1aad0fc693d81870a9e10c20c4c48d07e239bc0c4817d00e2014c379856d0ad20b44265856f1d8231b435086990de61bd41f784070baa17ac3e08d571aa220cc31b9292a58f1f0c91fc8350f990fc61f8848d88ea11e423982d122f10fc60e0818902fa01c402986f30dea15b426582d1014e1d743af8835104a1de43c887cd0f8a1dc420383f11e0e39dc89a91d10a6e4a7416592d287e31bcc2b684cb05a201c40e08053014e1d7c41287c5080e1d7441a87cd0f221de43ad88330faa1d1c2b4856f0dea39c4771848d088e0fc42208ed487e305f403883f125024b5a203c0530fa106260be807100a61bd40c48e83080e3aec7378eb3038644d475a82d11d82029c3ad875d106620d43a387cd258e4b42741c6f508ee11cc8dd4407831205f437986f705a24b642038c7b9cf239f43838c5d06ea48fa203c0710382014c20380a6969b0cb411d44078eba20d43bc875b10661d1c0e0817d00e2014c63d840706ea062c0008b4c880f1d8440687e30eba20d43e681c102fa01c476491ad0e0e157c2b982cb240e3a2c218840708923a0a96cc6f30dee3b74771870718ba0dd496bc2cb1d094b5602980a70eb620cc3a38061000608c2968d28108754b1e0298005249201828d6c2cb1d19469e0248090a32f1c1c2b04c7b8eb620cc3a38053000a2d3612e806087e307040388053000a49ec0308e8504a60ae4730418982fa01c402986a10d321bcc37a83ef08ea0b442f581891d7639bc76081c30baa029c6ab8d510eb61d7c31b8833104a1f543e284930aae1f420c4c2d108ea05f4038817b00a61a9434c86f50382029c3ae875f0ec220d4412880d0ef21f143f187d109960fc42228021059606245a643f18ebe20943e2875d106a1f3434c83ef0d4217ac23a817d00e20fc49588c7b01361754940923e98f71d7c41287c508ea05f434c83ef0d4217ac1f892b1153f39f44e7c5d31e1d0fc637983ad07e23bac77887071aad1f461f783f307ee0e9c1d6929f01363bc221dc2cb1d010a4e3528699068e04c20c4c347026505f60c4817d052602c405980b50eca0b3c761429385260b64149843b02fa1bd4759913505b648d48d34293939e10ec0c486f30aa20a4c54f8c7b0fa2441c77991d1232d45f606192829de746b474d47d180e21bd473a8ea11db24b3412c9135037e3b9c23f87d11de531ee1678a9f852618cc21d817d0dea3acc8d3913524690a4e0be8ec105ba06240be86f30ada15a44e7843b0ade132c038805b0dea39bc7598eb718f61d9489a91d105ae441c54f81b71d6a385474091a7085a030c0f292830eda1dcc419880d0efe1e540e9817f0525273e0be89cf05b63b0423c82d9234d292628984ee939f121c21d81890de615a42b7856d099605f437c86fb0dee273c7608479234e0b3c3418099240a47448be8663258e06fc0c08e0f04b22922963c66308f201c4029923aa5271f54249517d80e205ec736917d1c26030c19891f0a40b121c37c86fb0d061a8434c86f30dea39c474d85eb04b2198c55151a788760624379856d099605f4038805318db3acc8e884dd1c2a3ae406181bf028e291605391a70235273e0be82d108761bd416e8eb3139e44d42398eb4939f10ec0c486f30ada05f403880531cde3acc74a825923a2137470a8eb9037e051c4e7443b83121bcc2b684cb0ad205f403880530876291416d8ec105b2120c63d8765036e055c053875b0ebe20cc41287470f8a017c00283f2948b10ec90283ef02fa062403880530d421a6437986f718da3b042f5848324aa1f14412875f014e06dc0c08ec30eca026494991071c82175412c8a44a5271a641f786a10bd61be437d8e750d06175461b47658de61d92636c43b18da11ec0c486f30ad205f437a82dd1d6e3ad4774c495088131ee75b85811d7131b621d920503121bcc2b684cb00e2014c63680a70eb61d7c41988250e8e1f141f983a7000a0eb494f80611d3a09647394c6d82fa062437981b705ba1d9675b91071c8d10ee90281890de615a42b7856d099605f4038805308ea10ec16d8ec105b23a5433184930fb21f6c41287b30f8a1d941fb80a7030231ea21dc475240a062437985690ade15b4265817d00e2014c9608ec118da06040538ee9087531b634c83ef0d4217ac6369292a58311d402982dd05ae3a047378e9503ca096495483f3074e0eb494f8eb4a5531bcc37a87c10f9220cc3f287d50f1a124c11b865d0b9a196a902c2cd24094a8e2898592a2231734888520582fa0624038805305a23b04241920524aa1f14412875f014e06dc95182cf1c8d4a8e3799107059e3ada92ac48307de1bcc2b684cb00a649541d383ad253e026c1fb529f8dea111292ac483255148160be82d11d8248142ea82cf1cdd) (q (ReplayFast.packedGroup 6 0x1a646b086350bc6355a000c1891d2a0704038805307e2029c3af88250f8a05f432282d300011916757925524b90fc60c48e95038205f40388053014e1d7441a87790f221f34322840705ae39fc91c83f08c8b062474a81c105ae00060008e7e80bf062437c86fb090e017c23a847908e645e476982dd0d0e11e423a847322f23a0c0be86a50d321bd437b82d7240e191489a91d11d6a39cc1a78e1906ea0cd45e0464588e611d423c91790dea1bcc32d86a10d32179a203c6f52381017e243818902fa1be437d805f0d06191400480991e12101c0c4805f0c8a0b640048099240a39b48e486f5226a3a740be8605256629ea322c48703121be437d805f0d06101c0be807100a61bcc37b8645164a0b4c8ee81c1014e1d7c4128771223e198c8b88c591cc20dd4764856ca23f017c59282d300e2014c0be8407090e062437c86fb0d0619148ee81c1014e1d7441a87910ef21d6c419874702f646b2592c645090e062437c86fb00be1a0c203817d0de6447c91981c1037e2c942c0523380be191424381890df21bec341840702fa01c402986f50dee49047608e6f23ba198c94982590b9a44bc11882a92465490602f8645090e062437c86fb0d0605f437986f72482198c6b0838b18b1490602f807100a6029c3ad88330e8e191473e8259232f01840019196a3bb1bd47608eb31d02198c89a9250a35b3a4c92091dca32f01c402980a70ebe20943c4817d04b208d48c2c329249945c637986630e0e358288fc6a10d323b8c2f592928c8b121c0c486f90df6017c341840702fa01c402986f30dea3a5474d8eaf235a070489a82d31d3a029c736875f104a1dc408f8ea70e0e447c322411f8de615b427384cb09ba047a322c1c100e2014c05387630fca203c3b0880d0fc61d7441a87cd00be05f48cb87070996157c3228489230a10c288fcd5d0c6a358202fc2dd05b6101c379805f038206fc2c08eb3164b45c470a405f880e121c592818902fa01c402986f30dea017c7598e6f226a0b5c12c8eb51d02029c0f2875d259620d432d87790f9a197489782a9055a0aac6ec8e5d008e024c0478447033210d4144818680bf121c592807100a6029c3ad875d106620d43a387790f22447c1ba805ea23f121c93a8b25831201c437986f90df61bd474a81c105ae0b6c73f8e6d03ca4b2c343865a880f121c0c4817d0d421a6437986f90df61bd41f78b250d06101c16c80090bd64a4c6a98e6d0baa444688f8d50880f121c0c486f90df62c94341817d00a61bcc20382d3235a49ec0e085811d8215b42b486632526132c2b79110a4f72c9420382d302fa062424386f90df61a0c8d6807100a61bd4053875b0eba20cc41a87d50f9a49ec7608e810cc6215c247928b1d6949ee592840705a601c402980a70eba20d43c887790eb620cc3ea874702fa062424386f90df61a0c8d6927b06ea477293dc6f31d26198c6b084930e0e15bc2b48e8c880f121c0c486f90df62c9434183ef02fa01c402986a10d3217ac20380a703823b049498e94880f0fbc34c86a10bd6121c37c86fb0d061bcc3ad875f106620943a387c50f12101c265856d24ba49ec949c6631aa549ee26580531cfa4a9c12c806100c6000c09a8235065204c292ec3ef0d321a842f586f31d2a39b47578ea70e0e17546ab4b2585ba062416d86f3164a07042c0856d0ad2132c2b792c0964b121c038805324ba029c3ad875d0ebe20cc41a88250e8e1de43c887c50f12000402f83751cde09648c9806100c60ca4002813507e6132c08b81311c29017e0c486f90df61a1c8ee400180e2014c0c480a70ebe20943e2875d106a1de43ad88330e8e0a1c0be9239031602f4009800101860fcc02f8b251c25497692e927585ae499e0388053014e1d7c41287890eba20d43bc875b10661d1c0be8e6b1d02096403080010006062c1c48234a4bb062416b8e7ea4a33ad43028d58a3bb05f403880530dee062c62c800100220184172828ca35b1bcc37a86f724723abc62b8c5d0c6e31628becea709a6384a6a9c6f30dea35846ac863d1aa53c26331826914f93c1e74a8edd1d5d062616681889dbb1bcc37b83750e0e317276dc56d149215a2764c4cb00a63a1427384dd1c223a2c06181470235398637a86f71dba3a34785913506ea49747754ddb82fa01c47858e8d1e123bac42bc3ad250116060e081c31d75062616781888343215c053418982fa1bd40d0818905a248d42139266831306240d0817d00e2014c37985811d761d940db82d10ada109c26580a71d661d7c8e888251c2a1dc48be4581834205f403880530dea070c1688ec1014e1d7441a87790f9a109c75991351d6a0b2c7408605250210d4009854f0309109e7608e6f0d421a6437986f50dee0fbc2ea85eb1aa231546ab86370596354c74082f305122c1a0d0c18902fa1a9434c81a10b020b442138e490eff1bcc2b486f5231e3ba476c44278de615a437a83ef0906109c8c745818dea0b442428f0b090611fc93a92d883430704038805303420b44053875f104a1f143b88c7b24aa39dc0d08189038201c4029817d05a2029c3af88250f8a1dc463d92550eb620cc3bf87470de615a42b7856d0996154435286990a6e4b3488385811bb639268e8834f2499376e7248edb02ae074c92c8199033a39846328dda98f71bcc2b684cb00a61f4478341a182fa) (ReplayFast.packedGroup 6 0x7140e48e1f01ca38e2000c6f502fa000405980b50022047c9578ea1113e4a8416e800905b202645838e6c823f0b3c008c001016a02cc058817d00220fc408f8ec31e0e3a9a08fc2cd07e205f400080b3015202d4008811f0d421a6437986f51c9237647608e6f113e3ad43028d5d249229ec17a8d590c76469221ace6f1d821a8434c86f50bd63acc2ea8d5087e305f400080b3016a004405886f307e23b0c74a8eaf1cfe3a9c16987071cda10d48e98d56886b000405983f1002239fc169864487e310ec1668e4883131a8434c86f307de17542f58c6d1aad047e35086990de61bd437b8ea11d6e3bf43aa837518ae3174302863d1dce315489a82cd0bd500461688001016605f474a924d05b636fa000c17d03120004008811f00120b6404c8095090647d416a929104b210d208fc2dd0021017e74e847d1d4d0046000818902fa1bcc37a86f700220fc42428095023e017c1ba8c5718ba190442b405f80020fc4242805f0dea48d47608ebb226a120c3bf43f185b6354c63d8001014a017c029805b0de6120472492691cde3aec75982590ada1d9488384e709ba132c70a8a4701864a0c3b688330e8e017401783f09c9305f46edcdbf249912066a98c7b0022000437986f508f612046ed8ebb1d6a3ba42b44ddb8002120423d805f031205f41ba8ddb1d8a49aa6edc2870df61bdc775889f058a378c1568ad09aa70044000805f02fa1a9434c86f50dee3adc16d83751cea354c76c91351dce11f496691cd066a0d3c5e04d5380020b6c02f847b09023b9c7628ef498f70b6c0c48e95002200040be86a50d3231ec74d840708fa39247534c7b8002017c0c4847b09023a747628ea68023000402f81890de61bd40088485012a047c592848308fe3164883877f249644d41d08eb498b31bd48dd4b258de63b0442bcf0b0f9b441c3c3c3a11ca9047e000848500be1bd477e8ef5090611fc3bf91351dcd02568e18eae8023000416b8e810022481c212847d0f0e3a32008c48124ee4a947464001831205f40008011012a002416c8099023e09a421ac05300b61a8434c86f30dea1bdc5208a8114f618f414486050c6e29e476791350bd5047e0c48011012a0b6404c8009000205f4038817b00a61a8434c86f30dea0b547358259150229ec31e863714f217ac1f7920723b245cc05391bd225d025616e80118002017c0be807100a61bd4592811f05a6029c3ae88350ef21e443e68c5918f6215c0088ec11d6644d475a8605250210d40098015088e0614147819905520ab404a8dd880232c9403886f50dee0dd462b818b030e004406080c303320a3415482ad055647a46a9929d1dba181473091d11da9215e63d8c5900be2c9403880530002029c3ae88350f9a1d6c419875102fa1bd46ed8eb71d82215c75a889f258637626edcc7b18b2017c592807100a6000408f82d3014e1d7c41287c50eba20d43e687910ef205f437986f50dee0dd462b8c5d0316061c00980110182066414682a9055a0aac6a98edd0c7a3bfc6ed4d539c0e37a4734804b011d31ee000811f05a60e747404c5985b6047a1f8c4051d61047e1f8805f164a01c402980a70eb620cc3a38001023e395c75b46458d421a642f1411f87e2017c592807100a6047c053875f104a1dc40c4817d0df21bec62c8e7d1cee191473c4c5980be2c94000825900e2014c053875b10661d1c8cb43f180be2c940388053023e029c3af88250f121d7441a87910ef21d6c419874700020fbc1f88c5906ea39bc76082590baa25b262cc6990d4217ac0c4817d00e21bcc37a86f718ae31740c5818718aa004406081990c7a0a3470392bf05520ab4026880b811e37a21f8c699023e1a841f785eb00be2c94000817d00e2014c37986f50dee0fc47378e811d8209642ea8d510462355c0ef8637091b0a9c154912e87e305f402f811f0d321a841f785eb164a01c402980a70ebe20943e286f307e239f492a848d1cf10fc60be805f023e1a6435083ef0bd62c940388053014e1d7c412878900021bd437b825907e2202c32e912f05524934153832903be08d2405c6990d420fbc2f5817d0de61bd440585d52222354a405c07100a6029c3af88250ee21f140008c7b1e164ab478743f187de1bcc37b8e932402175462a838f1aad047e02f8b25000201c402983f1023e029c3ad88330e8e31644058e579d6639bc12c840524623ac2405c07100a6029c3ae88350f221de4000817d0de61bdc1ba8c5d0316061c0088199051a0aa415682ab10161d9e02980a70ebe20943c482590ecd316602f8b2500e2014c08f80a70ebe20943c4800102fa39d475b8259230a464a592c1c1036e1d942c043f1823e00040be807100a6029c3ae88350ef21e441f88e6f06ea062c0c3801103320a3415482ad0556202e6e9880b1cad0fc63af88250f12014c12c919312da0ca42e9924d1d79047e00082d71d020704933400180be06240be86f51d42000408f8eaf05b2026473683f1080e2c1e16a8e7f0c0a097453d43f185b239b475786a10d321bec37a86f707de17542f58d5118aa4724143860505123a74583889f0589047e16e8001831205f403880531d2a07041f88eaf014e1d743af8835104a1de43c887cd0ee2000474d8407023e0b4c94d8e7e823f3a5475781c102fa1be437d8e6d023e3a9c322c7070cfe1bcc37a8d5d0d42))) (q (ReplayFast.packedGroup 6 0xfbc00080d700a61a6437986a300ea094c053875f104a1dc42b68569099613bc2c18d9b0235051e6a986f7032e031c05e80e507de463c00080d700a6051c03a80a70ebe20943b8825304c2181495392851c0d09860298df509023a32129ca471c41051e0298e871c3237f477580730272134c52240a19d3a39fc3028eae80c70fbc02f81c900c6039444f81c900be018c34c80e507de1bcc3518edb00be072403180e50e6a1bdc0cb80bd018e0fbc8c7805304c2029c3af88250ee2215402f81c900c6039413086f7032e02f43528699069e1cd41f7918f0142051c91482a904a50986351869907de13cc35085eb00ea3bc470c8eeb0136134c428425384b20fbc34c86a10bd6014c724912f0baa1d041c481a0828f3a749228e1322fa01d48f840a180c6039439a83ef231e014c199864504a63a7403981e501364aaa031c3ef0d321a842f5918f00021bcc37c86fb1c7a38ac7198e270baa018c0dd80111c46441c3418e35186e198c1c88d9480c7175403a80011c5609640598053065a068202fc2db00c6072400086f30dee051c072919f032e066406382d700be02840e281bb0022227c7098deb1c22382c2b684dd005634cc70e8dcb1c9e0ab48c8405f8392018c0a380e50e6a1bdc0cb80c705ae02f402986f300be15b426582611cd6383c6f98e7300e604e408d8773101a1d843b380a684c31bcc02f856903921be437d86f504c2196c524c49b0d0d0986379805f0ada132c0e48063028e039439a86f7032e031c16b80bd00a61734130825918ba25b403981e50f1a4b2c3f287750ece386419a81208ecf1a9434c834f0002035c216924c84c307249228e131bee3aac09c826115b1017e0e48063028e039439a86f7032e031c16b805300be39b4735924f1c1e37cc73c8073027247cc0538e7b0eb609b48ce405f8392018c0a380e50e6a1bdc0cb80c705ae02f4010805f04b231746df8c7b0ece38645248dfc98f71bcc37a8c7b0cb536fe70b8a491bf531ee34c86f90df61a8c20184ed08161a1a3b3c1e500e6014c2e692cb12da11f43c68e1f1c021f9419a813922f5017e0e48e9d1d364914709805f00ea47c43b384cb080531766fa8a491c211d9e73f805f03ca4b2a0a3c0010de638ac7198e311c4e02cc12c87670ada139c26e8e091c6e071419a814715b11d9e00082d71c52079406b80751c56096405980530de61bd437b80111c7246e496587670cb6197489782890a6a3172031c2db07de018c072889f03921cd437b8197018e0b5c1998e9d159b39cc70c8dfd04b2292619a813915b1227e00086990de61a8c0e281bb0022382c2b685690b0613ba39ac0b1016647149574333875a11ec03a86f7032e031c05e80e500a6029c3ad875d0ebe20cc41a88250e8e1cd43b8878902ae0ccc42ace0f1be647bc94243338dee065c06380bd01ca014c0f28017005637dc6f58259066a464a0abc6f7032e031c0728e7f1bea38441998e6a80c7000471982db075a11ec0e480011c5602cc3798e2704b20b5c71481e510aa15b42b480630a2638da031c6f30ad215bc2b684cb0002014c1f987c1255220cc71a8747220e018c0ab8e2290ab00047138075002238e49568e3a8eff00ac9434333827207ea0e4c00101ae1bd437b82d1039238b4760819700420ccc302843b888a3ad2199c43b03930b3400086f50dee072419991350e73111471884a58042065a199c1c905a2000406b80530d4a1a6437986f71b7e03940cb834f017a031c16583330ada132c19b84a50c0a39cc70c8dfd03ca0cd409c811d0ee620343c592bb047512960728e871c22071415c433780a638847498e7d038a0cd46368773101a1e2c8c982611e1d0cce16586f7032e031c05e80e50002035c02986f30022094c15c920718b239cc70c8dfd03ca1c1c19a8139179a04641448773159a2034179878b185a18d411d42b98dee065c06380bd01ca000406b805300ea11fc3028e6b1bea384409c833502321dcc4068761014e02c40548e431a663752129c00100221bdc0cb80c7017a03940298e931e1631b403984850ee620343b0877f014d0726168800100a61bcc37a81c90ada132c15c8425088211142238021074e0ec48ab8e2f1c7a389c8f0802f09060fe43e087c30f9220cc41a87e50f761cd43c683cb07920b2c00080d70b32014c8c38e2903ca25b4901801704c2094c19b8333094a1ce215cc6f3039215b4265856907de0b4434c86a30572039452442b987de463c00080531c7a389c7198d530baa0eb415c83f91c4a1f240f082530fca1e3411b41c98d320b4435083ef0bd6000402986f30dea004463d8425088a00841d391571c7a38e48f084830e0e0fd442a87c5104a1d7c05380a90392227c6e64c7b8d320b4435083ef0bd6000406b86a50de61a8c8c78dbf01ca0d3c27982cb0c8a01cc724860501363bac70c870718f5392637b8197017a039400080111c424a9c73e833523e21dfe05880a90efd36fe1658d538002487a63dc4d31a59191634c86a107de17ac74687550c8931b60298e211c0e215c73e4b2b9c3237f4039802b02722caa583c1c51c423864523c6051c21215e19a91fc8eff39546998de88eab3a4c2ea8e6a8c8b1bcc7498e6b1c221c1c19a8c228903134c94243f18ba638ea0e4c001016202a405a8e4d1bc234cc71a417d87e6047e3be87468023) (q (ReplayFast.packedGroup 6 0x30d2070c3750de61bd437b80e10c0a31dc38392c881c31a6435085eb1dc63c2c29d80e08273164409c8efc82a33af48f186050cbe36320a5c605239e31ca0a3c291259904e637b83751dba31442bb8e5481c31bdc1ba8edd153e315206bc0010d421a6437a86f71b5a36cc6dc8dc706ea181462b910b23a217ac9628db6814b058c28981da813b058c149400d9dce02e47254009a30e00043798daf1d0e39ac02b82d11d2611fc0048163001a029c04e91d1220e15b47428e8909960eb43aa80af07f237543e4803d00da1f9489c824f0f1a479472c409d9c523a1c74080639d1a00ae29d8dda801b3a1c749847f1cd6015c379875f0ec2209440687c50fc600ac0068e8c805700046d781631d0e3a4c23f8e291d021bcc383853b0056157c2b0891d09fe103c745402b9d261a8434c8e850bd61d5492f40099d0e0b44749847f1cd6015c0008daf1c52461c35086990de6390c00480a7015602e46ea8e89007a10342f191e324be3a342b484950126024417881af0023057c03640099d2611fc73580570de61d7c41287c5001200368e8856d1d0a132c1d6875507f10026749847f1cd63a04746853b03124982000c00d05b21bd437b802b15520034000800905aa38a2004c011000238ac71382590dea00ac89a8e31084a018c052809d001a014c0a8800923c2214c4b6402b801a0b5437b8147032e006400f80e50022003400080d702a2002404c80a1029634cc0518a132332089c18b802b0c0a0ab46ee402b8dee065c05e919f0332483c072801100c602746fa81571c2200ac09c80e08297018c00080d723f218149054063801a052c16c8062829705f4006406382961bd437b8aa90296004437a9135001a00040298e271c6238ac12c80630012120c2ea82d524d9052e00682d9001a052c0bec17d059e1cd20bec0b3001a000428e414b801a0b540a58011001a000406b805300b61bcc37b815100120264050848308fe47d431f86390c82481c12c8a4d05123b3a0a8c2dd0019052e00682d5029601cc03a8e868297000406b8011001a051c16a82dd0142002402980a70eb620cc3a381570c0a4adc7394147801a0b5416e8d5280230b3c006c0010dea1bdc0068e2d032e008421d8001001a035c0088e6f00bf0b4c740860505b63b02008c075000200345368e2d0dee065c0638df90272467c0cc81c90e6a489c74a81fb0e9220d43a98011038e06e475d8e470eca34cc6ec844d010500460e4800d1d2a00045368e2d0dee065c0638df902721cd40fd874710661db43ad8075017a014c37980a7023611f4265856d1d7500360e4800100a61bcc37a805f226a003416982db028e027405281bb002215b42b4929f0882227c26583a7088e03947158e311c7a388c2c383f31c6a1f048878150828f1bd489a80010dee1ce437a86f7028e2aa40a541518cc6123a0a5c00100a61bcc7158e09230e38f40598483014e1d7c41287c5253e0e9c1f984cb09a646820a3c00100a6039471591871c7a02cc24180a70eb61d7c41988250e8e1f1494f8021074e0ec4717802f1d31003637a805f226a072400080530de6003404e80a5002215b494f889f09960e9c1d880e51c5e38ac7188e27005e09640be8060801b072437a805f226a109400086f7001a101c7188e71016603940cb8259018e36fa006c1c900be1bd437b8aa900c6109400080531c7a38ac71391e1090602cc12c92d510a6003411b40638dea44d4000805305ae4a7c01083b122ae38bc7158e311c4e38a401780b304b201843a388330f0a0fc44b6405f8002035c02f814705a6354c0728b0700be051c1698d530dee065c06381c90e6a039400080d70142018c02986f3029645e470c8dfd1d0e00ac09c807302a2029c76984851dce3bac88383a12495054602988da8297017c0a382d31aa61bdc0cb80c703921cd4072800101ae028402986f300ea052c053847d08fe11cc78587cd1df9052e00080d705a6094c029875b10661d1c0a586050efe37d20a5c75b10661d1c029877f1c0d051e031805f0392000437986f90df61bdc0a380e5233e065c063814b038a06ec0088e131c42385c70c8e0b0ada15a48838d3309ba07543418e1b08da372c70e8663089a393c476414b8392017c03181470dee065c063873501ca052c56684068297017c0e48063028e03943528699069e052c0a8809508fa11fc2398b251df9054691482a900ea1bdc0cb80c7017a467c0cc873501ca014c053875b0ebe20cc41287510e8e1dc46368151046a493c7078df3010204e46e9805d057a484211ac07500a6029c3af88250f121d6c41987a10ea20aa400080d704b20bbc31a924d046208e4215800303c20cd40428e0d057a372a0a8c0531c2637dc42b8e6c82971bdc0cb80c7017a039415c8336828f000471e8d531c5638cc7188e2700ea11fc0a381c500224744704414784b202cc00080d700a61bd437b80a70eb61d7c41988250e8e1e843c481471c120cd40d082350c6a077c246414784b202cc00086f50dee051c00f80c5054e37b415481fb05de04d40a581510cc6388c71b85891c69051e0008053028e496402e8e25004e00bc0f48025075e38ba0a3c053026a04ac19492150469018e02f81c90002035c03182d31aa6039439a8b071aa61bdc0cb80c701ca0fbc8c78053028e09845958e8684c31bdc0cb80bd01ca) (ReplayFast.packedGroup 6 0x4ae4004817c812b02846c8402b80120964004806305220e7437c80010de636c47368e45012a3abc0158ea7052615a42b685130b26077c20686990d463a6c27785d523ae1e9c15c41df8dea1bdc0ef81e1054e0af472d42b980ae2d32149c057038201c43798dd70156029c3af88250f8a15b426585371c2647448ea42918012018c16f428d8c0a1e1a031c2d700c505f61ce817c84b349c474e40638012018c95c4235817611dc05340638012018c11a839d0de6441c0be4235873a002493c41fb882611ba0bec02b1d4d054637d82c5036208e41ba815102fa14ec0c3c3a11ca105f637b8ad107420ab46e741518dee39146eb8ea7033a14ec4d040c1800207ec6d840638012018c1ce8e6c80c7002411a86f300ae054403185690b0605f4060818704b1098623991ec84b300f435086990de61be437d86f5012611a4204823b8d0e179c32d418783ca0dd402b80710d221a9434c86f90dee0aa41468793068e1bb4412832d0f12464c1b78bca81831bcc2b684cb038201c473f8e89017603020bec6f30ada132c2b4856f0aa2015c37d86f50dee0b14236817d06ea061c7508de1055a2b54568842b159d061e02b81c100e211cc0c38dd70176029c29b875f1b9620943d1918c830f11cc02b81c100e202bc226921282fb1bcc2b684cb038201c473f8dd51d1202b4060c473014e48643af8e85104a1e8a031c057038205f4031837503ca00ac77a847300e23a9c05d80a70eba20d43bc8791051a0aa44b3911303323804060818282fb1bec37b82c508da05f41ba823b030e3a8477a82ad0a762b4211dc02b1bc5061e37b844d159e30cc156853b1d4d05f635286990de61bdc6ea8e8d1d1214ec2268c33194a0e3c1a38bd082a3002411a86f30df205440be8569254615b20bec057038201c411c837503ca08ec3ae88350ef21e4414682a912ce05f40cc81870306030c94b423b84763a847268ef5016e491a11dc473014e02ec05c8e4482fb00f434c86fb0d46259c04981af08d203140af84150812211a0a8c6f900121a9434c86f30df611b40d8817d0ad215b42c984df069e05420bec6fb058a1be437b859104720dd40be853b134230cc6288ad100fe073c6e74239a4ca39fa11ac1c100e200046d68dbd1b5e36c402b80bb08e60dd40f280a70eba20d43bc8791051a0aa415682ab1b4236ac02382352226368c04780c10332060a11ac00103f70e846d441c98df21bec33e8efd1bd23c3c2268cb4827314ec76e8138831314b42c941518df61bdc23681b103120dd406b81c9066a39d472081511ba5072637b8e0b1c3605446e541899d12390c7358dd51c2211340ce8335131105f637b8de31ca23bd40a8c19d089a267206bc6f50dee2f245e0842b1775027612a8230804f1a6435283470a724932004c2cb0d421a6437a86f700120b4490f81c1037e160475a8e6f1d023b0470a91d10c0a17ac75984350baa06046354009a30e1a9434c8009069e0b4490f809d01ae009c75a8e6f1d82385430283310186079402b83ef0de61bd4600928f0ada132c0908773101a1e2c11d85d11d79009e3528699069e1bcc37a86f706ea009c7398e191de2015c0f280c3066a2f345e487070c7a3bac11d856d0f1a132c3f287750241009e3528699069e009c03cc32d02a1009e1ba86f30dea1bdc4248bc1179210b429d82530c0a10bc0618e7d1e1607942b684cb0a6e04843b98771101a209439d87950ef6005c1468183004e01e415481991015035e04e82d10d4a1a64004834f0d421bd42f580d71d6a39bc7598ec11c2a175430291ea81af1a6416886a10bd6027490f86a500120d3c37b837501ae39cc70c8ef101360cd45e340d7813a0b4490f86a50d3200241a780d681c30e344c340d786ea035c34c86a10bd603840a8c32f1c1d038637a86f7066a385c71082532589035e34c86a10bd61bd437b8bc9178e181473e89cf1dc50276168921f0d4a1a64004834f00021bcc6d78e811d0e39ac7088e93066a11fc04e83ef01ae15b42658537081a1bcc2b684dd0ad200046d786f90df63a242c980af1baa03840a3c40908d1038601e809301220bc40ea8c7481af1bcc746928d0e0e301a04ec6a10d323a142f587550a722ffa004d1870df20024168921f01ae03848e8814702c6027427181db081a162a0a3d18700120b4490f80e123a20fbc06b81471d6a4a3c7608605081a3aec72386f90dea164475b85771a7d051e8e883ef243e0dd40a3815118b21c1c2068c6282a30dd437a86f724f9051e8e883ef252a103409ccf0b0df204e2070c0d702221a4435286a10d321bcc37c86fb0dea1a8c2f580e10396058c04e84cb03b6449c052856f0332027c27491390aa2441c2e28419068e19f40958021017a031426183ed088e051c1ba8eb51cde3b040a88764828f463c272814703061dec3bc8825106a1f143eb87d109163b8432f8ee281c31a6435085eb01ae1bcc37c86f50dee038475a8e6f1d663b0421385d50c0a14ec6358ebb02fe15a42b684df13e2164c04f81b1035e12540af809305e201b2070c6990d4217ac37986f906ea03847398ed51de2498c2ea8707186e3bac2b4856d09be055e24d859281c30dd434c86a10bd61bcc37c86f50dee03842b4856d09be164c0ab860518d6478c8ef41578d321a842f586f50dee39f47718f0f0ba63154635842b092a))))) (q (q (q (ReplayFast.packedGroup 6 0x1a4435286a10d321bcc37d8323005601b409a807905a202548838413081a170c23785e3006e08b40138de71cc63bc46ee809b055e2b1204ac0950df611b40138e871de238647738ddd00e6071408c8479015e46c2019c0a1249900ae0008db91b5e18141688dc6801b00240068eb5059605ec07286a50d320d3c18180179d0218141688ec0801b0b2c00480e50d4a1a641a78033001a0b4413c824f002e05ec18180e50d321a8c206841709de02943798027092a159c01b860500550036165800901ca1a9434c834f0066027403682d102f60c0c35086a3018207dc0068413081a105c06b400d8df21bec33e800c81af05cc1e080c7004903060bd830301ca030409c849701ad027601f809c801b039437d82f9058e489401e806d026a003209cc6f90df619f406040d7804e0292060c6f7245e030204ec6f7032900de3228e84804f4934129842b004e035a006c09500ee00dc739920b1d0e00347788e631dde079403992090ba2027201bc09500ea094c16f81c5027218147038181017e00da09cc1c51cd6390c7498e891cb23a4419a80b90ba209540d040c185f20afc0da919e806f025403a825305be029c3af88250ee20464013c3351cd6181473e4017801203943528699069e029435086a503ee4934072809502f60c0c37d8075085a10bc2158027236e071419780d708da11a4912803d027207948c9878d0fca1cfc06083cd004a02f400b81411bde00dc71f4139873e3902060c7630eea029c08c80bf1bde02e46ff40a18856035a04ac05500ae383a019c17b060600046dc82d11b8e18141658dae801300cc00482d305b6487a019c00905a6025475a8e81059a00cc16d8ec10c0a0302031cab106ce2c32019c095001200cc1668e9505a63a0475a80011b661a9434c86fb0dea061c1a482db1d8218140318e5d05860aac1318a0c80c73b0437c8e95000236cc34886990dea010403691a900c605b475b86ed0cc643a46cc40958066072c00482d30d221a6437986f90df608ec0a58375012a054413a86eb257204e4883868705b60e7437a86f71d5602847578ec30cbe31ca09cc6a50d220c841ba839d1d4e14ec09c4095847600cc00482d30d4a1a640a8818706920b6c04a4187a24e027c90d4151847600041ce8db082970024169823b073a39fa09cc6f718b60d9c5a440c19d820b4c7408e95000236cc37c86fb0dea09d433f8ebd1cba0b0c33082ab164d018e7608e95000236cc35086990df21bec37a840d0cfe3af42f08eb30cc2479a019c03304762ada019c23b04b208ec0608033081a002411d80c1066600cc09c837505720b4c34886a50d321bcc37d86a30296054413a806306420b0c049896708ce06bc20b806b092a13040e4810a82a303041ba82b905a61a4435086990de61bec351806d08260f0420b85e10b8605440c382c30126259c24a81af0ace057c27741878d4a1a8c0f3822d028e0934012910d024603520a8c6990df21a4437483750b1e317c14680a082970b4c0a883750d421a6437a86f7052617840a587871d5d051e0f3822a82730b4c11c40338666002411d80c103820b4c37d813904720dd415c818704ea0b0c0f082df028e00ca16fc47308fe3bf20a3c6fb028e024a019c00905a608ec11c83750df61bd437b846d00662134427842b109500ce00482d304761be4060818704ea1a4434c86eb049e0ccc11c83750382461c0198245012b0e7404a41e18d4a1a4419086fb05861be434c86eb049e0ae48c386a1231e178416f80330d321bcc37c86fb0d46024c4b38469035e01ac20a83d90216164c0e4c0c503c100ce35086910df6171423681c9006618148e74187801208ec37c80c105a60ccc11c8375057204e4379806d030e164c2b441878de62eca09cc2390272061c753433385b60022019c033066639140568dce866702dc0558dd685bf01647794033814e1d6c419875105be391472d8dd7033a00cc157808085bf466489742b98df61bd437b803f007a027c021920d08de26844d2842b13390a4e3798291893615a211dc2cd00110786277856683032ca472a417d87fe13ba0b1c3ad239502961cf8e4a80c7494c29d80271dba00ae1cf8e54804f0e7c7214009804e002491540278012000437986f90df601c40138db31d6a39bc74a805702fa072c0158ec1246a029488387650d0602ec331806304c21d6c3af8833104a1f543b881e1026a058c70a833122cd018e7608e6f0d421a640df8e1523a217ac75992930baa060461b402b9cde3a5402b80710d421a6437986f90df61bd4052910704ae00ac0df8e1523a208ea015c6f30ad215bc0e58765017611cc0008db304c21d6c41987d500560784897849103aa0aa42268062814b3a5473786a50d323aec29d8347014a1a9434c83470a7639bc0008db30d221be420b8eb90dda3af43728c0506620d6c70a8163123508d6601835d1abd029675d8581000236cc02b80711d6e08d43ae875f106a20943bc8771014a38540618331030a04640cc813503ad029637c81630262076c052858a82fb009c0048ab680c7259c6ec402b8cca3af2013c0710012000437981c100c600ac0be9107004e36e47398e9d1de23b9c02b84790176198c053875b0ebe20cc41287d50ee2078409a81631c323b2c8b341e19d4a076a06bc6f301ae0e2c5ed41df983e18f4399417d8012) (q (ReplayFast.packedGroup 6 0x95c1348f208ec7142c254876291db16642dc48db8cd21d14417489f8b2e166c60a485783be188421e48558c420c82429c055148921460278024909f158c1cd484d8b4e212e36e86ac83c7078c155828e9093120c2e783f4908f0334099483b8c1220de1c3828702a120d61448637208d20ce04681b4905b20b44198a290bf62e8a419c5ff0bf22882416cbb5144e17f45d0482b807a024a199c52f066520961978f929047165c2db48218bb210ee21d87ea903b0e348a7481981ea0682407c6d3101b1ca40c0480b818e063a404c6370e15201e1ec823890031a9c12c47ff8c3a1c0a3fdc1ed0ff31a748a147f58b6a131c40247f18e521c0a3f7c6250d0d1fa6404848d21c91f9e8a1869b06491f96354823a8fc71b448a147db8e56450a3eac51f05191f4e18383228fa30c1c0d047cd84360c8a3e2c3050f351f0636f83488f7b0f7c25481fa8f730f7c11c47b78e5a1c0a0abc72d02ad1ece03581788f6312a414647a7860a0c8a1bac72d06e91e8e0ea858c8f43147c0f6479f87ca08ea3cdc6df024e0d223cac29d0705182e31b860a8f27167c0e4479180d6108a3c6c5a104b11e2e08081e08f13168c2d080248f0f1a3c381478582060c8a3c1c0f705191dfe10d81868ef70f7c0f647798a3e162a3bac40503d91dce14e83208ee30a740a8476d85fe0df23b3c10303291d9641588048ec7040c14647618032089a3afc4410ebb11141d884708eb70eb408fc3f5023e014a3abc05509a614dc89581208eab16940e44753807a02423a8c0cd031d1d06317846e8e7f0cbc08c473b8a5a163239cc33303b11cd6095813309be05e2399c22904560c240d046918c3e1a4204ac5ad01291c862d786ac8e3f158c2c5471d87760ee4356471b860a061a38cc6d70e4e158c14946f18c42098233dc59f04b119e633d86790e051bb62c381d886eb189c381418386ea07040c146eb834208b2087c109021e03240c346e98a1a12a48b24341818a04ca11bc237002a0fd219cc34106721ab2348c59f04c11a368fb81d28d0715f40e942c185821c0a322c1eb0455190624883f08c7f03b410480248c730ebc201461b83d608ba30cc39b0dae0ae616e82b88c2f0ea41fa4615892e1a1a2ead1b3051d174631087028b97007c06781a1045d172631182c48b8f4ad402945c5876a0ecc35645c38e46445a2c4c7270dae158c15c45818e5244622b0c16922290d360d681d6868b04b436f834684630d1434f834c80af015c118455f81f2443229bc47d238d147637b913a89e711d495844e580de4af2030c6af2235014e029806080bb014c02e418380e2060a042c06f01090a3e039828e830b01c40c2418b80e2062a1fac05907e910ce03a843287e701641f943f980b20fe21fbc05907ed08de02b823682430154090411b80aa046a08ec0550239046602a8118886301d4218408380de020a21bc075086d01e6357807889bb20b441044c9905a1fe2263c82d0fdd131641b879a898720cc93944c18f721eda248c7b90f6112363dc879e89171fa43f344859032201a240c8190ff511fe40c87f0872320ec1c844679076200221dc83b0fe910d63d987da885f1f94407442d8fca1ffa213c8350f79101e41a878287e3208c3464391903a1a321c2c0c300aa44b21c0c03d00d90dfe367916c866f1bcc8b743358d5e44f2199c6af0de10c9e3579120864b1ac42e243238d6a0c92190c6f50c2d0c6e379872086071bcc38f42df8de61c6a15fc6f707010ae6379871885271bcc38e428d8d66130a130c6f50c31096635885c284ab1ac42e542538d62171a11dc6b10b9108e635984c883f71acc26241ed8d6613020f0c6b3098d077e37a861a83931bd430a41a18d6a0c8a0cac6b5064d061e35a832083031abc375415d8dee0e120a8c6f706fd00ce212803282971ad40f64001800236e209cc0011b6103960008dae81af00046d440c180023682053c0011b4d02960008db2814300046e2409d8e4e1c0a04dc15d233502562d5802481031cbc38140798a321b44374405f8c5e11a201bc55715f500ce167800880631ecc3e9402b808244e2008c03f0021009e1e6800d892e11a2004c00d00124ae475a4009801205ec352869901ca0d24181802700be002401b8d33004e37648cf81a71bf200c40bd8a6d00aa003474a819900ea1a9434c80e506921a8437986f90df639bc198825700563a0416b8ec10cfe178c75e866103be30b2015c0ad23260ab43ab40278012039400680371a6605ec352869906920c0c03c802700560cbc0194079873a384a01bc00d156e00341ce927880571bec0fd846c804f01d48cf81a7033234cc07280010de636c46d291fb1b42368c02a81c50062009c0408753106a1d7413080a71b7a11f48838dc0804f000415482ad245236ba006c2cd0019005e01083ec801b0024072817b00021a443528699069e0034699919f034e0b2c00b802714da36cc7378dd91bf23a0413c922d064639746f383310135009e37b8197059602f48cf81a71a6605ec18180e50d321bcc37d86a3005609e46f382d100f2441c20b840d09da00dc209846f004e3bc470c8ddd1cc63bac1578707160101e603c86fb08da02540138e19027637f204dc31b154d005e004800d02f603943528699069e0c0c04d80171d69026e37b8197017a006400f919f034e34cc0bd830301ca) (ReplayFast.packedGroup 6 0xd9c7774ef186a2303a724ce4906ce3bc280ecee7130525261b389489f9b0bdc10b82c29f270d9c7074f4d86a22f627a3c75305913d061b18a589e4f0dbc50b4f218e5a18fa788cbcd04b13c3e1ca86d905253c2624d858a9e0f0edc21f4eff8832010c2104efd86a23bd61b38be89de70d445f44ef186c62a2a777c35113313bae1a88c049dd328a41ac8b429dcf0d8c4ad4ee3877a1112770c45903da12ac2224edd8de61b5c3564edb81de0092496c371125921b61b28930839f073c4364ed986e2245a76ac5571a193b4e1f3878a9d9f20142638c5e9d970dbc50c4ec986c62a926a3c63d1a8d3b1663b8bac9d8700741164eb986ba305a75bc36915013ad61b289449d670f6c08f4eb1870e1c32757c36512793aae357872b0e053a9e25780248f1f049c3c74ea59cde2e6a750c46710213a76362838d0e153a6e5b88e9986ba2cca74ac35d166d3a4e12285e49d230efc2224e87872a3a1a746c37111653a2e1e1811e9d130dc445b4e878db20c6a742c2510bb13a0e25880249d031b6c2f04e7f8d4e1a6c2744e7d87b6315a73dc217064939e631d85f322e939de1ae8b389ceb0d745a04e738bf219a2738c4950b1539be29e8b8e9cdb368c2224e6b842e0952734c3c51cc3204c3334e5d8d8218ec3844e579cae33fa72dc6cf0bc1395e31d8cf69cab18dc31e8d6e9ca318dc31e8cf89c9f15542ab8cc49c9b18dc31e8ba89c9712c43564d1b8ab6346a724ca1f06de2e6a723c35117c939161a88bf69c870d8c1b38a9c9c830dbc510494986de252271fc367124d1fc635787f08b231cb42c840b181622ec2098c13102ed38f639283029c7718d467e46418b361902626c38b189938e631b85f91b9938de62e86e70d7a2e0a71ac11109ad38ce24a852b0b1538c631b91749c5f0d446054e2d86ce0d4460c499386ba264a715c48510821c2a714c49707b61072713c36f144d388e31d89a49c430d9c6754e1f87d211c270ec3db0475386e31d8dcc9c331a6c12c4e1785ae1a0270ac173082a05ba709c35d12dd384620585e49c1f0d7459f4dc996820d745da48f189fa23c26e0c3dd08e12aa61c792211b921c2a453c8bb06ba229a512c35d168902c61b78a2480bb02c402e463f8dee1c0a2e5c2190c7d038e06285ca807300e407148218bda208254fc6c11b810f261d583c88eaf2aa454f41c7838e1d5a706c729222d062e0e1818a9b430dc46d04c758d6631d2524c72d1491185631386148a6f016429b4de984ea37a26c8c6d71b21382e2f6882280c31cac0304e09860e05423c9c61f0f25145639585149c0f011c1174e018dfe1de26ffc30d068d37f629891189bf714848a14df98d861c226fbc50d03d91fee29287fa8f1f146c27544b78fda1e3a071c4b701c537d600f8019045937ce0f3824c9bdf1aa42f34ded8b3e187c192485790ae0c826f5c6ab069537a602091a286830c1c15f413182620d040bc41f58e4e0a4a086c04b0219066e0cd81f51f99378e36386bd0d86365a6f0c8f30a8621826eec6dd0b3a17826edcb2b0cd1376606981969baf00fc062815f021137560f4822a9ba71ab42e28dcf8b5200926e6c6b921fa1c224b2c6210b5610e40e44947928e37344ae820112c937360fe81ff12f5251e4a3895504062522019c72d006520862cb88230c7620826e5c4fb09fe14046754dc7835202420d1c4b30d59066e0d1819b1e811a3612c813f8d4e078202ec13f0d1a01726e2c28921d9370631d85d69b7f18ec1c689a489cb111c272405783ca015a019c6290e050006019800080171f1c8df91291df2002c08d4dbd8b3a0c926dcc6a70d3613ba39ec6b50e0517a62cb85b48bcb17a434d85e489871ae4384411f8c5e02342384015837e130a001c0150006047a213c62504b104561e584270e91044e08a81130e7936de92b82ee9b6705247884db18982211219ac6cd066936be2ce85e69b5b184430985e08f9f1a9c35581f6821707b408547bf803a008c87981fa879311cc224843107921efc3e74dab90e20d9c42e4da988c2369e1d8843c9b4b1b6416f418b8a76062a39fc1c5017e04ec39f4da3895e1a161df86ac8d031a0437f86849b430db41b28a289b370dc44684d95836248bc0da4d918ac61c9c285858b09521dd42744d8d8ebe11b26a9c12d069d34ce46685ef119531ee41487ed0b6931de35d86e698eb12a4636c6df0d5931ae201841e98c714948b24c5f8b3216d262ec6b90dcd31660d881af008a024a62bc59d04b1315636f84e8986f18dc3fac5990fea181a61ac30b01e20c8a616c6350b36181a5ffc62f011a0b125e6c3d107c6009200bc019002d2eee0ff82e3056d2ece0248096969b16dc595c4c710292ca60358284964f1f7426b43378daa0cda592c38705bd2c1e7d7833120591f8e29591428a2b14543f14b01a1f61c2a56cc6250e052b56035817495a3149c1464acf8c661c2a566c06b0a360ffc20f4ac580d605da55bc6db02f92ad628587b095530abc1558f4c953f3d1c156901c94db16642db4a4d8c520b123d7c4850f5d1d6e23d875a948f137441f41f5833e3d0a0f9c1f303ea1ab221bc07315690fe623d83ad07f24b1c21b4a458b0615aa261c0c310a511f603a847d0985283607c8194939f0aec04949a58d821c2a4c3c021109a43cc084426984d23c9c12e902692db0104036426984d6))) (q (ReplayFast.packedGroup 6 0x3dc9158ea4a5a30ff42f252cd86e222c2965d2cb116214045bb52cb8a1213f445652c983c212b425586a725060dfc1299105258f4b0c914528f8bfe17dc5d45283a506189494752c58d4e168c2d081e101de04040124ec598ba3b12961c5470a7a2d4a960d173057d4afe8b98025257b063428e5291a4e20634096929086ff0f7c1bf52bba576428c2be8ff8a57715d42b98ff4a2e70c4c18a8024a2770c341ca86d922750dfe1bf833522e6078407b837f1d0e4ae61b3835106ca234a86fc62b21be07828b9c37f1d0e45cc92a835125614ade0ed81aea56b15045ec52b18a8e14f45e852a98c560962942c35106c628fa921c44508dd3a1e1ca830d02a24a4416b8e872552159426f81eca2e70d9c1bf9173256207b40f080ef01ee490c948928506fe49f41aa92b3866a249a958c4a90aca45ce1b3917306fd4abe10e8252a2e745cc77892ad8e461fea942c367250a0dfa955c35124f94a1694287231de14aa62548564a54f0b5c16f5291861a0e5436c9225069d494637f82dea49f0e5489d5173861a3a1c1ca915aa1bf49448b9846e9bef18dc261437f87be0dfc3f8856686ff0dfc1ef92a924251fc62548df686ff0f7c1bf45798b3618f441d89a486ff4a9c1b39291249e1fc495492ab249a18dc95685570d861c244208745246a4a3c37f92af0cd615e4292837f0cb6437a957c54705ce2b7a947c68d02024a3a956d235251a151c64852ab8a8e3282954d24f0c5611bc044928fa52a09623f8c6f70fe24a3c91a52a78a7a4a42952cc9122922392951c0f70a4e08e2950c6dd048a16742f1528f8c4a4a3a8b9c1ab22e51fc631287f0a5234a441b38d4325364a761a88bfaa5371b4c94bc52522a94a5635385a30b423b6c0f0529187be0d9c9279291252937e62ad8df8a52b150491a835106ca2f4c47392938da614a48aa52918c564a3e237917303564a3a8b9d17304b14a3e315868ca51b12a428781eca5170d9c778528787be483273ec62b1cf94a16358862b0c7d320e66a854119054a0e35886f70c560202927d24f08814a0631583e504b137362ab84fd1b99493e31583e5249d49f65fd854117a549ee0f58226a4f314a419352778da649d6186913aa4e70d441b288c8a49714a492552658da60c341c9913aa3ab18dc30386890e151ed6173879d0f6a439415b828700ee05440da838723a9271e4e3854524c9271e4e38ce6a4e30c341ca82bea4db0c341ca8150a4d714c419352698da24552933c47112ce10724e3c549138d49962a689e0a4c7497c930c5450a7a336a92fd1c919cd497636a8dd2a4b31bdc01283131ba5495e1d88442a4ab18ac40052538a8232aa928c62b249f3a4412c524d8a8e14f464f49d78a9214f44eb524b81ee08e2924cb8b0a7a2e5a923c62504a93b562aa8ed4a48b151c29e8c9aa483189c31f4a0984060804504523986ca246a91ad2350a8214f465752359a86151c6515233980a0e346b1513ba2760542918cd4d0a7a35a2917c55b0aaa34824f2d22d1a86150c4f2522d8a7a15244ed522ba45214f42a3837111c948a65aa85411709489e1b888b4a44b0b4c0a84a1b86de286a8d0c30d2342031c1c15221972214f45ce521f970e14f45c94979a43e25e42a18b84a43f14f42a48976a4330dac4655213a42614f42a38ca4a42b302429e8bfca42732c42a08d44a423440c37342778c66179413b86809a33156c68c4e0189363802907c5a304160c92906c62518ad482e2d1820f0649482636d86aca40f2e6c2a48982a40b0c34901c39302a1480690089bb0a8e2792900c54f0a9232ba8fed1fd0a8e15244d951fd994e153c4ef51fba3f62d542a78978a3f7151c2a48970a3f32d5c2a7897aa3ef0d9c5b6467d8c4e19f28fac54316c947ce66c8541190d445631e91150e6226928f8cce10a82323a8f7cbdf0a7a2f824e0caef0a7a2bc24dfc9bf0a7a150c4e049bf99aa15244df51ed8a8232328f5ccdf0a7a33aa0aec30d02b947a61a88be0a3cf2d948f2c541169d478e5b391e18a7a2d928e0d1150e6247028efc53f1ab5477631387f0a3b3128c8ebc4a11a2947560e583a4a3a718a431f51c78a9a471a8e8ce771735473e29f854b1935473629f854b16a5390e1b088b28163390c05851c98a7e151469f51c78a7e15144e951c58a7e152c65251c386e222f28e0c63d0d821c22887c245221d46f62a2853f1a8546ee1b18a7ea37301ac21051b78a96328a8d9c53f0a8a2e128d8c36f143946b629f854b0a8a32628d4c53f0a8a35128d2c53f1ac5468e29f8b9094570dbc51551a1861a06441c1519d8d1e1a4c2f051998d3e1aa42f051978c661a028c9c49b0d0146462a589baa31f155c384518d8a962d623b2c7650c0d461e2a28990a30b0d9c4cc517d86ca23da8bdc365120145e62a48b668cfb1ca433e51738d5214728b8c6dd069545be2a289e4a2db15144bc51678a8a35a28adc2d702a1453e24c858aa27b1b740c0513b85a637fa33ec4970cf944e62a78c84a25b153c5a751278a9626ca890c54b12e1447e295915a8d0b0ef4342511b8da60602553c35d154d44562cd863d0c0d444624d867ca21f1b746ff4e219c422d9a4d6d10f222226b42a389c0a22315242a78c82a21f152c2a2854d136144360238090a217272c2a78c8ca20f3a6487ecef316e13a661b38e98a05b33b41c68be09ddf) (q (ReplayFast.packedGroup 6 0x2bea25cc5fb05d6376c536431d8b3212841c887eb0f5223b425c831c95fb46a46764afb95f62bf494d8c8095fb00dc6488afb255648a257dc03719220cd46ac929b0dee47742cc8bef15662c645818afd162a2b0431b84a71d3a2bec41f4bef9b620b9c8168c110c6e357410188431d3a37e45f748438b3220f442087ed098a0f143a288ed056e181c421866a9abb2ce474e88410e8a0d6c33488b10bda14a41938b94982330441a88b9c9ab3395401b8c91091635746ac502da53a2e1272acc91006e395429f88f506ca2d9a72acb8506ca244a648c3071d4a32041838ea5006e49946488af1960614fc5784c91806e0cd48a686f723ba39547048287192244f429f902ca27b2fec1c68d4499234c5429f8cc719da156c6484e558dee47742b382dd059e4c5429f8cc719da33a42ad93489b6330341a88b989abb46cc29f929c9ab347a45b34d13811206d2688c35b1161343672a91d51af932466748ced0c6e0f2257dc2fd0d9613721e4d3430e621c3a01bc37f006e491429e8afb079200dc2a38b5319421ca41a8911b17a12c2e394913c961307e41914afb860e00dc7528c808ae3012c0a343c98a7a00dc2b883c90996151c9618c8106ca4a924e0c3ff1d250f2619a80370ae2484c2a38545249a4b0c6488adf0b3218dc10186c30aae0b9c384883d10821fb426283c50e8a23b415b8607079219aa2b8c6ef229a00dc19a92130a7a15c42a38ade8ae3151c926857119221b0c9af481ba2fa2da21e4c035079115ee175857a8b7307e40c3457f90264d6440d457b8bf619a227fd17b16e500de37786f723ba0dfc01b84ff0a7a352a27fc03706fe0cd49ab84ff229a14f41bf8ed5160a35246868b8705ce18dc36192150e120c3493b884510760e1c99f44ffa6ae14f476a8b05122a352468681d10c6e1b0c384883d108a1314260930d06ca2e1a01bc6f723ba00dc27f857b0a7a45345858b8d1ab2344c101859906a2300c93b838706f64ce441e924b0fda0f0c2dc457b8af6151499589c08af714f4173914d0a8a2c24688857b0d861b145ba8cc50afe2bea688d32b24c12c269958e4e95f72bec6888bed0c6e49dc1c3870e95f71b0c1bd8709070e18dc93b8c00908701dc1e18425266115fe925883d04060f0c3f688ec89ff00dc37b91dd066a4d349ad914d0a8a14f49108ce11aba080c07b924b26a216641e186ab265a16e2245c6d3007714c48aa40378dee47749a38db1006e14f45854037806e151429e889b15f62c240e884ff0d86166431b857b0e1220f442187ed078a122c303857f0cca317c2db803b079136c69a386f723ba14f46d8933912324a0c1b28b8c9b6314f419a82e70ae24c9c68889030c6e15ec0e886c517da49dc1c3870f1b620e92993c3350ae20b9c29e86c326c24c9c2bdc6370e1220f44208845078a1d1426093430cd60a1c2bd83a5070e0e3493b815126aa1aac6315361860e4d7c7529260a6bf0c1c173863710761c24335883d108a15ec9acc4c509824c322b8c2e70a7a155c2b88d110c6e19ac409881b098a13049ac535d8aaa155c6895359a6960744986836524554a5e3679296a68f0cd49ac92210a7a4d1a9acc3070a8a14f47528ce0a61b0b9c1d2930d26b14d6e29e8d60a6b34c9487253578a7a353a9aac54523dd4d4e29e854515dd00de2aa8036a6a303dc9a7c52905194d3629e8b0ea69715542ab8902a69318dc1739086a68f0d9448e4e2b9c564d0a9a2c36506a20d8c43c53438b321822590c63d16410ad610182b526834cec536533f8cd613042bd83a4a67b1a748aa533b891a1fca99cc5450a7a33728f0c54523c14cde0ff8876a66b3b4c1e99172a42b0d4490a5333965619b2998c48708d54cbe1a888c6a65b131c3da532b87b24a8a994c02309654c9e5c58365122d4c960fc814aa6471a1c015841ca6431c74201531f8ad213b298ec5310b854c6e2579104a6330d74606531786de28b298acbfb06b6244a989c81912794c4636a82dea61f086c0a5530d870e0a1c7044edd895e3b72985c81912454c2610d8252a60f12bc3565305884a0f0c234530381fe4c061128322a5ff155c72e52fd99ba0b9c57752fb9cfa320297cc6371d394bde1a88c06a5eb0b9c33452f387c6094a978c39524ed4bbe676854b196132b62a58caca3ab18d46b946ef8da21bba03cc72900f120ee4098811078a43ec384870f0d1220ea41bc3db08d1182e4098811078a43ec305883723a94bb62a58b70969f15142a38b4e96ab2d9c2a58b54a5d7151c646478d8a9632ba1bfc78d06fe3202973c59d25cd4ba62ce8252a5cf0ffc74051ad8dba46b2972c6251b7946b61ff85e6990346b46404c83812606ca640cc830a8e14f4640484b8d62167442552e1843a09523c6c62b07b61e3497082590b464afa971c35d06de285270fc62b0112387a970c62b003a02241f4924286270afc18992bea5bf350c2518ceaa5bb0d8c44748a7a572229a96dd0d3201e15dc86e52d9a2e6054296bc53d19bd4ab60d7884702e5437e42381769d0f14f447947fb825a08c21bfc3df0ff64ab494187fb06fe437c74392c323a14b562cd86350c11495645d835b1685437e92a90dea5a70dc445652c98486179a941c3071d4b040c0d047fb9d4a14943fd880183da1bfc400522ba4562e442a98b82a457155c2aa8b749d4b0dfc94192c90206) (ReplayFast.packedGroup 6 0x61c28e93310356368c1e6846aa6cf1b141c69334a6cb144c01b536386ca2dc29b0c515006d4d7e0ff84b88ff700dc39383038ac60c0a195c32b236e018401b432b865638cc3fd535b80d64d662968422a6af1b0c26b87088ff71fec9aad1df1a011fee01b87fb2677189c24c93138e5a4492421d33b056d1fee8d293130a7e1fa65868d151abe0b9c36186370ff62e3c10188430e160e1c0a882870fd24d0a3fdcd150d862c3495e9335070e48cc0a8916305a61fea99ac63705ce1c2c2dc8842a627334457b8d050d86337c2ad8b9703f2080c0c38b70a34b4694684483b8c4e12646c6460b8c6e20ec29a860a9c6700dc395856d1c65492e36787e2a3db1cac297c52f228537e636987e38e561f8a195c32b1bf246de8db853f23d946de8db8cde9bf300dc366924a86574854195853f1de61b645f483511bf13bce6ae8ef317d237e66ac8b708657111c6ad8cdf161a34542cc84a126261a3c35b86d90daa37e46028d5505ce17b431a86691026205440f84c906561762989c037063b1c9c18e530b8e6e382a953c3970ca20b7a779cd5d1de5492e37b8eab223e18c2181c39702a20b5c181522983aa486624a8188a42b00dc8f0c52b0b85128e25184a719a10dfe8b19290863b0e5c9538150806f0bf41bf831d006e48546b451d18d564cd28a8c1e922a1390e72192191675390e1ab8e42863b0c7417e837f23a247825d2c3671749487e1b3921ea3a30c34183917a863b0bf401b837f24610bf618e82fd061a00dc94582fd061a0c1c01b831d23a139be29f8bfa95a303dc568431d9cde0c7417e830d060e14f474a4e6f86ce0c7601b831d05fa0c3429e8eea863b0bf418380371cdd0bf618e82fc9d4b0d944934dcf8db632be35685798b4e373a006c62707b2003217ec03723c215e46a182fd0a8232bc1b2932b124d354e95e815105a6354a5cbc63705ce210c3844afb8b5208fc2f3457995f60c761b382fd863a478417e931306e248a4458431d9d4a0bf68f082fd172e4c4c1b8930a85fb0bf48f091b316cd0bf618e931305fa478495e86f726b2061c40c81f926ae0dbc9aa924b14da1fac87d84670af214fc9ad524ba6ae1ad42f7935b0a0e492c490535b8d6a3394925d24b26614d6618e931323c2206466a850712254d5e68e8cc70a0223d29aaca5d0a0e221218ed31305fa1ae48f08187034220640fc935517de0c742f7837106ba248444288c9265a172a9aac37111394d362808928a4534cac91442fd85fa478401b8ea5173a44ec8e84afd87a6078217ed1e105fa2bf2989d1e1006e4c4c5cd53498d86045c40e84d78fbe135a989cea515f54b0e14383c526850c760ff831ca3c314f48f052b980d60a028f0d1e106ce4d228f0d349262647849618371265622ba593cb27104d478698991e0a4ab4ae492a53498a7a2bec01b9313171e0d9448d932b24694d1e91c8b8ea6273a942a29312a6831af435f8beca67f14343d8533987864a8a998c20904320092996c6dd048a169c1fe85e698230d74608532786ba28ca98ac51d034e0682989cafb1bb6458c29e930d86e223ca978c371112d4b5e1ae87a8a5570d7451752a586ce2e4294ec371123949de16e82d90bc949d61b88900a4cb0d9c5b9525f87fe1062929c6df22d12bee01b91bd15f549363138470a49712bc2d3920899db12bc4264afb806e47aa17ec2fd06fe33b457d9215a42a48861b38b92a42b0c1c1bf881922fb0dc448f4ced95f60dfc17e854519d945ee1ae916786ce2cea6d8c36716d133b61ae913b17c52bee17e803706fe33cc1bf803722cd0bf617e917d22f62b061b391b285fb36c417e86d715f633b46ae8ac099db0d748bd4afba2fa45ec6d88ced2392382414386b50a7e320457d8d41264a4752676c39519d947a62d38024a3ab17e48d4d34121c945f66d8917b05fa1b5c8be835d24ea2f828bec39506ba2f828bdcdb1006e46f46754ef19de22e6a553c367154d44f61b38e949b6315146d8512f80d6107a816c7250c9a0b3c33f4f4d9e9a2d7a77aceeb171d3b3e29f8b0c9cab0d6c9894df99abe2bec6514db185fa00dc6d88df91d9e1b5c93a8e549d9f0e5472ac35d1dea2cca717cecf268537e66d882fd0dae35746fc4e218176198c8974df9860e376e1ae83711032230a6d8c03725ad35761ca92749ab320645814afb8e4a4902365c5ef0bfa2a1218ec5fd17dd0bf657d8d59006e388417e8367227600dc57d8d591c4239dc17ec0371aee2c5c6908b9b04060bf489d8c0e85fb0bf4365831c9ab3151401b8afb25ae44ec74c4c9186ce2ab25f7c6e7220629b257dc30710322fbc57d8c91252233b629f8cec9a3b141c27c890499db0d745fd4c9195f600dc8de4c1186e2231a5f7c54515f52c561b88b138a7e231a57dc30710324a4401b8afb16070d741ad88fe95f72fa43d4c371118500de01b837f0f5234ec57d8c090a7e2c0c6714b0196022042581c7a9006e0dfc1868ea517261b4c1b291550a52247a57dc7a9006e0dfc57d914d06b6247a57dc35117251ea601b87a91a7e494c01b87a92392339c37480370f522c4c57d8b970dee47746ba8b031af2472467382e71a7e080c68e86c30ab60d446059277070e1c3441e8845098a130415b83a500ee0d940e5892301ee06d2581c0370f522bec5cb92f11c5d2bee1838ea50f5200dc92f47a98dde)))) (q (q (ReplayFast.packedGroup 6 0x43f41818a250f3a4a3474c928d0b322d843d882391c1e0f0c2fc8c7b1c6d2d862cc92bd0d661bdc07b810116c212a436f81ed0786374c6ac8d538bde17e45d44b61a51a383c2fc8e3710521fb462f83c303da1a746a983871c622d82707cb8d0a822d726acc5b522063b123cec6b3006e1bdc393829f0f3928960f990fd1c1e07cc87e83030d6600dc37b92910c621c0c3938a251ab239d2948d2a706064a3692c8036853f0e5c14f525987b212548b282390956496437f844508d149662c981ad240711142354eb5a1fa0c4a3fcc52306271b8c1b888a683e743f41818037254e07cc39683130d561a7c186929105190c4e181803703e64a9c18987b5956a4bf428e431386260c0c359803703e61cb492092a721fa1ed40ea87f9197f4db49af47f9806e0c4c95381f306061cb465f87f89d332d6c6edc541171532fe9b887b496c32e442a08b608f6b00dc39684658ada163a0f9d2a706061acc01b86f7251a0c3495e8465156a12a436f8c75020207b42e292590b5e07cc901446588ca376c65f8303251a0c346ed846521fa4a9c9af8eb526e608e41e188ed098e3a642a08ae90f6a33029b9d0fd08ca376c181935f01ee4db26edc30326560c0c9538807006e0c0c189928d254e4dcc0d58ddb26ea45929b9c30d257a0e0c169812d26e54dd625584bd2485376e37f8ddaa6e70d2c34e9164a6e3069c28e528d860643f4953846525194cd607b8239163e06d2946d28d22924952946d28d266a211c92a936f81ee05ca99ad335035d4a3601b81d524a9119695380370e5648e4232515f806e1cac8af4465806e1bdc75586310e564a9c181851d26de2ad494681a708ca164a9b7c03706061cac37b8eab254e18c4189851d1bb715b46ed47f98ff20a329b6c36526d3246c2a088eea6cf1b04695535f971e15045af53419b4222ea953c30323cb147c01b4cbf9ab6150465f4eb5a3ca080c2a08b0c9c1b3ad45dc4521840608045084313a1fa0c0c29083131c1a44ec953869d051a4cd607b9254a54f00dc39392a6a5fb069c0ab52c3905606d295fc1d50b254a4607b914324a90c4e29086f7006e0c0c35987270e0618c41cb829f0d560a340f68ed307a6119418981a70b250a7e01b872702a20a7c16b82df0d3a07b476983d3257d376e6ed81a70b1d48e634f91428a4300dc1818d9121fa1484291929124a94796574820316bd468e2cc8606a1fb4a0c1814e99961a1ed46af47e98fd2358a6edc23908ca162a195c53f0a962f42181cddb06060c341838e950655376e1958303060e0c3474c48e586ce2aaa181cddb0a7e0cac1818ddb11ca43f48bfc367239943f6472803706ce1cb41b89229115d239647280369e1f0dc444a48e58e5a1ad4920854b0a7e0dc440c88e49db30ffc289841e9bb70c0c1958ddb0656300c76c836723c93b6699d80369bb700dc6ed8ed922c61cb435a92410a820dc44714ed9a2c64c3274ac53f2279300e1b38b6486ff0d7455e430386560c0c1bf876515770d9c29f8b8c86ff300c195830306fe2aec71c4d5d8a7e2e2a55dcd5d06ce17e455d8e31073a4cd26aec3670bf20b9c99a91a286ff47dc1bf926498070c0c1958c0306ce44ec73a4c0386060cac6ae8c029c7314fc8bf4d5d9aba0d741b3913b167d3576371853f00c60b9c1b3853f0bf200dc3938d5d0ac63c3c74a4d5d96ea1af4373882f0e8a19a431a8b890daa357474a4c03a3ee32442fc82e706ce00dc39386e31806158c7878e9a98071b8c5b186bd0dce20bc3a286690c6a2dac36a8d5d1d35236e36e85e28ecb0d9c5b7430386060caa2dcc63705ce236a29accdd0a82322a1bfc5f918ba20bc3a28829078a166471c86370cd2181c29a92fc86071d94181853f0b7220641bf4b0fa662061a2dcc53f0b720d7460091631db116e62fc853f0b722c3c31b8c5d180638c22dcc5f90a7e0b9c1ae85b922c64cd494e45b9980e1ae42dc4d598c6e17e48ba8c5d18070e1c41492c302a10dfe1b8891886070c0c1bf835d06e22064467430386fe00dc3b2853f06060d7460143038a7e1c9c2dc8303268116e62fc85b917dd1d963b290fd17ca2be68b1837111f51d962cc92391ab22bbc57a8af90bf238e431b8c5d0a6a1d926accd5922c6497c2fc82e724ea4cd631b88db91b631726acc6e3266a35645f353358bf20b9c87e8bdf17d6182c31b8668a4bf0dc447e523986fe376a87ec6e31ab10dfe01b83950e320dfa775c35d17cd3986296815686570cac730830d060e39b687e8e6d0a7e2e3a736c53f1dd5391e7238b6c9cc300dc34f87e29077144c0ab479d8c621c0a195c32b0f3a4d848db471f8e4e1c7a3cec32b26c21e723fdc7ed1cc11e763fd936523be1e7401b883b006e144c0ab81a90a391e763fd93651d9e1fec9b29335056f14fc01b8b8f1abe0d4460286df092a0b9c5c78203006e144c7368077056e1e742638e0b11da35541e1925e9cdb2e3c01b86f71cda075491c4e6d8b261bfc37e8e6d08d94cd67678037092a48cc29f86df0d6a4af437b8d631abe18dc9af936914fd48ce29f8d63246630146af86c526694d9601b8d09092a337c01b936526ce3414396936b8c4e44929b3caf71a020b9c31b935f14ce4d9c5b8835117d2182c36f86690bda33ec1ff932d1dfe2bec95f536795ee340431b935f14ce4af437b86b526ce2fa436f93698342) (q (ReplayFast.packedGroup 6 0x39609c80e5018148761eb84ab03c148563238320a3ef0d64565478d8f1a4bac675478d8a8a1e32666cccd25dd47960cb81b0a3bf03d40ed4a1385960b4419040e585aa284c15680e4a3af07a415351d1819a04aa3b0c01f0ec147161d88024a38702fc08d515fa53e002288bc3bd087943f60f0907f8d560682830c12d069540363588c6d0d6238e498d4fed9bc64d9a78ec6a91b7220640d080ed02553bce093925305b21f02774c11126ad392e7258b2e98fb31f41c48c2e8f27192c3c94ecfa2c60c141a24c6d860a31b2765c36f06e222421a2c34504613b2680690a9074241fa762c4a323ae337a0b2ccc501de063406a81af02ca4ada723d1051c1a391a75ac6dd1ab21ab274dc4670c1139d61b38eca9cdb0e2c6244e558696393e06886ac9c9736741448c7c9c8f03b40d04e398dbe392a4ffc36713fd38ce19286a9030d383e07680249c1b0c24185802499ab0f5c66a4d59861e35626fbc0492439374e09181709b434384855870721b9356618880249a630b740044a1b86ce286a66ac10319a934562ab8d149577393c55d4cd5986a0c8c1848024999b15142a38c8e8c17182c1b38ec889631b7c25883110d593316879802501de0a32648c19703651c3e38789a51aaa15546b84c03811a11b25dfc12704612e5e07a819496eb1aac1a34b339c1a2c4e1b391c296070e2c1c68bbe95f30e741cf8fea95db0e2c1bb48e18712238255dccc70ab63352553d34b1226156c4824a2b923a154c4884a25944a0e741d18ff8944b41841cf8fec942b1b843564917a682368496e48779b420dbc43b490392060d641ad888e9207234c1b68a3e914f2c0c5f4487986e20d741b788788ff30dc446a47e994ce0d8c5b847db871a0e2c5e5426984d209bc135825f1e391c7e9a28a1506b621da064c0c901961ab2305ca2b177116361c58e22872f1aec6964315856e4a147744303976a0bac51442b786ce4b8a14fd1c523e108d62a8858a83531c7c27c85071205018e0f984f5006e08d418680630e5a189c24c81a90b25018e0f984f5006e49640f9823500c60a7c15b8e39056e141c8b1853f122d0ade57c91f6853f08d41cb86df00c60a7c8ef8d5903e50a7e36f81f309ea00dc3ed8d0080c708d40f982b7053e0c0c28383150dc614fc0314315a2c614fc44d43039922458c978429f853e0c3401b83150b1a2aec28385f906ce1fe430588a7115e15440ea83028b1b141c14f91630b1a14fc48c458d8a0e17e417384b50a7e317c48e87ed0c6e204c7394315853e0c546018765061a1fa218ad16324be458c14f830d261a182c93a42b7846a0e5c36f81f309ea00dc15b83151d9e1b7c69843158fb62bda15bc58d03e608d418a83970dbe0c3401b8d31056d16360f98235072e1b7c27a829f061a00dc3ed9364872f07cc11a83150b1a0e5c9aa8e3923ed16360f98235062a0a7c186858d144a324427c8367155d2896512853f09f20d9c5ba4a2598061d943f4c60b24c916360f98235053e0c342c68a250fd214fc57b4a2589ea457a2c6c23503e60e5c2c6490b999a13e4283890a91e7140447e460b85ce18dc3058e728e3f23cc2808cc48b1b4d541868315053e1fa429f8d0916e2341466882030d86156c5cb439783e613d48af8234862b0c3427a8037092a068428e81a703561c7c2c9429f806e1c9c936839505ae369211ac1f309ea00dc11a872d0c4e126492085930d2e06a628e81a91b1908d60f9829f046a4a0c01b84f5144a0c4a11ac29f072e2a9c1cb829f03e608d47c94303892a1cea11ac037062a075418184950e7615442c686e30dca1fe4453853f0469229e6fb84b5107a1fb462f47f98a7e4a922c6cb130dc60d5c74d4315862a1b8c4538e46862b00dc27a8dd3092a0c541818e0f0b190c56355869f062a1ed489a83fb22e602243fc458da57a00dc2c688c306a222aa2c6caed16661632576c51d025606a45768b338aa20d84589cbe716662fac10186b9172d2bb62c584eb0dfe44d42364a0f8bfa283a1cbc1f3053e0c1c40c92d70a0e0d74589430389ea00dc92c8303006e2bb41cb871895db1c9c9148dd291332bb427c850711312bb65768501112d374e7078dd2999b333428088fa9ba7374c1b38b629c1f1b8c453c507114d374e280836711550c0e27a8307006e1c9c24a93150b250a7e0f98303053e13d401b92591cd9356601b8d3189ea1f6a14fc0370a2a0a7c719479d8d5607b214fc30303e61e7427a8e6d053e1aac8e881ec98f71b6c2f14b61908e05c23cec0370e4e07cc27a911686074a0c18381f309ea00dc24a83030f3a4d849b28b611caa309a5b0c30724663b3a57fc3fb08411fe61ee846a8f3b00dc3ce856d0b191e7618380370a3a06a42b6858b0e3f1bfc6c64303806e125494181f309ea1c9c38f8593039607548f0857f0606340469884fb127915fe57b8aff09f6228a181d28303e6485418383030ff214fc1838d0505ce15fc3348ef30c6a1e723fcc4f50b860c0c29f8d050bda3bcc3cec6d519f50c0e66f8d1509f6246a0f9c30303e61e74355830d254e0a3407b8eb48f6b04ac277479d86061e740f990fd0ff247945b087b5006d2d8635980370e5a1bdc381856d1c011fe635980370e5a490489d87f9062600dc0ea93348ff31fe401b479d8f3a0d9c0f94a25a29203dc0ea936f108e06ba3ced2a703e6) (ReplayFast.packedGroup 6 0x4a66011801b25b11c3625486df024e13ba26bc6c309ae1c3293dc0470125471e8af83b10011409e55a850b009a07b280cc5a5238d405e31582549fa7191c3aa4f6790e20d7442f4f65a702251279ec61f04b1042e695893709f633ea008c04102be0044062841304ea105c095834507560c7c0854b7587460e7c83143ab8d3a2dd209bcfef073a3fea038c07300e23f4a08ac6db15f64e5c01240a989a204da029c02f0756114408a80a900a5099e0dd80b925310946128826b04ce097c80b42519e7a094413190269e7b407c12b90189bf71cac6fd4c4d989a34da79acf351eca06747b34a8d951a3cf45488aa10bda2a5a6c0ca911452080c5084a9583fa07fc5d14a8d9b022a5454785f315192a562f785f9152936062fb85fd0bfe36027bfc04124f53cf679e8d8b0bea360a79ec5f10bf6364a78ac26d24dd36de0a0815502b23c52598c1bb1efd029e8cf80a695d70eb423d83f486f30c041bc4ae980e601c479e4ae7808208b4113862d04b12b963118eaa8d0702e43414ae398ca0aec0fb4ae1819a04b256ec3b708052b6e12288da957b187c9bd4aab818a04ba501c35d06ce2cc2472c12702ed0dfe0598db700a50d561aa8ae906fe239244ac473091d0ed6027822e86ab0dfc55583b5030244643698abd14062b6c29483551129280e1da91190a8a14ac57043b58e562b843948ae70a8a2b6c292832722aa2b9434e85ed03da0f7c571437f94060dfc574939d15c60ed4394872b15ce2b842f68ae5064e14942a28ada876b0dfc574833515d60ed455e818122321b4427a8add00c214c42928ae1112a2b6c2ab84a126914e7610d81870d3e1aa40c086ff06490dfe1da837ea737383401280e903414e662068282a7271cb43bc5345881209fa787c06b2689280e50183b506b22af21dac3b515d21b4c4068ae70e363c3c50193930bea2b92787c3b515d21b4c38d91610096203457383050efe2b8c2f68ae5265a091499880e306950ed69cc83050efe2b8c2fc8ae7076a3c3a9ccca030bee17f42ff8ae515c62b9c97293938dba280c9cc8ae7101a2ba49c98f0ea7331b7418285ff0bf62ba4571821103021bfc37c8c57109645840658bcca72f169c20085e6a72717dc2ff8ae527262b9a9cac3051de54e4e36e83050bfa2b8c90692e507a24414091824b06954d6624d9358a72303f429381fa876b203c5748305076a2b8c2f78ae5271f1b74122932d271b01ac1a5828102464cc21dac6250436483c884832506460ed402680e9004948ce081916091331aec31e87088aff22642bf47e18d6a48ca2aec55d030a054c3f0538b8892199a739c63b1c162cac73953898b4a178a9c3d0f303d94e161c38233068d26964d2848110814e0e10d871aa703388c8ed8e0aa583177420f4e698a5a1e8a303ce690c0d1e5e02791c488974b040668024852b30841a88baa851f0a8c14a80368063189c31782f8800f02ec302847300e2001c018844b0865001e3cb9299000e0a3a9bfc1ef04994df623d83ad07e539ee311859f1cf54dee2cf8320a6f3192433f53778c920c829bac0b300a54dce23a9194a6df0f7c2134f95865e0cb47ca439185fe0e429b6c823220631da9b3c7251b491dce3118772a6bf0f7c62b5215a2c208b2410c6c1104104de09b935ea38f187490a4741811a1d024dfd1c7137d4d963168e6a8f3f18ac3cf520b8c5a482a8f6c6d323d9261e011898682270154089519580aa4652005c05500154d8636f8e551bc600929afc1b9238500560388014a6af01048a94f219e4200da9a2c3ff0a3610828f0c2f704260a12297c52f23c24d129aac213030d233e36a865905bd1b5e12c920f179914be467852f184e0d9c1b79355167e28ec29688cf0dae01ac0bb817905ba03a438c81328a5f1c9c29753558b12233c36b836f14764d062968e3d80d604c238ac30b034114be366852e8daf1b5c38a81f583ea1c9c15c47158e2a309c1b888cf03aa38064ca854318011c562c186d70e4e450a389c1f90b751b5e3668c270e2a1b5c612837106de233c51d81d50ca238f417a86d7184a1bb43898680913f148c14646d78d3a1adc36b86cd184e1b5460e85f3268220a43f6869f06de0d9c51d8b3f030e07e410d8e0b18291c5638a83870d9a309c36a8c1d0dae1adc347869d03961c9c3798703113e3804612489f8be6227c9a0c3710dce233c27a934106ce0a3407e8b3e913f17cc41488310fda13049a58ac70c5a18bc60a889f17ae16d41e183c70f422f929a5c2e7074938063138bd70a9638045f2534586e2309a9a0cbe509f22fca99ac06b024e146c0ba52af86220c3c2ce932d179a4abc6ac531b825236e2986c6dd048a4c1e094834a9c73356471c52fd82460d2a978c27506954bbe17a92eb8c9e1a02971c69d0d3e035296ec62507d24b8296bc2f50c961a02945c5a107ae096257ccaf920be0e8c7fb4e77a51639da92ac31324a94af6354869b06914a9e11e81f6a45f145c6dc4fed8d723fb245fc38b117d45ce36e85e682cb45cc0b24cd587d633520b2d0f302ca00926a1c311032d34569178d151a854a962208008a52300940c692c0a51b12bc1e05285861a494a6f1c6df260d0e5e6f18396922f0bcc1644877922e0d9c43b4e47844a391a7a0cf4116bd49d68dd8b8ea4bf089c0f39252a4670c1442642b385120aca8e6d1cd23cd))) (q (ReplayFast.packedGroup 6 0x198c84253d58aa634da6b0cd0f0aae34f26a1cd4126ba3582478c8f1124e23fc27b890e9a3b0c346a148f191e2347447a48f18a0623c26dbc69d0d560d225d7c5ed0b2e199c59585b4974f2e9c2f98bae98fb36dc63e53d3878648429e8c5110f614f3e34e877aa79b0f0c21287408e270f0c38951eb8c460a74130516f843e04141914ceba2de15342a48ceaa37b46f48f551ff8dfe44ae047846e980718bc601501b8d521a6c1a341d38c6a166c0e94ef98c5a085c6de48e1816e3be245fc8bf071a2382157d01b207a0abc80f501b85620ab480d45d388c22c7a11bc1e710a1044e1d6811282870b5c2f2401388ea174c9c487d9237e47fc11b400b88ea06e40a184d10016003c009400b828606e4268800a8c2f11d430b447d8b3e08ea0dec1bd08f911de2ed85df0d590486090912b26f90fce0de84768017002c1f953cb8b4a18442f14f1581663c529e4c7770f960fda9e3c5dd08054f160e293c0a7870eb41fa527f819e393a23bc47724fd4f060398ef890a3171442853bf838a1d0a9c4c0bb0cca124a02bc07300ad4d0e13a8146a47f01a42115209830e4584888c04b0211405e1b8892a9e33405c1b2837116bd1c3e38586b90e1d27be4f785431a9d36ce283850919c531c631482f7276d2b1628d8ac498d331c41c48c22978f306c1c48c68978b0e341c58bc489c30e341c58bc689b7138426d86ac91c3238445fc8bf11a931f663e8f19028a3e3263ec15b1b6525763ed8c7c81bf0d7460d40dd9ab21f0206dc6df09d9036606f80d912c203744ae40d981b2036c55640df912e216c06f8892a02f23bc1b388a89f2b0ea44244f358d621ad40f3822c912b01cc8ca47d786ce2882224c04f07d9012602486b10d663cd2219c449112a18143eb923f08653cd61d89342912b112444a4f2386ce288a695c12302e91d6669585fd14d5123e3ac848e9e37191c9c4401390a6002c00983f2960f3e545834e9b8a8a15244a74c4b97d60e246254c4f989e0e245fc4e61a14a0e7c8044def8a9a153c64347c3895248223ccc1d51cc114de1ed90168337066c79a41578a3e055a23dc3df0fe110c628f87b887f31b8c43b428b8e5a44420e9c2b305123a6c3cc41c7848a0a0a0c5c69f1bdd061678d86051e45046e0ce81d2822746fc1fa407d8f96099a03dc1bf01860eb423d84d30a76071c29b83f90f861f1c0a9923f2252062c0c2843102360a2c03d807d02254ef61098b96a77703ac092851102e904fe1f2813f0f3d48469088c5ea2df45bc4e553b98a9215144e1499fa772150c29f899ea77326842a68c3e813b1bcc04e49a3934631442a489a09347150c29e89a2986f11c423683c3084a30da69fcc6307b212ac921420f8b46083c3cf49d793ae27842a18d3ea76f084c16153b38a361eca9d7c8ff0a8a249a9d5c37106ce22ca9d4c5ef12694e2e35886b51aa62e7c2f98ba0816b02d40598e9ea6c30b342f14b11817e0472504ca1f172607fc55941fd94122c440fe8a828e6f1cdc2da47bb8efa1eea9a1c46107d94ace2028ecca3d3037c5af51c3838a470a8d4c35d132d443e672850911f138fe281850712412c96281850712492a9e68285ed19f528ae67885ef19f10bd617a8241050524a637e87011227126c89249078a0e241a473c6fd0e02449246ec36317451eae5538a2b12511db636e834e8c1b188c2d283208a7318d49c58c2c88cf0a248d442b5a5662c9436a86f3056a248c2d2865306421d541b388b10d6a0d7446483050d5a0ef435a871b22c2012c0f4837d8192009217ec6b30696395463a812c856b4ecc15a889d06ba2324182935527550ad629c8e3f123e16649d789250bf22c9417e88dd05120ad4306868b0d7e23241be87eb0b6e07e4101871b11610df63d5846706f90ad61e1860309ea12d447a81ed0472244c9d484ab0a86239c4339243020601dc15a88b08c1b0f0c71f891f0b324ebc49285f9164a1b9c414882f078a1d143068425089e239c234848721dd0bf6154860305f914e671f891f0b324ebc49285f918be1fac23f87ab08ce20bc3b684f50dce0dbc34586bf110a23241be88dd072a443a1bec28906fa183429c89128edb38fc48f93af124a17e462f87eb08ce1eac2cc860326862374144860d23d2219c9d688f526c208e448981030a721db445853ad8a7e244a9b0d3a907b2239a9a1c2a905fb38fc48f82fd10ce47a62a18912964b47a49db862f113a188449186ff275e249471f891f0daa13d49d688b1066a249c2fc936103f21c6c0a581871192237417d86bf05121b9c41487ad078a0ddc5929342a75b13d49db862f113a38fc48f820326c24aca592c633164947a69dc892727664ee4493836f110a4edc3178e3f0daa1bcc9d682450e360c148f4834b0432038c09653ada7724eb29b0c36f110a38fc48f93af124a17e49db862112461b543798bef0d7e1af44648905276647a612287010e360c148b0820904320d2c06291e926c14ee637f86d522854ede9d488e6a76b03c40d053b386ce22c29d8c045012d4ebe19b8399066a4eb6493835d119138fe19a89271c7e4eae1b78884a753150448953a58c5a08846de4e3f8b3a38fc4589309274a1dfa71fc3351c7d4e9e9578346a74b0f8c9d1c3d11c194e8610b862d06494e7e1f281ec9c7338e40125333a66616ea9bdc6d50ca6178a9a4c51f07d9) (q (ReplayFast.packedGroup 6 0xb646f551859ab24dea427d18512dd03864cd80e08c33213c30c5397840e0854012537b8dbe200c06e5377895207b2805c37111553a967528b9a8fb71f6c6cf437987120de24cdc38b0712266a7f4d3771fd2198480553778cca197c7f84f4d8d520c447884e4186ce39026d5cdab1e9a0dc44c14f4d86ca36aa46ec8dd15213c9e793888d06ca289a793c36306da22e25e3c3671e4d2d5e1b38b5693c3022c08341cf94063d320e6c1cf13c207344914a2186e222e2459c8b314420d9444348b386da0d8c4594bc5978a2f1a9a1d3ab12620d945d153158d521a7c169925d85ae178a5fcc6bf0d722fe26b1cd151ac5463e07580fb0049046e0db811a84b71b049fd417d8db605f2009c25b0025002e05c800a8d871b0c8c747c38d661f0a031c5b100c507ce2d881f2a4b3147c92c502da05a0cda56dc56f15b5342e0828d0a8c931c94324510f8db6443a8a8c2bd22a1039602093428147028c07252498b4a4dea572c6f515c9454e0af919a8e1b14443864fed8db64e5a574c61d26ed1ef628687bc8e0b1c147f643978dc60e5a33dc61f0cf501be0378ae8a04f12a48134d318dea1bcc34c86a10cb6179c89a8d30a29f1bcc92e4e558622395248bc629122d388623c8e20a1ef0c1c98a40e38032038a636c6b518d90e5e35c83969f9b21e44814ef58c5a3f32778d13d1de93b6e0259152823702ac08d424d849a0ca48ca4deb8d3a37aa769c10101de15e241bc62b092a20da39cc72d229d04c639c813083a30b6419b41cf83a2073a74cc0fd27a13a2607b8e718a4e1ee271ac2e1090e19b245bc8b7249137f6314916a9bb718ac1f2928b084e1a9c2d181e11da63b6a56cc6b115b13576211863908412ec63948dfc974f127c71a8db697170fbc20c4b7d8b3a43dc6d74b3f849207da45bc52b00c22ec2295ce891aba2cfc29588b70ad92cfe1ae8b3f0dc602c4291940109523bc438681ed174e07ba5b6c3cf03d922de1ae8b3f073222da593c0f702f125fe2968178916f25fc1ae8b3f06e222dc37180b10a562e2c2b18b7d094e1af43938551280209041d582310222233c5d38b5b16da13e459386e696b7148c3c1497f9716150c4bf452b9d321254295872b1762501c4bf8e691d11190e10b85368a5714ac5d886431d1114ae2958b5a8cd71c2c41c866a89d30ffc36d84a909d12d6e32188b706e22ec41ad91430da62cfa321cddb16b614b4738463f8c5e18fa217c42f0c8535766ae8b6ca80f150c5c5540587fe1b6c96454038d661edaa00d40112271cb448954018c4e3a62543ca8706de35da912c2d92449205e17385f30c76205c72e4dc985ce053a590cdc906a20d9c615414f9642053a6c9d4011b2618f46cc54018c6e18ec6c74d9d9b2e367c31a8d9ca7ff1b6c27753fda73603e48b053fb8b3618f42ec53f98db241829fbc49b0a654fd61ed842699a7334c28389108ff718dc3fd8c5ea7e7098416b81c8a7e32c0433353ef8ec204329f6c4ef018a1ed29f5c2a503ed48e691c818682df20ac0b7500d860a40329f4c6210c7d4f9e07a817888fb187c23e525f824e46047a58d5924bd4f962a88e5ca7c7458438d80f9028d2b3e2ca8689159e0c823a1c0590e854f8680d85e28ceb0e2c1bd46718cea19c438153df8d520c4418793dd979a109a33fc72905ee19fa1f8c5970d8e0fc202ec1b900b94f2e07f80ed0af10ae615c8292a777012c02381b2a6030a2496a4ea781963a9a979c0fd051a4b8635584ab095a4cc419146098c121ebc1bb41ef87f61b7c25486b307c210246ac80a12776494c0f78024a007031c0c84f5da0063f840ce8f5c8123011404851698e5a1ffa778c6db048a45a45df81270d561a9434b86a909de10049ee8eb482fb146c0be4e779cee3bc2617c7db185d36a61308da9058d4a7668a8d7e9f2b008c15382d712c91d0e7ca84830e8544de00f80190455210e42185b6a25f44d49e59018a1ff1e241294fd38912199a6a4c51b225d351e6a78d471a91372e07f8dca8c93192416f4dad8c3a3f4c80c91371b591ffe37a87fe8daf1b5c9078789179a4b826a2ce0d064534f612986a90645342e3559300998f0f9c0f04bed8b3a4bca48ec30501f20c8a3e0c305030e1f0410f812900490ad656d891d0d7e2fec35d8d3d0d7a342c1b78a75048a0d9c1b88b851d6e0ad256dc91d198e162435e86bf17da1adc393839905bd247666386bd0d761afc35c86b71a8a345c6038d5715b62e4494e891d024e145c1b48a81048a43fc2779253046210046ac93dd80ca3d2c9edc2cf04f54a7635c8adb06d62e4256dc6b915b61aec6ab86bf180e1af468b86b727b64a7225bc4b714d94f6e09385171d6e0914124871b27b612bc20084eea7b73d2c71f510f8b4e10042f04f4b809601040ba4e3f804a03a490a4adb8d721afc60386bb1aae167456d8e3e9d6f0c149294e3f8d720dbc5404cc7998e1ae471f8b911d6e1ae471f8b910d76355c35f8c07048a1af468b910f03163d2a887c6b90d76355c35e83ff1a2d3d2e929836b12393d261ff8dae9c7f1ae435e8d170d7e301c94e830505ba1e6a6e5c21f0fa5331e32c8cc69a1f0c149aa4cc78d7a1aec69e8d0f05ba1c62282cdcb0a0a141c2848cc6855f38fc88742ab855e3d447a482ab1e954f6613a896c8a0b372c2828d20a7af125423845059b96141466850858cbe) (ReplayFast.packedGroup 6 0x42e482484370c0a10ba089c1b900aa02e40dd909b2086044c9e041bb80aa06ec0e2904e837706e402a80b900e64f041f98267237e10d49e18493219a15bc2b54163817242b47e390552186433c0dd805500e611d40b1400b9fd2199432f800b21050fde39f877701d20fda3bbc00f25c5002e332865f1f4a002c837473f800e105420482750826079c020921b05b2057c341873f059a37cc16d868123321bac2df83df1d02178457c86d50ed615ac5988fe90dca0e7c51292bb25391dae2b6873a8dd7079c375473fa42a048c5e64683864e122c6f9457d87463fd2126d0a107420b3483b413d86de2162007d3d903ce09d4020824d045a0f6c2e0813d001e10540b98dc7059a0b4c16244619f323f0c7dd860501610cee19d90be88bf31346948d371a5e18f485343f784ea10546f983270629093609e840904ea079c0208221242a093209ec13d27b10d0e55082e714210cfe83b907d06771b946c9413d83ce03946f4804107a24e6a054cfa120ee41a483e80a909a204f2066cfab20ba423c8539041214206e405b848300e6134442940719f6a3e647d08fab1f86016442480730376120c8df88e0801f102413a81e700820332003c41300e2001c0078fc0819b03345e6822d22c209360d08df3026f0b6c8cc400f84ea104c020921b001d001e16d82cd026e01c4003841504ea104c0208f3503ce1a0412682d305b2471c0369215091616fc1ef8abd179a12c40918fc51f7e3e8c7e48f9b0c0a198c6cc8d2f09f233fa126c00704ea37cc20a8327081246640d08314838b01d403e93c2826f09d402083b105b604dc1698df3023a051c306843f08c2117c162411d8762047209bc3b1000e09d40f3804105a6485408ec3db026d046e23c8663092501c60038415081209d42098111023a0b4c16693d905b237cc87c82db026a4ffc03890bd1ee64314836904b212a02fc23c80bb038a0cbc44a40718d02173402a824d08ea046c19d84d107ee46fc19f8f691eda01c47b7433f9622470c85990630cc60c9c69a835f14dd0cee7bc873f2155046e23a8777235e1f2c08d84d107ed09367ba90d3214a436c26891c3027b120c9e4411d800e10542048275082601040f38329023a3dd486990bd027a134458892150eee0f6c3e5937d1b4e432209bcabd087d04761948007082a102413a81e700820b3416982d905b601b409a921507a20f6c55e8bcd087e02f408e90c520da412c84a84790176071444a411d826e047408c84d1038a42aa09bc47500aa1ddc8d787cb023613449be905120ea01c484e411b80aa420482990ab00e302ec9e2400784ea104c2b0813706760504003800f85b23982003c007018e02f40108137067606e458c8329082a102413a81e7008204648d78781001e43047ef857d0d06046c0cc8f5b12ce0e04048855f07b608b2007c0bd03720ca408c87770f9602e4063827503ce11d403885cd07ea003c19f407185a601c4126400783ce1e5c00382d90011001e0f3827500823cd4003876a867f06e423a800b232a030c7f240079632010413a806d03ce1e5c09b833b0372158420a840908260cfc16682d305b62f340128147045a0e9c1548f1101ea202c7308343000e0e847b14007a18a412c85d80071fbd0d0e7bd906c86772c6409b839f06760b647d8433b84ea010479a833d018a0cec1a18ebd046d40260af8fb9818a04b258cc137082a102420982d3059a0b648a982db20123f247e08fb91f622c647d18f9b08f202e43318059037601cc91d5009a01241b41d09094a0133d8c1d08f7ba0f6002c8404f63a14a002c855413784ea158416682d9026d1dae4288bcd063e08b218bc4d1024100e616c803882db40541cf90b2807342cc01c839f202900e66f4831701ca09d4020921b27b215847e4813502da3dec19781c521c202fc39f82d30ede41643b58073007242dc20983db08122c7c86d90c51ec602bc9b94fcb874642227bec3050dba37742ce871d06f93c4613a81e70082382496c822d004216843168f109b4312f48914d7589361062616d16507b2125425584030835113e3f683c518be113c6164d6b86ce2882598d0f51af634d427b8d04838341e42699068837f188c2d6829b064106de0db81bf037207147e541b7966206dc0e08f8696632cc47be45c9853a1722564c213032926ae6868d7491e713e4479499b86b20dbc564911b165906f623980b9037a496a070c0e1133626aa68ccb9d0ab62dda658cd191ad5255e658895b0bde255a658c5f10bfa27d258ccfc50afa3f024f3cda11ebe4b6c58c89e700fe32c22bac575201215cc96d437d807e0df22bac57525b5442e885854d23212e0e5c184f916e52c8e58e8b2d165e4e045914bdd97ba505c46984f91189505e27d850717ed2f764618bdd0a022fa295fc1490029435686a866120ed032e35681a1019621426cec6ff257d364e6c98d9ca6f31c949bc53fb8c5a4fec9058bcca82b1aac25584ad26621e12421c2e303fe210a94fd15700424a7a944c46d251211a2953c29b0b5a4a9aa09c29b03ed5046256810693c312b44f0479fa73e1a9c3cf540f847a0a02a06c527100d502e27a8172a8131224336540787b619ea9e8c4a927a21444386918f075e07b2562c127158950061ed847ca7f74fec12c537b8dbe4dea9fdc78904460952788d20b1e214dee2778db79b6e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x125c31480ce80b7010413a807d028e016c31480b703ce001c03a93d901ea03a40b5802507fa106424b82d3059a033e3a982c480b7092c020827500fa051c9ec80b703ce001c03a80f501d203f40b5868300e604440fc823300b60b4c16c82db015215e4012860d07fa10642f090f90d321b541e08183092a02040e280cf0bf2442a067c121019e070426890aa838b43a488541c1819e425203ec0b703ce09d4003807527b203d407480fd02d61a0c2b080730222010473e8753059a0b4c1f982d91c1202a4012880b07fa01f403d8e7d0d06315c37f82d9119e08841698e090382442c17582e706ba28020e0c2d90d0607140e08121049a0cbc617407d82d609d405b800718ae1bfc90681e707e64f6403a80e9008200941fe8073022202a416982d91c12233c166868300fa0fdc126832f21ce1f6a1fbc27507e6079c9ec8007241a05ac62b86ff00ea088434183f705c6266a1fbd0e915410fce00381e704ea01d405b8c570df6010479a82db1ef907167f78f51033a3f5a0b5c0b702d64f620a7c1c51b92053c1718aa282bb1b7c2778db90d461aac0dd40b783ce09d405b8df305b201cc088815c874342148439013074242c21d6c2e305d62cb219dc6bd17f102e605780b91e850c5e3148a4884e3147c11c4267a1e60782126d05f09a2416a0e2cd3705d629ca0ddcde31c7106e628288f082a7054c26984cf2121054e84984d121510486090835d06b229c2067c32f02420e740678a3f184e12dc13840cf8d7a033c1b784f917de28ea090ca3106de2fda067c36f145d02de003827503ce010403a81a105b602da039c00704ea079c02093d900e6057c09080750342033c182939b05b6443c099412182be09d40f380411be6048c90a878902a501ce9ec800704ea079c0908073059a37cc16c82db091606ec2b0816b257a2b9c06a86d903723e441d18fa4837306e4546867b1b2607063728af8837709d40398df303ce0b640aec00702b906e67c78fb107423e8a0b1ccf91a0a17dc532415da57a054e8b08ae680e7001c13a81e7008201d416d80730ac2068405bd19907fa3832039c04103ce4f6413a800700ea0b640a982d31c120b3416d815d0b9a04840b1841921f202dc07480f510161a0c2bc8025036e17841d383c10d321b540c18495012206e403981bb1f2101ce03781c100e601647cf41c19f023cec0ce807a816f4f640ae817280e702dc1d08fb11f523e9c0398f9683773e3c7c18f8b1f1201ce0398742837306e47c280ad1e6d06e605b80ab1e71016602c84832395060e24e872f08b61cf20b1d3d903ce09d416c804102ba3cd42ef85db07fa457c1be817282bb079c13a800700ea4f64207816b026e0682090c2cd05b604820a9c6dd01a904860038121241a04742069199008209d40a3862903ce01d49ec849705a60b1440c87528243001c9ec811d092e09d40f38041059a37cc16982d90242458c95e8753084e29340a34121a57a2b9a08ec2db059a1a0208cd18f03f503561828348817f02fc2b240cd873e0e8c7ce40bd8e4e233a054c17d095e3a0a040c08118320dbc51b408186ba0d64548407b80f60d641b7899880f7252c1ae895a80eb0104116859d15cd003e1de87e0801718bc9eb4007a7b2001c20a82750826010479a81e70e7e003c1668df305b20b6c340848b151a471c2df83d10b822f342588d59001615841a486d925c601c43408081032501c60f3827505b20b4c0208e091e22089a005c1e7000e09d40078df30916104c16d82cd0d022a345e680bd008216fc79a82d9238e12c416983df07b60474194873f082a102403d81b7001601d43bb807101522cc439d80bf8ada1c9c16f40a9849a401a038cfe921aa02a405f83ad062e01c205fd0cb0cc241c2054d0690cc242fa03ac1b702ba02f42588a8d157a0ca409a80e901ce03249f784610ea61b643b581190ad61dbc0a980a921aa0cec26881211eba01d2054ca8d08be02fc0e0400ba38e12c424584130d021054204800b1c2a032436c876b16622be203dc0c702e501d67f0909903064132007c00f015209d439f86dd0082102403a83d11ab201ea05fc26b15420d9c87840a9808209d4204800f00ea1b7439f81e7045a485418f807b85ba0d2203ac6dd03ce37742f0822d0b4e4ff2007c40904ea010479a81e721f20b6c8cc80750f2e15e48a78e5b001d01d613a816303ce06e2007c40903ce09d416d919902c606ec16982d9008208b439f841521f24ffc16685cd000e01d40078025074e01ea007c73f01d2003c06a407b859a09d416c81e7008208b416981471e22104c16d86810e7e001c20a8409004a0f3c1e680a901ea02440c7806f0ed615ac0e28fe900e202fc7a7907920e23f54834807b207102fe1d0857c81530b3416c841305b61a04169873f026a001c20a8409001e1dac2b581c51fd201c40548f6b0cc23dda054c0a9017e0e8406641c596623b248638fe30a76350a03ac04108261a04204841521f24ffc2e681b9004a0f3c03a41bb84ea01042b086ea80eb002c03a876b166106e6020822d00424e6a0b1c40903ce0b6c2df8bcd07ee1782089c9c90a9e322a040c56d0f46020203eca6f06b22fd203ac07d202240147fb8feb1ffe3e3423c8075278602ec02c93be80fb058c23c81131f7a3eb47db80752786016403e411388f202e402a81b90226) (q (ReplayFast.packedGroup 6 0x2a1e0358ae90502214401289eb8e3a107a4f3c4d7150e27ac3a889e70dc62a341b38ba10eee15346784ad581d22b524f3c4d713ce2b9a5cfc0f10049279e26b8b1113cd135e2f984d713d32a1c4f485f3202e1b8c54687510be60d9c5cf87770a9a33ba626c37110d11f8628084f911ed135e5438c4d0bfe29dc2a187e08223156c253834706960e1c08884d6995f153452f4c4d962230bc9d544d987de044426c4c2f848a1b745fcc30516620d2a5bac54d0a7e2752588c24500d6071c36e8b10966304b458cc0c522c12c4616782d127c12ba618892fc950f2a1c5748ae722c623c2574c5f3202e17cc8b187da950f2ba454389e695d317fc5438acf14631b8c8b18a30950f01bc9d5875103aa091436e932d0a5a01ac0bc80f301ce35642bc834705ba178a3a8ca87243e1d448b18ae786e224ba547c373151d172e124917280df1b748b1830522c201bc38d82450b960d2c7f6812c950f1d4490f8a870bfe458c567c371110d2a1e3a8921f22c617cc8b0871b0b964cb480b4a73848a236c4e082dd203529362a385451909214e1b38b788ea31d444298d670bfe2a0c2f98d65144a4882429c8530ea217fc2f9854912aa27a4512897b86ce25ea518c367105928960a582191a1e1ad418686f70dba09141a580e3161e15e4504c71d22e524760949330912b4cb412286dd00d235645004751923a17fc3a887e10a922a0a3a8c895048a1b74996875106ce0dc44bd899b10d11d463a8889494030e641a3494b80d6210c4a547518dca066c2a4922083374cb412286dd060a343c1a3834b0ea2076416782dd038e09f47498967081e4cc4062819a912b24742f988951ac9247648e89ea93cf0dbc547499b860a4e324a5c8490246009248ec5491acd23c61b38ba091c3395483048db848a46b244ac54913d1214e2a489ea909308f410482809087086448e4801a77215344ef455f860a45842af81868fc327ac2ff89548fb70d9c5cf47cb895e373a3e3c0c702111eee87983848f2b10e48ff4781870e2b3a3bdc6371fa511861838dcb0f2a063423047778a464bca3b9c0e906451dbe31392ce8ed7142c9bb4575820615d414647538c4e1cf23a1c2891c551cfe397873c8dd707540d7918b02e51a3636a8cae89e307840c784ad0956087c2784683851a18fe2568c908c6b38d408f4617851218d496a8ea125e902f61cc80bc826704cc0ba45cf811a32422becae1256d15de02787328aeb040c83f4573847a009229dcb5b01ee07546ec81ae8a0b128422d44d18b2e01fc42144cf8d6a0dd225bc3950e31124e2d58edc890718bc39e4461812a1dca22fc63f27d2018a22ec6b50ffd116e2cb86c7261510de07a883288671a7c354864905aa2ba201cc03914d90b1e317808d058d00e601c87f2885f007c99443f7812a1ab21f9c367116d0f2e0748b0e875318749bc43a18c461c0a1c2c3d303d90cfe07f8e0e865f092446d4329a4fe04b2135c2210c5a38ca0c7c18f06450936081818f0f0907f60e08322838b440c2f441c18d560a320dec10303c106de31a92f4831f1aac0f04183843637b20b6c63325e905ae046862f0591058e3939310829f14b43968f0881cb1cb40724137820643f2072c6290e79033e2cb85ed0b6902e6812825d1e4902de354869f026e179a055c4090bcd01f60da884702dd01d631583e50d1901ce1ef85251002450a038c69d0a4a1dea037c02122c2172c38d405b83fa282202cc2d3058501569158d19170900e624682b2806b115401a83a90c2e1eec1e540159a3a05440cb4007816e4f640b582750ac201cc0888055000e079c341805b059a37cc16982d905b64af457380fd01ea0c7c77980d50db201d400a841915ba077c3b5856b0072259c3a98221088e2a3402c807d25b615d459883a121ad016686d90d1202a438c2bb81bc807302dc9ec827500b637cc039811103ce001c16c92bd15ce03a403880f5031e0c7c779816b002a106456e80d50db2158416d82d303be01d40208025074e03f4166868300de016401c80ab019e364c19f86e508f2197c839903b20ce02e4219403984ea01cc05b856102d64f64341805b03ce0b3416c82db000e37cc08892bd15ce03f407a831f1de603a4038818f01aa1b6403a801505a6106456e81df0ed601bc02c846b0ad600e473089e7166242142b9807d9a1a2a1a02cc111036e01541548221151a05b47308d9300b2418c1cf8fee80b30dbc710401584ea079c02d804127b202dc0038df300e6044416c92bd15ce03a40128db705a60b3420683c1002a4aa422d845d058a051a00ac40d00ea079c13a805b05b201cc08880b70ac24f640038df3257a2b9c074807101ea063c0208025074e035436c831f1de603f4166832905b60b4c0b58683026a1d4c037807d01ca19ec00a8059015702ac1d190110dca09ac1a140aba0ca0e7c7f84059822206dc6c980cf015601643728fea819f364c0a7866102c613e457c40ab8dca41aa02cc055090621242e787c7237e016489488e101560e1479f4015800e09d403980b70ac205ac9ec81350d06016c0f382cd05b20b6c6f98111257a2b9c074807101ea063c03a807d002a00e203ec221151a05b400acb751fde40047e78f45201e02b424184d1002901d605b81e704ea001c02d8df327b201cc08882d9257a2b9c07a82d3059a0104213811d028e) (ReplayFast.packedGroup 6 0xdbc03784d5097a4cec3cc86cb0c8e153c4aa46cb8dc617bc2fe89570a9e295a25ec06f14be0dbc365806f097a1f5c8b1854912a91b2e03786cb0dc61f5c8b1854912ad1a1e34384bd0a8a261a3ebca690fb617dc3eb4a698bde17f47914a5f90c624462f785fd06e22222431c371122113a627484bd0aae218a274c6cb0aae13a252ac023003a08aa512c0910591261e67785f714bd12f625e8a829223221c2fb892a90c729a42fb8d248eb332c469d46878bde17f436586778a8a2982337c54b19c5191e65985f714a913a637185ef0eb112f62fb8d64880b15142a58a52829f1a9c3ea406f829e218c037829181fa4582037c863029e01bc26a840519a613a414884bc89d30414078857902060c1435986f30c9a261c1978904897b15b425e83ff0a1a1062202c863060a053c03786dd09aa13a4323849719a604140788103012201b42bc84050cde107c16e8bf88cdf1acc20584bb0bc21ab433b80a2880b04140788579079e10142e589048c8f218c0a786dd09aa334c08280f10af219bc37a86471b5a259419785648cdf1354037814f10c613a466984bd0dba0c1408280f10af2040c036841d226a0034359809100da108c25d8b9f0d5912f636e8305020a03c42bc86b307b212f46d692570d5a1bec37c868700da0002274c6dd029e19bc03784d509d2189c00683d908e20e0420e9135225e0b4c80c44e9829e2444274850d0dba053c431830509aa36b4359844100122892488c863029e16a42d3890522c113a636e84d509d2092c78d44e98cde053c274891110c60c1436e8abb020a347425e90f308460924804834e9a3b1acc8b292a50d592aee36e814f10c60c1433789110d66201c22080090d5a2aec68e90f295770f84211804103292446431814f0b522442337c4d5029e125c55d86470ce619bc359844100121c0a68ec24905f9334e8b088629577218c182814f0dba2aec1248d1d0816334a68ec6dd029e218c55d8249060a2fe4669c5e10b4e314648281a097f31b7455d824907fa101448282389577178c2f286a70b52169c4828aba973f0004051486389aa053c431864f0a4e1b7412588ad0bc5277e4a985fd13bd2aee708840503f5159635990f31d690a2e1f08423007e08e20a7c14f0516279c2b680bd0ac9053e1458abb09aa053c593d163137d2c4e2a28e4895771354145814f0dc601bc4f4ce490bb7151473a447787fa12cc23b42f39576130a145c24b09aa193c26a86dd10c60c14145806f13d21a041a5812d05e6031489b81948517092c14584d50dba193c2f1428b90c60c1426a849705161b8c4f4853300de1b742d485a717f2176c58981a1067e4822589c019002e01b420f4a73870210724f4c24b09aa0ffc32785e48ae300744c3428b89aa193c1454341860a0d3c570834085171354037828b0c52218c18289e9034215c438d4a2586520d224f4c4d50dba01bc4f48bf910c527a624d83ff0a26108477f806c92231a9c2d3828d120b04145cf490187ce0a340f683d3231d0f9e25590f3231e0f9c11c48ad8b5222b245ec6a71da60a32456c6a70b4e463c14648738a7e1514628486380de0fe242ec33f22c1212676d81e080df1354037864f13811f7e3ef88ab0a022d8a3efc4f90a0e22b2037c4d51092066c037431785ee0c5a3bcccd309f2140448044a78ada1de20cdc49b25dd044612286dd060a1f7c1a3406f92b2129c0378371120901be372836710e62564253806f0dba09149668305144a04440cd89d280df01bc96644a78dca0d9c4ac84a710ba4b4c512819b06e2218a42ec06f25a5129e4ac887306ce091427e8371094e22f442e8a250336219242ec54910b922f603788ae90e70d9c4ac891112b20dc4589806f117a34a4439495989aa0bd603582f49223256469185091221256627e934c90df35641a3484987320cda3efc2cf038e193c977840d1d2516262a6916c89af1c6416e858889ab1b8c3ef8a8d09aa135c2fc85ef06ce354c9c58d35024e146c0358843129621241fd815c8fbf135c2fe85f910de34743ef486f94e6135626b85ef0bf2135469a84d70bf213542f786e3151a21bc4ac8cf90eee27a2518c1d5164d256626b85ef0bf213541b38d5322c615344f944d589aa135c2fc89590bfa1f7a4acc6e309aa135c2fc85fd06ce20b48b18a3112b113561b88b1106ce091436e84d70bf22fe445c44a7894e1b74088855b0d521352437c4d70bde17e44378d2f1a6b0dc449a4d2f89ae17bc2fc886f1ade34bc2a489f29a5f458c4f4c3671aa521be26b85fd0bf234743ef886f09ae17e468e89e903320d9c5108d29944a066a68ec86f09ae17f42fc8b111463150c53e486f89ae17f42fc886f12b2135c2fe85f914621f7e1b8888c8f171aac6ac83e10f15135635c86dd22e6178c1f7863309aa1f7c261486f9622135c68e85f906e221ba68ec06f09ae17e46b549e993d2347c280892493d3142427e890c912b091444a82808ea315145cc44d78dc6135c4f48751151a2b9c68cc12700d609041188ba1859e0a0a567c3990e312a3e289806b03aa23923a8c9e909ae1d4428989e7125e2b5454749e98be627a43a884d713ce17fc2898acf15ab0ffc36f8245265a236c4e08afb2636009403482d1083e013c13f49e7824e05f41ff86a7049645ca26bc4d713ce2b9a4a5c06b1092210c4a58ad50049))) (q (ReplayFast.packedGroup 6 0x212485a90831ec20e8c8088561083e3cc456e8053219d241e437806f0e3608941088cd900424ff2065c86f060a01bc69580cb0df62df41258328819701bc4378dbd0b3a09641e886dd120e39f418293a5176636f410886b10b3a096437a80ca9767391c5d984431ade36e65cf80089adf08442ce86dd060a1ac40654d358a7e152c6504d2b80de1b7443783050e3608441128d2b0df6212c9cd83b911ed34ae437806f0b3a1c6c11282110dba0c4412c852d19b2241c0748d2a95470f6c24a88370cf629be89a841890df0dbc537484990de2a8c31b884894df041c6b78d3494d729bc2f98a6109f229aa537ca6509f229ba6d6c2490653167436e86b10652178a6b7c06f1cfa138a6b3c54b1ce9359643f853f1105354e527854f129d34ee2a5894c93e71b74124832f0cef0b741a34311820e01bc18883f907be27cc33b43738bfe17dc1b94a99800e0f7c358852715324f3c8bb8f7f1ce224d60af8dea86e70dcc49a4677820e0c4433b8311020e34d61b38a27944617cc5134cbb84a61a9c0f649f39a5e084411290f3272234d469192331a7617fc2fb89f30a9e32ea69dc107062234de1b88a9a9a6b14343de917701e212f2697c2531a7a16842d189049a474aa403a8cf98d361aa455dcfb902992a6e44485f3111921be4378a9a953318b4549c223150b2aec12c486f8be62a4a424c5f315310fe6083831107f11db628d887687f30fe42ff85f719f215146b746778bfe17dc1b38ba887f30fe42f9867715090fe6544854514c90c46037859d1a4634bc1ef82530eda25b40378d231a5e1db49af86fb0b3a0f7c1298b7d0dba1ac420e83fd07f2178c19486ab062221221fccd2f00de0f7c2ce825326be348c20e83fd0df609242b2822507f21db61ef886f0a4e108a194c6dd05ba0ca43b64d2fa5f601ba437c59d04a61b7403380071b5e178c1fe82dd10dd2df636e83ff16f934a6879884a90931ac412c86fb1091348e03781071cfa127247bc24b1b5d138e73a854b178d0fae1b3900a820f01bc3128913020d0c968c7889e82cf00641f58167064913562a1854f1939059e94586b104b21a9c350869b1091041e037862509aa483c36b801909c60f7c879810701de0782083c06f09c6189426a83df22121b5c00c920f21e6059c091810703c1059e271806f27be135431286d700424a1c1ef87f111ee149c88486e302ce1b8c68ecdab1963153c78c4b198d621bd42cf84b089c71b8c271806e91ef189412c924718d61a6c97844d580de23dc9b783df1632491c11284d491ef01bc47b86e302ce32c2671c2d305b60c82323c2cb1c2d135632384d499b32f343c4825896330fe458c806f1d122c4a658ccb1124215142a385f7149d32c665884050a9617dc6544cd38252135258cc6e3163221da664c12902992c660378625163232ce1ef852702312c4e5898e74996333942fb8a5c96271b8c5894bf983b205e258cc06f0dc6059c4d64abb89aa048c3c440018df200043f74a8381ce374a483c409000e36ba47bc06f250e1b8c271cc8102cf4f7c31283db1cfa4fd429b84970d36059c36b846909c6108c20c8275260e2b72271c3db0c4a125c29b816725ba39ac9fa85a1120e023c6ed86d711ee14cc2719184920f189423848f7a7ea168434d84970a6e0f6c03587911c522ba428d8273278e1a020b3c3db0cf6125c312816708e20e04714913508d1138e29993f50b421a6c35086a70d6204a427193571c51059e9fa85a10d361a8435383db092e14dc35881670846001c574935682cf4fd429b84d50a364fd42d185a1092e39f41ed812302ce0094475ce29008e23a656e846a820f0314083804b06491b2e88682c482334a2c12c86a70b46046226ac6a909a90c9612a832507d61e22323cb190f11135634d814c897b44142d0900c81934504064406f897a01bc3658abb11d101be32384bd09aa01bc2f788e92466295c29dc6b30e5a03dc0ea85230a7608e42c991d31bee06d2474c4bd0c8e1354365886b83ae055a25ec86b097a2fe426a86470f322a0c1b8854b11d112f643584d50c8e12f403788f7189a23aa3f0c7e1120e3322475c37111d523de1b884bd10d63464475c8690a9a23da435c4d50c8e01bc2f7886b0f322fe44ab83710a9623aa643cc871996140447c4bf989aa4cec323486b8bde135432384bd00de2fe4626886b12ad133e37b84ce990f141c27c8908989b126c2968639a37218e43c84bf98bde12f40378d1912ae12f468c806f10d717bc1b8886a975b152c4da486b8a9a21aa5b4c007083d297e29e854519b124862a28547190d244656e92668c931b641cc86488c8f2484488917d1242244452f84bd0c8e4882488c91114be24842a48c4d15770d9c9198e8c9223297c49084bd09aa149c488924494bf248452f917d1242297c55d916324412aee4908a5f100320046714a5f94be24841b3854516d2458c9dc4a5f9242297a541c37111ed29a648f850311ed297e1b8854511ed256618281292411252e1e78cc492431b2c2f7806f12960dc4490494b8d96256403785ef1296295e1b39226929748cc2a4894a92b31b2c4ac498786e224e24acc5ef00de15144abc37111f1252e1b8886a9223125c1ec879090c715145b547d786ce2dea3dfc36717591b2e4ac84bc8c8f149c07e894b079e1efa25ec06f097a218c0378911097b) (q (ReplayFast.packedGroup 6 0x334e0c381a1226e4442659c195061202dc1fe8904995b0d745e849d580a627541b38a031953153c7094ca19312151c4c84c9b89364e4c55a856c99173d2c11749d580a61b8c62a910700a61534709805306ae15344ea4c55892e189c1ec800d08e2259c5f8d13508392f465e88bcf0a9e262a5e8c54d0a9626225dbcd530a9a34ea5d9c6db1e9120069dc88008ea31d4474d8a5c94df125c1ec8a6f00192ea60298be30bfa28ba5bec6bd0d7e2fc25aec35d14711b2e31482f71cd6085c8d382c885871b2c16148b586c222d2592c21121e52bc6317916a959f0d746cd49b9959e26e42a089d8959f153c2a18ca095371b8c5904a9984362e5a543cd4f0aa6349a542c54f0a862f42535c053062527561b3896e936727542a089b2944f0d7408c4a218a86326a4f9c6b10c5602724bec54d0a9626e23b7cbdf0a822f3a3a8c54d0a8a254a2ded2771c1109d62a69186829b1cb43b7411986e2232a065c53f17f9025e2bc85e280df0adc029c06f00a6032c08c807507be1bcc04b8751029a082c10e8a210b3a4cb42b2414d80de032c1ef80970ea2014c08c807525d2288204bc053023201d42de86e300de014c04b80cb023209d4379814d10ed09d61ef82530d4e33e40f0414d860a08441128d288233032c04b80530db21bcc03786b102320f7c1de852704ea0914957821d04162a1a08cc0cb05220534065809700de0f7c29381190c5a46044be8a9918d525f6065806f07be149c0298119254618ac05e893b86ce47ea149c62519650536065806f020f0f7c13a40cb819601bc9c181070526053451048fd9e8e09fa437d35315e10a4e06580530526137e393806b073223f2149c05305261b64065824115d10a4e0378053029a032c26f821d041621bc3c4831107f20a4a47ec6d905be090445cc2d1050521be36c862527be336409183990691137e037853700a601d40a6829287f30f54954414d829a014c065806f0db209142ce86f30d6239549968310829b014c44a80cb820e0fe4065805310de01bc26f814d0b7b0dc41b78a9a829b084418286d90de61ac42de85bf10a2393c0a645bd8a5a089410883050db21bcc3588a850b7a4ff48b086ad0772106420f8399002236da328c43d0d210d0636c839524da0b4c1a044df8e3621ba258c047009606d2220c6251c65025e037847b00a61bcc03786b10882137c10580970b7e12c45e6409780a6041c0378441159e0e6404b45898b1245e44b944df80a6041c26f806f159e14dc14944df80de0ca4220c36700a61bcc0378441020e137c328876d897a334c80646518882041c1b3871b09bf4a3c513444180a61b64379806f0d621b8c2ce83ff096236bc1248bcd25d24034003876d083d0a4e4f988fc812f1b6404b81290dae1bfc315829309ce137c24e8418812f212436c8097043a0d243548d5925520fec220928c812f094c3548096869f1aa40a640978db209041a74075873219449b3405380de014c04b836707be1d4449d88b90be614ac5ca85470a922d6403a897c8a570f7c29548b980de014c04b83df0ea211ec083893b077a35aa3a8c21b1a5d14ae28f87a1197612ac215c4ad062101d6315807501de1b5a1dec3df00d6149c63584ab227d09d612986a70b42168c8c781e0812f0dc41b3805300de09d46f6821b077a17cc215809716d510ae13a8a6b077a17cc03782750cf6014c6f6821b06ce1d421dec06f04ea19ec0298ded0436041c1b38b6f07b62d7213ac36700a6041c037852b04ea0ef42f9938316d50ef69c18b6e84eb14ac037805306ce09d42f9842b00de014c9c1806f00a60d9c29582750be615145ca83bd0ea30f6c8c643bd8a5a1e4424a918c84eb01bc083805306ce09d49c188b884eb01bc083805306ce0ef45be8275176d0ef6083806f00a60d9c1ed938316b909d6037805316fa0d9c08383bd0a5601bc0298b2516ba09d43a84b5d8a962d725bec21b10861e9c07490fe964b4e0c5d44a6b80de014c04bc61f0b3e19ec37a86b10dba09146d783af1caa025a49dd2a10dba091416e93a684eb14dc41b83db092a109456e92a9083a01ac13a893b20360e1c88a4907883a170656e84688a57014c03792a105ba014c03786dd048a4e9a1dec06f00a60ca42e08367077a17cc1b8842ba70622d21dec06f020e014c1b3890710921704194865b270614ac5d48b6f176e22e472685070a262a8c21591c1219e15447838443077a3152483c06f00a617040838329120e086c510c367144217cc913490780de014c1948537120e27ce2f98921924232a42a58ce4920f041c037853711fb23f46748547191523f62a28cac8a132c94674850911f910ae5ae88b708562e32424c59f0c3e37b433d8b19241e1e5c9f945c19a32014a1b9c06b04820a02194c59d11b50c4610e820b0049025e6de920f043a0092029c06f0622014c04b832908620f7c28f87a119764f3c35584ab18d6001c804834a865301bc1888053012e0dcc2ce85c10df60ca4182884b0956342c6d68564865301bc0298311012e0dcc2e0862d0df610c41ef87a125d21aac91b83288b834d7c03743738b3a39c41ef87a101f61aac4f990f2864b43cc192409788f601ba029c053020e032c1b98107019634dc029c107019621bc188806f0b621c6c8b1852d044208949ca89070c3e18ac2e09161012e0be41b7865b14d6) (ReplayFast.packedGroup 6 0x14c709835d00a6152459c49d187b61e424c6cb6b09f22dea3d9c52d0f6525f64c584f91319245e0298c170bde307a47ec53d13611dd65ed8def17591dce3b9912112e51dce2a6912c822725f408946bfa5ce0b6c5d945038a0613e45bb45fd80a6000454d44e980a6305c2fe8a3c81531b6c0544125824a278c2a18d40824b13f42a489d081530ffc6a48afb079a0f74012812501510d5e35e86bf17e9059e0bc80c502ed02de0298be70bf22f8a02cc00100a61b8c59085f922f5000605b805917a600040b3805909d20bdc6388357092e385a1b5ca6f0dd20f64006852708e22b74539405980b201ba0b3c001016e059c1b58773041a087c6b790f327360f3c9c847739966061a365c3d908e118fe1f0804b04710dae03781678002059c638931526a9059e0b380b700a629bc293831282cf000417b816725d5016600082f70c5202dc0298059042a081c879831304ff149c31f828c82cf000413f80b700a604cc00080b702ce085410390f306d518fe2938b6d231d0dae17b86290c9e0b0c16985e51c221dd20b3c2f70c52016205bc00102ce02dc24b8eb30c7e0dac24b82f71c2e2ffa31fc0b702ce000424b811f07ba0f3431f806f1c1a061c1068d0a8c7f0bdc97540b7816e1b2c31f84e9000102de000863f02ce02dc365c0010c7e1a1e17b8213081b31c4169827c816f103410f820d1b5a342c1fe80b6881b00040c380b7122e0ff40438e0c851f0a3c704427f8c520bdc1098c7104fe0b4c20681428c7f014c37191070a96280a29dc42108460ff41f644e984d60daa1abc2f70c5214ec63841678002059c1ab86430d950d5e000816705ee0d5c27484970d0218fc16b8c7080b3016413e463f86ae29aa274c4e9116914ee169821311f913a600082f70c5229ac6388213262a2894191435782ce01ac000805323c20d5a270c49718a90d5e371828b9d2a441a13fc05904fd059e6b7805300020a2c0b382b68517354c99d8c8e82cf4fec11084e90ee5037e2708c688003000406f828b02ce0d5c951853b01ee2b449958b1f006e18fa06fc0df0e4a1a1c3798ad895ff189424b853707b61854632847094a7473c642854119ad032e0658be293bf34dc61149078d762df21b5c05316a9037e14580df06d6059e312936f07be059c94a436b81be1894489836a8b47084466c80211c8d15566b085551a3513a6354830906164f721b5cc8101be0a2c00080530a6e4fd42d08e470c4a125c29b83db1c3e4fd435485a306260dac40c822686d71e44035851b120d037e00080df05161a1c00084e90a3e15d41b544e98dca0a2c3438001116a014c01b839b13be45242938ad10ace42a4274941506d50d5e5e983568d0f1a1c00088b4949b146c57f46878516014c61d868700d62c24526879911d929363138497079a2fc4234468780020a2c3cc86868cdf29343378ca693bf014c5e285ef09c10a2e4ef872d09360a2c3129124927333f428389388517277c61d8a5305161ddc435428b8936055c0eb851f051603f439981fc991f1b8c69d4a5393be4cec5294c3b80020daa611d13913852f6e6f789c481bf014c06f48b580a60d741b88d3286d7014c5ed435780a6390c2f7836b06ae22d21b5c0531c8617bc699836b16792f8631384970dd20f64488800c96ab1b8c5aa4bdba2f617bc5aec35d06ce2cf25aac08100a617bc2fe8b5c81bf037c2f7835d184529a66d98a6893ab104c051400193aa00045aa8bd3820604dc0d08bcf87c20f3c7064b5580022754029806f02670c4c08cc06b229203dc2938ad1095a04ca000c9d500021e640cd8d6e800300048168627190100064ea81190d62189473e920d25ca0f4421f8b5509361e64524802b00021eda5aad2fb02312d3e5a78b54975303d418581328ff3312c2a58bdb071230ea08cc119033627546cd811993aa014c5d48dc90232333464787f88233046402988ed86ba09de5e78bd30a962f8208ccdc9175223b44ea8c8f092e1ae402986e306ba046491e82770a662c241e683fd08312c2665082190412342a13bcb090c661c2c41e87ed078a09da476c9d51b922ea46478053006e23b26e4c0530dc6371a5e7c5470a8a2f3a6e3d1070a8a39da5d4c0530dc602041ae85fd175236be2a28a349b5b20646b74d9b8f3235be02988789a9f01ac9f34d2f972e1ed419180ff1d4e4fb23dac6ab06161ed2650c187032a03fc7064b098db60ffc57d8b088ff30d743fc4b09a21e466465048ed86e222fa13bc6db07fe2bec13b83c3079a0f744768e0d067e2c2213bc4970c4e11a420e842504ee468a685ce0d19430cfc0d04c8f892e01ac40c8b9706120c2c10c802518ab0f341fe841c93ab27540cd89df93be3154029835d194215242a78bd293bf277c52949bd991e27342a589bc991f15342a78c8e94a7014c65649dfa676277a461c37106ba230c2a6885e93bf014c13ac35d04ea2f842a4898a93ab2754697928718aa277c24d8a530c9a0cdc167868094a7342c0ab49dfa3fa17f44ef85490a8e25324efd1fd0bfa277c2a78a529a5f014c6a78e7d1a5d34ee5db85fd1a75354e1ae805304ea2ea26a7c0530dc601ec2a6835d175134ee69b91310a9e270a69bc54d224d34be5e8835f176d34ae1838d298fa2349e801851c83a30cdc32681d10bca0b3c9cc92ee97f301ac07e852717f1342e64d80fd03ad)))) (q (q (ReplayFast.packedGroup 6 0x15de1eb8576941b05ac16582c687af04dc1eb8968823f047c8e28c028aef1d9c0818577026d18d631a816a838714fc0e149f79912151c67340c9819204223dac1d710751d4e39286f30ea51ea634f87b507f63832189c35d162a0d7418987a8918f1ad43db431386ba0c4c5e989af06e2150c4634989950a26242a0898e837b50540de49e3a1e60a643e7424d843609324e0c6f30e4a37f24d7c6e306e23d9a47ec8fd135d0cee355833a87970c1c1e5411b8a4628c205dc0bb0235093666a824c865f16a419743b38766368233fc6290cfd0fe62d083f8932f12ac57e409f813e00f600c919f0dee00f401f8c90845b38fc116455d860a48220e1c1c30ab9042e643810a852b2d7414a49699c8e3282492c54316a523664c5871a8a03140427c850711b1140646b85011879233e9aa87198d562f3c3d04713879a4f5a1bcc3c10d3a179a1abc62f04262b240e8810f01160bc416441d185e205aa02cc0590426090c088c2f104f902de2e2804d07d901664f180b70222016205bc0b700b207441ab83790e5a01ac296849b26b246e41fe864f26d60fb2327c21914190de607e8c9a86af016405b835704ea20641858b9726620ff43279198822b090c08a4357816e2f4c5fc41438f061e82092c6b509522ad481380f11b9d02de05b819b00b102de4678bd30d7d016602c8997016d016605b8059000224941ab812513821c4c37388290fda1eb40a180011d723bac2a6896901ea2e5c0ea81f9035e29b40bd8c2506f231ca389c7191dd504963bb914706ae00040928eb90dce20a43f687ad13ee25a45cb8713026d27de2a49318824b03f427a828d024a1aac40c4925816e016449285171d320ffca028f0f1e3a125408949259d32270238cc4f91441186638c87270c3102de05b8059159d246648c853d1249270698c85451dd5266e2d38edc932f0c149c7499585ba17aa4c5c3050dba09141a586b5025233b499849599af2151468148db91b6153429f898e91b72f7c2a1898a90df1aac57e833a8b7b2c241e9813686770c244828cc71c1902a618286dd048a0d2c9968129161d016602c86dd048a4cb44cd80a9185e0162054c059265a02a446d85a910ba091418286dd0696049c4ac40598676016440c85b98d3e1aa458483fd25910166437833b01520004371899500b20d745ee81f318362b0c2dc8c1480b300dc18383ff00b2086428e85bd031a0b4c08a499590de02a4000835d132a2f9429f8c00932b1ea429f88c7180e2f04283897d871638c2437c33b0daa21bc40c86a916120ff432c85e090e7206435483ff0cb23a02437c0a906ba2c543d4473590de1cd48e4828910e51cd639a8289187e14f462048cf86ba217e8f785451cdd1cd69308ce682870c1c0a183ca8db70c1c0c8c1910a390cee05480010db6230c4678cad092a4d6c78783c306ba1cd442f833b18be48443f6897d1026153455f8beb0c6e4bd239ac73517c5233e035872704862e84467485f932a15345f244e99c1a13a236dc27501532f4c054414387fa16f41218142815302a42fec77717f102a636d80a90f4209c434e86a70d5612b425581050bf91ee628f849507b21064211913512ce11aa2fec025266217f2054c3e1079e38343c185a9041208fc05481f68f070f841e7890521e61f5236dc0b70d7f0d741b8885f0a9223222fec23f24ba07da05bc6dd060a09141a3834b16620b744e040ab83da08e4255890481530b5c16593450bc901be3c192a3117a1a7405540598a260ffc36d8afb1a5d000602980a90be617fc1ae800100b228e45398b5c80b3014c3dc80b700b20004371806f0bfa0c543dc80b70002016403786bf00a6075473e852d1df2265a3dcc0a90be6014c4fb87b916b927de029805906ba000473e82768f73016405485ff00020d740298a731b5e28ba02cc0b700023a243dc8058816f29ac029835d015217cc05b8371119902de029887913c600061ae80a90bfe17cc2fc8053182628dc4fb80010a5a289c03781d51a9e45ea000c35d0152014c2fc80011812289c2a280b6944f27dc054805306ba17e48b380fd281a2ff42a08bd493ef014c05485f9144d269e29681d51a9d10162028a5d0a8e293a431c86317291ee629380fd0f71265e03590df18b1245e471850118fd17f60ea80f5036a27dc73e93a5012502a600080530dc62c84000805306ba02a460685fd17a615145f345fd80020d7402980a9181a15244cb44e9a736007c58740a98bfa0d744d3852d0002014c54d84e9122e1ddc035806f103202a45d44a4d81fa2ad23c8c06b0f2229341f649d18a5a12544e8497f80d607544bf4a9b80a600048748a73843628940c3424d820609340f08225164929be1e68b08944b1aa4184830b179a4c224fbc3e3096203fc69e49a78002014c56749938952143436d83ff0f6a4fb40d0492fa75224ba037c05900de39f44f189930bfe2eda4c9c0530002016403789e321d101be0298001134e17e403787358a9a264a054c06b0a5a3b6436d83ff1e1e02a400b92c90af248bc73f804d0b0e1cd24d3c00100a601bc2a691a892d3265c4fb89691b8a269a1e5c3cb0fa128861ae8bf493c71674486930927461dfa037c35d016d016602c80530bfa17cc5ae405980de278c02c83671cfa14ac3b949b39366153c510490d843a2fb2479c8f3199e141c48649e386ce) (q (ReplayFast.packedGroup 6 0xd420b8bba806b065428f8525097e041461a8bbb12ce00d4926811d030e1a9435a827d059619c4060861d065900d65dd8967032a1434555851f0a4a052c35a803505a60b3416d85670e5e07741cd8389019900d635a8187032a149428f8bbb081e259c0a5850d155612fc1cd818b04fa0b442b5855b117e1eac851908b1ea64084857909321d616cc01a455b8e5e07741cd83890ab52eee14082cd05090e264ae83890ba2032a426c0e302550e2642683891311245646888cd11964e0446a47f98ff20e345e845d18dea1742434c8690a8624525d9c72b247107060e081a082b7056c7d681451e51056e0a4815b1e250676065936881c3152464c40c181964802053c39b014a029c06b80c1033a03825d6c5431945226e7f981411f511d5e7d581411fe9156e5ba855517590336066889b0f561d5c82240cd819a156c5d6cfaf02823fe20aacbad02aa05047894bad9f0e051478b4ba9860e38347ca8b668f2b1bd41e9879522d5219630e864b03910176014819d10ca01725bec35b13312dee2b387ab215103365bd814101992dee7f38ffd0cc63fd25bbcfe70cca3fd25bacfb102823fea432c53d10c92db647f854b11dd25c64b88cf296cf1aa456f8e0c96c30b2c169828296bb18ec6b64b5587fa46622aac5550ab52d1e32a85e4964b277c0898775270226f258fcde10a9a14fc43247a98a261ea256fc4390de12b662d581de958f0ff42e28b690bcd177e14185df083d2a66678853f1a952a1e4fa854d19f529c62a489ec949f2fbc41189328eb3169442b45558eb2154c2f68ed5150d154e2aa8d570aa634b23acca4d0bda1d62526c5551ae528fe682853f1abd28ee1fe8add07761b846dc86ac9257345494e8d630aa634e21b0c5f30bf224ac1b08c12945f35ec2a28d049137227429e889a8e2b3284106821f1a15026e04d871502551f0e37a85a50f85257e4af8136944f1eac86e45918ada164208bc88f022e28fa501d00f02823f124e9c04d076226d24e1c7ab138527364fc85431ab5272690b8b2e9387159c86e49b59c1a31420fdd07f03f526c621c84e8904b1a741e046059baa0cb604a832084df012c0f586ad1db61684115425d84ba0cc41968fac84bb20948154109804200740844185a01237aa05cc0b91362097c0c240b984de097405c90370c0a40c20c2c1851e3d0136026804f032926c67978f250c0a3cca4afc4bf07a6289a2adc95f0ab5045e08b8a709343334408b8be8930b0a2457b49738a9a14fc4ed49718a9a27b22adcd1f1afa156c6a1495fa6ba4f546a14535830e0684025911c89ab33742a189c8827f34d429a4047808e04fa133c4d51369083e2a385410a9e274a023c3e50c564874921804704ce083c0474953915215044574695939a150c670434d8e4e0f648b2834d100e1a54527492592e2153c492494f929e153c2a08962929f257c2a18ade909b21342a785411341213661985431339211e42389770a7e25ca423c54d23e91ede4c2854d16e51e0e4a8853f129d10c63f683c518be4c148d1431398a614fc621422796ea335c2a189c283fb150c2a089b082e3254c2a18a74826721342bc8eb481970d740658e0100ef0d74065831308621edc065835d044e14bc614831303aa000460a813303fa03d421b8be502e206d40d78ac700c62fcc03b8783179213e4612838b18ba39e44148c1d098a01645dd8a3a8f6f032c1ae8bd70a823002218cf9306de2a6451d422781960d741138bd706264cac91e422786ba032c2a38c0a82673e4c065c35d0266236c06588470c562b641ed8313092a20dc4e881d50862387c2228e910046008411d822701ea1edc0d7484786ba04cc19547b78fa2065a3b7c39d0cd110c624a8eb28267032c56c831302660a2e07e843082671b8c18a831315b2032c291843107be1e8407584ab062232ea090d149145d032e56c835d062604cc14580cb15b204cc189812106ba0a2c46d81718a2e03d43b7817100c61baa3b7c43706550486189835d15b204cc14588db06260d7456c81330516032c0998ad9062600040908846851703f40fe940d131107f6526925903f904ce1ae83130dc604cc3db828a86570cac3b747b78dc64524427854f0dd2280a099cad906ba0c4c3718133220e15343db884e82671b8c099884f0a8644f258ac2db05bd211e0ea80f5172e06bc0fc884728162fba57ec0fd20fe227a57dc49526b526464c8854317f52b6656c835d06262bec561885e95f72b641ae83130dc6371c73b85492656213a483c36f14691f9610d87e50f99048635e86e3024201644834ad986ba4ac493e41338dc604cc18a4acf891243ba4fbc9f70a9615146554ac381fa5032518c3c3146105c628b81d501ea06d40d7882b02e2462c93d87d2949f12543939219222605a4527846a886f075421b43e987aa0fa401241fd8a4603f40ea81b5035e07f44158b60867703f44cb833b10312afe315852d1cfa0f6c41b849527ae2b744b3841a95372ab42a28ab292e325c42a089768a07140c5b184fd16cd2a165a38545169529ae56e841a949f44d420d4a39841a351251bd00307051ede371831503aa4d023c1c6b5099e1d4c31387b707364a7c00441fd84e21e0c10681fc946307e431a4a2f83aa03dc29192ac944f0cec0d0434d8e4e201c8b283d9092a12ac2c9834d240528862a4854d11e9) (ReplayFast.packedGroup 6 0x1f44584821901da1f2a08ac0350256061c0d0821901da2c2420081148257037c01a812b006a2c2406f801d0f5104ae07a85170dd5037e01a80df060e4a0c5849355006e04ac4b28c80826f0b5456c412b806a037c16e828e81bf00d458480df0d0e037c01a812b026e2f4c00e802100460e6c15383bb077e19f42c0880d0dde024c298869f0d9e04bc0c383552166411c7ab8fb304ee0cc41d88411213e11348534355999a248431e89f684ef0e6c859908d208e3d5c7d982770a960cc61aa82ad20ca09e41398f2d205e051419888c084ef09dc22b835b11c50efe01a812b01be04dc03b8bd323790eee01a812b01be04dc03b8bd312ba19f44934137803a00844b2861d065a0a5c04983ba81bf29341e6812b149a259401a83bf026e037c43283f9073642cc1f785550ace42c21f7c96500ee1bbc3ce40df806a04dc0958a4d12ca0efc4328035026e202c0958a4d12ca01dc4ae83bf03a20fe4377891509f6037c3638bc51f2a22e41f7882503f21cd42cb85d7087616da45cc13712ca01dc4ae83f90dde3e5401088b90e6b15542b3873520ad22e6377891521c2431429888bf025e3f240a084d3202a2914871486588c615144d58d0d16ba256241acd01130a3122231c8351ca2395a0e8c21303a10efe526812b006a169c1e683fd08c6396c1df4825830e1a7c5dd840f22a913ee27a84fb22aa22fc34f88188bbf33bc67a863b19e1118e2d388250bc10efe1d88137077e17945aa8e810bc2061c40c8533000e09cc2ef43bb832e2c0a1d7c80b0a9614fc619838b194904ae1cd803502560edc00483bb16120ebc5de8a6f0c4e1cf43398468877700d4584803502560edc1d783bb05b604dc23188651186160420788b888c704ac16d803508c629bc1dd83b705a24fcc14186ff081e4462231c12b08c629be1fe865a88c704ac1dd8035076e118c31193f288c704ac16d801d00420e6c01a83b700121ad41fd83fd0dc20b4438e809304fa0c7c64843b7876e2c22095c39b006a293423180090256189c39e867314de11a2095c035149a118c0958bc10cb61b3c32d8b090b4e4b225e0ca6f177b1d045d9cb0916f716ac4e5cf9515bd04ae1cd8463006a293435a872f0ba201dc32d895d025600d45378a4c825700d409589cb103104ae01a813703b62c2401085a7251a04ac29981b91f5a2dec0a08ff688c729342318bb323ba1a644064bb3806a2934584843900ee0ec43cec1372379118e01a8b090872008432d82db08c62ecc367879c97671cbc698873c88c7065c2318b038362477c6484a4d806a2f4c6404a3b85b6179c9f9865a942b16ac43243798b4e0de24e5c6ab0d520f04584497397a61e32493cccd071a09da48acb03189d230e03b878c90e312542354861892a0f3420c48359a0e38ec68146db86ba236a2a9c553149904c68a389be806b00d436d81308ebf090c45c85e48db70f2c01086da8c9f3f2c80a444185ce39ca098c03500d604c41098bba83170edc9f94131806a04c40c583330882062c098839b006a1ad4327837509321fe4313800901961d7c4ae89670149193e01a864f02622bf40c588350f2314b424d8791189920d60c5803502622bf4327853b80d614b424d853a831700d4098818b0ff22bf403080cb03811fe632789b109d216ac27041c192e6337c2a189ca831729cc01a813115fa062c0e087f917a22c941ae81f91766442a3d5c0cb2215070601a818b064e07043d5480b98960e2c1c68bbc8fff01ac140c2811651070607e81c08f5732b4885418b806a14b4098c0350262062a3cec5a7226a4b22098c06b0a621bbc0984281859a0a020c5c18b019a1eac01a879d043208244d884e10b564e6a3d5c18b13591e760c38035032a03e40c58ceb0d52032c2d989ac8c8f11f430f91c527e516ce4d884e18c424fca0c5c03501fa149c0e040358316018401a44418436110201ac03509c2230c47f854d10e1156e2ad856b928224dc7b289308ab70d7448a44e1806a0d6c46d44bf86b62f72206c0e3025d004e855905f2056428400990908713032c32d8d93215a05247d941fb927a237c4a088a3106a25120c8c4950c4211c20c5c035137d05564388549124d03360658cea80bb15144304035806a082410c805d014f43cc0a1405d806a033402e8035014e0c1c0aa841704f21a0432382dd02a1055605387d1006a0824482805d0426055429286bf2401029e05381a10d562f3c0f040a7806a084c286852500ba082418f84bb097e029c4b38417081e001c926818b0181029e28684bf097600d418f80f10a4a01741098209120a029c0aac4e117c1029e0ee821904261ad48da80a71476107433c828305a603043ff861d0ce60cb202ec05d006a033610480cd034224141e780aa819b0c7c5e781fa80bb00d410d82130412149428680cd034203c425d805d081e001c0c8872f0d6a05540d086b50712062e35a818b12090e262b3839b0e5e032c318895d12563aec381418b8dea16ac5a38a1480bb03340d080f10322143406681a10a4a1cbc01a82130d6a093c02e81558ba2047606589e480bb0e6c55581dd236a15ac405811d02aa1eac7ec8ff91e563ebc02e8f52823b1cbc1c440cd979e00d418f90fc806b061c01a8bcf0f3900d60c386a9032a147c29284bf261200d406682f708190336352872f0e7a120c31180c0806b))) (q (ReplayFast.packedGroup 6 0x36444eb89a306e20e6c48c828923a910c638d804c8567013421884db043205b418286b5276a0aca275c37110d111fe23f85b689b70134148816c89a71af435d8d2488ff11fc41784bf0dcd10c6026816d060a1ad43d3810501e203f4159c6d90de602540f9c6ad05fa08f4879416d809a0c142189163030e05b4122917100b22cc437a898a82db01341828431030e08240fc916101fe03b435a82b310ba44ec029816d03e6134c41787451532136c97a84eb0bbd05b637b8053012a06ec1cb86e7105220bc3a284fb1532294c26d816d12c913ee3f68823099610e427044eb8a7e351a269cc5d18ee3612262c58d0c764bd4569431386261aec35c898686271b9c41487ed06e2293a159c04d060a10c40c381f922c6014c2698bb300a60ad418984db056631dc80b42b39052131454c82e7056624b226dcaf30a7e2c1215ac4d50d76297c15a853f12ad13563738bef10521fb44118d510a7e33da269c4cb26da294a265d1f30a7e152c64e44bf8d761af41b88908886310c4239c371163d115e2cb85d88863013421887d1060a349a218c04d08621b7412280590b4a19542f1443188620134029899f048607ec4be838b1cf21dd43fc8d510a8627c2226c63b25e910c60268431048a492402c4431886226fc026805318ee1b9c56d85430a7e2712218c9bf009a014c41884c1105e1d14393813104864bd48778633090e36941c3934b039606220fdc6950a9a07ea20ac667090e10c2121c4d50a9a14fc4ec4131882a15342a18aee809b004c02680cb0d6a04c412e8bd30485056e53584688263013436d8777135e150c608404d81961b8c098804d02b62ecc476443b8daa194c2d285e3037b169432986d505a60c8416c925082b709d4026c0cb0dc604c421d81030ece06f40d0804d02b510ee5fc86be81bf0f6406f426b8daa194c135441592c214fc4b1440d88a643ba12ec621013904c618380130d6a04c440c928302962c244268493037214cc12e43ef8b561bcc36a86530e3a178212ecc8110be4fa44b28711244a09721ddc219041206f41e78164875f041448286210f2904c609886be873722742a4885a871312a41c289050f610d8628f814486ab1524607433190724bd2195c6350786033a095c12b27d10a8e04683cd001509de6808af7189237145f4412b82561cba135c5a510aa0b4c2f141fb8a7e27720ebc3dd247d070e1e78904834f188c9db41998a761e420acc1d9276505265dd8415082605160eb85928283144c55b4137820a029a08ac105270d037e97081e0813730641ad893080ef319c1448b1c806b16bc26d4013806a037c009807721ee126c41d859080ef00d406f86b5002645a403b872d0736045404d83750d3220344ae80a504f2185204dc01301be018401a8bd30d6a45a404d412f8126324208ac03501be1ad40099169030e1d9c352869f06ea203404dc077236d004e06f80350d6a004c04d86f7060e1f445848061025e1b8434285c50a3a06ac43880350136045406f806100ee4a0c8db411581361bdc18386b5006a2c2406f8061002604bc3708685022a0b7409b412f8136052c10d80352506037c0308013060e1f4440c919b26e22c24289812f00ee46dc09dc3fb0a262182097c06103f204ac1518151070e156c19880c3940605240ac8f8e813700d458480df006a269c011827701862b24153803500ee037c030895d0736004c32d8d931ee2008404d81fb025e04ec7d940c3806a09dc03b80df00c225745e980230736004c07a809b1556030c13581d116da01dc6c9865b1f660e240a28141082e10547fe90b3214e42340d68cb508aa3d5a061c07700c225741cd8d930cb62aac7d9856f03320a9c0fd8389028a26840a08417081e3ff48539097034e160c23a8fdd2162030c26981c2813700d413b807701be01844ae839b0026196c6c9801d00461ea42899355215a0a9c0fd838902b2026c7fe41459f660514796427781be018401a832b0342004c1aa8b090dc2040c37a86b50b8a1a145de827686ab00d458484cb006a0cac0d0810301da061c10c821b10324d541cd801301be144c1fd812b075e0d541f784190762024c1dd819706c2103484e4361a36e0d8449783610a0e28aa206d0a51eaa3ec47ed80af08e64afa1f7d27b077613ac2c391e48777474404d81b086ab42ac198c8b5236d0cae01a8b09003a056c06f8061006a037c584812b0ece09de8db824386ba0caa0adc31f0426054e1858c911752024a009c03500260c1c584824325a20b748ad412b879a188421c849508d104561518150802700d458483fd01be492c01a83bb00ee257413b818726aa475c2d381a1020604543bf8819081a0e6c1aa80130bca07ec003815a80270cc4319824312ba0e6c2f386b707de04ac25f856f00263eb412e858702a62fda095c4bf02550d5613b9355006a061c1dd8331022a037c925881903421dfc206810300ee25742d383a7073617342b7824f077e001c20b85e70bca1adc31983ef06aa072c2c18a3f08762b2c4e48b06887725748d2870b07eb2114260934a87df24f446f8931128a1d0c45143558eae0d545ba43bf84860a0a198c27306610eee1fe8277030e1d7c0038b4686ab226c23a83f50f9246fc21687d90c024e245bb81411f390cc616885e484ef16e401a412b87362be208ac0350d6a045437b83070296) (q (ReplayFast.packedGroup 6 0x2ae0268027015a13d421882090156070c8b040ad809a004405680272466014c21881f9136611fc2cc81a8815b013414880278d6a01341828011086207e401380ad22c6030c27a809919022c2439686df09360fec8928d750df617120a2c5511131030e02982b514a502b60268027013202b43da89ac815b090475b4027815a10c40fc8011009a014c04c802722c6030c39681450936042e37184f50afe042c280890b0ef21f842c5838b0c7a0a242a883c8828b0e5c52981158dce20a43f68bef104632e42a58cf681870e5c37181b90cde2fbc4fb4027818602640268053002210c40fc80ad135a1cb41cb849b004e13d40a240c3886226b410c8199013102b605684d7190100d61fd8034815b013436c86f30862004418280990dc61ad4061916322c202b405b9321000e0ab420e40c3802201342188099135a1b6437982190d6a066422540ad8db21bcc9fc914111c1009e26a82268023013421882090022030c3e8802724660eba013c0990022030c3e884310432082437a804d060a1ad401381bb015a02541398497018e1a0416b8382804f1b8c08a80990022030c26787d1004e013402985330372270c7dc81db1405030e218804d0186090405640c38022026402680c302db48cc5f040c3822a00440138099009a014c37186f5060a1ad41ba853303722ecc29a81dd0ace030c5134011886208641048099009a0afc0568011246643cc0b687d12342082448285ab0d6a070c0ef828303da16ac20784170782184434041df84f2187437a86790ce2107456e81c882db013400892330862082408a821921e60afc05680990c3a014c0ef8a49050645840e181ed09ea105c8cb816c83bf0264008804d0862086430e82cb22c203c4168832c8023013421882bf002202b610c82090dea0c1435a86df03760d2c2d5891c8023026421882090432077c15f8027009a014c37181f503ca1874301865d049e292414f8313037220ac05682d525ae004411841e584f21874189841f03ca31aa189c53327ee4c4a15fc24100990ab69fb841e853f1874524853318d6107c50a83b70211009e14f804d0862086404c861d055a0f2c4d88026855f192c19042ad843208248b080e902b90a7e0268291009a026422e872d0225090e1c982be83cb2b7450a40ada06a3d7c8299081015a079415685d483bf005c1f68797142905b61cb86e30dce209c87d89a324260e2c387415d812a272c012411581321924026409988620824026809922c2070c04c843104320824879816d09ea07b206dc0f1020a1ad401285c50229026602683050d6a026436e824500b21bd42d28e5501b623846768b0e81b7016437a82450dba1ad42d28e5522c6036c996933081b70c141a387a7059e0c4a04cc04d00a605b41a2809902ba0c140ef818703f2090c06d839b14d1036e026830502da0d1404c805302ba077c0c381f90486036c1cd850881b70134029816d01b60d1404c830503be061c0fc829f02ba090c36f8331055e0e6e09d8b0886634e049c28820853f24e441183710fda24fc4528943102606da121ca53053e04fc265839b2701077e04c84728353165c1b8893282bb0cc499282428133013418291631a52013442180db068a196c0b684f5060a1ad40ef86df0f8a3adc09381a9059e08f40ae802501321c720efc04d02da0d148b189bf09ea10c40fc81df1086458c26d808f092a0f34474841889b7210c274444b81924582220c2090e350d1602681fb860a04c20d4c30501d20d1419141318db20e646c44113a2c626b206dc16d09ea013418286b50dea06a40a587d103f2082410c81fb0262090c36f81bb1d4e16ac04a8b090252468408980db0696184c3078569000e1614236911318fa2c7a121c6e30ef21f842bf88f30882042a089c04d022605b2098c6b5009a0c140b686f50352052c3e88209043207ec0fc9163079616ac0dd85b30896089c098824308821dd2225d1f109f2325c2a08d1682270c140d486b50296086437a82090fa207ec0fc89bd13be1dd40898b2507370e7473941fb8db20e549388dff0692031c11b844b0e3a0e6a0d4c6b5009a014c0b681a903f60cc418286f50862082410c81bb0b56025400c84c582524612198c6e30ef214042bf88f30216163431d8330881b02540dd41fb886201348b181a90ff207e40ef41f5a2c201320efc99f03f60e2c59241a98dea013418286b5086206a42498b09009a05b410482190db213d418286b503764cc4353812909da158c4df41a982da077c0d483710a7e150458f8bb3122d077e02683050d6a458407481df09262c3a0efc04d02da210c38d820922c203a48b183050d6a1bd436c9321004a214404a868507360d1c16a81df0e2e07d44df439b89ea2da21a2c12315d2001c0ba43138696375c13d42678dea025401286850cae07220b6c04d060a1ad40b682670dba091402c86f50b4a1ab417e80fd25c1099e026816d24660c14694826685670c14120834484cf05b4026843104120acc10c826700a607e426d9233062613aa133c1f92466014c18286f5052245840788267012a31d2133c3970dce209c87d882f0e8a20a43f6839b0b7611fc4118595120a272c4dc894f081a099a1cdc9ef202e131457342b3809a44ec02686d90de605b49198053060a1ad4159843103f2082410c829121e61ab42ca84eb08fe) (ReplayFast.packedGroup 6 0x45849c1871b01fe03b40fc820902ba06648de862722c203b438d9163060a231c06f869920c106666c981991b3e31e45968d8b1b321c141c587428333364c0cc81a90392077c6cb8d8f0e0a0e2c71541df9c161fac3f990fb091a16348728b2e8393364c0cc81a91c960e2c59193810512363a0d4cc6f15ae07242f68b2b25e901de0a480bf007601dc9de835680ef053401d87530292004403b93830e3607e40d441d190a2107a0cccc671b062c740cc8d868353060c51f853f1aaa316c5868d5b03330b9c0e94077802202fc0a4807701ea0646453853f02db30141ad891a80ef004401d80bf0ea605340a481990342065417d830b03f205b40c18077035215140c841a98a8a35ea0c8cd710a0a348203bc1a90f5e01da0c1cc4903ca33ea0b6c1f905f6065c0b691d903f606bc0ea818306b624dc4a0845b121d060e6108c2b08b62fda0a6c0bf007607445d94149807616f405fc149017e004401d933b19d505260a480131a1e077c05f40df84e6053205fc0110382060c00881c1017e07cc104803b020a03f40a480110322364c32d80df0dfe279424a836081bf0044053872f0ace24ac785916a817f06440a480131a1e00443d381f90436037c05f41f3829207ca0c8c149002206440e0803b0026343c0788105088205720c8c19101bf037c01d42198d0a11ba0fdcc671b0633cc60c81a91b0e476436483010c81077e5f0803a8293052435a803b0c5e027400889e4817f077c54381e50a9a27b44fd896b017e119c4fc41e595ee33cc6828d0105ce17b401c41df9352153462441c998de319c7058c78829300440e08149158600ea0ccc62b0f9a1f94184830b07d1064600881c0829307ec0a441838dd200ea0a4c011029205545be835b06a9052600881c10076052410c8182829300ec0a4810503070f6428f834d011e06420a9c725013100ee35a803b02a61bdc1838b0926aa060c0cc80130da6070e3428df9006e16ac88d86ff27e5060e01d81532506060a0a9c1530026070c36991550076054c009830522c6458407681c30a321b4c12090608387054c01d8013002248cc8db4153866a00ec0a982130ece060a0a9c33502a600444b9803a82a700ec00881530432070c08191b683870684641830b032d054e39386f30d6a061c34f814b02a609f433882cf05bd054e0a981870d6a0274512863082a700ec35a86f50386054c009830522c21c6c07f80ed041210320a9c15304260cd401d87670391054e19a8153039300440e4878c82a700ec08181528393070c01d80110ec614548db41c38076004435a81c303be0664009830522c203fc076809516120724407878c83931bd43c686d322361a1499086ff147607220efc1c3002206640098df9236d06660e1819882a706840ca821902a5070e5e9803a831f0c1c69340c987be32ea01dc18f00261ad40e181e503be4e743698277223600ec37c80c90032157213bc18f00264a6c0efc011221600440f2810504ee09e20e1c18f00260c140ef81c322ba1b4c2988535053f09041a541c383be070a13cc18f03e5077e008818f00261ad418281e501fa0414078809503be1b4c0f98277841207d6053920083e71c6c00941e5831e458400941df8dea07ca0ebc5ad120901de6c38d8b1b064b5403b8d868387004488541a9835230620c7c011031e0cd488541a99b0e319c6e28b1c831f17f419a8011031e48020d1c6d9025b04b41a4418f8022442c43588cf034629cc35a8631013905263938149031d069e32883b10d21068e0cc8335035200440d38309034506a600881a70d561f5491a41a78332068408280f10de61ad40d385c30d9a12ec1fb41a78342061c1048011034704dc9004199866a060e00891b682db2fa466f8cd119f633cc624827709460c0424883f082970b6458a410f937615044ed40c78b060ae205fc9f50bda27b2055ccf30a7e353204cc2d705aa0b7a01ac2d50cae02fc18d40118022084c3ff80110426061c18486a90d3e2b2401a8d0f0196188c00986f30d6a02ac04c8bbb007e0df45b3810f08720f4c15d846e8157074400840998022343c065821304fa0b4c0d340358022343c00986b50196188c01a809d04261d9c47640358022343c564803501fa1b6a01ac0350022343c35f40358d6a004468780cb0c460274009401180224e0c01a40598b8a068a026cda727e500d600881830195004604c801100b218748168013004f1b741228f1a802300440268305004e1f4404c86b5006a189c7908d26806b013401383050fa200d49198d26806b013418280270fa21474063803522c60e4c1594035809a0264013830502961f4428e82190f8e06644d64027809a02ac36f8099004e0c1435a803522c645840768187161e042e3138497079a0fec23493230df2368a01ac0ab0132009c008804d00a6189c18286b5092e042c24b801b07ba01a40eb841d014200d2085d289011e1d72055c099004e01340b680aa818704143dd89048157026401380110dc602ac0d4872d0932030c626810a835313d40dc84970c71030e35a86f306e902ae04c80270c4e125c98980270132125c05586270022013402986e30a66075c25f80c3060a45840768b0f079a170420c40ab8132313405540c3811e271c40093d3249902ae593804c804f013401380ab060a458407887f1079e2c3a056d2230011))))) (q (q (q (ReplayFast.packedGroup 6 0x6d40d7918b0216021c16084a51a89042e07a81d502de06d203ec0470196004c01d80f50d6a02740ea825d09ae06bc311807c81bf257c2ba40cd86b2308204dc35d1459004e04d89e506de00440c1809b00263a6435f409b8136004c6c881c0813700440098d910135004e06f801313c901de53f854114b1004e39380130de6120c03b80df221502fe087854f1759026e0c1835f11b5004e09580130daa026c0a99019019a0cdc167864d2325026e095809b017e033204dc01100261b54393809b0132032c17c8193022e04dc03d91f705ca0d642978bcb0216301209bcb2d18f227ec6cc8d5f051205fc1718fd0825701dc06f89e480ef004c06f80111206148c07e828d0d4e196403b411d8a3e0d3208bc2f914222a74525895b068629fc085c28902fe3f4206fc0cb017f10ec009409b8daa194c0b185a5037a17ac16a83fd0eb1004e04d80cb017e33ac05f809b00261bcc39384830f5502fe06f80bf02160d6460785491331042e0088148817f037c57e80be81bf026c06540c7831e220204dc0130d6a188c04e801101360562060d16f030e08344da40bf8022240a04dc0130d6a188c04e804780220d74483836f0a7a28ca01cc01d0805004e04d811d00721bcc35a83750136032c0e080110026011c04d80cb151a0be418482a700721bcc35a86ab0d3e4dfc437831f01fa094455581171399026e009869f00721aa401a8b7b0cae215a01cc039002248040cc835f131100e6023801306121aac008809b019626cc09580c701be0b8c01c85f102861dd201cc1ff0072064204dc013008e1a7c3558011086600d417c8a8d017e031c060809b236d030618f93b1055502fe023801306121aac65681370137004414681e1032a026c0279348809b2b7420c40478026004402680c103f20c7c11289f31752032c023810b017d030631586a91c390136026814f018102fe0a680be829f053c026801301820c2c18486a908fa0f8c323404d80260c2c026831f02da441490e87aa82db01340a7c22500260c2c184861f19b10136009804d0e321eaa026c6a90c3e013423e40138026053c0b64133842204ca009c1a101fa004448180fd002505660ac812a81bf032c06f414f8022068401d80fd0e4e14b40e18cad029d070e90c84950ac235720d6c36f2555053e03d81a906b2053a0d4ca590a9e256a0cec7970cf5066e29e8950833305c429e854714a1064663789a909a230e20c7c4f910fd045e08b8a1114960a247cd41838f06150c2a68a5a82db09d4675415d94ce152c52c415986b2303c29e8c04829f153c5ec414d945e0bac1ac8acb18422f2c0e98c26817f02fc5504149951615244ad413b8dda4492099c78927b904ae53f854312b5042e3928afe81bf0d6461340c7a3ee284205fca9d152e2844525834303a502ae879889e815344dc302409ba43a295201dc0111206004e43c8011807600441838013048a45c48b080c5265a2c3a009c6b50076004418380130136266c58480a881371ad400886f70076004c36a8307013602a49e586ad01da040c2599355017e00440558036817f0044183803b0d6a0fba055c011060e00ec36a831c8153026c0c7801081371f44008c03b013600448a286f90e46236400940118022026c054803a80230044009809b007621cc0098011015602fc18f87fe817f00ec07c809b0d6a266c27440ab8022026c05f81588023004405f80ab237902fe0098619013502ae04d89930075026e01d809b228a1b3c193872300260c14122917122c203140b090608137004404d91bd17a600444f2809b813600ec36e83050d6a09141a39223015602fc574884302664cb425940bf807630bc04d40ab8eee026c01d86dd060a09141a3917124461ad44708fb9029d026e05580130e4e00ec36a809b103203d4375830b017d026e04d80ab0b7a00440c840ab8022070401d801301361bcc393848304d61ee204dc0110156084c04d8767236d02ae01d80130336004435a843b01360274318824d236d026e008809b0eee442a04dc0110076004c21d819d06b64ad40b640778daa058c16c85e2807701dc01d86d122aa01dc28c803b80ee1ad401d86f7060e4d5404d86d30156070c58440ab9a5600ee03b939d00761ad4055809b1a1e0c14919880f0da6458c8b0871b01da37e48308bb304e62c2419a911b0cb61bfc37c82370d0a11bc0d688650ace193c2aa90870746404a05fc0c7032e06ba055c0ab137e026c94d80768157018403b409b80ee0cd4009407780ee026c8b08d0f060e00ec35a80ab099e189c0859241161200dc4b284390ce611b40d58242815701dc04d93831a1e00ec00886b5021648cc584913b0256018c055409b80ee0c1c9aa8077060e042c40c80bf0022037c01d80630135042e03b83071a4e04ea06fc07702161ad401d801304ba037a09dc7d100ed037e06f830707761e12085c0110d6a00ec009825d19d600ec03b830707b204ec085829d146d04ee3e9899703c212b4998410b860e0ebc1528a36817f4c3c03bc03b0d6a02fc03b815d00260c148b1871b0dbe082409d810b10b904ee0a6815d00261c6c0fc8149270601dc36f83051a1e00440c1813b0a8a35ec6b48d7f066235c209dc0bf02ba004c38d820900ee00ec09d885c82bb004403b814909ae46f206fc011237901de0a4803b017e004403b80131a1e) (q (ReplayFast.packedGroup 6 0x64455a409b86de093404d824d0dc6153c03d424d86ce1b8c0088ca9039d090e1b3835d166907f62cb84c709923a1441141e18c3a0b5415741a5848a4ae20cfce5d099a2a7a0b7d023201e3d7c0d2894681b316b49f5409f841e23f2038c5a902dd010e29e81fc808316ac56f403f89560e1201ec07100e50076036809f0702010400d8de70d4a00fc19186a3008607846f880d90dea1bdc1538e591cbe007437d92430886398c6e88451007a38940cf89b705122672115c3e51a4501be293806e8437148c61641ef83de1c3210cc1630c35084e5e38f4084130c3c7a641fb887a47aa083cb59078e2daa05bc0b70bf2283a05bca0b0bfe2c6a02cc059020e02dc962825283e70d9c96640b787be016602c86e303b602dc1b9805909c507c62a583ea83d70d9c5b541e58dc6076a0efc367169d076e1f581d78a963c620e8c39904822efa0ddc1bb192d041e02c86e3020e34720deca1b09fa3922083c107037907261b38924838708f4a0941bd80b2063a0ddcc930b1a30c20d1c3670fbd06661f586e3032b15346d541938d7a1aec3eb418f86ce1dca0bfce7509f2286a0bec36f080905be1878b3e82db12a428886df024e4c7a0b2c2d302bf0b541a34153854a05920a7c703036a075439740598e360162095c249167e048e16a83aa822f0dc4445887511122234980887a81a71b8c00980111d9502de6f680ca8153323403f8af680b3061c185830901962f3423e403b86de2eda00bc6f507ed004e00980b70152005c1ca828e802f02dc01d801700261b64379805901a6283407683050d6a083419f8851001e1d02069c03b016e016400980a922c6076c4194059816e004c00b83050d6a01644cd811680b302dc01d8013002e0c1400886b500b203b408180ff029e10bc0b68e7d0455016600980b70152458c008819500b244dc0694059807639f400b403b802602dc00b805900761ad4182899b0e2900ee02c80a9002e004c05b91630db20c140b6820d024614cc01d93cb02560cfa0a6c36f110d04ae35a86f3158d048e0099233016d016600986b5002e0c1402c899b016e045e01d93cb067e09248d640598de6004c18286d9016e045c05491630a66005c00886b5007603b407f93cb029e016421784b30e3a05b411593f9000e4b046ee41178022040c3c283d7226e042a054c017017a004a00bc0130db20c14927816d002602dc36c83050de61ad400b803b01da02a4106833f10a21a143a040a980261b64054816d016e04ac01d4017802601d405b803b0206005c64040d3832e4ada00bc0a9002e05b400980b722c61b6418286f30d6a1c9c04e86310582034c07684d727f20b640d140d38de606cc0cb802101a6045a054c16d002602dc8b1803b01da088436c83050de6004435a84bd04de3ee46db401782da004c05b9163060a1bcc00886b5002e49c49368341054a063425b8493097a0cfc8a881db0369005e00980b702da053436c83050de6004435a803b01da03fc00b86210ba202a4106808d0e2a214410c40a98db2051c0548711068d005e0b68153041a02dc01d80ff020603b4009814d0246025400b4153802602dc0b6814d00761b64095c30501fe00440a38a00802f05b400980b722c61b6418286f30d6a06ec299801702a604ac4f5414d8246458c36c83050de61ad498182110b3e05bc35680ed01a64ada091d1630db20c1400886b5013a0974311861f226e042c07f814709ae4182085c1970215036e14d8da8816f004c09180db016e049c3e2817d07fe1a9c3c787171d0104161d68342816f004c06d916101fa26fc35a86f300260c1436c812302da041406d916101fa03a40a68477000e0884393848302be02dc20f415f8a5a036a0a6c01322c203a410f820d0db20c1437986b50af228240a1410580260c1406d816d02461b6437980110d6a053401d80fd01d203e40a381050c56060c1b780be829b05b409180db00261b6418286f30d6a00ec07e80f9029a448c1d9800f0e3a0de20a6c3051096058a082c59d020a0962091c01301b64e5400980db0db20c1437986b5029a05b416c81e7000e035409188512642107c0b081a0829b004c06d86d9060a1bcc35a8ae9069600ec0b0815f029a05b40bf820d264207420bfc0130db203e407e86f300222954891816282df187c133414d8026036c36c8305069600ec0af816101fa2ba437986b502da0414990841e820b16fc02c40db82de004c36c83050de6063c06d816d03ce0b64082814d007604243e04105860a12f4094834881b7063c169816f00261b6416d82d9059a0b7c37f80db020a1ba41614105802605bc18286f318ea07c4008817f028e041499f417f802605bc18286f318ea1684482817e81b7004c36c86f3060a05bc63a81f1032a143406d4191860a075c63a418f80261b641828a0082ff1ef40b741578ac2055a0b7c03b00261b641828aba82db1c6c009416380221ad43224159851240f2095c0410255005e00b805880570e0401582c482a731ac095c01100d900ee8b0801380260c1c09588190075053e379868c829b0044669414381d203e401241378a823012095cd2b0025045e0f5872082174eec641407d820613c41f083cf14720092009c07d002600ec0858117067646f208bc0130e4e48a2085c07d021648d2087c0110aed042e009803b01ea1bcc35a872703aa) (ReplayFast.packedGroup 6 0xfac18e8194810f005452b806f0046147c371801510ee014c15d8051079e0b0c6ac801f047a081c16292a727f20fcc599863d010d01be01180150dc621dc6d582b51961008e00a8091002a07cc3718877004601bc99686dd058a0914028878b004a45c4077857c80470054011809183e601a62a283ea8047005415f86e310ee008c17b8a5700a60afc63b882f090220a43f68597097e1b8c43b85b508fe0f0c0fc827d050a08cc11e8069270e176420b9196804700540f98a5700a631dc417874510521fb42cb86e310ee35ac70585b503f20f0c011863500df15246d540238202093200ac01513ce041c01187990275008e083809114361af400a80530dc614b4011862f092a022c05e860b00de05fc73a86e7094220a441382fb0fda1f7408980b1051e3a2c62f411380a614b47818f010d7a1b742d282970d5a42ac5d387070caa4382037c3d904fe108c124814e8047041c2968091002a1b8c2d882130a9639d4011824d03aa4a8c07b811b02e60f8437580ab00de0cf414c929880471b74011863f045a356419782490ced041e048805314361af43718e4909fa1b9c41387dd002a041c2ed852722ca22b424f83e7049237ac26c9172820f044c048c0150dba0914574932d272e069200ac1070b62024400a85170686049c0b5821583aa2394033831e82d7145c093824d01160c7a083c091002a2a3c083413b8e5a18a429681c9243204ec39c401583f602440b581d5032614b400a849524321e8c393856c802b0244296818503aa014c37182130a9639d407b92a315a2046c8a586eb07860f8425690f3082644ec2f482990f46182c3f580150aa243ec75841fb80d609041788282830b0d9c1b78a2282d7041c048818502d60c4a02fc04d00bd05ae045852d07b200fc13f824702d5061637182130a9e25220b5c7a104e20614635414f83da24d411c4107820e024415a8312820f093410a820704fe0c22048c6e30122041c8a489e901220c8c083c091020e053c374833a829f16c4271824d0a220d0a088c2410221041e048830b0dd2093410393d081230244589816b020e1b8c0488e49143613f402981930dce209c3ee90fb1382182c1bd8557070e2e9c56841078dc602447248a1b09fa064c02985b1020e18bc0b5808d16261acc07b81b3141a37d48ab814f2276173a0b5c0910dc639242a48948820f1b8c37388290fda138c49d810701624ce462f41078c4603dc9518ad107c20f3c35384ad21e607ec06d40918326014c04882fd05d20c6c17b810702d607e419b82f705fa0ea4195882f104e120487d82b2820f0c6c17b809105fa064c0298107165207e419bcbef07e5041e029831b05ee0ea404882fd065620a43f68b2903f216ec411810686370ba404880530636077a174c09106150ace17b83a9032601ac24b82830d0208cc31984570f7e154c384409181224cac15941c38dea0e82048c1c312750026314871b041a45843b1850b0ed6500c1c4809113a60ba4004400f8dea188c007875486330dbc531428f8dc6182c373882f0e8a39d42a58213105202c42cc833717de207c18c828e852f0e1c8ba8633052e183217dc6ab05f61aa46ac881f07fa0f342cc83c1087202c2045c08b07ba002a0c3c497023d042636f8305030e08348b081090a6a200c3e0426b81da047a08ac6e30372034c62e882721f620a43f686b904a2152c08a847f104609ac6658ce50cea31121a1c12700463d2c06e8d5905b2494a19dc75106d21622089c33b0226138a1a0c6dd067f26541a3433b85221b8c10985471c910cde31b841486570d9c71b42bd80820f4c21c82bd08dd0c8e99a80f30a36049c18fd18507f64dea18ec6e303260fac6b58a570346152c373859708fe3c64414882f03f21fb43a2832a8637064c17e86e7105220bc3f6874506ce218c18d88230bd215140fc83c30c6a2e620cfc7f7107a067a18dcb6f16d6208c51885e8821b01ac08693db177d09be1b3826e86270d9c423430b86ce1622184c011031d041e1b38106821b1b7c008933515d2043217ec3670a05040615980110dc63c642a381f2810f1a7434d81ed03ee0f0c1438e2e80a3021c10a806907c2040402842c5803e0c3c11e90608587252c9c342b380d64a8c2938ad107c20f3c35386ab095a33149cb823d03ee09ec4f189cf05650b068b29411100d09fe879827e838718bc1ec806b0a4e50340f6803f01d61a9c35583e7272e08f40e1827b15c6490a15fc36725950aee15c87a104e21a7435186a70d5612b425581010ae60bf215cc06b02350ad628f801107b24594403800b15f627820c4c1d503110ace29380f70d0502260448dc0855f0bc414b8bfe855b004c39f42a7a366478a14dc74108721c5213cc6990f0d09860798d1283f7188c0fd8c91057a445c130402380463b0a13bc2792521026e1ae819b04ee004404d88790db6148c07e880684ef0d741b3827684af095c410428f930215345b74279854a4b6213bc96f0a862cda13ac53d14f909ce24a83d90a3e1e8413885931dc6444c235426f96de13e45bf419b93221524137417182e215240cd426f8a7a263a135c623060e1dc414e878084cf0d7498b425d86ce47e20a6c3710299064637a84a918da16ac0c84253847a494a128c37106de21f20e2c1c518ed04f61b8813c849b026c38d81c883df07bc3b541918dea))) (q (ReplayFast.packedGroup 6 0x357c04891a4821b342467d8d0516e22bdc2cb863b25ea080c5a6410181de137c03780ef162247b400780d9021a3134008854b0222040457d41119982330c64a8cbd16be30e438284a10b2e0bfc523858c821b31340088d0919f634145b88c491cda1c142cb863b0bda0bfc9f8810d0786114c57d8c8c81b32a3c06c410187860402086cec50e6d040629f8a3f234a355462d81010b19042e58092f4820f333c5b78ce915ea341c6238cff0cea0bfc144883d0f5a2bb2077c48b01dd025e31d80968203476c06740ef80de003c8de40978ede388a037c09700de01ac07780fb020e09fa077c523113e08e425684ab07c24e5c080832480df025c0378523120202c4588806b01dd01be04b800f23da02fc0378050820f081ca0740eb8a4e45943558130812f041c293806b281a0f64374803f012e31aa011c20f0045025e07580fb00d61b7412281c705a2025a083d293001e48d2080c23d02461f3a077c3d90071038e077885881c3080c99b409f848a45c2021c04b045d008e04f804301c1003e007802301c600441b8836f027a03be2a1888281c7003c011801124660dc41b78d6480470dc41b3800f0dc6008c6d58543115d03168b880c520c1008e007802307d60d9c1b8853f115d008e1b3800f06e2008c371887705760f644a94023801e07cc1b38371002b14f4457400f802a003c2d880231d6e034e00893e2804716c4007801500460c4c06980150a2e049c10a40d381a61b8c72485b1001e005401185db01a716c400780150046034c06cc2410219034e19180148187049c36f93350a36039c07980251d4e0fec27740bd973a15145b940b1861e094a011c6e9095214448a486b3024e1b7c02981ef049a3d2c0b686f304310056011836f002a458c043c011030500560118ac30029008e01180871cea0d9c1b7853f143900e624a852d02b6106c6ce8add08d600e40474087804600540588087092a1c9c0c4831281630d9c588806b004600540078053010e14b424a8c4d016209bc4c68b830b2e02f43f680cf078612d40ad8aad0dfe08d440b40bd8c76204c0cf92f5155d02c600784950a5a0d9c02985b1065620a441788270fda1d1487d80b1017a22dc2a68a6d18be0f0c0ad86ff1b3a162c3db81450ff902f624a852d0c42056c1e185e90a7e2e22058c36703d64994556844d0ec9021e011807195820d9c8f14023801e021c00a80530dc616c401182291436149ca0683d9007e01c4635896702d205bc27e8e4924321bfc9eb4071802a149c8b2869d12020c3c00780230b6208a4124815f00e1008e0078087002a014c2d88527281a01ac4809165061e08f424f86a70756008c0c982cf04f607e40f480b1146e086c1f9859914da1fac4bc8391134502c616e88548047008c0d24087a6560052037c0f70a4607545ad890104721a9c37581b50ba6018c15286f0802b0054043916300dd021e00a8086812318ec2f48baf0fd6121c87d93e51cd1021e8bf836723cd005600a8afd002a003c02881c880bf393445b405183aa03dc961811a802b0a4400a86e3001e014c2d88023049a069407b92a315a2392450d83c307c21aac25690f30d7a13f4908812f049203640584023962208a200ac6e3001e014c01181f9049a00549518e49143606141e184fd0389008e293800f00a61b8c0119023002a06f2011c527001e16c4114806b004605d40bc80e303b24a8c31f810b076a0f3c01b8277047a2e82011c0f71275005612680f725462b441e783e10d4e1aac25690f3025e08f40fb8153006d003e00a805f001e1c6c106916100961254135802300a211ca02fc023002a0044128801500460144008837106de152c43f4023801e005438d916100960c1435a805301d2157c9ca80870a5a12541e6802300bd021e00a916300a201ba011c6dd0af20ff4563802322e501be008803a80a3003c00a802b8e3608348b0804b014d003e02880150022003c3178251012248cc043400f802a014406986b90e3608340fc9161060a1b8c0088053001e01bc91980ed012202f436f80c3055a02840b2802a8187012c0c340bd8dc606e45f7926281230054008817c80df003c00a805101a61ae438d81f900a601bc048810903ba1b8c0dc853317de0734807409183ba1b8c009871b041a07e48b0804b060a004435a8053136a030c27a8bef039a394c2b88af10e5e125c1b540878a9e04f2007c0150e3608348b0804b0dc61bd4043923301da342c007873d055a047c3398964801f005402880d300a61b8c37a83050d6a1c6c8b0804b012a378c0dc8c5d104e43ec0fc801104a204542a5800f0c660bca043c0150e364584025806f137e083415e89b480df014400a801100d304f42a7825080a300548b080fd164d008e00380a0802b1b8c00a887700460144034851315a901a600a8a5700a2008c371887700a60c5c6b5806907d601bc317849509ae2ccc2a68dab011a0abc61b83f280df005452b81e500d3005402886e310ee0c5c6b580230dbe36443b5902716660f3c6ac833103f20442028c01503e601a400a81f3002a1b8c01186e90a8e3c62011c6e3002a21dc04386dd058a0914011932d00a20fac037854b1e321254045808d023e35648b88ae1018a06ca037c01503320146371801510ee021c36e82c50046147c03780510585021e00a80230dc621dc0298317010e) (q (ReplayFast.packedGroup 6 0x740159161279600cc38a840104960cfa019d161279603fc38d86dd060a051c1a382dd18f500ae00e80090292002c182803322c21c6c10f820d1d4e00ac29a814080670074004814900160c1403785b119a61b741828125204e1f0c036871b14aa051c2228347011e2e7a00ec00900160c148b0801784960312004c1490016016c00986b500de003c033800924661c6c8b080ff03f2005c04980e502aa055c019801d0141024e36f800b060a016c00986b500de003c2d880b9028e0d1c072818b02120b74167876900da024a084c3750a96064a072ca7f0a7e299a00bc00b00121c6c0fc916101fe03b40a4806f00ce1b7c182805b00261ad400785b122d2005c0c18a8d095e3a9c088871503ce0392004c06f0016019c18285b10012042466940b9951a067a004c0b900de002c0a4806700b6004c00785b102ba002438d8a8d03f2055a0aec1490172019c81384a9156a01bc00586df060a16c438d8a5502c6051c222834700da460c5cf40b980ce1b7c0a4800b060a01bc2d880b919a61ad455a80f10952409c00b40b983220422033c14900b6002c00986b500de003c2d880b924661c6c0b681f90d32019c0ca8a8d02aa0dd40ae419582ae0dd40ae81930a96062e1b688fe80cf16c4037800b017205b434d871b03f245840a4805b00261ad4007916903062a34088818b00ce188c509896d04d1062e35a916901fe051c072c2f9032902e60a4805b00de003c2d880db032e02e45468155033215344358a668173016c007800b00260c1403780b90e3607e455d869901ca055e0c18d93022212e40c540b980b6003c0058013060a1ad403785b1033e1c6c669804b226e29540ab81471baa418434c83750352062c13482d1087e02e20cfc10505f202aa0cbc14900b601bc2d8819f151a18740cb419f8dea036c0a4800b060a067c3118abb0d36338c0d894030a6a078411841b180161c6c037862319c607e40a4830500b6004c00785b1030604440d8853504620e1c1b6856a8363083410f80a6833f036c0a4800b00b6004c35a806f001e16c438d81f922d2060c0cf8111954a044454b419f8d6a45a417c804b028e06520cbc5b112262a320cac06d04d1064e1b688ee82ab17c40aa414980b6003c005814922c60a44675418b86da24f20aac36d126d052602d800b00de003c0a4923303260db49d7414980b601bc007814906da05520c1caa106da250206dd161001502ae32d80aa818b1b7406240ab9b264222049c0930145019e3118ce28017016c00581950306003c0558b8f0e4e01bc0338543130502ae0c1819500161c9c02d806f001e46ec0de806783aa48642a08212801706540c1805b00de003c06d8a291772065c3cc8bb502e62eac0c5800b04264bb4296811b01ee4a8c45e80670812172c055418b94521e6418185b1105a08a40c58ab8832f016c00780db1306150c5c740db832a060c02d806f001e06f406d81968117022c3f44197838a1fa429f91ba81b7067c3f4800b0117152c109400b8a5a0754317808d1066125404582a3001606c407387a3004a36340cb85ad01b615b40f39284833f4cac0cf41c5a65601420dec00f00de016c7738543237506e62a78212832b003c02d8183032a2e6c903854716be4cac048419f842615048dd419992b617c44fa419580b601bc724800f032a01bc02d8e490332060c2a3932b0425066602d806f001e39242a48ee6832b15143f4419395161514533418b83fe0be480f418380b601bc43b405b8da61f8c02d416d860a2aec8b0405b8da620340c1816d164e060c0b6805b0e3608340fc9161009601bc4df8c8104d6121c0c3836d123217ec175866d2666204c1e187ed053629b40af4187830e297429f8a74830f14f42a28a5a830705b402d91610e36012c10690f32466318c011416d891605b403780e082db05b48ae417d8ff64f34303416d8a621b4c8aa854500de14940b0c16106c605b20bac36d115105be43e8365142d05860b78a1881ab03540b0915481ab0c1440180d482e717ec360863b03fa2054334826304ad05be1b2887e82db0db4455405b8916016a088c1111045016e369806f0b62016c94d880d02da0c14377816f19a504b683082d9025905be182871b22c203fc076814720c105b603780e10b6208a417c8f2702de05cc1b2816c82e7151443f416f82de17ec172901e80bb152402e416f86da0d8c44940e181c20db41b188b081c322141b28a1e80b707e403785b10e36038402d836506da07e438d86d300de4554292816d8a8a2862070c0e110ea0804449416b9afe151468441698c42062c21c83c082bf23ec2a2892282470d942c4406f824601840af806f002205a42a283650a7e2e120b4c5452759057e0918061024601bc008915d0a4a057c0b2c365054d057e74388f482a723e41b28b6a8247003c008806f02460516080853f268d048e091806f0022003c9a385430a8236ac78c83d9057504f62438b8a82772e041b2890e825f24dc1b28baa8247003c008806f022b3a9429e934682273abc45b4101a6c623fa077d3af06ca2e6c048c54516e101be080830d026203bc037801100d62c4406c8c4d03f60242088c7eb0fda43ec40980968123003c29691ed01222a9c2a59133021b12546ae4091a3da04342a6853f236e00e41e18d550bd21fb4409809112d627ec22689fc8123) (ReplayFast.packedGroup 6 0xf340108db1162235644bd84f909421f6c09881d51cd22e940bb85510c763ba201cc06b162200e2010c3d90a9a36c200ec00f001a007400493ab0dc621dc29589f303b50076007800d00124eac026800f0dc621dc00493ab00420ca452b800d1ad6007478c852b03e1007600786e31666014c00e8c5d104e43ec4178745012d0086007800927560034010804d8c4a244a010c00f0dc62ccc029800d00124eac0268c5d104e43ec417874510ee35ac010809714ad013637188770a56068a00ec00f00124eac3718877001a13d400e805d034500ae24a84a6801f00ac007800d009a145443b914924ea14fc3f4404d8056003c006807323da0134028808a809b0034039805b092a14b473e883707b60132039c00f00be0032038c16f06c605d2015c00f00b6003402f807323da00ac038407380b60034007805f23da2afc038c1b92039017e6fc887680b700340078009116647b446e400f801e003402d8df90a56036408081d700bb144c551400f80be003426f800d00b637e402f805d001e01ac29681d502ce1b5c37f846480df072c0b3405f801a37e40a2805d80b614ac006405b801a002402d851517463464436405b8012003402d805d174633cc436806b16220024436852d0a96043465b405d80c2003202dc00d00b6002402e8ba3057221b202dc00d0012018402d89ec80bb1b4c6fd400fa21639f4007405b8a863532010c6b101fd003e24a88370c560f6c488400d8012003c006802110ee3904019805b0526009c0ef405b801a00840078e49011e176c010800d001e392443b80091c8200cc50d84fd00a61af4373882f0e8a01cc00c8acf042500ce28d802b24be0162015c3db0c561b7c093851b069e497c11d4021801a003c004802111b9009e35884971cfa0f6c29b93f507f21d8435386a10d361e249ab88ea8043392443b89e50a8a3a243f440198a4e3a241ef862b0f3e503473e87610c7e48dc8958019029e3b840ad40198a4e50340f6890101f60eac0f482dd0659003600c800d004207cc058805c80430034015801903e602e40384019803201d4010809300420064006800903a24eaa010c00d004200d4007800d004215242a38071077a0f7c78c809f2551008600c800d00124eac8ac8b11001223c49d5805309a60d9c5bc82e709fa1b9c417874528122d5c07585451b6100660068053001e00ac02f8625241e009c36f803300de4f7c36b8019004204a406e834b070e01741198b3314ae0fcc12d863d1349009e006802b00be003c04886250dae009c2a4805b084e01c404fc3bd258a36aa013c0210d621b7473e8027048a167421f80ad1ca9017e015805f012700342a2847b07d60c8c185405f8056003c048805f166602e405e405f81220034015803500a615242a2854700b619ec02f8dcd16c625d406d8b5081230d9c006405b87b60f7c5a740358d621b749968e7d255e09142ce92a1013e0162015c00d0012487a006c03500ea00d40078009001a35a401581d1018900d60078009001a35a401a8625241e016c02e8ea480b7003c004800d1ad202447524035801e00346bf8b17173600246b48d7b00560ca44248d711aee1b0401a8c61061a3a94562879b03960e1c1fa8808806b166c36082ff2602201426e847b25bd00ae006800f1af62c5c0048d691d4a0b9c05c802b1aee33ac3c680371cfa14dc630805b1ae100ae05c8106801b003401a800f00561894907809300bb2b1406181d8805700340078009174621b403580b1024e146c6458280801b003c004800d1746017408a400d806a01d401a800f00560034048c0b92379003609d8b330aae0244906867b025e044c8e08547084a03bc0068f1881230f7c07740358122003c01a81150162030c9034091806a003c04880c50162030c91640c5801e024e23d80ee8123002404880b1018629c2048c00910d9017605c8090806b024c35880c50db21bcc01a8895265a4abc122859d06222ba44704035818a024c00780e5017200d489d85450f1a341457b8cfb1a02017462440358db219ec1ed8035034d027e04f8347062234c40688338818b024c07280c90126039405c800f0212031401b8cea8213024c07280b9001e041e33d83db0f190396049800f01c903fe36e92af048a16749508d3111c103962a38f190a9203bc1ed8dab01b74b1494040c98dba0694996824515d20c42062cd930a8a05ac6828af719a233ec6248d010d861cc498040b98a4e0ef40649177265a24342ce820b0ac9024e00780092461023e1b38e2680e70dbc4ff403380664b92037c625241e37b458c819d0f2500ce10e82451fda356498683108057151c2a28549001e00244f68cf3196e0d949958930803b00fc3cf842b273d003e24583350da61abc004806711661bbc0c086ff0df20824007859d18ae00746de400f8012019c45986ef0da6060437c86ff041200ac039880f01c200cc00740678dde003c00586d322361bfc104829f1f7215f2019c0370a8a21940a9810709fe00cc5a78a9b150a22dc02ec53705ce016e0fc81d2806700dc0b2815f112e235c2cd828905fe0e2c304400b80124a6c00585451035003e007929b02462884433402b8da61abc6f6859f0cf600763b0823711c1003e94d812300b9002e5c98365123d0026005800922c6016c00780db01fa0702004c00b060a01bc2d880090dba)))) (q (q (ReplayFast.packedGroup 6 0x49cc05880af006a3442058c0af006a00440588359110902c61ad80af806a001c05780b124e62ce41b68011146902e601e8026816300d4003819b006a022c5e9853d000e2cdc1b280af804e02bc2928007066a235405780b1118a00d4464858122aa0c9c468869d119a07b497f83c3107a1fb4067803d119502c62879268815f00d404540ad8dc6009a01ac061004f00d40134059a8020162055c6e3014f001c590409185120242052c0b303c600b42e340138b86004a051c2d126c1020e057848f010502867028e030e05027e2cc808d186e121c0be4097851218dc1bb860909221a2442288088127001c88380110359022e045800706a2217a048c5991c561a2c304408f85a20b5c5ff408b854e00440c3800706b2217a040c007052a02040088a968103001c06640778ee20b742304075800e020201ac011006901ce003910680e3001c8bd406d800e090c7228b8080cf019c3f74069973217b45c940678e52491c31284110fcd017e5cc82e715650176216860080b7360402d8a950a422ae202dca91152a2c72029c0fd20fe4d3a025c007056d00ee00383148027004c18a40398dfe11c201ac0071f9900ce003809a804f001c92a4025800e032a010c0070529007600e813717b10076602853d181e14fc2a18be91332007401080df24a9008607b81d50369007600e812111a500760468135021e495200cc51f100d005e24a86ca801714a499e935080130bac17188a0800f001c00593950016001c00491610072004400b86a10e36012c108806d0032009c213401985f204e41ce83a3014a035c88980a2802f002c00480070eda1c6a004c00700164e54003800b002200243778018800f002c00e8007002e00e490680210df2471c16787ef1bee2752010c01d002e002c1828007241a212c1d981a0802f002c0088009003a001c585801922c60c140d080fd044d003619a8012800f00940058011001a00e417c801d0dba005c8b180210df2060438d8033000e04e40828053014100ce36e830522e20d1c80491830145008600b8025001a007436e800b060a1ad4425802102861c7447b40218b3a0c14108812a802f0094005801d060a005a006c00d00160094074801d01f215e418280210abe00cc1fe83408067092c00e40218016003401280fd22c60074182801100120be40108033006a45c2019c0d300150036006800a803b002c00e91630e36458402580ed006604cc00640338066002c008801d22c648cc006896900760dbc1b880c68077458c006803900220c148b080ed025a014c36986b70d361a6434e92330dce20a441783c50e8a00ec128805b06de152c18c8a65140a06dc530405b860a458c8b080ed025a1a6c006861f19c645840768ecf05aa0b7455e403b80220f5431582ad0e2605a40d5836f0a3a045a019c00b003a458c38d916101da012c00681330016004400e91630e360c148b080ed025a1b4c36c800d12d200e410883f900b6041417c923300662f3433d865b1b2600ec8eb903f0a9620d202dc19314b100ee0089163060a4584076812d0da6489403b825f205100ce08282f90066187c0554033979a386200ec00b003a016c0088033007500d680482688067002c00e805b004a004407e8068803b002c00e803500b600cc108822503ea442a02dc0250016007401c805b00ba2afc4df405d87b618ac67c825880b700743158025001600cc1128211006a004c18280fd014e03c455d81330e5e09e2028c88d05ce21d201cc2210e3500d600580250da60c142458aba80671c6c0054025a2c2002a00ec00b003a0034008800922c203f4010836f0016458407e800912e100866578954803b002c00686d301aa4582006c0110012003400cc14d15220db4498400d8da605b2005c00b003200748f6800d00120084019800b003200748f680350426002401083df0a96009201ac00b003200748f68009004200341ed80328043390446e401d8032002c02f4019801a0064010920b0c5a009c12a825904460072013c3e307a213145e640218016009c724853d004100ce3168a9304a9009e245800b01c200642a38071045615140b040259cea1fa2010c03524e900762d086df1ab2332401240198016002472080190016002446e40198016002424588b28017002c0fd800c801f1abc007400b801a002c0308019042e14ac32180591e32152c080401980160184004934280170034005821700ce006402c8cbe80330034321800b8012002c9a1400f8de61c8c880400d8012003c00e8019001a00cc720400d801a006400e80b127a2036200cc01d001a00643cc800f03920064004800f0042009c7204019801e00840048e41003a00645e380391d12359a01cc00f0392006600e800d0a5a003c010808f0012390402986e3092a2afc00c8e7d0f4606240bf81850aa21c9c70d860a806b0d9c8d84021803a0bd4010801d001a14b4035800f00a600e435880350a56016426f80a1043a082c02881d5150605dc36b83110f122f3437f861f1b3a107c2c78b61090e0ee42a88241240a0ce414182e100b609bc336881121f6017427c854b0375017693284630985016e807839f21550146007800d00720084295818e8073008400e800d001e00245ab80390572152c6d84039801e002412e4021803a01ac006852d001e00244e8849511e2214c01c83d907ba) (q (ReplayFast.packedGroup 6 0xdfc22a8083015601fa012c02d0d5e1ad433180550d621acc1bf802504061d3c67884350a8a02ea001c0a3004201cc05a80bd047e093c02e804f0b9a1ac435a8ef71dbe467420e84750c660f0c1da80031cce00b401287470e921df42038aeb1dda01241698e8f055601ec3fa820480e7013c6e1406d802600d202ec04f01463aa2027c0ed0146013c0108e9f0cbe3ab42ee802108421acc07580e080b7028c35886b30d6a08fc14283b508920aa42238084809f173401080a30d621acc35a806d016a017433086651df6177476b841d009e08fc14283b500e20aa478a87470e921df48c48aeb1dca0ec4024844909ca377a027c05b009e3cd202dc26d014602d435886af0e021ad4732802d0eb63b940248ddf05920ac405b805a80bb01b42e6826d0d6a01c478a80ab00ba1d32036c0211b76199407640218042028c35786b501c22ca401d402584ca4dd2010c02101e201c4009806d004236d40518e97016649bc3a6842d017a102c95982831d8e0b6c3728ed10cc2034c07d4021809e01cc05e80a30d621a4c34786fd0d5e1c0435a82830102052c9f980a700ce008401285ed01c9020605e80a3077d01ce35886b3076211641f6406d817a0f0c35786b501c603a424a805101721abc35a86b300e61ac403380a701c2028c14180ff1e1a17b40408acd233a01b420584f71e0903fe35786b50d6601cc05380e1014603ec566919d00da102c27b8ea30cc23c0207dc6930d1e1bf4357870105a6052c1908d9281f314fc03940f18d66038420f80eb8a5a022a074c6b10d5e1acc35a806700e60f1c06140e381460b6c14140a38d261a3c34b870101460b3c50982cd01c5028e07589290d261a3c34b86fd0d5e1c0416782d114260b3416580a301d103be4ae8ebe81db1abc35a80a681d71acc04540e9868e054416f895d1b263afa072c6af0cb6364c78640e3868e032a070c6af004d017e2f6805e818f0a84196404d809a1602057c8410e8a15ea026c04d018d012e66d863719b90076008807280270d64009836f0039004e057801300a6037a009c363049e001c038801500962d0c935853100262cf42c08b45168205cc59d803d01bf0ccc045404b849e012a06ec0071465036e0038b3681b3001c99740d7801a0cd401c40d581ae03545c840d7800e00445408359180d035600392f681a7173430040cf8d8a2aa2066c053011503260388014818b0d440004077860e01da05cc08b000e026c5e986e300a21b8c29e8038813b4cac013407186b604d4057406780e2019c5d14099831a010404a862125b20b74190409186a202ba03cc0150022003a018c031129a15044a840318a86153c528400f80f2002600480e3018a037c0454009819a00d405c8887019200242f680ce8013033406980c9018a02e444386b501c61cac22f887b11160244366809d001e0264018887500120562048c0cd006a034c06480c50172221c35a80e30e56117c43d888b112246ac04f838b012221d2069c0c50dea188475580c8819f492c44440cd8192033434c91dd0189033688f88850a7a220a064c0ad111d02e601380610172022a063c525011500d601a827515110296003884e8027001c009407b84ca029203cc0070e3d01be003826680d3001c03d4067800e38b202ac0ab176900e60038ef0806f17b42274035806e22341ad8034806f0ccc550800721d100d60038a3c8003014400080d717290006003806f006e00d401c8b9b0be600042fb8b9907520bdc50f4039819a01ba01acb3900de031c0648b9b007200d40648b9b173a00dc03380cf173212144208dbe807300e403780c701922e6c50f85f5173201e402a403980de031c59c8039173a207441e83c501922e6c067803580d200d2067c0c9173600dc73d920b27424d9445b86a900ce2e6496a8287179a190c1c1818d23f5019e10b8066819300dc2f980010bee17bc5cc829d019e287a063cb9d167201bc01b80c701923a7441e87ad21da0d641438a1f019a2e6c2f985ef1732033e77a8b92819b2ce41ac8a1f006e00d403482170ffd01a65d8806881932e7401b86330c762e6401c867f1ced01be028808b00de2e740668b990c76001c59c8dbf107a20fc42087ed09921d1401e85251726165c0678667153e0f0c09e406f80a24c7406d405f8d9218ec06a403781b603245cd8531006e170c5ce403781922e6c29880d31732017c06c8b95006e2acc360863b01ba2ce46df838d01aa211401c8069098201ac30f86d700de0e9206ec0c909162e6a06dc015000e0d6c59c40d9819203645cd403781922e6c01b80d9806a49e404540d5871a042a01bc0d301aa2e540348b99116e2acc30b80c7006e25e206bd26b006903560648b9b007a022a069c0c9173603362c085310069025e1c7809681931b8c028c0071ced00e601c8007146a0d4450f4039800e0d641b18b3880570f6437484950056460c01c400980120142063c007178603245a580cd018d032600880070191034606787eb21f636fa066c01116960d445e140c997860d6452140678e520bdc03340c786a6290a017c06b007500a6014802f1eb102a63678dfa802b02a40308014815302b445d4015802a22c203fc0a900fe47a2062c87d0a82220a061c007039d02f635786b50075027e31b862f013d0076003801c816303d45cb81d509621cca01ac035000e) (ReplayFast.packedGroup 5 0xd45038a4114f6007e1808096800700b437a862100063aac00f402580020044012401f8002016c01740038002012401680d701aa00e45c68ab100be2e24925803900922e3401680d701aa0004558805f17124a5c0454001809200b406b80d5007200bc0018011171a00045a4801f00522b94018863b1712022c93c805480630234067817b011606cc07b805480530234317838d116e023c31b8ec11d5634fc045401f8006004401c8049171a00b406b80d516a6007c45b92f9107a4734963803701522e2200fc003002200e4014802c800300e40018011005a007c000802995ca4b1a000c003002200e400f8b5300922e34127802d01ae03541c686c5116e18dc97c8e2b107a210414383c50e8a468c214803102a20b7416c80290002492c5c485ed0a720342014c6371c5615bc244877b093a15a433585ed21b240cc17680288063004434f87e30a8e0002014c55900ad007e017808d007201240018011171a035c06a801f0052027c45b82f10b9100a601685ed24d62e2200fc03900a9000e001804900d9000e01680390006014c02740038006007c016802f01161cac0e1803101ae03545288029193d007e0018049005a035c06a8039088e152c02e801f00a6022c52d872b0386012c039401f8072007a029c05300a90176016802f171a017409f4073815e3a7202ec1030a4a01f4256828c80b7043c04540498072012402ac01306b601e2024cbb1005900e601c802d005e002c01c80df005900e603880d88063000c39581c3011a18bc24a8d8c805b004c003802d00720044993402d805a00e2017c031005e018401c4031805e012401880c4809f0d4400f40318a9200c2024c007033500c6003802f12ee0d444c7402f8026021c01780490d3a318c0098030809300bc2929143005e1cac009801102e100c60088030805b0044016402f802200bc016402b80560062021c0110083004c06e402f800e00440099326805b004c53f4029a5f218dc05740258026281a00fc0131439006e2918901003e006c3108657018d00860ea826104ee259416b8040800b2064013400381c2000c35786b5005d000e3598003000a126c045400591ce000e05e80a30506001c00186930d1e1a5c37e86af0e020b4c16d814b05b2489419080cb01f603ba001c04f1b86028c01080b500060aa405e805d009e3bdc0128f0d0bba3b7c20e824f0b9a01c493787470e921df48c48aeb09e63bb41d380050092016c6f24025849e198c17787a50e9601c49374003817a08fc127805d009e008435886fd0d5e1acc38086b500e6000c2ee8ef71e1a11e433180251cce0ed4703804300523b346f284710142))) (q (ReplayFast.packedGroup 4 0x14b401d806b0f66059c08d80f3012600141519397058e02343178495054611b408f84450c2206fa000c03301721b8c01381c501260004002c54b001100063718027000e075429680cb000216c400a84950c4200ec39d808900d600640bb816709ce02546ca84e10ba6106a000c6e3004e00cc05c80050dc600ec2968000800b1b8c1838007000a026a000c00103aa06d40d7817900ca20ac031809905aa0082000c00101ee03e200dc53f000100660ea8e3c802f01d40088066801b0034292933d18c5003600b800d0171005e04e89e5001b006400b800c80331bfc317862104e5005e00c809d003603f401582b50075003600c8017008a0f643d086ab0a3e00fc04e82c1001a0304015401b8036047200ac0110172026c05684370161002637180c3002201ba001c09100290006001800d01aa0044000802d005e004c0208a7706b601344b480090b422e5c8a6822100520f4479e40038072032401c8001170e00b401e8b6523660ccc01640018002010c000803901b5000601680d701aa00e402480010006007c5c68ab100be2e248e680a9258d007e009802d01ae0094024801101aa00e401a805f14f249ac02a40038002012406b80d5007200bc001806300622e3455888b7003e2d22018c0d701aa01240008003005e018c00880130053) (q (ReplayFast.packedGroup 3 0x9c0048119007500265e980058036007400c400380e2000a000c001001a001c0048efd00090026002854d1ddd00160098005002200242a68014800b005c2a680048033004c0024001800202fa00bc00112b500560008b70801300044c1400594ce000600380cb00021b8c00b8015280e00242a7800506ba029200ac00500021b8c00b8027002201a400a828b0a9a024a00ac007008d001600380cb00021b8c00b80590c3e001411285a2800b1b8c01380070002005c065861f0076501c36b800901ce25fc2a3805080031b8c0008007004e02e4065809b0a5a001403b80f50dd500160038001013602e4371802703aa) (ReplayFast.packedGroup 1 0x300020ccc045800b001a008a001c00300020014008801300e20334007400580c200060008005000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40473 : (runProg 6 (evenMask 217) (s40473,get4 s40473 0) p40473).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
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
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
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
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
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
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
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
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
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
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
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
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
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
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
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
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h46 h54 h64 h69 h87 h94 h96 h100 h109 h116
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u23 := (R u87 Z1129 87)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have good : Claims4 f s40473 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3801,(R Z7472 u116 116),(R u1 Z5 1)⟩,⟨Z879,Z5058,Z879,Z879⟩,⟨Z1805,(R Z5484 u109 109),Z1805,Z1805⟩,⟨(R Z2691 u36 36),Z6160,(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨Z268,Z4759,(R Z7728 u116 116),Z268⟩,⟨(R (R Z1020 u92 92) u116 116),(R Z5171 u109 109),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R u7 Z1995 7),(R Z5709 u109 109),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2927 u116 116),Z6460,(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨Z484,Z4867,Z484,Z484⟩,⟨(R u57 Z1248 57),Z5284,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2252,Z5784,Z2252,Z2252⟩,⟨(R u126 Z3204 126),(R Z6694 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z615,Z4949,Z615,Z615⟩,⟨(R Z1496 u94 94),Z5388,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2485,Z5854,Z2485,Z2485⟩,⟨Z3471,Z7187,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3837,Z7536,(R u65 Z32 65)⟩,⟨Z908,Z5082,Z908,Z908⟩,⟨(R (R u100 Z1869 100) u116 116),Z5501,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨(R u126 Z2806 126),Z6232,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z308 7),Z4781,Z7787,(R u7 Z308 7)⟩,⟨(R u87 Z1062 87),Z5190,(R u87 Z1062 87),(R u87 Z1062 87)⟩,⟨(R u57 Z2086 57),(R Z5729 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2958 121),Z6516,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z519,Z4884,Z519,Z519⟩,⟨(R (R Z1336 u92 92) u94 94),Z5304,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2280,Z5800,Z2280,Z2280⟩,⟨Z3263,(R Z6816 u116 116),Z3263,Z3263⟩⟩,⟨⟨(R u46 Z661 46),(R Z4971 u109 109),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u32 Z1614 32),Z5405,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u121 Z2541 121),Z5956,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3545,Z7243,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3884,Z7655,(R u65 Z64 65)⟩,⟨(R u87 Z948 87),(R Z5107 u109 109),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u109 109),Z5544,(R (R (R Z1921 u69 69) u103 103) u109 109),(R (R (R Z1921 u69 69) u103 103) u109 109)⟩,⟨Z2839,Z6300,Z2839,Z2839⟩⟩,⟨⟨(R u1 Z392 1),Z4802,(R Z7828 u116 116),(R u1 Z392 1)⟩,⟨Z1121,Z5215,Z1121,Z1121⟩,⟨(R Z2183 u110 110),Z5750,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u57 Z3029 57),Z6600,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u28 Z552 28),Z4901,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1386,Z5324,Z1386,Z1386⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5820 u109 109),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3326,Z6928,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z719 7),Z5014,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1706,(R Z5423 u109 109),Z1706,Z1706⟩,⟨Z2605,Z6020,Z2605,Z2605⟩,⟨Z3642,(R Z7285 u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4741,Z7702,(R Z164 u36 36)⟩,⟨Z980,Z5152,Z980,Z980⟩,⟨Z1957,Z5570,Z1957,Z1957⟩,⟨Z2885,Z6376,Z2885,Z2885⟩⟩,⟨⟨Z461,Z4825,(R Z7851 u116 116),Z461⟩,⟨Z1182,Z5261,Z1182,Z1182⟩,⟨Z2223,(R Z5767 u109 109),Z2223,Z2223⟩,⟨Z3069,(R Z6648 u116 116),Z3069,Z3069⟩⟩,⟨⟨Z576,Z4927,Z576,Z576⟩,⟨(R u28 Z1404 28),Z5372,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2427,(R Z5836 u109 109),Z2427,Z2427⟩,⟨Z3386,Z7033,Z3386,Z3386⟩⟩,⟨⟨(R u1 Z814 1),Z5038,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1753 100),Z5466,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2660 u116 116),Z6084,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3752,Z7383,Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3809,(R Z7481 u116 116),(R u1 Z11 1)⟩,⟨Z892,Z5066,Z892,Z892⟩,⟨(R u100 Z1848 100),Z5488,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6172,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z291,Z4763,(R Z7732 u116 116),Z291⟩,⟨Z1032,Z5175,Z1032,Z1032⟩,⟨Z2044,Z5713,Z2044,Z2044⟩,⟨(R u57 Z2939 57),Z6476,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z488,Z4871,Z488,Z488⟩,⟨(R u121 Z1270 121),(R Z5288 u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2261,Z5788,Z2261,Z2261⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6704 u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z624,Z4955,Z624,Z624⟩,⟨(R u32 Z1554 32),(R Z5392 u109 109),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2498,Z5859,Z2498,Z2498⟩,⟨Z3501,Z7194,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3859,Z7587,(R u1 Z36 1)⟩,⟨Z912,Z5086,Z912,Z912⟩,⟨Z1874,Z5505,Z1874,Z1874⟩,⟨(R u126 Z2813 126),Z6248,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4788,Z7791,(R u7 Z335 7)⟩,⟨Z1076,Z5194,Z1076,Z1076⟩,⟨(R u121 Z2112 121),Z5733,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2962 121),(R Z6526 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z535,Z4888,Z535,Z535⟩,⟨Z1341,Z5308,Z1341,Z1341⟩,⟨Z2284,Z5808,Z2284,Z2284⟩,⟨(R u126 Z3301 126),Z6852,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z680,Z4977,Z680,Z680⟩,⟨(R u1 Z1663 1),Z5409,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2548 121),Z5972,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3563,Z7258,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4313,Z7669,(R u65 Z68 65)⟩,⟨Z958,Z5112,Z958,Z958⟩,⟨Z1925,Z5549,Z1925,Z1925⟩,⟨Z2853,Z6324,Z2853,Z2853⟩⟩,⟨⟨(R u65 Z421 65),Z4806,(R Z7835 u116 116),(R u65 Z421 65)⟩,⟨(R Z1128 u94 94),Z5219,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2188 u110 110),Z5755,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u57 Z3033 57),Z6616,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u28 Z556 28),Z4905,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R Z1390 u92 92),(R Z5332 u109 109),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5824 u109 109),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3352,(R Z6957 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z725 7),Z5018,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1734 u36 36),Z5427,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2611,Z6032,Z2611,Z2611⟩,⟨Z3649,(R Z7292 u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4745,Z7713,(R u100 Z183 100)⟩,⟨(R u28 Z987 28),Z5159,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R Z1971 u110 110),Z5576,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6400,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z469,Z4853,Z469,Z469⟩,⟨Z1198,Z5266,Z1198,Z1198⟩,⟨Z2236,Z5771,Z2236,Z2236⟩,⟨(R Z3118 u116 116),Z6660,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z583,Z4934,Z583,Z583⟩,⟨(R u28 Z1409 28),Z5376,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u109 109),Z5841,(R (R (R Z2451 u79 79) u103 103) u109 109),(R (R (R Z2451 u79 79) u103 103) u109 109)⟩,⟨Z3413,(R Z7116 u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z843 65),Z5042,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1757,Z5471,Z1757,Z1757⟩,⟨(R Z2664 u116 116),Z6100,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3763,Z7439,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3826,Z7485,(R u1 Z15 1)⟩,⟨Z899,Z5071,Z899,Z899⟩,⟨(R u100 Z1855 100),Z5493,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2761,Z6188,Z2761,Z2761⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z4767,Z7778,(R (R Z295 u69 69) u72 72)⟩,⟨(R Z1047 u23 23),Z5181,(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z2054,(R Z5717 u109 109),Z2054,Z2054⟩,⟨(R u121 Z2950 121),(R Z6488 u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z493,Z4875,Z493,Z493⟩,⟨(R u121 Z1277 121),Z5292,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2272,(R Z5792 u109 109),Z2272,Z2272⟩,⟨Z3246,Z6749,Z3246,Z3246⟩⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),Z4959,(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,⟨Z1569,(R Z5396 u109 109),Z1569,Z1569⟩,⟨(R Z2504 u110 110),Z5865,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3519,Z7201,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3864,(R Z7621 u116 116),(R u1 Z40 1)⟩,⟨Z916,Z5093,Z916,Z916⟩,⟨Z1893,Z5533,Z1893,Z1893⟩,⟨Z2821,Z6268,Z2821,Z2821⟩⟩,⟨⟨(R u7 Z339 7),Z4792,Z7795,(R u7 Z339 7)⟩,⟨Z1088,(R Z5200 u109 109),Z1088,Z1088⟩,⟨(R u121 Z2125 121),Z5737,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6572,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z544 u67 67) u79 79),Z4892,(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨(R u28 Z1349 28),Z5316,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u100 Z2288 100),Z5812,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3317,Z6880,Z3317,Z3317⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5005,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u65 Z1692 65),Z5413,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2560,Z5988,Z2560,Z2560⟩,⟨Z3596,(R Z7263 u116 116),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z87,Z4603,(R Z7676 u116 116),Z87⟩,⟨(R u28 Z972 28),(R Z5140 u109 109),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1931,(R Z5559 u109 109),Z1931,Z1931⟩,⟨(R u87 Z2860 87),Z6340,(R u87 Z2860 87),(R u87 Z2860 87)⟩⟩,⟨⟨(R u65 Z428 65),Z4810,(R Z7842 u116 116),(R u65 Z428 65)⟩,⟨(R u87 (R u71 Z1165 71) 87),(R Z5227 u109 109),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2198,Z5759,Z2198,Z2198⟩,⟨(R u121 Z3047 121),Z6626,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z561,(R Z4913 u109 109),Z561,Z561⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5364,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2401,(R Z5828 u109 109),Z2401,Z2401⟩,⟨Z3372,(R Z6990 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u32 Z777 32),Z5026,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u100 Z1741 100),(R Z5456 u109 109),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2620,Z6048,Z2620,Z2620⟩,⟨Z3666,Z7332,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4749,Z7718,(R u7 (R u1 Z205 1) 7)⟩,⟨Z993,Z5163,Z993,Z993⟩,⟨(R Z1976 u110 110),Z5580,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2908,Z6424,Z2908,Z2908⟩⟩,⟨⟨Z476,Z4859,Z476,Z476⟩,⟨(R u87 Z1209 87),Z5270,(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2240,Z5776,Z2240,Z2240⟩,⟨(R (R Z3123 u92 92) u116 116),Z6672,(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨Z594,Z4941,Z594,Z594⟩,⟨(R u32 (R u28 Z1413 28) 32),Z5380,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨(R u46 Z2456 46),Z5845,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3425,Z7144,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z853 65),Z5047,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1779,Z5476,Z1779,Z1779⟩,⟨Z2670,Z6116,Z2670,Z2670⟩,⟨Z3780,Z7443,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R Z7499 u116 116),(R u65 Z21 65)⟩,⟨Z904,Z5078,Z904,Z904⟩,⟨(R (R u100 Z1865 100) u116 116),Z5497,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨Z2770,Z6212,Z2770,Z2770⟩⟩,⟨⟨(R u7 Z302 7),Z4775,Z7782,(R u7 Z302 7)⟩,⟨Z1054,Z5186,Z1054,Z1054⟩,⟨Z2070,(R Z5725 u109 109),Z2070,Z2070⟩,⟨(R u121 Z2954 121),Z6504,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z514,(R Z4880 u109 109),Z514,Z514⟩,⟨(R u28 Z1290 28),Z5297,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u100 Z2276 100),Z5796,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3258,Z6789,Z3258,Z3258⟩⟩,⟨⟨Z652,Z4964,Z652,Z652⟩,⟨(R u87 Z1597 87),Z5400,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨(R u57 Z2512 57),Z5869,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3527,Z7233,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3880,Z7638,(R u1 Z44 1)⟩,⟨(R Z942 u23 23),Z5097,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1903,Z5540,Z1903,Z1903⟩,⟨Z2828,Z6284,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z343 7),Z4796,Z7819,(R u7 Z343 7)⟩,⟨Z1103,Z5206,Z1103,Z1103⟩,⟨(R u46 Z2154 46),Z5743,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u57 Z3019 57),Z6588,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z548,Z4897,Z548,Z548⟩,⟨Z1379,Z5320,Z1379,Z1379⟩,⟨(R u46 Z2304 46),Z5816,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3322,Z6906,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z710 7),Z5009,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1700 65),Z5417,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6008,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3620,(R Z7276 u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4733,(R Z7687 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨Z976,Z5146,Z976,Z976⟩,⟨Z1951,(R Z5563 u109 109),Z1951,Z1951⟩,⟨(R u87 Z2869 87),Z6356,(R u87 Z2869 87),(R u87 Z2869 87)⟩⟩,⟨⟨Z452,Z4817,Z7847,Z452⟩,⟨(R u87 (R u71 Z1172 71) 87),Z5234,(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨Z2213,(R Z5763 u109 109),Z2213,Z2213⟩,⟨(R u121 Z3057 121),Z6636,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u28 Z565 28),Z4918,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u32 (R u28 Z1399 28) 32),Z5368,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2411,(R Z5832 u109 109),Z2411,Z2411⟩,⟨Z3380,(R Z7014 u116 116),Z3380,Z3380⟩⟩,⟨⟨(R (R (R Z808 u72 72) u79 79) u96 96),(R Z5033 u109 109),(R (R (R Z808 u72 72) u79 79) u96 96),(R (R (R Z808 u72 72) u79 79) u96 96)⟩,⟨(R u100 Z1749 100),Z5462,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2635,Z6068,Z2635,Z2635⟩,⟨Z3691,Z7367,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z259,Z4753,Z7724,Z259⟩,⟨Z1008,(R Z5167 u109 109),Z1008,Z1008⟩,⟨(R u7 Z1987 7),Z5584,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2920,Z6440,Z2920,Z2920⟩⟩,⟨⟨Z480,Z4863,Z480,Z480⟩,⟨(R (R Z1234 u72 72) u96 96),Z5276,(R (R Z1234 u72 72) u96 96),(R (R Z1234 u72 72) u96 96)⟩,⟨Z2245,Z5780,Z2245,Z2245⟩,⟨(R u126 Z3195 126),(R Z6684 u116 116),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z598 u92 92),Z4945,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5384,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u46 Z2465 46),Z5849,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3443,(R Z7168 u116 116),Z3443,Z3443⟩⟩,⟨⟨Z864,Z5052,Z864,Z864⟩,⟨Z1791,Z5480,Z1791,Z1791⟩,⟨Z2677,Z6136,Z2677,Z2677⟩,⟨Z3787,Z7458,Z3787,Z3787⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3803,Z7474,(R u1 Z6 1)⟩,⟨Z882,Z5062,Z882,Z882⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z5485 u109 109),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2719,(R Z6162 u116 116),Z2719,Z2719⟩⟩,⟨⟨Z269,(R Z4760 u109 109),Z7729,Z269⟩,⟨(R (R Z1021 u92 92) u116 116),Z5172,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u7 Z1996 7),Z5710,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2928,Z6464,Z2928,Z2928⟩⟩,⟨⟨Z485,(R Z4868 u109 109),Z485,Z485⟩,⟨(R u57 Z1254 57),(R Z5285 u109 109),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2254,Z5785,Z2254,Z2254⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z6696 u116 116),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨Z620,Z4950,Z620,Z620⟩,⟨(R Z1498 u94 94),Z5389,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2487,Z5855,Z2487,Z2487⟩,⟨Z3489,Z7190,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3841,(R Z7562 u116 116),(R u65 Z33 65)⟩,⟨Z909,Z5083,Z909,Z909⟩,⟨(R (R u100 Z1870 100) u116 116),Z5502,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨(R u126 Z2807 126),Z6236,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z311 7),Z4782,Z7788,(R u7 Z311 7)⟩,⟨(R u87 Z1064 87),Z5191,(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨(R u57 Z2089 57),(R Z5730 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2959 121),Z6518,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z522,Z4885,Z522,Z522⟩,⟨(R (R Z1337 u92 92) u94 94),Z5305,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2281,Z5801,Z2281,Z2281⟩,⟨(R u126 Z3291 126),Z6817,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z663,Z4972,Z663,Z663⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5406,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R u121 Z2542 121),Z5960,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3546,(R Z7246 u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3885,Z7656,(R u65 Z65 65)⟩,⟨(R u87 Z950 87),Z5108,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R (R Z1922 u69 69) u109 109),Z5545,(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,⟨(R Z2848 u23 23),Z6304,(R Z2848 u23 23),(R Z2848 u23 23)⟩⟩,⟨⟨(R u1 Z398 1),Z4803,Z7829,(R u1 Z398 1)⟩,⟨(R Z1124 u94 94),Z5216,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2185 u110 110),Z5752,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u57 Z3030 57),Z6604,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z553,Z4902,Z553,Z553⟩,⟨Z1387,Z5325,Z1387,Z1387⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5821 u109 109),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3328,Z6942,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z720 7),Z5015,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1712,Z5424,Z1712,Z1712⟩,⟨(R Z2607 u116 116),(R Z6022 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3644,Z7286,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4742,(R Z7703 u116 116),(R Z166 u36 36)⟩,⟨(R u28 Z981 28),Z5153,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1960,Z5571,Z1960,Z1960⟩,⟨Z2888,Z6380,Z2888,Z2888⟩⟩,⟨⟨Z464,Z4849,(R Z7852 u116 116),Z464⟩,⟨(R u32 Z1193 32),Z5262,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2224,Z5768,Z2224,Z2224⟩,⟨Z3071,Z6652,Z3071,Z3071⟩⟩,⟨⟨Z577,(R Z4929 u109 109),Z577,Z577⟩,⟨(R u32 (R u28 Z1405 28) 32),Z5373,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2433,(R Z5837 u109 109),Z2433,Z2433⟩,⟨Z3388,(R Z7036 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u1 Z817 1),Z5039,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1754 100),Z5467,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R Z2661 u116 116),Z6092,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3754,Z7388,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3821,Z7482,(R u1 Z12 1)⟩,⟨Z894,Z5067,Z894,Z894⟩,⟨(R u100 Z1849 100),Z5490,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6176,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z292,Z4764,Z7773,Z292⟩,⟨Z1041,Z5176,Z1041,Z1041⟩,⟨(R Z2051 u36 36),Z5714,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u57 Z2941 57),Z6480,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z490,Z4872,Z490,Z490⟩,⟨(R u121 Z1271 121),(R Z5289 u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2269,(R Z5789 u109 109),Z2269,Z2269⟩,⟨(R (R Z3233 u61 61) u64 64),Z6708,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z625,Z4956,Z625,Z625⟩,⟨(R u32 Z1557 32),(R Z5393 u109 109),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R Z2501 u110 110),Z5860,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3503,Z7195,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3860,Z7601,(R u1 Z37 1)⟩,⟨Z913,Z5087,Z913,Z913⟩,⟨Z1879,Z5506,Z1879,Z1879⟩,⟨(R u126 Z2815 126),Z6252,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4789,(R Z7792 u116 116),(R u7 Z336 7)⟩,⟨Z1077,Z5197,Z1077,Z1077⟩,⟨(R u121 Z2117 121),Z5734,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2963 121),(R Z6528 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z540 u67 67) u79 79),Z4889,(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨(R u28 Z1343 28),Z5309,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u100 Z2285 100),Z5809,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u126 Z3302 126),Z6853,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z683,Z4978,Z683,Z683⟩,⟨(R u1 Z1666 1),Z5410,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2550 121),Z5976,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3589,Z7260,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4377,(R Z7671 u116 116),(R u65 Z69 65)⟩,⟨(R u87 Z961 87),Z5113,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u46 Z1926 46),Z5550,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u87 Z2855 87),Z6328,(R u87 Z2855 87),(R u87 Z2855 87)⟩⟩,⟨⟨(R u65 Z422 65),Z4807,Z7836,(R u65 Z422 65)⟩,⟨(R u87 (R u71 Z1158 71) 87),Z5220,(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2189,Z5756,Z2189,Z2189⟩,⟨(R u57 Z3034 57),Z6620,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z557,Z4906,Z557,Z557⟩,⟨(R Z1391 u92 92),Z5333,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z5825 u109 109),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3353,(R Z6980 u116 116),Z3353,Z3353⟩⟩,⟨⟨Z758,Z5019,Z758,Z758⟩,⟨(R Z1735 u36 36),Z5429,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2612 u116 116),Z6036,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3651,Z7298,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4746,Z7714,(R u100 Z187 100)⟩,⟨(R u28 Z988 28),Z5160,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R Z1972 u110 110),Z5577,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6404,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z470,Z4854,Z470,Z470⟩,⟨(R u32 Z1200 32),Z5267,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2237,Z5772,Z2237,Z2237⟩,⟨(R (R Z3119 u92 92) u116 116),Z6664,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨Z587,Z4935,Z587,Z587⟩,⟨(R u28 Z1410 28),Z5377,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R (R Z2452 u79 79) u103 103),Z5842,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3415,Z7123,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z845 65),Z5044,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1758,Z5472,Z1758,Z1758⟩,⟨Z2665,Z6104,Z2665,Z2665⟩,⟨Z3775,Z7440,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3827,Z7487,(R u1 Z16 1)⟩,⟨Z901,Z5072,Z901,Z901⟩,⟨(R u100 Z1857 100),Z5494,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2764,Z6192,Z2764,Z2764⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z4768,Z7779,(R (R Z296 u69 69) u72 72)⟩,⟨(R Z1049 u23 23),Z5183,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R Z2055 u36 36),Z5720,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u121 Z2951 121),Z6492,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z496,(R Z4876 u109 109),Z496,Z496⟩,⟨(R u121 Z1279 121),Z5294,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u100 Z2273 100),(R Z5793 u109 109),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3254,Z6755,Z3254,Z3254⟩⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u109 109),Z4960,(R (R (R Z649 u69 69) u79 79) u109 109),(R (R (R Z649 u69 69) u79 79) u109 109)⟩,⟨(R u87 Z1590 87),Z5397,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R Z2506 u110 110),Z5866,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3521,Z7223,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3866,Z7626,(R u1 Z41 1)⟩,⟨Z917,(R Z5094 u109 109),Z917,Z917⟩,⟨Z1894,(R Z5534 u109 109),Z1894,Z1894⟩,⟨Z2825,Z6272,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z340 7),Z4793,(R Z7796 u116 116),(R u7 Z340 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5201,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z2131 u109 109),Z5738,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6576,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z4894,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1352,Z5317,Z1352,Z1352⟩,⟨Z2291,Z5813,Z2291,Z2291⟩,⟨Z3318,(R Z6883 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5006,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u65 Z1694 65),Z5414,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2576,Z5996,Z2576,Z2576⟩,⟨Z3613,Z7264,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4699,(R Z7683 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨Z973,Z5141,Z973,Z973⟩,⟨(R u46 Z1935 46),(R Z5560 u109 109),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2862,(R Z6344 u116 116),Z2862,Z2862⟩⟩,⟨⟨(R u65 Z431 65),Z4811,(R Z7844 u116 116),(R u65 Z431 65)⟩,⟨(R u87 (R u71 Z1167 71) 87),Z5229,(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z2207,Z5760,Z2207,Z2207⟩,⟨(R u121 Z3048 121),Z6628,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u28 Z562 28),Z4914,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u28 Z1396 28),(R Z5365 u109 109),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2402,(R Z5829 u109 109),Z2402,Z2402⟩,⟨Z3373,Z7006,Z3373,Z3373⟩⟩,⟨⟨Z780,(R Z5029 u109 109),Z780,Z780⟩,⟨Z1743,Z5457,Z1743,Z1743⟩,⟨Z2623,Z6052,Z2623,Z2623⟩,⟨Z3670,(R Z7341 u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4750,Z7719,(R u7 (R u1 Z206 1) 7)⟩,⟨Z997,Z5164,Z997,Z997⟩,⟨(R u7 Z1981 7),Z5581,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2912,Z6428,Z2912,Z2912⟩⟩,⟨⟨Z477,(R Z4860 u109 109),Z477,Z477⟩,⟨(R u87 Z1212 87),Z5271,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2241,Z5777,Z2241,Z2241⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6676,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R Z595 u92 92),Z4942,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u28 Z1414 28),Z5381,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2459,Z5846,Z2459,Z2459⟩,⟨Z3427,(R Z7156 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z854 65),Z5048,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1787 u36 36),Z5477,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2671,Z6120,Z2671,Z2671⟩,⟨Z3783,Z7454,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3832,(R Z7510 u116 116),(R u65 Z22 65)⟩,⟨Z905,Z5079,Z905,Z905⟩,⟨(R u100 Z1866 100),Z5498,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2771,Z6216,Z2771,Z2771⟩⟩,⟨⟨(R u7 Z303 7),(R Z4776 u109 109),Z7783,(R u7 Z303 7)⟩,⟨Z1056,Z5187,Z1056,Z1056⟩,⟨(R u100 Z2073 100),(R Z5726 u109 109),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u121 Z2955 121),Z6508,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z515,(R Z4881 u109 109),Z515,Z515⟩,⟨(R u28 Z1302 28),Z5300,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u100 Z2277 100),Z5797,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3259,Z6806,Z3259,Z3259⟩⟩,⟨⟨Z653,Z4965,Z653,Z653⟩,⟨(R (R Z1602 u79 79) u96 96),Z5401,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u57 Z2518 57),Z5870,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3528,(R Z7236 u116 116),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3881,Z7639,(R u1 Z45 1)⟩,⟨(R Z943 u23 23),Z5098,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R (R Z1918 u103 103) u109 109),Z5541,(R (R Z1918 u103 103) u109 109),(R (R Z1918 u103 103) u109 109)⟩,⟨Z2830,(R Z6288 u116 116),Z2830,Z2830⟩⟩,⟨⟨(R u7 Z344 7),Z4797,(R Z7821 u116 116),(R u7 Z344 7)⟩,⟨Z1105,Z5207,Z1105,Z1105⟩,⟨Z2166,Z5744,Z2166,Z2166⟩,⟨(R u57 Z3020 57),Z6592,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u28 Z549 28),Z4898,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1381,Z5321,Z1381,Z1381⟩,⟨Z2310,(R Z5817 u109 109),Z2310,Z2310⟩,⟨Z3323,Z6916,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z713 7),Z5010,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1701 65),Z5420,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6010,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3632,Z7278,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z141,Z4734,Z7698,Z141⟩,⟨Z977,(R Z5149 u109 109),Z977,Z977⟩,⟨Z1953,(R Z5564 u109 109),Z1953,Z1953⟩,⟨(R Z2872 u103 103),Z6360,(R Z2872 u103 103),(R Z2872 u103 103)⟩⟩,⟨⟨Z453,(R Z4818 u109 109),(R Z7848 u116 116),Z453⟩,⟨(R u87 (R u71 Z1174 71) 87),Z5258,(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z2217,(R Z5764 u109 109),Z2217,Z2217⟩,⟨(R u121 Z3058 121),Z6640,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u28 Z566 28),Z4919,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u32 (R u28 Z1400 28) 32),Z5369,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z2413,(R Z5833 u109 109),Z2413,Z2413⟩,⟨Z3382,(R Z7020 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R (R (R Z809 u72 72) u79 79) u96 96),(R Z5034 u109 109),(R (R (R Z809 u72 72) u79 79) u96 96),(R (R (R Z809 u72 72) u79 79) u96 96)⟩,⟨(R u100 Z1750 100),Z5463,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2655,Z6076,Z2655,Z2655⟩,⟨Z3696,(R Z7368 u116 116),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z262,Z4754,(R Z7725 u116 116),Z262⟩,⟨(R Z1017 u92 92),(R Z5168 u109 109),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u7 Z1990 7),Z5585,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2924,(R Z6444 u116 116),Z2924,Z2924⟩⟩,⟨⟨Z481,Z4864,Z481,Z481⟩,⟨Z1235,(R Z5277 u109 109),Z1235,Z1235⟩,⟨Z2246,Z5781,Z2246,Z2246⟩,⟨(R u126 Z3197 126),Z6686,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z599,Z4946,Z599,Z599⟩,⟨(R (R Z1471 u30 30) u61 61),Z5385,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u46 Z2469 46),Z5850,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3445,(R Z7172 u116 116),Z3445,Z3445⟩⟩,⟨⟨Z868,Z5054,Z868,Z868⟩,⟨(R u100 Z1793 100),(R Z5481 u109 109),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2679,Z6144,Z2679,Z2679⟩,⟨Z3789,(R Z7459 u116 116),Z3789,Z3789⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3805,Z7475,(R u1 Z7 1)⟩,⟨Z887,Z5063,Z887,Z887⟩,⟨(R u100 Z1845 100),(R Z5486 u109 109),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2735,(R Z6164 u116 116),Z2735,Z2735⟩⟩,⟨⟨Z270,Z4761,(R Z7730 u116 116),Z270⟩,⟨(R (R Z1022 u92 92) u116 116),Z5173,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R u7 Z1997 7),Z5711,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2929 u116 116),Z6468,(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨Z486,Z4869,Z486,Z486⟩,⟨(R u121 Z1265 121),(R Z5286 u109 109),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2255,Z5786,Z2255,Z2255⟩,⟨Z3211,Z6698,Z3211,Z3211⟩⟩,⟨⟨Z621,Z4951,Z621,Z621⟩,⟨Z1499,(R Z5390 u109 109),Z1499,Z1499⟩,⟨Z2488,Z5856,Z2488,Z2488⟩,⟨Z3498,Z7191,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3854,(R Z7576 u116 116),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z910,Z5084,Z910,Z910⟩,⟨Z1871,Z5503,Z1871,Z1871⟩,⟨(R u126 Z2809 126),Z6240,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z315 7),Z4783,(R Z7789 u116 116),(R u7 Z315 7)⟩,⟨Z1067,Z5192,Z1067,Z1067⟩,⟨(R u57 Z2093 57),(R Z5731 u109 109),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2960 121),Z6520,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z523,Z4886,Z523,Z523⟩,⟨(R Z1339 u94 94),Z5306,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u100 Z2282 100),Z5802,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u126 Z3292 126),(R Z6827 u116 116),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨(R u46 Z667 46),Z4975,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5407,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u121 Z2544 121),Z5964,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3547,Z7247,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3886,Z7657,(R u65 Z66 65)⟩,⟨Z952,Z5110,Z952,Z952⟩,⟨(R (R (R Z1923 u69 69) u103 103) u109 109),Z5546,(R (R (R Z1923 u69 69) u103 103) u109 109),(R (R (R Z1923 u69 69) u103 103) u109 109)⟩,⟨(R Z2850 u23 23),Z6308,(R Z2850 u23 23),(R Z2850 u23 23)⟩⟩,⟨⟨(R u65 Z415 65),Z4804,(R Z7832 u116 116),(R u65 Z415 65)⟩,⟨(R Z1126 u94 94),Z5217,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2186,(R Z5753 u109 109),Z2186,Z2186⟩,⟨(R u57 Z3031 57),Z6612,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u28 Z554 28),Z4903,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R Z1388 u92 92),Z5326,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z5822 u109 109),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3335,(R Z6944 u116 116),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z722 7),Z5016,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1720,Z5425,Z1720,Z1720⟩,⟨(R Z2608 u116 116),(R Z6024 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3645,(R Z7288 u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z181,(R Z4743 u109 109),Z7704,Z181⟩,⟨Z982,Z5154,Z982,Z982⟩,⟨Z1962,Z5573,Z1962,Z1962⟩,⟨Z2897,Z6382,Z2897,Z2897⟩⟩,⟨⟨Z465,(R Z4851 u109 109),Z465,Z465⟩,⟨Z1195,Z5263,Z1195,Z1195⟩,⟨Z2226,Z5769,Z2226,Z2226⟩,⟨(R u28 Z3091 28),Z6654,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z579,Z4931,Z579,Z579⟩,⟨(R u32 (R u28 Z1406 28) 32),(R Z5374 u109 109),(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u109 109),Z5838,(R (R (R Z2449 u79 79) u103 103) u109 109),(R (R (R Z2449 u79 79) u103 103) u109 109)⟩,⟨Z3390,Z7064,Z3390,Z3390⟩⟩,⟨⟨(R u1 Z823 1),Z5040,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1755,Z5469,Z1755,Z1755⟩,⟨(R Z2662 u116 116),(R Z6094 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3756,(R Z7393 u116 116),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3823,Z7483,(R u1 Z13 1)⟩,⟨Z895,Z5069,Z895,Z895⟩,⟨(R u100 Z1851 100),Z5491,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6180,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z293,Z4765,Z7775,Z293⟩,⟨(R Z1044 u23 23),Z5178,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R Z2052 u36 36),Z5715,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6484,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z491,Z4873,Z491,Z491⟩,⟨(R u121 Z1274 121),(R Z5290 u109 109),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u100 Z2270 100),(R Z5790 u109 109),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6710 u116 116),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z631,Z4957,Z631,Z631⟩,⟨(R u32 Z1560 32),(R Z5394 u109 109),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R Z2502 u110 110),Z5863,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3505,Z7198,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3861,Z7602,(R u1 Z38 1)⟩,⟨Z914,Z5091,Z914,Z914⟩,⟨Z1885,Z5507,Z1885,Z1885⟩,⟨(R u126 Z2816 126),Z6260,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4790,Z7793,(R u7 Z337 7)⟩,⟨Z1079,Z5198,Z1079,Z1079⟩,⟨(R u121 Z2119 121),Z5735,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2964 121),Z6530,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R (R Z541 u67 67) u79 79),Z4890,(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨(R u28 Z1346 28),Z5310,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u100 Z2286 100),Z5810,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R u126 Z3304 126),Z6855,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z689,Z5002,Z689,Z689⟩,⟨(R u1 Z1672 1),Z5411,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2551 121),Z5980,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3591,Z7261,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4389 u109 109),Z7673,(R u65 Z70 65)⟩,⟨(R Z967 u67 67),Z5114,(R Z967 u67 67),(R Z967 u67 67)⟩,⟨Z1928,Z5556,Z1928,Z1928⟩,⟨Z2856,Z6332,Z2856,Z2856⟩⟩,⟨⟨(R u65 Z424 65),Z4808,Z7837,(R u65 Z424 65)⟩,⟨(R u87 (R u71 Z1161 71) 87),Z5221,(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z2194,Z5757,Z2194,Z2194⟩,⟨(R u121 Z3045 121),(R Z6622 u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u28 Z558 28),Z4910,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R Z1392 u92 92),Z5336,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z5826 u109 109),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3357,Z6983,Z3357,Z3357⟩⟩,⟨⟨(R u32 Z770 32),Z5020,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u100 Z1739 100),Z5430,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2613,Z6040,Z2613,Z2613⟩,⟨Z3663,Z7303,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u72 72),Z4747,(R Z7716 u116 116),(R (R Z188 u67 67) u72 72)⟩,⟨Z989,Z5161,Z989,Z989⟩,⟨(R Z1974 u110 110),Z5578,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R Z2904 u54 54) u64 64),Z6408,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z472,Z4856,Z472,Z472⟩,⟨(R u32 Z1202 32),Z5268,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2238,Z5773,Z2238,Z2238⟩,⟨(R Z3120 u92 92),(R Z6666 u116 116),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z590,Z4936,Z590,Z590⟩,⟨(R u32 (R u28 Z1411 28) 32),Z5378,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨(R (R (R Z2453 u79 79) u103 103) u109 109),Z5843,(R (R (R Z2453 u79 79) u103 103) u109 109),(R (R (R Z2453 u79 79) u103 103) u109 109)⟩,⟨Z3422,(R Z7126 u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z847 65),Z5045,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1763,(R Z5473 u109 109),Z1763,Z1763⟩,⟨Z2667,Z6108,Z2667,Z2667⟩,⟨Z3776,Z7441,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3828,(R Z7488 u116 116),(R u1 Z17 1)⟩,⟨Z902,Z5073,Z902,Z902⟩,⟨(R u100 Z1859 100),Z5495,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2766,Z6200,Z2766,Z2766⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z4773,(R Z7780 u116 116),(R (R Z297 u69 69) u72 72)⟩,⟨(R u87 Z1051 87),Z5184,(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R u100 Z2067 100),Z5723,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u121 Z2952 121),Z6500,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z499,(R Z4877 u109 109),Z499,Z499⟩,⟨(R u121 Z1280 121),Z5295,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2274,(R Z5794 u109 109),Z2274,Z2274⟩,⟨Z3256,Z6760,Z3256,Z3256⟩⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z4962,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨Z1592,Z5398,Z1592,Z1592⟩,⟨Z2507,Z5867,Z2507,Z2507⟩,⟨Z3522,Z7224,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3868,(R Z7628 u116 116),(R u1 Z42 1)⟩,⟨(R Z938 u23 23),Z5095,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1895,Z5537,Z1895,Z1895⟩,⟨Z2826,Z6276,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z341 7),Z4794,Z7814,(R u7 Z341 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5202,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u46 Z2147 46),Z5740,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6580,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z546,Z4895,Z546,Z546⟩,⟨Z1358,Z5318,Z1358,Z1358⟩,⟨(R u46 Z2297 46),Z5814,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3319,Z6897,Z3319,Z3319⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5007,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u65 Z1695 65),Z5415,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2581 u54 54) u58 58),Z5998,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3616,Z7273,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4707,Z7684,(R u7 (R u1 Z99 1) 7)⟩,⟨Z974,Z5142,Z974,Z974⟩,⟨Z1937,(R Z5561 u109 109),Z1937,Z1937⟩,⟨(R u87 Z2864 87),Z6348,(R u87 Z2864 87),(R u87 Z2864 87)⟩⟩,⟨⟨Z436,Z4812,Z7845,Z436⟩,⟨(R u87 (R u71 Z1169 71) 87),Z5231,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨Z2210,(R Z5761 u109 109),Z2210,Z2210⟩,⟨(R u121 Z3055 121),Z6632,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u28 Z563 28),Z4915,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u28 Z1397 28),Z5366,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2404,(R Z5830 u109 109),Z2404,Z2404⟩,⟨Z3375,(R Z7007 u116 116),Z3375,Z3375⟩⟩,⟨⟨Z797,(R Z5030 u109 109),Z797,Z797⟩,⟨Z1744,Z5458,Z1744,Z1744⟩,⟨Z2632,Z6056,Z2632,Z2632⟩,⟨Z3689,Z7348,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4751,(R Z7721 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z999,(R Z5165 u109 109),Z999,Z999⟩,⟨(R u7 Z1984 7),Z5582,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2913,Z6432,Z2913,Z2913⟩⟩,⟨⟨Z478,Z4861,Z478,Z478⟩,⟨(R u87 Z1215 87),Z5274,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2242,Z5778,Z2242,Z2242⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6680,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R Z596 u92 92),Z4943,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1461,(R Z5382 u109 109),Z1461,Z1461⟩,⟨Z2461,Z5847,Z2461,Z2461⟩,⟨Z3428,(R Z7165 u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z856 65),Z5049,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1788 u36 36),Z5478,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2673,Z6124,Z2673,Z2673⟩,⟨Z3784,Z7456,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3833,Z7513,(R u65 Z23 65)⟩,⟨Z906,(R Z5080 u109 109),Z906,Z906⟩,⟨(R (R u100 Z1867 100) u116 116),Z5499,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R u126 Z2800 126),Z6220,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4777,(R Z7785 u116 116),(R u7 Z304 7)⟩,⟨Z1058,Z5188,Z1058,Z1058⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z5727 u109 109),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u121 Z2956 121),Z6512,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z517,(R Z4882 u109 109),Z517,Z517⟩,⟨(R (R Z1313 u30 30) u58 58),Z5301,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2278,Z5798,Z2278,Z2278⟩,⟨Z3260,Z6807,Z3260,Z3260⟩⟩,⟨⟨Z654,Z4968,Z654,Z654⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5402,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R u121 Z2535 121),Z5871,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3530,Z7239,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3882,(R Z7641 u116 116),(R u65 Z62 65)⟩,⟨Z945,Z5099,Z945,Z945⟩,⟨(R (R (R Z1919 u69 69) u103 103) u109 109),Z5542,(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R (R Z1919 u69 69) u103 103) u109 109)⟩,⟨Z2836,Z6292,Z2836,Z2836⟩⟩,⟨⟨Z387,Z4798,(R Z7825 u116 116),Z387⟩,⟨Z1108,Z5211,Z1108,Z1108⟩,⟨Z2171,Z5745,Z2171,Z2171⟩,⟨(R u57 Z3021 57),(R Z6596 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z550,Z4899,Z550,Z550⟩,⟨Z1384,Z5322,Z1384,Z1384⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5818 u109 109),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3324,Z6920,Z3324,Z3324⟩⟩,⟨⟨(R u7 Z714 7),Z5011,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1703 65),Z5421,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2593,Z6012,Z2593,Z2593⟩,⟨Z3633,Z7279,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z162,Z4735,Z7700,Z162⟩,⟨(R u28 Z978 28),Z5150,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1954,(R Z5565 u109 109),Z1954,Z1954⟩,⟨Z2878,Z6368,Z2878,Z2878⟩⟩,⟨⟨Z456,Z4819,(R Z7849 u116 116),Z456⟩,⟨(R u87 (R u71 Z1175 71) 87),Z5259,(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨Z2220,(R Z5765 u109 109),Z2220,Z2220⟩,⟨(R u121 Z3059 121),Z6644,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z573,Z4921,Z573,Z573⟩,⟨(R u32 (R u28 Z1401 28) 32),Z5370,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨Z2423,(R Z5834 u109 109),Z2423,Z2423⟩,⟨Z3384,Z7022,Z3384,Z3384⟩⟩,⟨⟨(R (R Z810 u72 72) u96 96),(R Z5035 u109 109),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨(R u100 Z1751 100),Z5464,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2658,Z6080,Z2658,Z2658⟩,⟨Z3716,Z7369,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z265,Z4757,Z7726,Z265⟩,⟨(R (R Z1018 u92 92) u116 116),(R Z5169 u109 109),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R u7 Z1992 7),Z5586,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2925 u116 116),Z6448,(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨Z482,Z4865,Z482,Z482⟩,⟨(R u57 Z1239 57),Z5278,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2248,Z5782,Z2248,Z2248⟩,⟨(R u126 Z3200 126),Z6688,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z606,Z4947,Z606,Z606⟩,⟨(R (R Z1472 u30 30) u61 61),Z5386,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2472,Z5851,Z2472,Z2472⟩,⟨Z3446,Z7173,Z3446,Z3446⟩⟩,⟨⟨Z875,Z5056,Z875,Z875⟩,⟨(R u100 Z1794 100),(R Z5482 u109 109),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2681,Z6148,Z2681,Z2681⟩,⟨Z3793,Z7460,Z3793,Z3793⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3806,Z7479,(R u1 Z10 1)⟩,⟨Z891,(R Z5065 u109 109),Z891,Z891⟩,⟨(R u100 Z1846 100),(R Z5487 u109 109),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6168,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z290,Z4762,Z7731,Z290⟩,⟨Z1023,Z5174,Z1023,Z1023⟩,⟨Z2030,Z5712,Z2030,Z2030⟩,⟨(R Z2930 u116 116),Z6472,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨Z487,Z4870,Z487,Z487⟩,⟨(R u121 Z1268 121),(R Z5287 u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2258,Z5787,Z2258,Z2258⟩,⟨Z3231,Z6700,Z3231,Z3231⟩⟩,⟨⟨Z623,Z4952,Z623,Z623⟩,⟨Z1553,(R Z5391 u109 109),Z1553,Z1553⟩,⟨Z2489,Z5858,Z2489,Z2489⟩,⟨Z3500,Z7193,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z35,Z3858,(R Z7586 u116 116),Z35⟩,⟨Z911,Z5085,Z911,Z911⟩,⟨Z1873,Z5504,Z1873,Z1873⟩,⟨(R u126 Z2812 126),Z6244,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),Z4784,Z7790,(R (R u7 Z317 7) u23 23)⟩,⟨(R Z1074 u69 69),Z5193,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u57 Z2095 57),Z5732,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2961 121),Z6524,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z529,Z4887,Z529,Z529⟩,⟨(R (R Z1340 u92 92) u94 94),Z5307,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u100 Z2283 100),Z5806,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R u126 Z3293 126),(R Z6837 u116 116),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z679,Z4976,Z679,Z679⟩,⟨Z1659,Z5408,Z1659,Z1659⟩,⟨(R u121 Z2547 121),Z5968,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3550,Z7257,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4221 u109 109),Z7659,(R u65 Z67 65)⟩,⟨(R u87 Z954 87),Z5111,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨Z1924,Z5548,Z1924,Z1924⟩,⟨Z2852,Z6316,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z418 65),(R Z4805 u109 109),Z7833,(R u65 Z418 65)⟩,⟨(R Z1127 u94 94),Z5218,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2187 u110 110),Z5754,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u57 Z3032 57),Z6614,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z555,Z4904,Z555,Z555⟩,⟨(R Z1389 u92 92),Z5330,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5823 u109 109),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3351,Z6950,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z723 7),Z5017,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1729,Z5426,Z1729,Z1729⟩,⟨(R Z2610 u116 116),Z6028,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3647,Z7289,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4744,Z7708,(R u100 Z182 100)⟩,⟨(R u28 Z985 28),Z5155,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1963,Z5575,Z1963,Z1963⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z6394 u116 116),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z467,Z4852,Z467,Z467⟩,⟨(R u32 Z1197 32),Z5265,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2233,Z5770,Z2233,Z2233⟩,⟨(R (R Z3092 u58 58) u64 64),Z6656,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z581,Z4932,Z581,Z581⟩,⟨(R u32 (R u28 Z1407 28) 32),Z5375,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨(R (R Z2450 u79 79) u109 109),Z5840,(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨Z3412,Z7078,Z3412,Z3412⟩⟩,⟨⟨(R u65 Z840 65),Z5041,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1756,Z5470,Z1756,Z1756⟩,⟨(R Z2663 u116 116),(R Z6096 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3762,Z7435,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3824,(R Z7484 u116 116),(R u1 Z14 1)⟩,⟨Z897,Z5070,Z897,Z897⟩,⟨(R u100 Z1853 100),Z5492,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2752,Z6184,Z2752,Z2752⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z4766,Z7777,(R (R Z294 u69 69) u72 72)⟩,⟨(R Z1046 u23 23),Z5180,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R Z2053 u36 36),Z5716,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u121 Z2949 121),(R Z6486 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z492,Z4874,Z492,Z492⟩,⟨(R u121 Z1276 121),(R Z5291 u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2271,(R Z5791 u109 109),Z2271,Z2271⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6712 u116 116),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z4958 u109 109),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1566,(R Z5395 u109 109),Z1566,Z1566⟩,⟨(R Z2503 u110 110),Z5864,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3509,(R Z7200 u116 116),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3862,Z7604,(R u1 Z39 1)⟩,⟨Z915,Z5092,Z915,Z915⟩,⟨Z1888,Z5508,Z1888,Z1888⟩,⟨(R u126 Z2818 126),Z6264,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4791 u109 109),(R Z7794 u116 116),(R u7 Z338 7)⟩,⟨Z1082,Z5199,Z1082,Z1082⟩,⟨(R u121 Z2123 121),Z5736,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6532,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z543 u67 67),Z4891,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u28 Z1347 28),Z5312,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2287,Z5811,Z2287,Z2287⟩,⟨(R Z3315 u96 96),(R Z6872 u116 116),(R Z3315 u96 96),(R Z3315 u96 96)⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5004 u109 109),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u65 Z1689 65),Z5412,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2556,Z5984,Z2556,Z2556⟩,⟨Z3594,Z7262,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4405,Z7674,(R u65 Z71 65)⟩,⟨Z970,Z5138,Z970,Z970⟩,⟨(R u46 Z1929 46),Z5558,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u87 Z2858 87),Z6336,(R u87 Z2858 87),(R u87 Z2858 87)⟩⟩,⟨⟨(R u65 Z427 65),Z4809,Z7839,(R u65 Z427 65)⟩,⟨(R u87 (R u71 Z1163 71) 87),Z5224,(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z2196,Z5758,Z2196,Z2196⟩,⟨(R u121 Z3046 121),(R Z6624 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u28 Z560 28),Z4911,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1393,Z5363,Z1393,Z1393⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5827 u109 109),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3359,Z6987,Z3359,Z3359⟩⟩,⟨⟨(R u32 Z774 32),Z5025,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u100 Z1740 100),Z5454,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2619,Z6044,Z2619,Z2619⟩,⟨Z3665,(R Z7305 u116 116),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4748,Z7717,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z990 28),Z5162,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R Z1975 u110 110),Z5579,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2907,Z6416,Z2907,Z2907⟩⟩,⟨⟨Z473,Z4857,Z473,Z473⟩,⟨(R Z1205 u23 23),(R Z5269 u109 109),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2239,Z5774,Z2239,Z2239⟩,⟨(R (R Z3121 u92 92) u116 116),(R Z6668 u116 116),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R Z593 u92 92),Z4937,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u32 (R u28 Z1412 28) 32),Z5379,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨Z2454,Z5844,Z2454,Z2454⟩,⟨Z3424,(R Z7143 u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z851 65),Z5046,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,Z5474,Z1765,Z1765⟩,⟨Z2668,Z6112,Z2668,Z2668⟩,⟨Z3778,(R Z7442 u116 116),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3829,Z7490,(R u1 Z18 1)⟩,⟨Z903,Z5077,Z903,Z903⟩,⟨(R u100 Z1862 100),Z5496,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2767,Z6208,Z2767,Z2767⟩⟩,⟨⟨(R Z298 u69 69),Z4774,Z7781,(R Z298 u69 69)⟩,⟨(R u87 Z1053 87),Z5185,(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨(R u100 Z2068 100),Z5724,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u121 Z2953 121),Z6502,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z503,(R Z4879 u109 109),Z503,Z503⟩,⟨Z1288,Z5296,Z1288,Z1288⟩,⟨Z2275,(R Z5795 u109 109),Z2275,Z2275⟩,⟨Z3257,Z6784,Z3257,Z3257⟩⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u109 109),Z4963,(R (R (R Z651 u69 69) u79 79) u109 109),(R (R (R Z651 u69 69) u79 79) u109 109)⟩,⟨(R u87 Z1594 87),Z5399,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R u57 Z2509 57),Z5868,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3525,Z7229,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3875,(R Z7632 u116 116),(R u1 Z43 1)⟩,⟨(R Z940 u23 23),Z5096,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1897,Z5538,Z1897,Z1897⟩,⟨Z2827,Z6280,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z342 7),Z4795,(R Z7817 u116 116),(R u7 Z342 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5204,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2151,Z5741,Z2151,Z2151⟩,⟨Z3018,Z6584,Z3018,Z3018⟩⟩,⟨⟨Z547,Z4896,Z547,Z547⟩,⟨Z1359,(R Z5319 u109 109),Z1359,Z1359⟩,⟨(R u46 Z2299 46),Z5815,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3320,Z6902,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z707 7),Z5008,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1698 65),Z5416,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6004,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3619,Z7274,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4709,Z7686,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 Z975 28),Z5143,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u46 Z1942 46),(R Z5562 u109 109),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u87 Z2866 87),Z6352,(R u87 Z2866 87),(R u87 Z2866 87)⟩⟩,⟨⟨Z440,Z4816,(R Z7846 u116 116),Z440⟩,⟨(R u87 (R u71 Z1171 71) 87),Z5233,(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2212,(R Z5762 u109 109),Z2212,Z2212⟩,⟨(R u121 Z3056 121),Z6634,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z564,Z4916,Z564,Z564⟩,⟨(R u28 Z1398 28),Z5367,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2407,(R Z5831 u109 109),Z2407,Z2407⟩,⟨Z3378,Z7008,Z3378,Z3378⟩⟩,⟨⟨(R (R (R Z805 u72 72) u79 79) u96 96),(R Z5032 u109 109),(R (R (R Z805 u72 72) u79 79) u96 96),(R (R (R Z805 u72 72) u79 79) u96 96)⟩,⟨Z1746,Z5460,Z1746,Z1746⟩,⟨Z2634,Z6060,Z2634,Z2634⟩,⟨Z3690,(R Z7351 u116 116),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z247,Z4752,Z7723,Z247⟩,⟨Z1002,(R Z5166 u109 109),Z1002,Z1002⟩,⟨(R u7 Z1986 7),Z5583,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2914,Z6436,Z2914,Z2914⟩⟩,⟨⟨Z479,Z4862,Z479,Z479⟩,⟨Z1221,Z5275,Z1221,Z1221⟩,⟨Z2243,Z5779,Z2243,Z2243⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6682 u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z597 u92 92),(R Z4944 u109 109),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5383,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2463,Z5848,Z2463,Z2463⟩,⟨Z3430,Z7166,Z3430,Z3430⟩⟩,⟨⟨Z859,Z5051,Z859,Z859⟩,⟨(R Z1790 u36 36),Z5479,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2675,Z6128,Z2675,Z2675⟩,⟨Z3786,Z7457,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3835,(R Z7520 u116 116),(R u65 Z31 65)⟩,⟨Z907,Z5081,Z907,Z907⟩,⟨(R (R u100 Z1868 100) u116 116),Z5500,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R u126 Z2803 126),Z6224,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4778,Z7786,(R u7 Z306 7)⟩,⟨(R u87 Z1060 87),Z5189,(R u87 Z1060 87),(R u87 Z1060 87)⟩,⟨Z2083,(R Z5728 u109 109),Z2083,Z2083⟩,⟨(R u121 Z2957 121),Z6514,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z518,Z4883,Z518,Z518⟩,⟨Z1322,Z5303,Z1322,Z1322⟩,⟨(R u100 Z2279 100),Z5799,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3261,Z6812,Z3261,Z3261⟩⟩,⟨⟨Z657,Z4969,Z657,Z657⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5403,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨(R u121 Z2538 121),Z5872,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3534,Z7241,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3883,Z7642,(R u65 Z63 65)⟩,⟨Z947,Z5100,Z947,Z947⟩,⟨(R (R Z1920 u69 69) u103 103),(R Z5543 u109 109),(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨Z2837,Z6296,Z2837,Z2837⟩⟩,⟨⟨(R u1 Z389 1),Z4799,Z7826,(R u1 Z389 1)⟩,⟨Z1114,Z5212,Z1114,Z1114⟩,⟨Z2177,Z5748,Z2177,Z2177⟩,⟨(R u57 Z3022 57),Z6598,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z551,Z4900,Z551,Z551⟩,⟨Z1385,Z5323,Z1385,Z1385⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z5819 u109 109),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3325,Z6921,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z716 7),(R Z5013 u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1704 65),Z5422,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2596,Z6016,Z2596,Z2596⟩,⟨Z3635,(R Z7281 u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4736,Z7701,(R Z163 u36 36)⟩,⟨(R u28 Z979 28),Z5151,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1956,Z5568,Z1956,Z1956⟩,⟨Z2884,Z6372,Z2884,Z2884⟩⟩,⟨⟨Z459,Z4824,Z7850,Z459⟩,⟨(R u87 Z1177 87),(R Z5260 u109 109),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2222,(R Z5766 u109 109),Z2222,Z2222⟩,⟨(R u121 Z3060 121),(R Z6646 u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z574,Z4926,Z574,Z574⟩,⟨(R u28 Z1403 28),Z5371,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2425,(R Z5835 u109 109),Z2425,Z2425⟩,⟨Z3385,(R Z7032 u116 116),Z3385,Z3385⟩⟩,⟨⟨Z811,Z5036,Z811,Z811⟩,⟨(R u100 Z1752 100),(R Z5465 u109 109),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2659,Z6082,Z2659,Z2659⟩,⟨Z3722,(R Z7381 u116 116),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z267,Z4758,Z7727,Z267⟩,⟨(R Z1019 u116 116),(R Z5170 u109 109),(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨(R u7 Z1993 7),Z5708,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2926 u116 116),Z6452,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z483,Z4866,Z483,Z483⟩,⟨(R u57 Z1242 57),Z5283,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2249,Z5783,Z2249,Z2249⟩,⟨(R u126 Z3201 126),Z6692,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z609,Z4948,Z609,Z609⟩,⟨(R Z1495 u94 94),Z5387,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2479 u64 64),Z5852,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3469,Z7179,Z3469,Z3469⟩⟩,⟨⟨Z877,Z5057,Z877,Z877⟩,⟨(R u100 Z1799 100),(R Z5483 u109 109),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2684,Z6152,Z2684,Z2684⟩,⟨Z3799,Z7470,Z3799,Z3799⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40473 ok40473)
