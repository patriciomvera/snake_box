import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s30819 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 13691314252) (lf 90117) (lf 90117)) (node (lf 12013887651) (lf 8486484153190006341676) (lf 12013887651) (lf 12013887651)) (node (lf 6644359235) (lf 7305658327697637818380) (lf 6644359235) (lf 6644359235)) (node (lf 131407411962027) (lf 7674737338654227218470) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 79174032212100) (lf 98966515908636) (lf 79174032212100) (lf 79174032212100)) (node (lf 8633913990596238000266) (lf 1053965465221333056) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8043708269824413548682) (lf 7305658332095684329492) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 17114783935)) (node (node (lf 9731940489) (lf 15435874368) (lf 9731940489) (lf 9731940489)) (node (lf 12282388643) (lf 5903633718300100444168) (lf 12282388643) (lf 12282388643)) (node (lf 1531272257522515988) (lf 6789122479731647971354) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3227943)) (node (node (lf 8043618172539877081226) (lf 9150638988642703196188) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16644513972) (lf 8781478916191355863048) (lf 16644513972) (lf 16644513972)) (node (lf 53332287299617) (lf 7453376406470775062560) (lf 53332287299617) (lf 53332287299617)) (lf 3342673))) (node (node (node (lf 1597573) (lf 94567060045864) (lf 1597573) (lf 1597573)) (node (lf 1026919682161262724) (lf 1026919677798449204) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 55531042086981) (lf 7305766414088694906892) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040943847) (lf 7453313364872084783152) (lf 16040943847) (lf 16040943847))) (node (node (lf 81000833945388945089052676) (lf 524328) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11611234445) (lf 1053965465221333064) (lf 11611234445) (lf 11611234445)) (node (lf 936861435992506508) (lf 7674674278363839266836) (lf 936861435992506508) (lf 936861435992506508)) (lf 3350935)) (node (node (lf 10403094675) (lf 126458065109076) (lf 10403094675) (lf 10403094675)) (node (lf 12148056213) (lf 8781343808202534502408) (lf 12148056213) (lf 12148056213)) (node (lf 1777815) (lf 7453250302382673575962) (lf 1777815) (lf 1777815)) (lf 3522861)) (node (node (lf 10805813389) (lf 1144013269854748712) (lf 10805813389) (lf 10805813389)) (node (lf 102816351084699) (lf 5903624713299868942348) (lf 102816351084699) (lf 102816351084699)) (node (lf 15369789603) (lf 7305676355290286866468) (lf 15369789603) (lf 15369789603)) (lf 3375461))) (node (node (node (lf 1409392645) (lf 1053936879865249836) (lf 1409392645) (lf 1409392645)) (node (lf 819750800901554310) (lf 9371927874227233570870) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1630279) (lf 6125012668180596998164) (lf 1630279) (lf 1630279)) (node (lf 1712305) (lf 8781505964177399201848) (lf 1712305) (lf 1712305))) (node (node (lf 385035) (lf 136350985551916) (lf 385035) (lf 385035)) (node (lf 7449600047) (lf 9371972933313251541088) (lf 7449600047) (lf 7449600047)) (node (lf 1695947) (lf 7969687076654419230742) (lf 1695947) (lf 1695947)) (lf 3244303)) (node (node (lf 117108525670547) (lf 136354877866086) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015777091735) (lf 7305649318299359805448) (lf 105015777091735) (lf 105015777091735)) (node (lf 1549291054346960968) (lf 7453376403172240179226) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 3359035)) (node (node (lf 1302683) (lf 123151745351720) (lf 1302683) (lf 1302683)) (node (lf 34638576148527) (lf 7305586270103599759372) (lf 34638576148527) (lf 34638576148527)) (node (lf 125909249589412) (lf 8781478931584518651940) (lf 125909249589412) (lf 125909249589412)) (lf 3482023))) (node (node (node (lf 1105927) (lf 139646432968715) (lf 1105927) (lf 1105927)) (node (lf 10920724715757726105608) (lf 126450682888256) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 48933703852101) (lf 7010483405318030360596) (lf 48933703852101) (lf 48933703852101)) (node (lf 16712130791) (lf 7453376426261984362564) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695879) (lf 123157516910646) (lf 1695879) (lf 1695879)) (node (lf 11215841098488869093392) (lf 7969624018563054534664) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14027432081) (lf 7674638250666331865110) (lf 14027432081) (lf 14027432081)) (lf 3195163)) (node (node (lf 819742003734659206) (lf 774704902646890524) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1515577) (lf 6789167505832317108232) (lf 1515577) (lf 1515577)) (node (lf 120410684874907) (lf 7305658338692754096160) (lf 120410684874907) (lf 120410684874907)) (lf 3227975)) (node (node (lf 1008894837821505680) (lf 9371756731943835041836) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1144019321196298398) (lf 6789122472035066576908) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 127008828350631) (lf 7453277330577507614758) (lf 127008828350631) (lf 127008828350631)) (lf 10470121500)))) (node (node (node (node (lf 155655) (lf 15033491552) (lf 155655) (lf 155655)) (node (lf 29140078338083) (lf 819754092523339828) (lf 29140078338083) (lf 29140078338083)) (node (lf 15235326147) (lf 7453250294686092181516) (lf 15235326147) (lf 15235326147)) (node (lf 130857656139946) (lf 7010555475006696325162) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 9664798852) (lf 10469572636) (lf 9664798852) (lf 9664798852)) (node (lf 26941055131661) (lf 1053967664244621376) (lf 26941055131661) (lf 26941055131661)) (node (lf 8634058124478159274122) (lf 8781397857995132813332) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1040481)) (node (node (lf 10805715081) (lf 13690830920) (lf 10805715081) (lf 10805715081)) (node (lf 6863008549520194945170) (lf 6789077433839769534472) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 117112149942421) (lf 7674566195271317061658) (lf 117112149942421) (lf 117112149942421)) (lf 3408169)) (node (node (lf 15944730714125) (lf 94562295316520) (lf 15944730714125) (lf 15944730714125)) (node (lf 1414164371814629402) (lf 7674728314962298044424) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101272225) (lf 7969930276531855818784) (lf 15101272225) (lf 15101272225)) (lf 3539285))) (node (node (node (lf 1204363) (lf 9328656424) (lf 1204363) (lf 1204363)) (node (lf 56628003282983) (lf 8412724202890844700724) (lf 56628003282983) (lf 56628003282983)) (node (lf 117111747289283) (lf 7969885229540465754124) (lf 117111747289283) (lf 117111747289283)) (node (lf 17114718439) (lf 7305766433879904206896) (lf 17114718439) (lf 17114718439))) (node (node (lf 112710479126669) (lf 15301640232) (lf 112710479126669) (lf 112710479126669)) (node (lf 11611185293) (lf 1144039658134208584) (lf 11611185293) (lf 11611185293)) (node (lf 1695823) (lf 7674728321559367811092) (lf 1695823) (lf 1695823)) (lf 3227913)) (node (node (lf 12013723795) (lf 123159932829786) (lf 12013723795) (lf 12013723795)) (node (lf 34638441930775) (lf 6789122469836043321352) (lf 34638441930775) (lf 34638441930775)) (node (lf 1728711) (lf 7305703371390492999706) (lf 1728711) (lf 1728711)) (lf 3260721)) (node (node (lf 2214846491) (lf 1116992771199516712) (lf 2214846491) (lf 2214846491)) (node (lf 1532061) (lf 6493920523659648335884) (lf 1532061) (lf 1532061)) (node (lf 15772442819) (lf 7010555471708161441828) (lf 15772442819) (lf 15772442819)) (lf 3506533))) (node (node (node (lf 4630683653) (lf 98965106786356) (lf 4630683653) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 9372062982216054931510) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027736542807803314182) (lf 7010456383720266088468) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 679987) (lf 8781532985775163473976) (lf 679987) (lf 679987))) (node (node (lf 647215) (lf 12080119860) (lf 647215) (lf 647215)) (node (lf 16040468655) (lf 9372063005305799114848) (lf 16040468655) (lf 16040468655)) (node (lf 1958095) (lf 6125057705276382412822) (lf 1958095) (lf 1958095)) (lf 3178773)) (node (node (lf 810733704834072708) (lf 810733698323644444) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105015642841239) (lf 8781388844198808289288) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711885013) (lf 7969930273233320935450) (lf 16711885013) (lf 16711885013)) (lf 3162431)) (node (node (lf 1318945) (lf 139646433034280) (lf 1318945) (lf 1318945)) (node (lf 96114251527134608856891422) (lf 6272586616372495335436) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 13208400238163494748198) (lf 7969876235535350530084) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3375481))) (node (node (node (lf 581639) (lf 1144034161448697946) (lf 581639) (lf 581639)) (node (lf 90067113590792198824411146) (lf 1008918473160097856) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12101460473106039095364) (lf 7674566191972782178324) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 2089207) (lf 7969930296323065118788) (lf 2089207) (lf 2089207))) (node (node (lf 7600842271574581133446) (lf 139650191573046) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879686289) (lf 5903624711100845686792) (lf 11879686289) (lf 11879686289)) (node (lf 1745107) (lf 7674674279463350894614) (lf 1745107) (lf 1745107)) (lf 3326235)) (node (node (lf 50031738724379) (lf 9150404801462079504412) (lf 50031738724379) (lf 50031738724379)) (node (lf 35737953558569) (lf 7231916385199915925512) (lf 35737953558569) (lf 35737953558569)) (node (lf 1843407) (lf 7969759139746015428640) (lf 1843407) (lf 1843407)) (lf 3408201)) (node (node (lf 2617548835) (lf 9371765739143089799212) (lf 2617548835) (lf 2617548835)) (node (lf 35738356228145) (lf 7453205258689818394636) (lf 35738356228145) (lf 35738356228145)) (node (lf 135805189808295) (lf 7231952430489609371686) (lf 135805189808295) (lf 135805189808295)) (lf 11543830572)))) (node (node (node (node (lf 286739) (lf 15436144742) (lf 286739) (lf 286739)) (node (lf 55528894341157) (lf 981883680853590068) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161633475) (lf 7010555458514021908492) (lf 14161633475) (lf 14161633475)) (node (lf 1957999) (lf 7305739408983605051434) (lf 1957999) (lf 1957999))) (node (node (lf 352267) (lf 126454307012636) (lf 352267) (lf 352267)) (node (lf 1351106279510458404) (lf 1117021358502264896) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 42336231399437) (lf 6789194534027151147028) (lf 42336231399437) (lf 42336231399437)) (lf 794689)) (node (node (lf 14027071633) (lf 15435874376) (lf 14027071633) (lf 14027071633)) (node (lf 1387137825643986964) (lf 7969669054559328321544) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 972894631594852500) (lf 7305649328194964455450) (lf 972894631594852500) (lf 972894631594852500)) (lf 3244331)) (node (node (lf 1279039888305586188) (lf 1008900880973791272) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12819325099) (lf 7674737322161552801800) (lf 12819325099) (lf 12819325099)) (node (lf 1859683) (lf 6789149506826970382372) (lf 1859683) (lf 1859683)) (lf 3342681))) (node (node (node (lf 1597587) (lf 123151745089547) (lf 1597587) (lf 1597587)) (node (lf 88858040197222780681601030) (lf 9372062981116543303732) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 117111747289221) (lf 6124994653782087483412) (lf 117111747289221) (lf 117111747289221)) (node (lf 17114718383) (lf 7674737344151785357360) (lf 17114718383) (lf 17114718383))) (node (node (lf 6346382602072256233604) (lf 11543248940) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288719399) (lf 1144050653250650184) (lf 3288719399) (lf 3288719399)) (node (lf 5302214727) (lf 7969885233938512265236) (lf 5302214727) (lf 5302214727)) (lf 3178765)) (node (node (lf 7748434236364146507923) (lf 125359358771296) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638307581975) (lf 7674566185375712411656) (lf 34638307581975) (lf 34638307581975)) (node (lf 1630359) (lf 7305739400187512029210) (lf 1630359) (lf 1630359)) (lf 3391797)) (node (node (lf 4228112411) (lf 4832362536) (lf 4228112411) (lf 4228112411)) (node (lf 102266662387868) (lf 7305577262904345001996) (lf 102266662387868) (lf 102266662387868)) (node (lf 195719848542276) (lf 7674638258362913259556) (lf 195719848542276) (lf 195719848542276)) (lf 3539303))) (node (node (node (lf 11074084997) (lf 102263910039610) (lf 11074084997) (lf 11074084997)) (node (lf 31339370061863) (lf 1035930175722225722) (lf 31339370061863) (lf 31339370061863)) (node (lf 15503843527) (lf 7674539170375017906196) (lf 15503843527) (lf 15503843527)) (node (lf 2023603) (lf 7674755362948341383224) (lf 2023603) (lf 2023603))) (node (node (lf 1302673) (lf 125356405981236) (lf 1302673) (lf 1302673)) (node (lf 12819226791) (lf 5903588682303826657288) (lf 12819226791) (lf 12819226791)) (node (lf 12396576851988690042896) (lf 7969732112650693017622) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3326229)) (node (node (lf 7822230220957683957892) (lf 981870486713860124) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135802505322647) (lf 7010510420318724866056) (lf 135802505322647) (lf 135802505322647)) (node (lf 1794139) (lf 6493992592248802672672) (lf 1794139) (lf 1794139)) (lf 3350935)) (node (node (lf 53330676293661) (lf 1035951066443415592) (lf 53330676293661) (lf 53330676293661)) (node (lf 105015911309487) (lf 7305604284502109274124) (lf 105015911309487) (lf 105015911309487)) (node (lf 16577847527) (lf 7969930278730879074340) (lf 16577847527) (lf 16577847527)) (lf 3416479))) (node (node (node (lf 1630343) (lf 1144037459110920203) (lf 1630343) (lf 1630343)) (node (lf 129204361732267) (lf 1117009263874179136) (lf 129204361732267) (lf 129204361732267)) (node (lf 99740291179273090748661770) (lf 6789140490831622602772) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023607) (lf 7969930297422576746566) (lf 2023607) (lf 2023607))) (node (node (lf 3288473613) (lf 126456320278586) (lf 3288473613) (lf 3288473613)) (node (lf 3959857203) (lf 6789068426640514777096) (lf 3959857203) (lf 3959857203)) (node (lf 1794259) (lf 7674728322658879438870) (lf 1794259) (lf 1794259)) (lf 3522845)) (node (node (lf 85232590831888008332066826) (lf 1035913683047809052) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 66524816023605) (lf 7969786148149640167432) (lf 66524816023605) (lf 66524816023605)) (node (lf 17114603679) (lf 7305739403486046912544) (lf 17114603679) (lf 17114603679)) (lf 3293515)) (node (node (lf 6644097059) (lf 918828887084367916) (lf 6644097059) (lf 6644097059)) (node (lf 4362592289) (lf 6272631652368769122316) (lf 4362592289) (lf 4362592289)) (node (lf 2040039) (lf 7969822193439333613606) (lf 2040039) (lf 2040039)) (lf 12214919222)))) (node (node (node (node (lf 1106053) (lf 17046757502) (lf 1106053) (lf 1106053)) (node (lf 125905692565637) (lf 1116991671687970868) (lf 125905692565637) (lf 125905692565637)) (node (lf 46734143692867) (lf 7231952416195958210572) (lf 46734143692867) (lf 46734143692867)) (node (lf 13503516619794991923246) (lf 7969876238833885413418) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1400971) (lf 11543085096) (lf 1400971) (lf 1400971)) (node (lf 11879686315) (lf 1035944469373550664) (lf 11879686315) (lf 11879686315)) (node (lf 114912724082829) (lf 7969786154746709934100) (lf 114912724082829) (lf 114912724082829)) (lf 3227907)) (node (node (lf 1543675923) (lf 125358016593996) (lf 1543675923) (lf 1543675923)) (node (lf 12148170917) (lf 6789095448238279049224) (lf 12148170917) (lf 12148170917)) (node (lf 14564352199) (lf 7969741122048971030554) (lf 14564352199) (lf 14564352199)) (lf 3375405)) (node (node (lf 10537361557) (lf 98960341893160) (lf 10537361557) (lf 10537361557)) (node (lf 12550758555) (lf 7969930263337716285448) (lf 12550758555) (lf 12550758555)) (node (lf 6913024035) (lf 7674593222366639472676) (lf 6913024035) (lf 6913024035)) (lf 3490139))) (node (node (node (lf 872488965) (lf 128652189450280) (lf 872488965) (lf 872488965)) (node (lf 100617059360931) (lf 981884780365217846) (lf 100617059360931) (lf 100617059360931)) (node (lf 954875284410613892) (lf 7969669061156398088212) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9372022478413690945710) (lf 7231979461982978293816) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 139275) (lf 119858310889516) (lf 139275) (lf 139275)) (node (lf 4228243499) (lf 9150639019429028773972) (lf 4228243499) (lf 4228243499)) (node (lf 14027448519) (lf 7969930269934786052116) (lf 14027448519) (lf 14027448519)) (lf 3293453)) (node (node (lf 46732801187861) (lf 139653010145376) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015777091763) (lf 6272631650169745866760) (lf 105015777091763) (lf 105015777091763)) (node (lf 53332287332425) (lf 7305766421785276301338) (lf 53332287332425) (lf 53332287332425)) (lf 3522869)) (node (node (lf 12819112095) (lf 126450682822696) (lf 12819112095) (lf 12819112095)) (node (lf 69823350956091) (lf 8781316788803793485836) (lf 69823350956091) (lf 69823350956091)) (node (lf 195719848296484) (lf 7305739405685070168100) (lf 195719848296484) (lf 195719848296484)) (lf 3244399))) (node (node (node (lf 13221601413) (lf 125353654517824) (lf 13221601413) (lf 13221601413)) (node (lf 26940786647049) (lf 9371954898024021098554) (lf 26940786647049) (lf 26940786647049)) (node (lf 40136939708425) (lf 6125039689778361270292) (lf 40136939708425) (lf 40136939708425)) (node (lf 135255098540210) (lf 7305793463174249873470) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1433739) (lf 139650057355316) (lf 1433739) (lf 1433739)) (node (lf 1450033) (lf 6789032397843495747592) (lf 1450033) (lf 1450033)) (node (lf 123709085573325) (lf 7969741119849947774998) (lf 123709085573325) (lf 123709085573325)) (lf 3277079)) (node (node (lf 1252030384766599174) (lf 6641602571436743295004) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 9076653869361651925142) (lf 7674593206973476683784) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 190221619118106) (lf 7969732118148251156512) (lf 190221619118106) (lf 190221619118106)) (lf 3195205)) (node (node (lf 10625756967207516225552) (lf 6715425585324827770924) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 140200551833775) (lf 8781343810401557757964) (lf 140200551833775) (lf 140200551833775)) (node (lf 16577781927) (lf 7453250308979743342630) (lf 16577781927) (lf 16577781927)) (lf 9060024331))) (node (node (node (lf 9740205138888510980100) (lf 1144040758250029158) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 129205167022243) (lf 1117012562409111616) (lf 129205167022243) (lf 129205167022243)) (node (lf 120410282221763) (lf 6272640663966070390804) (lf 120410282221763) (lf 120410282221763)) (lf 16711884985)) (node (node (lf 5435957257) (lf 14227767360) (lf 5435957257) (lf 5435957257)) (node (lf 12550840499) (lf 7453151213295266594824) (lf 12550840499) (lf 12550840499)) (node (lf 14698569875) (lf 7969930271034297679894) (lf 14698569875) (lf 14698569875)) (lf 3277089)) (node (node (lf 120409073868947) (lf 1144000075715379228) (lf 120409073868947) (lf 120409073868947)) (node (lf 12416630964) (lf 7305739390291907379208) (lf 12416630964) (lf 12416630964)) (node (lf 2089167) (lf 7969849211738563002400) (lf 2089167) (lf 2089167)) (lf 3211601)) (node (node (lf 15235063971) (lf 1053936877918748716) (lf 15235063971) (lf 15235063971)) (node (lf 4765294659) (lf 7453223273088327909388) (lf 4765294659) (lf 4765294659)) (node (lf 61030076604459) (lf 7969849215037097885734) (lf 61030076604459) (lf 61030076604459)) (lf 524299))))) (node (node (node (node (node (lf 155653) (lf 14228185172) (lf 155653) (lf 155653)) (node (lf 15235113123) (lf 8412724198492798189612) (lf 15235113123) (lf 15235113123)) (node (lf 13356277955) (lf 7969741114352389636108) (lf 13356277955) (lf 13356277955)) (node (lf 131407411765419) (lf 7969885243834116915238) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 79174032212100) (lf 100066027552796) (lf 79174032212100) (lf 79174032212100)) (node (lf 8633913991695749628042) (lf 1117015860944044096) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8634004080183119200394) (lf 7453232284685629177876) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 17114718399)) (node (node (lf 10805715085) (lf 15704342592) (lf 10805715085) (lf 10805715085)) (node (lf 12282388627) (lf 6051207670890045292552) (lf 12282388627) (lf 12282388627)) (node (lf 1531270608053633044) (lf 7010483408616565243930) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3260711)) (node (node (lf 1286173) (lf 9372062967922403770396) (lf 1286173) (lf 1286173)) (node (lf 1531963) (lf 7305766411889671651336) (lf 1531963) (lf 1531963)) (node (lf 6510288929) (lf 7674737335355692335136) (lf 6510288929) (lf 6510288929)) (lf 3375445))) (node (node (node (lf 1204359) (lf 98959536488459) (lf 1204359) (lf 1204359)) (node (lf 1026919682631049348) (lf 1144013269854912564) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 97926090784102505085681668) (lf 7969849200743446724620) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 17114718443) (lf 7674674293757002055728) (lf 17114718443) (lf 17114718443))) (node (node (lf 81000834017446539126980612) (lf 14227767336) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879686309) (lf 1117015860944044104) (lf 11879686309) (lf 11879686309)) (node (lf 114362968260748) (lf 7969849205141493235732) (lf 114362968260748) (lf 114362968260748)) (lf 3547567)) (node (node (lf 12013707411) (lf 128657088397396) (lf 12013707411) (lf 12013707411)) (node (lf 828761849185206420) (lf 6051252706886319079432) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 16577667271) (lf 7674611231267590848538) (lf 16577667271) (lf 16577667271)) (lf 3178801)) (node (node (lf 10537312397) (lf 981884780365135912) (lf 10537312397) (lf 10537312397)) (node (lf 855786745484361882) (lf 6051198665889813790732) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15772475619) (lf 7453250307880231714852) (lf 15772475619) (lf 15772475619)) (lf 3391845))) (node (node (node (lf 2483134469) (lf 1116987273641295883) (lf 2483134469) (lf 2483134469)) (node (lf 1035923583015338118) (lf 9150593966940080570422) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 56630151028807) (lf 6272586620770541846548) (lf 56630151028807) (lf 56630151028807)) (node (lf 15973613744) (lf 7305793459875714990136) (lf 15973613744) (lf 15973613744))) (node (node (lf 647179) (lf 139649520484396) (lf 647179) (lf 647179)) (node (lf 11879702699) (lf 9371981940512506298464) (lf 11879702699) (lf 11879702699)) (node (lf 16040714443) (lf 8781343815899115896854) (lf 16040714443) (lf 16040714443)) (lf 3260687)) (node (node (lf 117110136283283) (lf 139653412798566) (lf 117110136283283) (lf 117110136283283)) (node (lf 101717107859607) (lf 7453223270889304653832) (lf 101717107859607) (lf 101717107859607)) (node (lf 1549304248486494280) (lf 7674737332057157451802) (lf 1549304248486494280) (lf 1549304248486494280)) (lf 3440955)) (node (node (lf 12819095703) (lf 125351037042728) (lf 12819095703) (lf 12819095703)) (node (lf 34638576148511) (lf 7969669056758351577100) (lf 34638576148511) (lf 34638576148511)) (node (lf 1892455) (lf 7305766427282834440228) (lf 1892455) (lf 1892455)) (lf 3359091))) (node (node (node (lf 73735) (lf 112155286896647) (lf 73735) (lf 73735)) (node (lf 10920724719606218129416) (lf 128649974579264) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 44535120437257) (lf 7231844334202947633172) (lf 44535120437257) (lf 44535120437257)) (node (lf 2040055) (lf 7674737355146901635140) (lf 2040055) (lf 2040055))) (node (node (lf 1433759) (lf 125356540198966) (lf 1433759) (lf 1433759)) (node (lf 11215908654132681342992) (lf 8781280757807751200776) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15101206673) (lf 7969786155846221561878) (lf 15101206673) (lf 15101206673)) (lf 3244315)) (node (node (lf 1269787) (lf 8412490002516081475612) (lf 1269787) (lf 1269787)) (node (lf 35737953558581) (lf 7305676339897124077576) (lf 35737953558581) (lf 35737953558581)) (node (lf 120410617757850) (lf 7674593220167616217120) (lf 120410617757850) (lf 120410617757850)) (lf 3260743)) (node (node (lf 123156108132496) (lf 6863008545114027376684) (lf 123156108132496) (lf 123156108132496)) (node (lf 1144019321196232862) (lf 7010483400919983849484) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 135805726941383) (lf 7969786164642314584102) (lf 135805726941383) (lf 135805726941383)) (lf 1105960)))) (node (node (node (node (lf 155659) (lf 15033171979) (lf 155659) (lf 155659)) (node (lf 29140078370853) (lf 8043600170231632674868) (lf 29140078370853) (lf 29140078370853)) (node (lf 13624729795) (lf 7969759128750899150860) (lf 13624729795) (lf 13624729795)) (node (lf 130857655943338) (lf 7305703380186586021930) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1138699) (lf 116558702215196) (lf 1138699) (lf 1138699)) (node (lf 24741897609229) (lf 1117018059967332416) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679437) (lf 6494019607249497178132) (lf 1679437) (lf 1679437)) (lf 1040449)) (node (node (lf 11879456905) (lf 14227767368) (lf 11879456905) (lf 11879456905)) (node (lf 1482805) (lf 7231799291609604079624) (lf 1482805) (lf 1482805)) (node (lf 119311307415701) (lf 7969714100451206758426) (lf 119311307415701) (lf 119311307415701)) (lf 3522857)) (node (node (lf 18143888187405) (lf 94562832187432) (lf 18143888187405) (lf 18143888187405)) (node (lf 1414164371814563866) (lf 7969876220142187741192) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15101206689) (lf 8781623044573571514400) (lf 15101206689) (lf 15101206689)) (lf 3178841))) (node (node (node (lf 1335435) (lf 9060286504) (lf 1335435) (lf 1335435)) (node (lf 56628540153895) (lf 9150593965840568942644) (lf 56628540153895) (lf 56628540153895)) (node (lf 125907840311491) (lf 7969903243938975268876) (lf 125907840311491) (lf 125907840311491)) (node (lf 16040911055) (lf 7305793455477668479024) (lf 16040911055) (lf 16040911055))) (node (node (lf 112711552868493) (lf 16643981352) (lf 112711552868493) (lf 112711552868493)) (node (lf 792728653582860428) (lf 1117019159478976584) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436465227) (lf 7969876226739257507860) (lf 5436465227) (lf 5436465227)) (lf 3260681)) (node (node (lf 14161207443) (lf 125358956118106) (lf 14161207443) (lf 14161207443)) (node (lf 31339772698647) (lf 7231844327605877866504) (lf 31339772698647) (lf 31339772698647)) (node (lf 1728663) (lf 7969786158045244817434) (lf 1728663) (lf 1728663)) (lf 3309873)) (node (node (lf 2214846487) (lf 102258876825640) (lf 2214846487) (lf 2214846487)) (node (lf 1482925) (lf 6789068428839538032652) (lf 1482925) (lf 1482925)) (node (lf 15772442787) (lf 7231916400593078714404) (lf 15772442787) (lf 15772442787)) (lf 3539301))) (node (node (node (lf 4630814725) (lf 1026919677798285323) (lf 4630814725) (lf 4630814725)) (node (lf 26940786663461) (lf 102259413745722) (lf 26940786663461) (lf 26940786663461)) (node (lf 12027736546106405347334) (lf 7231817312605183361044) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1666396739890462770) (lf 7674737348549831868472) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 81605370723245044590002182) (lf 116560312827956) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11745452199) (lf 5460866824533992112136) (lf 11745452199) (lf 11745452199)) (node (lf 1712209) (lf 6789140491931134230550) (lf 1712209) (lf 1712209)) (lf 3195157)) (node (node (lf 954848892909928580) (lf 819740897712603164) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 100617327796375) (lf 6272640657369000624136) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711950553) (lf 8781623041275036631066) (lf 16711950553) (lf 16711950553)) (lf 3244351)) (node (node (lf 35736342749213) (lf 1117009263874179112) (lf 35736342749213) (lf 35736342749213)) (node (lf 96114251527134608856825886) (lf 6789095450437302304780) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 16040911075) (lf 7674737337554715590692) (lf 16040911075) (lf 16040911075)) (lf 3449251))) (node (node (node (lf 1122439) (lf 1035951068658057312) (lf 1122439) (lf 1122439)) (node (lf 90068884478223274941366282) (lf 1035940071326974016) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1663051) (lf 7969714097152671875092) (lf 1663051) (lf 1663051)) (node (lf 17114783927) (lf 8781587035567761784900) (lf 17114783927) (lf 17114783927))) (node (node (lf 1187857) (lf 12482773050) (lf 1187857) (lf 1187857)) (node (lf 97318457409680) (lf 6051198663690790535176) (lf 97318457409680) (lf 97318457409680)) (node (lf 14698586323) (lf 7969822184643240591382) (lf 14698586323) (lf 14698586323)) (lf 3375389)) (node (node (lf 50029859659795) (lf 837755297430192156) (lf 50029859659795) (lf 50029859659795)) (node (lf 66524816023607) (lf 7305703361494888349704) (lf 66524816023607) (lf 66524816023607)) (node (lf 2089185) (lf 7305703374689027883040) (lf 2089185) (lf 2089185)) (lf 3162443)) (node (node (lf 2885984291) (lf 837764092986343468) (lf 2885984291) (lf 2885984291)) (node (lf 35738356228129) (lf 7674566187574735667212) (lf 35738356228129) (lf 35738356228129)) (node (lf 9076870067985174806694) (lf 7305739406784581795878) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 11543085067)))) (node (node (node (node (lf 548883) (lf 15435874315) (lf 548883) (lf 548883)) (node (lf 88253503491431971867082756) (lf 1008905279020466228) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15235375299) (lf 7305703363693911605260) (lf 15235375299) (lf 15235375299)) (node (lf 69826438324327) (lf 7674674290458467172394) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 614411) (lf 128653330300956) (lf 614411) (lf 614411)) (node (lf 1351104630041640972) (lf 1144042956669141056) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 44535388872717) (lf 7231916391796985692180) (lf 44535388872717) (lf 44535388872717)) (lf 3162371)) (node (node (lf 14027202705) (lf 16643981384) (lf 14027202705) (lf 14027202705)) (node (lf 1387139475112755220) (lf 8781325793804024987656) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 117112082825364) (lf 7969732114849716273178) (lf 117112082825364) (lf 117112082825364)) (lf 3260715)) (node (node (lf 88521223397525) (lf 1053936877918584872) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819325083) (lf 7969885227341442498568) (lf 12819325083) (lf 12819325083)) (node (lf 6913040483) (lf 7010510435711887654948) (lf 6913040483) (lf 6913040483)) (lf 3359067))) (node (node (node (lf 1597603) (lf 125351036780555) (lf 1597603) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 837769590544482358) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125907840311429) (lf 6272568606372032331796) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407411994799) (lf 7969885249331675054128) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 7526974222789667537028) (lf 11543314476) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228259887) (lf 9371954907919625748556) (lf 4228259887) (lf 4228259887)) (node (lf 7449731147) (lf 7674755343157132083220) (lf 7449731147) (lf 7449731147)) (lf 3195149)) (node (node (lf 1220629) (lf 126458870415456) (lf 1220629) (lf 1220629)) (node (lf 65425170161703) (lf 7969714090555602108424) (lf 65425170161703) (lf 65425170161703)) (node (lf 2023575) (lf 7674674281662374150170) (lf 2023575) (lf 2023575)) (lf 3424565)) (node (node (lf 4228112407) (lf 119852807749672) (lf 4228112407) (lf 4228112407)) (node (lf 1564735) (lf 7453151215494289850380) (lf 1564735) (lf 1564735)) (node (lf 195719848542244) (lf 7969786163542802956324) (lf 195719848542244) (lf 195719848542244)) (lf 3359083))) (node (node (node (lf 13221568645) (lf 102263910105146) (lf 13221568645) (lf 13221568645)) (node (lf 26940786663433) (lf 1053944574500143162) (lf 26940786663433) (lf 26940786663433)) (node (lf 1035941177349128326) (lf 7969687075554907602964) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1859795) (lf 7969903268128231079992) (lf 1859795) (lf 1859795))) (node (node (lf 1433745) (lf 126455917625396) (lf 1433745) (lf 1433745)) (node (lf 16040452263) (lf 6051162634893771505672) (lf 16040452263) (lf 16040452263)) (node (lf 12396644407632502292496) (lf 6789149499130388987926) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3162391)) (node (node (lf 954862087519248516) (lf 1026906483658653724) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 135801968320663) (lf 7231871349203642138632) (lf 135801968320663) (lf 135801968320663)) (node (lf 50033349713947) (lf 6789140497428692369440) (lf 50033349713947) (lf 50033349713947)) (lf 3408193)) (node (node (lf 10625612834976808796176) (lf 1144037459110920232) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 105015911309471) (lf 7453178237092054122508) (lf 105015911309471) (lf 105015911309471)) (node (lf 16040911047) (lf 8781623046772594769956) (lf 16040911047) (lf 16040911047)) (lf 3383707))) (node (node (node (lf 1122313) (lf 1117018059967332363) (lf 1122313) (lf 1122313)) (node (lf 129204227498147) (lf 1144030862041055296) (lf 129204227498147) (lf 129204227498147)) (node (lf 99740291233317385788735498) (lf 7231862348601457147924) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2039929) (lf 8781623065464292442182) (lf 2039929) (lf 2039929))) (node (node (lf 5435957261) (lf 128655343566906) (lf 5435957261) (lf 5435957261)) (node (lf 3959873587) (lf 7010429355525432049672) (lf 3959873587) (lf 3959873587)) (node (lf 1728707) (lf 7969876227838769135638) (lf 1728707) (lf 1728707)) (lf 3178785)) (node (node (lf 85232590957989897410068490) (lf 1116978477548437532) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 66524279119913) (lf 8781442887394336833544) (lf 66524279119913) (lf 66524279119913)) (node (lf 1794255) (lf 7674674284960909033504) (lf 1794255) (lf 1794255)) (lf 3342667)) (node (node (lf 11208532131) (lf 1008900880973955116) (lf 11208532131) (lf 11208532131)) (node (lf 35737953509409) (lf 6789140486433576091660) (lf 35737953509409) (lf 35737953509409)) (node (lf 2040037) (lf 8781478932684030279718) (lf 2040037) (lf 2040037)) (lf 12214255627)))) (node (node (node (node (lf 1138821) (lf 17046683659) (lf 1138821) (lf 1138821)) (node (lf 810742502000967812) (lf 1144013269854847028) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 46734412161093) (lf 7305739392490930634764) (lf 46734412161093) (lf 46734412161093)) (node (lf 13503584176538449985582) (lf 7010591507102250238000) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1663115) (lf 12080021544) (lf 1663115) (lf 1663115)) (node (lf 97318390292621) (lf 1053958868151468104) (lf 97318390292621) (lf 97318390292621)) (node (lf 112713566560397) (lf 8781442893991406600212) (lf 112713566560397) (lf 112713566560397)) (lf 3252619)) (node (node (lf 1812111379) (lf 119860995244116) (lf 1812111379) (lf 1812111379)) (node (lf 12416622757) (lf 7010456377123196321800) (lf 12416622757) (lf 12416622757)) (node (lf 14564352151) (lf 8781397861293667696666) (lf 14564352151) (lf 14564352151)) (lf 3440941)) (node (node (lf 10537361549) (lf 981883680853491752) (lf 10537361549) (lf 10537361549)) (node (lf 105015911276715) (lf 8781623031379431981064) (lf 105015911276715) (lf 105015911276715)) (node (lf 15504023779) (lf 7969741127546529169444) (lf 15504023779) (lf 15504023779)) (lf 3539291))) (node (node (node (lf 1409359877) (lf 136347495235595) (lf 1409359877) (lf 1409359877)) (node (lf 127005338427555) (lf 1026920777310011446) (lf 127005338427555) (lf 127005338427555)) (node (lf 1026932878448541828) (lf 8781325800401094754324) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1958097) (lf 7305766438277950718008) (lf 1958097) (lf 1958097))) (node (node (lf 253969) (lf 123156845821996) (lf 253969) (lf 253969)) (node (lf 7449468971) (lf 9372062998708729348180) (lf 7449468971) (lf 7449468971)) (node (lf 1712335) (lf 8781623037976501747732) (lf 1712335) (lf 1712335)) (lf 3326221)) (node (node (lf 10182836931262867980292) (lf 126459138850916) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 101717107957927) (lf 6493992579054663139336) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769429) (lf 7969849208440028119066) (lf 66526963769429) (lf 66526963769429)) (lf 3408183)) (node (node (lf 1319071) (lf 128649974513704) (lf 1319071) (lf 1319071)) (node (lf 35738356211759) (lf 6124994649384040972300) (lf 35738356211759) (lf 35738356211759)) (node (lf 15369789637) (lf 7453313358275015016484) (lf 15369789637) (lf 15369789637)) (lf 3285391))) (node (node (node (lf 11074183301) (lf 126453166161984) (lf 11074183301) (lf 11074183301)) (node (lf 31338833158153) (lf 9371972912422530613306) (lf 31338833158153) (lf 31338833158153)) (node (lf 48933703852103) (lf 6272613642368306118676) (lf 48933703852103) (lf 48933703852103)) (node (lf 8523800679) (lf 7674728344649111994430) (lf 8523800679) (lf 8523800679))) (node (node (lf 1695883) (lf 102266795671606) (lf 1695883) (lf 1695883)) (node (lf 35737416605737) (lf 7231754255613330292744) (lf 35737416605737) (lf 35737416605737)) (node (lf 14027448525) (lf 7453250300183650320406) (lf 14027448525) (lf 14027448525)) (lf 3293463)) (node (node (lf 1252030385236402182) (lf 6715389547731715719196) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 9076626847213796245654) (lf 7969741112153366380552) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14698569931) (lf 8781388857392947822624) (lf 14698569931) (lf 14698569931)) (lf 3342661)) (node (node (lf 88521290514576) (lf 810742495222071340) (lf 88521290514576) (lf 88521290514576)) (node (lf 140200551833759) (lf 6051252709085342334988) (lf 140200551833759) (lf 140200551833759)) (node (lf 15503777959) (lf 6789194543922755797030) (lf 15503777959) (lf 15503777959)) (lf 112159246352395))) (node (node (node (lf 79791760605864921497911300) (lf 1144050653250650123) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 6862972516324592599178) (lf 1144034160575987776) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 129206375243971) (lf 6494001592850987663380) (lf 129206375243971) (lf 129206375243971)) (lf 136905708208312)) (node (node (lf 3288604689) (lf 14630469696) (lf 3288604689) (lf 3288604689)) (node (lf 12148170915) (lf 7674512142180183867400) (lf 12148170915) (lf 12148170915)) (node (lf 1744981) (lf 6051252716781923729434) (lf 1744981) (lf 1744981)) (lf 3195173)) (node (node (lf 6862900449933387776138) (lf 9150593952646429409308) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 136351858475188) (lf 7453313342881852227592) (lf 136351858475188) (lf 136351858475188)) (node (lf 2089119) (lf 7305793446681575456800) (lf 2089119) (lf 2089119)) (lf 3244369)) (node (node (lf 11476983971) (lf 1116987273641459756) (lf 11476983971) (lf 11476983971)) (node (lf 5033730115) (lf 7969732107153134878732) (lf 5033730115) (lf 5033730115)) (node (lf 1630363545429098570) (lf 7305793449980110340134) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 1105992))))) (node (node (node (node (node (lf 286725) (lf 14228217940) (lf 286725) (lf 286725)) (node (lf 8338730055520019054755) (lf 8486511174787770613804) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624713411) (lf 6789167508031340363788) (lf 13624713411) (lf 13624713411)) (node (lf 129207851638955) (lf 7969930279830390702118) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 9195012228) (lf 102265050841116) (lf 9195012228) (lf 9195012228)) (node (lf 1417261) (lf 1144037459110920256) (lf 1417261) (lf 1417261)) (node (lf 8634058124478226456714) (lf 7674593213570546450452) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 140204243271870)) (node (node (lf 11879456909) (lf 16643981376) (lf 11879456909) (lf 11879456909)) (node (lf 12550824099) (lf 6124994647185017716744) (lf 12550824099) (lf 12550824099)) (node (lf 1531272257522401300) (lf 7231844337501482516506) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3309863)) (node (node (lf 18143888236565) (lf 819749693805658152) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638576050203) (lf 7969849198544423469064) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510223393) (lf 7969885240535582031904) (lf 6510223393) (lf 6510223393)) (lf 3424597))) (node (node (node (lf 1335431) (lf 100059182333963) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 8412697181293080428596) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 7305793435686459179020) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040943823) (lf 7969822198936891752496) (lf 16040943823) (lf 16040943823))) (node (node (lf 81000834017453136196747268) (lf 14630469672) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 97318390243469) (lf 1144037459110920264) (lf 97318390243469) (lf 97318390243469)) (node (lf 112713499443340) (lf 7305793440084505690132) (lf 112713499443340) (lf 112713499443340)) (lf 3178761)) (node (node (lf 14161191059) (lf 136353669906516) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 6125039683181291503624) (lf 1499191) (lf 1499191)) (node (lf 14564253847) (lf 7969759136447480545306) (lf 14564253847) (lf 14564253847)) (lf 3211569)) (node (node (lf 720662262378037388) (lf 1026920777309929512) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1532085) (lf 6124985642184786214924) (lf 1532085) (lf 1532085)) (node (lf 15504007363) (lf 7969759141945038684196) (lf 15504007363) (lf 15504007363)) (lf 3424613))) (node (node (node (lf 4630618117) (lf 98960341893131) (lf 4630618117) (lf 4630618117)) (node (lf 1035927981061849222) (lf 9371972910223507357750) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12027628456416746422278) (lf 6493947549655459119124) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 811091) (lf 7674728341350577111096) (lf 811091) (lf 811091))) (node (node (lf 385055) (lf 100067638165556) (lf 385055) (lf 385055)) (node (lf 11879702695) (lf 9150639026026098540640) (lf 11879702695) (lf 11879702695)) (node (lf 1695943) (lf 7305631311597431685142) (lf 1695943) (lf 1695943)) (lf 3293455)) (node (node (lf 117108525670533) (lf 139654620758136) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802102669479) (lf 7674584199774221926408) (lf 135802102669479) (lf 135802102669479)) (node (lf 1549304248956297288) (lf 7969885237237047148570) (lf 1549304248956297288) (lf 1549304248956297288)) (lf 3473723)) (node (node (lf 1302679) (lf 128649974579240) (lf 1302679) (lf 1302679)) (node (lf 69823216705591) (lf 6051225687487578062860) (lf 69823216705591) (lf 69823216705591)) (node (lf 61029808136231) (lf 7305793448880598712356) (lf 61029808136231) (lf 61029808136231)) (lf 3424627))) (node (node (node (lf 188423) (lf 128652189450312) (lf 188423) (lf 188423)) (node (lf 1400875) (lf 136347495497792) (lf 1400875) (lf 1400875)) (node (lf 48933166948361) (lf 7305631310497920057364) (lf 48933166948361) (lf 48933166948361)) (node (lf 16712130743) (lf 7969885260326791331908) (lf 16712130743) (lf 16712130743))) (node (node (lf 1695903) (lf 128655075131446) (lf 1695903) (lf 1695903)) (node (lf 11215908654132681310224) (lf 5534689829625983565832) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1008921229322190992) (lf 7231952421693516349462) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3277083)) (node (node (lf 32437673631771) (lf 8412526031313100505116) (lf 32437673631771) (lf 32437673631771)) (node (lf 31339772813353) (lf 7969759126551875895304) (lf 31339772813353) (lf 31339772813353)) (node (lf 1843419) (lf 7969741125347505913888) (lf 1843419) (lf 1843419)) (lf 3293511)) (node (node (lf 123156108116112) (lf 819749694476828716) (lf 123156108116112) (lf 123156108116112)) (node (lf 1144019320927797406) (lf 7231844329804901122060) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 135805726941351) (lf 8781442903887011250214) (lf 135805726941351) (lf 135805726941351)) (lf 327691)))) (node (node (node (node (lf 286731) (lf 15301640203) (lf 286731) (lf 286731)) (node (lf 55528357437477) (lf 8412535051706494795828) (lf 55528357437477) (lf 55528357437477)) (node (lf 14161600707) (lf 8781415867995595816972) (lf 14161600707) (lf 14161600707)) (node (lf 129207784521898) (lf 7969786166841337839658) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 106507) (lf 123155772080156) (lf 106507) (lf 106507)) (node (lf 26941055082509) (lf 1144039658134208576) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921925) (lf 7231889370199221420052) (lf 44535388921925) (lf 44535388921925)) (lf 991329)) (node (node (lf 14026940553) (lf 15033172040) (lf 14026940553) (lf 14026940553)) (node (lf 1387139475112869924) (lf 7305586267904576503816) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 118761551708356) (lf 8781370839695903424538) (lf 118761551708356) (lf 118761551708356)) (lf 3162411)) (node (node (lf 1279039888305635348) (lf 954857684640038952) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1414162721943142426) (lf 8781532959386884407304) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123709622460577) (lf 6272640672762163413028) (lf 123709622460577) (lf 123709622460577)) (lf 3227993))) (node (node (node (lf 1597579) (lf 4832165899) (lf 1597579) (lf 1597579)) (node (lf 30239724199971) (lf 9371954894725486215220) (lf 30239724199971) (lf 30239724199971)) (node (lf 125908377182403) (lf 8781623033578455236620) (lf 125908377182403) (lf 125908377182403)) (node (lf 16040911023) (lf 7674728336952530599984) (lf 16040911023) (lf 16040911023))) (node (node (lf 112710479093893) (lf 17046683688) (lf 112710479093893) (lf 112710479093893)) (node (lf 1433647) (lf 1117021358502264904) (lf 1433647) (lf 1433647)) (node (lf 5436465223) (lf 8781532965983954173972) (lf 5436465223) (lf 5436465223)) (lf 3293449)) (node (node (lf 12013756563) (lf 128657491050586) (lf 12013756563) (lf 12013756563)) (node (lf 34638307680295) (lf 7305631303900850290696) (lf 34638307680295) (lf 34638307680295)) (node (lf 14161600663) (lf 8781442897289941483546) (lf 14161600663) (lf 14161600663)) (lf 3326257)) (node (node (lf 4228128799) (lf 981886979388424232) (lf 4228128799) (lf 4228128799)) (node (lf 1482909) (lf 7010429357724455305228) (lf 1482909) (lf 1482909)) (node (lf 8634112179769926238370) (lf 7305703376888051138596) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3359079))) (node (node (node (lf 9463472261) (lf 1116991671687872523) (lf 9463472261) (lf 9463472261)) (node (lf 31338833174565) (lf 1008908577555349562) (lf 31338833174565) (lf 31338833174565)) (node (lf 12027736546106338197510) (lf 7305604288900155785236) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2023651) (lf 7969885253729721565240) (lf 2023651) (lf 2023651))) (node (node (lf 1187979) (lf 119858847760436) (lf 1187979) (lf 1187979)) (node (lf 12819226795) (lf 5534653800828964536328) (lf 12819226795) (lf 12819226795)) (node (lf 53331750395977) (lf 7010501420816051503126) (lf 53331750395977) (lf 53331750395977)) (lf 3227925)) (node (node (lf 954862087519248530) (lf 837755296490520604) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 105015642742935) (lf 6494001586253917896712) (lf 105015642742935) (lf 105015642742935)) (node (lf 136904298930389) (lf 6125057710773940551712) (lf 136904298930389) (lf 136904298930389)) (lf 3277119)) (node (node (lf 53330676293663) (lf 1035947767908483112) (lf 53330676293663) (lf 53330676293663)) (node (lf 96114251527134608588390430) (lf 7010456379322219577356) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15504007367) (lf 7969885242734605287460) (lf 15504007367) (lf 15504007367)) (lf 3187075))) (node (node (node (lf 1237127) (lf 1117015861950873696) (lf 1237127) (lf 1237127)) (node (lf 90068884532267570048622602) (lf 1144026463994478656) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 58829979623499) (lf 8781370836397368541204) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023655) (lf 8781623064364780814404) (lf 2023655) (lf 2023655))) (node (node (lf 1140957193) (lf 116560715481146) (lf 1140957193) (lf 1140957193)) (node (lf 1466419) (lf 6124985639985762959368) (lf 1466419) (lf 1466419)) (node (lf 14295916739) (lf 7305766419586253045782) (lf 14295916739) (lf 14295916739)) (lf 3440925)) (node (node (lf 50031738740763) (lf 85766739329052) (lf 50031738740763) (lf 50031738740763)) (node (lf 66524279136297) (lf 7453277314084833198088) (lf 66524279136297) (lf 66524279136297)) (node (lf 1843359) (lf 7969786161343779700768) (lf 1843359) (lf 1843359)) (lf 3195211)) (node (node (lf 2886000675) (lf 9371783753541599313964) (lf 2886000675) (lf 2886000675)) (node (lf 35738356162593) (lf 7969714092754625363980) (lf 35738356162593) (lf 35738356162593)) (node (lf 1892581) (lf 7453313359374526644262) (lf 1892581) (lf 1892581)) (lf 12080701492)))) (node (node (node (node (lf 548899) (lf 16644104312) (lf 548899) (lf 548899)) (node (lf 88255274378863047984037892) (lf 1026919677798383668) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1613893) (lf 7969786150348663422988) (lf 1613893) (lf 1613893)) (node (lf 69826438324303) (lf 7453340383171314171946) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1155211) (lf 136349911810076) (lf 1155211) (lf 1155211)) (node (lf 1351106279510409228) (lf 1144050653250650176) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1495239061920104516) (lf 7305703368091958116372) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 3187075)) (node (node (lf 7674638256168252833928) (lf 17046683720) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 101716973740197) (lf 5903651732698609958920) (lf 101716973740197) (lf 101716973740197)) (node (lf 118761551593620) (lf 6789149501329412243482) (lf 118761551593620) (lf 118761551593620)) (lf 3309867)) (node (node (lf 88521223397517) (lf 1144008871808172072) (lf 88521223397517) (lf 88521223397517)) (node (lf 12550824107) (lf 8781541966586139164680) (lf 12550824107) (lf 12550824107)) (node (lf 7181475939) (lf 7305658340891777351716) (lf 7181475939) (lf 7181475939)) (lf 3440987))) (node (node (node (lf 7158066364012550996100) (lf 126452897726504) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811120685952419553286) (lf 8412553067204515938358) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 125908377182341) (lf 7453160227091591118868) (lf 125908377182341) (lf 125908377182341)) (node (lf 140203773485231) (lf 8781541988576371720240) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7527046280383705464964) (lf 112161729380396) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449485359) (lf 8634085149367948017748) (lf 7449485359) (lf 7449485359)) (node (lf 7449731143) (lf 7969903248337021779988) (lf 7449731143) (lf 7449731143)) (lf 3244301)) (node (node (lf 29139004465171) (lf 128657893703776) (lf 29139004465171) (lf 29139004465171)) (node (lf 65424633159703) (lf 8781370829800298774536) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108004269683425430) (lf 7969822186842263846938) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3473717)) (node (node (lf 10805829787) (lf 123151745286184) (lf 10805829787) (lf 10805829787)) (node (lf 35738356244535) (lf 7674512144379207122956) (lf 35738356244535) (lf 35738356244535)) (node (lf 1603336999258325028) (lf 7010591500505180471332) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3457387))) (node (node (node (lf 10000375941) (lf 1116994970222805003) (lf 10000375941) (lf 10000375941)) (node (lf 31338833174537) (lf 1116994970222854202) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535120453701) (lf 8781343814799604269076) (lf 44535120453701) (lf 44535120453701)) (node (lf 1859763) (lf 7969930289725995352120) (lf 1859763) (lf 1859763))) (node (node (lf 1695889) (lf 128654940913716) (lf 1695889) (lf 1695889)) (node (lf 16040583343) (lf 6124949611188743929864) (lf 16040583343) (lf 16040583343)) (node (lf 12396644407632502259728) (lf 7305658333195195957270) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3211543)) (node (node (lf 10256632915856606773254) (lf 1053928081825529884) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 7010591510958326464662) (lf 7305658325498614562824) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 190221619183690) (lf 7305649331493499338784) (lf 190221619183690) (lf 190221619183690)) (lf 3547567)) (node (node (lf 10625756950164884652048) (lf 1144039658134208552) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 140200551866551) (lf 7674539165976971395084) (lf 140200551866551) (lf 140200551866551)) (node (lf 16040911015) (lf 6494019617145101828134) (lf 16040911015) (lf 16040911015)) (lf 1105931))) (node (node (node (lf 40134926016521) (lf 1144039658134208523) (lf 40134926016521) (lf 40134926016521)) (node (lf 102816082649251) (lf 1008926169741606976) (lf 102816082649251) (lf 102816082649251)) (node (lf 113813212455107) (lf 7674584206371291693076) (lf 113813212455107) (lf 113813212455107)) (lf 1693419988264353848)) (node (node (lf 2214731785) (lf 139650460008506) (lf 2214731785) (lf 2214731785)) (node (lf 3959840803) (lf 7231790284410349322248) (lf 3959840803) (lf 3959840803)) (node (lf 1728659) (lf 7674737329858134196246) (lf 1728659) (lf 1728659)) (lf 3211553)) (node (node (lf 120407194820755) (lf 1144000075715313692) (lf 120407194820755) (lf 120407194820755)) (node (lf 66524816023593) (lf 7010591485112017682440) (lf 66524816023593) (lf 66524816023593)) (node (lf 2089179) (lf 7969822190140798730272) (lf 2089179) (lf 2089179)) (lf 3490125)) (node (node (lf 11476967587) (lf 1026915279751872556) (lf 11476967587) (lf 11476967587)) (node (lf 11806208975238511067168) (lf 7010501415318493364236) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 16644882660) (lf 7305766428382346068006) (lf 16644882660) (lf 16644882660)) (lf 12482723851)))) (node (node (node (node (lf 1204357) (lf 810733698323546123) (lf 1204357) (lf 1204357)) (node (lf 1026919682631049378) (lf 918833285130944564) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 55530505183301) (lf 7674674273965792755724) (lf 55530505183301) (lf 55530505183301)) (node (lf 13503584176538181550126) (lf 7231952435987167510576) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1155085) (lf 12214255656) (lf 1155085) (lf 1155085)) (node (lf 11611234469) (lf 1144030862041055304) (lf 11611234469) (lf 11611234469)) (node (lf 114912724033677) (lf 7231952420594004721684) (lf 114912724033677) (lf 114912724033677)) (lf 3293443)) (node (node (lf 1812127763) (lf 123159530176596) (lf 1812127763) (lf 1812127763)) (node (lf 12416622741) (lf 7305604282303086018568) (lf 12416622741) (lf 12416622741)) (node (lf 1777863) (lf 7231889373497756303386) (lf 1777863) (lf 1777863)) (lf 3457325)) (node (node (lf 88521223348365) (lf 1008905279020367912) (lf 88521223348365) (lf 88521223348365)) (node (lf 105015911276699) (lf 5534689831825006821388) (lf 105015911276699) (lf 105015911276699)) (node (lf 15772459235) (lf 6789167521225479897124) (lf 15772459235) (lf 15772459235)) (lf 3318163))) (node (node (node (lf 2483101701) (lf 810742494416699403) (lf 2483101701) (lf 2483101701)) (node (lf 127005875298467) (lf 1116992771199598646) (lf 127005875298467) (lf 127005875298467)) (node (lf 1026937276495052932) (lf 5903651739295679725588) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1958065) (lf 7674701319752812838968) (lf 1958065) (lf 1958065))) (node (node (lf 647185) (lf 125355869110316) (lf 647185) (lf 647185)) (node (lf 4228243495) (lf 9372063002007264231514) (lf 4228243495) (lf 4228243495)) (node (lf 16040730831) (lf 7010456384819777716246) (lf 16040730831) (lf 16040730831)) (lf 3162383)) (node (node (lf 10182981046450943836164) (lf 136354743648356) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 101717107957911) (lf 6789140484234552836104) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426865737) (lf 7305793443383040573466) (lf 66526426865737) (lf 66526426865737)) (lf 3473719)) (node (node (lf 10671579287) (lf 136347495432232) (lf 10671579287) (lf 10671579287)) (node (lf 69823350956087) (lf 6272568601973985820684) (lf 69823350956087) (lf 69823350956087)) (node (lf 15369789605) (lf 7674674287159932289060) (lf 15369789605) (lf 15369789605)) (lf 3309935))) (node (node (node (lf 13221666949) (lf 128652189450304) (lf 13221666949) (lf 13221666949)) (node (lf 31339370061833) (lf 123151745351744) (lf 31339370061833) (lf 31339370061833)) (node (lf 44535120453641) (lf 6493974571253223391252) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798647) (lf 7969876249829001691198) (lf 7986798647) (lf 7986798647))) (node (node (lf 1302663) (lf 12214337590) (lf 1302663) (lf 1302663)) (node (lf 26941055115281) (lf 7305541231908302716936) (lf 26941055115281) (lf 26941055115281)) (node (lf 15101206733) (lf 6789194535126662774806) (lf 15101206733) (lf 15101206733)) (lf 3326231)) (node (node (lf 12282159251) (lf 6862963500321660567580) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651826838) (lf 8781397851398063046664) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14698569883) (lf 6494001599448057430048) (lf 14698569883) (lf 14698569883)) (lf 3162439)) (node (node (lf 1008894837821505680) (lf 8043591158634331406380) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 860289795624386718) (lf 6125039685380314759180) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 131407143526599) (lf 7231916401692590342182) (lf 131407143526599) (lf 131407143526599)) (lf 123154362793995))) (node (node (node (lf 9740205152083120300038) (lf 10469310492) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 8633859947400709554314) (lf 1026943867054456896) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129207314784459) (lf 6789149498030877360148) (lf 129207314784459) (lf 129207314784459)) (lf 2089087)) (node (node (lf 5436088337) (lf 15033172032) (lf 5436088337) (lf 5436088337)) (node (lf 12148170899) (lf 7969660047360073564168) (lf 12148170899) (lf 12148170899)) (node (lf 48933972254741) (lf 6125039693076896153626) (lf 48933972254741) (lf 48933972254741)) (lf 3162407)) (node (node (lf 8043492070650799079562) (lf 9371954881531346681884) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 136351858475188) (lf 7674674271766769500168) (lf 136351858475188) (lf 136351858475188)) (node (lf 1144037465285836958) (lf 7674728328156437577760) (lf 1144037465285836958) (lf 1144037465285836958)) (lf 3260753)) (node (node (lf 12013854883) (lf 1144008871808335916) (lf 12013854883) (lf 12013854883)) (node (lf 5033746499) (lf 8781388846397831544844) (lf 5033746499) (lf 5033746499)) (node (lf 1630363545429098538) (lf 7674728331454972461094) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 589835))))) (node (node (node (node (node (lf 548869) (lf 14630838362) (lf 548869) (lf 548869)) (node (lf 1351717) (lf 9371972904725949218860) (lf 1351717) (lf 1351717)) (node (lf 14161584323) (lf 7010528436916257636364) (lf 14161584323) (lf 14161584323)) (node (lf 130857656139978) (lf 6789194546121779052586) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 9664798854) (lf 10469507100) (lf 9664798854) (lf 9664798854)) (node (lf 26941055131685) (lf 1035953265466703936) (lf 26941055131685) (lf 26941055131685)) (node (lf 8634058123378647646346) (lf 7969741118750436147220) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 1040505)) (node (node (lf 14026940557) (lf 17046683712) (lf 14026940557) (lf 14026940557)) (node (lf 12550824083) (lf 6493929528659879837704) (lf 12550824083) (lf 12550824083)) (node (lf 119311307530437) (lf 7305631313796454940698) (lf 119311307530437) (lf 119311307530437)) (lf 3326247)) (node (node (lf 18143888236557) (lf 837764092583575592) (lf 18143888236557) (lf 18143888236557)) (node (lf 1414164371814629418) (lf 7305793433487435923464) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101272273) (lf 7969903254934091546656) (lf 15101272273) (lf 15101272273)) (lf 3490133))) (node (node (node (lf 1597575) (lf 102263909990440) (lf 1597575) (lf 1597575)) (node (lf 30239724216359) (lf 8486484157588052852788) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681115943860034904068) (lf 7674737324360576057356) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 16040943791) (lf 8781478938181588418608) (lf 16040943791) (lf 16040943791))) (node (node (lf 112709673787525) (lf 15033172008) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879686285) (lf 1035953265466703944) (lf 11879686285) (lf 11879686285)) (node (lf 114362968211596) (lf 7453367392674450538516) (lf 114362968211596) (lf 114362968211596)) (lf 3211529)) (node (node (lf 10403111059) (lf 139652204838996) (lf 10403111059) (lf 10403111059)) (node (lf 34638441930791) (lf 6493974564656153624584) (lf 34638441930791) (lf 34638441930791)) (node (lf 16577667223) (lf 6789194537325686030362) (lf 16577667223) (lf 16577667223)) (lf 3244337)) (node (node (lf 1302559) (lf 1053942375476805672) (lf 1302559) (lf 1302559)) (node (lf 1532077) (lf 6272559594774731063308) (lf 1532077) (lf 1532077)) (node (lf 15504007331) (lf 6789194542823244169252) (lf 15504007331) (lf 15504007331)) (lf 3457381))) (node (node (node (lf 2483200005) (lf 98965375156276) (lf 2483200005) (lf 2483200005)) (node (lf 1035927981531652230) (lf 9150639002936354357302) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 98531217785703672605851654) (lf 6789095454835348815892) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811059) (lf 7969876246530466807864) (lf 811059) (lf 811059))) (node (node (lf 647199) (lf 102266661453876) (lf 647199) (lf 647199)) (node (lf 12819243183) (lf 9371999954911015813216) (lf 12819243183) (lf 12819243183)) (node (lf 16040714439) (lf 7969714098252183502870) (lf 16040714439) (lf 16040714439)) (lf 3326223)) (node (node (lf 117110136283269) (lf 774704900767809564) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015642841255) (lf 7969732104954111623176) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101272277) (lf 7969903251635556663322) (lf 15101272277) (lf 15101272277)) (lf 3506491)) (node (node (lf 1564831) (lf 136347495497768) (lf 1564831) (lf 1564831)) (node (lf 96111964126363120197550110) (lf 6125012663782550487052) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 13208400242012121219110) (lf 7674728330355460833316) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3252619))) (node (node (node (lf 319495) (lf 1144030862645379156) (lf 319495) (lf 319495)) (node (lf 58827831877675) (lf 139646433034304) (lf 58827831877675) (lf 58827831877675)) (node (lf 48933703852041) (lf 7453205263087864905748) (lf 48933703852041) (lf 48933703852041)) (node (lf 17114783975) (lf 8781541999571487998020) (lf 17114783975) (lf 17114783975))) (node (node (lf 1695919) (lf 136351656640566) (lf 1695919) (lf 1695919)) (node (lf 11879702701) (lf 5682263782215928414216) (lf 11879702701) (lf 11879702701)) (node (lf 6107603027) (lf 7305739397988488773654) (lf 6107603027) (lf 6107603027)) (lf 3293467)) (node (node (lf 32437539397651) (lf 9150395794262824747036) (lf 32437539397651) (lf 32437539397651)) (node (lf 66524279136309) (lf 6789194527430081380360) (lf 66524279136309) (lf 66524279136309)) (node (lf 17114603739) (lf 7305676353091263610912) (lf 17114603739) (lf 17114603739)) (lf 3342663)) (node (node (lf 1335331) (lf 8412535047308448284716) (lf 1335331) (lf 1335331)) (node (lf 9371806279240076607646) (lf 7305631306099873546252) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 131407143297191) (lf 7010591501604692099110) (lf 131407143297191) (lf 131407143297191)) (lf 1138728)))) (node (node (node (node (lf 548875) (lf 15301959780) (lf 548875) (lf 548875)) (node (lf 55528894308389) (lf 837768491032854580) (lf 55528894308389) (lf 55528894308389)) (node (lf 15235342531) (lf 6789194529629104635916) (lf 15235342531) (lf 15235342531)) (node (lf 1071985919098699946) (lf 7231952432688632627242) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 221195) (lf 125354795368476) (lf 221195) (lf 221195)) (node (lf 11068262641749675245580) (lf 1053968763756265536) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 44535388921869) (lf 7969759133148945661972) (lf 44535388921869) (lf 44535388921869)) (lf 991297)) (node (node (lf 11879587985) (lf 15301640264) (lf 11879587985) (lf 11879587985)) (node (lf 1387139475112869908) (lf 7674521149379438624776) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 118761551708308) (lf 6789140494130157486106) (lf 118761551708308) (lf 118761551708308)) (lf 3195179)) (node (node (lf 1279039888305635340) (lf 981879282806915112) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12819325107) (lf 7453376393276635529224) (lf 12819325107) (lf 12819325107)) (node (lf 123709555343520) (lf 6494001601647080685604) (lf 123709555343520) (lf 123709555343520)) (lf 3277145))) (node (node (node (lf 1335443) (lf 123154362794024) (lf 1335443) (lf 1335443)) (node (lf 56628540203047) (lf 9371972909123995729972) (lf 56628540203047) (lf 56628540203047)) (node (lf 125908377247941) (lf 5682272796012252938260) (lf 125908377247941) (lf 125908377247941)) (node (lf 17114718415) (lf 7969876242132420296752) (lf 17114718415) (lf 17114718415))) (node (node (lf 112711552966797) (lf 98967589650476) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719403) (lf 1144042956669141064) (lf 3288719403) (lf 3288719403)) (node (lf 7449747535) (lf 7674737328758622568468) (lf 7449747535) (lf 7449747535)) (lf 3326217)) (node (node (lf 14161240211) (lf 139652607492186) (lf 14161240211) (lf 14161240211)) (node (lf 30239992635415) (lf 7453205256490795139080) (lf 30239992635415) (lf 30239992635415)) (node (lf 2023623) (lf 7231952423892539605018) (lf 2023623) (lf 2023623)) (lf 3375413)) (node (node (lf 2080595991) (lf 1053944574500093992) (lf 2080595991) (lf 2080595991)) (node (lf 1417373) (lf 7231790286609372577804) (lf 1417373) (lf 1417373)) (node (lf 1876069) (lf 7453277329477995986980) (lf 1876069) (lf 1876069)) (lf 3457383))) (node (node (node (lf 10000343173) (lf 1144013270727770164) (lf 10000343173) (lf 10000343173)) (node (lf 22542605918217) (lf 1026922976333267002) (lf 22542605918217) (lf 22542605918217)) (node (lf 15503777987) (lf 7453178241490100633620) (lf 15503777987) (lf 15503777987)) (node (lf 2023635) (lf 8781541992974418231352) (lf 2023635) (lf 2023635))) (node (node (lf 1187975) (lf 123157382692916) (lf 1187975) (lf 1187975)) (node (lf 16040452267) (lf 5682227753418909384712) (lf 16040452267) (lf 16040452267)) (node (lf 101553310987325458780586000) (lf 7305649325995941199894) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3277077)) (node (node (lf 954862087049461892) (lf 918820090991149084) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135802505322663) (lf 6789149491433807593480) (lf 135802505322663) (lf 135802505322663)) (node (lf 136354476007636) (lf 6272631663363885400096) (lf 136354476007636) (lf 136354476007636)) (lf 3309887)) (node (node (lf 35736342732817) (lf 1026943867054456872) (lf 35736342732817) (lf 35736342732817)) (node (lf 96114251522628260181950494) (lf 7231817308207136849932) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15504007335) (lf 7969903257133114802212) (lf 15504007335) (lf 15504007335)) (lf 3219847))) (node (node (node (lf 1368199) (lf 1117015860944044043) (lf 1368199) (lf 1368199)) (node (lf 90068884532267569981440010) (lf 1008922871206674496) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99739700883462732043010058) (lf 6493992585651732906004) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16577781943) (lf 7969903275824812474438) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214731789) (lf 123157785346106) (lf 2214731789) (lf 2214731789)) (node (lf 3691421747) (lf 6493920521460625080328) (lf 3691421747) (lf 3691421747)) (node (lf 14295916691) (lf 7305793441184017317910) (lf 14295916691) (lf 14295916691)) (lf 3490077)) (node (node (lf 85231410240267290920763402) (lf 1008892084880932892) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35737953542185) (lf 7674638242969750470664) (lf 35737953542185) (lf 35737953542185)) (node (lf 17114603727) (lf 7231952427191074488352) (lf 17114603727) (lf 17114603727)) (lf 3244363)) (node (node (lf 3422871587) (lf 94562832351276) (lf 3422871587) (lf 3422871587)) (node (lf 4362592305) (lf 6125057699778824273932) (lf 4362592305) (lf 4362592305)) (node (lf 16711999717) (lf 7674674288259443916838) (lf 16711999717) (lf 16711999717)) (lf 12080734260)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16643981323) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88255274414891845003001860) (lf 1035926877187342388) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 42336097181763) (lf 7010591487311040937996) (lf 42336097181763) (lf 42336097181763)) (node (lf 69826438291535) (lf 7305793452179133595690) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1269899) (lf 139648446742556) (lf 1269899) (lf 1269899)) (node (lf 97318390292645) (lf 1035940071326974024) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082885) (lf 7453277320681902964756) (lf 114912724082885) (lf 114912724082885)) (lf 3195139)) (node (node (lf 1204243) (lf 116561923440716) (lf 1204243) (lf 1204243)) (node (lf 101716973740181) (lf 6272586614173472079880) (lf 101716973740181) (lf 101716973740181)) (node (lf 1777875) (lf 7305658335394219212826) (lf 1777875) (lf 1777875)) (lf 3326251)) (node (node (lf 10805813403) (lf 819754091852234792) (lf 10805813403) (lf 10805813403)) (node (lf 12550824091) (lf 7969903241739952013320) (lf 12550824091) (lf 12550824091)) (node (lf 7181492323) (lf 7453232293481722200100) (lf 7181492323) (lf 7181492323)) (lf 3473755))) (node (node (node (lf 1089541) (lf 126453166161960) (lf 1089541) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 9150422830154240180278) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1026937276964839618) (lf 7674521155976508391444) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 140203773452463) (lf 7969930285327948841008) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7527046286980976582794) (lf 116559775957036) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3154468903) (lf 9371954912317672259668) (lf 3154468903) (lf 3154468903)) (node (lf 14027448523) (lf 8781559987581718446100) (lf 14027448523) (lf 14027448523)) (lf 3260685)) (node (node (lf 46731190509587) (lf 136354475212896) (lf 46731190509587) (lf 46731190509587)) (node (lf 93696104730989123407855654) (lf 6125057697579801018376) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1777753) (lf 7231979445490303877146) (lf 1777753) (lf 1777753)) (lf 3506485)) (node (node (lf 10805829783) (lf 125351036977192) (lf 10805829783) (lf 10805829783)) (node (lf 35738356244511) (lf 7969660049559096819724) (lf 35738356244511) (lf 35738356244511)) (node (lf 1603336999258325028) (lf 7231952429390097743908) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3162479))) (node (node (node (lf 11074117765) (lf 123151745286155) (lf 11074117765) (lf 11074117765)) (node (lf 31339370061861) (lf 1144016568389730362) (lf 31339370061861) (lf 31339370061861)) (node (lf 48933166964805) (lf 6051252713483388846100) (lf 48933166964805) (lf 48933166964805)) (node (lf 1728691) (lf 8781587028970692018232) (lf 1728691) (lf 1728691))) (node (node (lf 1302667) (lf 136351522422836) (lf 1302667) (lf 1302667)) (node (lf 8781505959783715651750) (lf 6493884492663606050824) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12396644407632368042000) (lf 7674593214670058078230) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 3227927)) (node (node (lf 1252017190627065862) (lf 1116978477548240924) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 9076653869361651925158) (lf 7453232278088559411208) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 190221619183642) (lf 7453223284083444187168) (lf 190221619183642) (lf 190221619183642)) (lf 3178821)) (node (node (lf 87046201075363972919820304) (lf 1144050653250650152) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 140200551866543) (lf 7969687071156861091852) (lf 140200551866543) (lf 140200551866543)) (node (lf 16577781959) (lf 6789167522324991524902) (lf 16577781959) (lf 16577781959)) (lf 85771235328007))) (node (node (node (lf 9740061023700435124228) (lf 1117019160485757030) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 129205167055019) (lf 1035947767908483136) (lf 129205167055019) (lf 129205167055019)) (node (lf 120410416455883) (lf 7969732111551181389844) (lf 120410416455883) (lf 120410416455883)) (lf 16712130777)) (node (node (lf 3288473609) (lf 589888) (lf 3288473609) (lf 3288473609)) (node (lf 12282405043) (lf 7305577260705321746440) (lf 12282405043) (lf 12282405043)) (node (lf 14698569923) (lf 7969885235038023893014) (lf 14698569923) (lf 14698569923)) (lf 3244321)) (node (node (lf 120409073901723) (lf 954848888547246108) (lf 120409073901723) (lf 120409073901723)) (node (lf 136901614297269) (lf 7231952413996934955016) (lf 136901614297269) (lf 136901614297269)) (node (lf 1794207) (lf 7305766425083811184672) (lf 1794207) (lf 1794207)) (lf 3178833)) (node (node (lf 12013838499) (lf 1035922479140831276) (lf 12013838499) (lf 12013838499)) (node (lf 1597507) (lf 7305649320498383061004) (lf 1597507) (lf 1597507)) (node (lf 1925227) (lf 7674701309857208188966) (lf 1925227) (lf 1925227)) (lf 1105984)))) (node (node (node (node (lf 1335429) (lf 1144000076588236828) (lf 1335429) (lf 1335429)) (node (lf 1026915284114751620) (lf 954862082686779444) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 55531042054213) (lf 7969822179145682452492) (lf 55531042054213) (lf 55531042054213)) (node (lf 110621361574202983892762670) (lf 7305739412282139934768) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 80999653353768227677749252) (lf 12482723880) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 95119232770189) (lf 1144034160575987784) (lf 95119232770189) (lf 95119232770189)) (node (lf 114362968260804) (lf 7305739396888977145876) (lf 114362968260804) (lf 114362968260804)) (lf 3318163)) (node (node (lf 10134659219) (lf 125358553464916) (lf 10134659219) (lf 10134659219)) (node (lf 101716973625493) (lf 7969687068957837836296) (lf 101716973625493) (lf 101716973625493)) (node (lf 2023641) (lf 7305676349792728727578) (lf 2023641) (lf 2023641)) (lf 3506477)) (node (node (lf 10805813397) (lf 1116991671687872552) (lf 10805813397) (lf 10805813397)) (node (lf 105015911211163) (lf 5682263784414951669772) (lf 105015911211163) (lf 105015911211163)) (node (lf 15369789635) (lf 7010528450110397169700) (lf 15369789635) (lf 15369789635)) (lf 3514795))) (node (node (node (lf 4630585349) (lf 94567328710700) (lf 4630585349) (lf 4630585349)) (node (lf 127005875364007) (lf 1144014369366474806) (lf 127005875364007) (lf 127005875364007)) (node (lf 1026937276964839556) (lf 6051225691885624573972) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16040730801) (lf 7969849224932702535736) (lf 16040730801) (lf 16040730801))) (node (node (lf 253963) (lf 126455380754476) (lf 253963) (lf 253963)) (node (lf 7449468967) (lf 8486529217773582450784) (lf 7449468967) (lf 7449468967)) (node (lf 13893198023) (lf 7305604289999667413014) (lf 13893198023) (lf 13893198023)) (lf 3211535)) (node (node (lf 10182981059645083369476) (lf 139653278580836) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 105015777091751) (lf 7231862342004387381256) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769417) (lf 7969876230037792391194) (lf 66526963769417) (lf 66526963769417)) (lf 3522871)) (node (node (lf 12819095707) (lf 139646432968744) (lf 12819095707) (lf 12819095707)) (node (lf 69823350956063) (lf 6789077436038792790028) (lf 69823350956063) (lf 69823350956063)) (node (lf 15369543845) (lf 7969822192339821985828) (lf 15369543845) (lf 15369543845)) (lf 3342703))) (node (node (node (lf 13221798021) (lf 136347495432203) (lf 13221798021) (lf 13221798021)) (node (lf 10920724719606218145828) (lf 125351037042752) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 48933166964745) (lf 6789122476433113088020) (lf 48933166964745) (lf 48933166964745)) (node (lf 17114800375) (lf 7969885257028256448574) (lf 17114800375) (lf 17114800375))) (node (node (lf 1433735) (lf 116560447045686) (lf 1433735) (lf 1433735)) (node (lf 91880723694654925561987088) (lf 7453115184498247565320) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 123709085556881) (lf 7305703369191469744150) (lf 123709085556881) (lf 123709085556881)) (lf 3162395)) (node (node (lf 12282224791) (lf 774704902110019612) (lf 12282224791) (lf 12282224791)) (node (lf 9076653868811560468630) (lf 6494019600652427411464) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14698504347) (lf 6789149504627947126816) (lf 14698504347) (lf 14698504347)) (lf 3211591)) (node (node (lf 123156108132508) (lf 8264952087519248678956) (lf 123156108132508) (lf 123156108132508)) (node (lf 1144019321196298414) (lf 6272613637970259607564) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 131407143526567) (lf 7305703377987562766374) (lf 131407143526567) (lf 131407143526567)) (lf 10470088732))) (node (node (node (lf 79174032212100) (lf 94568469331996) (lf 79174032212100) (lf 79174032212100)) (node (lf 8633913991695816810634) (lf 1035951066443415616) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 129207314768067) (lf 7231871355800711905300) (lf 129207314768067) (lf 129207314768067)) (lf 17114783983)) (node (node (lf 5436219409) (lf 15301640256) (lf 5436219409) (lf 5436219409)) (node (lf 12550856883) (lf 8781316786604770230280) (lf 12550856883) (lf 12550856883)) (node (lf 1531272257522516036) (lf 6272613645666841002010) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3211559)) (node (node (lf 8043618172539944263818) (lf 9150611967044938924060) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 16644513974) (lf 7969822176946659196936) (lf 16644513974) (lf 16644513974)) (node (lf 1843297) (lf 7969876233336327274528) (lf 1843297) (lf 1843297)) (lf 3293521)) (node (node (lf 15235080355) (lf 1144008871808401452) (lf 15235080355) (lf 15235080355)) (node (lf 5570617411) (lf 6789149493632830849036) (lf 5570617411) (lf 5570617411)) (node (lf 131407411962059) (lf 7969876236634862157862) (lf 131407411962059) (lf 131407411962059)) (lf 1138760))))))
set_option maxRecDepth 524288 in
private def p30819 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x94412a8b6c8ee71d443b946df8f9a1b7a382c08d01e20a34021809e8d3b005c34e87048d7b03ec0498f470b023c0435e4fd5823205527e9c09703823e4a7e8c1f31f9f0b4c7e0c06f1f813f360db80e89f9707cc10f4f559eaa09ba73fc0991cfd3f2616786389f8f12ec32146c38d1225d2065c6c301953d1e2558f469df301340358ef89f8b044c25c80e89f27044c78ac4bb01d11b5e78a80a28113014c04446cf8f761b3a360c0630196018c36087c70dae3e4c0aa4fc387da074a7e0c5d504853efe0488f489f7b1d743524f0781963c1c35e4fbb80c6024c34f8f9e9f730ff47ca4f199e32032a770c2b71dc13ede3af876d8f9e1db27dac099058603a2242c09b09093ece17480e89e37032c78d81568ec3032c35e86c10f9a1f1c352876100f2001c2224489813612227d8c06f058a03a27d7c463099d3eb603e8f4b9e9607627d4c1b1011e3ea27d5c3311de93ea608e8fa786623d227cecf9d09113e9624584d09f4700e405146c581961b143ce87bd0c393e7e255806307fa3e7a7d0c0631f3f11742234f9b9f36032a7cec02701d13e6e36086a900f51b1e36380ca9f33142c2a74f9780c6055a7cac5f908e53e4e19282409f231aa43bd4f8f8d7a032a7c6c28505c13b8e77182329e773cec3824f8b80c6093c01e80769f131aa43934f8781ea094c1588ef49f0b1a440ea4f8387da0b9277ac0631e561e7438282310022001477a4f2b80c61ab436d8f2a9e333c6411a474d8f761d327c0c28505d53dfe78e86e29e07005c0658f030d2d1c563ce87148ecf1d443b34f159e2a032a7bec057053e07d410d46bf8d7e032a782c38501963c140b74f7b9e96074a787c1f31e1d3de635486b484d30e141344f778d1a2a9276ac06f1da93dd604882689ee7018c07a81ab03a6055478e86f69ee31e043a886ba9edf1c5479dc79d0d710a9604a8105054a3cea7b6c3b91e893dae46a89230272224a34ec79d0d393da616282409dab0b1476a4ac78d222b1a7b3c6c501953d96178830e9ec70bc41c44f6185e20c327afc1bf07cd1b2e36587cf0d4d3d7625e80e89eb713242be46a182021a8276dc0d101ae3b6a772c06d03863b927acc31f04353d5e08481da9e8b0bc47a24f5581963c0c387470d8f9a1c327a9c05101093d46035810d010d3d3e2c385349e9b07b42e282368e031f1c3804f4b8dee1aa63e386a89e7f019c1298f3e9e93019478b4f4781fe032a7a2c30d1d8e0e223a0c7d30e813d0e0888f418b1a078a79fc03b00ed1ace3e786b29e7b1c8c1704ee98b66192c77487a09e77015c0584f2f8122019c0f68f2f04d61bfc79cc7cf0e1d3c6678c87009e6f019c7974f358352061c06580a11e2b1af43e686b08dfb03c414682e08d43025402680b08d3f1d9c06586a10d8d1a5637e87050d2a1a7c35287651e293cce36080ca9e2b3c5403d4f318f8e1d82797c1ed04653cb60ce81da8d37019407b825d01961af436086950d361a9436b8f2b80ee000c0aa4f2980a23a3a793c09f05be1acc792c7cf0e4901fe027807e9e47013c74b4f21813612dc0744f1f9e36032a78bcf1701953c763e386d69e371b5c78cc7c70d813c5e3618ea302a91cae34f872a9e2b001c22346d38f9a1b4a789c065007a03d4788c0771dbb032c76e86a49e1f0b44037833f04811b963dd86e49de33bc437e4f0d835e0552785c2d106b53c263e686fc8dc31f3c3704f078d2a1ddc268475d8f9a1d72782c6e11e071f3c35f4f018d2a3bfe37981d49dfb074c0658edd0de505fe04b817e9df703441754ef9820201fa77bc11f02c11b6636c87bb0e053bd60aa80771de71b4c778c7cd0d493bbe0e9813b1ddb1bd4775c7cf0d953ba63e987c2844702641114e9f81363a7a773c69f0e093b961a081609dc71c14065869f0d89088e166827e843b087400f82228303025c0c04ee183da08c20c0c12703013b7e16f872381961c8c76ec7cd0d793b6e02a80b09db3034406983e69daf01bc1688ed583e60902769c06f05a207cc1214ed1804200cc10d4ecf80a602021f0c09703010f7e1f080e307bd1cfe07283e28c5318a434246a38d461cfa763cec70e813b362a4867a83ff07f40ff86589d9702a425347d182d20632398c7d10e613b260fb80349d8f1f4c397450189ce14023e2c7c50c951e163e587849d8b197c3424799825a19623a3c55707121e643cf87468f271f4c3c94ec3821e0baa760cebd0cb13afe37687338f961cca75ec02f006216b275dc203059e09f275cc2cd04f53ade165827c9d6b11f424f4eb3803a00c421c4eb183ea0a7413d4eaf8a6214a4098408580d60212745c40b1d153ab604d84bf08161222755c11f02913aa637e87cd0e451d263e687489d4f01c433684529d4b1d8c751c7bb0db13a8622985d78b9a175c32c41f981b6038401a41f783ee07e432c4e9f8982122274ec1091d3706dc0ed4e99899203a274bc1091d1d3a5608f814a83cb033c06e81e083bf079406881de93f727ec1d38a549d27197c33d4e9180d6042c0414e8f80d6020a746c75d0f9a1dda745c09b097e1202740c09b080a3a02744c4b91d0f01c420184529d0b06ec2c584bb0af93a0e03584b908a50206035810d01013a0624b84b7090139fe167827e9cfb07ec13d47a38fa21e8a73dc12f02f939e627684ef006939de0fd82cb049139d6115836904bd) (ReplayFast.packedGroup 6 0x23c04681d1031d42ee25d84e301d13d7e166839f1ebd42e603387651e623b9c799800d046542de04984b30f3d42d604a810301d142ce02c80b2a1630e141e750af890a122420284a6863f0c7c02d8220a09b044482650ad8d661d7a855c4471f7a01ea854c1bb02223c52853c04100ca03bc85287c70da61ac2852c18b013d428e15983ed078d42862d18606a13f0acc1f68f670e9e0f1a84ec0f1092201140514e2f807e11642238e2b9f7a01e25f4cb2f1c6611947154b2f88b2117c7174adf95be2cbc0768be895bf03d40778adea13701340595099812e15bc2b380e9004605f284bc1bd024e05ea84ac55d1cf5424e3348684a06b027c81a81d4a12304b417c817aa11f042c044508d837a0582845c1b306620552844c3ad0439421e07980450926028a3c8c1ab0232055c2a187910db93e567ca86da9fd3042c04345e38b563fa22eec5dd0bc61962823d04703b51036207840d0cb142163b384449e0b024415c8f04a1070eb40a54f5581220ae41c28f54a1033ce4137507f86620464770907d8db2055283dc4b908a541e6274850ca0ef0b1c1755075858e3b0a74dc10f1d353bc60f48f8b1de208c2839c06d038603a2838c58b03c541be01c8463092641b603c906b9ef20282834c46700f21abc3c084d4a0cf17cc1c05065838a0582831c325074e0f72830c49309a1417e1d481daa0bb00747474eff8da63bfa82dc1c3058e0d041ee50598c46182a82bc3a907c53f1615b81ed0122019c7998f670e021c547e24fcd80da3f3282ac0e303b5414e15d8f32a0a30bac827c0e709c941362c581e0a097071c1ee5049870a06c40b75047875e0baa822c2c7038e3e4a821c1c71d3141062c084cea07f0fe422246258c4a03a281ecf3720771c1c81cc7510c3140de0ea80a1206b1acc37a50339f5a10f21a8c3510692196274cc2d51d3140c62ce860ca05f027c09d902d8d9a1ad2815c6df02e140a62de8658a00f401c09d50279e3a055a7b7c0fb031601047b7502585e20e1a811c4930141408619283dc9edf0a247b7501f8cf20dfa80ec0330441406e7c281d2a03316040ea4315862a088280bc4b909c94056192837aa02700cc21d500d8f3e1b1c352876720194046233807ca01f07dc10f500d80f6402e0038444a0133d1409d50078da61b22802c79f1dfd400e27e813ca003068c0584fff82ae3dfc0b84ffd8f1e186a7fdc1ed1e121c347e2c2311f8a09ba7fcc52d1d413fde354807a9f4703dc2338fa289a71e7c2694ff587f2111a7f9c777099d3f8e34182d507c93f562df843c9f8b0c947ddc38307b93ee6083849d01693ebe201843c9edf027c7b7826a9f5b102420386589f5301dc7798f0c9f4712bc2684fa1809e3a3a793c2b1049603c4021828d1e4d3e5e08884e49f2b1cac1704f8f80ae3f8a7c3c67106ad0d760d080b086ab0d54328835c8d8301bc3604f8380c63eb2793c08d1e4d1b5e04686d69dc7019c7714f1980ce3c6279ac0ef1e693a860388ea09eb312c47dd469580d21a52789c1ab1e2509a604882689e9b03e47d74f2f85663e0a3e9c0931f291f3e0498fb88f9b0af47d447cb80d23d323e3c1ab1fa9020e03880828f8b01c47e247c383563e5a3e0c1ab1f0d1efe2568fa08f7b02347d147bb856e3cba3dbc05b1eb101ee031807a80ef018c03b407980c601e203ec06300f905be047816e8463019c11840a3811a028a052c08d014909ae048826a82e3023c0b84173811e05ca224c0690891111e0348446813f023404f4471812611c2222c06908891136034844c889701a4225423780ce08da119c067046508d6033823482af01940ab415980ca05620adc06502b50556032815488df024c23740a1811a0282137c09104dd11ce049847284db0244136407f80da01fa3dac7cb0f891e963e587a4802f1f1c00b478d8f8e1e32366c7c70d991e7e3e68f8e8d271f34349476b8f9a1eda3aac7cd0ed51ce63aa87388e431d54390470b8eaa1c2a378c7550de11e1e3cf87868eeb1e7c3ba46ef8f3e1bba3d9c7c10f691ebe3e087ae8f4f1f043d3464b8fa6192a3d6c7d30f651e763e987ac8ea31d443df47918ea21e423c0c7510f011d6e3a8875a8f1f1e743de47598f761e3a37cc7bb0df11a5e3e786968df71f3c3ac46998f9e1bea325c7c30c95005e34c80168d2f1a5c00b46938d26005a7bdc0f500c63dea7f8c38503620ae41e34ee180ce3b82786c11d00ca3c327f5c1a91fd53da60378f689d9b198c7664ebb81323aea75bc0991d6d3ae604c8eb89d63026475844818136120205ac0950169090603782408907026c24144878136121a124c06f049109160378244848701bc121424780de091a141c099050509ee04c827a84fb026413e427f813209fa73ec0991cf90a0604c828088a701c4229416180da0582043c06b010d02ce04a80b28163025405840b7812a02da73dc0971cf505f604b817c82f7025c0bd4fef821a3ca274bc0531d2d39de0378e769ef73dec03b4fed836e3bde0368ef69fd7023c08d818502dd3eb62c084671f593fa62d480349fcf1cd438ec7c10e393f961298f829e7f03dc79f4fe38342040c04a82a901613f8603681b702c13c9615980fb07da0b7a387cf250e1d3f7e0dd81da9fbb16fc21d44d38eee134a7edc58d03bd3f662c481dc9faf15f47a3c4f10ac51d3e3ce874e9e03)) (q (ReplayFast.packedGroup 6 0x184012809307fa1dc42fb85f904fa30cc5d38c8b18b600e407682530356488e03b86a923514886725921f88b239127eac02700323f528ecd1d723b14746038806f1bd619048e84e119c220a2470f502d831640b2683d21f1a0e06245f3521f831606145e8521d830606840508c28a4371b4c0aa521988fa181a90bc0af094d48561fe846ea42706bc897521181ba008c0be920f87520f82906c0df01ba0f92905c06f00d62d6c0308b9b23de0afc3624b15841e3d82568cacf15d22b2c0c38ae6959f2b3c568818916292b3e0c58185159d40b6050902d02794826035806d161206bc0d58b191652065c0f25207857e0ac45c0863d16cd48168ff8b78a407005400290aaa403164c2d851ff88ba118c72151fd80e247f422e8463194947f6038806b15ee115457a51fb8be610f2856d0ad014147e67c586a5045e1e7a8e9c66506ee474a717c3f91c5d47de038806f00d62d548facd9504b2377a8f9c07100de01ac22d846716a947c6125824f16e1435686a90dca3df01c40358b9b0b8a2e4a8f6c07100da13a429a4b1380e201b40358b0d16062c4c58391eb8b8a47a61258834a3cf008c00c814b23cb0eb40a7507da0fa08da8f1d1dd1011478614b82eaa3bf1e247b251dd8d221fda8edc0dd019e078a8ecc06f00d62d3c6ed82591b21475e129824f1b4d475612987e2a3a701bc03682f706b51fb63f687e306de1fda8e8c07100d62de41298e1ea39f00640128221239b0eac10f4ddd96a609746ee51cb8d561d8c22e8445000e01e2851c1ad214547261588ee28d2b1a5411951c78ca6195c10251c58506470e1d3827ca3830fe422b8444a37f07a48dec2bf046546ee286814e9fef3fdc3bd51b980a602128dbc021004e00b40198e790a2107e60fc8452898f131c22951b58bb644ea8d9c49b2363101424051af8aea0f9a77ec1ad07d63bf28d6c11b031205c28d5c66b0d0946a615a80f11e6515762ae83e0a34f07fc120477188e218643c78770a34b040c0ca80b0a34713cc2098658a343157c745519f856e08da8cec1b302a9466e0d7811d030a3ffa16ec0690b8a024c2fc81ed05ba40ee81d823285bb0b7481cc26b20721c5a16ec2dd22c7458c30c51998332054a8cbc6590f67130c2ff841309051e5e3d98796a32b1eb4397519391a2223c09c891ea323009c00c858f09ba10ea8c7c7df100604e43f6518d80de090c01580e8a31713a48c4c6710cb1461e0278084a30b06e4880477588fa129224ac5930b6212543ba87a8a30700d473c850f0282076a8c0c5950f421eb42fd517f841a0b6c14a4e499c922e0422c8e4ea2fb2d3c6f484591bd545ee6eb8ded0bf237ca8bcc5950b66435686a87aaa2ef03b401c86d6a2eb33746ed83311c3537962fc8de49b270ca46c951738136025425146298cce18a28b8c20d0b7145be1fe8f02a2db152c8a9516b97960a2c6874c4798be311c0c38baaa2d316cc8b3c7a70e6945962a390caa2c71e3c7b34da998ae061c5d14c1185160a1c6084bf597ea0a246d4515f8136025426e84a29c2b08346304dd98b2a099c2fe48058a92432a3f7c09b012e457a3f0c7e10fde04e44024cdb84ce11b470a8cdb066237628b0c30f0f131ce43c4515f89d6158a8aec03900ed456e2e58658a297083486e4c618b2a16ca5f1c09b013241625e6cbe31799308e651818918452f8e8a58c6103122f8a5e6cbcd1a0545666808bcb0316311a8abc09b012e3d1a8aac03900f23de43de51538cc619ea5eac18b030a2f528a8cc1f030e35d28a7c6230c8545365f981871a1d2f36624818b1799452e0c28187175945260c48beca28f0b2c0fd8242a28b3bcc0aa5143858a44ea8a0c05901690e1e3a08386a27f08041018658a27b02441578f66a27707cc1215139a1b244de1d780b2a26b12c41fe844d1f6e11ca349c06703d21a4a899c4b307fa44c62e2844c88971714225512f823a3c6a896c0f101f62b42895c1bf073e05ea894c5f704f9449e08781b901d144960879123837603a2890c2c3052e447e0fa827aa23b06e4883511b823a06bc7a4511989e614bc2078658a22f16542db511580be40ca875c48f091a2eba82fd0eb0372417a715ce2b08891b2e09d86cb00f1444e08881031769444615882b51911443e01c848f0141443622e844aa1d706e41ee90eb01a6078a885c5f908e1442637286b7014105be0d7811d02dd441e16383dca20b3de404f50038092400a881c5f90c35440604c82cd01d143fe3048eaca1f3119427e90f900f143f6096839d07c215d41ef50fb823204745cf50f98d9604f287bc2a9043543d609683e09e37019478d50f3823206240d7816f1efe055a878c28903da3dd2877c05f006943b60f5828b1ee943ae2b583dea1d31694873c66f0cb11c3e15782df0e1e3dd2872c2af03d60a1c135443f897e10fa78fc1ab1e3e056a871c1bf073e0b341ee50e1873e3ae286fc66506ee19ea86ec5930b651e763ce87a09dd3164c7744153824205ea0a6c153003a053286dc4eb0a1910fe2058452886f10dc010843ea1b3041c05a50d780b2126c2028438a1ab1ce418650d389d6143a868c4eb0a250e2e1dc838aa19f19c41ac50cd89d21442865c4e90a1d432617b8322a18f10bc2e04ec79d8e3d92862c59d0c0d430e16683e29f670b9c7d950c18c6203a285fc2f1071942f60fa827c831f) (ReplayFast.packedGroup 6 0x309490683dd0072159c1c880770902385c3528e610bf23fea571c63b0c8201c4037802517d2377c6b58e35063e464407a82bf063a36b42f9824f202a3bc256fcad701ee01c40378d95180200f414687bd1ef201da56bc2d904a647da3dbc54d23c607c43db8ad315ab163c0118019063a067c0a44ad380e201ac5bc8b7f08b62df23dbd1e30f6e15ac8b68ade8f6f478c0f8854d23ba2bcc3db4877963a0e9c0bd47b795fe01c403587b710ee2bec56e845715b521de038806f00d6009c00c802508762bec56e8ad50c8218ec18f85ed15ae2b8c8f58ad28f6f2bfc2c5807100de01b40358061004e006404687b716aa2c1459284570c8218ec0778b53169a2d7418e843b056a12d42f990151e3d1ede57f858b00e201ac0138019004a1edc21d85af10ee2cb4077831f0c822d045b581e90086092c14682b1042a0b8443cc6990e4921de00c80270876162c012831f0c8218ec2f685f316262cd443b856b0d0e21e259ac08d00d6018422185c5166a2dcc5a481ab01de0ac4125828d1e791ede2c5807100d6190431d8c6d063a1edc5c385c517191ede038806b08ae1edc5b54c6d8b1601c403586410c760c746368b6908ae2daa636c09d011a01c4036806b00c20ac489687b7170e2c2c5958b8d035612d478d8c79002611323dbc06b013a44b4038806d004a115c0228b0d165a06ac6369035050a0a343db8b4098db0374038806b004600640c1818702a22c7484a850c95ff162c038806f00da01ac0308b9316222d6c59981ab15f62b8404680ef15fe2e2c1fc86410c762dc48f78b9b056212d461bcf331e62113257fc06b00de2d6c0138019004a10ec18f86410c7617b45a38b7123de47a257dc0cf003244e257cc0cf0032400257bc24b23912bce26e91e295db008c00c8ae9875e0522572c0df019e0baa2a6c1f123c6479c2a6886d902a1a3c3fb48419af611746be482f80e201bc70191f31c010cbe6e684671b9507c68f181f100e201ac57b832f195e119c0388cb1193e19e43eec8150ad6210219ac24f0fc50cbe035807103e22bdc19a8587196211941978ca48ee3127489c432f80e2162c6328027003245942b284392422127462681a5065e2ec219ad1dd03e201ac0388af700de3204320882f192907c60f8845923ba0cd43b887dc905f094c41747dd88b2117465487dd18ea21ae2df91ce8fbb01bc642824f105d0cd60f8845908be117419a469f875205f219ad16500de01b42b28335186e32146548cb91faa162463a921118d2314407a811d1f163bcc3e14335804e00642c3858b195631ac21c849d24222edc0d28c53065f061c3ef41f180d60cbc8f1854b15fa116c22b81f115f60cd457a432fa3ba01ac197845b08ae2bec57a81f110120cd60358061004e00642b2916518f63a047ea843915d22be4575848b093a484404984b1159631b4573432f80d601bc576806d15ca2bf428b851f065e15ac2b28c7b0b0e2ba457d81ab01fa12b40f8921115ce023c08e87cd1e922bcc192920c865f01ac57e806f15da01b457280610fba21b434f8afb23fa12b46418c7f065e2bfc19a85c30c7a2bbc035806f15da20bc2fa824b0b7e2baa19ac7dd066a21aa63fc0dd019e01ac07e8c7e990701b40358ae501ba033c0d58c7f83c62ba219ac06b03e201bc576806d15ca0184197833515fe0bb48ad41f180d601bc57682bf05622bfc31e8aee83df07c40f7864a866b3ccc798844d002610041ff8f49066a31fa197c5c5057e3ccc798844d002610041ff8f49066a0cbc63fc6750c961f2263dc5890b162bf422d8afa98f31d8c7988ea31e66002c0ab469f81c2033c272806b00de2bb40368ae500e22bdc030854f09d2476c2898ae9092e12740d58af91596024c25880ef0c8218ec5778aff22221a7c8994c6d80863cd2633c6530c9a14d262ec08f1e69316e18e8380842f07a4158803d01ea1f0403b832f0d4a1a9c1878f090d32085c900823298770af47d5431f8b7e0c7a61acc35049e096470286411bc530d66cd8dd104a619046d94c338cda47b256fc81510831a1c40c477181c2033c272848b0c8218ec0378019004a210463f8cad192612d456f8771194e12645d783a9074e0e9404681e5186a0a3410d8c728ee301bc63f85c5057e12d407080cf09ca122c06f802507fa1dc42fb85f92386323256fc06f18fe32b42e282bf096a122c06f802515be329c1fe87710bee17e41418c8c95bf01bc63f86411926094c07b8cad057e122c06f802509322ebc0468c3b04f632341448f371e761ef2420c48b0c82125c24e8c331082316c5d98cb7011a12d456f4c5b9866024c2588adf9876476c56f4c3b81ba033c0308023050a0ebc0bd81e1186a31745d48c9b188a00e415f8f34986b01b403080f704a60ac479e82e10e4a1acc3de8c31974206ac5ce484181ba033c037806d00c2008c63d8c3119062e9407b9111096200e44208285075e1b5c0bd81e1035e06ac67e484180de322464180df004a09ec3058c79051217e44204c3381ba033c037806d00c20ea41d381e115be316463d8c3119062e9407a81ab2222024c25880390dae3cd41448c41073231e256fc06d00c22b7c61d8c9b18da32dc5dc80f704a60ac40d58093096200e47884adf80da01ac03084b518662b7c6338c35192e2ecc0d58253011a00e49114c338b8a0afc25a80df00da))) (q (q (ReplayFast.packedGroup 6 0x10e421e8d55091616bc0f480a1042a2f9c142828701622d8c6b34add89f604f243bc07100460ac415e82b71c5244ac70547dda3c621dc2c7854b0fb921de1e781f101c2037c06e80cf00e201bc036802310ee06ac0d481ad19aa32fc676921107260f8c0bd8567033613942458b8e90ef0384067887709ca122c1e781f101ea00ec06f80dd00e201bc0368061003200946018add0c822e3c66a8deb1802377c0c58aed15be074c35a831b07da3c7410d8df520c61f1a5c7c64100e201b462d91d104a6093c56b8c1319be2e3c8e7831b050a17cc80a90a698b703d401d80df01ba01c4036806100ee1a9435386ad0da61b7c359872b15da2f0460987c71e5e0c9461083dd07260e0c7f58bd0971f01c45c78ae51b59300e1e78af90fc647446418ad795ae01c48fb8b95849e36b243bc0cf003221dc6018add879e07c407a803b0dee1aa403b86f50d6601c456e90a5050a47445728b8f15ae47dc7c58dac971f0064012831b04352b76038806f18023cfc3208c1290ef15fc1e781f101ea037c06e80cf00e2008c0ea81d90306062c43b8d0702f60e9c1c98c2107da0bac60948778306033c00c80b3093a12640678183003202c40c280f500760374038806f00da018401182a105520e9c0bd8d411a22347c69e8d17197e0fec7c58119163a1a9a1e7c07100d607c4067801916f20f3c59691e3171e2e4443b80ef18062b7243bc57f10ed2e3e2bf8c8895db062c5764b83819e006414f80b096c70ea413d4b1d812207b434b4aed81de02821e7c07100d60f3c5768b92879f01ac0388c9509f614e427e8b8719260f3c035807101ba008c64b8809163a15940be43cf80d601c40368b0d023201bc5aa80e101be03740118c8d02ae1b5436d8f390e9e3b9c5c78b1d02f6322c1c1839917062d8c15e8331079e07b413782370cfa184c2fb85c30c722e525c7c06b00e201b4586811902ae1b5477586b3004e006421c848b00de2d54067808f19362b7486b849d01622e3c5c882a1054e12ac5b58c5b01fe44ba64dc119008243cc0c480a502760e0c142830b0761324e64a84fb004e0064038806b09fa2e1c21c848b0a7201b4586811901be060c64d8add0082329c0cb8b1d035e0ebc0ab86d50d6602840788c92994f01ac0388add165a03bc43b4c9b804e006421c806f00e201ac5aa806d161a435c24e80af171e2e4404984ab15f22dac15880ff1e3606ac0d78b2d234a2c7264bc06b00e22cb40c287de992b14dc09990cb1005324e7618b6a991703740118c8a991b01ac038806d161a037401181b3035e2e0c58e8c8b832e0e4c0bd4aed8cf203740678aed03b5322607e887780d601c40368b0d035604640378b5501be0374030887703aa1bdc37a8f1d0dc21f1c845832517060f741c183931fd62c7243bc07100d6062c56e80dd019e01c403580230032060c0c28877016132160c5903699070064012831b21ed320602080ef205931fe2a784e90a252cae5958b3108aa2cb263dd12b1631316e1588c5a98eb01b40358b0b18db11545874c5b856e2d7a601c4dd22712cd619887c0965f0a340514b1387520f7257fc6411c392be606f80cf054e0baa579c5bf043d2bb61d6838095d316348ed4ae395a62de42328e4295a7117c22b8b76904303dc12982b10f6f1e7c78d86a5000601da2a6c07115a60c7e18f845f08ba395218fce4d042f119c72541f183e2478c2a687b7042e117422f831f0c82208256ac02300320eac574431f8f6e085c22f845d03e2478c2a6831f10432b5472a431fa3c615343db821708be116406f80dd00de01b42c5831f1afe33cc6ff8b2f01ea06ac3e0825305623eac1928e5d241a0f743418393072239b469f8e19096a1714047833583da3b8a18fc1f10a9a1edc10b845f00de01b4012833519d6338c66c831d063e094c6688aed15f22f0c1468820866b07c48f1854d0f6e085c22f858b23ba037403780270032009419a8e251bc635b418e831f01ea06ac6d9803d049e07a47c586a50d4e1aac38686990df207545718285074e08548cc85af1a5610ec0c3849d18292b8e0c1806f1bc62be41d88c150706061c69583991c1a0adc876433583e2478c2a687b7042e117c2c591dd00de009407b83351be2359418f81ab1b3600f412c80770d561be40ea81d907da37e457183a707262be468c818718052b8e06f80dd00de46641ee8d19064a3ea219ac54d0f6e085c12982b115e60cd241ac21106261da68b385b8866b117c0138019087618ec2f685bf106a1f6422185c51b163c4c6e9421783e2478c2a687b700e2009410b882f0ed211942338e631c960c7c19a8dca8ed301c456a8e4c88d30adc79b42178f6e15340388ae323c6162c6c280f500de380c8ee82171cca00fc234807704a619045f4446980da01c467b858b1b0a06ac07a806f1c06038406f80dd019e018401386a50d561be40ea81d90306190471982b10f820fb41928e5f07ca3f8c2b390991ce6351485b81871cde30a424c8480842f1534036807115c633dc8f181f10f6e162c6c2806f1c0639342658025082a0c7c2348dcd0ed2093c3d187310c82085c7194ae395c647443f14afb849e3bc2571c7b708ca478c0f8854d0b162b8c57d91910be6316a57dc0f70c7613742c580e101be0374038806f00da009c6bd8cef1bf6399c3e0833104a60ac457d83251cb2) (ReplayFast.packedGroup 6 0x1bc5ad80df01ba033c1928331170a0f741f2867d1fc6009484c8b1f011e15340d7831f16e1153606f80cf079f0e9c175431f81fe482a012c1f100d603845cc8025042908b6037806b16b60ac415f8b710c7a2e6a070c0e1019e07c42c584e5091601ac08c80df01ba07840c181a115c2010411686d50d660294050828501e20bac5b8422d80d601bc5ad908b02ae089e5c281af19162c7a012c183095a01bc0358b5b0232037c06e8061004a06840cb83af07522b8458f827b011a03cc0d78b65056e3c1488d90211709079611381e516c61532113c22d00d607945be8215095a07c40368b09023201bc5a780df01ba033c0308b290faa06ac07e91dd10120c7c78e908b0f8e2dd4192822701961be40ea8183030a0f9484c8b18844f01ac0378b4f044e1f8a18fc06b00da2c240d5806f169e018401186f71e66075415e82b7030606145ba8c7b16c10796116831f03ca1b743b3821500d62ddc1fc806f169e01c431d8e49096a44c20f2c06b045a085418f8ad316fe038406783cf0b1a139410a806b00e20c7c1168ad316fe0f3c2c6863b1c9212d4067864116ce01bc5a7920703e22ddc02480dd00c2122c0f28ad9011a03c490481e10f3e060c35880a0879f01ac11681f100da2c2408c8b290356055a0f2c58d0342079218fd1e3063e122c0f8806b045a1dc456c804100da2c2408c858b165206ac57690270d690c7e0f8813301c2033c0138019162508b611680750fc508b610a845d00e201bc116831f244237bc7c5886b1b790c7e0f8822d042a1164037831f1bd23cfc57f431f83e200ec11680770c8221ac8ec422d8d4e0c7c11687dd0a9a1a4c2c481f1042a11740368ce902323bac359803b004e00641e787db08710f3e245849b183a0f3c050469383e2085422e806d19d204640378def0d4e3bac352803b00c2009c00c8e5101260ff43498b1d1b7a384c7ea85bf09f610ec09e81831706128a3eec31f065e08b23edc4fb027a0f3e0c181e4845b1a9436986a703e200ec10a845f026601bc03680610faa1f6c1e78d7519d637c460087c70356046472984b107fa08b23edc1f100da1a94369821508ba35cc67484198356105e08c8156845b08b434b43cf8b0e478a116c22d0f3d0c7e10a845900de37a422e8e450d5a1cac352876b1e12037c038806b004a18ec3208e491c3a12d42e282b504a60b8479b8619050a44a47074215882e2d8c1e78071042a105c18f832f8b16476a10ac417079e07c407080cf00e210643ee8b8f042a38cc2338e31065e162c272432f80e21dc460980ed00de377c245832f0d4e3e2c4358dac865f03b4038806d19be04640378ddf0076008c3598eeb0142028c5e0818303122b5c6d68d29051621dc7058ef122560cc47144215971e1f7420b81f1079e00ec03880cf004e006407b8af302322b7c3b8882f04a60ac479f86a70d5a3bac34c872b17820cbc0f487db087a16bc10a828506b91f6e067801909f604f40c187da95bb033c0138019016610e40c18adc9803009c00c8ae5892e3a04869843895bf2bcc08c80f7083200ec0388adf105e094c79f86a50d4e1b4c3598eeb0d322f041978ae5184e119c6144ae583d2009c00c8ae5051a122c10a85af08752b7e09980e1019e009c00c8adf162713948b2843895bf2b7c4358ad695bf122c08c80f7007601c406f80dd00ee1a9435386d30d663bac5e08adf0562422c5728c2117ee3bc4826832516252b9603880250142028c0c48b2f050a0a245728d1121c236825e0c019004a3f542df822109f60c2c09f4af381ee00ec038806f00da00640128cd519ee094c2338cf500ee1a9c35686b30e561dc45e08c010916028c142828d15e6333a600c06d00e201bc66a82b1004e006421d85bf05c20a346674771819e00643b84be7851a027a5c7c41716c716248ed4ae580e201b46678dc30232422a3eec417079e01c40f88ae50fba2ba633c886c95cb106401d807100de2ba45f480f715ca380c79f86a70d66162c03880e1019e13940f2848b24392b9607b803b00e20384067806f08ca37ec79f86a70d66162c27281e50916060c05081a118491f763ee846708ca398a3eece6508c639c235cc1b31875106606f80dd019e411a20bc3cf03e201c43ee84191ad62be4038803b17ce03b420b86b90d6a027c1428ae48d73105c0388be701da01b4662811900de358401d86a90d9a3e2c09e8d5509f63f543208d7b08c6360a20bc07117ce03b40368cc5023201bc6b0803b01be037406780230306341c0bd83830d7235dc0d982bd1f56093c6aa82eb050a0a5c20b8d668d73008c06e817b0706037c06780712256359c7c0841780de01c46b081ed056e03b40468061004e00647ba87110e2a1aa400b86b91f161ef46aa848b082e3f746bd441983e201c403687dd198a04640378d61079e03740118f3f05621a9438686d3211635dc20c818316c62f9c683912b02f6359c1c190f096c707c41e787dd00e210640c1806f1ac23cfc356872b0562094c07b80cf00321f6e7c680b0883301c40368cc5023201bc6b08f3f0d4a1a9c34c8eeb0d6603dc01d8061027a04ec27d830b16c6360c5c78d7b083610640508b1d17ce359c7be8d550d26024c3ed84991b012e3e0388027003210e4245849d01422f9a5b1c06f00e2358412980f701be033c0138019004a132c23188411faa)) (q (ReplayFast.packedGroup 6 0x41541754e198232037270bc68b1289275e1b789d69c17195c1d14df5a2d20bbc1b1830c9323083c4c84aa78be22a9a0f7c033004207ba209c11305d507be209840503dd33ce6fa868f19e538163d487ab0e721e1c18886490a05380e3c385049bff0d944de4df593061a2c4b94cd7890612dc66b44cd841e437224ac4cd0929377e25b84829b870b5432148618d221a244304daf8cd2196269ec0d301aa34f26cac1d11261360633685ea9afb07444494d7b806212226bbcd770d161a1c53c4d7794f61a3c55e4d6b9ad61a343478687150935ae6b5868b0d222b226b5ca950d122a0a6b3c5f314f928ae515868f197d28ae518868b1431284e515868d0d1e284a515ca2b0d2228626b0c1bf07c535560188021029d350601082209a7f3ecc3214d3d850600cc2444aa18a7614f45504d29a346122268bc6791651344609c889699f300d41838cf789ea1962679c68712e933b609c888699d717447e44cd78986190a53eca7d0d161a445604a7d951a1a2453e4a4d94ae1a245264a6f94de1a2c3488ab694df29bc3448a72945b335c516868b14252a065408ac78d162b1a540ca810d122a4a671c733061d33860da80e899bf019478f4cd9827222321b3c36706e6227266bc6910d12286a66ac1fb05960a0a668c0d301a20a0c017817a999f1a4447c4cc58242054265fc687143532de0da81dc85bb0abc16e4caf80be3f72656c0ef2069329e0d88f04993706c47aa4c9781f23e0a09fc049027d2b3e07c8ace85eb03ec17a454d81de1532608c0f923952fd66088bf4992b02348d44495883a1252649c0ff05c9323607a81d49913071c87e4c85857242c2641c1b320fd31ee1578f6e965f03e47ac4b0f8caa2c3a569c09515a5010e0218b2e98eb09548eb4b1d80ce2c72225c4b50895316e079902298670b1c8934c2980824292613c0f320dd09a615c8268984b03ec79747d389661f4a3e7c4b10f9d1f2e15d87ca960f07f4583494980be2522237c4ab08dd1fa60e087e8984707041164aed80822bb2610c1c71fc5304e08391389807049c8464c01837641325f3c10b01051ef607687bc97831714409455d83821572349c5cf0d25089e16682269737070484a4b978c023aea5cac2cb1cf92e3e2e28694971b023c04890be970b132416780e896db2db45a182531b5d2db6125824f16d92e0e108829296cb07cc120471b85262d9438d4b7185fe0d5a5b2c7a50b652d8e162824684c3083413090dd16231e8c384413f89fa04fa3b0c7610002003c7154b0f87460e9c75d435d82060d72583c33b04892c160f98244960703dc34a4b018cae0d6a57fc107016d2be61438f248d2b480c34a4af78992071c341857c95e707b48cf4ae980b6054256fcc231a752b7644588890a7a2252013c0272292342a56bc6710a620d6a404c03910111576097855c95a701ac0808e98959f119c2c084d4959b1b640ad496583d20af411849638202426a4acc04f1d29252614b88778b7e21ae0fa821e82a707040a9486781e612bc36b482f8cb23eb440cc5a7006911be1fd848d08dd20562e984c6902307ec75b480981da441403b4807a3ea094c5ca48038212021a400c1b702063cb23f4c4c10abe15f23efc5a908f6181a3eec7dd0fbe256410789628fbf082c10689648fbb251c4a9821112911f6e08790468fab00ec07b80768f8f008420291a305ee46ea3b8c11f067a0582349c64d0ca607fc18fc2c5048508567bf817283e3016405841e58b8a46f2012c06d03ca01bc012821503e20c7c22f8cd908ba33e432091d519c50c7e036806b1622116c22b8b0f16161dc43208acd160e478c036806b0b162c04435818b16060c7c3ef41e583ca478a17ac18b17cd07962c380250f8e01b403582150d2607944358b0283cb01b4012806b0f8e079433c82f5160e01bc582824b0fc51f1e0f28679004a0854036845d03ca1f1c17a8ce08f8f0094036821508ba01bc8ea8cd68d2701b463a845908ba33c22ccc195016500960f28ae90049155627384fe8a9b0104642432f83d22bda18fc3af051a1fa217ac0df019e0bac1d58380845b157c0be422787223ac206ec1ab01b907be10d85c081c33dd438a913c80c30c948714025a3c60854012845d08be018403780df0b1e038471b87e31d860a8c61a40e180de47547024061a3c607c4012821508b200ec22f8119026601bc030832f0faa45942b585651006206440384e709fe1e0c3c985550aae12c41fe81af02ae1b5436e86e10d2e1d9c226865b0b3207bc3258d6505ea3faa013c18b030a2f5a012d1e3042a009422b845b00d603845c481f10266089c40a8027003245948fd4227804a07c4099853d22ca15ac343886681c307c40128215065e478c2b280e10ee24844099806b159e06943ef40e188ae04cc037806b219a2d4c401853d102a17c440885c50c762e32012c1f102320854099806b004a2ccc0d580e1095a110c2588b991022055c5cb8c330daa300440186b31716106c024880115da126457040e180d607c401287d5166603848ee858f101103860d5806f00d62d6c08c864116e20ac406ec0fb1e35009610a81f100d603845cc8455095a2e2c116802501ba0c7c0d98226863f0464035806102aa3c5c36a808d012600047758ae1172e126c56e40dd80d603cc07f8ae115f22dc2012c06b042a03845cc91db095a) (ReplayFast.packedGroup 6 0xb9615782e4999307a41194bbf99960c9c6644bbb97760c9c5df523d8eb61aea80cc0fd203148ee0fd82cb048148e685c8447246f003c00a8ee2a46b241c49c81d1112d410622d9040a467101480a523188fa158a917c2d3048d48b625584d0a4571304240522989ea14d2913c05f18152c0e1588b02a44b06d40bd522381fe13427cdc0631f3548860ff8244a43b176c743421b84360e9475c51bb8076046c0c280f502e246ec03c51c1895a470278ac10d00d6071c78a521381320b2c074521189620ff4222506d88ca1244836420384fe09ec1018606a41b049c61150f9807643e2905c107096e12640598021090148262ce8608a40f188c304520381ee01ea8fecee7046d390672085c51c7547ee3018482a3f32d3c2e28b788f3b1e742e449658cfe3f2234ec1e90d3a259217ac04105e930462568c1099270ad46494c8583623212569c1c715a5010e0788042985303bc61447c788221f1a8fbc06723f1427e0d6909e98f3019463c51f588c600fc03c51f38e061aac03b8005046538ae608845d1d461f0c00980031c55430604792128c6f199c31b86849e4f04e47b24dc380ba10e2317c62f21812ad61638dc295430b248924a9b8aca2a8454d853f156938967128dbf183e3c9c6f851ef812a026c25251eb812e026c2b151e982ba479e8d28534a3c705741ad51dd8c9e194409851d1820202d2530ca610c26298a8ddc6e10d4d46562f2865891b70ee446d50f7838e0f8a852c05d029d40d66f3824f16e93e2e338903486e73e2c8dd837321ed3836450836d11b9382613382909b4b13a485245fd84ce45a48ca85fc9b3f13742534cf78c42182260ac66d19ed301e0dc916103c530167038d9d051a30125facbf51c12301c1468d9e9817026c8e84bfb97f6383460a828b1b652fee5fd8287051a302a5fdcbfb051236924f1c3bd0772278a8edc0cd01b20baa8c4c4f123114766161827aa06f034481b4c179c36305c1468db49df7038c77d51d7a2c241da828c11320a1316e0228c5aa3ab07d414051d1880a00d28e7c15700161e7a8e5c105225947262fc826aa387104424051bd85a2090a8ddc373119146a616a8638a34b131422951a385ee462273ac479093d227e1c2889e9c630b6c73a4b6f96de38b422c8e309c33024c2598e1894ab19bc88d8658946f28dc52a519fa33e1a1c3458904a33f25143478906a33304648c8c1ab1e3544be201912e946328c459e8c751b2145a61058f60a2c3034c06883e2a293145c28f81f6a27319c467b51318c1a189c13d512f85f60bf401a511b8602446a896d1050c853ee602c8fb8a2530cf432c51278a4e146c32c510581a6035431c4a319462441288dc30300693e0e25d84e4956f0b4c121453b921614ec486482180ce208252aca55078a28f2518c25904962d3a4ebc67109ea0c0c32c453da23614f455b4371920e0dc44eb8a3086e30dc47c1511b95622aec29c8ac88a7b14f429d8aa4a22f38fc71283ed1ae944461da88f4a20b376c63a8b66a1fb0c2432c476180d21d827c5c8d71f16241287bc3751135239e48288e706d222aa1b5c36b06ea227251bc3bd077228da879c123024a1962878c1b907c543b60948534a15f0dbc4534c9b83da326a678ca09078a283a677c4dd0b1d11d625190af08ea3a7a3b4c76906192c2e6788b0b08ba33ba873d0650a6920261468808a1af1a2c5184dd381a603441f24dcf9b4a373c2fc8dd29b7736746e085f91b752636107898c94cb2ac43458a64a0df0de48b64295a0de0a52672d14b20de45fa3cbc67919c9137e1eb86310d09136626f84d901d117ee2fd87970ab1206633686590b4b169440c50cd8852144a858c4e90a26017c21d90a78066087a852c66d105d426e324855693af275c54a50998f263fea070c2af01c1425607f82b51e7940b6816872e9ca70844729508d8f561c2c73a4f9d81363e72588c20f1621394e72989e09efb3df41b1836f113941fe2ca85fca0df1c843d55063841a226a826c21122f1171e11585c6a08f130c6945023a0463fea71ac2111c692ace534868b156540de07284e4a06b13cc32c502d8f26155a811c7950f0a155280ac4c10905400632886849ff7139c2ab4fe38b36439a7eec53b0a7a243255bcab70a7e2a721b9c37106e622827eac937122614e44924f8b86de22aa7b7c367118a23241b588d68ff700943fd4dff89c2128a1b3c3671ede37fa242c4c109093e0e50d837513410c16182830700693dfe2d082049efb23741b288a09edf0dc41b188e69bff37fc51e4f59858609f27aac3790cf53cee09e8eed03a93cde20284829e6b0c142d086589e5f082c1864f2d89d215242864f1f806a0c144174f1780aa02c24c8c21113213c16018802102913bc633785a70cb11e96329864f0f492c46108898e8f4b08f42f545b7841e1ccc3d28311162216da75dc05d08753ade34889369d3319b432c4b11882a04cc289425f9622097a74ac2ff0cca196273ec2d90c8539ce17f83a29cdf1e9c8a54e6d8ca20e8a733c211041e262227fc539083e13fa551c6891545398602f843c9cbf035407382ea9cbb040c0584e59a2c21412702c1391c0a445a701ce030f51394e10789949c93007c7b445b1884216c2721c7350f4e437271bc68b124d38d6177830c9c6719bc1ad46c392fa1b0c4b7497d8d161a444be4e29821e)))) (q (q (q (ReplayFast.packedGroup 6 0x96407f82b5228e0b8496ac287174d4b4e08491131596311c12c803d1f8d4b4616381b90fb54b3e2fb90e5174d440e7f48ba89f8f03e403d4c4788ba11545658e97175d1cb616784c30c06120c01991c48e4b0a1c12582e085cb4af45d281f301fe1d4439687b91e621e3c25a8069077e170c8a3913b174e0b4489e8bad03662e74172824506862eaa172c25d07d20b921dfc45d0f7e3e7c6238fc717650b8e2fc82af0122439414387171e721d4439286bf22060efc1714e499c923a3a966cb65174540e615d9038a5971304208433581220cd2964c325258f2e9c962d0e3173d4b0e0d5852117394b06125825317462b2c95fd2bd1fde2ed295ed20f1ea62b2a7eecfdd176549e62e284b51e621c04223801503c9483e07f82bf04a6456e22e8b8e9e6f125c79b47bb84960a1c3dd4f15896212b45d98bb501363c52840c497175d417e2af8eac9dc70ac4771832f03da2e8c1138ba6a077186424585f709053f860d8855f173d1dfe3c7877e9f573eac5ce4fdd834e06ac0d48fdc9fab122c0d38fd5175a06c40d98fdd973e2e742af920d024e483a7eac4c1017603140d3868323520f8c2fb8603070613445d390810ef13f1e2568fd50f721dac7988777088e488c1fb801507f2122c7e38bae9fab069c15a80ff095a186430e85f70cfa3f542238f310ef6488c26a848b0afe40543f48031173e06c40d78bad173a0d340b04fd5834e0fdc74f855f173e06c40d78bad173a0b441a683e49f8f0ad42569255202a157c2fb8b9f195e06c40d78ba3175a2e747e38ba50b8a092c81d4fc7869a2a32763d23b174d311e1fc8baf001e0fdc15a80ff095a01a43638f671e0e1d4438a848b188e18642e185c5174a32bc5d190e5228e2e9a734c2591745311e24583fd17660fdc2fb90149807070c0b08521003a2edc22d845f176a2e660408aca97171a0c1f24a8d834e2a345d08fe1024e2e7c0d88bad20be034c6e983dd0ad60ea40ef4a8d8352300c5cf4a5b80420202522c5c507f212d4226421383d60a1c1098f751d8e3d8a51dc5d122b528d6074862f1f8d14fe29f8b8b08ba39a229fc45508b22e6229dcfd50a763f7429f891c93db24dc348890493d31a3493c49e793ce311a4f2ca45151a0ed452d45238a4628ec1e28a4e8a470ef41dc8a348a33148c28c865893c7278c4f289eb078a27f24f1c9e313d20ed44f652bb8a5214bc0ff511191b6444448348db91b623a22e4c5930b914ae607a81d2a56f29c44b9813914314a969528926a56b446c867522d916e21fc09c88ae996748b46598491176948b6249848d17653fde07c8ff7245941862569060a56712b42c0845b09a933ee0488cfaa5630674957515581da4552956c3fb25594abe02a8150a55b123491685f90ef21db423852ab80ba0542916c48d24594aa60db8f429147226c451813910f941a607c90689ee33dc426851038576440a953cf1b18f2004c22248db91b62372952cd1111b14a8e3488689137d4a8645388a103a221f26d4cda901d14a7e4da929d8d16274a8b7c10d1f413c0e4cc8e67136d245648a868b11ed2a967818a670d222a92781c68b0d122972708c01f006610f2456c68b115931662748e98804f009c62c4da981b6035c04d80971fad33ee15c8f48987f36a461f4bdb97b633ec0c48c5682cf12c48b7416582ca059c7814bdd83122f72683ce1118352f2e6838bcaa537026404b929987aa39ca5aec09b013218325a5cb4b0bf22d7294bc4e90a8e14d294ac18703a94a4e285843ca52310fc83d84a2a51f00cc0188308a51b00c427b9243a486158a818c099013640c280ecf790f7928a646288df0272220a501c68d114d277e08c8158933b2674514820d13bd273e02f901d087926464c88a030416273a3d8c64706191a8e35187b09f7b3ef4908528b8d662bb22a1c5410d1a150a3abc75d0ead4a2624e90b2a15b03cc908848f21594a1e0d98416a50b03e48fa4a4391ae084449e4a3d94861a4451e472381fe1c8a941c66f06bd17ee23685faa503168c30445c78cba171a93fc121184549f6107836505de45e2208c4110ab6122293dcb4508be372a809c01f202549e634788fca4ef04240ee5275885e1432550c4c915410cde11582f3066d21e607b82af03d600f4143825905be21e410952738cf23e627c4d24904b23e22938d0451d893cee08c81ab1e75474602691d091e70e142fc88f2a4df13a4865850d00ba3aaa936d1650a8e340602e850c99ef168c67b49e7a4da279c0c48d00a4db062c4f3526b831606145e352698d0e241a682c2bd04692e3e25a8b8e97cb0b3c1414bcf979e06240c28be4979f2f3c0c58d0497972f2c5d84a0d941a2e92933c0211d1d31665db8c53030e31aa5f0cc4b030e318a5e5cc65030e3132506cc41030e31624f3cbe1030a2f2a4ecc9d9141a082c4f349d9841e08344ec48658bf22192924c03d2491499601e8078a4c7094c8f95261805a10ea92fc039013d497608e8156a4b743cc0a45259a27e09ea92bc4c10abe46c292ac4c12361494e0fd8fc0a4a3102421d524fa27e3ae27c4cf8905bd49362e78658a49710ec0188148a493096403b524787fa12c42235245807201e279bc4b71e6d0e261798388a48707040bd4bc98122023c5e44723856a1c8c649470f83d60a1c3875241806600c41848faca47f024415782871dbd) (ReplayFast.packedGroup 6 0x2eba0dfd335176a1b045d28067034e00fc8fa81bf0d4a08ac369879f011e002c5cf8155037a2e7298dd31b26554cfe01f8baea67b115481f531ba66a2ed425686c1174a069c0dd8ba101fa071c0e08bad173e43ec15e833126354cd699a932fa65e2b2a99ad335264d4cee01f8f10a673102c40a5335a66a4caa99bc63b17714cd63608ba5266a094c99853358d822e940d38c3b266703dc998c64117514c96779807c837f1b045d28067034e3c440478b9f037a06fc9925329a27e0a0a992cfab17594c7607d80f7262f2e844018aca9e2703dc9244ea9838606fc98b8b9c913f03dc1f482b31f120f1c1428287174e0e0c5ca46c1838a4c745ce889f17724cbc3608f131d514c3e2ed82428d832e7498e81a701c62b2c75480f50d822edc0ad8ea30d5601f403b845f007a2ec48da8ba2913f4ca4068801f1d1e227a4c3cba717462ea41558287130d3aa60dd8ba08d832b2c98e80f50d822ee499481f303f62e8c5d3803d00ee1a9435686d30e564c3c7548baca61f069c0df90fb02ad1b0656580f5263a069c9928f1326620004001803d1e922e8c15a82bb0d822ea49878ba6a6634c7478980f5034e4cc403b800b22894cc6031931d034e03d47898fa91e222e7c16081bf17594c7698e932f81a2021a996c4b517714c7698e932b838a2e7298ec1c703764c745d0532981c63f0244fc89f264f071c5d6489f959607cc99381fb174e07f41d99329174206d45cf83a3113d4ca60fd8ba7159607cc9938ba3007a03d403b86ad0e563aa657c8ea8a64f2e8c12c8ea8a64b12d428e8bb0a6474c145d44f13864a48ec5d382bb0122038c12081f31746007c12380d11d1e2b2c78984b50bb62ec298ecacb01ea2eb40d380e300c64c741928b652476091c5d18ba70bb6175412c8bb117722ea425a92e90d52499422e9304a63b2b2c07a8bad01c61b045d18259175218f45dc931d17624c862ed931fa576090a98ec1a7058212d40e08b9f21f64c6e0478f488d832b2c07a8bad01c607cc8da913b176217545dc82c1096a1b0498cc1c1173d4c5e7868b9ea62b49245d15313a47602445d346c1823a023c0d380e30d814c461928240a61f3b541e99120a61b1824208530b9d1e2b2a984c2bb17720abc5d485d51a794c1e15982c117522ee408984bd1f614c163208bb4a5fb12ac1fd8470a503007c121507d881a114a754c63d17512b161c281728f772ee425780ff0b860ab42988b9d00ca06cc55c8ba5059617845d3913d0f1e18642fc8bb321fe14743dd4ab9836601941988ab91e663d243808011046d2ae6005800d20f92a6e07f82ad05a20b345d28ba7257a4b045d184691d521c923ddc56521a62edc2f8853a8c670ab416282c7174a2eb40f68331046e1b647864615977212d42598bb1176614745db8cf70a3a3ab486585650aea17c429e861515362ab456285391571037e5ce81af173e170c0f69281175a0b1c5d482d5177219b407380df01b214d4227863320be2ecc2fc87bb174607dc01a812d1d414a0615681b306622b3411b463384ca18cc9404cc98b862edc156805300be2b2c5d180f908ce49943528f0925fa2e9c1658ba5049e332297ecba30b86099497e8ba5058a2ea44c5c2ab050e09644c5530387da1e7c3798f670e9e0c941a190a31fe22e741c18b9f1e924ae408b92f0a60306ac0d692ff973a0d345d652fd83d60adc1278232a043044c5da8fbb895a3dd62988bb09a7b042c565810f1742044c5da80eb01a634f45d28f751d06090a7bac0eb02162b2c0898bb5021e2e8469e8ba501a63eec5d88f7504853eee0878ba102162b2c0898bb501d638aa7bac0eb02162b2c0898bb5021e2e8469e92bb17493a0e25692bb176134f604881ab056e093c57d8f1318760c942578bad18422ee2668c16117392c4e15782871f763dd23ccc2d1005e04b43cc8659227219b41244799805e0b442ef82428e071b4c3818325069a056c5ce47038baa39da35ec39f0aba01c40e384c5220203ac16686bd1752042c8908acb17461c0c5d2902115f51c0e91d91470cde0d1c2f086588d7b0e7c2ae84c5038e440435e8bb30abe34f429783e10c0a1e6235ec703073e157426281c722021af452dc51d176d1af6032839f01321af40c1912b19a2438c00e80310b462952381c065087e469428e8bb300622edc89581830d79084e15f810d16262ec425c821325fa170c34cca5b1d05084e03586ff0e063ce434c8ea302b6055c19583310006047487d8bad012e3ca40df9101174603a45d382c704262ea297ed1bf1e522e8a589c10d057e171425a92fd226629142268bb3175e0fdc25b849700a62c4a97ec7630eca3a8c773815725f7004411952f9821a3a3c028c0511746092c88151cf8ef61ddc78e91cea5ef01ac08580e8879319f4192838307aa2eb41f583c8a5eb117422f8bb50b0e2eda979c38325e3060c0bd52ef835a0acc3cf52ed87d606b404882b901963bf43a681831fe20f1c975cb9f070605ea974c09105723cca973c25b049e2eac1a18ba4a5cb09743498ba8a1df3eb487752e380de492403b8ba3006e07cc01f80351f5a2eba970c3e903662eac1a18b9ca5b74b6c07e80690956024c7f48ba924a64b743bd8f3303562e7495992df8a422eda96ecf312421494e15682af05620ad45d38ba524a62ee296dc45525b346e45d752d79752)) (q (ReplayFast.packedGroup 6 0x1a5412a8bab06670d045464327895206445d685df174a019c0938b9f011e1e647b3878f09922ee419384bf1762171419985f70c310cce017839105050cb606a87bf26150c9e0938b9f011e1e6425485df174a019c2648bb91e663cc406a801d1766131425d8bb1176a17147cf930a83230c9c2648327025604a451d80290046069c07484bd0dca0c9c2008127173e06c42ef8ba5025604a408b8031005e17840c88bb30cea471474f8ba70aa22b120c8c3270802049c5cf87990362177c5d28067025204ac0148023034e03a42f084bd0e9a1b9408b802f0c96471431c8ba70cfa19fc1c28ca7190a19640b983cb06660cb42c885530f6a1bb41f881908c97019c2fb85330cb21804325467580ce17dc301864b99362e9a2f0c531176212b45da85e109622eca2f0c4e10f6614cc32c44bd864e10040938b9f0362177c5d28067011e1e640658fbb064e049c5cf81b1011e1e642ef8ba500ce100406580290046069c25480e90e522ed48898f93021a2e845d48fe5159510060118029034e03ac11480e9097a2ed2193c0230052069c19383ff81d608a407484bb17690c9e5dc8127173e06c42ef8ba500ce023c3cc85e10e263d9c7998ee71e6214c45d885c5148a112c2268baf002a10041ff8237064e0ccc19691b91756192c56587c908be19d45db8679128117863368bb9024e2e7c0d885df174a019c047812b02521e6408b8031005e19642d191c5174e07b41c285e104de17e45d9871301961b940b985511d3d1c4e0948127096a3abc5d845e1811e1e6408b87131e721b9435f8173096a12cc2a88bb11d5a2eca2efc127173e023c09581290f32069c9a0832506a60d341a18659175a2eac0d885e1176201a485085df0b462ee48ca8cd5096a2e9c1c291391ece1d3c7f883e907d62ea43ed8ba0a27333545d3801d004600a40d380eb045203a47478bb5096e2b2c5d992e50bf226ba2f0d341025204ac1a98659005e178412145e98bc217a432c4fc18cda49323ccc7991f822ee2850c02f04851e66156932f005e09043cc8bb3266a0aec5d3860513ad1e6699a932f055a00bc2359343060644e45d6834d0f324284121479989ea1e64098513986064cd416082b917722e9c3009138a6874cbc1569341805e090299ad32f1f822ee415d8ba719aa0b0499a51958606049c1a693389f834cbc156802f1f81177e2ef9194a6730e9c40883a2a65f0ab40118029005e069c5d282b1056e2ea45d3932f26723ecc13e5339974a0adc5d382bd175a4ce41cf80310052008c00e8305057e2ee4017860109ea33e42998130a6732e940d382bd175a0adc5d382bf17721a0c861532fa65e2e9299ac39117594cbe15f931589922ee2778c5f9174d1e9618087a51de10f3625784b509662ed45d88bb301361f121e4c67d174206ac19280eb019a2ea416981a700e604541e48bab067e2eb498383ed079a1d2c2ea86a922764c521e4c1ab064a0b4c0d3825d07e63cac3a783c91ef6055475186ab24922e8c2ea913a9ef706ac08b800321f64bc47bd532b83661aa4032822925d22e9c352800b0f3e0af4993cba50baa451a992c1b32632146498dc6a50da6056a28cc22900f211742338bb1176e1a4c28c5319836601941148001000e000c01e815517461b7478e91430ece170c3df8bb10bce2ee4961c4af05823cca91fd011176d3a6e5d681b3173a06c45cf81ad1742065c74d5203896a171422351c984a6480a8d7c25b17453d761648f5ca12b42545d2864125822ea284ac03f07f212d422b85c3088e1d9c3579095175203dc03c509588ae00fc79e8ba1034e0b143ed4f3d81ea01e2682d14704862e9c0f38c7985764722431c80317424b6c5d984c10136069c4318ba902163ec431e8ba50b8a2ee2431c5c310c63d4c5d1824b174a021c04280d32501218e4018ba125861af492985c310062e8496d8bb3095a08a4034806b18f2218c5d3841117721714659d1471749104606984c10c064414208867f227e471263cc4c1013612b41148069034e03a463c8ba50b8a2ee482182cf175a2e9c1f6923e98f3069c90982d3174e2ee404882872129218e04882871e79128663c844480a30144010808100422f9c5d4925310062e8407d840b1766024c2018baf176a128465984ab0a3a2edc2c08461099e218c3bb879f03562b362988b9c8d7b3d4c5d14051a34a0144109c5db174901462628531173a14a48d285c310062e8403581a704262ed468282290b9a174c7508bb9057e430455c86bd173e2eb40288097073a04b47478a5507c2034c8d746bda34a170c2988b9d03562b345d68229066a43045d386bd173d34161098bb5095e4c62566c331159a3412109c53104264c6640a8bb8a5f33b9c579421390062e845ce81ab25f2084a0d3d32f034e4cd45da931b0d832ec426bc46714b506fe25784ab17724ce45d941a7a6362ec452d86c1174a4cd45da81a7038e2eb40e28b9d03762e840e090fb26362ec42558bb30452160484586dd0f02135c24585771d15069e9939335176a08a40df932b0d822e940339335176a08a498c81a7057a3ccc3808331046e00447a45319811e4c6298bc781099d3aa65d4822f8c7a2ee2114c0f901fa4c5a0dfc5c3037e2b2c98d8bb101ca03449338452837f06fc3608ba5057a08bc1148bad264a3aa20dfc5c326362ec407281bf1d0e) (ReplayFast.packedGroup 6 0x2e940418b9d035e023c0028bb10f32171425a821307ca2ea498e832f063e2b2c19886e717590f961098005176206445d285c501062e741618633174d084e1e58083173a06445d2831f06622eb40028bb1096a06bc3cc808f00ca3d9c3c782130b8a069c1f2867d0c390c7e00284bd1761084e0028bb1096a020c5ce81af011e1e6408b832507963d220c8c02f0426064498e831f175106460b1821307fe00bc0c883ce87ff00145d88083005e12d45dc82d307fe0922109c163010600bc10982d104820ffe18184f502610f2e0118029034e0ffa109c3cb0b862eb42e785d5042600145d88bb9097b12d41e7c083173a023c0d781170f323d22109c00517622ee425a8083173a06bc04780650f32045c018802f064a0f3c5d4931d048248ec35f86c701ce2e9c3708767070a05cc2a8860909122ecc1fe844c800b020c5ce8031000a06bc5cf84c5097900160418b9d000a1b945d28331175a1b6456582130c3e170c19280650f3200c400e80230052069c37386ff17521f145da83e507ba08a433e8667060a17342e98659177204bc5cf808f0d891bfe3cc931d0426187c2e186d91596094c19a8ba701062e740028331175a0c94771808f25891b9e16382cd17522e9c98e825306691b962ed861e8db3007404242138426014456542138426187c2ed85d3174a2ee412984af2645084e05e80c70c3e170c0418b9d0f32045c0ab8ea323e6084a33acbad22022e9a2f0c083173a008c01481a70bc1187e01891a48bc341140898bad1f620cc45d2446d807e08a47fb84d11766122c8d04159873e2e9a002c4c5003a00145da8b9908da2ea498e803108a6170c3cc81591d46498c109446d800a2ed40188453004600a40d385e102263d747da8614800b00c422985c30f3208a428e8bb700a22b2c30f815908ce2ea436d8ea308da3b9c3558ba500f2001411b461f8a3a2edc3cc81590db63a8c77384670d56192c30f8ba48c974c748fa921d175d11b601781a70bc20b14236461f84a64724002823082b3020c5ce811702b117860418b9d022e00c42f082c5058e0b0c5d28bad174e114c2e1919d0db22bca2f0c083173a1e6408b8031004600a40d380e901d6043c5d081ab1e92023c5cf84bd825a04bc750446d879a2ee42f38242879f0b14017931083cb3d240c8c325048904ae16985e704920c9478640cb8dce1d3c38a86e30e0207b4198826904620b6c7f840839eea032c0418bb905a62e941678ba703da007406982c917520f3c0938b9f05aa2eb41c28129074606440958117005e261c0f281730dce1c541348285043e14cc81441e5803a032c069808317720b4c5d282c917520f3c1678ba703ca07b43cc82331d1e2b2c033931d0322049c5cf808f0aa211b435386bf096212b42218bb3176a4724740933e88db1544065808317720b2416a8129024e0b3c1d18b9f175a2e9c1c2801d01a62ea41698ba5079e261c0f687991d1e2b2c0738031005e3ce437d826904de0a142fb821f091216bc2df8bb3175e0ff42368459007e10921e7c25326150796065808317720b4c5d28067024e2e7c16a8bad059e2e9c1c281ed05922ea498e819101ce023c3cc811700621bfc3808f390dc23ccc1378173096217dc0f240838322032c0938b9f011e04ac094879901062ea416283cf097a17842eb8bb08bc32e9403384b50d7e177e1149304897b032c0418ba9058a2e940938b9f058e2eb41618ba7070a04a41d184bd1762171447844bd8196039c0188452879f049c5cf80cb01062ea41638bad05862e9c1c282c5174a07b40c880e70f32045c0188f390dc209bc0b985f70bf207962a884891765020e0938b9f0196020c5d282d1175a0b2c5d3838503ca2b2c0178129025612f41d183cf17560fa44d543cf825204ac01783ce897b09745d583cf86863f0412241e58196034c82e40838196034c00e81e504a64b04565808317610cbe98e85c5065e4afc5d141e583ca12d47ba41e580ce4c740c880cb024e2e7c04787991ece1cac77381e5175a0f3c5658803184a2e821e7c19100ce049c5cf808f0f323ccc2988bb124f20c9e22f92de83cb0b345d381ed03ca3dd20c8c0cb01ce034c0938b9f0f32008c01481a7017606a40d88ba1175a410c4018c3305a22ee45658ba9174a094c2988bb1171e483c22f8bb51e862eda065cf75079e2ee406580290046069c19380e901d606445d685df174a049c5cf87990b8a12d42f08ba1035212f22f0c0eb1006444c2a9cc47171e2b2a1e7c1a703222eb41e7815d07c912f60478f1924720c9460143cf83221a0c5d640cb864e04ac094803101963a845d840cb8052008c0d3832701d203ac0c88bad0bbe2e940338127173e023c3cc811700620f3c5dc85c5258212d45d492f71866044c5658ba1176a09540d48bab01963d9c597834120b61b943c78bb30706374c0b9867d0aa2187c2fb8488879f177c5d28191175a1a0c0d383e50c7a0d045d4825117550c9e0c88bad0bbe2e9406a8327098a2ec498a92c117523fa4565825517560f3c82d4327864e0cb62628bb0864f12ec5da85df174a0f2c1938ba7262a07b400e81e50b8a1c1c3b3832d07fa0fc62608bb2879708a45da83cb26662b2a1e5c803174203ec8814327895206445d685df174a049c5cf8799064e06a45d084c9098a12ec4018bb917622ed456585c5188e))) (q (q (ReplayFast.packedGroup 6 0xd4e15c826501224c0407a832500de018c00281a705b20d4c12c855317464c0c0f984a90bbe18d403c8601175e017c3194635895201bc0028037007e2ebc319cc0b243a2ecc2588bb08bbf0fb435285df0e92187e1c190a28c03116423285e194b62ec22efc005034e1a9435587490df23fc495c92f1173d0d4e980832517524c7400281a70bbe2eb41f685e106a6154c1a1834506762e749718f7b228917865d68ba7012e2e7c7398385104d177e980931d000a0d341a78347173a177c3f392e28bbf0c9498d4353a6020c9498e800507060bfc851874b0e9e1aa479592e306a62e722a9cba917560fcc12e88a08a4f2d8c8a18ba3007a043c5d08113176a018c07580d3260212f45d5825b00ee1aa412191471d062e9c9748d3d25fd12f61928343067e0cec5ce93251759104622f80d322762e8c03d86a50eba117c069913b174601ec35787810d4a1c3431d8bb5095a48442228bb307ee18f45d48ba301d60354268848b09061044967407b807a03ac79e807b174209640878ba88803094c98e86a900f90ffe192816087cf2ebc01f846704a63fdc1e5c43f17650f265ce81b31f55079625a8bb7056a4c7422f81e5174e02441e48ba525822e3a1e4cbb708be3c3c5828bad06862e740d992a683cb0ad498e81e5228e4b045d24215887e41ec2078606842716742e041f9858a46320f2c45f171e32ca0c8c1610a36149c894417388062052065c2d30baa4632041c2c501062ec412185c3034e17545dc83cd0bbe38ba041c2c5261d008e5d08acb0046020c31f8ba8804702f40d3802305923e4a05ec0050056006c016809b176612c45d885d303f1020e03780cb1749008e5d08acb1752008c25481a701d2032c5d28083175a02f41e490bb064a2e841f68acb0046031c25481a70afa0794338855109e243ec5cf815b03fe1b5436d86e10e9e1cac0b98ff107062e9c141860124b24624142833b1e4a09745d540bd975a0fb45658023017a03245b28ba30baa3e2473b92d481072e8456580cb174a008c3418191010607963f48bb309622ec42f3931e8107069c3418023017a001487d8b9f01060e0c3e183e71d460d1c1a7833f0d562eac12e92e28323069c85d40cb8046069c3e08b35064a2e2c5d64083818e2bdc2a882150f85008e16982d5174a2cd45d64005834e00a4011803101062e740028bb101962e7c096812f032212a425a84b1095a2ee45d98bb50abe122424085ff0cb219fc74287e91742136416982c905aa2e945d48bad1ea22cd4565419181962e7c0418b9d0f32045c0118029034e0ffc0c88bb90426132407481e5176a444c7e98ba101ba2ea20f2c1e508022e820f2c4bd07fe0f2c0028bb11006311c56581e50ece1abc03e41e5800a2ec40f28ba5188e00a4011819117722a845d484bd10062b2c58185c301062e743cc806507fe0f2c109900d0992032c5cf8031242211145d980150abe3f5424044bd83222ee40f28ba5004600a42008ba110062a845658253175110061ff81911772084c1e58083173a1e6408b919083230ffc1e580cb173e00145d88083173a0074011840117523f4c5da8191174238ac7488aca832306441ff802301962e7c2008ba91fa62ed40f28ba50f3200145d885c50052200c8928c471596130472f844b049e2ecc3b28ba30f1e0a5c778861883230ffc01180cb173e10045d48fd3176a00145d881e5174a17141e58083173a1e640c881ab1742200c2a94401800a2ec40f28ba50b8a0ffc1e58083173a1e640118029258206440d58ba1100642a4565920f17690ffe0f28ba5000a2ec40418b9d0f320ffc25e84011772171455c8bad058e0b345d48ba725822a6c2348bb50e0e1d9c8998a4517663a045d744bd81ce07945d280051762020c5ce8117017608a498e8bb51752178416482c302aa2ee45d386db0b8a4be2200c1e5174a020c5ce8799022e0b541678bad174e06cc1988fbe87ff07945d280cb173e020c5ce8799022e157c5d9809307fe10045dc82d5175a06cc7d3440187fe032c5cf855f176615440f28ba5000a2ec40418b9d0f32171455c9135175a17e41668ba687ff039c0418b9d022e02ec114931d176a2ea42f082c9058605545dc8ba70daa1db41ff41e583ca032c5cf812f025a3f021ffc0cb173e00145d885510abe1f3c5d941e587fe0b145d4931d01062e741688bad03660b2c5d380910f32045c01781e487ff032c5cf812f006200740118029005e090412185cf14a90f962bf84ce879f170c121421381962e7c018802f0122024c5d3821317650c7e2e292c10321084e2618603050605e42444191a17248dc22640cb8196084c5dc8191174a020c5ce81af011e00145d88799022e008c01481a70592100418f80e902262ed42568f49064a0cc4197cc2117590c7e10993148197020c5ce8191174a0c7c1988bad064a2ea406582131772069c5c5431f9752032c0c88ba5000a2ec40418b9d004600a40d3831f175a0cbc25484ad1e2a03a48898acb0f822e82197cba9263a0f3a18fc0cb263a06445d28083173a1f340028bb101062e740118029034e12a425680e9176a04348898acb166a2e82065d31d04262ee40c88ba50106058c8ee8b9d035e00145d88799022e00c40d380e705aa0b3c5d68ba706620e1406583cf02e612c4256855117662ed424486351eb613d47a742138322) (ReplayFast.packedGroup 6 0x3d9c5d1871521c9064611482cb174e0b4c5dc81e5032212d41688bad01b2032c98e80511596018c002823b05c62e8a11dc06f03e6017c2df8b05006a17d41108409080e199417b865883cb01445658baf08b2064411482cb174e032c16c81e5160a262c5d141e580a22b2c5d78459007e064411482d3177212d41658ba701220b445d682ad01960d4c5d0823b04b209745d18bab03ca19e42c68c7e84774c740288acb1f364b844d8419184520b4c5dc84b505962e9c04882d1175a0ab406c806f01964c740288acb0b8617642e7823f04760a645d98315175e00fc1fc8459032242aa18accf71e6d0a665dc84b5174e024416c8051159611ac2fc83fd0c1e06444d389c508b22ebc14c8ba305560b96143899285334c740288acb00c6001402f85bf21de0a64110821f05f22eac14289af07d20f0c76f41918b8612d498e80511596018c00281a704b209745d18bab05322ebc22c9095088e2edc79881911e6606cc5ce429980be16fc18a90ee845301bc065931d00a22b2c03181a704522ed47908bb301260b945d8829909620ff412c825d0c762e8c5d58bb922763c3c5b28343056a170c5d68b9d036630da172c229176a01bc0d384b901d200b4151c5db20f50a661148bb500de069c23584bb242603a45d3863b177217e431d860b107108a606580511596069c9908bb1095a08a42e185d50bb2173c5dc82b505320a8c12c825d17462eac1728f0f16ca0d0c30c8bad06762e742fb865903662cbc5d984c10ab63e72151d31d00a22b2c3258037000e00fc01e87bf175e2e8c3b285bf03e61cac7c6821e8533014456586a50eba0efa114d3211762032c16c80511596069c89d8ba3007a096432586ad0e564b5c98a918c82d70abc2f040cb9752032c0b58635174905ae9988bb51752032c03881a7053205ac25784ab17722ecc164809b01d105ae5d4822f175205ac1518ba7056e4cc45da822900a22b2c03185d301223ccc3808af3064a0a640658071000a069c1f88bb3013603a416386c7975a1b161988cd087e32ea40b582a3174e0adc9988bb504520144565806307e2174e14c82a3174e07b45d480cb00e205ac0d380c71d360b1c074863d05d6026c5dc8285176617e481c429985322ea21f8c5f90122458a151c05115960a8c1278ba30d8a2ea2151cba9019601c40d382a3098a3ed2151d331176a2ea4065807102d6069c5d384690e020fc415184c501d10a8e5d3809b106e0a8c5d943f1974e024411480511596018c16482c717722eb474d92c2854717342e9860f177217e441c40cb8c820a645d8816b00a22b2c0d38bb50452117425682a317663e7c798877b01962e9c04c8fb1174a18f42688bb921d60afc1f88949049e2e8a065c26505462ecc5d8805115962ed422e8299034e1b1c5d2869301963ec4307886517711b1e0b5805115963e7c3af8f3903da0adc597863d17723a6c63c82c71f010a8e14c81a701363ec45d28bb100a22b2c31e8bb9176a0afc1f882551756093c5d186c505460c6c10e8ed1241216fc25390148d8b0b0c8f043f180a22b2c114915a8533397c142816b095218f45dc829905462e9c5d181eb207217e41f8464b88ba3f1a0b5d30502d60b0c14c82ea82d708a431e8bb902d62e942e28bb10b8610fc5d9805115962e9c3258baf0d7b100c8d2464b8966118c95641e780e203a4016845282d74c142e19147174e069c31e8bb905760244162918d0c6a2ec40288acb22862e8c01e824303ce12a40318005045213045d983fd1cbe0a1468283a7075e1c4438b8f3902f6005c3b986bf173e05ac3e74635858a4c8230fc1ff0485178614382e087e70ad479941d78c3e05ea028c0511772075c5d88815004202120ebc05117723fa45d492531ea22ed411488031742075c5ce81ab00ca12b41f98bb723723d4c5d78ba308aa17847998f3110c618ca2f0c091105a2e9c125932687e712b40d5845b0c6a003c95340519fd22ea49298f51176a08a44018ba103ae2e740d58065095e01445d883f3176e473c95943f397623d445da85e1174a4b041f9463588b6192a0ebc1d71ea22ed20ebc8031742075c2988bb125b63f720ebd1031eea4b6429083f908aa200c5d084ad24a608a45db858103ae18d45d541d780d2200c5d08005034e05847728325175a11141f687631e621be43a68f3303ae428c047818325d518d64018ba1176e160422a84cb0c69192e0d584a08c6b200c31a82570d7918d62c789c08c6712b422a8ff48bc3200c5d092db176612b47f48087237202142f08ba901a603545d7801f00421d9479882b508aa090c3c7877b2446170c81d43f397620ad44018ba1095a08a41f98ba5257a17145d191bf0e0e1c043a887270c320b8461287250bee0a145d68ba70722088a1f9c3f30e4e3cc42f0c4ad010e46e404280d3175e007c22a83f90486170c22343f390062e846498c2507e62eb45d5833f203d177e5d880d5174a13245dc920f010e2b2a2a9c1a7098a154c16285272319154e2628ba90a624aec5ce864b0d4a1b4c1228243064a0b440ad81b317590d4e98080f5064a018c00281a706a62ea416285df17560fac97683cd0aa62ee45da8601192e12b42f0460184b62e8c2ea91428bbf0d4c5d482c5260203d4192806f068612f45ce8bb50aa633ec7e990fa8aa7044c16281a709520f347d880bd1771)) (q (ReplayFast.packedGroup 6 0x1e411b8baf08ba170c7438bb0819702f40898bb500f62e740758051159602440058ba702aa25247518baf0d5647d203dc07b02da2e9203dc0df064a01ec3a480bd0196043c5d080511596149c1a6834326022eb45d583eb03220e0c1e382c10baa2ee20c8c051159602f4065810f1742037c1a68bad06a62e9c1a18bab07d644845d192e71141037e06580bd00a22b2c0b68ba50a4e19b406f416d9eea01ec3ae80bd0196044c5da805115961174225822e81bf01ec3ae80bd0196044c5da80d300a22b2c29385c3234e14b45d89021221901ee96f80bd00a22b2c06580df174a149c33686a502262ed407580cf019a0014233807b23ea2e8c5d78ed503e60d2c87740df8f161a9405e80cb021e2e840898bb501d6014456580df049e09545d18bab0a422edc23385811e7a47d42a08037175e13ec4a485bf174e3ebc15b8bb1095a1d841998e9a81bf02f40658113176a03ac0288acb20222edc2928bb108ba01f2065cf751752032c5d282b100a22b2c12980df0d4a1d74784816d03220a6411980150891064606f86a50eba05b45d480cb174a0ac40288acb04a63c2400281a7176a12b4222801507fe08c20b6c051064e2b2a06fc05115962ea40658ba504a602f40758521176e117c03e40cb975202f407580cd00a22b2c00281a702c219c41a1834b1756097406586a525c5032e2988bb11752069c0028161069619c406585cf0a561962065c749034e00140b0834317560d345d680bd01a644ec5d192df00a22b2c01e825d05660c9405e8411113e2ee405f93010442444c5d040bd82da2ec42628229176a05b45d8807100a22b2c0658191174a094c98e81a7046a2eb48808ba705c6170c2348f090d4a02f4292923e817b014456580cb03222e941298229176a069c0b68bb100e208d45d69101174e0b8c2e184691e121a9411d8baf017a2e740d78b9f012e14a428e80e91992037a171c229176a05b45d880511596032c0c88ba50a3a2edc74383e6846b02f40b68235176102f61148bb5017a05b45d88071019606445d282b100a22b2c129931d000a069c1718ba705ca2ebc01f846304763e6c3528093001a3c245d98231097e0c9488086c685cb05b45d8840305c62e9c04c8229176a05b45d880710196069c1728453220203a45d682cf0f750b960b6832c85c708a45da80bd02da2ec40658191174a0ac40288acb04a64c7403181a7012207b419a913d1e66170c38a878f0d5208ec5d78403087e131c2298bb31772039c2fc872304de186c1dc8fc5175908ee01f84631f8d08a631d816d1762014456580cb03222e94129931d05ca170c7448baf007e08a43b786a900ed08a60b68bb109720b942e1845307ee08a45d98bb9034e01c4171823b22022e9c2fc80bd08e2122c80b85310b1630c218ac1ab17410b961148bb3177205b45d884b9034e01c4171823b22022e9c2fc8191174a02f406582b100a22b2c129903c85c708a45d9809302da2ec425c80bd00e2032c0c88ba5056201445658253263a069c172833505c619d2172c0cb03222e94158931d04522ecc04980511596018c05e816d1762094c2e18e8926762eba171c0bd019606445d282b100a22b2c129931d000a069c78c83250d8908ee5d6823583662b32114c16d176210fc2e1819102da2ec40658229175a02f45d282b1263a2ae4566422982da2ec425c807100a22b2c0658191174a094c0d39101174e10fc2e1831508d22ebc784803f0d4a47242328a5a817b05b45d880bd04522ee425983ca8453069c0b68bb100e202f425480cb03222e94158931d00a22b2c129822907922eb48808614817b032c0c88ba505624c740288acb04a608a41e48bad02da2ec403880bd208508a67ba816d847600140d38235064a334411480511596032c0c88ba504a60ac40b68bb505324c7434a81a703562e8497a81e2846b06445d2816d176a0a640288acb0196094c15882351e121a943838767263a01dc003844c8533171499b423b89622ecc0b68bb509760144565823b08b24bd484084e4847705b45da80cb03222e9415880511596094c98e8b8f266d08a60b68bb5266e032c0c88ba505624c7425a831e82db11040658191174a0ac40288acb04a64c740d3920f0bbe11742568bb902da2e9c04c82cf01d201b45ce82290fb208ea114c1b305c62eb20b6c191174a014456580cb04a60ac4256931d08ba1a542e1920f177211042ef81ed04522eb416a829905c62e74839809701362e7c5d983fd0d0646a420085f70e221dbc137816d08e50b8e16a81a7035e06ac5cf8ba1012e322c074429983222e9404884ad00a22b2c22e80cb0562094c98e823b80c61e7c352807c845306445d281ed012212b40288acb08ba032c1588253263a018c80684ad00a22b2c22e80cb03222e941588253045208c43838f090d4a47240039084845306cc5ce832515190646065822905a6064473e422180a22b2c22e84af263a192c7cd86ad25c21cac64941e59f960eac110419184520b2c5d3809105a22eb41698bb9055a032c0288acb03222ec42ed907b087e103c5d9860f096617e40f28b05064a3e2c583834b17562e740d9869a83cb2e9c16c805115962e8c155825905c9064611482cb174e02441688bad05a62ee415680cb263a01445658063096a07940c88bb31e6e101424b8e810bee482421d8fe100be) (ReplayFast.packedGroup 6 0x8c88984af02d62ee45d283c9065d020e0df8ba900a22b2c12980831749008e0068051037e02f408a802317662e8406f8bb100f62e7456581e9174a05b435286d31e1210fc2e192fb0f85008e03d8b9d00a212cc011416d974207a45d2807b173a014456581bf017a04545d4800d01be2ec4075807702da000c5d78e890b86498c75187c283d3064405e80d3259a014456581bf1752064405e80eb01a6069c92486a50d5a1c3439581fd174e2be40f48bac83fb064400680df1762176c73b4083837e2ea400680511596020c73441bf801a02f406981a7079a08ba0c8c00d01be2ec41928191174a06fc03d8b9d017a01445658bb52226044c5d087c11751064619280c700f62e7405e80eb00a22b2c0418ba302d62ed40898ba9263649220b5c0df1762014456584af1772179c2a940df80f62e7405e8051095a12d45da91130047008c5dc408383e602f40698243236a17549968bb080c302f406981f3048619bc06780cd00a22b2c002833f068e2eac877825d175e020c5d4400d817a033c0668051159600140068061174a037c0aa833f068e0d3c5d5825d04b62ea45d181f302b308840418bae82ab01ec5ce80bd01d6034c0288acb048e3b5c5d182591752044c08785db176a2e847158bb081bf01ec5ce8191062a064411a86ad0e561a943ae807b173a06bc5cf800d00c22e940ac80df175200140fe8347069e08c45d8823b174605ac0aa8ba682d702f4075816a847702f488980d3019e033400281f304422ebc1e78632846302f488980511596154c29485e883fb02f40c882350d4a1c3403d8b9d035e2e7c0068061174a056406f8ba901a6069c8718ba703d23b5c5d141e983d62c4a0c8c00d00c22e940ac807b173a02f407580511596018c7888003007a3d245d18325032105660028091011e2e9c5cf815583f6032e89583af21c101860288acb034e05645d181e9017a03ac069800d019607f43528f0904620c94386815517522c4c5d3823300f62e7403090e323ee06bc5cf41fd82b22e8c0288acb007a032c05e80eb00ed05660aa8ba90196003403d8b9d017a034c0288acb034e01840fe81af03562e7c5d09113046a1a943578f090f0208ec5d8920f17723084341832507c63b840ac423b817a01ec5ce81ab1742444c0d78b9f0196033c066805115960014294823b053211b45d7429980be100c01a852f03ed08ee05e807b173a06ac5d0911300a2135c5654235817a01ec5ce81ab174208a688980eb00a22b2c03e8c470d8107f60aa8ba900f62e7402888211595018603d8b9d017a03ac0288acb0122023c05f8ba7173e018477a41558196003403d8b9d017a03ac0288acb021e2e840d58ef5064a037c048808f258d037e03d8b9d017a043c5d081ab01d6014456580630f6d032e006807b173a02f407580511596018c129824f04aa2ea45d18bab0226043c5da8ba10356032c3cf86a501be000c78d40cb80f62e7405e810f174206ac048808f2592032a06fc0bd01d6035406780cd00a22b2c00291f500f22ebc233845d0b7e017c5db8bb11f5e19e4743840306fe446c6d2400d80f62e7405e80eb01aa01445658063175a06cc0068ba902262ed40aa8ba506622bec06f8ba282ab00345d48155175a075e0288acb1daa2e8c01e80bd00f62e740898bb5036603ac0318f69247607f45d392e90d521462006c15500a22b2c006825904a6075c5d181f31749003605e80eb00a22b2c03d8b9d175a06cc0068c3b174900360aa80511596003401e8ba3032307cc05e80d30481003603d8b9d175a06cc0288acb00c602f4075800d1e2105b60288acb007e0642006c155175a01ec5ce80bd01a60244000800d174e05b45d181f503ae06443528f0904522d945d24229866208c20ebc0bd01a60144565825304822e920c8c0bd01d6014403b8aca82db055403d8b9d175a0144565825902da2e94198882482db4c4c0aac07b173a2eb40d980bd01d6033c0288acb000a0c940b68ba503220244049800b174e2ecc0fd81d7175e489c5d18229176a044c0aa4229800a02445d381fb01262ecc05e80cf244e2e8c005832500f62e740d980eb00a22b2c11481559752055477992488453014456584bd1756096c3f241d78322002c000832500f62e740d980bd01d6014456581d71752044c5da8463228a01e20ebc191011e2e7c0498bb301222e9c005832500f62e740d980bd00a22b2c00281a70452444c5d083ed02aa3dcc36d81830e9e075a114c2290eba07ec05e80d3228e4c3c14c422980a22b2c23180bd01aa1a943bb823b04ba451c5d585cf0cde0cec32c92230ac2122c8e14191864a01ec5ce81b3017a03ac06980511596018c3cf8f330d4a1bcc7988f1d046a06441148ba9175e08ec12c8ba3236a44ec14ccbb10b8618ca11ac07b173a06cc05e80eb00a22b2c0318005034e2ed4889811317422ea478683ed213e2e7c97992b8845301ec5ce81b300a22b2c03180bd01d61e7c352832501aa033c0668005099606445d481150d362eac19d834504422e8c969921d176108860f990ee832302f407580511596018c03d8b9d03663ccc78e8325000a069c0878ba1097a3c349928bab173e0bfc9788efc82db0c9403d8b9d175a06cc05e80eb01aa0144565806318762bec1298ba31752044c5da80df81961e7c7998f490d4a1c04001801123ea))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a3c2b589448ea31a3c18845d3822a0ebc1d583a7110e23242a388f911f6158609c84e70a021e0c3c988eb02d2155a08ac56502290c4649288950272235a08ac5751ad615942ba83a707560ebc08a875114de28b436187b502722a942b0831106c23d9439a87370f4e1e1c3dd85d30a0614e432285f3156616c453e47bb954a106c3dd868914d90c465528a2d0d8629bc09c91530a6e17cc0a681df086e29f420f831118c6083c95047bb94d2106c52e47b792da14e44b747518cc61524766875108611ed6526868b0d22296208ac3a707560ebc08a47298caa112a08ac1150a96158448385738d1223f22b0c6910d1624e208ac5f10229075e17881d6822b454c1b085650ae61ca433184f108a61dc429a909724621ed4516856114ce2a145398a5712ea14e408a841f1acd15863448a6f1502293453f896f136a17cc2cb81390ac229f23dac7b5145a1a2c5638a6f0d2225f42f98ac314b204e456085970ac3083c2b047b58d161a444e947b19a3634346968cc30f822c823ccc33d0a691e3e77c91b91ea2129a3a7c74f11fd17a62f4835e8f1704e447c4789910a04e447647758d222a1a3b8c66324de14d215cc2bd0572375a1ffcd35183e061c1ff4769a1660aaa2f2c5e512691d4627886631e5a20142a48435085a3aac2f791e68a0b0ce41ef43118a0a1e24188474f91520dbc46845238a4627923a6c6510cae4ca234dc1a90d351d2e0d491ba8e9306ac0ad473181fa4aca394c47925191c9e0dd90708e4b12bc91147238962485238ac48d25f91c4e256933c86670d34199470f82163922383c0ed24891c0e16390f08dff01bc90942e383260b8a373c08d179106f6274926c830306f40c046e5820e4a2236cc6710f8d1b1e08c90268d8b0c2c72942dd896a0b72360c1032165166608185988d47016c764469b81de4a5234ac2c522491a360a4814d00ba436a33ac1af24b9199e144925e8c6b0164202849b087518962af8e9e8c330b3c30190bc8a7f193c580415982b214fc22f845b08ae2e220acc1590c3211942308b908c33398c2338b8682b305647324615a40a392a300c2d1048d179e201843a8bcb35f448145e18a9210c476643378cba0cda102c23d0409177e02c835c88eb02ac23a415982b239c22e9c1390a09171e09c818c8b6710dc21e8059094515862d991670621154e55e81691305149e23c842b0949146633685348a27067c0ef43c98a160f2226bc58d1f2d12f602e92928953166c74c4473a51e1032236c535023e439a0a7c05d0a163acc0a7431185e20c42234c68b13dd112e1ac835b05a2187a224cdd7070a379a223c2d1049110c627490cb0a1a017421d80310812100c29a81c502c21dc48c54411808a108c91e80a0881f08443d187310f6216ca203c0c90ca648c2200c5e30c190ffe88b8e2487e736446da833119950fc61b488c887d70b540e3868320ad0f9e2568e2a83ab06ac0ea43cf9e0a16b475e801f0291084e1788768818b167406482130eea07d402b829f01890f362ea922e80e301c489743cb9946326461c8afd18d62cd464340238966008a1e4c05d1aaa10f21e3c09d051230121e2c01f005e052a1e1c0d320a90efe5108a1d0842287a1bfc05d20650d4e14682891b190d1e44889210272234a1a2c103016d0cd602c90328667070c16883dc865f03ec1f683850e1d0cb680c8eed20050c9e08d90f882cf024c0b3431f8372078406983dc862b0cdc35185c685cb04840be42e3824206d40be42b780aa02ca158c62321250a66019827b05020b3c3ef41e9841e07a418942978cce197c2fa42958b56032211dc23b052a2c9c1278d5c852b09641258b248477354459182531a9908d602280ef030e44240b84231873e1572117c02f003a087a114c2950b6506fe34681be844328944cd89dd2296289a10dc6230d0907f6313862483f710c428941bf837e1a3c53a41bf8ad606fa0f4d1670b69075e1079178837f19cc6bb41a7813613048914191836a49da0b6c1c107c105ae327865706b1056629f84631725055686292510c0d04f60378220822b04e48ef850481bf0a3c7f3830c819f1b3409e40cb823a3ffa064c47d0c19031605880d3020e3ad413e40bd820e02c2041c6550c9a0d5a03dc0fb07e5018646d9111077a0f144754051893243640108dde806f0b14175402387f6442a006c499016d0016002832501062e9403d8b9d001a02f40118ed517464c24763402380a2008c0068037017900160288023001a02f400280379752045415a9336800b020c5d2800d00f62e7405e80cf019a014456580050a4e03145d68037174e4c2415d8ba317723b540f985e5068e056201bc0c5175a020c5d2806100f62e740288acb017a03ac00281fb01962e7c7d48037007a2e8c14b821a818b02f40898bb501062e94030807b173a0144565800d0192031407582c126322ee403b86a52656486a041c083001901860068061174a020e15882bf1d51018600680c9017a03340288acb034e01845d682b3260e0b045d48bb51772075c25e86011755018600680c900a22b2c0aa833f00c246bc5d54023801a032405e80511596043c5d482b105662e945d6802302aa09640308ba28047003405e810f17520acc5d682af174e0ad45dc82b1174a031401182290179008e38186a4801b01ec05e80eb00a22b2c00681910106) (ReplayFast.packedGroup 6 0xe9c08a83af005215b40bf856b098a0fbc07083ab0b1613740f3907b05ce008488c8c1305da14dc744907920f608e426e86990a7e0d841c085050be618ec16b8265071a1d0c39983bf0aa71a2c95243bf98962b9c7b28465077d14fe29b91530a7d0b2e1d38115075e00a429b856d02fe13141d5931f05ce0b4c321858b09ba3a24165907920f60cec010823922a6304c29fcadd06e645620f3c4e303cd0dc626c818d8ad60dc444b892f124e063446c44d981c20ebc1d5875087df0e9c2b580e10d1623d21e5c68b01c10d9e0a681bd02910b2e29491191d4108e6018802102a1086611c82cb006a08643b485c0826f19c409b432f875e3d5a070c0e109b20fbc1d583af005214dc19783cb22ca06f429f836681c30e9c19783ef09b2174c1d583af022a00a429b83cb22ca04cc83c856b037a0a14187872f0e8203842ab89730aa629e22abc30f0e6e1bbc39787410f261a1c4ba8a7b0fa205a40e490bf0b1e099474085590aae18343228a930bf217ec26e8a6c8ba70bb417782f1231628ca2a9ca9502d23d8c51b853f93ae052226cc4d9065d14668d28c6689b345940de83af07563aac014853720f2319c2b487ba87df0eac1d780290a6e0cbc1e58a190ad632fa1e5d07922ca06f427486630ee2100c8d285cd24b50df60b48f271d7e171a197c115075e0eac1d3856b11f623e4443890711d6139c0b485570f2a1ccc197868712090cbe8b683611e4e23220c6c16909ce40b47b2406d80da1bda0b3c1690319059674591c30a6904de29a813582d60b4429f406b81b2446c035412b80be16fc7d740e193f61a1c52b40778d16154a036cf1d0ce901ae3388f0b2569012e076915c805315fc08a83af07560e9c14285d300ee19f402581bd22ca41e40a48ad51e0a00bc0148117023e048c090806b198201b47678e85163e342c07a87c303563c7437b868b03b101b60329079037a13a42c78d490ada15a41e19183216a0f8c89280eb02122f5c69d8d2b163e0acc0d98039065e351c8d8848b0dae219c2568d4b1a8a1774229406b809645941d783ab037a0524091811f15aa174c83c84e900ee19f43da8115074e0a1403583c30ada15a41f1806d1d0e1dc494b86710d0e3dbc1be8a371c7d01b62748c590b9a1462035d165037a0524091811f022e00a483c84e90b1e15b47408ecf0dca01ac2978e8921e617742cd85e709161364156806d198e361c5998bed00ca06bc376917680db023c0c381a9178630ac6168ae1096603d478d406ba0f2163c3729165037a052408f84e90ee24a5c3388f6f06fa4542025c0770cfa1ed42e98115075e0eac1d38285029a15b42b4817f00d601b4298812b18a632c40478069026a163c0138c6b24160a8415482a70dca06a465a8c8f18ee326465584b107fa0abc0f5804b01f60594070413580d20e9c1d7817f18a601b414283c30b16076c74e90b507c632e4075810f15fa2b7c00284ad193200e40d882b3065e1b5c1f78cb482570e9c1d7817f0756053433e869d025605a46a28135078642d437583e315bd04d61d383ab075e1a7409581690fc205fc0a6858f004e482c15082a9054e041c07482ad1a16351c6958d251a2603ec02381eb00d204d446488cb039604dc0b3413580d204e409a88f90396059a095c91b02722332035c3a7022a0ebc2b6817f0756053403b867d0f6a174c03583df22c20f8c86182c7064a076c15682d50b1e009c905860b02561a741e58169030a24b46b48d8b0bf2361a095cc6b18a630e464c8cbb196a023c0d4811d01f612cc7a4406b874e04541d7856d02fe15a41d5814d00ee19f43da85d3050a01ac2c781db01d60424081810f15be1bac6298c3919322bf409582b3190e0cc41298f951e191bae34e83b90f16232234ec789118d04ae6298c39193232e457e8005036201941598039065e32d41f788670dae1ef465d84ad0d6a32c478e92bb02550fbe2458493236232aa197c48f0dd501ae1d38115075e05fc1d5814d1d0a009c04a920b05420aa415386e5020e01ac07482ad065e0b4c30583ef18a6328c65d8cb511e6323a1f7c3cb030a35e46c38d6911e6362a1e5cd0b1982351c6958e191a950cbe19783cb198234ec6928d131a5634641258c828797023c0c2811b198e35e46c38d591ada35fc6b2806507f6011c198824b0d390cbe6358c53194631dc6478c99190e092c197406b829a01ac037918f0795073e2fc8f6a80ef1f043da85d3022a0ebc1d583a7050a15b42b5817f07de163c3df87c7125e05a403b9079029a4a946294077920e073c76786e5163e009c5eb80391e0a01740a48117023e33043e186d51d461acc35587bd00ee122c1b7843b20ce34d23e3c7bf0ba60fbc1d38115075e15b40bf856b0f6a342c3e2c169125d1efe1d3856b11e91bb625884b31b0a362c2ee8e8887df04541d3856b075e15b43e087b50ba60eac0ed8103021e0fbc47a46eb89561b5a0c6c18d0dda1bac399879321360c3a1f7c56d0ad60f0c1f1817f0ad2241c3df814d254a2b7c1f78c988f7f0724274850d037a45940a48eab02461f1469d81690d1e2af433187bf0ee11f168b2813309d214341da87c5148219c41af921d252d1f1617881690fa234ac37683e919c51f061d5856b11b11ed61d787b48f7f19643ddc5cd1d0d1ed63c1856b112d1e0e34588868ba7174c34585d30a96)) (q (ReplayFast.packedGroup 6 0xa946de832321920eac1ae86510caa0bec00c805923b21704709911d1c7a04bc4f18523041a320c7b48dee825f2a84342403785960eb41d28ca1183a00dc6de832321920eac17e82fb244a34cc0c4812f1c464764709828b12b625744af83b5223a38f2097cca1183a0b2c1d683a5006e0c8c17e92251a6606243288657075633a418582bc806f0eac6508c1d00820b2c6748119074a04bc7119121021e00dc7098def036a38f4198908b0daa1b6c58e8ee707ee2bcc2e18e5f05d60b242298e570f96392a0dac1b9058e1c0c1ee82f70cd60d6a097cca1183a01040468ce9074a0c2c078812f03ea2e5488f8eb9059e37bc07182ad1c7a395c0d98331036a34cc0c48119200e3c320dacca119d204641d683a502fe3d2425982e8825f307465082cb075a0e941858e1305ba06246999225005e0074097812d05ce1ad41d682cb19420c2c70982dd031234cc0da83a5244a05fc2af8e130512328402080f10146122c0188e51213a32bc72242e98abe3942173c6a905ce2df479f8def043e16f432c85d90ce20912173c1b51ead0b7614480f1194201046748119205d0b2e6508ce902320c2c6b981ab05960b7460e42cb875635cc1d683a506161a845be82411b7a0c8c86482fb0596034c068810504f60f747118e131c7a0fb443c42cb8756090419182fd0caa195c6b983ad0d422df407a8ca1016202dc0fd805903e239142e082cb030a308c69942cb99422df401d83ad0616223c165841f111509061d68057048202c216ec041031603bc09d8eef0d9a1bdc7c24241875a040c6b98ca102022df401d81051c4603ac1d2830b048233a484b8d33023606140d4813b1dde1b3c1f686ab1c7a3cfc1998dee8483040c0808d730356328408c8b7d0076041471180eb01a2034c1d2830b00ae0aa418c82411a66061409d8eef10fe1b3c16d86ab0fa909060bd802f025e0b743528f3f1bde087c1208fe304850b76369841885972df46508ce902321b2a15ec11901e2010409d86c90d9a1b4c35a809f0512384c5ca924f1bde422c71e42398e463edc908422985b6083411442198842380c2d841f1894607c424f418d841e390c037411581aa03940ed406f86de2c52014c02900de045449b86910471045611c8691022a00a41d783a70756063411c82191252079c477888d123a05a427390af205a3c9a11cc02911fa08e408a88fa847301bc482823907560ebc0c681e711f108e610c83af074e08e42b088868473086401483af074e14dc29c823922a60d843db8a4b02d23c9c84c872e847301bc48241e78be6079a10cc029075607e64648691119d079e33184e90a923cb43b88ecd086210a48d2418d80520eac2f88a13005201bc1d781150be206341d5828503ce27ec53c8a8302d207e495b8a711ff61e543cd87850de214042c185c683f301bc2f8828503ce27ec0c6811514f205a4178802909d235ac2f6862915160ecc7b18747137a1d0c32285b683cf00a403785f11d6d06360378029075e06342f8897a831b0ebc348888682cf0de4766415f880615e42294137838205fa070d11b006a16ac8c5407780364982037c9e900530ebc1d580e100de00a4347813322ca15ac515868b157604e44c14029805203841f783b505e615ac0378115075e0eac09b90d706c60c3c397874100ee0e2209bc68f01c100a6070802900de15ac345868f149101be01483ab20dd00a61e5806f026e13740148537075e0eac0af81bd22ca41e42f6924a82bf01bc2f884d900de17c41f78115075e0eac0c64137805214dc03785f107de04541d783ab074e163c2b5856d047204dc1e58371039219c427481bd22ca47b40998eab252e113c2f4911b103e21a40b3884e826f17c41b9406f87de19c407080290a6e04541d783ab00de057c0ae83670ad615a4295853122ca04dc06984e305d2163c32181c9065e18e40f3916d0be60d8419e86590bfe16a42d981590d162a744bc8a2306fa2a7a0f3c3af00de0eac0ae836722ca0fbc07081150d16079c0c64137875e01bc0af81db079600a429b858f07560ebc0ae836722ca15ac1d3909707de038408a81e7031a45b43208341026e0b9a0f3c3ab075e05741b391650ad64a92037c06f01c21a2c2b583ef022a0ebc09bc7c5112d01be33880290a6e079c29a8657074e15b42b5813700de0d7c1f182d5058e430c08a8569057a13740b2858b075e2e6c94b83ab029a07e46228c55185e30f46208c4d1886313c0d582dc83f300a429b81e70ada15ac1d386710a6a195c09b806f06be0f8c2b482d518ce045415e84dd02ca430c30682c709c6162c1d78b9b252e0c941d583471ed6021c3d88613254904de338853502d604dc1f1406f805214dc0f3856d0ad219c429a856b057a138c0fc86ff00de13742c583af173613cc27a8c67252e0fbc07083ab067e0b2c06c82190bea10dc3398087029a0b9c1c683b925490e366818d37163632f469c84fd08be1e42173cc49188a0fb461e42cb80de42ec89d809505550af632b83a70b1e08e41af82bd058a0ba48c642bd80de190c169913b216a451c1554239956a0f8a0f3c1e7005214dc2628e8720f1079e1d7856b01c20eac2a980290a6e079c2c782cb074e04541d7856d02fe15ac1f7832501c20ebc1d583a703b60cbc0a680eb22c2043c5738c2f188a31046248253057a0edc77a41e78596) (ReplayFast.packedGroup 6 0xccc71347fb84aa1fea40cce1f1c3a11645b343f387e62062416d0a7087920ae01880210295209e12e825b04aa363a412cb43169217e459c482196822d1422a8b3e903320645ac481fa302318240ccb5308aa2d523fdcf0116e617e45af47f784aa0fce1f9846308ba37ea1f9c3f31c011fc601d803900091fb66ea8de51bc11f9e5a58b5683b303d40ec47e388c6116467a47e18a6e119422f8be904b2371230ac6150fc2487c5be4217842e2df422d8b78842f117c10b47df8fbe391a3f0d1ff08aa2dda3efcb7f08b239323edc4591a851c2638482628c53345c59945a5a1d21694314464588ea288a169c2d30d09140e3228502871319445f283890d091f165bd8b810bf22d82347c68f0f8a27a23ecc42b1ce91f5667688f88fa3007c04247cf96c648bc32147cd8456285a3e5c2531c351f267338f03041a276a3e3c2670c2641fa3e2c56b24d11b162bd86c48f6b03f479d4771911e365447f452381da1ed21e9c59b0ee10b761e9852281ff03fc16e466781da199a3e0c4c126191e6e07e879a87cf03d41f3472782221c9a3dfc47515510bee04782fa87130e6c1c447bd89da433218ac65d06291ede0318f108db300c436c45e18cc617823dac04520d90f1e16c83c68f6303ec977479b895a410234ec41f083a245a175c0d905d501c6038869c8c6f0f5c31b478b85de1e2a3cac1770ac51e4e506926b17ba33f23c8c689120d0ba607f82e88f1704e472c478980ba052a399d0f3029510d627a878487b30f6431891aa885b10b42cd84350e651e1633891e88eff22440e889328ee3167c28c476989c2136c07447518d2226e23a6c0330042087a101c2030c151d1e588899a8e8713ac32c47338ab618a2381c3d901d11bfe1e883d301d11bae0a386ea866b127c19a84a28de3340428746ed838e03a2375c14300691a1e3438f768a8f151c83c456f8d0e11d43478a6683cf17c40f34281a27e0a02291c2ff038a070499c835e857b152415e44758ad6154a13cc65f0436071c23a862317c6086c13c82cd0a4511d62b784748daf04c40fd80348d9f19648238507093d1b2e2e5918a8d8b15e407446b999ba332c12c8b088d4715ec1f040f1a2ce03c2317c20d22960b6c846412f9cbe18ba012c025025d0cbe012832e86fb00941be42e7804a0b9a0f9c02503e50d9e012836681c30094070469f804a1a8a34ac0250d2901ae012806a8803009420041a7804a069a2d2c0250b491a76012881883fb00940fe4699804a3c82339c02521dd18e601292268c5f009451a4629804a29522fdc02524e117a6012862e8bc7009455045dd804a446a182c0250609174e0128f1e8b8f009441745b7804a46122dac0251f6916c601291248b3b00948804583804a30ca2b8c0251f6515b601290b48ad300948214561804a4112074c02501d100d601280348ab7009473c455991ee1a3c4894421884224222abc2cd043511d6012915f09ba15c47d986430c4611d43174553921a1a4447b453fa2ce452a141c28317ca0b34342431998c20c643d54523804a15bc85d8d3e89e714841ad4279a0b213cc90340c584f2193c062427988fa167430683992461032605384a2818b00941d490310b3a0314064843304f20e54173450589f21962280c1d1121913e601285e289e716a491544e3804a025495780351cf210a6214850c87e711646fe406787e6019c5df8ccc89b30fe421144c385e24352250c4591b05113e2568444884b15440b843ef817601e2012c86d0fee0fbc8e98025109220ac1b787fa87730ee46dc40258fda00921f7c7f70fe21f8c1b487fa8797094459d43bf9b7236441dcc5c51b810ede12c8b5a876b099c1c387a0871b181c30682cf24b10e26166874c86fb136c2708da886e3369c33c8db286cf3cd467c435d9322267218fc31f187d0cf619e8189030e31a219ec005030a2faa199c5f91c410cbe04b8ce0863f2f6c0c5818517890c663908e08850f0a1c5f942fd8926011422a83f90c661d5c212400fa54e003c25042fb811a024c5e942f38ab613048e142eb81ae0e941f142e985ba1dfc25782b50c390b9e32c81f389f213dc01a41e583e6079216ec4af09a90b2e0d98cfa857b454c33185f103ce3cb486584e906ee3a1c236427395d24aac2e0426989c6190a120c50b029907d62d582730c1106e634f83a2836b130c8fd412f81322e12078c593041e16d2033c32b1b2500de36289a1041a083c4f0401999420c2c1d283ad0032425c699811b0756019c17b90c904823074020818902761b2436686df0dee04bc1138e13006e388c163907505d635cc07581a91f0a3bba01bc04101e20a2401b412f8312046c71e90491c262e547c3406787560eb41d28019212e34cc1858ca1036a00bc01881290646090460e81890082046c09d86c90dbe019c7119121025e384c0e190491c79019e0c4811b008204ec36686b50d921b7c078803701420a242458e13172a447c75c82cf1bde38f472b80670362325425991ad1ca2154491541b5a0ca0062097d1211c2641248838e3c806f046c0c4902e803300647118037059632846748119075a0e9418583ab1f1e0d743508dbd2192007402c8b7d244a39147898d330d4e3bac09f8e55025e38f42c4831e825f3c4c352870d04b203dc35c8def172a384c0f5828704d1006601b8095059633a41d683a51942))) (q (q (ReplayFast.packedGroup 6 0xddc8644227875209fa078c93d01e2467c11382b0928b14a4750493d87524752078c5f3211101be078806e926b14ac29981f6925b14bc29481f69253034c06883dc8c6712ac2468f4c85fb18cc3af86b3210e083417e4925873a43d2490c03f00f24a1407a8d62923f1a444df45fb8c7e17ea48ac4751229243e4d8868b1391219e00e88669193034c82748c18c0248bc762480f8d2223823efcad1067a11745e5479392aa25344a88947129e336c4a5478595c61f7a3a7cc1b15b2116460c45ef80c601a45bc43cf993e2bc422c8c9c878b1e146db437586063b0212dcc17180a0e148b54207948623020f2c3cf0cb105ae0f280d7040e096c1ba83c50f460bdc1b08fe3074a14ac0b543c586ea17bc103437585ee079410380db01b2035c0668361231a3e1c175824d8be61e8a103c1e5040e203a0f2c1e50bda079410385f106e907960f281fb8be6235a0f2c67104b6081c1b081e506ea19ec8c381fb07560d84338825b05ee0d6c28d88cd049a1d3434f424d86c2096c103837522da0eb43b881df049a22a20fdc67106c2081c0f283751d9a19ec12d836105ee0eb41e291bd0a42433a0f2c67104b60bdc1038361075a0e9419183ab06ea07ec3a6916d0cf6077c7a98e6103ca0d6c84b851b0a4a403c02b88c90f26223a0f2c20704b60bdc1b0890f06463d4c1d6837522da077c338867b074a07947698057219e425c2928869111d0dd61ba893c84b7096c3a74919892e3d1a169c2d31796115419ec33d1a120cf45ea8c50922f46f455b8ec491ef0b4c01384571795090e0ae88cd00d6090a3a7c2070e9d05ae09a816a919b19c448b425b8be60dca12ac05f0069093612a824d04b62c92464c9c310d2254a12ec769094d095e12b825c840f1a3c10387ed8f461fb20fdc4e903f642c2457c09d1b3d081e1b0916d040d229e34588c8904f229446687c186de23ea279c4f310f91e4623a8a668e8f1a4450b42078052081a2aac8d5041e209a2a9c747162208344ee4207840e19941b087c105ee19ec2f885370aa622bc486891d1266107c86e87a90f0e155449491890a420c022a9c361115e1a442a986650cf617c429b87909103246445347c18cca0d84440867b0a6e17c4457869111ee1e463c888f90f82107c3d487870aaa15d447d48af86c23b32440c8a711fa0dbc46744f3910e0dbc44042078cca0d84103867b0be222bc17b90c9075a15241e2891f07b2090c279491f923e4a7c10688ba923f4a8c10686910d1227f248cc691114122be2d787bd11331a441ae482791aa08444c9425d98de0974575425784ae096c57743cb91320f2a12acd4d04aa2c8a1e5c82707962cda44cc257049a096c5a647c98f9222621a8c51b06a1226644c820f115d245e18191e29227015c05e49058b521462479cdc51b8e117441043e18cd60f82478d1c70a1907ee0fd900e900f420c86447c98422418a3e0c8b11142452c48047bd8b5e1f223abc75709b11d0e1ed87688b9f3b4c1ad440185d6173c04143e3a29e086c0e3876882d70f8c0b543e187aa2dc2153cd7b07c10a860198d4082eb457c26e847d1d6a128c02c80ab054e0a843218407080205d40fe473f8eaa3fca32ec3d50e7d106e48c891f0836243a210c69d08410e262c9865c840308041c44435806210d2102c5a7040913b632987c0885313b421446cf8e861b3a1ffc3ff1ae91b5e3de86d689c70154271437d89ba0df211ac1a904690e1e13383868f0b2cf422c8db88e7f19ac10d473b81ce1cfa394c8070e762d02180c6530e51081618082048de313a486586f11e0a1e140a448d39d9e234a025d01d0095236e33490ed1b5d235e3d1919e91a7423c89680889197397c32146db9ffa1b6a463d0351b690dd6454837511fd1e8e2b589e913d90d7e335852b06bd1e764018f510b1d0d161a28aff0b1d0dae1b58e0c8e77201c5aa824b16d5197632e822b0f3a452a141d13f0505181e39d87a32401155e3478a3c888f188c82c86070c9a088c2ab8446913f007c058489785aa43da44ac5491d25111e825821a85a72f3c5f080048493092422382d2844739fc11186849083182430585a90901192e01e864a84d302c4082826889f313746b5402d805a10f48f7429989f20a6401a47e78fce2d7223fc03508fe10023f3c65323d509a6882826889432cac42084630941131e54883bd148d0fce21f84c700660fca210c90b0842243a3bfcb290fce35ba23dc5a905330a6423d43f38b521dfa195c61506560fca3dfc7bf0d16297a3f6ce1712091f9e22c8d708a03140447b44c788a6131c21f80e704051dfe89886068c1b1dfc480447b88f61832199c3330fda45ec12e87e68f271e4c4f3488d911a096c12a8d988f272b4412a8792911b2d141268b5884a3094430a487988b2372a343c6871eee2ac2343c687154521b616291a6905b017c416486997962b4422c8bcf000a21a40c38c4a90d3318c22c8c648fb7118c3ed4867806210f2432ca031155213e1e686428fef16842e047e3909e2d3a195c32b16161f8c6368b0c84a30fcc12887f716d62dbc22a8b6890c70edc5fd8898909f37ac22e8dee876f0edc8f88b4704a636ca1dbcde3076e366a424c05d0e6520e65a38dd108ba373241bcc35049e118c6e4482f80ba10f23fdcdb908ba36f23e2c5bf10590cce199825104a61f12199c7fb1c0e) (ReplayFast.packedGroup 6 0x160417a80eb18b61adc35d86f90f02133c063901882ab05546f580d5080625120aac10117fe04246af80ab1be2027c6f780cd045a37a402981550916123c6f6840505e648cc92a89750aa234540c381a9046a05c408b811d0a0a14cc66942358dd21e043984155813e37bc25681091abe02ac6f882f50f361dec3bc8f310eda1acc805810117fe04246af8aed18fa03ac06880a102aa060c0c3855105ca3452116c1091abe04045ff809f1bde124c3cd81cb8ef63cc48e040ab8a3a37ac0558bff045a10ec6f4814b813e37bc249810b1bb60bd40a58df30e4a1de435981ca829701a404f8def095a124c11a8de705ea03ac0a58af70afe133c7468712846b04246af810b1bb602343d886b10395052e04f8def09260fe4256806905ea15440a58d150abe08e46f6414b808a027c6f784930212357c0858ddb05ea03ac0c38c5d046a10441598117023613ec6f38c7d07d6013c0a5443ba37208b60558bff013e37bc28e8deb05ea035406880d3019a2d3c1168d5f0b1216c42c280430c9637a421d8ded08ea15f42a882388c97357c04f8def0c961ad479887128c97162401c80eb0142060c0ef40439bb636443258f79008510ee202858900be16fc73084bd08ea257c21d87e90a42452436b4585819a0354069851d1bd602ac1168d5f0b622ffc04f8def0916123c2498ded1bd210142c286a9195e192a2c2c48b01562ffc04f8def091e37b42498de9080a25d468a923305e6033406a80d30a3a37ac1168d5f0b62376c25680690a3e148432c8cd30bfe06bc64a8df2845b2ffc5a7809f1bde12b417a80eb0f6e1bdc3bd90611bd208b4267869b0916123c26acd1509a3495c6f6422d813e16146f7415581d6034457680a10e461732055c51d1bd60bd404f8def01d604040828b4f126a37a402c81550c9601e401d8c7d0a1625e405587c482ab027c6f7851d1bd624d46f484ad05ea03ac35286af0f02134426a848b02a9073629083e719a505563ae870d00b2040c6af81051bb6040417a80eb045a37cc0aa8ded0c6a16fc34785f30796271a0aac2b50eba01a42359247216e05542e181cd14c21e42116c2f501aa08b49088dec926b04045a78deb05ea03ac01f80790d4a027c6f7875d0e2521de142828d051236446eb805f10ed06d62458493036a10146f447b785ea1dde35487068e0b1a94383464b969e0f2c3258d908c330bd404f8def01d61352269c1731bd10bd604f8def05ea37c42338b4f0216376c22d8deb08c237a40b98df3056a12bc0848d5f0b0204045ff808d01d603442988cd300ca06ac269839b200a123c2e6cc7d0a4704346f6439b83163bfc20c42f58a3a027c6f787e31bd6115416fd1b91bd108b620281b5090610ec6eb85f70b7e43946c841cb80863d4c6c8411388ca117c6f4811182e637aa086c183030e3454090822c8147455402182850512364430c8dd6813f027c31d8df2813f04345a7810717fe00e407581cb013e45f403c809f1bd612d40898ddb056a04345a78063020e2ffc04681111abe03ac35280a30f3e06a468a409f813e14746f8409f81d6044c086810717fe04446af81cb1bd22d3c01c84651e7a0b7c35586f90d4e1acc35480631bb6035406980a31a2a061c0d485230cce028404f81d3192a37b46eb848b050a0fb425a82f3223e379c6f5839b08163a82051c6a70d661a940e58de90226376c15a810d169e018c0838bff007202340888d5f01d60bd43d8879f1bce06ac6698127014612446f6855f241a06040c18667073e375a051c0a301420a240c1912b1bad0bd6089810717fe04446af81cb1bd20b7c35386b301aa033425a84b31bd637b420591a109162bb421f8ea718fa14a42e690f30d3d0b7e35386b31bb6364417a80430e0a31f42488183030e37b412ad27f1a29072e0898ddb056a04345a78063020e2ffc01c808d0222357c07582551bd612d43bb8df108be3cf435286a70d5a1ec43cf86b30e56379c0d481ab1a2a334c3db8d910e0a0a340e583cb05bd1ede09380cd20ca19c41a489350ce51dde12a8deb096a044c6ed82b5021a2d3c031810717fe02340888d5f01d6261c35f86b30f6e017c01c85bf0eee1d3414280a31852122c63e850b12f11ede0468b4f00720f2c3db49878222357c4bec1ab125b14846694777887612f42458aed18f909562018e890226376c15a810d169e041c5ff8039011a04446af853119a609542598ded092e3a044ba85511a2a466c2f68ebb18f909560d5840301d603343db80dd0796045c4968254878724740e8888a865f197c825868484bf1ddc567413184be452a08ac11507860cbc7e6813083e7158c8e381f292f717747c3447f82f211fa281c7870a0525e62df843692eb157c91546ed89761bb24b9c6530caa04c24b7c50b2149257e283843c92bb0244829495b92b62574598845b1665257622e845f1b11256e6c18b2d08ce36124aac1df18bd254e22e87f092a322643de48399072226e93d846708b62d021f8c8c507e2226a4a7cb3b129b36b422f8db2929705a47b649498456255a3f8c7f100f1251e0b58f7c86532eec194833117fd18e618283a283ef19640fb812d0c7124f62f9919e90db2aac5588613155917665b185d910d9239e08f8fad0d3d0dae0b5836b11cd1ef63de8f03142a082c4fa4161810e0214068801d02c10f2e1e58a308563)) (q (ReplayFast.packedGroup 6 0x166c60a41118222010c02e8faf0b76049409190f31b5e198c8cf4111808601748f24101a3ca1e22021c1111bde06d46f88145121a010c6f581f7080614240888def02aa2d3c0da8df10202334c0a280010b02357c26281bb234a3a9c1168d150cea3a8c355870717fe06740ee422d80ba025c0c981210ba6054a0fbc155169e04446f781b51be20404669814509f637a486d92850d4a1b4c0fb85810472357a0fbd2850d561d642a0415580023e820a2c00108c2119c6f48b4f00ba3a3a080c04301ff14c46f54043836a37c40888def09f60004220845b09d2097c08f822d0b02357c79181bb10023fb42998b4f17fe1ffc0ee81f7007205540c181451bd203fc6f685dd0202010a12fc4e9036a37c40888def08b6110429a86690cc61a1a11cc67505c63452116c1b51be204446f7845b121907de389804509261d5a0dac1111bde07dc2a481b483ef04446f7850b1bd2076427d80011f422d3c01f92850d4e1bec26c81e38a3a37aa0ecc00108c607367d08b4e836b142c6f4849317fe3be45a784630ab104460008f830002122c0888429036a37ac25c9079093a0174284842f17fe3a9c014900f1d1e012e6c88b4f0c82376c1e5828d009506d60889079022237c424e849717fe37b4767815b969e055622f814b9f7a1c1a094c0010376078a088c48b09f6142c2898de922de2d3c6af81110a3a45f2088c0f5007e01e435286a70da61bec26c84231bd6004c29287c319a503c61428289051a375c0788d90821b3c8c6af41098342357a044c089169d040e7478b4e82030174968897a81ff1b642018ded215a37aa021c09b1bd6017434f85050086122c91940eb81e63dc405040cd895e178c6f940ab8926104204fc001010d00f632a86510a162122001c18b02190006001809f1bde00046f4803d169e4a1435286ab0d5e1d7436987550df21e043898deb0a3a14c46f88cd3020619d46f38d15250e06cc0968c7d0156357c17185510abe11bc6f640ab8b0232343198183184637b201ec0011bd2000c17a809f1bde03ac068810b0202042401e8ddb17fe357c6f5851d0a6237c4669858103560e6c63e804f01561ad435b8f1d0f1a1be433a854103aa345427d818321223312055c09f1bde316c8438183030e0a2468a8dd70732054a01ec0011bd204040a58bfe8003027c6f78001095e12b40888df28003000c04f8def01a2000401e8df10a3a14846f58cd323722d3c0558c111abe3a8c2c486751a2a0e744928575180d00f6000803d0a6e000c328865705ea027c6f780cd021604240298ddb1abe160407f853508060c142ee91a51db2170c33e868305d237ca07fc0030ca2195c1a481290a62439a01ec00100062d3c07f803d19a503fe04f8def01fe357c08186dd0f022b3a081c0ff1abe000c3a48675064a322468a40ff80060bd406a80d101a615b45ff87070d4a1b4c07f8cd30cea34541ce89250aea358207fc003007b0d2409490648003000c32a86510cae0bd404f8def01aa034c0668de700022ffc01e8d5f021216c45a78ddb056603fc0d881b31a2a334c2988deb0e0e1a943ae844f24220fdc6f6897503ee122c02140ff969e018c04682f501d61e7c382403d9bce00f406ed1b9169d00f60d6800117fe023400182f5013e37bc0758063007202ac6f88581007a3cf435286ab0da61e7c37c82b907761a6c646815b1a2a060c66983a1212d000617a809f1bde03ac080810502062d3c6ed8d5f07da06b40558df1007a000411640ab8a3a07346f5403d8b023d2c79e4003813e37bc0da8bff03b237a400184af095a12ac6f98deb1bda14a4297849b232d000e0da8bff015637c40aa8b4f0206357c04f8def0b0241a40ec8de9036a2ffc0818d5f02aa2d3c04f8def019a00ec01e8c7d1b22000c6f980dd1bd60f9c66985330a56239a06ec1d909a5000e0018007000202ac6f881b517fe040c6af809f1bde16040828ddb05ea0ad407f80dd0ef6334c7988531088a37aa116c0630f62097a0ecc0ab1be205545a781b517fe040c6af809f1bde16040828ddb05ea24d449086ab0d5e1be43c080ff1be6186406381d907da379c3418ad71ba506d611c8de9036a033406a80d3045a357c2d88ddb02aa2d3c0558df105ea027c6f7870722aa1a943578285051a0a243aa87811b22375c7d190bd1be617dc30187151bd908e60da80cd01aa034c1168d5f0b62376c0aa8b4f05ea21dc8aa4235895637b20dac0cd01aa034c1168d5f0b62376c0aa8b4f007202ac6f882f5013e37bc245848f092637b46f492330bee06d46f984af056a1c1c352876b0c361a2483441b58916027c6f7848f1bda124c6f4840512ea345491985f705e6033406a80d3045a357c2d88ddb02aa2d3c17a81b50f66375c32c82af051219fc11a826d0eee1c4211ac383070a225c6f3422d82aa2d3c01c80ab1be20bd404f8def0b023cf435386ab0d5e1acc37c87810d3634541168de9046a122c24784d0846b0bd404f8def01d6034457680a1099e31f42558522845b05545a780ab1be200e417a8f3d0d5e1e0435386b3013e37bc2c080d10926316c3198aed0b9904360868c7c82ab02ac6f882f5013e37bc07580d1020204245ff8d5f0b0205546f48493045a060c0c5818718fa345408682e51bda1544255873f08dd08b60808bff013e37bc0aa8de9092602ac6f881091abe) (ReplayFast.packedGroup 6 0x10420280790d5e1e044968c111d4612b433a8d151f4a25d2088c4cb23721f8a081c0010112000428e8df108ce37bc74084970aca3e0a022c00318fa062408d86a50d4e1b7c3598171000631f40c480010362379c26085b70b060112080c3a90301033606686b51e3a000c63e852101ff106466940a3896e00042c384e48143000c63e8185023637c40509003169e028c6f440cd800631f4245849915da2ffa03dc0010d3212dc0018c7d0dc63fac03d8ddb0b6a0b1c224407b800631f408d81a90dc605c42a880010d3203346f9807d1bce0b3403d8deb08163ab487f85a320f501ee0d4808f00d212d403d40cd85920b546ed807d1bcd028e202805315c902860018c7d035240646f7804301ea0c9c6f485311d0237ac2a8845f0e95010e0d4800318fa046c6698043169e03d436383270dc637a40b8807f8aa23a02021c00319a631f408d8ecf1bd2400c02186c880fb03ec7e1406d8916123c21c805917fd00e60018c7d038a06ec0e08cd31abe34540c281d4800f13f44854003800e334c00180fe800f000c6f580390062048c09281f702aa2d3c01c81211a2a001c6f492850d4a010e36986748073001c6f4816f1be2000401c8465039900e60368d1500fa04a46af80071bd200e4021857f000200fc35586f90d362ffc02a8f170756052203ec0071bd205bc01c8043000206ec2c58def02223c8c5a7807d02022ffc2578f17056e37cc1d582a9004a4ac447884e280db001c0b780391736054c28683a5029900fe01f8f3c8007010c00180070a8d000e000803900062ffc0148f168007000c0218007115d000e0018ded000200e415b8bff000e37a40b78df108ae052c0e64003800200e415b8bff00fe37bc021857f0006334c2c58d5f04aa01b434d400380fe37bc0b78df1000e37a401c804312b22d3c2c581c5241a357c001819280ff05bc6f880071bd2115c01c80430afe12b408880f30396133a003c16f1be200e40038deb014237bc3728bff014637b40ad80a100fd028e0508def000e37ac0b78df11d9e2d3c22f80a11bde3b3c5a78405092e00e43728bff0e0e1aac3ac80a309f6370a051c16f1be2010c2bf85408143001c6f5816f1be200e4000845b01421dec35480a31bda03345ff87070399033624d82b68143001c6f5816f1be2116c021857f02aa2d3c0508bff0e0e1aac3ac868f0a89028e0b78df108b64b72003c05d0002040c02180071bde1374744805d03b1001e0038bff022e010c03e848b091e37b42b28e8a80fb05bc6f884670e0e1abc3c086ab0df21a9c35980ed0072010c2bf84cf095e12ac6f98ded1846026c0518d151bb61a6c0668d5e800f05bc6f8803900023c5c15b86e50936122c6f78ded0956055c5a780f908ce02843bd87790d521db4932807900fa364400382a5053e11c40b9833282af00e4372816f00863c8c2c741178002045c08f812119a634540d7822d17fe055c36e87810112028601c86e51bde000415b816f1be2010c2bf80f908ce0282116c403023e334c0908d15035e0494091811702de37c4021857f02ae3c7475186f70d561a6c6af8f23169e1c1c23381f79bde077625c8ea0833319046ed416f8a3a000402180391f422d3c2bf8deb02de37bc3f184ad01f204046f4850b0332122c267877b0d521c1c9328bff1b220aa478b4199820237a407c8039008615fc00090b31b862ffc20287071bda1abc247931682df161c02141018072010c2bf8111250a3e447a64039807204020a7cecf169d0286245849b046a133a01cc03903323452022cdd70cce376a01cc19f1abe461c5a7803901da01146f4805d0086060c2bf869b0dee1bd41d686a90d661c1c050848b02de053c6f8845f1bd63a240ecc5ed0bcd05be2c7810d8a3a1f8a078c1af0da61b7c3cf8f0d02de0ab41e0832507060f746f340cb9be60ad46ed407f9d9e37ba022c04501da03bc0868b4e808b010c000807f1be2032c6698fa1008a060c2bf8b4f184e37bc2c68d5f035632b432080f11bb5032e03f85211be101fe0c180010196334c0cc807f03273454021857f08ca309c3838def0d561be434d858b1abd01fe03f8b4e8197010c022818303261d8c35b81d9014237ac24584911bda3a2c2a881991a2a06bc06541938306010c2bf8ea30df219d40ea8d150326357a0ecc3f908ae01142bf91c1088a48446f780c7096a37b42c58df31abe075465686f50d6618fc0508ddb09160a243968dd683a71c1c076906a833b03f401c87070d4e1aac35986f90142443c34d848b09a904a60aa8b4e822300042458493056e2ffa080c1a317fd010e02181291abd010e0008fa1022204046f48043033a074c0ec917d1bde17c4415907a83a706740dac501111106760008fa1169e04046f48183033a37bc0d18c2717fd06768b78b4f01ea068c0808de922de2d3c01f8183022200045ff819d01421ad4354870722fa17c480b843f09490676000848b092240dc46486991bd9044608880430a9d04466f8804322a614ea080c111008601740804111822237ac0218125023e0484759886719a6345424581af0cea1b7478e8ea30f021bdc0ce8df107a6236c29a86630a7a06d45a78f231abe1e6c6f7849d17fe061c077868b03a506d6355845f18221c1c6f7849d17fd067602188670a9e198c0a2c5bb21e5044602e80431f5e04443c481230d7a)))) (q (q (q (ReplayFast.packedGroup 6 0x12ec2ce8dd70392003c6f682bb0046158404b80951a2a06944f38bff0fae124462e4023801e37b46eb85f91bd2000c63e8ddb1fde36440f590e518f61c5c5ff87730046122c05540118142053c0e38001014212ec2ce8dd7008637c40078ded0126000c63e80f50022117c0898deb1be614c415d919919a500460018c7d0076071c00080a1097616746eb8f3d0d4e1acc0088bff0316199c0cc40118d4e3bac352870d0d5203d40018c7d0076018c0e38001097616746eb83b3001e37b404a8fb90dca15a43768561050a060c6f9917b055a376c63c895d04da439400881a9201102860218df1000631f46f78581008a2d3c01d9068808b01ec04440438a3a010c022807b01121f8a022c043001e37b428e8deb096201a4049800318fa000425d858709ca122c050917d12fa190431d8ddb1be603ec15a80450d7d028625d858700021394245800f1bda14746f583fd0962000c63e849d17fe062c57686b10eaa11c48dc800f0c8218ec088917b00be16fc14e886a80f7000c63e818b0025013677c8b4e808b1acc5768088808714746f5800f1bda000c63e8521242202bc669400f80862ffc0268d5f000631f40c58013001e03340514043808601146f54043809a357c03d84991bde122c0218de90142345404781a9016602dc260809b00020ab407481c71bce0b0415c82b31be6376c301829b113e09f205bc04d1abe028468a81a9011e130403d84991bde122c0218de90136000490b83a901660ab407481c71bce0b0415c8df3016b180c73f40b388aa12b403480fd1e0d02860cd80010abe308c050813680f701ec6f7804d1abe010c6f4800f000631f428e85211bd6334c2568455207e02be75284188157258c1d791d080f7028c007404d801e01345ff807b096e126426b407b9bde010c6f480ab0d4a4a1403d8b4e8157010c6f4800f0eba1c4c0f1407b811201360218de9000631f402680451bd63d446f7801301e6124c38984ad08aa060c0c48f311a2a1dec1f28190809b02740078b4f01da14745a780431bd2003c0018c7d1bd645f43f886a50eba1b4c81f80c7082e24b2022c51d001d010e007804301ba2ffa021c0590002126c05983af2281003e022800f17fe010c057800318fa37c424d8de909fa12646f784610a2a01ec68a8977000631f400081851fbe357a021c00318fa003c5ff8045093637a424c8def0a2a122c03d8d150236000402680b10306010c084404d800631f46f884fd009211840268057169e364494286a70df63bac213813f04222632022c4c1000631f403d8d150236003c5ff8df10002033c6f48045016e02d48e8818300422d3c801832709021b2405d8551205501160018c7d019e37a402484c100f6345408d808f001e2ffc6f88001050a0114010804d00ae120480a8b4f1b2215442fb806308ca1d2c6af81a7055a09c46eb81eb04d61c443548017250a01e41fc8def015637aa022c00f17fe000489b4043800631f46f8807b1a2a046c80186cd03520cb46f78045038a010a067c00f17fe00048a083af216501ee0078bff0002157c0e0807b0306308c0bf80a1803a0e9c058407b80f637bc6f8800f17fe13042af91b31bd211840018c7d09fa01240e08001013603a40508cd30232400c36486d10e1a1d743ad91c11bd63a2c82f848b084600540678137032a357c2c087b4819f17dc156838304ee09bc6eb40a18abe130404d8001024e060483282ff0dfe3e1a03dc00f17fe157c0cd920a801f37c40018c7d0082003c6af80ef0316004c25b807b1a2a157c7408de909fa028466981191e7632042bf848b0fd219a40b240a18abe0404906407b801e357c0018c7d0316004c6f8811b0352010c0e280450d9a400c0508de90dea3a043708424808b1bdc03d400f9be2026c0018c7d013e2d3c07680cf1bd6117c383800f1a2a06241938045002601fc6f4400f813e2d3c6f880cf1bd6117c38386ab0eb2000c63e855f001e3a046f484fd0a85003e04f8b4f1be2033c6f5845f01da37bc0098183001d033e04f81bb00022d3c6f8809b0006033c68a855f0e4e004c0c18e7b02fa04b408a40cf881603b40018c7d03120c9c09181031bd1003e9068cd3095a00042af81a7026e0ab400781b30726379a055c0ab1abe000424c84bf09ca06840148344815703d40778b4f01133be45ff400788ca001a03bcb4f00ee3644000864109ba18ec6ed83cb1be603dc15a8f130d5a1cac37e82e117fe0a148a040778006017c2df84dd086e01dc809855b0b0e143a009cdef01e6000c63e8041021a37c40448de908c213f462d80ab0d6a004c0674089821a37c46f7800318fa010400081171bda123c25580eb08ce022208bc117020604346f88def000204946af8581033a0222092c1170206100c00080890247026c0018c7d00821c1c0e9848b1d1625d42a880451a29045e0868df11bde03cc0018c7d008202746f5845b095a03ac245848f1bda026c20281171abe25d417992551a2a143c2a88123169e01144a94123880a014c21c4117895a000c63e804108b603ac2478ded09161604398877d0df21a6c4ba8d14821b37bc0018c7d0082043428e8deb05be12b4249845501d504366f7800318fa01045a78c271bd204340e9848f01ba37b2088cb4f1b22376c1e5880881bb147406e8def092e028a06ec0dd01e604446f5800318fa) (ReplayFast.packedGroup 6 0xea431d86410bea0e4c16b80a3048a488400f84eb017a40cc25240a389ba3d1c1c9863b074e01b403e83a909c207841d2817901560d6433c8f510d1a434c00480af01461b0a004c7c9001102be6ab8c571a9e073c6ad40a389ba17943b880a3036a20946e7804d14de119470240ab8686148433d40a58fba028e1ae81d10f79027e2ba809e81431d444e8409f8946127c02c806d074e01f41d481f1020a190c03b85d503e605e42e88b9b072e171a03ec47d0fce101c14a860b08fe05dc31381fd0ed20322016c01b0fde00b203dc1771c161e5203bc4a3239607c2036c3a907220e54036847d25960e9c1d2807700f63d6403c913e80f711f423b92cb1022027c23c8ea100fa190c24b807a813f2e5c51d8659052e3f2203dc4a70a1a43442708fa100f617c433b81e480f717d403d8521250501f623e84990936190c2868b9714761b3c33b85f480ef15dc1ca806d08fa4b2c1d3847908ee01dc13a82c3059e190c26e807d01130a5c26f407d80f219642d685f11ad501ee1b9868f06f6081c1e583c5138d01e633686630be901de04c827d003e44fc03b867f19d501de07487690c86041421e84a680db0e441cc856309d613dc03684a3094a137426d843d003e01da036c3a707520e641c8806d016207c400f84dd09b601de31d85630ca6193c90c8685238a038c7eb406d8732158c275864f072a138419a4069869e187a032ca95159207444c1406382d6008a026c8a7008a2362025c3d505fe06e2023c63b07b2190c3a191aa808b15ac0fc40439cbe3bec2da403fa40617148fe876480730e941ef40239efa0fc200bd1f91701004e2f888c0802311942338dab1d1236c2004c8bd11a2082c45440078622000e12b8c71192209645784001800237a404f8b4f0026000c63e851d0a5237c428880068003004c28e80011bde027c5a78df108ce00240098403001e37b400185291212143c03640098002003c25180091abe01640d080091abe00a472e4001813e004c000801100ee405a008c01300462ffc001848b0022334c29290cb0256027c02540118026003c6f681731be612cc04f8b4f0012357c2c580108027004c7a880130012357c00b81b71bd600045a7803908be3d046f840398072003c6f68deb0012357c0a58044802700e40048d5f0306004a01cc0170012357c0db800103b5004e0098044804b132434191a8802f37ac0078ded07fa334c0128043002e1b5477586b3242200e40018c7d023201a40048d5f012600047948d91008e1a5c01f818302760824052804583422ffa01fc0091abe06ec00081e1180216246f7845b1be1005e0078ded1bd6334c01283fd096200e40018c7d023201a4049800113be19d494383251a2a379c7948d91008e00fc238876f002e07ac8718dd6807f000404b8569001e17dc01f4043800631f40078ded07fa12c4000875f0ec61db4751847113be19d494385f7064a34546f380970ad200fe8bd82311ebe0e7c34082828073334c6f5800f1bda000c63e8b4f007600e401f92108073010c5a78cd3001e37b46f584b10012357c3f1845f1be21634008c0091abe000401c849d00222ffc07690c11a2a065c65b4043800631f45a78cd3001e37b46f584b11bd245f4024903f007f1d8c3b38ea30d5e0fbc20b402599a600946f7848b0012357c00080398b163e0a012c48b001e37b40048d5f091e12345ff8de900b21b042cc81831a2a009407c8e97169d0096265800318fa003c6f68deb096201a40048d5f012606ec74b8b4f0fc600ec03c80f10d490046320863b019500260078ded000631f40218009096212cc6f58df3002200945a7803b1e7a1a94369853101fd0096021800f1bda00242588deb095637bc7678de90a62000c63e8df109fa003c6f68cd30232028a008cdf10002044c5a79267102900260218df1001237cc0088113007e2d3a008c0091be600446f381ad008637c40078ded0126000c63e8001007e2d3c01d80f51e7a018c35582b305721be46ed8025009a00e40e08bff0b02345414d8def030a0c9c7dc8de8807f00446f3803f00ca01ec1598ddb0c820112032c0691bd60194057407b801237cc0088de7035a003c6f680930f3e1bcc044804d835a000c63e818b00f601f431f8dda801300446f381ad001e37b4049800318fa0b040048de9009a2ffc02080ef00f602840a7806380c602aa050c00318fa01345ff80ef0022379c16081ad008637c40078ded012602845a7806308be3ccc6f586c7015f14c466940a180120b7a026c0091bd2010c6f880af009a119c05040af8022379c16081ad001e37b4049800318fa3be45a78063007603d4055cedd1e7902866f780239f720ebc37240098022379c16081ad008637c40078ded0126000c63e84fd00462d3c0508009014702242488c808143003c6f68093008637c40088de7035a0b040118b4f000631f477c8bff01de124494586be807f03bc044402380c6119407a8edd007d00460218df1001e37b40018c7d0002071c05084bb0b3a375c0088de9009213f41fd8023169e018c23280f5007e1a9435386a90eaa1bec211849117fe02542b48df312ba1f4c0d481ab0aa234546698181024e1bfc8324023800631f40218df1002237a427e800f1bda00040118df315a615a45ff80970922320408d8d148047000c63e80111bd201240e380010142)) (q (ReplayFast.packedGroup 6 0x10421b869d061605342f8806f193a31cc33c8f53054232ac57a846708be32a483d8ca480df17c448a80410d3a0c2c3ea834700de0e9c05e4041815e0e9c10780bd05e245e4062888b124623e40208175124e252c48d40c5841e107c10940bd91da221420f80bb827202de107831303d2140c39b40b38842464a058c3cb015f2284456856b110102ae2d18904814f193418040418ace09e201dc03b00810036083800c8147089441b409f80be1f12044c3870e5d020e23a890e81031fec59e407d841e0b6c207870880f73d4c8c382b080930ddc33282f706fe445419140418082012456d4077912221a4488406d9d2a0f5417f835e80d3229c46c40659bb22352029c46913fd013e71b88f8808b165c2fe40378f4624f2016cb611c0e09646ce40239c4e370412c8b80802715ac49e400f8f962dd2003c007074e0e941d4821d001e16fc009849e801f008c00383a7074a08742de85ed0be6003c17f9188801f0dcc3478b0510ca0dec4a085570456003a011c3a7000e0ea41d2821d018a159c26e85bf0bda129c02b82688027244c25240078026031400983a9074a0e9c011802d02f217b434785f312820dec1b9855f006e21942ab822b000209143e78007003e0202003c37b16c609142d090c704e6001a01bc4dd0ace01da016c01300461a3c1d485ed074a17cc1b9837b128200dc02286530c9a167c0169221234a000402988aa808b01cc2f6868f0be625041bd8373218e170420a842b08664694027804500a6000473b82470c02036431c4053849e0ee2022c41512ae24644d48045138d013e039863b079a18f40008c751352271c4ab8045933e272c10b878a806f004c2f680230d1e0e942f9894106f60dcc1d483a7008a00dc60091730fb246943e7804f0b8210cc74b85df060a005c6108639094611dc96589650cb1013e01685bb002e3be425340458bda1a3c2f9894109d649d421790c70f1e14743fb802d048a005a01bc02300260e941b9837b006e17b429392910d1e25041d491570aea13c402289190b821fdc01682450002005c040804f13ce25244b440458bda4a4434789410752129c3e785bb11a610cc8fc836716522c6456c8b810a3e061c610863d15ba0ffa01bc0130bda1a3c1d483a70d4215d47a3843f0932126c2e08615005a21b45c0402d98422c3a011c013004600b417f85bb231100b600987d922e617b41d3849f0b821fdc25384770c4a193416e802d01a6472c13e9298805b1bfc0748b0f1ce60b0c32140238046004c1d284db09c200b48f785c10dfe419c041402d85fe004c79b842b086613c48f58563073205e47bf80348047004c1d485ed074a0e9c8a38023005a05dc04b85f30bda2e6c01b80d307b213e40f840378ed2187c3358076805b004c1d485ed074e39cc1ea81c707a20df403b4023a28e07bc31292cb1ce60f440344013874a01b403e83a9005a019423b84790c4a4b2c0118013006e0bfc739834f07a249340344037a59600dc02985d9079a011424c864280a7300434a884e806f00dc32886610c020e8a01bc5f12441004e01183a5074e1ef4029868f040e004c01b407993b2265c4c282111349008e1d283a700461ef403c8567113101e61d38023074a00dc3de405380da01f403283a508f218941d387bd1ce60f5401bc68b006e2754503820b145d008e1d2806d00fa0e9c1d4806508ee11e431292cb0aee008c73983d5011200b41e8825d00a61bfc27082ff0bea28ec32190751ad605ac245857f0b1e12f41c08d531a1e2fcc63881a90a99014e17f86651d2a17c42d6801f057a40ca011c0890aee01b403e8065074a11e431292cb075200b401184dd0ed2300431d864105ae0e3c1eb80790cb201142f881e70b5a3af400f815101450116347837306f602c48a68d5280470224036807d00ca0e9423c8625005a129c0118c21074618e418380530c7a3084832807a80470224253806d00fa01941d284790c4a1a3c2bb92cb08ee0e9c1d4802d0c86423c04f8567014e043c0558681071e19643dd80af004612f418f80451126223c441927d10f902c64b3898112fe25a493e895680473a4c0118dbf126e354c2c08dbc815f0dec33c883908e902ae80083a2814f03a483b8e6d09bd027e32183a7013e374c83b409f8112129c321908f0aee01b403e8065074a11e4312846b074e0ea401683a30c720c1c02e809f021e0c7c1bc906509e6029a04fc65105da129c321908f20ca027c1b083730cf63f6418f84f2813f029c1bd809f0be219e494888390f7d029e0338d0f1b7a36d46ce8dc119962cf408e80f9095e0b2a04fc37b0be219e49488839013d028e18f86c2811301941d383a90932126c35080a3011215942ba85210a62056455240a380ca1264036807d08f2189423b802d05fe39cc1ea86ff2396029c08282050cde0b9c2e5864281130e9c036807d00ca0e9423c86250112041483b83a305da0de403388e511c623140319178813f027c3458a61103e298a04fc9ff0c8a41345574089874e0ea4350806509320e943218c2100f70de403383cb11390196036802d013e019427080e30dda01ea032c06d00fa0e9c1d4809f09ba13843b4808903c218dc31683a9074a3d1c1c98065047e190416b40658c5a17c4347837306f6081c6a98db51b76131c03240899e8e0e5c1d3806d013e1da404480791e8e) (ReplayFast.packedGroup 6 0x205a002c00500a21c643a0807707522152028c005075e210c028885f011a004c439917f107501de42f808f01222e341c5884d002a21ea028c00510be1a44437400580ee0012021c68b1035002e0828042800b0ea4002886101fd00160058005075e040c0808091011e1b9c26085752366347432f8ef9162e086c048808f0dce02e406180bf018201447568d1f0fb61d82005c005075e040c08086e70982197c00a808b038e002c2ba84851a523a7c0548703251d002e08183af000a1a0c08086e70982060c00580bf0116023c0488575236634740d08609108233fc2d580ad09320a640d18d2312e6310c19685211a490406260865f011e02345ca82230c0a180c76281c7249e167417980a9178e2f642948d8117822f42002c1030cbe0ebc00282230c06040476240058206066c260867d0186030404680910abe07042ae818102da43d41538daf177a04842fb85ff000a065c6068bdf0db61062081c3af0206066c08383af0cbe023c04980911a42088c16682030126023c0488d21075e197c3118222820f0ebc32f808f012602440838d210436088a083c3af0336040e32f8093011a024460482fb0446040c762855d172e0e32081c65f011a024c0488c0905f60406118924e81ff215c345887080ef0ebc1d68077108a20f40468013109617c440985930452208a03bc3a9011a02443f587f5171a1d1438e8b8300262032037c3ab045d015686f85370cca0e940b5916d1d9a01bc02483ab075a04043298591014e041c0ae8525212e01dc40390c900aa04cc07f861520a2040a080c2f72346275c0778351020204d41ad9281100d041e1d683ab0cca3b34024916d21be01bc1d2801502d6194c053815d0a4a425c03b8807219201542538641154a040e0ef877f0e9e0f1440c828d019501de1d681df07560c84807805700ed040617b80ef06a2173a07fcaa71532086454b40fd831e207207dd1651ad503e6479882108c621e2035c06b029103de30a891480d700c4035882f097a0574338922902861bc427a83030bad01ae00e84f502ba0c0c018867101ee01ac46684a90c3d03de00e815d0ce203dc12083d324b503de27a830301ee3f8c21a40f786ee004c7cc40f3919e3d8447740f1802a0ec2013c45b004d03be89390ce81db37346e484551ba103ae014821c81bb16fc88a40cf84560d9400040cda536214205ec5e901d21a14163864280f709646dc403f857e00fa037cf53230e4322012c4e908d900662bc907c802b15ac05787a3002a0ddc00c83a50f4600541bb85f1118202f433c83ad03be01bc06783b7019a15e412684750aea04dc06e8e87004a114c18b91b7007a14e403d40dd8cf20edc3b8872908ae117c18e81df15a20eac065820d10723ee459f40cd8f4600541d681df00de033c1bb85f1118202f4066823a819f1e8c00a857908ea19e42f883ad1df2461c04291b9074a00842ba813708a623da066c7a308ea005433c83770c8203247f4895b05f20092037c7a3002a0eb41bb85f1049a0d844478883110e2244115806f075621fa065c87f1162074445d40bd8636005203dc0bd126500f61e188f8804b1e8c2bc865f081a17c42294015804a3d4c00a84cb0f4600942f880cb00f60e94064914f02c23be440184752372461c0428087075a0c8c00e802101a2035449483ab0f1e195c100909108a6335c16988832486019c3c9803d0002092c8ba40cb8f461f4448b4025875a00943d18e930a961524667891c804b1e8c749851d09f61e8c2f985f10cbe00941d280cb0192033446080b0819b1e8c2f983ab1059032e17b837f222a0ac2064c63d1d8a0b1c19740258f4645b43d185f1002a132c23a861502d623040ef84a12542094400cc63d1d8a15ec1d29106802b00543d18e930c8217cc2f8865f1ea2031c4608025075602bc1e580191059031e17b85170a42112a012c7a3002a17c446080250f463a4c7a8863b1d8a071c7a185870be2147432085f308ea02bc00c80c70192107c1d688f907860da43bf40c9927623fc11583690001031e0638369120208ac6ee40c7903200041298b76804b1e8c74980150b0e203c46e4019912a1e8a00ac7a31d2617c428e8475004a00640b585211182031c19585490be60052063c5750f4611d474980250be2147400c816b0a4223044019187010a021c77c8fe9074a007401080d312520eb48a783ab0f1e1a8c243827f067a1e4c441803d86d2221a00ac8df11c6237420f8014803300648c38614804b1e8c2f98e930cbe009400c850b06fe0eb401e4025882a1e8c7498537018e00941d68575074a031447c888711f605a481140c782d615ac0578369101d00963d18e93237217c40b588c10be6197c28383ab015e223402f900e802b1e8c74985f10a3a19f47228e6302d623046fe80151cd6188c012863d1cb60fa47164015896a0afc2e2861d0f723cc4380844d002a08dc1b48232818b031447a88eb0d2215ac47740c58d1623aa05ec8fd11c20da4115868f126e24c4345893900de22ec11585c3118200041d5837880df0b6c10681308083245402085af061617c445f80af043a1f24331856b0a96230c3ce865b00de20e432084dd116a178421b841d167e1f846e4406f917e13142b28e8708a622e42a3840d116e0bb42738ee880830c2c031804106160ebc0f34041875e02bc48a820f0b5e))) (q (q (ReplayFast.packedGroup 6 0x2ba008c0110065002e0058f2c80ab17cc4954053863a4592028c91d19b2233a024c14d1b6e02cc63840479ec2031201fc68f0cbe1fb201dcc0500a20a1c607403586ba03ca015c641008d006e4cc87cd1411005e1ec812f01d100160028cde801706f4035400780fa002c1d5866505ee0054003867b074a475c1ab869301dd001e1d2816b000e17cc00d87bf0cca020c17b801500561cec8b08087006a083401d82db0be201545338a4b075a452c3d087ad0f8e298c1f980171da62e54168918d21920f1c76d8bf2802f05ac1ad8017000100ee00a802b0cca0bdc01d835b05a243da01dc5f302d6001c3df8083006a08346d3874d045e005401591610e76006c33282f7069a070c839800121860b547038e2703da00ec7fc816b1c4e0c9470f87a5007e19cc1fc8e1c807705ac22980550b8a387a01ac007002a014a00bc1c304a607f400b402b8be6199400382f702d60d641ab8b9500563f2c7e8805700b60eb484b867b006a25844f392a90c8500d684b8083006a00ec16d864312da4aa44f3403b9a4e381c1c28e1a806b292c4b582db1a4e303c0c48c908057199417b8357172a0d640b580070be61efc04183ad1166425c1068d0f1b4e36746da82db070a292a00dc015012e00ac04c801b012a0e941758853107e476c10f825a8017001c00a8a650ade001e03e80350642001c0b5807700921e1430a85ef006a00541e783a5075a0eac489874f00763f6c3bf818b00de425c02f808f019648d400582ad1192122c63f85f10be6317402a86170c76110c727400b8e9e1854758841300b2341c40c84590015023e3c285870c2901be0b58615075a0eac1d28015015e21fc44382db1032475c20982c506a9017e6988d2f08b22c6202cc6150826447c40c82891c1d01267a98035a192461c46b800702d601dc3c286650be2031a003c0070bda0122003c0490cde023c03b82f7002a00d400390c900ba047c1bf85090cb210042d24007809219bc17b801506ee017c2e5800701b6024c1d58e5f0c86136c07d8436800f01dc047804906ee0bdc3378fad00be172c2d191b9002a016404d863509063cdc2448093000e0eb41d58643212e38a43ef8cf280b301dc0478049006a0ddc17b866f06863eb402f85a30ca646e4037843d086e16cc1d280590756137432082810a9e14ec431406f86ee005418e80fa80bf0bdc024866f00ee023c1a18fad0bd618ec02f8c590b65017e03b808f0686012433785eb0c4218ac17b8fad2312122201ac05f0cde0bdc7d680dd0d9601bc3d28091006901260fd85f506ee3b34024408f80fa023a049c5a708121bac1bf409180be00ac8e6408f85ee0054047866f1c660d6411e82eb01223eb419183ad00ba1bac39980350b36219a048c23d0cde0bdc09e80dd085a01ba047c2f7219e235c05382f70cca0d6c8de8ed3075a007c19190df0a161cca03bc07705ee1034045c66511ad01de03b807d86ee235a03bc077054641ec17b8e330a5a077203bc2f700ee205422983ab119501de2eb85db0a5a38ca025c04b06da1fb4031801500960da41b0890722da15ca025c36b00960d848b6404b928e0134025816b002a23a2025c68902d62382019c68b125d00462d78015005208742f88553006627340148033131e26cc008867d23b617ec77d8e5f00ee023416c865f0b5e164c04590dd13461eac0b583d90e421ce497b8291061a3d8413282ed135a006432e804b01f2219c27783748067004433e802923b617ec77d8e5f00ee023432f803300fa02f408587c1010101f62fd865f0cf202f40858838806700440148e5f0cfa01dc03e815f08a600cc0108917011e19e45f38d9b01462d1a047c51d1d25023600a804c80fb0044014867d00ee197c00a85af0a6e3a4c2f8863d0c8208748ed8e5f1df63b1405e810b1136006419c8378802300a433e8077002a16bc2f8807d142227740468a0b02d608742a9822113361eac16d870b0022098a046c0150052154c014801500fa2774508808d21ba1eac3858e31133501f603e80150052154c046808f21ba1eac39c85af043a209c1bc8e351b4e28e416d89a280fb024429b867d00ee17c400a80290aa6023404790dd0f561ce40b5830d05da00642d7821d11f6229416d894d00f9024600a80290aa6023c0b585af043a0dc447d82db1149023e01488b88033197c00c408d8be2005451380290cfa01dc00a85af14ee2804108821d139a0dbc03e82db002301cc6d3867906e200444a7408b842237d203bc475125d014660283c70516369a021c01500c5004e00a8378801b0ea4062400b85122d82002c68f0ff2001401487ea800b1f94002800b01161fca005c04d002a010a002c8170be60034002800b0422082c419400d800a205c00a83770be60034348916d10610036106800c800b205c0468091000a00542f985f1102600342c9871a801b1a2c43a4005800a0234048882305b6002c14785af0e3e1bbc03b400b90460234028881319ca212a002c817002617c41858029043a023c049808d0122204c0028bf117f22f148a38bef00162ff42e2843f17ed002e1cc80b4800b0c2c014821d000a024c04886a1001a368c8a38d970fca002c5b6400d80520014350800d0c6a10fc07c87fc80271a44009880a81170d8c177808d01220b6c10580de80ef001442280fd1096004c46740518be2) (ReplayFast.packedGroup 6 0x1d459e400f800e006400a800f0d12012c48f4019801e012c02989b500a6005494e400f91ae17c401c8055003a2dd402e801900a6091c00080371c7201ac007403780aa00e400e80711c76002c00c8247025600da038c019048e000401c8055003a2dd402e805300de003e71e8641001e028202ec0390b8600641238055003a2dd400085c300ba390471d806f0c7638f202ec51d098a38fc743805f1c71006600c8039802a00e200cc8d700aa0074057801900020b1401a85f116090066057801d00aa0894007801911ae015400e8b7501ce038c06c85f30be215c4320874d1c7a114c0378e3a80ab001c00a83a500c1014e8b688d68093012c0574037803202ba01ac04b16ea36d412c8e1a803b021400e83a5075a021c068817b01a6007c7f48803230e3d4c77c8007002a0f7c1d5827b00c22f345fa887e804b181c02140179d761432005c8d70016059c01a85490016198c402802509d23cb420180171d0d00d679685490016198c402802508a213a40a18147002a01c404b809b01ae3f5c029916c802f039477b91e68017002c2f98016806339145be80751c95005e01b800b800e002c00b801314f9005e27488d71e5a022400b85910ce200c42ca8049006a23545ae805c806b005c3238089026605ac46b8549005219c4274859100620c3c39a87a70b2a3cb420a8ecd006a017402a8099013605cc30740358aaa16e200bc8d71e5a10540448133005205ac009808d006a20d400b8988811b002c0fc405d8282017401480e108f61782005c8d70a9219c48b6843111ae1524044800b033e33ba044c80511ad009e013841a8107004428740818d16250a03ec455122901de22d891480eb116448a406f88ba2452036c45f122901ae231891480cb01d448a405f88ca245202dc4671229012602e806a805b012c016404580961ae2021c04b066d00fe0258260806b251c0f4402b80960c52007c04b001d008e0258022804f16bc21040198096231a00bc68b1329004e009802711ae17cc00980950ad600540b5801707520ebc1ae80350e6a1e9c49890dd1265005e34888d700260ebc32f85f30026025400a821d007e05ac1ec80430f7a012402283b30032188c10183f3002e293c50a8f610e5e1d048128265240e13b42d4861f077e0d0433c8518802f00fc02180490be600543de816b011a005c26189aa802f00fc021804902d617cc2b58015002e00d429f89f2802f02342b58095002617cc01f83d90086012402280190c46080c260846b07b62f8c00b83f3076600543de816b043a245424a805b13d627c47a28091015200ac0b18ec325ee129c0d2808124e620e202dd14b0f521eac3c387391e5e0c4c324813309fe201447c4019876600543de816b043a089c02d90dd0f421eac3d6872100be266450789db11aa099c03b8dd90632367414982ed05b20cfc04e835300321714051405f802a1ef486e87ab0e7205ac023405b949e28544fa8a8905e202247b04045807e010c024816b0cbe17cc00a91ab0436184402d8a4f142a27d44db80451511016e01f80430be6197c10d91ab0c22012400a87bd21ba1e843d6805b141e01944ed405b807e010c2b5801502d617cc3de80490cbe086c86e87ab0e7200d43d4878700b646ac30883d9122a004c04a80ad061a207c324846b09fe23e4362808f0bc1016e0b58015019a20a442e885903ae211a024c03f008605ac32f85f30026025400a87bd142e216c5438a510092084c10d841500b60f6c535801700563b2a024c9b9142e2a1c52881d7151d010e1d48012807f004c013c3a90125004e04a856b004e028401380950ad60054021856b012a00a40138901007e15ac04a80130766235c2f980270092012c207875305b618341fa40498eea01f2021c747119d00fe3488a04804f004c341801500c6235c2f98029002a15ac4a888d70cbe0054013803f0a3a3d5201fc8d7005217cc00a821d012a009c4608379077d004e01f8027002500fe01f86850c76005402181e711ad010e014801511ae17cc02184751d26087428e806f01060122013c029049a025400a83b10bea0bfc1ea805f0c7602cc014824d07b219ac04a856b0032009c33c83e126722e6c30f405f805246ac1ea80f0804f245400a821d0bea077c05291b90d42021c042918700be034400f801d00b21f747e7806d02f6009a052c21d12b6029441c40b38052005432e83b0816335c433c8d84815b26ec4fc8a8f14a613348b39168814f1a443ea409391ae197c04a80150af23d5405385170125029e2398452812700a446b865f002a3d540498095015a24542f98679014e018c058914f0c2a021400f801d016502c610e8f510161024e46b80b50cbe17cc04a8015086e4904433843d0af6007c18480291b5e016410d8447014e125c04940b591ae197c00a85491ea902ce02c90fc80df08740318915237201ba056c1ff0491029e06488d6814736845fb82891b5902562f888d681270f7c1ee86310c850046275801080630bfc32c402f805e0074018824281230f6433583e2811f02a46ff4083894e1a8430a407d8be62afa03bc3b51c290126004804880df00240404027867a009c5e5405f81da017c6e384571b95017e22d84611b89016e20e891480b3007c01085ac80ab19c43cc8658802306fc3f6805511f606fc00887ec80af107c48a4033841e)) (q (ReplayFast.packedGroup 5 0xc39e8df90f5e1724036807716a23d446fb402383f60c942e18285007e0e24106821d00ea01b4001800b1b3637247088244801f0c2c192800e8043012405d401f80923d82000c3430001006619d8000802f0124189400f86f20002002c049008e0132001c0170003014c04a80510a3a07ec00780eb000a00040fd800302d6003c0148009167a36e46db8f5100fa009a002c001005e07ec0018051001605ac00791b912de273c5788b3d003e00241d791928007002c000816b001e01cc001802700de07ec01b80f7139e36e40148008800702bc00781fb0c76190400180eb00a2146c29280730016000404583cb0076451c1a5861f00ea449c4648005092e40cc3058058800b00040b5801880070004320863b03f60144039800b02d6003c01b8033000a00ec0018075079200660108018800b003c075400380ca01cc000816b064a014401183cb008a000c8a38119005a0aec01d84b50596001401a804f1c2246f201dc00102d601ea01bc51d00a100ce02881bb1e850086000816b16ee096470e401f80660132000c0010a42014200ec68b11b9000604a801d00a6007c0108037007602bc344800080771a240098a3e806f014c00e801f0d22008601b88fd015e23840078063004224ca01bc0af006e2382000c00f00c60004483890100d6033a000c00f0036286c0358000806f003c02680131286033c3008b63160a0ea40308034804308ac1de80370001007e057800f003a00f40fd80131ea2009c77c91b900c6021400f8021048a021c06a8dd3075e114c01d80791b7201f46db403d83f60ebc10e401d801607ec0078063003900ee000822b00a2019c04183310652017417e8ce6803b0254029800f011a004c00e8347145202241158001007600de3008b63160a00d200ec08d001e053401b8771007a0074026408d801e05340ef88a32542317a01dcef9001e39dc7a9870f00760aac9164089a54a28a41de87d50099020e71c807d1c7501ee03d8e1e80e337440368dca8083010446b406b9182235a02ec79711ad01468a988d68063198c46b40178cf2235a008c011002e020a013c027001e018a013c8d722a6235c013803122da077a018c06b004e200c28e8030804f235c8b6802700ba3284007800b00a2029c0264027804e01ae00583af11ae003c04f8dbd0be60022013c183001635cc02e8ca11c8a009c5be803101ea149467481ab08323c7437b901a804f235c77c84a70be6009a02ec51d001e01748c380f680bb25bc1e488d70cee0512027c8d70a6e19e4058862900ea35ba025c68b19e100e6667891d0ad6013a01bc8d722da255200ec04b00ae02da00ccdb91b6e) (q (ReplayFast.packedGroup 4 0x1400a8080800702bc0fd868b0006001400a800711d218bc1d588c28007001400a893e80030004001400583f602540098009000a0202004c095001200340058005009a0024007820f11f20ea4528801f0e6a1e9c02b9171075e27da007c095000a26e2006c00b11f2015c002804d137200844b84009800a02545434005800a002400981fb127d002634581fb11fe00160048013000a013400780af1a22241c0c6800c800b00441d48017009a02bc10780050d161cd473788b0802f0ebc008c04d001e04e43c1400f809a02bc266804d015e083c3d58739002d002600580388007164c0154001801e007400185c30c22001c00d8025005a07ec013821d005202bc00480110002008a008c007043a00c4001805f00b601b46e280710c821ca400c91471f5a182c03f8497002210da016c0250036001c00185c30c2207ec004821d005a3734014c3f305fe00a2016c0030b8618442e28d9b0003451c00080ab0c1100a60188215081a190c72f8452804f3d447f48642804b0a14003867d00d207ec345868911fe010447e4023966e17145a0401b8c261a2c481400f8d16003c0fd83a5015e0c9433e8061001623e447f80c500ae0092007c68b001e184c46a861103f62854192865b0b8619f44cc801b0046276c0fa83a7048a0f7c0258a0f0086) (ReplayFast.packedGroup 1 0x600141d28015000e07ec04a8009015e23fc48080c5120e000446e400980aa0012001c0950006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30819 : (runProg 6 (evenMask 217) (s30819,get4 s30819 0) p30819).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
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
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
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
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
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
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h12 h64 h76 h84 h94 h96 h100 h107 h111 h116 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u43 := (R u107 Z2189 107)
  have u47 := (R u111 Z2401 111)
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
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s30819 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4006 u12 12) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z854 65),Z5287,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1675 1),Z6964,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2758,Z7613,Z2758,Z2758⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4735 u12 12) u76 76),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1074,(R Z5634 u96 96),Z1074,Z1074⟩,⟨Z1919,Z7100,Z1919,Z1919⟩,(R u111 Z3256 111)⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4833 u12 12) u76 76) u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1276 121),Z6749,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2159 u46 46) u58 58),Z7297,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3501⟩,⟨⟨Z651,Z5052,Z651,Z651⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),Z6847,(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨Z2472,Z7468,Z2472,Z2472⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4122 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z914 u84 84),(R Z5357 u100 100),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1729,Z7002,Z1729,Z1729⟩,⟨(R u120 Z2852 120),Z7691,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨Z269,(R (R (R (R Z4755 u12 12) u76 76) u84 84) u96 96),Z269,Z269⟩,⟨(R u94 Z1110 94),(R Z5689 u100 100),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R Z1973 u118 118),Z7132,(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z3328⟩,⟨⟨(R u65 Z418 65),(R (R Z4863 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u94 Z1331 94),Z6778,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u111 (R u107 Z2222 107) 111),Z7337,(R u111 (R u107 Z2222 107) 111),(R u111 (R u107 Z2222 107) 111)⟩,Z3534⟩,⟨⟨(R u94 Z692 94),(R Z5087 u84 84),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1490,Z6886,Z1490,Z1490⟩,⟨(R u121 Z2542 121),Z7505,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4238,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z964 u84 84),Z5487,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1765,Z7055,Z1765,Z1765⟩,⟨(R u120 (R u116 Z2923 116) 120),Z7740,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4782 u12 12) u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1149 7),Z5842,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u111 (R u71 Z2018 71) 111),Z7184,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,Z3385⟩,⟨⟨Z473,(R (R Z4896 u12 12) u76 76),Z473,Z473⟩,⟨Z1373,Z6799,Z1373,Z1373⟩,⟨(R (R Z2264 u12 12) u43 43),Z7377,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,Z3589⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R (R Z5131 u84 84) u100 100),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1564,Z6910,Z1564,Z1564⟩,⟨(R (R Z2611 u118 118) u122 122),Z7530,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3830⟩⟩,⟨⟨⟨Z88,(R Z4467 u96 96),Z88,Z88⟩,⟨(R Z994 u52 52),(R (R Z5593 u96 96) u100 100),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨Z1829,Z7073,Z1829,Z1829⟩,⟨(R u121 Z3046 121),Z7797,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4806 u12 12) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1205 u56 56),Z6727,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u120 Z2072 120),Z7243,(R u120 Z2072 120),(R u120 Z2072 120)⟩,Z3443⟩,⟨⟨(R Z540 u76 76),(R Z4925 u100 100),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1394,Z6819,Z1394,Z1394⟩,⟨Z2339,Z7416,Z2339,Z2339⟩,Z3645⟩,⟨⟨(R Z808 u96 96),Z5207,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R Z1602 u96 96),Z6936,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2655,Z7582,Z2655,Z2655⟩,(R (R Z3976 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4022 u12 12) u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z869,(R Z5314 u96 96),Z869,Z869⟩,⟨(R u65 Z1695 65),Z6976,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7634,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z4739 u12 12) u76 76) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1079,(R Z5639 u96 96),Z1079,Z1079⟩,⟨Z1923,Z7106,Z1923,Z1923⟩,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4838 u12 12) u76 76) u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1282,Z6754,Z1282,Z1282⟩,⟨Z2171,Z7302,Z2171,Z2171⟩,Z3509⟩,⟨⟨Z657,(R (R Z5060 u84 84) u96 96),Z657,Z657⟩,⟨(R (R Z1470 u30 30) u61 61),Z6858,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u111 Z2487 111),Z7479,(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4140 u84 84) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z924,Z5397,Z924,Z924⟩,⟨Z1743,Z7018,Z1743,Z1743⟩,⟨(R u120 Z2856 120),Z7698,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨Z288,(R (R (R Z4762 u12 12) u76 76) u84 84),Z288,Z288⟩,⟨(R u94 Z1119 94),(R Z5697 u100 100),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z1977,Z7147,Z1977,Z1977⟩,Z3353⟩,⟨⟨(R u65 Z427 65),(R (R Z4876 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1347,Z6783,Z1347,Z1347⟩,⟨(R u111 (R u107 Z2226 107) 111),Z7346,(R u111 (R u107 Z2226 107) 111),(R u111 (R u107 Z2226 107) 111)⟩,Z3548⟩,⟨⟨(R u7 Z707 7),(R Z5100 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z6890,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R u121 Z2550 121),Z7513,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4266 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z969,Z5508,Z969,Z969⟩,⟨(R Z1789 u43 43),Z7059,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u57 Z2947 57),Z7747,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4786 u12 12) u76 76) u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1165 71),Z5852,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u111 (R u71 Z2023 71) 111),Z7202,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,Z3412⟩,⟨⟨(R Z487 u76 76),(R Z4905 u84 84),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1379,Z6805,Z1379,Z1379⟩,⟨(R u107 Z2271 107),Z7388,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3606⟩,⟨⟨Z758,(R (R Z5137 u84 84) u100 100),Z758,Z758⟩,⟨Z1576,Z6920,Z1576,Z1576⟩,⟨(R Z2637 u52 52),Z7542,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4648,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1044,(R Z5601 u96 96),Z1044,Z1044⟩,⟨(R Z1839 u52 52),Z7077,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7808,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4812 u12 12) u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u120 Z1224 120),Z6733,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7252,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3449⟩,⟨⟨Z609,Z4964,Z609,Z609⟩,⟨Z1399,Z6831,Z1399,Z1399⟩,⟨(R u111 (R u107 Z2432 107) 111),Z7430,(R u111 (R u107 Z2432 107) 111),(R u111 (R u107 Z2432 107) 111)⟩,Z3653⟩,⟨⟨(R u1 Z814 1),Z5221,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1611,Z6940,Z1611,Z1611⟩,⟨Z2659,Z7589,Z2659,Z2659⟩,(R (R Z3982 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4030 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z882,(R Z5344 u96 96),Z882,Z882⟩,⟨(R u65 Z1703 65),Z6983,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2825,Z7645,Z2825,Z2825⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4746 u12 12) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5648 u96 96),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1931,Z7118,Z1931,Z1931⟩,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4844 u12 12) u76 76) u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6760,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2186 u122 122),Z7313,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3521⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5066 u84 84),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u94 Z1475 94),Z6864,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2507,Z7491,Z2507,Z2507⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4163 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z938,Z5417,Z938,Z938⟩,⟨Z1756,Z7040,Z1756,Z1756⟩,⟨(R u120 Z2860 120),Z7713,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨Z294,(R (R (R Z4771 u12 12) u76 76) u96 96),Z294,Z294⟩,⟨(R u7 Z1135 7),(R Z5707 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1990 7),Z7154,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3372⟩,⟨⟨Z436,(R (R Z4883 u12 12) u76 76),Z436,Z436⟩,⟨Z1358,Z6788,Z1358,Z1358⟩,⟨(R u111 (R u107 Z2233 107) 111),Z7355,(R u111 (R u107 Z2233 107) 111),(R u111 (R u107 Z2233 107) 111)⟩,Z3564⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5115 u84 84) u96 96) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R u94 Z1547 94) u96 96),Z6894,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7517,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3792⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4372 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z975,(R Z5516 u96 96),Z975,Z975⟩,⟨(R u107 Z1808 107),Z7063,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u121 Z2957 121),Z7754,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4793 u12 12) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1172 71),Z6716,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2053 u56 56),Z7211,(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3420⟩,⟨⟨Z491,(R Z4913 u84 84),Z491,Z491⟩,⟨Z1386,Z6809,Z1386,Z1386⟩,⟨Z2295,Z7400,Z2295,Z2295⟩,Z3613⟩,⟨⟨Z774,(R Z5173 u84 84),Z774,Z774⟩,⟨Z1590,Z6925,Z1590,Z1590⟩,⟨(R u116 Z2644 116),Z7557,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4671,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1053,(R Z5615 u96 96),Z1053,Z1053⟩,⟨Z1894,Z7085,Z1894,Z1894⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7823,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4821 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1242 57),Z6738,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7267,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3458⟩,⟨⟨Z621,(R Z4986 u96 96),Z621,Z621⟩,⟨Z1407,Z6835,Z1407,Z1407⟩,⟨(R u111 Z2437 111),Z7446,(R u111 Z2437 111),(R u111 Z2437 111)⟩,Z3668⟩,⟨⟨(R u1 Z827 1),(R Z5236 u96 96),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u64 Z1616 64),Z6947,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7593,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,(R (R Z3990 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4046 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z909,(R Z5350 u96 96),Z909,Z909⟩,⟨Z1714,Z6993,Z1714,Z1714⟩,⟨(R Z2848 u56 56),Z7663,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4751 u12 12) u76 76) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u94 Z1104 94),(R Z5667 u100 100),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z1954,Z7124,Z1954,Z1954⟩,Z3321⟩,⟨⟨(R u1 Z389 1),(R (R Z4853 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u94 Z1319 94),Z6769,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R u107 Z2217 107),Z7328,(R u107 Z2217 107),(R u107 Z2217 107)⟩,Z3527⟩,⟨⟨(R u94 Z684 94),(R (R Z5075 u84 84) u96 96),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R u94 Z1481 94),Z6874,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u57 Z2522 57),Z7496,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4176 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z954,(R Z5435 u96 96),Z954,Z954⟩,⟨(R Z1760 u100 100),Z7049,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2877,Z7733,Z2877,Z2877⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4776 u12 12) u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1143 7),Z5784,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2010 71),Z7163,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3378⟩,⟨⟨Z459,(R (R Z4888 u12 12) u76 76),Z459,Z459⟩,⟨Z1368,Z6794,Z1368,Z1368⟩,⟨Z2253,Z7363,Z2253,Z2253⟩,Z3570⟩,⟨⟨(R u71 Z739 71),(R (R Z5122 u84 84) u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1557,Z6900,Z1557,Z1557⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7524,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4448 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z982,Z5571,Z982,Z982⟩,⟨Z1822,Z7069,Z1822,Z1822⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7769,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4798 u12 12) u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1182,Z6721,Z1182,Z1182⟩,⟨Z2058,Z7223,Z2058,Z2058⟩,Z3427⟩,⟨⟨(R (R Z517 u12 12) u43 43),Z4921,(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨Z1390,Z6813,Z1390,Z1390⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z7407,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,Z3633⟩,⟨⟨(R Z783 u12 12),Z5193,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1597,Z6931,Z1597,Z1597⟩,⟨(R u116 Z2648 116),Z7572,(R u116 Z2648 116),(R u116 Z2648 116)⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4706,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1067,(R Z5630 u96 96),Z1067,Z1067⟩,⟨Z1902,Z7095,Z1902,Z1902⟩,(R u116 Z3117 116)⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4828 u12 12) u76 76) u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1268 121),Z6742,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2128 121),Z7283,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3472⟩,⟨⟨Z644,(R Z5001 u100 100),Z644,Z644⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),Z6841,(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u111 (R u107 Z2444 107) 111),Z7457,(R u111 (R u107 Z2444 107) 111),(R u111 (R u107 Z2444 107) 111)⟩,Z3690⟩,⟨⟨(R u65 Z847 65),(R Z5243 u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1663 1),Z6953,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2735,Z7601,Z2735,Z2735⟩,(R (R (R Z3999 u12 12) u76 76) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4010 u12 12) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z856 65),Z5292,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1689 65),Z6967,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2761,Z7614,Z2761,Z2761⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4736 u12 12) u76 76),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1075,(R Z5636 u96 96),Z1075,Z1075⟩,⟨Z1920,Z7101,Z1920,Z1920⟩,(R u111 Z3257 111)⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4834 u12 12) u76 76) u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1277 121),Z6750,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7298,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3503⟩,⟨⟨Z652,Z5056,Z652,Z652⟩,⟨Z1447,Z6849,Z1447,Z1447⟩,⟨(R u64 Z2473 64),Z7469,(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4127 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z916 u84 84),(R Z5362 u100 100),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1734,Z7005,Z1734,Z1734⟩,⟨(R u120 Z2853 120),Z7692,(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨Z270,(R (R (R Z4758 u12 12) u76 76) u84 84),Z270,Z270⟩,⟨(R u94 Z1113 94),(R Z5691 u100 100),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R (R Z1974 u110 110) u118 118),Z7141,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z3339⟩,⟨⟨(R u65 Z421 65),(R (R Z4864 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1338 u122 122),Z6779,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u107 Z2223 107),Z7338,(R u107 Z2223 107),(R u107 Z2223 107)⟩,Z3545⟩,⟨⟨(R u94 Z695 94),(R Z5094 u84 84),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R Z1499 u125 125),Z6887,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 Z2544 121),Z7506,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4247,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z966 u84 84),Z5492,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1771,Z7056,Z1771,Z1771⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),Z7741,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4783 u12 12) u76 76),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1158 71),Z5846,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2019 71),Z7187,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3386⟩,⟨⟨Z476,(R (R Z4897 u12 12) u76 76),Z476,Z476⟩,⟨Z1375,Z6800,Z1375,Z1375⟩,⟨(R (R Z2266 u12 12) u43 43),Z7378,(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,Z3593⟩,⟨⟨(R u71 Z748 71),(R (R Z5132 u84 84) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1565,Z6913,Z1565,Z1565⟩,⟨Z2613,Z7532,Z2613,Z2613⟩,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4469 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z996 u52 52),(R (R Z5594 u96 96) u100 100),(R Z996 u52 52),(R Z996 u52 52)⟩,⟨Z1831,Z7074,Z1831,Z1831⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7798,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4807 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1206 u56 56),Z6730,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u120 Z2076 120),Z7244,(R u120 Z2076 120),(R u120 Z2076 120)⟩,Z3445⟩,⟨⟨Z599,Z4931,Z599,Z599⟩,⟨Z1395,Z6822,Z1395,Z1395⟩,⟨(R (R Z2346 u110 110) u125 125),Z7418,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3647⟩,⟨⟨(R (R Z809 u76 76) u96 96),Z5208,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R Z1603 u96 96),Z6937,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2656,Z7584,Z2656,Z2656⟩,(R (R (R Z3978 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4023 u12 12) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z875,Z5319,Z875,Z875⟩,⟨(R u65 Z1698 65),Z6978,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7636,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z194,(R (R Z4741 u12 12) u76 76),Z194,Z194⟩,⟨Z1082,(R Z5641 u96 96),Z1082,Z1082⟩,⟨Z1924,Z7107,Z1924,Z1924⟩,(R u64 (R u62 Z3268 62) 64)⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4839 u12 12) u76 76) u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1288,Z6756,Z1288,Z1288⟩,⟨Z2177,Z7303,Z2177,Z2177⟩,Z3515⟩,⟨⟨Z663,(R (R Z5061 u84 84) u100 100),Z663,Z663⟩,⟨(R (R Z1471 u30 30) u61 61),Z6859,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u111 Z2489 111),Z7485,(R u111 Z2489 111),(R u111 Z2489 111)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4142 u84 84) u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z926,Z5401,Z926,Z926⟩,⟨Z1744,Z7023,Z1744,Z1744⟩,⟨(R u120 Z2857 120),Z7705,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z289,(R (R (R Z4766 u12 12) u76 76) u84 84),Z289,Z289⟩,⟨(R Z1125 u118 118),(R Z5700 u100 100),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1981 7),Z7148,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3355⟩,⟨⟨(R u65 Z428 65),(R (R Z4877 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1349,Z6785,Z1349,Z1349⟩,⟨(R u111 (R u107 Z2228 107) 111),Z7349,(R u111 (R u107 Z2228 107) 111),(R u111 (R u107 Z2228 107) 111)⟩,Z3550⟩,⟨⟨(R u7 Z710 7),(R (R Z5102 u84 84) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z6891,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R u121 Z2551 121),Z7514,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4291,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z971,(R (R Z5509 u96 96) u100 100),Z971,Z971⟩,⟨(R Z1790 u43 43),Z7060,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7749,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4789 u12 12) u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1167 71),Z6713,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2030,Z7205,Z2030,Z2030⟩,Z3413⟩,⟨⟨(R Z488 u76 76),(R Z4906 u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1381,Z6806,Z1381,Z1381⟩,⟨(R u107 Z2274 107),Z7394,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3609⟩,⟨⟨Z761,(R Z5155 u84 84),Z761,Z761⟩,⟨Z1577,Z6922,Z1577,Z1577⟩,⟨(R u116 Z2640 116),Z7547,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4654,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1046,(R Z5603 u96 96),Z1046,Z1046⟩,⟨Z1871,Z7078,Z1871,Z1871⟩,⟨(R u121 Z3057 121),Z7811,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z334,(R (R (R Z4813 u12 12) u76 76) u96 96),Z334,Z334⟩,⟨(R (R Z1229 u84 84) u96 96),Z6734,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u121 Z2115 121),Z7253,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3451⟩,⟨⟨Z612,(R Z4967 u100 100),Z612,Z612⟩,⟨Z1401,Z6832,Z1401,Z1401⟩,⟨(R u111 (R u107 Z2433 107) 111),Z7437,(R u111 (R u107 Z2433 107) 111),(R u111 (R u107 Z2433 107) 111)⟩,Z3661⟩,⟨⟨(R u1 Z817 1),(R Z5222 u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1612,Z6941,Z1612,Z1612⟩,⟨Z2665,Z7590,Z2665,Z2665⟩,(R (R Z3983 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4031 u12 12) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z885,(R Z5345 u96 96),Z885,Z885⟩,⟨(R u65 Z1704 65),Z6985,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2836,Z7647,Z2836,Z2836⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4747 u12 12) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5649 u96 96),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1937,Z7120,Z1937,Z1937⟩,Z3317⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4847 u12 12) u76 76) u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1314 u30 30) u58 58),Z6763,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7316,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3522⟩,⟨⟨Z679,(R Z5069 u84 84),Z679,Z679⟩,⟨(R u94 Z1476 94),Z6865,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u57 Z2509 57),Z7492,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4167 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z940,(R Z5418 u96 96),Z940,Z940⟩,⟨Z1757,Z7041,Z1757,Z1757⟩,⟨Z2864,Z7714,Z2864,Z2864⟩⟩,⟨⟨Z295,(R (R (R Z4772 u12 12) u76 76) u100 100),Z295,Z295⟩,⟨(R u7 Z1137 7),Z5737,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1993 7),Z7158,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3373⟩,⟨⟨Z440,(R (R Z4884 u12 12) u76 76),Z440,Z440⟩,⟨Z1359,Z6789,Z1359,Z1359⟩,⟨(R u111 (R u107 Z2234 107) 111),Z7357,(R u111 (R u107 Z2234 107) 111),(R u111 (R u107 Z2234 107) 111)⟩,Z3566⟩,⟨⟨(R u7 Z722 7),(R (R Z5119 u84 84) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1553,Z6895,Z1553,Z1553⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7518,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4376 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z976,(R Z5517 u96 96),Z976,Z976⟩,⟨(R Z1814 u100 100),Z7064,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u121 Z2961 121),Z7755,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4794 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1174 71),Z6717,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2054 u56 56),Z7217,(R Z2054 u56 56),(R Z2054 u56 56)⟩,Z3422⟩,⟨⟨(R Z492 u76 76),(R Z4915 u84 84),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1387,Z6810,Z1387,Z1387⟩,⟨Z2313,Z7401,Z2313,Z2313⟩,Z3615⟩,⟨⟨(R Z779 u12 12),(R Z5177 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1591,Z6926,Z1591,Z1591⟩,⟨(R u116 Z2645 116),Z7563,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3881⟩⟩,⟨⟨⟨Z141,Z4687,Z141,Z141⟩,⟨Z1056,(R Z5616 u96 96),Z1056,Z1056⟩,⟨Z1897,Z7087,Z1897,Z1897⟩,⟨Z3071,Z7829,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4822 u12 12) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1248 57),Z6739,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7268,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3469⟩,⟨⟨Z625,(R Z4989 u96 96),Z625,Z625⟩,⟨Z1409,Z6838,Z1409,Z1409⟩,⟨(R u111 (R u107 Z2438 107) 111),Z7448,(R u111 (R u107 Z2438 107) 111),(R u111 (R u107 Z2438 107) 111)⟩,Z3670⟩,⟨⟨(R u65 Z840 65),(R Z5240 u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1623,Z6949,Z1623,Z1623⟩,⟨(R u120 (R u116 Z2703 116) 120),Z7596,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,(R (R Z3991 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4047 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z911 u84 84),(R Z5351 u96 96),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1723,Z6994,Z1723,Z1723⟩,⟨(R Z2849 u56 56),Z7688,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4752 u12 12) u76 76) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1105,(R Z5668 u100 100),Z1105,Z1105⟩,⟨Z1957,Z7127,Z1957,Z1957⟩,Z3322⟩,⟨⟨(R u1 Z392 1),(R (R Z4860 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u94 Z1325 94),Z6770,(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨(R u107 Z2219 107),Z7331,(R u107 Z2219 107),(R u107 Z2219 107)⟩,Z3530⟩,⟨⟨(R u94 Z686 94),(R Z5080 u84 84),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨Z1484,Z6880,Z1484,Z1484⟩,⟨(R u121 Z2535 121),Z7497,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4183 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z956,(R Z5437 u96 96),Z956,Z956⟩,⟨(R Z1761 u100 100),Z7052,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z7734,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4777 u12 12) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1145 7),Z5788,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u111 (R u71 Z2012 71) 111),Z7169,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,Z3380⟩,⟨⟨(R Z461 u12 12),(R (R Z4889 u12 12) u76 76),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1369,Z6795,Z1369,Z1369⟩,⟨Z2254,Z7366,Z2254,Z2254⟩,Z3574⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R (R Z5123 u84 84) u96 96),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨Z1558,Z6904,Z1558,Z1558⟩,⟨(R u116 Z2589 116),Z7525,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4452 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z984,Z5576,Z984,Z984⟩,⟨Z1823,Z7070,Z1823,Z1823⟩,⟨(R u57 Z3029 57),Z7771,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4799 u12 12) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1193,Z6723,Z1193,Z1193⟩,⟨(R u120 Z2059 120),Z7232,(R u120 Z2059 120),(R u120 Z2059 120)⟩,Z3428⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z4922,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨Z1391,Z6814,Z1391,Z1391⟩,⟨(R u111 Z2332 111),Z7410,(R u111 Z2332 111),(R u111 Z2332 111)⟩,Z3641⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R Z5195 u96 96),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1598,Z6932,Z1598,Z1598⟩,⟨(R u116 Z2649 116),Z7578,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3931⟩⟩,⟨⟨⟨Z164,Z4731,Z164,Z164⟩,⟨Z1070,(R Z5631 u96 96),Z1070,Z1070⟩,⟨Z1903,Z7096,Z1903,Z1903⟩,(R (R Z3120 u122 122) u128 128)⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4830 u12 12) u76 76) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1270 121),Z6743,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2136,Z7293,Z2136,Z2136⟩,Z3489⟩,⟨⟨Z646,Z5040,Z646,Z646⟩,⟨(R (R Z1442 u84 84) u96 96),Z6842,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u111 (R u107 Z2446 107) 111),Z7461,(R u111 (R u107 Z2446 107) 111),(R u111 (R u107 Z2446 107) 111)⟩,Z3691⟩,⟨⟨(R u65 Z849 65),(R Z5245 u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1666 1),Z6955,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7605,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R (R Z4002 u12 12) u76 76) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4012 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z859,Z5293,Z859,Z859⟩,⟨(R u65 Z1692 65),Z6972,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2764,Z7623,Z2764,Z2764⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R (R Z4737 u12 12) u76 76),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1076,(R Z5637 u96 96),Z1076,Z1076⟩,⟨Z1921,Z7102,Z1921,Z1921⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4836 u12 12) u76 76) u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1279 121),Z6751,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7299,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3505⟩,⟨⟨Z653,(R Z5058 u84 84),Z653,Z653⟩,⟨Z1461,Z6852,Z1461,Z1461⟩,⟨(R u64 Z2474 64),Z7470,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4131 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z917,Z5391,Z917,Z917⟩,⟨Z1735,Z7009,Z1735,Z1735⟩,⟨(R u120 Z2854 120),Z7693,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨Z272,(R (R (R Z4760 u12 12) u76 76) u84 84),Z272,Z272⟩,⟨Z1114,(R Z5692 u100 100),Z1114,Z1114⟩,⟨(R (R Z1975 u110 110) u118 118),Z7145,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z3351⟩,⟨⟨(R u65 Z422 65),(R (R Z4866 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1341,Z6780,Z1341,Z1341⟩,⟨(R u107 Z2224 107),Z7339,(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3546⟩,⟨⟨(R Z700 u110 110),(R Z5096 u84 84),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z6888,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R u121 Z2547 121),Z7508,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4263 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z967 u84 84),Z5498,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1787 u43 43),Z7057,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u57 Z2945 57),Z7743,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4784 u12 12) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1161 71),Z5848,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u111 (R u71 Z2021 71) 111),Z7195,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,Z3388⟩,⟨⟨Z484,(R (R Z4903 u12 12) u76 76),Z484,Z484⟩,⟨Z1376,Z6801,Z1376,Z1376⟩,⟨(R (R Z2267 u12 12) u43 43),Z7379,(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,Z3594⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R (R Z5134 u84 84) u100 100),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1566,Z6918,Z1566,Z1566⟩,⟨Z2632,Z7539,Z2632,Z2632⟩,Z3837⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4500 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1023,(R (R Z5596 u96 96) u100 100),Z1023,Z1023⟩,⟨Z1833,Z7075,Z1833,Z1833⟩,⟨(R u121 Z3048 121),Z7799,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4809 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1207 u56 56),Z6731,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2078 u100 100),Z7249,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3446⟩,⟨⟨Z602,Z4946,Z602,Z602⟩,⟨Z1396,Z6825,Z1396,Z1396⟩,⟨(R u111 (R u107 Z2428 107) 111),Z7419,(R u111 (R u107 Z2428 107) 111),(R u111 (R u107 Z2428 107) 111)⟩,Z3649⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z5209 u96 96),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R Z1604 u96 96),Z6938,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2657,Z7587,Z2657,Z2657⟩,(R (R (R Z3979 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4027 u12 12) u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z877,Z5321,Z877,Z877⟩,⟨(R u65 Z1700 65),Z6981,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7639,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4744 u12 12) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1088,(R Z5642 u96 96),Z1088,Z1088⟩,⟨Z1925,Z7110,Z1925,Z1925⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4842 u12 12) u76 76) u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1310 u30 30) u58 58),Z6757,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R Z2183 u110 110) u122 122),Z7306,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3517⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5063 u84 84),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6862,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2498,Z7489,Z2498,Z2498⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4143 u84 84) u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z928,Z5402,Z928,Z928⟩,⟨Z1746,Z7033,Z1746,Z1746⟩,⟨(R u120 Z2858 120),Z7707,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z291,(R (R (R Z4767 u12 12) u76 76) u84 84),Z291,Z291⟩,⟨Z1129,(R Z5703 u100 100),Z1129,Z1129⟩,⟨(R u7 Z1984 7),Z7151,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3357⟩,⟨⟨(R u65 Z430 65),(R (R Z4879 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1352,Z6786,Z1352,Z1352⟩,⟨(R u107 Z2230 107),Z7352,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3551⟩,⟨⟨(R u7 Z713 7),(R Z5107 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z6892,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨Z2556,Z7515,Z2556,Z2556⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4307,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z972,(R Z5514 u96 96),Z972,Z972⟩,⟨(R Z1791 u43 43),Z7061,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u121 Z2955 121),Z7750,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4791 u12 12) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1169 71),Z6714,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2041,Z7206,Z2041,Z2041⟩,Z3415⟩,⟨⟨(R Z489 u76 76),(R Z4907 u84 84),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1384,Z6807,Z1384,Z1384⟩,⟨Z2280,Z7398,Z2280,Z2280⟩,Z3610⟩,⟨⟨Z768,(R Z5167 u84 84),Z768,Z768⟩,⟨Z1578,Z6923,Z1578,Z1578⟩,⟨(R u116 Z2642 116),Z7548,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4666,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1047,(R Z5607 u96 96),Z1047,Z1047⟩,⟨Z1879,Z7081,Z1879,Z1879⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7814,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4816 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1235,Z6735,Z1235,Z1235⟩,⟨(R u121 Z2117 121),Z7258,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3454⟩,⟨⟨Z615,(R (R Z4979 u96 96) u100 100),Z615,Z615⟩,⟨Z1403,Z6833,Z1403,Z1403⟩,⟨(R u111 (R u107 Z2434 107) 111),Z7440,(R u111 (R u107 Z2434 107) 111),(R u111 (R u107 Z2434 107) 111)⟩,Z3663⟩,⟨⟨(R u1 Z823 1),Z5234,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1614,Z6942,Z1614,Z1614⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7591,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,(R (R Z3986 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4042 u12 12) u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z887,(R Z5346 u96 96),Z887,Z887⟩,⟨Z1712,Z6988,Z1712,Z1712⟩,⟨Z2839,Z7654,Z2839,Z2839⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4749 u12 12) u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5652 u96 96),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z1945 u46 46) u54 54),Z7121,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z3318⟩,⟨⟨Z386,(R (R (R Z4848 u12 12) u76 76) u100 100),Z386,Z386⟩,⟨Z1316,Z6764,Z1316,Z1316⟩,⟨(R (R Z2188 u110 110) u122 122),Z7322,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3524⟩,⟨⟨Z680,(R Z5072 u84 84),Z680,Z680⟩,⟨(R u94 Z1478 94),Z6868,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u57 Z2512 57),Z7494,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4170 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z942,Z5425,Z942,Z942⟩,⟨Z1758,Z7047,Z1758,Z1758⟩,⟨Z2866,Z7717,Z2866,Z2866⟩⟩,⟨⟨Z296,(R (R Z4773 u12 12) u76 76),Z296,Z296⟩,⟨(R u7 Z1139 7),Z5770,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1996 7),Z7159,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3375⟩,⟨⟨Z446,(R (R Z4885 u12 12) u76 76),Z446,Z446⟩,⟨Z1361,Z6792,Z1361,Z1361⟩,⟨(R u107 Z2239 107),Z7358,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3568⟩,⟨⟨(R u71 Z733 71),(R (R Z5120 u84 84) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1554,Z6896,Z1554,Z1554⟩,⟨(R (R Z2584 u52 52) u58 58),Z7522,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4415,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z978,(R Z5519 u96 96),Z978,Z978⟩,⟨Z1819,Z7067,Z1819,Z1819⟩,⟨(R u121 Z2962 121),Z7759,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4795 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1175 71),Z6718,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2055 u56 56),Z7220,(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3424⟩,⟨⟨(R Z514 u12 12),(R Z4917 u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1388,Z6811,Z1388,Z1388⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z7404,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,Z3620⟩,⟨⟨(R Z780 u12 12),(R Z5182 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1592,Z6927,Z1592,Z1592⟩,⟨(R u116 Z2646 116),Z7567,(R u116 Z2646 116),(R u116 Z2646 116)⟩,(R (R Z3895 u12 12) u76 76)⟩⟩,⟨⟨⟨Z160,Z4691,Z160,Z160⟩,⟨Z1060,(R Z5625 u96 96),Z1060,Z1060⟩,⟨Z1898,Z7090,Z1898,Z1898⟩,(R (R Z3095 u52 52) u58 58)⟩,⟨⟨(R u7 Z339 7),(R (R Z4825 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1253 57),Z6740,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7273,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3470⟩,⟨⟨Z638,(R Z4990 u96 96),Z638,Z638⟩,⟨Z1412,Z6839,Z1412,Z1412⟩,⟨(R u111 (R u107 Z2439 107) 111),Z7449,(R u111 (R u107 Z2439 107) 111),(R u111 (R u107 Z2439 107) 111)⟩,Z3677⟩,⟨⟨(R u65 Z843 65),(R Z5241 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1627 u30 30),Z6950,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z7598,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,(R (R Z3995 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4059,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z912 u84 84),(R Z5352 u100 100),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1724,Z6996,Z1724,Z1724⟩,⟨(R Z2850 u56 56),Z7689,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z247,(R (R (R Z4753 u12 12) u76 76) u84 84),Z247,Z247⟩,⟨(R u94 Z1107 94),(R Z5671 u100 100),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z1963,Z7129,Z1963,Z1963⟩,Z3325⟩,⟨⟨(R u1 Z398 1),(R (R Z4861 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u94 Z1326 94),Z6772,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R u111 (R u107 Z2220 107) 111),Z7335,(R u111 (R u107 Z2220 107) 111),(R u111 (R u107 Z2220 107) 111)⟩,Z3531⟩,⟨⟨Z689,(R Z5081 u84 84),Z689,Z689⟩,⟨Z1485,Z6884,Z1485,Z1485⟩,⟨(R u121 Z2538 121),Z7502,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4191,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z958,(R Z5441 u96 96),Z958,Z958⟩,⟨(R Z1762 u100 100),Z7053,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7736,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4778 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1146 7),Z5837,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2013 71),Z7179,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3382⟩,⟨⟨(R Z462 u12 12),(R (R Z4892 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1370,Z6796,Z1370,Z1370⟩,⟨Z2256,Z7370,Z2256,Z2256⟩,Z3577⟩,⟨⟨(R u71 Z742 71),(R (R Z5125 u84 84) u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1560,Z6905,Z1560,Z1560⟩,⟨(R u116 Z2590 116),Z7526,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4456 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z987,(R (R Z5591 u96 96) u100 100),Z987,Z987⟩,⟨Z1825,Z7071,Z1825,Z1825⟩,⟨(R u57 Z3033 57),Z7772,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4800 u12 12) u76 76) u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1194,Z6724,Z1194,Z1194⟩,⟨(R u120 Z2070 120),Z7238,(R u120 Z2070 120),(R u120 Z2070 120)⟩,Z3430⟩,⟨⟨(R u107 Z535 107),Z4923,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1392,Z6817,Z1392,Z1392⟩,⟨(R u111 Z2334 111),Z7412,(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3642⟩,⟨⟨(R Z806 u76 76),Z5200,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1600 u96 96),Z6933,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2651,Z7580,Z2651,Z2651⟩,Z3947⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R (R Z4733 u12 12) u76 76) u84 84),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1072,(R Z5632 u96 96),Z1072,Z1072⟩,⟨Z1905,Z7097,Z1905,Z1905⟩,Z3211⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4831 u12 12) u76 76) u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1271 121),Z6744,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2151,Z7294,Z2151,Z2151⟩,Z3498⟩,⟨⟨Z647,Z5041,Z647,Z647⟩,⟨(R (R Z1443 u76 76) u96 96),Z6843,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u111 Z2451 111),Z7463,(R u111 Z2451 111),(R u111 Z2451 111)⟩,Z3692⟩,⟨⟨(R u65 Z851 65),(R Z5246 u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1672 1),Z6958,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7607,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R (R Z4003 u12 12) u76 76) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4018 u12 12) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z864,Z5302,Z864,Z864⟩,⟨(R u65 Z1694 65),Z6973,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7633,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z4738 u12 12) u76 76) u96 96),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1077,(R Z5638 u96 96),Z1077,Z1077⟩,⟨Z1922,Z7103,Z1922,Z1922⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4837 u12 12) u76 76) u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1280 121),Z6753,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2164,Z7300,Z2164,Z2164⟩,Z3506⟩,⟨⟨Z654,(R Z5059 u84 84),Z654,Z654⟩,⟨(R (R Z1469 u30 30) u61 61),Z6856,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u111 Z2485 111),Z7475,(R u111 Z2485 111),(R u111 Z2485 111)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4136 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z922,Z5392,Z922,Z922⟩,⟨Z1738,Z7017,Z1738,Z1738⟩,⟨(R u120 Z2855 120),Z7696,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨Z286,(R (R (R Z4761 u12 12) u76 76) u84 84),Z286,Z286⟩,⟨(R u94 Z1116 94),(R Z5693 u100 100),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R (R Z1976 u110 110) u118 118),Z7146,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z3352⟩,⟨⟨(R u65 Z424 65),(R (R Z4867 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1346,Z6782,Z1346,Z1346⟩,⟨(R u107 Z2225 107),Z7343,(R u107 Z2225 107),(R u107 Z2225 107)⟩,Z3547⟩,⟨⟨Z705,(R Z5098 u84 84),Z705,Z705⟩,⟨(R u126 (R u94 Z1535 94) 126),Z6889,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R u121 Z2548 121),Z7512,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4264 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z968 u84 84),Z5504,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1788,Z7058,Z1788,Z1788⟩,⟨(R u57 Z2946 57),Z7744,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4785 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1163 71),Z5849,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2022 71),Z7198,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3390⟩,⟨⟨Z486,(R Z4904 u84 84),Z486,Z486⟩,⟨Z1378,Z6802,Z1378,Z1378⟩,⟨(R u107 Z2269 107),Z7384,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3595⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R (R Z5136 u84 84) u100 100),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1574,Z6919,Z1574,Z1574⟩,⟨(R Z2635 u52 52),Z7541,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4586,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1032,(R (R Z5597 u96 96) u100 100),Z1032,Z1032⟩,⟨Z1836,Z7076,Z1836,Z1836⟩,⟨(R u121 Z3055 121),Z7802,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4811 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u120 Z1212 120),Z6732,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u57 Z2089 57),Z7250,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3447⟩,⟨⟨Z605,Z4950,Z605,Z605⟩,⟨Z1398,Z6829,Z1398,Z1398⟩,⟨(R u111 Z2430 111),Z7427,(R u111 Z2430 111),(R u111 Z2430 111)⟩,Z3651⟩,⟨⟨Z811,Z5216,Z811,Z811⟩,⟨Z1605,Z6939,Z1605,Z1605⟩,⟨Z2658,Z7588,Z2658,Z2658⟩,(R (R (R Z3980 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4028 u12 12) u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z879,(R Z5327 u96 96),Z879,Z879⟩,⟨(R u65 Z1701 65),Z6982,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2771 u125 125),Z7644,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4745 u12 12) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1097 u30 30),(R Z5643 u96 96),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1928,Z7114,Z1928,Z1928⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4843 u12 12) u76 76) u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1311 u30 30) u58 58),Z6759,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z2185 u110 110) u122 122),Z7310,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3519⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5065 u84 84),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u94 Z1474 94),Z6863,(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨(R (R Z2506 u110 110) u128 128),Z7490,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4162 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z935,Z5407,Z935,Z935⟩,⟨Z1755,Z7037,Z1755,Z1755⟩,⟨(R u120 Z2859 120),Z7708,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨Z293,(R (R Z4768 u12 12) u76 76),Z293,Z293⟩,⟨(R u7 Z1132 7),(R Z5704 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1987 7),Z7153,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3359⟩,⟨⟨(R u65 Z431 65),(R (R Z4882 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1355,Z6787,Z1355,Z1355⟩,⟨(R u111 (R u107 Z2232 107) 111),Z7354,(R u111 (R u107 Z2232 107) 111),(R u111 (R u107 Z2232 107) 111)⟩,Z3563⟩,⟨⟨(R u7 Z716 7),(R Z5111 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z6893,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2560,Z7516,Z2560,Z2560⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4312,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z973,(R Z5515 u96 96),Z973,Z973⟩,⟨(R u107 Z1805 107),Z7062,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u121 Z2956 121),Z7753,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4792 u12 12) u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1171 71),Z6715,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2052,Z7208,Z2052,Z2052⟩,Z3417⟩,⟨⟨(R Z490 u76 76),(R Z4910 u84 84),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1385,Z6808,Z1385,Z1385⟩,⟨(R (R Z2294 u76 76) u100 100),Z7399,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3611⟩,⟨⟨Z772,(R Z5172 u84 84),Z772,Z772⟩,⟨Z1579,Z6924,Z1579,Z1579⟩,⟨(R u116 Z2643 116),Z7553,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4667,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1049,(R Z5610 u96 96),Z1049,Z1049⟩,⟨Z1893,Z7084,Z1893,Z1893⟩,⟨(R u121 Z3059 121),Z7819,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4819 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1239 57),Z6737,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2119 121),Z7265,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3456⟩,⟨⟨Z620,(R Z4984 u96 96),Z620,Z620⟩,⟨Z1405,Z6834,Z1405,Z1405⟩,⟨(R u111 Z2435 111),Z7445,(R u111 Z2435 111),(R u111 Z2435 111)⟩,Z3665⟩,⟨⟨(R u1 Z825 1),(R (R Z5235 u96 96) u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u64 Z1615 64),Z6946,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u116 Z2694 116),Z7592,(R u116 Z2694 116),(R u116 Z2694 116)⟩,(R (R Z3988 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4043 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z888,(R Z5347 u96 96),Z888,Z888⟩,⟨Z1713,Z6992,Z1713,Z1713⟩,⟨Z2842,Z7660,Z2842,Z2842⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4750 u12 12) u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1103,(R Z5658 u100 100),Z1103,Z1103⟩,⟨Z1951,Z7122,Z1951,Z1951⟩,Z3319⟩,⟨⟨Z387,(R (R Z4849 u12 12) u76 76),Z387,Z387⟩,⟨Z1317,Z6767,Z1317,Z1317⟩,⟨(R u111 (R u107 Z2216 107) 111),Z7325,(R u111 (R u107 Z2216 107) 111),(R u111 (R u107 Z2216 107) 111)⟩,Z3525⟩,⟨⟨(R u94 Z681 94),(R Z5073 u84 84),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R u94 Z1479 94),Z6870,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u57 Z2518 57),Z7495,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3738⟩⟩,⟨⟨⟨Z35,(R Z4172 u84 84),Z35,Z35⟩,⟨Z943,Z5429,Z943,Z943⟩,⟨(R Z1759 u100 100),Z7048,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2869,Z7723,Z2869,Z2869⟩⟩,⟨⟨Z297,(R (R Z4774 u12 12) u76 76),Z297,Z297⟩,⟨(R u7 Z1141 7),Z5773,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2007 71),Z7162,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3376⟩,⟨⟨Z447,(R (R Z4887 u12 12) u76 76),Z447,Z447⟩,⟨Z1363,Z6793,Z1363,Z1363⟩,⟨Z2242,Z7362,Z2242,Z2242⟩,Z3569⟩,⟨⟨(R u71 Z736 71),(R (R Z5121 u84 84) u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1556,Z6897,Z1556,Z1556⟩,⟨(R (R Z2585 u54 54) u58 58),Z7523,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4443 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z981,(R Z5520 u96 96),Z981,Z981⟩,⟨Z1820,Z7068,Z1820,Z1820⟩,⟨(R u121 Z2963 121),Z7762,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4797 u12 12) u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1177,Z6720,Z1177,Z1177⟩,⟨(R Z2056 u56 56),Z7222,(R Z2056 u56 56),(R Z2056 u56 56)⟩,Z3425⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z4919 u84 84),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1389,Z6812,Z1389,Z1389⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z7405,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,Z3632⟩,⟨⟨Z782,(R Z5192 u84 84),Z782,Z782⟩,⟨Z1594,Z6928,Z1594,Z1594⟩,⟨(R u116 Z2647 116),Z7568,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3898⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4702,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1064,(R Z5627 u96 96),Z1064,Z1064⟩,⟨Z1899,Z7091,Z1899,Z1899⟩,(R u116 Z3105 116)⟩,⟨⟨(R u7 Z340 7),(R (R (R (R Z4826 u12 12) u76 76) u96 96) u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1265 121),Z6741,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2126 121),Z7274,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3471⟩,⟨⟨Z641,(R Z4992 u100 100),Z641,Z641⟩,⟨Z1424,Z6840,Z1424,Z1424⟩,⟨(R u111 (R u107 Z2440 107) 111),Z7454,(R u111 (R u107 Z2440 107) 111),(R u111 (R u107 Z2440 107) 111)⟩,Z3689⟩,⟨⟨(R u65 Z845 65),(R Z5242 u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1659,Z6952,Z1659,Z1659⟩,⟨Z2719,Z7600,Z2719,Z2719⟩,(R (R (R Z3998 u12 12) u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4120,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z913 u84 84),(R Z5353 u100 100),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1726,Z6997,Z1726,Z1726⟩,⟨Z2851,Z7690,Z2851,Z2851⟩⟩,⟨⟨Z268,(R (R (R Z4754 u12 12) u76 76) u84 84),Z268,Z268⟩,⟨Z1108,(R Z5686 u100 100),Z1108,Z1108⟩,⟨(R (R Z1971 u110 110) u118 118),Z7130,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z3326⟩,⟨⟨(R u65 Z415 65),(R (R Z4862 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1328,Z6775,Z1328,Z1328⟩,⟨(R u111 (R u107 Z2221 107) 111),Z7336,(R u111 (R u107 Z2221 107) 111),(R u111 (R u107 Z2221 107) 111)⟩,Z3533⟩,⟨⟨(R u94 Z690 94),(R Z5086 u84 84),(R u94 Z690 94),(R u94 Z690 94)⟩,⟨Z1487,Z6885,Z1487,Z1487⟩,⟨(R u121 Z2541 121),Z7503,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4208 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z961,(R Z5442 u96 96),Z961,Z961⟩,⟨(R Z1764 u100 100),Z7054,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u120 Z2914 120),Z7737,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4779 u12 12) u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1148 7),Z5838,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2016 71),Z7181,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3384⟩,⟨⟨(R Z464 u12 12),(R (R Z4893 u12 12) u76 76),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1372,Z6798,Z1372,Z1372⟩,⟨Z2259,Z7373,Z2259,Z2259⟩,Z3579⟩,⟨⟨(R u71 Z745 71),(R (R Z5126 u84 84) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1563,Z6907,Z1563,Z1563⟩,⟨(R u116 Z2602 116),Z7527,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4463 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z992 u52 52),(R (R Z5592 u96 96) u100 100),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z1827,Z7072,Z1827,Z1827⟩,⟨(R u121 Z3045 121),Z7778,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4803 u12 12) u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1203,Z6725,Z1203,Z1203⟩,⟨Z2071,Z7241,Z2071,Z2071⟩,Z3441⟩,⟨⟨(R u107 Z538 107),(R Z4924 u96 96),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1393,Z6818,Z1393,Z1393⟩,⟨(R u111 Z2336 111),Z7413,(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3644⟩,⟨⟨(R (R Z807 u76 76) u96 96),Z5201,(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R Z1601 u96 96),Z6934,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2652,Z7581,Z2652,Z2652⟩,(R (R Z3974 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4734 u12 12) u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1073,(R Z5633 u96 96),Z1073,Z1073⟩,⟨Z1914,Z7099,Z1914,Z1914⟩,(R u111 Z3254 111)⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4832 u12 12) u76 76) u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1274 121),Z6747,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7295,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3500⟩,⟨⟨Z649,Z5045,Z649,Z649⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z6844,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2454,Z7464,Z2454,Z2454⟩,Z3694⟩,⟨⟨(R u65 Z853 65),(R Z5257 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1674 1),Z6961,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2757,Z7608,Z2757,Z2757⟩,(R (R (R Z4004 u12 12) u76 76) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30819 ok30819)
