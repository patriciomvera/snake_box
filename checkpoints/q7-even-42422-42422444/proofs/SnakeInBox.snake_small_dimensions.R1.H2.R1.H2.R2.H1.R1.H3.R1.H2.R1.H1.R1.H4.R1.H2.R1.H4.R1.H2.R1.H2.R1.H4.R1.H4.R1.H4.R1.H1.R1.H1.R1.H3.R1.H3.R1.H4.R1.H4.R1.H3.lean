import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4_R1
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
private def s31714 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3252619) (lf 90117) (lf 90117)) (node (lf 11476967587) (lf 1026906485001322524) (lf 11476967587) (lf 11476967587)) (node (lf 140200551833759) (lf 7231754255613330292744) (lf 140200551833759) (lf 140200551833759)) (lf 1071986469458493610)) (node (node (lf 1138699) (lf 98960878764043) (lf 1138699) (lf 1138699)) (node (lf 90068884478223274941366282) (lf 1144013269854912564) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436416069) (lf 5682263784414951669772) (lf 5436416069) (lf 5436416069)) (lf 811091)) (node (node (lf 14027202705) (lf 126452897726550) (lf 14027202705) (lf 14027202705)) (node (lf 11216124826914795126800) (lf 9372026953419035902006) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14698569875) (lf 828750302432985110) (lf 14698569875) (lf 14698569875)) (lf 3178761)) (node (node (lf 1286173) (lf 1026940568519524376) (lf 1286173) (lf 1286173)) (node (lf 105015642841255) (lf 8053768268) (lf 105015642841255) (lf 105015642841255)) (node (lf 15772459235) (lf 909828290805055524) (lf 15772459235) (lf 15772459235)) (lf 3424567))) (node (node (node (lf 1138823) (lf 3506559) (lf 1138823) (lf 1138823)) (node (lf 12148056227) (lf 9371765739143089799212) (lf 12148056227) (lf 12148056227)) (node (lf 141300197630113) (lf 7231799291609604079624) (lf 141300197630113) (lf 141300197630113)) (lf 69826438324271)) (node (node (lf 95118293049477) (lf 100064618528822) (lf 95118293049477) (lf 95118293049477)) (node (lf 1351106279510458404) (lf 8855419039062914973748) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1053955576127045770) (lf 6272568601973985820684) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 8523800679)) (node (node (lf 1220629) (lf 1080989263955099748) (lf 1220629) (lf 1220629)) (node (lf 132504104607889) (lf 8855419045659984740416) (lf 132504104607889) (lf 132504104607889)) (node (lf 6376087635) (lf 891813891356016662) (lf 6376087635) (lf 6376087635)) (lf 3162391)) (node (node (lf 846763051944411276) (lf 8412490002516081475612) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 105565532897460) (lf 1144046255204073548) (lf 105565532897460) (lf 105565532897460)) (node (lf 1062975421309026468) (lf 891813893100847152) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3162439))) (node (node (node (lf 2483134469) (lf 9329115160) (lf 2483134469) (lf 2483134469)) (node (lf 56628540203047) (lf 1144008871808434220) (lf 56628540203047) (lf 56628540203047)) (node (lf 14161600707) (lf 828752500516749320) (lf 14161600707) (lf 14161600707)) (lf 140203773485287)) (node (node (lf 1433745) (lf 9328754760) (lf 1433745) (lf 1433745)) (node (lf 8707655931444491223180) (lf 1144013269855305780) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6375989323) (lf 7305658327697637818380) (lf 6375989323) (lf 6375989323)) (lf 69826975096895)) (node (node (lf 47832447000599) (lf 981870486713761816) (lf 47832447000599) (lf 47832447000599)) (node (lf 1466515) (lf 131948912148552) (lf 1466515) (lf 1466515)) (node (lf 1826911) (lf 8781587012478017601562) (lf 1826911) (lf 1826911)) (lf 3277089)) (node (node (lf 14966595743) (lf 8855256896282189807644) (lf 14966595743) (lf 14966595743)) (node (lf 1548461) (lf 8855464095949909688410) (lf 1548461) (lf 1548461)) (node (lf 1071983720075411622) (lf 999907981276201030) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3424599))) (node (node (node (lf 73735) (lf 85771236081692) (lf 73735) (lf 73735)) (node (lf 11208532105) (lf 8855256909476329340980) (lf 11208532105) (lf 11208532105)) (node (lf 98530627489893313900199942) (lf 999900281473581064) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 62129856716849)) (node (node (lf 5435957261) (lf 9060401228) (lf 5435957261) (lf 5435957261)) (node (lf 11879702695) (lf 981884780365398070) (lf 11879702695) (lf 11879702695)) (node (lf 1712209) (lf 8191029990041315360788) (lf 1712209) (lf 1712209)) (lf 2105599)) (node (node (lf 1261021641035644936) (lf 105561169854488) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 30239992635415) (lf 1053967664244621384) (lf 30239992635415) (lf 30239992635415)) (node (lf 1827025) (lf 7305766425083811184672) (lf 1827025) (lf 1827025)) (lf 3457325)) (node (node (lf 106113677910173) (lf 1026906483658948636) (lf 106113677910173) (lf 106113677910173)) (node (lf 96114251527134608588390430) (lf 1080989262948466788) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 1925227) (lf 3391851)))) (node (node (node (node (lf 155659) (lf 3449251) (lf 155659) (lf 155659)) (node (lf 12013854883) (lf 9371981903129110954012) (lf 12013854883) (lf 12013854883)) (node (lf 175926223028272) (lf 5534689829625983565832) (lf 175926223028272) (lf 175926223028272)) (lf 15906726117)) (node (node (lf 614411) (lf 1026919677798285323) (lf 614411) (lf 614411)) (node (lf 129204227498147) (lf 1035926877187440692) (lf 129204227498147) (lf 129204227498147)) (node (lf 12101424440460528091144) (lf 6272559594774731063308) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 2023651)) (node (node (lf 1812111379) (lf 8053768203) (lf 1812111379) (lf 1812111379)) (node (lf 12953460911) (lf 981890277923422272) (lf 12953460911) (lf 12953460911)) (node (lf 1613973) (lf 8191075027137100775446) (lf 1613973) (lf 1613973)) (lf 3293449)) (node (node (lf 18143888187405) (lf 1144034160575987736) (lf 18143888187405) (lf 18143888187405)) (node (lf 135802505322647) (lf 1080983764853276748) (lf 135802505322647) (lf 135802505322647)) (node (lf 15504007363) (lf 7305793448880598712356) (lf 15504007363) (lf 15504007363)) (lf 3277119))) (node (node (node (lf 1204363) (lf 9060286475) (lf 1204363) (lf 1204363)) (node (lf 12148121765) (lf 1026915279751938092) (lf 12148121765) (lf 12148121765)) (node (lf 9445602264933595480224) (lf 8781325793804024987656) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 110621361578709332567638062)) (node (node (lf 774704907479523466) (lf 1035927978913873974) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 97318390292645) (lf 8634103146174271488052) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921925) (lf 7305586270103599759372) (lf 44535388921925) (lf 44535388921925)) (lf 7986798647)) (node (node (lf 10182728842672787832836) (lf 125353654681700) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 3557187619) (lf 8855464081656258527296) (lf 3557187619) (lf 3557187619)) (node (lf 12765570287405265141786) (lf 7305793441184017317910) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3326231)) (node (node (lf 2214846487) (lf 810733699934355484) (lf 2214846487) (lf 2214846487)) (node (lf 12684976283) (lf 119854821228630) (lf 12684976283) (lf 12684976283)) (node (lf 7449927719) (lf 7674737344151785357360) (lf 7449927719) (lf 7449927719)) (lf 3293511))) (node (node (node (lf 4630814725) (lf 85770967253020) (lf 4630814725) (lf 4630814725)) (node (lf 10847144912193109417990) (lf 8855419034664868462636) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8338874188302428700867) (lf 828753600028393480) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 140203773485231)) (node (node (lf 1695883) (lf 125353386082376) (lf 1695883) (lf 1695883)) (node (lf 1433647) (lf 100061330079798) (lf 1433647) (lf 1433647)) (node (lf 7449862223) (lf 882806691430170636) (lf 7449862223) (lf 7449862223)) (lf 1720444884563509310)) (node (node (lf 84023517546408279781031942) (lf 94566053412888) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1387137825643986964) (lf 125351037157448) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 69825364418639) (lf 7305658338692754096160) (lf 69825364418639) (lf 69825364418639)) (lf 3227943)) (node (node (lf 12819095703) (lf 8043645193033766928412) (lf 12819095703) (lf 12819095703)) (node (lf 12953559197) (lf 1035947769116541018) (lf 12953559197) (lf 12953559197)) (node (lf 7584145509) (lf 7305793463174249873470) (lf 7584145509) (lf 7584145509)) (lf 3277151))) (node (node (node (lf 1122439) (lf 94567060275244) (lf 1122439) (lf 1122439)) (node (lf 12416589989) (lf 864790089602433076) (lf 12416589989) (lf 12416589989)) (node (lf 127007486173379) (lf 7305793433487435923464) (lf 127007486173379) (lf 127007486173379)) (lf 132507192107185)) (node (node (lf 3288604689) (lf 126450682920971) (lf 3288604689) (lf 3288604689)) (node (lf 12819226795) (lf 1144014369366655030) (lf 12819226795) (lf 12819226795)) (node (lf 12396716465226540220432) (lf 7305631310497920057364) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 2105537)) (node (node (lf 85232590831888008332066826) (lf 128649974579224) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11437512784544503578646) (lf 1053968763756265544) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 17248805025) (lf 7453367399271520305184) (lf 17248805025) (lf 17248805025)) (lf 3244337)) (node (node (lf 10805813393) (lf 1026906483659030556) (lf 10805813393) (lf 10805813393)) (node (lf 12953575583) (lf 1080990362460094566) (lf 12953575583) (lf 12953575583)) (lf 1630363545428901930) (lf 3162479)))) (node (node (node (node (lf 548883) (lf 3187075) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 9372026939125384740892) (lf 1351717) (lf 1351717)) (node (lf 106115691389105) (lf 7305577260705321746440) (lf 106115691389105) (lf 106115691389105)) (lf 15906676909)) (node (node (lf 1663115) (lf 98965107179572) (lf 1663115) (lf 1663115)) (node (lf 15771984035) (lf 1144013269854945332) (lf 15771984035) (lf 15771984035)) (node (lf 58829979639883) (lf 7231790286609372577804) (lf 58829979639883) (lf 58829979639883)) (lf 1859763)) (node (node (lf 12013707411) (lf 1080983764853276683) (lf 12013707411) (lf 12013707411)) (node (lf 11879686289) (lf 1144019866924679232) (lf 11879686289) (lf 11879686289)) (node (lf 65427317907527) (lf 7231862349700968775702) (lf 65427317907527) (lf 65427317907527)) (lf 3293453)) (node (node (lf 88521223397517) (lf 1080990361923141656) (lf 88521223397517) (lf 88521223397517)) (node (lf 9076653869361651925142) (lf 1080989262411497548) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1876069) (lf 882806693175001126) (lf 1876069) (lf 1876069)) (lf 3408193))) (node (node (node (lf 1597587) (lf 9060286488) (lf 1597587) (lf 1597587)) (node (lf 15369412773) (lf 1144008871808401452) (lf 15369412773) (lf 15369412773)) (node (lf 4765294659) (lf 6125039683181291503624) (lf 4765294659) (lf 4765294659)) (lf 140203907735787)) (node (node (lf 647185) (lf 105562176553024) (lf 647185) (lf 647185)) (node (lf 130303739125901) (lf 8855473082258443518004) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535388872717) (lf 7305604284502109274124) (lf 44535388872717) (lf 44535388872717)) (lf 16577781943)) (node (node (lf 99516339626117) (lf 1080990361923141643) (lf 99516339626117) (lf 99516339626117)) (node (lf 12282405043) (lf 1053947873974894656) (lf 12282405043) (lf 12282405043)) (node (lf 122060489244874) (lf 7674737329858134196246) (lf 122060489244874) (lf 122060489244874)) (lf 3195163)) (node (node (lf 4228112411) (lf 8633886960198017777692) (lf 4228112411) (lf 4228112411)) (node (lf 12013887643) (lf 1144039658134208598) (lf 12013887643) (lf 12013887643)) (node (lf 131407143526567) (lf 909831590682116158) (lf 131407143526567) (lf 131407143526567)) (lf 3260747))) (node (node (node (lf 13221568645) (lf 1026906486276390940) (lf 13221568645) (lf 13221568645)) (node (lf 15503515811) (lf 1035922480349102124) (lf 15503515811) (lf 15503515811)) (node (lf 15369543875) (lf 8191102041038283653128) (lf 15369543875) (lf 15369543875)) (lf 9372026984762366017710)) (node (node (lf 1433759) (lf 126450682888203) (lf 1433759) (lf 1433759)) (node (lf 7449485359) (lf 1080963973643829302) (lf 7449485359) (lf 7449485359)) (node (lf 16040730831) (lf 1071957875780075532) (lf 16040730831) (lf 16040730831)) (lf 140204310388927)) (node (node (lf 100065692762246) (lf 1026919677798285336) (lf 100065692762246) (lf 100065692762246)) (node (lf 103916265447573) (lf 139646433149000) (lf 103916265447573) (lf 103916265447573)) (node (lf 105785658223678075989245982) (lf 7674638256163890004000) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3162411)) (node (node (lf 1318945) (lf 85767678918684) (lf 1318945) (lf 1318945)) (node (lf 1564735) (lf 1080983765390327898) (lf 1564735) (lf 1564735)) (node (lf 7584145481) (lf 8191246189211708604484) (lf 7584145481) (lf 7584145481)) (lf 3375461))) (node (node (node (lf 1122313) (lf 1053936877918584843) (lf 1122313) (lf 1122313)) (node (lf 828759099600830600) (lf 98961147363380) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 126457663250566) (lf 7453376393276635529224) (lf 126457663250566) (lf 126457663250566)) (lf 141303419117745)) (node (node (lf 10805715085) (lf 8053686279) (lf 10805715085) (lf 10805715085)) (node (lf 16040583343) (lf 8486529194683838267446) (lf 16040583343) (lf 16040583343)) (node (lf 131955422773392) (lf 6493992585651732906004) (lf 131955422773392) (lf 131955422773392)) (lf 3252619)) (node (node (lf 120407194837147) (lf 119852807847960) (lf 120407194837147) (lf 120407194837147)) (node (lf 101717107957927) (lf 1080992560946430024) (lf 101717107957927) (lf 101717107957927)) (node (lf 17248690337) (lf 8781541979780278698016) (lf 17248690337) (lf 17248690337)) (lf 3375413)) (node (node (lf 1335331) (lf 8412697168098940895260) (lf 1335331) (lf 1335331)) (node (lf 140200686117039) (lf 1144042956669255786) (lf 140200686117039) (lf 140200686117039)) (lf 131407546245291) (lf 3342703)))) (node (node (node (node (lf 1138821) (lf 3383707) (lf 1138821) (lf 1138821)) (node (lf 55528894275589) (lf 8043591158634331406380) (lf 55528894275589) (lf 55528894275589)) (node (lf 106115557171361) (lf 6051207670890045292552) (lf 106115557171361) (lf 106115557171361)) (lf 69826572574827)) (node (node (lf 81000833945388945089052676) (lf 864791188308672523) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055131661) (lf 1144013269855027252) (lf 26941055131661) (lf 26941055131661)) (node (lf 129206509461699) (lf 8191020978444014092300) (lf 129206509461699) (lf 129206509461699)) (lf 8523817079)) (node (node (lf 14161207443) (lf 1035953267681312868) (lf 14161207443) (lf 14161207443)) (node (lf 132503030833297) (lf 105561169952832) (lf 132503030833297) (lf 132503030833297)) (node (lf 12618104422856248672326) (lf 828759098526138390) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3260687)) (node (node (lf 103914654638221) (lf 139646433427480) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115288719541) (lf 126451891093580) (lf 106115288719541) (lf 106115288719541)) (node (lf 125909316706469) (lf 7674737338654227218470) (lf 125909316706469) (lf 125909316706469)) (lf 3547567))) (node (node (node (lf 872488965) (lf 125353386082328) (lf 872488965) (lf 872488965)) (node (lf 125905692565637) (lf 1035922479140929580) (lf 125905692565637) (lf 125905692565637)) (node (lf 13624713411) (lf 7674566185375712411656) (lf 13624713411) (lf 13624713411)) (lf 132507192058063)) (node (node (lf 81605370723245044590002182) (lf 981890281211904064) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915460010125) (lf 1053941276905127988) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465223) (lf 7305631306099873546252) (lf 5436465223) (lf 5436465223)) (lf 2105533)) (node (node (lf 810733704834072708) (lf 128650914381835) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1499315) (lf 119852807848008) (lf 1499315) (lf 1499315)) (node (lf 999919527894007962) (lf 7305631313796454940698) (lf 999919527894007962) (lf 999919527894007962)) (lf 3391773)) (node (node (lf 6375858207) (lf 819740899189112860) (lf 6375858207) (lf 6375858207)) (node (lf 103366039781530) (lf 131949449314390) (lf 103366039781530) (lf 103366039781530)) (node (lf 131407143297191) (lf 936856486981271620) (lf 131407143297191) (lf 131407143297191)) (lf 3244369))) (node (node (node (lf 11074183301) (lf 1080949679992307723) (lf 11074183301) (lf 11074183301)) (node (lf 127005875298467) (lf 819754093060210740) (lf 127005875298467) (lf 127005875298467)) (node (lf 47833655337027) (lf 855785093397463048) (lf 47833655337027) (lf 47833655337027)) (lf 9372022478413690945710)) (node (node (lf 1187857) (lf 131950724382792) (lf 1187857) (lf 1187857)) (node (lf 4228243495) (lf 1026920777310109750) (lf 4228243495) (lf 4228243495)) (node (lf 14966972615) (lf 828744804740546580) (lf 14966972615) (lf 14966972615)) (lf 1153061708850118846)) (node (node (lf 13745439023113) (lf 1144013269854748696) (lf 13745439023113) (lf 13745439023113)) (node (lf 828761849185206420) (lf 1080983764853276744) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 17114587343) (lf 891813892027105312) (lf 17114587343) (lf 17114587343)) (lf 3309867)) (node (node (lf 35736342700049) (lf 1053928081825792028) (lf 35736342700049) (lf 35736342700049)) (node (lf 69823350956079) (lf 1035953266674679908) (lf 69823350956079) (lf 69823350956079)) (lf 8121000009) (lf 3539301))) (node (node (node (lf 9740205138888510980100) (lf 1144008871808172043) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 101166882275464) (lf 1035926877187407924) (lf 101166882275464) (lf 101166882275464)) (node (lf 40136939708425) (lf 7674755336560062316552) (lf 40136939708425) (lf 40136939708425)) (lf 9445818464107209818288)) (node (node (lf 11879456905) (lf 119855827861590) (lf 11879456905) (lf 11879456905)) (node (lf 62126769446957) (lf 8855473083357955145782) (lf 62126769446957) (lf 62126769446957)) (node (lf 1794259) (lf 936849887495585812) (lf 1794259) (lf 1794259)) (lf 3482023)) (node (node (lf 10671579283) (lf 131948912148504) (lf 10671579283) (lf 10671579283)) (node (lf 135802505339063) (lf 1144046255204073544) (lf 135802505339063) (lf 135802505339063)) (node (lf 7181475939) (lf 828759099465662500) (lf 7181475939) (lf 7181475939)) (lf 3506485)) (node (node (lf 3422871587) (lf 9371927859933582409756) (lf 3422871587) (lf 3422871587)) (node (lf 17114325175) (lf 5682227753418909384712) (lf 17114325175) (lf 17114325175)) (lf 131407411765419) (lf 3391859))))) (node (node (node (node (node (lf 155653) (lf 3375481) (lf 155653) (lf 155653)) (node (lf 12013838499) (lf 9371972895929856196636) (lf 12013838499) (lf 12013838499)) (node (lf 9371810785588483047582) (lf 7305541231908302716936) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 1062978719843958954)) (node (node (lf 106507) (lf 98965375254580) (lf 106507) (lf 106507)) (node (lf 10994736874783047434250) (lf 98961818484788) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 44535120437257) (lf 5903624713299868942348) (lf 44535120437257) (lf 44535120437257)) (lf 811059)) (node (node (lf 7674638256168252833928) (lf 126450683002891) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11216124835161333678096) (lf 1144014369366933558) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1728709) (lf 7231844335302459260950) (lf 1728709) (lf 1728709)) (lf 3211529)) (node (node (lf 18143888236565) (lf 1035947767908483096) (lf 18143888236565) (lf 18143888236565)) (node (lf 100617327796375) (lf 139646433149004) (lf 100617327796375) (lf 100617327796375)) (node (lf 15369789635) (lf 936849888569327652) (lf 15369789635) (lf 15369789635)) (lf 3522871))) (node (node (node (lf 1204359) (lf 3539327) (lf 1204359) (lf 1204359)) (node (lf 15369281699) (lf 864785694508711980) (lf 15369281699) (lf 15369281699)) (node (lf 7121298999747529801888) (lf 7305586267904576503816) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 69826438291535)) (node (node (lf 6346382602072256233604) (lf 100061329932299) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1351106279510458380) (lf 981883682867068980) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1053962173398212746) (lf 6493929530858903093260) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 8523800663)) (node (node (lf 29138736029715) (lf 1080989262411497483) (lf 29138736029715) (lf 29138736029715)) (node (lf 8855301943827497320592) (lf 981890279936835648) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6376087627) (lf 909828289865531414) (lf 6376087627) (lf 6376087627)) (lf 3227927)) (node (node (lf 846764701413179532) (lf 8855211860285916020764) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12819341483) (lf 139646433427532) (lf 12819341483) (lf 12819341483)) (node (lf 129757741613220) (lf 909828291610361904) (lf 129757741613220) (lf 129757741613220)) (lf 3211591))) (node (node (node (lf 4630618117) (lf 139647037456408) (lf 4630618117) (lf 4630618117)) (node (lf 10846928735012479320070) (lf 94566053756972) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15235342531) (lf 7231862342004387381256) (lf 15235342531) (lf 15235342531)) (lf 131407411994831)) (node (node (lf 1695889) (lf 9060401224) (lf 1695889) (lf 1695889)) (node (lf 8707709976289488486540) (lf 8412580088802280210486) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449731147) (lf 7305676342096147333132) (lf 7449731147) (lf 7449731147)) (lf 69826438225983)) (node (node (lf 47832447049751) (lf 1026906483658555416) (lf 47832447049751) (lf 47832447049751)) (node (lf 1482805) (lf 8053686344) (lf 1482805) (lf 1482805)) (node (lf 52232909938767) (lf 828752502127362080) (lf 52232909938767) (lf 52232909938767)) (lf 3195173)) (node (node (lf 10671579287) (lf 819740902141902876) (lf 10671579287) (lf 10671579287)) (node (lf 1548445) (lf 1026940569861783642) (lf 1548445) (lf 1548445)) (node (lf 1108012517094375590) (lf 1071965575314260038) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3490135))) (node (node (node (lf 188423) (lf 810742494416699403) (lf 188423) (lf 188423)) (node (lf 12416589991) (lf 819754096281436212) (lf 12416589991) (lf 12416589991)) (node (lf 98531217785703672605851654) (lf 1071957875511640072) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7583965233)) (node (node (lf 2214731785) (lf 9328836684) (lf 2214731785) (lf 2214731785)) (node (lf 12819243183) (lf 1026920777310191670) (lf 12819243183) (lf 12819243183)) (node (lf 62127843418185) (lf 6125039689778361270292) (lf 62127843418185) (lf 62127843418185)) (lf 17249067201)) (node (node (lf 1261025489527668744) (lf 5771952152) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 34638307581975) (lf 1080989262411497544) (lf 34638307581975) (lf 34638307581975)) (node (lf 2105567) (lf 7674701306558673305632) (lf 2105567) (lf 2105567)) (lf 3522861)) (node (node (lf 10805829789) (lf 1035913683047907356) (lf 10805829789) (lf 10805829789)) (node (lf 11732696719070564040734) (lf 9372026978707803340900) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 61030076604459) (lf 3441003)))) (node (node (node (node (lf 286731) (lf 3473785) (lf 286731) (lf 286731)) (node (lf 12013887651) (lf 8855491083462813499420) (lf 12013887651) (lf 12013887651)) (node (lf 175926223028256) (lf 6124985639985762959368) (lf 175926223028256) (lf 175926223028256)) (lf 15906726061)) (node (node (lf 1155211) (lf 1035926877187244043) (lf 1155211) (lf 1155211)) (node (lf 15772000427) (lf 1053941275965358132) (lf 15772000427) (lf 15772000427)) (node (lf 1663051) (lf 6493920523659648335884) (lf 1663051) (lf 1663051)) (lf 2023635)) (node (node (lf 1812127763) (lf 139646433148939) (lf 1812127763) (lf 1812127763)) (node (lf 16174686383) (lf 1026926274868215872) (lf 16174686383) (lf 16174686383)) (node (lf 14094467220) (lf 6272631657866327261206) (lf 14094467220) (lf 14094467220)) (lf 3326217)) (node (node (lf 2214830093) (lf 1080989262411497496) (lf 2214830093) (lf 2214830093)) (node (lf 135801968320663) (lf 119854821228620) (lf 135801968320663) (lf 135801968320663)) (node (lf 15504007331) (lf 7674728330355460833316) (lf 15504007331) (lf 15504007331)) (lf 3309887))) (node (node (node (lf 1335435) (lf 9060401163) (lf 1335435) (lf 1335435)) (node (lf 11611185285) (lf 1035922479140896812) (lf 11611185285) (lf 11611185285)) (node (lf 9445602264933327044768) (lf 7231817306008113594376) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 110621361578709332299202606)) (node (node (lf 774704907278172292) (lf 1080963973643681803) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 97318390292621) (lf 8855464075059188760628) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388921869) (lf 7453160222693544607756) (lf 44535388921869) (lf 44535388921869)) (lf 7986667575)) (node (node (lf 99516339626131) (lf 1144039658134208523) (lf 99516339626131) (lf 99516339626131)) (node (lf 3557187603) (lf 1026926276210622528) (lf 3557187603) (lf 3557187603)) (node (lf 122610245066907) (lf 7453367393773962166294) (lf 122610245066907) (lf 122610245066907)) (lf 3408153)) (node (node (lf 4228128799) (lf 8043591149838238384156) (lf 4228128799) (lf 4228128799)) (node (lf 12819259563) (lf 1144034160575987798) (lf 12819259563) (lf 12819259563)) (node (lf 6912794663) (lf 8781541988576371720240) (lf 6912794663) (lf 6912794663)) (lf 3342663))) (node (node (node (lf 9463472261) (lf 85771235721244) (lf 9463472261) (lf 9463472261)) (node (lf 88859811120685952352403462) (lf 981879284820557868) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1613893) (lf 7231871349203642138632) (lf 1613893) (lf 1613893)) (lf 140203773452495)) (node (node (lf 1302663) (lf 125351037042699) (lf 1302663) (lf 1302663)) (node (lf 3288719403) (lf 981884780365283382) (lf 3288719403) (lf 3288719403)) (node (lf 14027448523) (lf 891813890684928012) (lf 14027448523) (lf 14027448523)) (lf 14093884494345342271550)) (node (node (lf 100615985488019) (lf 1144008871808172056) (lf 100615985488019) (lf 100615985488019)) (node (lf 169328347742228) (lf 126450683002952) (lf 169328347742228) (lf 169328347742228)) (node (lf 69825364418591) (lf 7305676353091263610912) (lf 69825364418591) (lf 69825364418591)) (lf 3260711)) (node (node (lf 14966579351) (lf 8412580074508629049372) (lf 14966579351) (lf 14966579351)) (node (lf 12685058221) (lf 9371981937213971415130) (lf 12685058221) (lf 12685058221)) (node (lf 8121016421) (lf 7674728344649111994430) (lf 8121016421) (lf 8121016421)) (lf 3318163))) (node (node (node (lf 1237127) (lf 94563100622859) (lf 1237127) (lf 1237127)) (node (lf 11879620745) (lf 8412580087702768582708) (lf 11879620745) (lf 11879620745)) (node (lf 113263053914246) (lf 7453367386077380771848) (lf 113263053914246) (lf 113263053914246)) (lf 141303419363537)) (node (node (lf 5436088337) (lf 128649974611979) (lf 5436088337) (lf 5436088337)) (node (lf 16040452267) (lf 8412697182392592056374) (lf 16040452267) (lf 16040452267)) (node (lf 12396716465226540187664) (lf 7674566191972782178324) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3187075)) (node (node (lf 10404368998033136959498) (lf 131948912115736) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 11437512780695877238806) (lf 1080990361923141704) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 2105553) (lf 7674728328156437577760) (lf 2105553) (lf 2105553)) (lf 3260721)) (node (node (lf 12953329821) (lf 1035913683047989276) (lf 12953329821) (lf 12953329821)) (node (lf 17114341567) (lf 9372026979807314968678) (lf 17114341567) (lf 17114341567)) (lf 1630361895557480490) (lf 3260783)))) (node (node (node (node (lf 548899) (lf 3219847) (lf 548899) (lf 548899)) (node (lf 29140078338083) (lf 1144000075715772444) (lf 29140078338083) (lf 29140078338083)) (node (lf 106115691389089) (lf 7674512142180183867400) (lf 106115691389089) (lf 106115691389089)) (lf 1080994218402152620)) (node (node (lf 1155085) (lf 98964099989515) (lf 1155085) (lf 1155085)) (node (lf 8633859947400709554314) (lf 1026919677798563892) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99740291233317385855918090) (lf 7305577262904345001996) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 1728691)) (node (node (lf 14161191059) (lf 1080983766665396314) (lf 14161191059) (lf 14161191059)) (node (lf 16174686381) (lf 981890277923455040) (lf 16174686381) (lf 16174686381)) (node (lf 52232641372183) (lf 828753600967917590) (lf 52232641372183) (lf 52232641372183)) (lf 3162383)) (node (node (lf 86322065875085) (lf 126451891093528) (lf 86322065875085) (lf 86322065875085)) (node (lf 9076626847213796245654) (lf 125352379449420) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6778806309) (lf 891813892429758502) (lf 6778806309) (lf 6778806309)) (lf 3440961))) (node (node (node (lf 1597603) (lf 9060319256) (lf 1597603) (lf 1597603)) (node (lf 15369281669) (lf 94563771973676) (lf 15369281669) (lf 15369281669)) (node (lf 5033746499) (lf 828750301493461000) (lf 5033746499) (lf 5033746499)) (lf 132507192090831)) (node (node (lf 385055) (lf 105558217064459) (lf 385055) (lf 385055)) (node (lf 97318390243469) (lf 1035926878395613236) (lf 97318390243469) (lf 97318390243469)) (node (lf 12248998395249496195084) (lf 7453178237092054122508) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 139654554501302)) (node (node (lf 10537312389) (lf 126452897874022) (lf 10537312389) (lf 10537312389)) (node (lf 1482931) (lf 1080969471739166784) (lf 1482931) (lf 1482931)) (node (lf 122060489244826) (lf 8191246163922941165590) (lf 122060489244826) (lf 122060489244826)) (lf 3244315)) (node (node (lf 6375596059) (lf 8855247889082935050268) (lf 6375596059) (lf 6375596059)) (node (lf 104466222563498) (lf 126451891093590) (lf 104466222563498) (lf 104466222563498)) (node (lf 127008828350631) (lf 1071961177267748926) (lf 127008828350631) (lf 127008828350631)) (lf 3342667))) (node (node (node (lf 10000375941) (lf 1035913683047514123) (lf 10000375941) (lf 10000375941)) (node (lf 12282355879) (lf 1053936878858616876) (lf 12282355879) (lf 12282355879)) (node (lf 15369543813) (lf 6494019600652427411464) (lf 15369543813) (lf 15369543813)) (lf 8855513644349823500462)) (node (node (lf 1695903) (lf 126453166161992) (lf 1695903) (lf 1695903)) (node (lf 3154468903) (lf 100063611781174) (lf 3154468903) (lf 3154468903)) (node (lf 13893198023) (lf 7305766414088694906892) (lf 13893198023) (lf 13893198023)) (lf 140204310257855)) (node (node (lf 100066162565254) (lf 1035926877187244056) (lf 100066162565254) (lf 100066162565254)) (node (lf 101716973625493) (lf 1026940568519524424) (lf 101716973625493) (lf 101716973625493)) (node (lf 14967070927) (lf 8781442900588476366880) (lf 14967070927) (lf 14967070927)) (lf 3195179)) (node (node (lf 35736342749209) (lf 981870486714122268) (lf 35736342749209) (lf 35736342749209)) (node (lf 35738356211759) (lf 9372026973210245202010) (lf 35738356211759) (lf 35738356211759)) (node (lf 8121016393) (lf 8191291226307494019142) (lf 8121016393) (lf 8121016393)) (lf 3391845))) (node (node (node (lf 40133852209157) (lf 94567060668460) (lf 40133852209157) (lf 40133852209157)) (node (lf 101166882275492) (lf 98961818452020) (lf 101166882275492) (lf 101166882275492)) (node (lf 1035941177349128326) (lf 7674737322161552801800) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1153054011731837136)) (node (node (lf 11879456909) (lf 9060679756) (lf 11879456909) (lf 11879456909)) (node (lf 1450033) (lf 8855464076158700388406) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 828752501322055700) (lf 1728595) (lf 1728595)) (lf 3318163)) (node (node (lf 10537361555) (lf 125351037075480) (lf 10537361555) (lf 10537361555)) (node (lf 101717107957911) (lf 128650914381896) (lf 101717107957911) (lf 101717107957911)) (node (lf 140752388227232) (lf 8781587015776552484896) (lf 140752388227232) (lf 140752388227232)) (lf 3391797)) (node (node (lf 2617548835) (lf 8486484144393913319452) (lf 2617548835) (lf 2617548835)) (node (lf 140200686117023) (lf 1144046255204139120) (lf 140200686117023) (lf 140200686117023)) (lf 130307900137643) (lf 3457393)))) (node (node (node (node (lf 1204357) (lf 3408255) (lf 1204357) (lf 1204357)) (node (lf 10773348923200854310916) (lf 810742498980167724) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 106115557105825) (lf 6124994647185017716744) (lf 106115557105825) (lf 106115557105825)) (lf 69826572574823)) (node (node (lf 81000834017446539126980612) (lf 100064618414134) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 8412697181293080428596) (lf 24741897609229) (lf 24741897609229)) (node (lf 129207314800843) (lf 8781316788803793485836) (lf 129207314800843) (lf 129207314800843)) (lf 8121147495)) (node (node (lf 12013756563) (lf 1035953265466703883) (lf 12013756563) (lf 12013756563)) (node (lf 12953460881) (lf 1026926274868330560) (lf 12953460881) (lf 12953460881)) (node (lf 12618104422856248672278) (lf 7231916392896497319958) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3293455)) (node (node (lf 720662262378037388) (lf 774704902646890524) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12416639157) (lf 128650914381900) (lf 12416639157) (lf 12416639157)) (node (lf 129757741859012) (lf 7305703380186586021930) (lf 129757741859012) (lf 129757741859012)) (lf 3490115))) (node (node (node (lf 1409359877) (lf 126452897726488) (lf 1409359877) (lf 1409359877)) (node (lf 125906229436549) (lf 1053936877918847020) (lf 125906229436549) (lf 125906229436549)) (node (lf 14161584323) (lf 8191075019440519381000) (lf 14161584323) (lf 14161584323)) (lf 132507192058031)) (node (node (lf 1187979) (lf 1026926274868150283) (lf 1187979) (lf 1187979)) (node (lf 130303739076749) (lf 9371999930721760002100) (lf 130303739076749) (lf 130303739076749)) (node (lf 6376005711) (lf 828752500785184780) (lf 6376005711) (lf 6376005711)) (lf 1941693)) (node (node (lf 1237015) (lf 131950456012912) (lf 1237015) (lf 1237015)) (node (lf 12282388643) (lf 125351037075528) (lf 12282388643) (lf 12282388643)) (node (lf 745549) (lf 882806692369694746) (lf 745549) (lf 745549)) (lf 3178785)) (node (node (lf 10805829787) (lf 8043600157037493141532) (lf 10805829787) (lf 10805829787)) (node (lf 104465551409306) (lf 1144046255204073558) (lf 104465551409306) (lf 104465551409306)) (node (lf 135805189808295) (lf 999906881764573252) (lf 135805189808295) (lf 135805189808295)) (lf 3342673))) (node (node (node (lf 13221666949) (lf 85769960259591) (lf 13221666949) (lf 13221666949)) (node (lf 8486322024707295297670) (lf 819754093328646196) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 56630687899719) (lf 882806691161735176) (lf 56630687899719) (lf 56630687899719)) (lf 1974385)) (node (node (lf 1140957193) (lf 9060679752) (lf 1140957193) (lf 1140957193)) (node (lf 7449468967) (lf 1035927976699068470) (lf 7449468967) (lf 7449468967)) (node (lf 16040714439) (lf 7305586274501646270484) (lf 16040714439) (lf 16040714439)) (lf 1153061708849987774)) (node (node (lf 18143619768329) (lf 100060390408216) (lf 18143619768329) (lf 18143619768329)) (node (lf 846776247694688404) (lf 119854821228616) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 17114587295) (lf 909828290536620064) (lf 17114587295) (lf 17114587295)) (lf 3375405)) (node (node (lf 10625473221738958618640) (lf 1080949679992668188) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 69823350956063) (lf 9371981942711529554020) (lf 69823350956063) (lf 69823350956063)) (lf 8121098313) (lf 3309929))) (node (node (node (lf 9740205143287027277830) (lf 819754091852234763) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 101166882259080) (lf 1053941275965325364) (lf 101166882259080) (lf 101166882259080)) (node (lf 5436416071) (lf 8191291192222633558024) (lf 5436416071) (lf 5436416071)) (lf 1153054011731607728)) (node (node (lf 14026940553) (lf 119856096297046) (lf 14026940553) (lf 14026940553)) (node (lf 62125695672337) (lf 1035927977907241014) (lf 62125695672337) (lf 62125695672337)) (node (lf 1728707) (lf 7674737328758622568468) (lf 1728707) (lf 1728707)) (lf 3514795)) (node (node (lf 14698143899) (lf 8053686296) (lf 14698143899) (lf 14698143899)) (node (lf 101717107859607) (lf 139646433427528) (lf 101717107859607) (lf 101717107859607)) (node (lf 7181492323) (lf 855785095276511268) (lf 7181492323) (lf 7181492323)) (lf 3522869)) (node (node (lf 6644097059) (lf 8486529180390187106332) (lf 6644097059) (lf 6644097059)) (node (lf 17114325167) (lf 6051162634893771505672) (lf 17114325167) (lf 17114325167)) (lf 129207851638955) (lf 3424627))))) (node (node (node (node (node (lf 286725) (lf 3408249) (lf 286725) (lf 286725)) (node (lf 15235063971) (lf 8855473069064303984668) (lf 15235063971) (lf 15235063971)) (node (lf 1581121) (lf 7453115184498247565320) (lf 1581121) (lf 1581121)) (lf 1071985919098699946)) (node (node (lf 221195) (lf 98961818288139) (lf 221195) (lf 221195)) (node (lf 11745468587) (lf 981883680853688372) (lf 11745468587) (lf 11745468587)) (node (lf 4899512329) (lf 6051198665889813790732) (lf 4899512329) (lf 4899512329)) (lf 679987)) (node (node (lf 1204243) (lf 131950455947350) (lf 1204243) (lf 1204243)) (node (lf 11879702701) (lf 105558217130048) (lf 11879702701) (lf 11879702701)) (node (lf 1728661) (lf 7305631311597431685142) (lf 1728661) (lf 1728661)) (lf 3227913)) (node (node (lf 2214830107) (lf 1080983764853276696) (lf 2214830107) (lf 2214830107)) (node (lf 105015642742935) (lf 1026940568519524428) (lf 105015642742935) (lf 105015642742935)) (node (lf 15369789603) (lf 999900283352629284) (lf 15369789603) (lf 15369789603)) (lf 3211583))) (node (node (node (lf 1335431) (lf 9059893259) (lf 1335431) (lf 1335431)) (node (lf 125905692565667) (lf 94563100852268) (lf 125905692565667) (lf 125905692565667)) (node (lf 9445602264933595545776) (lf 7674521149379438624776) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 69826438291503)) (node (node (lf 702640716170477700) (lf 981884780365135883) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1351104630041640972) (lf 9371927873127721943092) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1053962173196812426) (lf 828744804203675660) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 8523800631)) (node (node (lf 29139004465171) (lf 125353386246244) (lf 29139004465171) (lf 29139004465171)) (node (lf 1466419) (lf 9371927879724791709760) (lf 1466419) (lf 1466419)) (node (lf 6107521051) (lf 936849887629803542) (lf 6107521051) (lf 6107521051)) (lf 3277079)) (node (node (lf 1302559) (lf 774704905868115996) (lf 1302559) (lf 1302559)) (node (lf 12819341467) (lf 1035947767908483158) (lf 12819341467) (lf 12819341467)) (node (lf 1892455) (lf 1071957878195994672) (lf 1892455) (lf 1892455)) (lf 3227975))) (node (node (node (lf 2483200005) (lf 819740903148535836) (lf 2483200005) (lf 2483200005)) (node (lf 10847144907794593103878) (lf 1144008871808516140) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14161633475) (lf 7305649318299359805448) (lf 14161633475) (lf 14161633475)) (lf 131407411994799)) (node (node (lf 1302667) (lf 119855827861576) (lf 1302667) (lf 1302667)) (node (lf 8707709974640019669132) (lf 864791192066850870) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6375989319) (lf 7010555458514021908492) (lf 6375989319) (lf 6375989319)) (lf 1720444884563640414)) (node (node (lf 84022336846697872777953286) (lf 1080949679992307736) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 169328347856932) (lf 139646433067080) (lf 169328347856932) (lf 169328347856932)) (node (lf 69825364451415) (lf 7305649331493499338784) (lf 69825364451415) (lf 69825364451415)) (lf 3162407)) (node (node (lf 12819095707) (lf 864776895194464284) (lf 12819095707) (lf 12819095707)) (node (lf 12953559221) (lf 9371972930014716657754) (lf 12953559221) (lf 12953559221)) (node (lf 1108016365720617126) (lf 936859785516154954) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3391835))) (node (node (node (lf 319495) (lf 819749693805658123) (lf 319495) (lf 319495)) (node (lf 11879637129) (lf 9371765743541136310324) (lf 11879637129) (lf 11879637129)) (node (lf 98531217821735768226848774) (lf 7231979435594699227144) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1657386792661942320)) (node (node (lf 3288473609) (lf 119856096297036) (lf 3288473609) (lf 3288473609)) (node (lf 16040468655) (lf 1080963973643943990) (lf 16040468655) (lf 16040468655)) (node (lf 12396576851988690042896) (lf 828750302298767380) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 2105585)) (node (node (lf 1269787) (lf 119852807815192) (lf 1269787) (lf 1269787)) (node (lf 11437260579116744491030) (lf 125352379449416) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1826977) (lf 8781505950983259668512) (lf 1826977) (lf 1826977)) (lf 3178801)) (node (node (lf 12953329823) (lf 1080949679992700956) (lf 12953329823) (lf 12953329823)) (node (lf 12953575607) (lf 1144039658134372452) (lf 12953575607) (lf 12953575607)) (lf 1630363545429098570) (lf 3457387)))) (node (node (node (node (lf 548875) (lf 3506553) (lf 548875) (lf 548875)) (node (lf 15235113123) (lf 1053928082765594652) (lf 15235113123) (lf 15235113123)) (node (lf 175926222913568) (lf 828743704423596040) (lf 175926222913568) (lf 175926222913568)) (lf 16175177957)) (node (node (lf 1269899) (lf 1080962874132037643) (lf 1269899) (lf 1269899)) (node (lf 11745452195) (lf 1080962874132234292) (lf 11745452195) (lf 11745452195)) (node (lf 58829040083011) (lf 828743704692031500) (lf 58829040083011) (lf 58829040083011)) (lf 2023603)) (node (node (lf 10134659219) (lf 1026940568519524363) (lf 10134659219) (lf 10134659219)) (node (lf 132504104607919) (lf 1080969471201968192) (lf 132504104607919) (lf 132504104607919)) (node (lf 52232641470535) (lf 6493992586751244533782) (lf 52232641470535) (lf 52232641470535)) (lf 3195149)) (node (node (lf 10477894764999764770828) (lf 125352379449368) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 7010591510958326464662) (lf 1035953265466703948) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15772442819) (lf 7674737337554715590692) (lf 15772442819) (lf 15772442819)) (lf 3350935))) (node (node (node (lf 1597579) (lf 85770966892568) (lf 1597579) (lf 1597579)) (node (lf 15369347237) (lf 1080958476085690412) (lf 15369347237) (lf 15369347237)) (node (lf 9445602263833815416992) (lf 7305604282303086018568) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 110621361574202983892762670)) (node (node (lf 253969) (lf 100064618807350) (lf 253969) (lf 253969)) (node (lf 95119232770189) (lf 1026919679140855860) (lf 95119232770189) (lf 95119232770189)) (node (lf 5167996997) (lf 7674521151578461880332) (lf 5167996997) (lf 5167996997)) (lf 17114783975)) (node (node (lf 10537312403) (lf 1053968763756265483) (lf 10537312403) (lf 10537312403)) (node (lf 3691405347) (lf 9371972915721065496640) (lf 3691405347) (lf 3691405347)) (node (lf 122610245001371) (lf 7674728322658879438870) (lf 122610245001371) (lf 122610245001371)) (lf 3490073)) (node (node (lf 6375612447) (lf 8412526031313100505116) (lf 6375612447) (lf 6375612447)) (node (lf 12819259547) (lf 1080989262411497558) (lf 12819259547) (lf 12819259547)) (node (lf 61029808136231) (lf 882809992917844030) (lf 61029808136231) (lf 61029808136231)) (lf 3375433))) (node (node (node (lf 10000343173) (lf 981870490002604060) (lf 10000343173) (lf 10000343173)) (node (lf 11745419427) (lf 8855464070661142249516) (lf 11745419427) (lf 11745419427)) (node (lf 55530505183301) (lf 7305658325498614562824) (lf 55530505183301) (lf 55530505183301)) (lf 140203773452463)) (node (node (lf 1433735) (lf 125353654517832) (lf 1433735) (lf 1433735)) (node (lf 3288719399) (lf 1026920777310076982) (lf 3288719399) (lf 3288719399)) (node (lf 14027448519) (lf 909828289194442764) (lf 14027448519) (lf 14027448519)) (lf 141304358887615)) (node (node (lf 819742003734659206) (lf 98960878764056) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 101716973740181) (lf 131948912230472) (lf 101716973740181) (lf 101716973740181)) (node (lf 12913288357382577569822) (lf 7010555469509138186272) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3309863)) (node (node (lf 14966841503) (lf 864776898415689756) (lf 14966841503) (lf 14966841503)) (node (lf 12685058205) (lf 8855491117547673960538) (lf 12685058205) (lf 12685058205)) (node (lf 6913040457) (lf 7674737351848366751806) (lf 6913040457) (lf 6913040457)) (lf 3342687))) (node (node (node (lf 1368199) (lf 981879282806915083) (lf 1368199) (lf 1368199)) (node (lf 12416491657) (lf 8855301945472603127860) (lf 12416491657) (lf 12416491657)) (node (lf 1035941177349128326) (lf 7674728314962298044424) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 132507191877809)) (node (node (lf 5436219409) (lf 131948912148491) (lf 5436219409) (lf 5436219409)) (node (lf 12819226791) (lf 8855419040162426601526) (lf 12819226791) (lf 12819226791)) (node (lf 16174948559) (lf 8191075026037589147668) (lf 16174948559) (lf 16174948559)) (lf 3195139)) (node (node (lf 87421711769747) (lf 8053653528) (lf 87421711769747) (lf 87421711769747)) (node (lf 11437512784544503480342) (lf 126451891093576) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1712289) (lf 7674737335355692335136) (lf 1712289) (lf 1712289)) (lf 3309873)) (node (node (lf 12953329809) (lf 1080949679992782876) (lf 12953329809) (lf 12953329809)) (node (lf 106115691372719) (lf 1144040757646000230) (lf 106115691372719) (lf 106115691372719)) (lf 131407546245347) (lf 3285391)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3416479) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894341157) (lf 810742495758942252) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115691323553) (lf 8191020976244990836744) (lf 106115691323553) (lf 106115691323553)) (lf 1957999)) (node (node (lf 42334217805837) (lf 98965375615028) (lf 42334217805837) (lf 42334217805837)) (node (lf 1417261) (lf 1035926877187522612) (lf 1417261) (lf 1417261)) (node (lf 99740291233317385788735498) (lf 7453151215494289850380) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 135255098540210)) (node (node (lf 10403111059) (lf 119854821228555) (lf 10403111059) (lf 10403111059)) (node (lf 106114751766673) (lf 1026926274868248640) (lf 106114751766673) (lf 106114751766673)) (node (lf 65427317907479) (lf 6494019608349008805910) (lf 65427317907479) (lf 65427317907479)) (lf 3211535)) (node (node (lf 103914386186389) (lf 128650914381848) (lf 103914386186389) (lf 103914386186389)) (node (lf 9076653869361651826838) (lf 1144039658134208588) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6778560549) (lf 909828290939273254) (lf 6778560549) (lf 6778560549)) (lf 3473729))) (node (node (node (lf 7158066364012550996100) (lf 9060401176) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 99517413499013) (lf 981879282807177260) (lf 99517413499013) (lf 99517413499013)) (node (lf 97322144410151951708749891) (lf 7231844327605877866504) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 132507192090799)) (node (node (lf 647199) (lf 105562445021248) (lf 647199) (lf 647199)) (node (lf 103915728511117) (lf 9371981916323250487348) (lf 103915728511117) (lf 103915728511117)) (node (lf 1695823) (lf 8781343810401557757964) (lf 1695823) (lf 1695823)) (lf 25233924214)) (node (node (lf 12147990677) (lf 126451891093515) (lf 12147990677) (lf 12147990677)) (node (lf 12148170915) (lf 1144019866925072448) (lf 12148170915) (lf 12148170915)) (node (lf 122060489179290) (lf 7674755344256643710998) (lf 122060489179290) (lf 122060489179290)) (lf 3277083)) (node (node (lf 4228112407) (lf 810733702887145500) (lf 4228112407) (lf 4228112407)) (node (lf 104466222563482) (lf 1144040757645852758) (lf 104466222563482) (lf 104466222563482)) (node (lf 135805726941383) (lf 891820490707484740) (lf 135805726941383) (lf 135805726941383)) (lf 3391821))) (node (node (node (lf 11074117765) (lf 1035913685531148316) (lf 11074117765) (lf 11074117765)) (node (lf 15503581351) (lf 1080958476622889004) (lf 15503581351) (lf 15503581351)) (node (lf 125357547602052) (lf 7305676339897124077576) (lf 125357547602052) (lf 125357547602052)) (lf 9372026984762365821102)) (node (node (lf 1695919) (lf 131950455947336) (lf 1695919) (lf 1695919)) (node (lf 4228243499) (lf 1144014369366540342) (lf 4228243499) (lf 4228243499)) (node (lf 14966972619) (lf 7305793435686459179020) (lf 14966972619) (lf 14966972619)) (lf 140203773386943)) (node (node (lf 819742003734659206) (lf 1080962874132037656) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 846777897163571364) (lf 1035947767908483144) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 17114587355) (lf 855785095008075808) (lf 17114587355) (lf 17114587355)) (lf 3244331)) (node (node (lf 18143888220177) (lf 1026906483658915868) (lf 18143888220177) (lf 18143888220177)) (node (lf 35738356211743) (lf 1144034160576233562) (lf 35738356211743) (lf 35738356211743)) (node (lf 8121098341) (lf 8781650087062056714310) (lf 8121098341) (lf 8121098341)) (lf 3424613))) (node (node (node (lf 9739988966106397196292) (lf 94566053412875) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 96768164659336) (lf 981883680853655604) (lf 96768164659336) (lf 96768164659336)) (node (lf 44535120453701) (lf 8191246156226359771144) (lf 44535120453701) (lf 44535120453701)) (lf 1153054011731837104)) (node (node (lf 14026940557) (lf 8053686283) (lf 14026940557) (lf 14026940557)) (node (lf 35737416622125) (lf 1026920778652483638) (lf 35737416622125) (lf 35737416622125)) (node (lf 6107619411) (lf 6494019607249497178132) (lf 6107619411) (lf 6107619411)) (lf 3350935)) (node (node (lf 120407060603027) (lf 126450682920984) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015777091751) (lf 1144042956669141064) (lf 105015777091751) (lf 105015777091751)) (node (lf 1859683) (lf 828753601907441700) (lf 1859683) (lf 1859683)) (lf 3424565)) (node (node (lf 2885984291) (lf 8855419025868775440412) (lf 2885984291) (lf 2885984291)) (node (lf 12819292335) (lf 5460866824533992112136) (lf 12819292335) (lf 12819292335)) (lf 131407411962059) (lf 3482023)))) (node (node (node (node (lf 1335429) (lf 3441023) (lf 1335429) (lf 1335429)) (node (lf 10773348927598900822020) (lf 819749695282135084) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 106115288670369) (lf 6493929528659879837704) (lf 106115288670369) (lf 106115288670369)) (lf 69826438324327)) (node (node (lf 86321394720901) (lf 100064886849590) (lf 86321394720901) (lf 86321394720901)) (node (lf 26941055082509) (lf 8486484157588052852788) (lf 26941055082509) (lf 26941055082509)) (node (lf 129207314768067) (lf 5903633720499123699724) (lf 129207314768067) (lf 129207314768067)) (lf 8121147479)) (node (node (lf 14161240211) (lf 1053967664244621323) (lf 14161240211) (lf 14161240211)) (node (lf 16174817457) (lf 105561170034752) (lf 16174817457) (lf 16174817457)) (node (lf 12618104419007622332438) (lf 855785094336987158) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3326223)) (node (node (lf 846764701413228692) (lf 774704902915325980) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12953526455) (lf 1144042956669141068) (lf 12953526455) (lf 12953526455)) (node (lf 129757741858980) (lf 891813892698193962) (lf 129757741858980) (lf 129757741858980)) (lf 3178821))) (node (node (node (lf 2483101701) (lf 131950455947288) (lf 2483101701) (lf 2483101701)) (node (lf 8412526040113556504708) (lf 1080958476085723180) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15235326147) (lf 6272631650169745866760) (lf 15235326147) (lf 15235326147)) (lf 140203907735759)) (node (node (lf 1187975) (lf 105561169854475) (lf 1187975) (lf 1187975)) (node (lf 6936768500368374268044) (lf 1080962874669400116) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449747535) (lf 8781388846397831544844) (lf 7449747535) (lf 7449747535)) (lf 17181802684)) (node (node (lf 30238650343447) (lf 131949449314315) (lf 30238650343447) (lf 30238650343447)) (node (lf 12282388627) (lf 126450682921032) (lf 12282388627) (lf 12282388627)) (node (lf 745501) (lf 891813891624452122) (lf 745501) (lf 745501)) (lf 3211553)) (node (node (lf 10805829783) (lf 8412535038512355262492) (lf 10805829783) (lf 10805829783)) (node (lf 1581245) (lf 139646433427542) (lf 1581245) (lf 1581245)) (node (lf 1108016365720846534) (lf 1071964475802632260) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3359063))) (node (node (node (lf 13221798021) (lf 85770967646236) (lf 13221798021) (lf 13221798021)) (node (lf 11879637157) (lf 819754093999734836) (lf 11879637157) (lf 11879637157)) (node (lf 56630687883331) (lf 891813890416492552) (lf 56630687883331) (lf 56630687883331)) (lf 7584211025)) (node (node (lf 2214731789) (lf 9329115208) (lf 2214731789) (lf 2214731789)) (node (lf 7449600047) (lf 1080963973643862070) (lf 7449600047) (lf 7449600047)) (node (lf 16040845519) (lf 7453160227091591118868) (lf 16040845519) (lf 16040845519)) (lf 1153061708313116862)) (node (node (lf 18143619751945) (lf 100063611633688) (lf 18143619751945) (lf 18143619751945)) (node (lf 846777897163456660) (lf 1144034160575987784) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 140202699612319) (lf 999900283084193824) (lf 140202699612319) (lf 140202699612319)) (lf 3391789)) (node (node (lf 10625612834976808796176) (lf 85769960620060) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 69823216672815) (lf 8855491123045232099428) (lf 69823216672815) (lf 69823216672815)) (lf 1621357445350457416) (lf 3342697))) (node (node (node (lf 9731907717) (lf 864790088797028363) (lf 9731907717) (lf 9731907717)) (node (lf 1400875) (lf 1080962874132201524) (lf 1400875) (lf 1400875)) (node (lf 44535120453641) (lf 8781587002582412951560) (lf 44535120453641) (lf 44535120453641)) (lf 1153054011597390000)) (node (node (lf 11879587985) (lf 125353386082390) (lf 11879587985) (lf 11879587985)) (node (lf 62126769446929) (lf 1053942376416755766) (lf 62126769446929) (lf 62126769446929)) (node (lf 1728659) (lf 8191246162823429537812) (lf 1728659) (lf 1728659)) (lf 3547567)) (node (node (lf 14698111123) (lf 125351037157400) (lf 14698111123) (lf 14698111123)) (node (lf 135802102669479) (lf 125351037157452) (lf 135802102669479) (lf 135802102669479)) (node (lf 7181459523) (lf 882806693040783396) (lf 7181459523) (lf 7181459523)) (lf 3359031)) (node (node (lf 3422904355) (lf 8634103132980131954716) (lf 3422904355) (lf 3422904355)) (node (lf 17114325151) (lf 6272523563778688778248) (lf 17114325151) (lf 17114325151)) (lf 1071986469458690250) (lf 3506547))))) (node (node (node (node (node (lf 548869) (lf 3424633) (lf 548869) (lf 548869)) (node (lf 11476983971) (lf 1035913684256079900) (lf 11476983971) (lf 11476983971)) (node (lf 35738356162593) (lf 7674476113383164837896) (lf 35738356162593) (lf 35738356162593)) (lf 16175177963)) (node (node (lf 352267) (lf 981883684142137396) (lf 352267) (lf 352267)) (node (lf 11611234467) (lf 1026919677798481972) (lf 11611234467) (lf 11611234467)) (node (lf 5436416009) (lf 6124985642184786214924) (lf 5436416009) (lf 5436416009)) (lf 1666396739890462770)) (node (node (lf 1543675923) (lf 9060679766) (lf 1543675923) (lf 1543675923)) (node (lf 132503030849709) (lf 105558888218688) (lf 132503030849709) (lf 132503030849709)) (node (lf 14161584277) (lf 7674566193072293806102) (lf 14161584277) (lf 14161584277)) (lf 3260681)) (node (node (lf 15944730714125) (lf 119854821228568) (lf 15944730714125) (lf 15944730714125)) (node (lf 135802505322663) (lf 1035947767908483148) (lf 135802505322663) (lf 135802505322663)) (node (lf 15772475619) (lf 1071957877390688292) (lf 15772475619) (lf 15772475619)) (lf 3244351))) (node (node (node (lf 1597575) (lf 100064618266635) (lf 1597575) (lf 1597575)) (node (lf 125906229436579) (lf 981879282807144492) (lf 125906229436579) (lf 125906229436579)) (node (lf 9445602264933595545760) (lf 8191029983444245594120) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 110620845065368920025317422)) (node (node (lf 774698310208405636) (lf 1026920777309929483) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1351106279510409228) (lf 8486529193584326639668) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 8634058124478159274122) (lf 7231799293808627335180) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 7986798679)) (node (node (lf 29139004497941) (lf 125352379449355) (lf 29139004497941) (lf 29139004497941)) (node (lf 3691421747) (lf 8486529200181396406336) (lf 3691421747) (lf 3691421747)) (node (lf 52232909840411) (lf 999900282413105174) (lf 52232909840411) (lf 52232909840411)) (lf 3293463)) (node (node (lf 2214846491) (lf 810733699665920028) (lf 2214846491) (lf 2214846491)) (node (lf 12685041835) (lf 1080983764853276758) (lf 12685041835) (lf 12685041835)) (node (lf 7449927751) (lf 7305766433879904206896) (lf 7449927751) (lf 7449927751)) (lf 3260743))) (node (node (node (lf 4630683653) (lf 819740903416971292) (lf 4630683653) (lf 4630683653)) (node (lf 10847144912192639614982) (lf 8412697176895033917484) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15235375299) (lf 7674584199774221926408) (lf 15235375299) (lf 15235375299)) (lf 140203773485263)) (node (node (lf 1433739) (lf 119856096297032) (lf 1433739) (lf 1433739)) (node (lf 8707709976289488437388) (lf 100060658991158) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449731143) (lf 855785093665898508) (lf 7449731143) (lf 7449731143)) (lf 1720444884563640382)) (node (node (lf 84023517438318590189256710) (lf 85769960259608) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 169328347856916) (lf 119852807929928) (lf 169328347856916) (lf 169328347856916)) (node (lf 69825364451407) (lf 828753601639006240) (lf 69825364451407) (lf 69825364451407)) (lf 3211559)) (node (node (lf 14966579355) (lf 864776895462899740) (lf 14966579355) (lf 14966579355)) (node (lf 12953559213) (lf 8855473103149164445786) (lf 12953559213) (lf 12953559213)) (node (lf 9076870067985174806694) (lf 1071967774337515594) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3539291))) (node (node (node (lf 581639) (lf 864785690750451723) (lf 581639) (lf 581639)) (node (lf 12416508041) (lf 864790089333997620) (lf 12416508041) (lf 12416508041)) (node (lf 98531217821735768159698950) (lf 7305766411889671651336) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 132507192107217)) (node (node (lf 5435957257) (lf 125351037075467) (lf 5435957257) (lf 5435957257)) (node (lf 11745452199) (lf 100063611895862) (lf 11745452199) (lf 11745452199)) (node (lf 101553901283135817486237712) (lf 7231844334202947633172) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 17248952513)) (node (node (lf 10404098780955983101962) (lf 125351037042712) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 11437512784544503578662) (lf 1144039658134208584) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14966988961) (lf 7305793446681575456800) (lf 14966988961) (lf 14966988961)) (lf 3211569)) (node (node (lf 106113677893777) (lf 85769960652828) (lf 106113677893777) (lf 106113677893777)) (node (lf 12953575599) (lf 1053968764695822438) (lf 12953575599) (lf 12953575599)) (lf 1630363545429098538) (lf 3539307)))) (node (node (node (node (lf 286739) (lf 3539321) (lf 286739) (lf 286739)) (node (lf 8338730055520019054755) (lf 1080949680529866780) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115691421881) (lf 7231790284410349322248) (lf 106115691421881) (lf 106115691421881)) (lf 16175177901)) (node (node (lf 1400971) (lf 1080962875944468532) (lf 1400971) (lf 1400971)) (node (lf 15772016811) (lf 98964100186164) (lf 15772016811) (lf 15772016811)) (node (lf 58829979623499) (lf 7010429357724455305228) (lf 58829979623499) (lf 58829979623499)) (lf 1859795)) (node (node (lf 10403094675) (lf 1035947767908483083) (lf 10403094675) (lf 10403094675)) (node (lf 12953460909) (lf 105561169920064) (lf 12953460909) (lf 12953460909)) (node (lf 47834326425623) (lf 828752501456273430) (lf 47834326425623) (lf 47834326425623)) (lf 3244301)) (node (node (lf 88521223397525) (lf 1144039658134208536) (lf 88521223397525) (lf 88521223397525)) (node (lf 9076653869361651925158) (lf 1053967664244621388) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15772442787) (lf 8781442903887011250214) (lf 15772442787) (lf 15772442787)) (lf 3375425))) (node (node (node (lf 1335443) (lf 94567060045848) (lf 1335443) (lf 1335443)) (node (lf 12148056197) (lf 94566053642284) (lf 12148056197) (lf 12148056197)) (node (lf 1597507) (lf 7674539163777948139528) (lf 1597507) (lf 1597507)) (lf 132507192090855)) (node (node (lf 385041) (lf 100063611633675) (lf 385041) (lf 385041)) (node (lf 130303739125925) (lf 9371972909123995729972) (lf 130303739125925) (lf 130303739125925)) (node (lf 42336231399437) (lf 6272586616372495335436) (lf 42336231399437) (lf 42336231399437)) (lf 17114783927)) (node (node (lf 12147925139) (lf 1080990363466727526) (lf 12147925139) (lf 12147925139)) (node (lf 3691405331) (lf 1035933475465379904) (lf 3691405331) (lf 3691405331)) (node (lf 120410684874907) (lf 7453376400973216923670) (lf 120410684874907) (lf 120410684874907)) (lf 3162395)) (node (node (lf 2080595991) (lf 8486313007608072929308) (lf 2080595991) (lf 2080595991)) (node (lf 12819194011) (lf 125352379449430) (lf 12819194011) (lf 12819194011)) (node (lf 131407143526599) (lf 891817192172601406) (lf 131407143526599) (lf 131407143526599)) (lf 3457353))) (node (node (node (lf 11074084997) (lf 1026906483658555403) (lf 11074084997) (lf 11074084997)) (node (lf 12282290339) (lf 1026915281094344748) (lf 12282290339) (lf 12282290339)) (node (lf 97926681079912863791333380) (lf 7674593206973476683784) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 9372026984762366017742)) (node (node (lf 1695879) (lf 126452897726536) (lf 1695879) (lf 1695879)) (node (lf 4228259887) (lf 1035927976699035702) (lf 4228259887) (lf 4228259887)) (node (lf 14966989007) (lf 936849886958714892) (lf 14966989007) (lf 14966989007)) (lf 140204310388959)) (node (node (lf 86871553228934) (lf 98961147199512) (lf 86871553228934) (lf 86871553228934)) (node (lf 99517816152213) (lf 8053768264) (lf 99517816152213) (lf 99517816152213)) (node (lf 12913288357382309134366) (lf 7305703374689027883040) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3326247)) (node (node (lf 8191210140627843104918) (lf 85767007830044) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12684992669) (lf 1053962167626055770) (lf 12684992669) (lf 12684992669)) (node (lf 8121098343) (lf 7674737355146901635140) (lf 8121098343) (lf 8121098343)) (lf 3514795))) (node (node (node (lf 1630343) (lf 1026915279751708683) (lf 1630343) (lf 1630343)) (node (lf 12416589961) (lf 864790092555223092) (lf 12416589961) (lf 12416589961)) (node (lf 126457193447558) (lf 8191237149027105013768) (lf 126457193447558) (lf 126457193447558)) (lf 132507057660081)) (node (node (lf 9731940489) (lf 131950724382796) (lf 9731940489) (lf 9731940489)) (node (lf 16040452263) (lf 981884782378696758) (lf 16040452263) (lf 16040452263)) (node (lf 16174948497) (lf 6272631656766815633428) (lf 16174948497) (lf 16174948497)) (lf 3227907)) (node (node (lf 10671595675) (lf 139646433034264) (lf 10671595675) (lf 10671595675)) (node (lf 105015777091763) (lf 1144040757645852744) (lf 105015777091763) (lf 105015777091763)) (node (lf 2105505) (lf 8191246169420499304480) (lf 2105505) (lf 2105505)) (lf 3326257)) (node (node (lf 864779649745649808) (lf 85769960734748) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 106115691372703) (lf 1080992561483350122) (lf 106115691372703) (lf 106115691372703)) (lf 131407546245323) (lf 3309935)))) (node (node (node (node (lf 1106053) (lf 3359103) (lf 1106053) (lf 1106053)) (node (lf 55528357404677) (lf 810742496027377708) (lf 55528357404677) (lf 55528357404677)) (node (lf 106115557171377) (lf 5903633718300100444168) (lf 106115557171377) (lf 106115557171377)) (lf 62129856929895)) (node (node (lf 80999653353768227677749252) (lf 1144013269854748683) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055131685) (lf 98964100268084) (lf 26941055131685) (lf 26941055131685)) (node (lf 120410416439491) (lf 7674512144379207122956) (lf 120410416439491) (lf 120410416439491)) (lf 2023543)) (node (node (lf 12013723795) (lf 119856096542810) (lf 12013723795) (lf 12013723795)) (node (lf 132504104607917) (lf 1080969471202000960) (lf 132504104607917) (lf 132504104607917)) (node (lf 65426780905495) (lf 7231889371298733047830) (lf 65426780905495) (lf 65426780905495)) (lf 3244303)) (node (node (lf 103914654638229) (lf 131949449314328) (lf 103914654638229) (lf 103914654638229)) (node (lf 9076653868811560468630) (lf 1080990361923141708) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1603336999258325028) (lf 1071957877524906022) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3522881))) (node (node (node (lf 1089541) (lf 119855827861528) (lf 1089541) (lf 1089541)) (node (lf 125906229502117) (lf 1026915279751970860) (lf 125906229502117) (lf 125906229502117)) (node (lf 13356277955) (lf 7305631303900850290696) (lf 13356277955) (lf 13356277955)) (lf 140203907735783)) (node (node (lf 647215) (lf 981890277923356683) (lf 647215) (lf 647215)) (node (lf 130304007577741) (lf 8855491096656953032756) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465227) (lf 7231844329804901122060) (lf 5436465227) (lf 5436465227)) (lf 2105581)) (node (node (lf 12147925125) (lf 1144040757645852683) (lf 12147925125) (lf 12147925125)) (node (lf 12148170899) (lf 5771984968) (lf 12148170899) (lf 12148170899)) (node (lf 120410617757850) (lf 8781587010278994346006) (lf 120410617757850) (lf 120410617757850)) (lf 3326235)) (node (node (lf 6375596055) (lf 819740898920677404) (lf 6375596055) (lf 6375596055)) (node (lf 104466222497946) (lf 128650914381910) (lf 104466222497946) (lf 104466222497946)) (node (lf 135805726941351) (lf 909834889216999492) (lf 135805726941351) (lf 135805726941351)) (lf 3178833))) (node (node (node (lf 13221601413) (lf 1080949679992307719) (lf 13221601413) (lf 13221601413)) (node (lf 15503646887) (lf 1144008871808794668) (lf 15503646887) (lf 15503646887)) (node (lf 1630279) (lf 7305703361494888349704) (lf 1630279) (lf 1630279)) (lf 9372026984762097385646)) (node (node (lf 7600842271574581133446) (lf 131948912115723) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449468971) (lf 981884780365316150) (lf 7449468971) (lf 7449468971)) (node (lf 16040714443) (lf 7674737324360576057356) (lf 16040714443) (lf 16040714443)) (lf 1153061708850118878)) (node (node (lf 18143619768341) (lf 98964099989528) (lf 18143619768341) (lf 18143619768341)) (node (lf 846777897163571348) (lf 1053962166686400584) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 14967070879) (lf 882806692772347936) (lf 14967070879) (lf 14967070879)) (lf 3260715)) (node (node (lf 35736342732825) (lf 1035913683047874588) (lf 35736342732825) (lf 35736342732825)) (node (lf 69823350956087) (lf 8855473108646722584676) (lf 69823350956087) (lf 69823350956087)) (lf 7584129097) (lf 3457381))) (node (node (node (lf 79791760533807327459983364) (lf 94567329103916) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 101166211170440) (lf 1026919677798449204) (lf 101166211170440) (lf 101166211170440)) (node (lf 4899528773) (lf 8781541966586139164680) (lf 4899528773) (lf 4899528773)) (lf 1085498367919390896)) (node (node (lf 10805715081) (lf 9329115212) (lf 10805715081) (lf 10805715081)) (node (lf 35737416605713) (lf 9371972910223507357750) (lf 35737416605713) (lf 35737416605713)) (node (lf 5839151171) (lf 891813891221798932) (lf 5839151171) (lf 5839151171)) (lf 3449251)) (node (node (lf 14698127515) (lf 128649974611992) (lf 14698127515) (lf 14698127515)) (node (lf 105015777091735) (lf 131949449314376) (lf 105015777091735) (lf 105015777091735)) (node (lf 6913040483) (lf 828755800930730020) (lf 6913040483) (lf 6913040483)) (lf 3473717)) (node (node (lf 2886000675) (lf 981870488727535644) (lf 2886000675) (lf 2886000675)) (node (lf 12819292319) (lf 5534653800828964536328) (lf 12819292319) (lf 12819292319)) (lf 131407411962027) (lf 3359091)))) (node (node (node (node (lf 1597573) (lf 3473791) (lf 1597573) (lf 1597573)) (node (lf 11611185315) (lf 819749698234925100) (lf 11611185315) (lf 11611185315)) (node (lf 141300197695665) (lf 828744803935240200) (lf 141300197695665) (lf 141300197695665)) (lf 69826438324303)) (node (node (lf 95118293082253) (lf 100064618446902) (lf 95118293082253) (lf 95118293082253)) (node (lf 11068262641749675245580) (lf 8634058110177997701172) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 981897982089117834) (lf 6051207673089068548108) (lf 981897982089117834) (lf 981897982089117834)) (lf 8121147447)) (node (node (lf 7748434236364146507923) (lf 1080989262411497479) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16174686353) (lf 8412697187890150195264) (lf 16174686353) (lf 16174686353)) (node (lf 1794139) (lf 882806692101259286) (lf 1794139) (lf 1794139)) (lf 3195157)) (node (node (lf 846764701413228684) (lf 8043555121041219354652) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12953526453) (lf 131949449314380) (lf 12953526453) (lf 12953526453)) (node (lf 125909249589412) (lf 7674737340853250474026) (lf 125909249589412) (lf 125909249589412)) (lf 3195205))) (node (node (node (lf 4630585349) (lf 9060679704) (lf 4630585349) (lf 4630585349)) (node (lf 1368103) (lf 94566053675052) (lf 1368103) (lf 1368103)) (node (lf 13624729795) (lf 6493992579054663139336) (lf 13624729795) (lf 13624729795)) (lf 140203907735727)) (node (node (lf 1302673) (lf 9060319304) (lf 1302673) (lf 1302673)) (node (lf 8707709976289488486564) (lf 9372026952319524274228) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5302214727) (lf 828753600296828940) (lf 5302214727) (lf 5302214727)) (lf 2089087)) (node (node (lf 47830836387863) (lf 139646433427467) (lf 47830836387863) (lf 47830836387863)) (node (lf 1466531) (lf 128649974612040) (lf 1466531) (lf 1466531)) (node (lf 630813) (lf 7674737332057157451802) (lf 630813) (lf 630813)) (lf 3244321)) (node (node (lf 12819112095) (lf 8486322014807327686684) (lf 12819112095) (lf 12819112095)) (node (lf 1548469) (lf 8486529214475047567450) (lf 1548469) (lf 1548469)) (node (lf 1108016365720846502) (lf 936857586492899398) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3408215))) (node (node (node (lf 1105927) (lf 85769960259595) (lf 1105927) (lf 1105927)) (node (lf 12416508069) (lf 8412535051706494795828) (lf 12416508069) (lf 12416508069)) (node (lf 56630687948871) (lf 936849886690279432) (lf 56630687948871) (lf 56630687948871)) (lf 7584210993)) (node (node (lf 3288473613) (lf 139647037456456) (lf 3288473613) (lf 3288473613)) (node (lf 11879702699) (lf 100063611813942) (lf 11879702699) (lf 11879702699)) (node (lf 8781650092566125297862) (lf 7674521155976508391444) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 17249067249)) (node (node (lf 1261025489527685140) (lf 1026926274868150296) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1499191) (lf 1035953265466703944) (lf 1499191) (lf 1499191)) (node (lf 1144036915530023070) (lf 1071957877122252832) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3440941)) (node (node (lf 10625612834976808763408) (lf 1144000075715379228) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 11732417495893667069982) (lf 1053967665184194660) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 1621361844068073544) (lf 3359083))) (node (node (node (lf 79174032212100) (lf 98965106786356) (lf 79174032212100) (lf 79174032212100)) (node (lf 10994466657705893576714) (lf 98964100153396) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 4899528713) (lf 5534689831825006821388) (lf 4899528713) (lf 4899528713)) (lf 974899)) (node (node (lf 14027071633) (lf 125351037157387) (lf 14027071633) (lf 14027071633)) (node (lf 11215908654132681342992) (lf 1080963974181027894) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698569923) (lf 8781559987581718446100) (lf 14698569923) (lf 14698569923)) (lf 3383707)) (node (node (lf 8043492070650799079562) (lf 8053768216) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 135802102669463) (lf 131948912230476) (lf 135802102669463) (lf 135802102669463)) (node (lf 15504023779) (lf 891813892295540772) (lf 15504023779) (lf 15504023779)) (lf 3408183)) (node (node (lf 11208532131) (lf 8855464061865049227292) (lf 11208532131) (lf 11208532131)) (node (lf 140200551833775) (lf 6493884492663606050824) (lf 140200551833775) (lf 140200551833775)) (lf 1071986469458690218) (lf 3539315))))))
set_option maxRecDepth 524288 in
private def p31714 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x127e048849e8157022c0554de780da379a250c0910941129604884a484b701b412d4293811e0a4a0a9c06b02a5055603581548147022c05140a9811602a20a8c06b02a1053e035814e9bbf02346ef417f811a05fa237c06f08dd11c603784709c0b10fc7024f0d80a237fa6ecc06d1bb11c7e37086bc82531c0c409871f02513c2e2c1844882130214084818302cd3c262c680349e0f0a94782c7770ec31fd43b04f0380a60292748c0e51d21053603581bd02993c0616780e9080e0bfa73ac11707751d4e73a87529dff012c07780a488e701bc2394efd8e461e1a360c6c10d693bee1e083b69df318c43c5c6df0db910ae3e5878a884710ac35c84229a4736541b18d228f671e343d9472f90221cba77bc1bd01ad3a6674c82829bdf01446f7471985d61962122c065048902e638c80b89deb012c0778e669de7040426680d69de30404777c4cf01ad3bb618480d69dd70c2c06b4ee981ea068a773c7a10e013b9639887a29dc7196c2784ec588663b12736ce6d0171392e1698e4a9dc30404737c08f05be035a389c06101721c4c408870100f2001472643198632035a3d2c0b91cde051a38bc0b90e261c5c40888010e021e9403b800708c13b7e2b0867c9db702e438987171022200438087a51db61182253c091094d3b7603682e101ad3b5e0d880851dad3b6e00380789db30d8c3a64ed782160d8c74b47558e0a1d5276ac0e5097e3b0a768c4b700c210cc7684ed380c23b4623e84629d9f039426285ab1d853b363db84e68e3b1c7405c4ecb8d860f8a764c0b90e26204438080789d8f01840ad81469d8b178c24a4ec388fe1bc603086f09d831c4c05c4ebf863a10a2726ce4d04893af609a850a8ff320543fc86869d7701641a981389d6f018475b4eb98e0a1da203dc06100f53ade01e80749d6b056c07182cd0e993ace03087f29d63018401f848500ed396620383028e9b018473c87cb0e9a090c00780051cb139e603087090e4e39e2736ce6d04911e263f687889cbb005405c8e5d0dd91d663e587589d5f01ac0e5814e9d5b043474d47ab8f1a1eaa38ac7150171397e05c8e5f02cd37ee05c84eb1bf61c4a755c2e50ce53a3e754840c8e1f1c14387427f810e09fa388c7590f961c42159c08b01e60acc7474ea9900e1e4a379c6f30f751f1640a87c49d4f18542df48079012201a38dc71b017120863e187cf10413a960ab83469c8339041a24ea383d610a2750c77b0f32203c6ee4e9f868a1dec3cc880f0d69205e40c88171c893a7626880d69cd303bc7344e9b80d607241bb814c9d3302e472e87528ea320443a8474990021d22382c8010e093a460328e909d2f018c05c8e6f02913a563a98e7506013a4e0268dfe9d2300ec03a470d90261c32724ce490601029e04580a68dff1bfc40b86c89d1f01540514e7d810e01940fb8e7d05023a363a38e8b90261d4a736ce6d0e913a260f5842c9d0f022c02a80a781ea029a742c0651cf9128e04884a29cd3022c02580a28e8b012c02681a08deb024426584a28de702e437a871c8dd71d143a686eb0de61c043d48e689d071c5c05c46f181721c4c38b86eb0de21c043d28e699cd201e2740c8010f4939fe3a687cb0f5139f60fb82449cf710cc28984669cf301d400181449cef025c17f870d1ceb204c3b34e73812239c626580d69cd739ac05c472390021c8a737c7231cdb200438b4e6b8e3238240a2476d8de61db2734c00708c5399e04580a68e4320443904e6580c600f4071815b0fe701d405c87f30e011cd63f68734814b022c0524e559caa1d12731c1af0289398640887448e63204c39847a190221e8272fc7311cbb204c38a4e5b8e76076a392c7250fda1d2a72cc14500ea395e3908e5590221c02701c0911c05394e379874c9ca307ac2b94e4f90361f8640a87e09c9b1d3405c86f30e35392e0fb82429c9302e43b287f390221c4a37cc6f90fe5391e1188e148f071b7c31b86d88dfb1bf43c14e3f9c7e205a722c6990d91390e35a83471c8320143b9c8150ee51bde40386f70f26102271fc6ff10061ad271ec2f3081138ee353845b0a3138e619883569c6f1a6435a4e358d4a1b22719c78f0efb20643be47758eea102c37b87929c63205c40c87709c5f0c9c1a34e2d82820da23fdc7fb0d0d38ae2ac8e228e5b05040af46fb8df61cb2714c6f70f020da23dec8190f79389e1da83b7067e0a4a712c8090ee9388e190830d01ad388610682eb0525387e0a0851a9c3b0b9c1494e1b8d4a0f5c1b34e19876a0ee4047820105d20a4a088c34f022204e26fbc43f1bed385e04884d3087e129a70ac39f078a0d52709ce131c2a17242ea8b989c2b2e7c2e58b969c272e4c5c885cf17193846180874510221d92707c3c1077138361e386bc88d701bc2354e0b8f4e38263f687249c0f0efc1998354840b032406780348407080c10286949c0b01bc269846a9c0713542534e0189ba035a6ffc0f700ff01a403f4dfd81fa0c8a6fdc8110f6d37e617286569bef0244269849e8ae315c435e4df58dd21af26f9c4cd08db01bc21b846c9be301a4266846c9bdf01a407d807e9bdb133423542278476089c01a4deb879e1af26f4c3c90d791f4e40a87d29bcf16e46ec4de58d8e200c6f1c819102d378634e86b49bbf04740bf4ddd8d3e1ad26edc4fb09fa00d26ecc20705ce096a6ebc2f90541) (ReplayFast.packedGroup 6 0x3fe60fb827e9fef017401a4ff58dc21b5a7f9c5891fe31ac434a4fef8186030436a86548ea70b2c17f875304fd0a0616581f5052e0a027f6c4c70b4e118a7f5c1c3022a0552445c4d311153fa62f38fe787a209f41d94fe5875a3d0a7d5c2b701e6399a49bc6bb033a1594299493587ca0ce41d945478a8e187c3624931861e10b248dc22906a9243e30c86c692070ba420148e98aa61282259c4b31269234630386bc911710fc23948538c1a19f23e2c77b068912ce7d589370966201471b44b389661b943f0891b1f6a214a3dac333077112ce498888b11d21f143da80890106240c285844b0966138c46849039f5624dc042808909e613e448789030a5315142944fe389f2142a7f0c6e7063a19d27efc3c504620d727eec6e50d793f6e19383d706d13f461e283569f5b1f7c3ad488b90a63eb448784f902423eac49b8699078605dc29985411206378440288030ee6378c4458fd10d913f661458e0e9faf18642f44fd58b0217f27e9c1eb084d222e192833311153f461e883b49f9f1b9c18e842c9f9b201435a4fc99f920d1a445c34711153f2e2c2858300693f2633f86b49f8f13e42984fc58d1614c218cc089010e17a2183c30706313f0e1e086bc9f833ecc2b94fbf8dba3ef631f863d01ae3ecc27785729f7718fc06b4fb98d3a1ad4754cea908153ede3338fb587861af27d9c1e903c6035a429c8530a7e23a27d8c13506b53ebe17c82a29f5b14ec4744fab91d214ec29f890f10a63ea62aa8fa789f23e960bb85329f471d8c1524fa1851617fa7cfc28b07653e7610082929f3702240438f929f330c3c2124f978da60ed27cac8070d6924b626784ef01ad246e04480870c1a181c48d892d1f2715e42f54f9180ca1ea47408e531d06002c1224f8f8112130c3e74f8d886e11aa7c5c0f51f13015c0524f87886611fc7c2c4631dcf3b9c03c4cc585a20b746624f83838203fc7774f8180c6144c3fd8e0b02910f7e167840707bd3dfe01f80e5090a01e27bec5870bf93dee16784070e3610ac1ef4f79807e11e42318f779dce01da7bac4d10ca5053608a814c9ee702342ac855501ae008c0bf452b8a56377a7b8c65d0b4e189a7b7c1b506c605127b6c4371e5d3cce3048f329d2b0a5c0fa8e949ed703542784f6980ae399a1b9c15106e637b2784c58f1e1116be2d785b50d293d9e27c85369ecb19a41914f63861e399a7b0c2e306453d7e0df81ee86e70dcc1bf84438886110434a4e5f810e0b5472f4e99810e0b5474c4f5d9caa09127adc363020e392c39281449a47348c6d844218842106c35e4f598c7a1b5a7abc1f31d6e3d5672a82429ea70cc41aa4f5189b211ca7a7c4371bd91c3e0298e668133105c35e40398072120c25880770e1e0262719ce3308113d3600b80a49cb71c8472d4f4b8b02166a7a4c6070c6218027a1c40307863d0a77bc06b1ded19c6338866f0d793d1e2bb85969e8b147c0b541678216059a7a1c33907713d061f480d69e7f0b8c0e68ef09c0307347004f3d8cae19542c386029e7718cc06b4f39806211aa791c4dd1e453cde16685a90cbe189a700c2f11c013cd626c84709e6716043014f318b0e170a797c4d908d53c8e36a8f229e5b0d143b9879108110aee29b855e85730aec15c86bc9e5700cc22a4f29800e1182708c2cd0b52197c70882449e4f144c0a44f258f9e396a766c7cf1d993c8e17886569e4300bc11e4f1f8862397278ec6d50abd3c6e101823c9e331c1403c4f179d2200ec0944f158dde1dc2789c1c91e2304340aa4f0f85e20b0626d80d6857b0b0435d82bc9d2b0b2c74a82809de71b5417884029daf03c47334ed5805e045c1ab823c9da71c847314ecf8e0a01d2763c43708a93b1602980aa9d831d5403a4eb5807604a403a4e7f8c160b0a73ec797081510ee21e843b0d2939ee02a82bb1ccd39de03a8e571cc51b3617886cd080539b63be87709c9b0b3406f8041053a39321cac15b1cc50e361c6868d072939961248e7f08c539661af81f71c961d1c74582829c9b020c73b481980ca393240ac0651cd9204e0448ed490230b3476746eb80ce1baa404c1a91cc920061678e588fff022476247fd85b23b5a3fdc4c11cf51fde0378ef28feb06a476347f183523ad23f7c4b91da51fb61698e7c80f3018403c407580c201d203bc06100ed059e042816684870194121409b8106026a140c087050105a6042816882d702140b5446380ce118a04bc083012d1186033846088cf019c233446580ce1192123c065048d092e032824a84930194124414980c605220a3c063028d0516031814489270224249409981060262141c0870505125604484948fd320243fd47c190121f023c0c8090f011f5640487d48f6b20543da475d902a1d7239cc8150e71005640080148f9f2044760479990221fa23cbc7990f2d1dee3cc877a8ec71e643b144358f9e10d23e1c7cf0f851f963fa87e48f5f1fd43d747d78fea1f5a377c8190ddd1f7e40c87de8f1b1e343f847dd8f1a1f723e6c78d0f991eee3c687ba8f971f2c3f747db8f961f6a3e4c7ed0f911d063f687408ddb204c376479f90261e7a3a1c8130e851a1e3ff86868f371ff434346ef8fee1a1a21ac79b0869005637780148ddb1bb400a4e4b80ca392a731c10b00c6398a084c1a7021138860478e209c3b023c70e411180b204426f6c06f1bd9)) (q (ReplayFast.packedGroup 6 0x26a609c47f105e01bc6098cd9890e373a609c06f105e11fc0358d290ada359c0ad883f1073174c2ed85d9107620f441c8c0b8c1a15fc2cd4c0986be2052417cc1519b220bc23f8069004e005c284845500da01ac6048c0b21ca144c60985ab222615ac48086bd19cb429c2bf83bd0d62167411883a08de70efc1ad441f80d601a40d681b7182d026620f809889d31bcc274482f80de20bc2848cfa99b70644052482f8a1201bc03491130ad61af42b680bd00d6005c6088cdb19d2056c8168c9310660f0c4168095078220ba66cccf9182a01bc035850919ee3364289911d0ada339288ec06b19b201a4606815b106933e603780690a12303467b847d19f1446e07282cd0f9e1e94380800300e944662899117920a176c483511583ee2062742c2d31d09444e06780bd21e213c2888c0bd019e13c2884c1b51db1441e05e8017205a029c6e8c60f0d79305660a806f00d23744883856118ea11dc2848c6ea20f30546e89109220d443e35e90ed8046005c876510d98f212bc603510b82ee0ce41da510980d211ec23b850918d9441e6e88c1500de01a463984810a1231a2859c6af216537462428c151ba21584284806f090e11fc6e74dd180de11fc2848dd0a20b11dc62d4cfd900a1dcc7174c15982a01bc67e8cfb99f601bc0348487182133f60378c150ac233f260ac47f00d23054034856121ca304a881c47718d944062bf859ca1ff0b6476c50fd8dce41ea2e2c773069517062e286890b81355e68f815b1aad43ee23c8db89e9b00342334d39817a3d32658ccb11a72061c65c4cb18312060c65850f98e42051287bc06f00d634140ac8ce8a1eb1a6436250f383e6427a878c027002e183422a50bb8d5a42ea877c3eb0db143b61a883c3027143ae067802721d540ae0d7902aa1d7181c25050e9a1be3172873c06f00d211ec62e50e580de01a423d8c109f0b004c0028f84a1c701bc035806908f6308a870c60d0b354356035806921a9437e23e84831b69437630886bc84833adc38082410f9d3cb61938f2c9ef310c47bc50db9d720c0286cc3d1072d435686990d5181a01ac03490d782ae307a86ac06b21a601a461950d3a1a6056c0ae8cd8a1a733940ac8d00a1a3092c3928148a19f30940ab8c12a19b182425050cb82b234926aec15b1ab943260358069184e30ec0ab8c14a18f430c36450c587ae38d4861c40921831e5c41150bf878605dc0ce50bd8ee60d1a66fc15b02ba337a6b5c4851ad542ee037806d0c6e171285cc3bf0d7942de1f590b5877a10a2859c06d00d60fe4858c339072d42be037806b00d2348462e815b1ab142b641d883108b620d2855c06d00d60cc41c950a98c22168a853c06f00da42962bf85c2a1471c1c3d3847d08c2001c03b50a18bf217ec2de43df83560f7a84fc2cd10311bae3758244a13b1a3c349820ea1370a4c84cc339212f0f041da50958386053a849c1f321230b6c122508f89ca3c6678c87b88097012c077807ea11b136c2394f598dbe3d62845c0c301821b5432c50898872127a843c6af0db14216293816a9d9706e416e8eca812f0b2c04b410b835e042c0a4508380c606dc38d4df7888e1a523f6c0bd017610e402d80348cf714b46fb46778cee1adc33d42fb8112178c0fb8819048a1fb43a782fb0f1a189a840c4d70bea111c2504ae58dc21a7434f869715ca42045d3855507f21b6a840c69d0a762dfa83fc39d084d41f60a78396926b0ef449a507b877a1af283cc63720ef1ab436b4e0d8dd23832751c6bb0d6e3a8a83ac1bf200141ce2f28e4f0d891c3e35d819f0e1e0672838c337025e0d6a837c12d034541b630b857b0bc941ae1eb840a9b7b015c0554c639b7a318c23c8dc28f8b1f143ec50698116023c30882370589419e114835c9ebb3d7403c47838d5a1e0a832c4ab1b71418e048808d0a6932b68318cad0952329a831c4ab095e34b2830c1411a4d213682288e49097213429d884aa0bf183435e505d8c0618143038656a0b718bc33a48e58a7e14f447247d78fae1dda82cc22d0579415e1e3808b011e0c5c8205055864e049c1a35053873e04e2750c3271d420d22828c08b011a0682825c3c901160234825504f898618ac3e5871aa09b024404685550a69412e0f5819ea093123c2f250478d5638b2822c091011a3d9a821c48f0bd52186430853d122d410630782c29f0f12fc7c3503f8d3e40fa714ce29103940ee81d8368a07f0da481ec6b520771bf44074e6d868e22e67368368916b22e429d88b4a073022c046819ea06f1fa440e4931878e24c281aceb12067395c0a2420b8416083434a50318d2a08341dc502f810e0b2c38d502d814e0f3c052502b82161e92814c08909821f3a813c2d903723a0a812c05301e60aac73350238d421b1a810c0fd203f06fc06b501d81fa406e0e080d6a033136c2385017899a13c280ac41d0826369a809c04f00fd40462ec85d516d52d8e2e785d30b962d8a807c61b16ed205e40b8802a01b15e42cb500ba002035c04683b8a01312ac2548c909d533aa46ee4f779eee1182803c49f0c093b9e07f80f1192d0db625c847d1dce11921b2c3650cfe0db2802c29704fd1c462f18e94812f0a6404b871104fd400e2dc825a82cf06bc0b346298bc618a2800c08f05d2035a7ffc107021632027fec6ed0e051e9603187a48eab1d5413f4ffb8532) (ReplayFast.packedGroup 6 0x1bc0368027002e115441a90ad107e144c28b85c1214e185435688430e4f38fc36246c1819e009c00b90cd08a9145623d803a88330214041808700d20e945fc83a917f90e9605e801720590ad639382b388560f7a0ccc27f0eb240ba0c3c6df0d79060e17d812103064354034803b00d6061c60f847d0ada432a0c3c06903060bec0ac812121aa15b40c3418382d201a40c18187a1ce317a0c1c06900d605a460f803b106a144c2b08c6082d311fc01d4167847a09c2084c1b701b7144c0a3403b80de042406d81690076437c2b68dbe80770bec035806f02d23484084815901b600ec2b68dbf01ce33e40b4810905f601ac0378d2102b2041c06d856d1b7e039c2b28dc1036e12ec0c1856f017a005c39782b31b4210540cc86bd074a0f0c1e08d3d0146059c0c38cca856701bc0368d9300be0b343e78087010a36741d78d3c830701ac0378d2100da364c02f838d1b5e0b641b188271cd505a617d810901b615b40c180cb017a01bc036805f056605640838825056a104c0f785650302121c6cc8da91ba60b340728e91036e1c04390872f0f9e051c2a18169106e05dc69f42b5856601bc03684871b3236a46e682cd01ca4422159c06f00d6121c698418383061074037856d03320aae2428cd88333033405e8027002e43c4191861108a9060e20e80cb017a07bc2b78fb48253066435e40db82120bec03781831ab20aac6a780db02520ad403784871b9e35b2094c0bd002e399a06dc06f00d63414083812121ee00ec65c80db056609a46a281291d6d0ace0378cb901b601ac682806d1a92048487b803b19620acc6b081b521fd0ace03783af1a960acc14d82691a890ace036806f1a9207dc16980db1d8209fa155c2fb00de01ac0c18d05020e01b46a48121021243dc74882cd0e021d443908f6f1ac20aac1598cb919620ebc7fd8d4a85670bec084818308320aae037806b1a0a041c09090f700da3c5c6a441838e7a060c28a810905f601ac0378d31020e05740718eb48307145408482fb02ba038c05e806f00da01ac00b81810312060c39e8d991a62335c69f81a901460a5436082b3055636346cf8eb703e60b4c3aa46c180d601bc698806d1b3236a43608e911db21c046e68751075e3fe46cf473d890e0422360c06f059a0b641698da7075e366a28ac515035201ac03781ad0ac234ca28ac10905f60574071803b0a2a3b3c39f451582120bec0ae80e300de01b403581db031210646608cb1195214541d283a919a63d6c661451580de0bec084841903121224889848519a912262b586bc8833060469c410980de01a417d80bd00d6005c62e8c23020e10642448c3702ae06a40a387230e7e1454639810901ba300c8168dce821301a4037806b184606a40ab81db021206246e78c028a2b01a4037806b184606a40838157028e1c8c39f80bd002e03ac625448980d201bc0358c23020e12240f5856d0aca31cc63a882b120e14543608c570bb2174c2ed88fd12022414134857f21e21672360c06900de01ac61181b7097601b462680cd0196017c16680ed1d2e1c741af83630f9a319c2a786bf080514562b68c0e891301b40378069189a01ac61180cb017a15940f78c75083a104c2b681b718ae319c63982cd01da0d8c25d882b1d2d1066034806f091231cc17d806b1846041c62e8027002e14540a08157027e30dc2b7856518ea106435e86c10c22115460746c1897601b40378069189a033405e86c10e7a0b3416c82db18ae40547b28c768e7b1cf4036806f00d23134066805f004a02e474187350f121d247258c55052617cc2f88c7118ee42147658c2d075e319a39ec0cd00de01a401280870112315463885f305251b0605e806f00d2005c0708e671805106606580bd0831145624485150ade01bc0348c5d019602f441f86c10d7a106620c83c303dd1b0603780690d8231a42ed90f110791b06034806f1821145641f85150dca176c41e451585f601a40378c37091231cc07581090d7a20cc271883d21e243ac63484a918e10426034806f00d6308c0d4810700da313428a81db0e7e1cf439187311ede319c1d281091859145603780690312300c05e801703020f04051448980d201bc0358c2305f615b461b81570ac231d428a806900de158463a84e1107e01bc03688390ba6176c225883b107a12242e090bb0f5a1ebc30a88431bc6202c36086c69897076c0c08189014a300a60ac5ab059a03a47c88467001a004c84f4c1380de01a461a8c3908ea30da607c06f00d2301e8728c1118d120be603847518010bee609882f00de01a417d8c0f18d230dc2b68c11890231ca607c06908ee30d42b690e485f7304c417806f00d20bec8828c5c85f7312c609882f182a01bc0348c0f18d20bec6084dcf8ad6373c35e42fb80d201bc2408c730ad606b488780cd00de01a401291110cde181c307866721d6315c1498c7718e20b3462a84c90b520bea607c82f182630540e88c4b0a8201bc0368c0f0d6e15cc6b385ab0a26240448385c10bb6199c4824dcf8d6e033c05e910709e1303e60a882f1826303c35e856b21da144c6e750ed80d601a461084751849439623d91029b9f20bc6098c0f0d7a1b9488b4d6780d601a423b8c20981f01a423b90ed181d312e609882f00de01b40348c4d08ee312a609c485182533ee1b187f099f31c0403a409b853a))) (q (q (ReplayFast.packedGroup 6 0x444a88bc7d72019444e3e98773201a44241a551118d62095c1cb510f89f214cc0bd8ed91f4e443c2508033004e007c60f510f8186132c0f78d4ea213112c883c1210a15441619c83f507653bce3078ef2a2072a1c29f89aca1ef13e4878c05d00b2142a876c61d1f46393c81150e788060eca872c3390775438e10a90cd87ae3cb27c0cfa31c9e187435086c4948b095c7c04a2180660a4a4a5ca21148a05044a550cb85260eca60ec6150ced305e2898c989823304460e84d7182d42b6875860f0d761adc04886dd17ee135c31f8bf901ad40467d6901098331f6c3d4452f8d6202447c289350a5e30641058ec10069428e0bd83fd0a661a2c36d5095864e1aa43774e3d87a238f2848c31d08491f5e3eb834a9d573aac33e508fa186370283cc33920d31ac41c94f658d623d92817c0d103dd40b610a8e419c82377274fc3271d3d409e18f80d6a043113c47c501585d60eca775c31f1dd540467178ad8a00701540554ffb842a3fe61938344981f0f0c6074fdf894237de2228df69fab097433b4fad842a0d2a7d1c57b0c3a17927c2c3bd06720f941da4f818d6223e27b9c05501493dc63eb83489ecb095c2e1477587ae1dd27adc0f501493c5e1e884089dff3bfc1634ef38dca3f0a76cc50102fa14ca76ac4cb09413b3e1fc86af0db53b36189867c9d830ce47f94eb5887e134c2504e7d9cfa208a74dc22d057d34c621c8d3097ef2fdc36d4e999c1e0ecc0e2817e9c830c9c72045c58b8a1ad26b6cbcf17de2edc5f88b731ada2f9a748c5d50bb229f2747c5d50bb2276a60fc091006a04e460f4e5f81a6100a72dc1d71ba138fe1ce838c9c43043c09c4e1d8076236a458c03b116137461eb8ea89adb186c6b64da9804e36a26e7ce8f0d69370635283d70d8d36be0b7819e9b53033c2534da78dc241da6d0c6ad0b8d367e10682010b3936762bf85bc8eeb1dd47174d9b89ae19526b6c5451ad93666350861b0d8934fe3548d3e9adb116c6ea4d679c4a0d2a52cca6707ae29625b5c6190c3a2daa2e2c5c5100935860768ecc9ab315148304d4f8dca15ca40bc8170d691e263c48b7099fb33f46ee4d4b9fae18646a4c7e5103e1b1a6a2c2390b4134fe3f487e29a7b186c8114d398376035a698c22d0b41348601d887e9a0b27742ea89da99f308b41634ce58076212266dc5c119b30bac32a4cd781ce423a66ac1b11cbd334e0d88e989987043476a441f81c6107a660c0e72145025e06f809699730194813436d81ce0db2658c1b71f0132a62638f708307071c7b9409b8c16060a020c041013531e60d9908498ef172c8084c7385c64082294c4f50a5100e60708038900303a440047ff897e1ffa3fdc0670ff531c608a909498df0bbc8014c6987ae38d262bc1cd1de5315607a902c989f0e7c7ef48e186662382626c6091fa9312e1e5906898631b7c83c452b838e14aa617c5f71c4123ae306865b11d6239a616cbf91832399a615c055047930a62518c25894213e460fc4390a15307625184a1088a3e9260dc26f0ced306600e801f052603542504c178d6e1b5c36e868b075e14ca60ac5ad0dd5304e0bb853498231aec607c177180714cc34983b897f303040618293006612825fbc68d07652d8e1878428920b08541524871920a21bc3048870920b1844305891c92033e6c10a8fa30fcd23ae4808083010e23b44358607042a23ac1528fad1f35240630788ec91f30ce41c74881910223e444685db112523f635186c491f3183444488810bb2224a470c3bf07651c5e38b8001001a3dda421cf85048d20f634885c290771604304859c9073056c87f48379cae01da41ac333077e0ed2417c0f5015120ae14b8f00904f135c17585f90ca51bae7c286ea904b1b8436d46a78d4e1a743518bec90171ac423747af8bae17442ed8bd88f5b1e245b7861716e91e2630d861916d11cfe1dc82a91c311cf62e485d70baa2db2328cb6516c62d7a327c1f305b2090a28bc4f90a65145634a843b0a23162c01a450d88060ef41dc444f840e387220fc1af02b6396c1ca4419809212042ca844e874b045474d42fb879e07ee3728dd083bb07fc12d41898c9e0354328418385160afa0b4c2cf01da198c6fd40dd80a201fa04cc5ad212100ee01d847f02d201ac03485150076145c24483a508322fdc03580690a2a05a401d8517091215b42b08c27083e305c17d80dd03120f04034851500d601b460d803b0b5613140c180cd017a077460c81f321e6206460e82db01320c8c3368c2883bb01a428a806b00da306c01d85ab098a060c02f8269183a3054166909f0a22143405c8815065a07ec34387410dfa077420383688a2f444c6b3416980d601a428a816921c6309228ac16905f600ec28a851702ae0484034850b09f21cf460985650e7e11d4637851311f211d406780bd00d2009c00b88e1093e31ac2558527105e336c615473f8aca033c0658069004e008c63d8c6d0a2623e4470849f18f2149c2578c2f105e06440bf473d80d215b423b8c348a2f20fc41c85158a2a060c01d82fb024201b4034873d0a2e056439f8789186230e42d585611202144c864478980da01a42b68c4f0b561594480851318f51cfe0ac80690e7e1e2487891131872159488c8c7a8e7f01a439f4789804e005c35e8ce508a91d6629984a68e7f15ac2b78c388e7b0bec0ab85178076) (ReplayFast.packedGroup 6 0x3ed27b8ceb522d53c7e22788e09c8b3f9c2044547842a3dc480642f58bb2299a023c54509ea085434c85790d6a17144028803100e04843e987f91bc61ef4856900d06520cac2a38e450a320bd417b804707b6019c78f4ea78d3215e435a85c5100a04843e987e1201a112c256850b0bca1a3c75345118b1214428e8c81b103a1f4c3e091d1201941f68ad83c307660ed4227816f20f946fe35184f507a20dd41bc86c921b220743b8878f0f8246fa86cc7bd1bc613d42a2851b0d9204ec86c51dd82ee0ed28edc6a3028231a4410c8210a35476634c8816a3af176453a51d5873a42463739090a3a73fcc896915c8fab142c22587c58f8a40322cbc7d51c4a0d2c1a281210d06165c2854f15842a0c9c78a4349903620741a487f8a3a311dc28c51cf864e3c1a8e6c1411a01469e110822f0736469a8e5c221045e00d28e4c40305e20bb42e051c78eba1e428e2c53b17253cfe36f8637186219d479f8672a38714ec51f4199859606628e0c27d05411e6e35583270f35423e1eb8619211d27f61a389fd0a3546fe205834b02ae146a8adc3c3005e456a863c6a30a8a0be4863519f8786467a78ac6ab1e2a3fe21a4c4f3069146f619386ab0fd146ee7f58151005e0d0489045978896165a8dccc691c623fe2783c2151e0d38b63528e2c9a9335248dbc5790bcd46d617c90c4a06340c4890472b8ee61caa160c06f05813d9e0bb8f66a367110c23951b1878646be30986bc9bcb379435a51ad823205428d5c6ad0db146a66f18fe8a34f0f0c1999175006a45a4066840311c108ee098823b06b5469676b91a380ae06828d0c6191b81467e48180bf037e1c3a481c3b912060ed28cec2df0765466e30c86a50d8945361f5914ca333100c713519789aa12828cac0c10e1d464e13e85e6a32308448c7c57f0b3d461e1e19186a31b0c9c1b4518b8c1a44028c4c60d0b45461e890801d1daf067476b81a0a30b014413a4ff18afe3fc28c1c2330b453c1e7838344a3031a94487517f864e1a7c1b35137818a44da418c03b106145f6046802122c145ee8ac83b2a2f30094107828d01ad45a68b4915ca2ef11ac2e05119864a1a6488c5175811a00ac8905173819a0a348ae517189aa45128b7c1411a6d45b62bd86170bcd297634f869d14b945ae2e185bd04aa19528b4c0cd0525459e2138269085145960df819ca2c7176c53c4ab7956e176c53d5161876a0edc0479158a2bf023404783b6a2bb0f0c8ac803522b705cc890512587863cb40b983c31e5a44940b7814ea2b30cfc1a08034a29b0edc1da808f0d1a45328abcb230a762c628aac3eb084d454e29d8adea2a30be4204514f85be0a4a8a6c6e307d6389c1db82eb0db1452e2248034a24b0ce41fc86af224a0e5a8a4c3b3185e1a528a3c6e307d61b6a0c3c60d030d451621c84a0a2871a6472151418c3243d2811c33f0b0a1a527f4c57b0c3a3fa4811513f8d62095c2bf85bea187430c36348fd8a8a23f289ec54521e944ee2e185bf2273136c235513781a2073471351359b820f5c86151198242390a887c5450d8942b61e1875f0f26102420683d103a20ecc0d1827d01260a8a810cdd70ec21e542044f2d86720fe41da4bdd86720fe41d94b9d888e166a28ac6ad0a292e3e49a83e5204128ee1a289fd8ee61efa4d8c9b10baa176c5b049b197ba17645b8497785f2085479646f5831e05fa297c0910dea1b946d484f90a6605ec7d3852f221e43f48568977136214fc5454977a1fa18344bb89fd141a17644ec497792ee14fc51d4977a1fa18345c78215173a14fc5cd89770d32049c2e24b9d8a7e2e725c7c53f171d36a63078fc2983f0c2c1384775824e075c3ba452f812214bc37acda90dca1bd46a784a3094a035406980330062007c22284392232307c28583c3031e1af430782932242389c7a1868d1eb144ce551853b151d44c613285c0a25f2bbc59183d717a944b6358912b8b161a52894c05301e6028a892c44f07653f36347868b1f9944861dc83b505d20a4a88cc6e71ca2307a889c3271c8544260a082151a1d43ae28581210b893f3612c85c68e5b1a441d9452f9f4e1cb429789b50a7e2a3a297c72d221e3f3487e860d1f4e28042bc860f134a08544f390eb1db2277422685970fb217343bd8a070a5e3fe44e14fcd8e5a3f3488743499c4a1f541a491090b2d3f3687e860d21d6183c76c853f172628fc5a1821512f62e0409385cd173214bc56f81412226445c395848502c11cb688790fd0c1a3e9c39691031f9a14fc2ec89a69f9b3e9c87e872d0c1a440c2ec8a708e5b13e4299817b21fa42b430690eb0c1e0ef476c8fa70e5a448429791230d32449488c8fcca24b1b9c4de83270d6a20143b9834504220c74892512780b61152892c3270d6a250c4f48805100605043b9877d207e0dac1a383d1047e048421482751e1a142a891ca030bb2277a890cfa72242172c2ec89d6a24327542e989fa8e5b13e4299817b21fa42b430690eb0c1e3b6429f91210a5e448c34c872d202328dc2ec8a248e5b14fc27c9011087212842658d4f03a21ad4402880d0df61cb410a91128e5b25cc56c8b7d024e1cb2808c53f0a16048435a88050ee64042891cb950bb22d12890d121171a176459e51218b96174c59d50ad87d642b288fc5850446167288eca010a7e2e4a88cd113042a17644cd511389f2)) (q (ReplayFast.packedGroup 6 0x19c61e18d4f09de19c4908452194de2a5c531895715462b042a284f523b5025e7de83a10786041c37286bd0086025c8cf410780863ef41e181070a42184c35e85630ade068c3ea833920fa0ecc3458a210a151f561e1819d02e605bc0a781a301263e9c1d08cbf1ab247cc665821518c61a4c19287d498c70ecc13e8c62997f2bf45988bf107ae32fa631cf07064e2bfc2eb8ad28a43010c7de83c30266318c19f8339047a46ec1d091090af2184c35e91f71ada47cc29d8521147d35b65378abd14362a5c5318aa3236a2b026adc3c3033e47d47134d59952e298c4ab8aa31ab22b02663c48b0bd5318e2828133020e010c7de83c3076a0ecc0bb827d198e357c90a8cc518c615e48f985970fc617ac29d852317462c648dc8ade820f010c1e181070d260ce41d68d431ab6334666881a09ab7010c08383391a860eb41e181330c26399c35e856f033d350e06080bf0805332e5218a57143e35644a4456b85da09c21bcca51042a2aca083c0431f7a0f0c8d886b70ad6158c2b78fa7198e332c6b681a3020e142c02b8d5b1ae9041e1e181a31f4e13ec252915b07ee0de434585030d1e012c1d7814f07ea331c8ba9215198a35d46bc805506be44ec1ba8cf31a8636146878d831afa31040ab80eb035a041c81a4d7989f6399c6ed80c31e7a11ac7e64d75a40e14ec5cf85d7168535b62b18fa7198e04cc2828c639ab6318a6afcbcf0a762e6a6adc3c322ea474a662ccc5042a14ec5254c639c261cf429d8bd086f33e9c1e883c322420ee40ce819f0066083413e85050a12012c34a912d0d2e0de4405818918c635b2665d1b10ade010c7de83a11996025e0b7809699a33da42854ccb87864484481819f003a02fc7334cc79276175c46d4c6398c6352430c861d17d1318e5f98b7b17da185c6314cbf94a62ae457e8bef12ee2cc2608c21104e1025e20180c105c60bb4908404387861b8435e8fbd224a38741d091f9012e1a4c346833f23de478c14980430f061b6c36c83b704b63cd42ac85650cd2023425184e90346012c615827089d31a4434981330a1211248ac4043812e1a348fc8e1d07860eb4021905123e20672021c09707fa0cfc37091f90d1a478c149869323de1a447de9125074238741e186bd0266142411e80430ab21594251903922b21124813847080871b840c08c3123be1b5c12d808b10ee225433482150085025e37091f91f7a44941d08e1d07861af48ba91e7012e0ecc7df84e90aca068c0258a210a1630441008c2a9443015c7b4845501822882608c68b0db219a413d44e998221b841e1917523ce3efc2ac84a30f063cd42b083b3089e0ed432d912523761afc0c081330a0a14240c781931fce1a24367844922ba08048bc80d9063e356c2748cd1197e33142579064998b28fc10a8a8e997f02246528cbf1996331c6628063036a16b48274cd19b4a357c6cb8cd11c9a36ca274c0891a1e35d46bc8cbb1af6360c6be8063036a0b3425784b709d1356e6c08ccd1b4636c46ca8d5b1c9b101c7264fbf8dc23efa04bd1e7078645d437091f91f7a449470e83fb2432025c90d85730346156462b900b01e619da6bbcd771b0e178c6c0521b87f647c42b28fb30d161ab4368852f09be142c90bc43708dd025e1e191251c3a479c1fd92190dc2485c2b9855918ae402c18f8676808735d46bc8cbb1aee35f40fb8043012d486627684ef2015485e1fd83c322ea47c40c7856d0aca3ecc35686d1224214bc26f803308dd485655e85d714fd44265298ab915fa2edc8848994a42715e42f2521184f2404c13951fb9882343c6ba8d791af633ec6a14fbd87860ccc09a8357073e3ef2856c5cd17d13ef619983c3026a0d5c8fd90ad07860ccc09a835b044208bc3728e1902ee05bc8ad91751f7a00ec45f853b118942b61cd90aca41f068c02a920d8346029c733920ba3d2353a86cc6a321b1469e29d8ba2a15b0f0c37286bd066604d41ad8e1902ee05bc1ab915b22ea097c8d3802709f6142c21d84370d66170431c86670c76157c7d98d4e9f7b472c6ed850b08763ef427684ef0ac242b406b51fb86660f0c09a8357073647ea904c48f1701481e39e8bd0a3f747e48d88333078604d41ad8e1902de15bc0d180550442399c0608403052623828fcc3c3235f1b848d7507f8a8a47ea186c6e903d60f0c186868d23f21af275fc3e51d7d38ae37481eb07860f9483f430da0961ba40f583c323ce0fac1d98429061a19c41498e51004a38aa902c39f1f9d480e8fb86bca4030b8c20151ff8d5e0fe483e502798621e0c81383fb1259409e61886370f06156433b83fb204d0d568e58354a3fb0f5c20446f787ae1bda8fdc4f51c3d1bde37b8ddca3f30fac21486690db1148656f8ba30a422c628fbc6e90dc20ce434983c302ee3e9429b85570aa615a404884a1033e466400f91f58182399a8f9cb2314962bbc5e8912f12ed46d62a291b4a3e3078c2b291dea3df15547d2468794aa085455e4521842a1a947fd91b9064e1dec2908686a26f0f0c0b79136a3db1a8c41086c4a3d71a8c3528ae69cfb0f5c73e8dc0a3d3030c2af51e787860ff40b783b4a3cb0854193844d0f89478e1fd863f0db147862ac86dc9f7b1b841e1917506ae0d6c70c826902de19dc3678fbca3bf1b847de86d6a15b0fec1d982eb0db93f9e8a486d898231b842aa8c131822) (ReplayFast.packedGroup 6 0xc540bb8c03076e0bc436a81cd1e850c5614585810c16180c2ff84d71a62127a186c3e71e810a863058e0c82cf0f3c04f83150585011e27f84a080730f0c7de803903d61ba435e80470c263afc0b389b1061a12b20b3c30d07861ba435e81eb09f205dc7d383b10a420674387819f0a8244dc19f83411d6a1fb409984ef01de053c0b383d106924764150902d0bb22b52150ca4112960a84518434994ba205c54c8a6512b22a045488141054311343654047878600e437486bd03d6184c75f804681c308542cb875f0541011e01c83c30dd21af40238613061a0384349832506921f9c5298bcf15fa2fc45db8995042a1a9427447e78fce1fe447488eb23850d261e181eb061a46ec37486bd209605dc7d381910a421c3c0cf85410ac204cc2848eb5064203bc6ad83d1144208541a287710efa0d2457e8bf1176e38b44ca43498ff247ac1a44a21948628fc4a48a2f089a1b2c3e9c141143d1b2e6968c2108fa34a21a4c579042a0d2460e86ca81c30ec43e987e70ff223a48e180e111d747ac10a83450f8a1dc422687bd170225ec83f8ade91d314ec5a147f994ae2c0c5bd91e517451f9e5c58a4b15de47945ad47d394a62f3c57e8bf1176e265410a86a5064e13a651d907e808f0f0c01c86e90d7a07ac3098ebf00720f0c37486bd1f7a184c82581eb2376286c4488a9712ae298c53f8a8f0282113429d8aa309f205dc7d381910762154c290870f033e44dc284833f1c462fe46158d111a360a5c68b4039808e0ce4192869300723ef41e187d30dca1af43f389b109d11f9e1e18177208a3e9c8f791370aca46548cc44e994ba1ad427488050af2475c3fc84f50a762a0a3e9c047067200e41e187e70c26480c4d8404791d21f4c01c8a21076217640238b3f0a762d5a023c5d90dca0ec44d883c30d7a289c29d8b45160a289459b88eb008d289e2ec85cb16722d745138b55042a1ac412b8ea6936317644d84a21807217648ff88e9076200e44d8c9b10a76289c8168aca936328948168ac691d300e47de83b10bb2235e53a853b14e112b652e86b5100612b43de91d70a762a0c4a7907f14b521a634c869d1775202e34c869f16011f562e585d515611f4e01c83c30c261af437087e713620ec43e987d48fcf00e47de8e908fa717642ea87d3169a2d6446b804716f11f562ec85d516191f4e2ec85d5145919fe29d8a8c8ce300ec434452182ee14da274ca8b09bf14ec54f44ad954a14ec54843b1878613e40bb912100660ec204ec1a3008703d47b4403980863ef41e18039067213a48c381771abe15e48998cc5013a0ecc83e827d0d161ac42cb87e3103a17ac26f8fe91732123c5e44107930e14ec4bd409d820e00e419c84e9230e0ebc1fa83d107863ef402181771abe44cc662816f22ea387490c84ad034648349078d4f013a15042af84d51c0235dc8ab84df0a4214ec5c091bf12f514865d48b5b0d4619c2256c3c300720ce408384e9230e05bc1fa8e1d24320ebc1e88fbd008605dc6af9133198a45d40e885651f6612b4285859708961e4c3e2867f08162c3c58e8b23166a151433844ad8a5e0f446af9133198a1a2c34784fb22ae12b420583750f221e3c3b98de3068a19fc26f86c70c2a3f546bb44dfa34e2f52256cd5f22ae102c3c8878f0fa61dcc3f08de3201a0d1433f913b08de137c30a92130d8e12b45d144e980720ce41e19175020e010c7de81210266141428484e902de05dc6af85792266331429083b320fa09f434486b11c3a165c88b875f0fc646dc2f5861509161f5433b82f3054212b451f47d589da13bc23880d7089245ca290c3c31f7a010c0838039067213a40bb8d5f031e05bc282812107ea148238bc6a1176519c6364857910360d243e98685201a47442268b808a430f4470e92191a9e157c26e9133198a165c88b87930cee0bcc2048b0f089a2c62274c50507860ce48ba86e50d7a0ed489083b920620f441fb83f5004a00cc13e880b24320ec46af84a509d2482c38744e983a215947d984df0c2a46dc3f187e70f2e13a4662859689d3102c53743b19f4e025e474853680730f0c08386e50d7a010c7de80390d260c9404b850b089606442908cc50f8a357a0c8c177126d025e04b8039067e3ef41d083c32376387408386e50d7a010c099823d2212059c29081912072356c0b783b109d219c410a8ccb149513a62af84d509b213a2338c52f1a9e199c6bb41918786063c74983b7089e307c149416782ee41147d385651ab5025e01c833f0d263ef41d083c3020e1b9435e80431a860eac1d6870f03c63f9417182ed19a204cc749816680733ef41d083c32376041c0218097230e05bc0bb8521198a357c33883b3089e00e40d1920d241e012c00e914f23f500e61e18fbd0086041c04b918702ee14846628d5f0ce20ecc8ba83a1237638740f4856d0aca064401c801d05260bac16f867681c30c9c8a94039830201fc01c8ddb22d20a4c11e850b086e0b241758cbb19e636146878d831af631046bf8d8701c206e4264806302b2144c23e8716807300cc1008455197633cc6878d831afa31040ac80388ce305dc0b783a11a860ebc20180d505c60bc417684a31aee404c13c40979f7a0e8408380430786141404b83b5076605bc0bb818f0a4233142cb87e31abe113c13e8671236e157c30a80d509b2170414986b30415)))) (q (q (q (ReplayFast.packedGroup 6 0x48de016801908a948d635892349f330f1c7cc523584ae170c348838e9df7023c0468efa9dcb023c0468c53877a0eda3dac08f011a0efc3da4c3d8ff63b9463c4bfd97fa30f414e8c52a41b1ab42c3920c9d1b3a34742512b8d5a44aa919c03502fa4582799c58100620a2c1a08fa11e66383c26b817d093d48c604780911e65351630884531a8948be14583c101360b1407980a4a45b0f2c11482be824b0cac09283468f831a8c0a083d708121f043c9522b81ee404a3eac7d5154e173c55541f983e607e41a2522983e6091a84ac4cb09e115de2bb9094a44f03f4163522584024422911c957042a2632910c0f30345487e3588396a43b182c2c385fea4370e7c848420b84160a4a907c2871c1d483632085bc9e570074795520b845a18442ce4e3b89ba38ea904c4dd09aa3df265dc1c71975481e35686410b7d04a609486111ed10ca61948346a40b1aec0cf5203806600ac012801d078645ea75cceb91d6d208635188210d91044602c8111027205f41da51ff89ba478a668c58719a1044e08781130a653d4e1cd8f52a3f718bc7be51f9811e0bac79e4c55833631540ce51f78b56460a8f9c5f9052530562638c14a3e3062432984dd0db547ae2668470a3d30e7412b82728f831e043e083690d0a1472798c6551e62195a8f3c3c506a610b28f2c03d00ed478e1788654a3b700bc09c499f8a76267a4c2c53b1309475e1e4819ea3a70ef42134eb99d720bfa8e8c10109e1470e34f869d159146fe05f80d309e146ee2659144a333006c8cc51b58062006c8d8c60908a9469e0e58152a33f017401a845122d11d4e0fa82970ea54666018845493771ba483d49b9937614ec4dc519582ae32328c3c15302a202fc00d807e8fbb16a4849874f0fba17728c1cf9108c645f600691718026206283ed15b0a6e14cc8b8859ea02318347f04e9f8c1241f251ec4c90c5928e62aa8532946f04340a84a338392054a50ec3bd061a23847378424942f28fc51e8a3f14661a748088a17144a17642e98a37147218342bf918b04223a7c50e8d7d1afd436e07290db00f145e61088e4089cf12dc273516980ba08f28aec5411f8d404651f915d22d240428bac3d712b145ce1998694a2d308c48c58a3d947a176c512515d9472174c512515b8d1e14cc29b8447232d40de81b86c8a2af135424f51558b0e16fa88dc3c52235454e1e282312235453e24e8530a2670ef42124399873238e288dc3991ea5442602e8c02a1af183c87e4e298d4a38a471a4e718376023407f8e709d93018476450d389521062777c0fb00d2073477750c9811e0b9c06b50ab897e10cc2304f27836e3c9a66cc5f919b141f62c085fea0cb18c433a4f978c6217fa608c2f31821357607280789a130f447f34ced8b0e3e82670c06b21923424676815b19c134260ac815d1a11349e346868b02ee3e941e18f9698c3349c6ae8c60a09f05dc81dc3c3076940d637388d0a0630f448ec502b864e393271fc3e51c7d3ff601f8ffd00f1407636f9086a017183c37383170ce93fa634a850506b53f9e037806d00d61ac47edcd290d220e5a7cfc3c11f3d3f5635890aa9f43182c7d04fcd85d6082c84d4de58dc63792668c60719a139461e2920484770f3411d40df8dd2394204dc3c10135010606f80409a1f18446874c1f877e307a120c065048139ae0318e6a9ef706ac7bd4f77890600fc03b4cc182b6330423e8e090fea00440018f769c5b1b847164fbf809a01fa7dec42d0d7641ea48dc3cb12353eee356864d0db13d062ad85729e7b03fc74e4f07850a0eda75fc60d0b393a9e3708da89c9b049c721463d8c7a3eea71dc2e520390fc61f983f101ad38b62aa85729bcb0ef48aa4db38182030c32a4db181a2034c32a4da3811a024429b4d958d7219f26c3c39104be0e5a6b6c2691ad93616345868d023d360e1e1808d011e03140638f4322f936062bf8d7f8d62095c89d4d7d8b0611442cd4d7b879207ac7e74d798c1a35de22991829aeb1614111824f0676083a6b6c38d04ba167434886890721356e29d89169ab31cc438147178d321c5a698c5b70d2934b61e481eb034534a635885c29a3718346794d1781f609e2475c45311d5343e2c282250b39332e0df819a986700d40b9916086931a9c1a4412b879a068c0cf812b199530368698c3321ae3032679c3c31fb92ad655a85d31501334e22884fb0a15334631785fe9997023401a4cc5811a023c1dc4cbf944219da601c091180532ee0e683b498c71a2c89d44ad9c0a17020bac1750959317616f82e50bfd310602e859a9857183482d4c1f86660d5a60ecba924122eda601c43900692eee1c9838f0392053a5dac0bf23d11c5e353871696af0bc432c416d82da06740de811e966b1a947ed4ad58a2640aa54fc49d18992a660a7838c950714040ba80970a6214cc2508175040929d60b8853294df1a34853915894cb1a6481d8e3694bb1ac44d886949483046434a4a3b88f6121c62e4a278b3a1a442c1858506b604ac01a4337866a0cdc01a48eb879a114447549b1867626c2510c0c1018619624d8c33d0069256634c8de48e4f1a64393494b80ca446a475c13511d341c41ad83350069205e27a85451c751fe635986948fdb1e0440e47e78d3247aa365c1f719a513a604f819e895b140429943498d362ed218ac3cf0b02182c14585ff0542) (ReplayFast.packedGroup 6 0x323a008c0870b72324c03380d9018602fc06080bb00222fd407d80f7250e325c6418c8b0972198c165829709ca3922008c1f5042216e464985a501b2030c01e847f00f23e1c3808703192a1d44008874319160a5c140821b0bc2451491c40118202325c00884b9097a324c2dc8c9a802303f46418101192e036405f87210f4200f42d280870bba324c23e836d0fde49cc00887070e82202405982d505ae323c64d85b10b6e290463f815b0a26051464c835f18ae10140ef4a41870a055408b8a409013018440487cf18fe069c0d58c81191e0e147f545dd8202325c061803d090e49cc2d282110e021c2473087db2366321c2dc8c9b090e19742ee8f8d247146ce0fa82d30489395672a80789eaf040464b929701b203e45fa8101192e03f46418f57190e021c06180c123ca324c94c825b10120b546478381070e46ca8f2c0fd190603e45fa815b0352021c0308101192e036423e8cc10a26479464c87010e161c143e787bb1f060b5c6478c9b1e46196c27552998066030c2395297896e12e494acc951116324a7abc08702b606a41698f57101243fc1af84bb097a32346478c9919364a4e2088c56a523056c93c500585964012947c51324f14a363d092611bce376464985a508fe11926fdc4bb1bf50aee0e686d50bf20aea945cc8d04be3212944d24919094a1e03480f901ad4a1623e92838ac2325a7c1c08705aa3a0a71dc0b1016a12e425b84bb097a324c64a8c99193602444458e3b1f06322a770c2cd05a6322c7708c889fef10ec7fb528180da3adc03a8c85006e07fc01f80350876324293fcc8d06f631fa272c1a50352069c63f8c81022a053a0a6c1f3059a12e403380ed0186137426b8c99192a02240a68c83035a1f3c3db84e508ea037464844e58972139406e9008829b022425c806724d249fc3d48e811ca63a0c12181b703660d7c63f814d190149fe219927d8b56118a6adc1b70366356c63f527b81ee3b9c5fa9269007a49ca93cc15518fd305e7008c169ddf13147778c98a4ef144c93ac565193149ce0738078a4e30b3c647526f991649b61378c8ca4d703b433184eaa4d311f423a8bf51e1a3242933c2eb09ae17e432c882709421b7c0198da905250c0614b8300a4cb0dec6464c198b4e324491c84771fda30642ee52638376320a930c3751919497e032871d10321ecc0098494a22b021c88a525d835a496e2b08c98a4b3004c04c525781da0b6c23e8c14a4ab46ec6484eef897e12e464a8c9701223bba929c65f0b524934928c087010a493e64483af19014936166806510321c6c72481f103ee1f2c14a8c890c4e0e8c1d785e107564482471c5a91eba238a925c4d300de197c2d482cd20023224742874f0f1a189c2f08eb4a49309b464652478b0e456a922cc970b4a0b347ae8713097248b67028c929ebb00040058f5c9f0716940e084d900de16e464382cd004248b47c180d7192e03dc5fa84871952490e04484b70e2548b62dc8c87059a16941758c89010e07dc40c8567192e3d6625b8ca99c0a32523b7c5a708f6198407684b90ede118c7408ca88edf1984076847b09721dbc654c7b909d51dbe00980070cc20b44076876f06020a542d3847b09721c143a48079048a2fd46438261190a0a5c644844f0bc232a43cc87b709d51dbe23d866101da12e47ac876ea0af322c16880ed08fa3054643905722ab097c6465057991611f433084b901da321401e903980f21c2c7acc7bb09d53c6626390811935374e0d281529ab73fac6404d55879e027c0d14b858a7a2e12686c60f062648b2651c1dd04f531ee6ee8af6910f0f04443429b98f60a6c14b8ca298f7327c14c8d0c91f7355c62d44418882142a477c0e71e32139a472c5591eb1139e25484e691c70b6c38948c7835e1d040ed462985ae18a2460c17b106922d63179154910f383c0e283b290ab1a442fb850c90a303ec7df484d83ae39f2425c60718ba18d433a4847958e14fc4db4571844620ea206cc7b08fe374a0cbc25704f104ae048808f011a0eec34985368043065c2068021011600b400c802b208a23942b8812b10951036441840d0686065c6ad80290032174c2ec8847207204e2423c08b005a02340cd884d10aa21442bf918b042239046bf8846881b356c20685db11074114460853b118d103682289130a7623ba0cbc197208a356c20689130bb6231a206c1971ab614ec47785db1181065e82281d11ab6415c0cb82f3116a10343c9880711c515c6443853b1105065e06280bb20ae07bc2b887b5003200ac0cb823d079e35520cbc0c50176415c0f787b52486065c47d923d074123ee00c80bb11f5490e047808b057a031405d905703de1b9400c808d1dae1aec2b6867ca0af15c43da80bb003200ac82b823d063a3b9420988fb80fe09ea2b8c60d24861b9477283bd082a15c433e48e391f614ec6f088e291f7378447d5243818a02ec68d81eea4830f3409a905099e30a6c14c8cf0a47f0ef46624d5b91ee41146ad50418d1a1a442de4d558116023c8204d1d9aaa056c68e5039878640e245cc6ab028222e2155c47f055548f619c8cc4a4770f3c81c4c3f811e023419c8e0e97ff02ec00c807e97fb183487e4bfb97fa30fc5fd829717fd30fe14c829b187d36ae35d91609b1f363c2d58daa907b1a3441e5239990a1654648505d8192031c048808f20b9)) (q (ReplayFast.packedGroup 6 0x321c1668065034a02fc32d9249190a01240f98def00fe48e48c4801f1196259c10e87690eca1d243e7824505fe16946f88c92843b320c0748011190e0b344008303191e075c0e2819b13a9012632d80db17ea37bc91c8011190e32140f982f304e6036c5fa814d190603a416680bf1922012423b8c9300fe007c6f885a5048a1d1c3a487430ed2087440083030686323c20283f707410dce3278c8481b7036c16bc0e302d315b464140db86f6004464381a502d2324c2d5847f23060b6464783d301b6395c03d41698022321c1bd81a51c0a3254044816905ae326c1e98c8f0a8631fc89c803106e632322a1c2d906c620542d2901887a706fc0e48c8302b631fa0b4ce05192a05a464c837b01a60f4c7588e4887a702240088c87034a1c04382872f1972323c0e481c518fe32047ff908486f702c40b48c99098a324c2608ca882d3004464381a5039607340e08c7f02d2323a17fc0b70022321c2d584c5049232640e581cd18fe0d8c64741699072320a008c1a5002205a4641814d037607040df8bf51902326464782d7010a326c646826304be322c64280e5059e00f417f84871ead05a68fc8011034a056c16b80e318fe326c64681c90386072c12f8263191e320464c8c8519160b3c042803d02d20bfe64b82ff192611fc2628ec885ff16e48f5416980c2121c25d81688023479400882b381d203940a3cc83029a2fd2008d29b034a0344646826704be2fd4642806124c63c3c3848c990eda004464782cf205232540a38c7f037a320c203882b1e023cdc64482951936081c8f94147991a099c0088c8f059e2fd493187090eda3c3c64c870500c20dec12f8c8525361cbc3908a410566326c64181bb07a63ffc17f8109052e324c6f38c8880234a6c390837b034a07240e280db18fe3ffc6498a41028e326c0088c6e87a706940de81bb037e398c63f8c811ffe323c1e98147010a05ac2a18e8281b706940e481c5039a31fc7ff80db19314a6e380926323f13cde1688f36a4c7479406980e51efe01ec648847f23673e34649437ba2aa32141bd91e49cc706f40dd8c7f1cc632021bdc0ed17ea00f41af80e500ea1c0439091b3191a0dec63f8e770566498c64051b3837e07240e28c83236631fa94bd261191d3d5e25d8ec89e1f072c0e681c118fe0acc64142d7a5320b5a471cc930b4a11c216bc1a505ae321c16d85a911c631fc0ad8c83037606fc6408c8f010a0d8c40a80e71ac1238e16d81a5037a320c071929711c50b5e0308071034a290416b8f0f18fe323c0e181bd1902320c04280e30f9e32343b28f56a533131c2618ca919254a5e23f8485090e324c6488f4f192d3bde2898464948329040df8c831dee492e0ad91f981da2fd2520c0ed17ea29040428c810376320c0ad82b294832fd464782dd034a29040ad8c8d1906098c12f81c11916321464c80e50cbe00f426486c321063b243e5847f090a121c3158c931922325c2d28df294832fd464782dd0566320c0dd81c11902326426491f9007a321412e8a4101ca322a8fcc1c11932132416e8063034a1fcc07291e5a1a2322a77bc0ed039a326426481c5190202140d280d317ea038c16b8ef68567434415951b3872a3202159d1b319362fd40718c8f034a03446458eb906be0acc73c4eb997ea323c20382cf01c64554642803d1d720a5414b8c89040e379c6ec8293192616942fc8f87192946ce5fa80e3191e4344645865f10021da48aa8705228b3adc64250d184c632327abc2631916101c79bc65f0605290604281a514823aca787c1a501a606fc0e481c5039a320c63f8c811932038c0ad80851def2b5477b8c9285af034c05f80d101962fd405782d705ba0b446448c8f1916081c83a81c9038a07346418c7f19023ffc64c815b04ba321401e80751cee1c041af872104b6042464985b31f1a32442cf9239090a259a77bc0851d6600fc724cf8d19211776037802101ae400416482ed05c632246438c8b03ee1774122874f0f1a3cdc2f1924b1929305e25a84cd192e121c07384ea8023081c64481ff190a00ac0128e490b72004460b8c929c93081c64481ff190a00cc0158025211a324c2898c991c023d5c2b285610205306616b8c9b0596322c0088f5683bb11fc05b80af059201b40108433183216946ec825b03ba32240178c85059600f464580790e021e842308e4918fe144c7ab8e01193139260e48154983302bc7c38a41807a4a2a421c2cf05ba322c64d810109a23b723eec47f0b56210a0edc53f03b51c0e64884311831091e132876f1915053600780ed84ce3232007c7dd001e1c0c649400f8aca32647868c910fba321c01080f700d216ac23b8431098a118c3d48e811ca61ee47428c8905d6003c63f81bd1dee3cf426b8c97192a49b464580ed0cc6139a007cc870b563c3464884770862159464c84c508c61ea47298e8519121e9c70487dd001e0d8c6468c8f04da09bc0df8c85029a322a007c247001e3c9a3eecf0d193629046488c8724561f742408d618ada325a520c65f24dd1f7664292390fb92026242872588e610dc64847039bfe007c89c414d85d6023c07b806923f2325c0a680d68bbb00842d585a919263c3c64d424b836a018c1b185dd1d063a5c3a4800f04951776004800b21a1042e1258725021513963308d6086db4a440ef4281835206ac10dcc7f070a) (ReplayFast.packedGroup 6 0x45401885a508321ab41c28493092b12f42638c971bda324a249c5e10b4a326c64081b107a2021405780310036008c38d80b90f961cd431686c31932124c6d59208892706c4082800f1e8a157a1c2c115190206c41e881c1190e019408b80af005e0e1220cc5a51936045464081b107a2070464380650232045c057802f0d2a161c1c2c2dd191207dc1c282830bc6325488a8031096a12821c2c085015e04143ab8e8b0e6a1c540b584c70986147c6498e1719290b7684b8292838349940e04265898e091c5fa847d0b4e1bc2125c5b30b761a520e0c00f02a502be01782c904960e1464d841904b602bc63f811702320dca057c0290592008c00781c1070a326c017824b0832096c32180d70c5e169416e8c93016e02cc08280af08c609945fa847f021205040ad8465191a320c3d5825f0e1649ec6424109821232642b2856121a2040a132c14d04ce099407d8c831916325c8ca866308f625aa231cf27028a32642b2924b190502be01482c90046003c0e08385193600bc125841904b6190c06b85a505ba324c05b80af0062006c3948e090f561c1c217847b08c6001c219843100f232546488bf50bde11541309100885f325c77380fb19062fd40ad847f00f5106612590d119160b3c94b4385870a092a16ec24b08324a5c125803105ba326c2dc908c8833070412582c90062006c0118029005e096c2c385bb22b2376c34a41c18496070464d838585a247921bdcc9905ab31e464a4149870a05220e0c24b0592041401782d509a2136c26e84d7192e324c64c8c9506f6096c1af847b038231fc2898f27070b382c85541c1805e092c164837b04b6045408c838b070a323c7e681c087a70cf408a8385060d0dee16a84db1926135c64a843309ba32642688c97049602dc08280310036008c01485a508f6118c3d1873122b231e41b9811d19010b5601482c90046003c06b824b0062006c017915905aa0dcc12d86530cb20c7c1fc927119150dce2d88d3085ab00c401480230036456412582c9020a00bc00781190a02047463f84a71902325416a85a50b72324c1838c3d1e3a3262183d097089e0eea16ac25b0cb20fe484d90e4849702bc16481050062006c0118029005e003c64382db05b20b341698c9b191e322c644824b18e6035c9438c8317ea45641d783a319020b54149873f060e32147f786550ca600f464c86d106e604642808c7f094e056c64a8eb71ab231e21b9c5a5015e1a542d78c931f0e420464a42d5990e0b4c64482d9191e0ebc12582db1936003c16a82ff99320aee36a82bb0a02157a16acc8705a6322416d8c9b0bf232542f082d9191e0ebc640824b0046087464b80b7020a149c63c87370f661254249843323664022125cc8705b6326c26b8c9509b6324c21984dd1932008c10e8c9705a6322416c8c8f016e04141d78c8118f21ccc740847b24f9087616d8c9b001e134477041cb8b520b6c122874f0f76305a012c02f001e49e42d2802504a2321a012c1cb01ce07c40158025001e0b6c10e80870112322464a82df0402134c642928701ae2fd407e8c83048a056c73087011d6d087616d84bd01ce07c440c41cb805600940db81a9036a32646418c8f09b231ca085c2db0a2616b408541c3897a131c2618c971926325404887f680e31afc64181a906be036405d8c8b001e01c40ad8103191a0dd46478843080e0f843c3870504be45120e0c2d5191106960da806301ce1c0400487cf05b20b3c8f28c86830b16942dc87ef1925051e01e80eb84ba3212024c2cd029a320c07484db0352019402485a508e6222c79a842f086e325464c8c91205240243ce841880930b3407481f3048a1d1c729879f0092326425d908301b70224654404989b638147b6846b192a324421790d280230b9474e400f8022003c0248c9701b6324c06984831c91003e0248c97001e12dc64a80db2459003e007801197ea036c64980d3017e11ac00f807e801f003c6418049192e039c0088c8701d6021400080091902070c0e28c7f191e056c41b8f6e81d7003c6418049192e039c0e08011190e069438982d9191e07240e283d318fe320403d8707030a231a007c049192e039c0e08011190e069400781bb037e2fd46408c8f010a0b6438940e781ce03ac0a341c18b4a036c64980d308e1036e0088c8701b631fc0e48c8f05b2012464b81bd190603ac0e08bf508fa12e437585ad1936012464b80db18fe06f464180eb0972070c6408085034a004464380650392323c16c81cb193207045fa847d1bf6196c05c87c901a603442d286570d7e153428f8527192a3b24844803f192107060088c8700ca012464b80db18fe06f464180eb0972070c6408085034a072464782d91d061d2410e835f230d036e0248c97097200446438065034a036c64180eb0382144c64c81cd038e323c6408fff05b20d8c0428e831cd61d240ad8bf5043b004464380bf20260dca0e0c049192e036c64180eb097200446438065034a070464781c519020214125821d1d063a0423d8464843b004464382cd1916012464b80db190612e40758cc10439092e00885ab190d07060248c9701b6320c25c80eb0022321c16c85ab0495036e0248c9709720044643800f037607040df8bf51902326464780e70a261ff2024c0491916036c10ed26d17e901268df80db17ea053464180e90022))) (q (q (ReplayFast.packedGroup 6 0x6bc057806302ca042403880b91c120b5c6498105005e0bbc12d835f08c501c616b8c93015a31fc0118029005e003c25a84c7098a12e464d8c99192e0bbc79e8ef104b6035c19e80fb023e2fd42808071176904260b280ad05ae11cc29c8c9702ca0e541768525015a31fc16b8c93020a008c014800f09a23cf406b8c83085e03ec3808bf50e42056c084453984ae43446458165072a0bb429285a5015a31fc0d7808505ae324c03180af0972099438d871d19361db43d5847b0cc63bdc1818c99080a315a292c2d7015a0e1423944eb85ae324c0568c7f010a06bc08280af1d2e144c64c80631ef612562b28c82872b059416b8c93015a31fc0118029001e11cc1778385092a12d425c80d7192e3b9c217810101f6320c3808c8b17ea1c841ca815b06be3ae224ac0ad05ae059423982ef070a16940568c7f035e021416b8c93015e32341338ec317e911ce6c290410b7a1a3c08f441985c60ba46458c8905664452076c0ed190d0e26647900119110dee01f88ef0cf6325217fc3af19110b760578dd91912021c76442d79e72136464c80ad18fe12d40db84cd192e039c05784d3192a0224031871d0f76136c64d80c3003601fc5fa84870cba13aa130cd5d000a090a0e0cf5d1029066e8688c86822b03f4641815b0e9902c61b18242815b02c40568c9b05d60bc408a8e74815b02c40568c8b022a0b8c16f8e74815b02b4649819b190e02c406a803104aa11ca056c19b190e07045fa8061022a320405882ed191e0b9c64482b3015a030404280af020a003c263871b19aa1db40c08261080a101c0f78c8284c30acc79b41c18162066c64382ed05ce3224647814d1906101c159875304c232120d8c2b30b5a43cc94441a7807e1c920cdc031092a0acc05681151902021405780b101aa00c4007846b192616b440a835f02a502b605880d50182045464080af004600a405680b50366069c0d88c991906323c700814d05da326c5fa8c870336324c9428c148337003c2ee40b18062066c058846b1925046664a85a5111502c608c8c9b0052008c007819b01ae03640588c8f0382321c08a8c81015e16b426382d71906069c1bd42d781b205347739269182a2fd208cc00f0162323c0e08c87022a046408b80af05ba14942f082d70d2a17dc42a8e5919110b5e16e819b0832195c32d800f022a045c08c80b1191e149429c8c950052008c06b80d9190202bc082838905ae100c2028e2319160c0c3b3873118f20bfa20cc00f022a045c08c80b1191e149429c8c950b4a16bc20c8c928a7317d42fc82d70d29149616e819b0162323c08c811700622d5c2d285af192610642508c94883300a4011800f0336035c06c80b1191e07046438115190202bc25f837b034e320c0a68ee724d21bac5fa437b810a20541af8a3285bb00a4011800f0336035c06c80b1191e07046438065022a32040428119022e02bc08280310da21b5434a8c9903660b7464a84c101721cd463c42dd8bea1d6216bc6d1071214320cdc2dd0382045408c80e7070a325c26784cb0a72066c16b8bf4833732040738c97099632542678c990a4e133464d814d033617040a68c83190e039c64b84cd192616b44f981d513050b760588c8f05ba32341bb8dd285bb12d40e08c8700ca04546408085015e006c05c871b1d061cd47298e8105ba326c20c84d30996324c64b85ad24b2030c3f7837a883304546408085015e12d40e08c8700ca02e439a82dd19363a0c74080c3020a006c64a8c79193213642678c93192e16b4768837b80fe2fd216ec10506f502c608a8c81020a02c420c873505ba0dee26e84d706f50b7620c873501620e1408a8c8103620f440e08c87010a046408b80af005e003c29285a50b5e324c2a68c8905ba150c2f085f919323254262852724bd15360d880af020a00c40fb91151d0a05ac25f87470a3e32547458283894e1784141454385ba17dc2fc86950a6e16ca292c0290046003c06b84190e6a02c41c28115190206c40e08c870232045c08280310a8616c42928c950a9a3d147014525822a32040d884190e6a0414292816a8b671b3c2af45b181620e1408a8c810382321c0188117023200a4011800f01ae150c20c8735020a326416a8c810eb2153603285e10bf21b2c64445438a863264262908d1925150e8468c930972325c2a184bf1929150e277854c883302c41c28115190206c40e08c8700ca021408c8117015e02e420c84b9096e324c64a85af111510660188117023202c408a8c810362021405781c1190e01941c280b90052008c00784b501ae150c64c876b0e960f440178c971dce3bc46418c8b080e0c0c32d8419192612fc64a854d0b4a3a1464485f905b9153632986570bea1b3c34a4543898a324c20cc5af21190e160118029001e036407380d709a2325a058c115190206c41e881c1190e045c0578023005200bc0078c9b070a036407380d7192e133426784cb1926326464a85ad0d86149c05887eb0f6228f43ff85e105ba3222058c0e7192e133c64c84cb192a149c05887c90a990e1664d84190709124e8b88466870b04546408085015e06c40e08c8700ca124c38d87cb0062150c64c83850b5a11bc64943858d8602bc51e85e10709150e24980311ea2324c8d381c1190e16b408a8c81010a02bc0d88c088927131c26192948833326c0e08c8700ca) (ReplayFast.packedGroup 6 0x6c41238bf505ae324c8689056800f06c40848c99015a31fc00380b91936091c5fa815b092902e60568c7f000e04fc0a081091932042c16b8c9300c602bc08282830172382423140078362042464c810b00e2320408e811b015a31fc0578105005e001c5fa814d190606a41238c9b06e60a0c12d835f1cd5091e16b82471925001e16b8c93015a31fc0d881091932042c0578105005e0b5400382dd8352125216ac109193201c464080310112325426a82658a5a127a003c0631cd61c74759835f0f56001c12d85a50fdd06c608481b08217008c014800f01b2039c06b84cf192d04260858c8702120acc8f2410980e2320416e810906be00bc0858c8705da096c08e811b06e60ebc6448087193616940568c7f036e0b5c649851300c602bc08280230f4a1c7413287ab192e3bdc3fd82d5192a46547388c828213042c64382dd05da02b463f81b705ae324c2898071190202bc08281091d2e021c17f410985ae324c1c2810885bb042c64382d71926008c014800f05ba103c06c80e70566325c645801105c2042664d85a70211103e647840f05ae324c08280ad18fe0b7479387290f561c8c0858c87036e144c0388c810236018c057802f1d2e3e0c0068c8908ce0b9c2d2828304b6326c1c886af0d86242a207c2dd05ae324c08280ad18fe3c9c39487ab0216321c0db8513015e098c16a8c8b08c20acc0068e9685bb042c64380ad18fe06dc16b8c930a2602bc1af90d119163234159826704be0b545fa8c85007a01e438582dd1d921eac2d28f4c85ab099c23f8bf482170b54641840f19160b5c649842f193616b40568c7f015e323408580e30831042e0db851302150b562178c9b081e322c0388c8105ae324c0568c7f020a05cc16a82e3191e0d8c7658efd1e4d0b562078c8b01fa0b5c649842f193616b40568c7f001e0b540848363191e323420881ee885f103c64580ad18fe06dc16b8c930a2601c464080af020a003c172838505063a5c21783631906323c20a80fd02e607ba141c071190200c4141442f881e322c1728385015a31fc0db82d71926144c05781050f4a056c8ca841984de2fd2207c2b305ab02b463f81b705ae324c28980af057716ac0854283810e02246448c9509ae17e40be84a682173e448be846680e30b5c64980ad18fe018c0578085035e01c464382d519160a0c15985a50216326428984c50e3a1eac249410b85aa0a0c03880ad02ca361416b8c93021612fc64a8f190b85042e0858c9b081e323c36a802905aa322c20c8023001e0acc15d80d7015a31fc0d7808500c602bc08287150e6205ac28f8bb4881f0b546458071190e02b463f8363085d0b560858c9b00e2321c0568c7f035e021416b8c93015e04140118029001e0b941c282bb01ae4a1c07e810117ea320c64b815b0972323456a8e6b19320d7c1b19293191d0aee0858c9b015a31fc0d7808505ae324c03180af096a135c26e84d10e3a325464c8c970f560aea141c10b193602b463f81af010a0b5c6498063015e322c159850d0e3a1eac14184d709ba134464a8c99192e0aee219851308f61182141cc8b056602b463f81af015e0214031850d0e3a1f3438a8e8b00e2321c2398c8d06c6323c1af84190216326c0b280310036008c014800f0576326416a8c8909d601c464381f705ae324c0568c7f0a2606bc05780310d7e154428f85270506325216ac2d7192602b463f800f02ca042c64d8c8b083211cc1af8071190e0d8c6478c8d0576326428980290046035c15981af015e0214031850d0e3a1f3438a8731020a00c416a86bf0aa2147c2938c950bf2129a16aca210bf20b5215dc0290046035c018801b2116315c207915905760ee2286c0ad18fe01c4643847306c6323c1af8c8b0832042c64d816505ae324c018801b004600a400784b5098a12fc06b8c99192a1b5484585f909d745642864473991610640388c8705ae324c0568c7f004600a4007842f191e11cc25a84b91dde035c7738bf50fe2320a239cc8b085e323c159810b193602b463f81af010a0b5c64980af020a008c0148e970a2632647008f232116158430385630cf910be20c82b300e2321c27582d7192602b463f80230052003c25a84b901ae325c07d8ee717ea33ec64144198566042c64d8071190e02b463f82d719260bc4647836309d60cf626284b903634a0c64c410b80e2321c0568c7f035e0b5c64980af0b5a131c0d8810b19160acc19e83630832323a085c1b105ae324c0388c87015a31fc16f82e31912323c0fb836302160cf464c839581ce4a0a0d8c2d7192601c464385ad015a31fc08280230052003c0d880d901ce035c64b84cf0996326461e8c9483630b5c64984c700e2321c2d680ad18fe06bc0428063015e1c6c38e8e530f560cf41ca8c8b036202645fa8013000a119c0a087f2872b02b463f8071190e323416b8c93098e06bc057808500c61c6c72985ad04d2424c642433d85ae324c26380ad18fe06bc057808500e2321c2d6881482130b5c64980ad18fe04140118029001e036407380d7192e133c2658c9919623252038c2d7192602b463f8105004600a4017800f021201c406c80e70566325c64582e11dba0044778825b0996326c64c835f192a169c658407182ca042403880ad18fe06bc04282d7192602bc19e8c9b191a099c5fa85a71d850cf604280ad18fe)) (q (ReplayFast.packedGroup 6 0x32241778c9b05920354063806d000e32542f180ad1efe324402e8035086e10f4649860508fe169c12a8b6880cf01b40078067192e39cc64a810501ce324a082c067192e01b400784cd0209039e0338c9700da003c0738c99099e041601080d681cf019c64b806d002601245fa800f0042035c2688c9b0b4e0b44124881280cf01b400982f300922fd40078021090e035c073824719261dbc64d806709ba135c12d8c99192a0d7c10d927f0a26052485580030f561c2c05c40e780922fd400982b3000e003c0828c930b7213642698c9b1932325412b825102aa039c0d841058b4a12d40248bf5090e004c3b78c9b09ae32547688e810f7249aa076c2cb0601039e0db8c7e8027004c64540b988fa49ca012d2911905004e0cd80130042003c2d485ab1936324c17282c0802701245fa802500d601b40378c7f0172321c649847f01ce03b44548363191e32341348c8503e600f403c87010f4239840098245193602dc9498ef7193103b6012804917ea01bc649847f00da321c05c835f01da32141348c8c81cf01245fa802500de324c23f806d190e01ac05c883d01ce0d7c358839304d23214076d229007a3952073cc8d004a039c037806d0b8201245fa8c9308fe01ac63f80cd000e003c94984111932100c2628ef7251e06dc35f87a70f92153a073c04917ea01b4643806f192601ac05c8c7f000e003c6478fe705b206d414090ff09724a440b48c96804b03b464d802100922fd400781a7004a321c2e082db029a39bc06b8c89020a0b8c0438e85191e1d2407380e318fe06d41b192990381039e0248bf5090a32447b6929919723262012c1a701da326c010804917ea003c76e80251926097464280b90365009625a82e10042001c00787f708d2325c0738037040a096401240e780922fd41708021001e1fdc64b84870cba039c81c41a7834e066a0d9c04917ea11fc01e84b5000e003c7c38079192a1c0426a87a11932119477b927f251d069e0768c9b00922fd400782db029a39bc64481051d0a398438081a71926131c14041a780922fd4404804917ea069c03c414d85b600840248bf5001e035425a814d0502324c3fb84d909a6325c64c8c950cba121c92181cb036606e40fb8c8105fe323a140c47f0dd50536024810481db00840248bf5001e00441728c9701ae039c24384b509b6135c26e8c93192a326476880890f523a043d58e530e163e1c01e8c8504ba321c65c8e8501da323c644864707460ebc1d5873e81db01245fa8007001e32e43ee807b191e0d7c9488403082a320a06dc437087e324464a848109cd012693792490502326c01080690092325c07d800f01b6133406b8c8501da197c16482b3029a320c2d481f3048a38443a482970ed2322440082e9191d0a0601080690092325c07d800f01b6133406b82b3029a320c17582f11912323c20392490ea6321206dc049192e03ec010814d190601a40078c9301b60a0464d84d101ae0bbc17582f1190e32246478e850e921da441592888503324c0248c970cbe49246f7870281b703ec0108069001e16ac2d38c8719360bbc74e404981da001c0078109059a0acc0a68c830352012464984b908f647da024c14d190606a416680650cc60acc06d8f590e361db44008c8f191a494c1368c9b00923212132c3af191d09260db80e318fd019e64d84dd193207c403380e7096a07fc1038c8519120a5c0cc821b1ab5091e64586630566136c2698c9b192a091c0ff8207190a1c44644424789a6325426c8c9909b6326c159800704b6086c8fc81b1890e06c210dc1b70372086a0d8c06101120b4425a84e51d92402401b8437040902666459261191e026404690e481330264140835f0566001c19c83df0f0e10ac3828e7925020e2c63f409982b649fa009ce610f4202640098fec823b138416682b30b4a490c9228c94821716042d04109829e31fa082c0b917e9038e003800f029d02e60718c8301ce3582057c60b058d02b6007806d21923224384876d0e021e64030802101ae3b7417782ed1916326c64782b30cbe130c7c78f3707b618a2008c101002101c687f8c8680c71d041b6402985de0bc46438cfb191d001e01882d7192601c46408007096a131425f8c9904ca3252003c10919320e540568c7f0212326416e8007190e00a464782d7192616ac0038c8700e23204057911505fd00a616b8c93015a31fc0038c8706c600a464d82830b5602bc0038815190d00a60318007190e0b5c64980af0b5a205416b8c93000e321c2d68615021232640388c810062008c014800f010e02242598c89192a135429684a701ae2ed42fd8da080c7001c6438109193201c464082d7192600c400780d500c6021c0448c89192a0bac29684a71936157c2fd85ad1b4212ca031c007190e02b463f8063015e3a0c3a480b919360bac7258c8881730b5c64980af0b5a0922003c1091932001c1738c8905de326c04380af05c2322c15980ad18fe018c1768c8f036a1c743d9810b0f9e1cec38d842b1d061c8c06a8105001e02e46418407023a1e943fa919504ce2fd208ec1b50abe1afc0ef814107c1042e0388c8105ae324c28f852d0ffe325205cc10924e9001e0848c9900e2320408e811b015a31fc0578105004600a4017800f0216001c05c8c9b06e60a0c26e825b01ae0d7c74b81b5191e1b540be8bb48173) (q (ReplayFast.packedGroup 6 0x1245fa800102b6320c77380250e0204f4648805d000a1edc07e8c8b0012036412282430b4a04240a080291926494c33180db211a326a002c04917ea04f46488013017a02ec00381f1000a00d405c843719250096004804917ea038c63f8001002603640308e6124a21f3c08481af1c96493a000c00901c631fc00980d900e21014000870700e61d0464181a903bd000600980d900922fd403a806700020092039c413191901c60068c8b0012038c63f801300922fd49288025035e06dc0d48c811932320c77380670e0239840388c9324ae326c62b835f1c960bfa038c01301c631fc0d48c831dce06dc64c81af1902030c05e80bb00922fd4003807100e63244331837a80e7017421b803503e209142d2846c80e3004c0718c7f0352320c77381b7193201245fa84831eda3242033c01301c631fc0d48c831dce06dc64c80d900922fd47bb807b192249a47b68c92804b003464580e318fe004c06c80c300922fd403087cf1d061fcc4a587010e92001403d824508b6238a006c00924a2002e0718c7f002603f464181a90202325c06c80c300922fd403087cf0fe61c0401f807b192211f48d9400981c631fc00980d900922fd464781b50012322c07e8c8302b601c48f28009802603640248bf500c2038c63f8c8f036a002c74187490f9e1c0400480c3001a32440128c8706c643fc40a826101da169403980b908da324a012c00901c631fc64781b500922fd4030801301b2002c3e78701001a32440128037007a3214031c1ff0026030405e80bb00922fd4003825b0b4a00d46018437192a204c64940258012038c63f8c8f036a01245fa80610026036400587cf0e02001c00787f32522320c08e8ee6801b01245fa803f0049002e0048c8f01c631fc00980bd000e021c04480010016322464a800d190a08048848c91004a1c0473080b122aa321a012c01301b201245fa8007001e04f403a8ee7004900360448c950012038c63f8c8f0026018c641800d190e0d8c3278e610e0249ec916400d8026323c004806319063b9c07f804917ea021c644800d00020bcc06c8dd90b4a198c24380790e021c243d087990eda1f6c0c283030bbe326c33b862b1ba222aa031c04917ea038c63f81b500260364003800f02b6101c75b80630e0d00260718c7f191e06d400980d9017a01245fa800706be019c64380ad010e02240048c89192a081c03b8c91221232140a28ee71906056c08c414580260024000835f01c631fc061804909c24344081811d0e021c847c68c931e4e49d208ec04917ea004c06c848700f104660a28e571d6d01de056800900020d7c0718c7f036a004c06c804917ea0464645810101fa325c641848302b640cc03b4119815a00241af80e318fe06d4009804917ea04647738c8302b60ad40a2411980922fd424181190e161eec9354119809204f45fa40ad86be038c63f81b5002603640248bf500c21f3c38080ed015a04f464840ed802603640248bf500c2325c773810119063dec64540ad81c631fc0da804917ea004c06c80bd0176001c646837106fa02b4642803d090e3b22056c1ff1fed019e0718c7f191e06d400980d900922fd487f835f01c631fc64781b500260364061804917ea056c6418ee701fa322c0338c911f1a324c23e80e70002002c7aa8d5c80cf00fc09e84831d921c040058e61048500a600980d90575004e0768c93002600a426c8249193100a60768c930026038c63f81b5191e00a400781af1902023403781b7193238042ee8c9a8027047464b802901da324c0098067190e0b340248bf5056602b4648803f09063b247ae8089023102b60768c93086e03b4649846b023a325c01480ed1926004c0338c870566136c2698c9b192a1984044846f0b4a02b49268c8e827b00fc2419272823b00a40768c9300de004c0338c87059a01245fa82b300c2003c266811d0042035c1758c89010e04f474191150e0a16947bf8df3192104f608e80ed192601bc266800f0042035c178813c823b03b46498149023a325464d80ed19261334007806f029a04f48008c890bc6019c643802900260b34742874f0f1a3b8c313414d823a325404480ed19261334014806f0026019c64382cd0566003c0a69115015a0e220a6c0ed192605262d291ea815b00a40098067190e0b341598007001e02b440a413d991e06e40d58c990ace320a08ec0ed245900a60718c7f01da324c037801300922fd400792991936047464c84bb0982325c64a8e73005205a208ec0ed19263db4648928300922fd405a80ed1926004c0338c87096e120c64a811d111504261af8007001e04f493c4105800e003c09f810881db03b464b8105000e003c92e8c83029e31fc0db8567193104160768c970026019c64382cd00922fd415981050b4a0a04262925a820b03b464b801300ce321c0248bf50b5612cc408925a81db004c0338c87059a01245fa82b308fa12e42d586ea81cf01843e78e831d923b6c3808749000a01ec0a08242815b0d8c084406780260bcc0248bf500ce0bbc64d80e7192e02b482b8c92815b019c00980e7192e0b9c64482c9056601245fa848701da0954642888b015903b601e829703ea1d5403c40e780ce0b9c64482ef1936004c159804917ea197c8aa8c851d2a03b42f085e30ed2325438291bb1efe3242056c1ff002601245fa806705ce) (ReplayFast.packedGroup 6 0x481a217c4d719b110ae3038f9688331afc38b4019805a00620eec6e103b905a60c78168881f18247a544078c0e47ea1f0c3cd144d0f7e1e18c3287b7006c541439989fe318a1cac6a320fd0e2685d8f3e870b006c66140198032360a1a4c69906910df61de914c86f715748514375867644b21b8c43708810db61de9160867b328c13c431780ae10e422a430385d617e47ce43018bf23b5214fc2db053d0bfe8748dbe85cf1a24348814c85c3172c5b4428187a2411a081d00b0502040a16ec259041d0b2655c82c9156d0b6626e865485af31c41cb42d589a20092164c2c90a5e2a2c1648fc709bd0b36111811c8593158437282cd0ce62ae42a0861505921c9c55d42cd9572183455485d914f50b2e0a08ca485932a2c2aa84de858309046ec83b285770aec5f4861d17dd0aee30c861b17cd0ad65f68bf30c2e2fc2159cd1d18b10a7e26385ad1cc90a6e1e181771dad0a0e1e082c6850313441e390911f9e03fc01241c383860a6c650426582820daa130c14102a90926148820e848f0f0c0bb91208487351c689815b18910906176825a846f0bb411ac1c50805042e304810a843b122c7e3421b89f2165a0ffc5d70baa2dea0fac31b085907ce0998509229507c60bb855e83bf1b5426e8f23028e2d5a0eec6ad0ab2192c36b41db98da12ac63541cb995a34aa0e1c0930536342c14e8d148383110c23541bb818240ba0dcc0f1015106ce07b907483631ab436d41af833e014c0ce41ab80b201540d041a987820a2c79983151d31069e38c8b57076506961e5823711d1066e087817e830b014c7ad4169821e06ec0bf4155824e057c3958e2e829b110c2374149873e307a0a3c6e511a104f630184d72111001e00387af027a17642e98bd6827b1ebc09e8be0828b155c53a413d8b221ebc856411d9f96167a08cc60b05160f0416240b9826202e208ac6310db1042627d8d7e820b3fe47188dc082071b9c30783170cf903b631a8f3a81b7167c2d186910d760d6a05bc0db016e1a7434f8ae10d2e1b841fc86d881d70f3c0ce40e38df6203205bc0b701b71a6434e8baa81b30f2c1148f52817308d400240b78d3a1a6c05b8ae50c6e2e9205bc5db0d3a2d1a05ac031003e04e2059c09109aa406a058ca0f024e2af2056c6b70d76109204cc6e907923f4a03dc6e9084901e630784f080ef0a7c782834480eb18442d04073879a3ec2038c83b20f9019e0a08a6480c70cb440c406185163342024c60b0516180a01fc13721ee001201bc1bb183e043c37a40298c2208b4880402585e2407a009c3c90851003e0e28cca801b0b94336832280170f141cc40078ca231dc39e8b768007062432b84d70c050006000800b190e000c64782cf23c9000e0058c8721a200341af800b190e038c63f804917ea001c641815b000202dc00980d91916040c16882cb0006326c6448c931bb207742d285b7192a3de48509254801b038c63f804917ea001c641815b0002004c06c800d19160b2c16780031912323c649847f00f60ebc3808ed3190100360058c870002038c63f8013001a322460c80ea801b0034647800b190e038c63f804917ea001c641815b002603641d78c81028e39da006c0130202325c0058c8701c631fc0248bf5000e320c0ad8001016e02cc06c814700ea1c040d290f8801732340008013017a087464b80e318fe01245fa80071906056c05b80b301b2002c642803d1d6e1c1c3a0848703b6335a005c001059a09a464540078002004c07e8c8b059e323c1658c8905a2326c1668c87016e038c63f804917ea000c64980070e0249dc9464007802603f46458003192600041668c8724f64a2a001c001059e323c1658c8905a2326c1668c8724c2379a000c013017a00040018e3b1dcd000e00080490006004c0818007192a0cf491640078982496a001c007000202d40718c7f00260364060804917ea003c08080fd0386325c6418c9b0976000c0ad8c99190e323494990ff191d001e00080b501c631fc00980d900922fd41af8007190e0454000835f000e321c00584e1002602f40248e3b0205002e0718c7f002601245fa8c971dce040464187f11915001e1af833d192602d40718c7f002603640248bf522aa32140018c971dce0404641815b023239e404c8fff0eda001c64d80098b724062003c0130006325c0808c8b1dce320c32f880104c9000e19e8c93097612f464c8c9b0b723cd2000c001190e00240718c7f00922fd4001815b191a320c1ba825f08260e84002c3330de5000e00180670e021d440718c7f035e32040048001190e49440058c8b075e322494581f52009000e0048001190e49440058c8b01c631fc00980d900922fd403087f3006e000c01f803d1cd63244642835f00c500060248bf5000232140f9801301b2002400287011cc2090c0038751001a322c8028c89048a038c63f9251075e09040d78c80800f000464281f3000a1c0473082430012004c06c804917ea018408492510f9d00160008c8500922fd401e80e318fe004c06c80c300ea056c6418ee7027a02e48d98c908003038c63f8013017a01245fa80070002056c6418ee7004a1c0409e8c91000a1d3c3a48e530f5600a404380891912489464a402980922fd400980e318fe056c6418ee7027a324406c80611d06420c0828c991eda324c23e8f290171001600980e318fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x541cf806900be454c88d8fd500da01a400a831d127624942e4893280bf005c00a839f017a01a418780a300d6017c41f887310ba241c4568141194a04a604a88f280bf1b0c35a8803101a1df437d82af0b5a00ec0908015073e0f14094805f109104a601d81d102be0504461405f802a1ba401d812100be42bc213850907a220a44618129208e0504218832f065a057c0b081d51ff901b61188015063a0cac03686f30657172c2ea892e80db005418e8231124101a6034806d1c3905563b9905480d301a400a83c5073e1ba42b6842c80d301a470e832b00db0054036806b007620c469088c302aa38fc44d41559bc2200c3be869d00760054374832720560504823884902aa0f44009432b82920052034ce1d002a01b4034832b01be117413c432b8656084400a86e90046005c1ec81390aca479a22ec0150046005c82943d98076048400a8135065234841ce8ea111350cae036806904e90ca637483c91d1101be037835a853f05040e542178c1617fa0aac01503a207ac0aa88488307050419389fc827f471c6eb40e78786442a072c51f093d033e1148004802b1bd4067803b116201b40348831119e00541cd889b11b61aa40728ce503ae3aa46e78dd107a20bcc46f83bf11c220d40c1827481cb00ec00a88db0dea233c1e680e50dca417c2ba40e580761bd4467803b11b6173c46a406f8d26142a00ac6f5019e00ec46788311a42236c1d0869b0d6a200c6f18015024e2124037868b0d5e237c46180e511aa346c2ba40e5807636642a085451f4a2312037c03b11b61a6c35a880f0f2e200c46183390e0500f63088dea802b033c01d86f5119e0e8446d88b10d361ad440287731a4242cc46f834706560c94342880d0df620c407283290b8a203c3cb88030f7a0d7c414806d00d2017c46187030d12005403788c50a8a119c393851b08be117414f8625027e397401e8c50802b084434d803b1052017c2a085630b9e1c9c28d851911aa188c312813f08ba3afc6d48e83002a232410b867080df22c40678d2100761bd446788db07421a6c35a8803101e1e5c4028773068e0c9438186892166237c40686fb1062039441480cb017a01bc0368023002e3e9c0f78ce5027233840eb854b0a9213a40af8ce919c6058c1ec80e68e0700ec85988df116220c4036806b072e43641e888c5081647640eb85411f4e212237ac6f51c391c0611480728deb00ec37a88df21761ab446a90a70baa232237ac06d00de170430a803b116245d44ac8d0911351bce2e789188de31b848d545ad906614fc416450f826a307a157c8450a7e227a0c1c0cd017a1b8438f8183055e1b742f88f9c86c7499c29843618aca42fa121c33323b9033e458806d00d601a401d8e1d019e112c28785ad0de2339441881d7048634041b0889b06c63aa22d6cd210a1e3874289c8310a26048401d806d00d601a412190af11861a74721832711360e3483c90b307a2233c46f85ad12b1143e067844b1c3a00ec45880cb017a07440f7836111361bc42878d208de304d41e686d38a161a4c1ab45758b962322274c03b00de01b42058793100e34a435a869b119d033e45880cf0aea074470e836180d601b41c683d100763ee4461412980d601a447d40cf8aea032c05e856f0aca15b40f7883100760d84464889b019e01b403580271186050468f8d250a1204a427488bf194a3e9c255849f1a4515d603580690a26142462d8d571061144e03580690ae90d8601d889b1c3a22c40358069004e16441b091270a2607442bacc0d1061144e2878c1f1a41143e34f86b5100a1dcc0368069064e0d146088dce89d3387401d889b0d3e1ad4401877d07a2307c6908327208e20c21b0c03b1186387401d889b0d3e0334065806d1b2201ac68f83631b5a100c35a880306c201bc6da85130a1e36ec37785cb18ae1b4c2ba85c7119d079e0f384e88dd71a4c31586d585220ee2368c05b23451b3e305828b1fb20edc3488339039a1af43668fa08d9713e46ef46c38d3a1a7c45040e583b2373c07281628cf70fe408a4679811a34e2331c083011232ca32ecbc10a762e42232c69d08c919466ed850a8c9f1b847dd462d8d2a18ae28084ff0069072e65681cb195612c469a462981fa105419146178092135c7d045fb89de19e22fcc3c1051639fa2f1c3cb20cd177e73d81a28bbb05f4280811e8b730ef41d945b78a5e3f1a2d9cb3b0a7e27522d8c49b0a9d159e67880008abb4564481455194a229542e48a4e8a9f154c29a42b585760ad22a6c6e307d6004a2a1c6df20c914e61cf8d7a8a4b1a4c27d84fd239601ca286c68d0d2216fa275c0b51851139e116807489cb15540d844e18d5e155441244df8a7627da261c313079e1ae435d822d0985136e3208f7c898f135c24f44c5845a0c4c261d18910a63e2c14144c18982272429d89c6898314f429f8b12897f2c242ec8b1e897b087c1158034897728042eb8a0e8973102c3c887930ee6201c7e440b18162265a25bce91242912d625a8d510cbe35ca25ac6630cba354a253d1990a15125611685a28927420429844739d1e27fa236c641200d119e27a85450a31119634f869915d1118e3f386ab160511868af8e2685ab03fc16a43db805e0f6a1ccc68f073100e62c8803887130e243c141b380d206ca08ac6df02290036080800c88831b548ff44338b0e) (ReplayFast.packedGroup 6 0x40b4516476f81720c3c20a81bf03fe0b2c25b83270baa25ac5a0876f0a7e276a3b7c75907a2019c5a642cb873e307c1998e15045e0d8c2ea8a2d16822d3409a896b146e276c05582ca86570cac7d346f58dd21ed419983bd1c2a0e7c70c817b0dea07d60f681f48b272cfc29f89d8837f16cc05c81ff1c6e2b344028773029229dc1938347024206fa1ecc61313750d8e199839f123506fe0f590bf06c5052609a8148817302e425581bf017210542d98d050baa396c4b54361933614fc51241bf8ede02e620a851303fe0d8405c85d5096e0f642c981bf16b1164e1eb83270baa164c5a641bf9c6e200c6f188050fc21dcc0bb8019078631a42a08fa5181e304c349827d091647744818f93037e15d40d78121002a38bc16440b986c2144c00c83c306661e2c0bb80b88f170d840ff84150baa0f645ac83d723b215145a6436183fe1054121cb0b07ae090c5a98fa70a824762121c53b167504c61b08fa68173090c05c8903039a04c401c42af855e3e9a05cc17707860ccc12180b9039a240a3c3c62f1fc11e0e1e2921a8edf144c3b3476d8a7229da3b5d2410a491bfe37f87708b271a942a284f50b251da60a085451c51164e81b859323711d9e4ef853f16891d9618787598dd207ac0094415882a2b320ffc51316ce07fc5bc47578c86191406b44eb89d6465a3aac307072d1d4e8cc86508ea314fc5a144a79bbe05fc0cd84a685970254165474b8a7e2cda397c53b14490d561aa874a817b1b7c05e45138a2614fc5a1872f0a251d3e21885550b6d1cbe397853f030216cc1aa85551862172c59e45138e5e220c28989dd0e9e2752289c72f0a322334289474f8d9e172c4eb45138e5e144c1b1473b8e76276a3a4d1f10db11cbe397873b0e5e1d2429f85d516851cbe3978d050e911d3605a8ed48e97274c29d89ce8e931cbc2d9474383ae47323a0c3050622035a39fc0c105de01fc13a473b8a7e2d0239bd1990e2d12c65a184af8a7e2772255c9c50a7e2c121c0c0c301a607ba138c38104e112a625784b1095612a466444b19b6e12c46664017802e443425484b1180912be6678dc5095e36e2397c72f1f520d8c2ea873596861cce29d8b5a8e5f3ea45ac853b16811c06638911086c70d8c59d427786661c020c1c6ab030509ce128909c80a309dc139805101f201fa084c68f02111cb6139928704ed1cae39085df1dd2035a20dc0d1083515d60e2916486430c8437185748c7b19b43c545758aea18f48f047299dca1c2618d87088e4b269c4db902d133514ae295817f0682452201bc03700d71554035403787d620d41cf80371bc91b3e618855b0d9d1bae07980a884c3075c1304015802a1baa328c0150ca119e600a86788c5b0054316462b802a18aa292c0150a4912f600a84bc86db00541b6455d802a157216ac01505a9040e00a81028e47005477541f3802a07ca0d2c0150349047600a811c816700540594721802a3f02288c0150a2103b600a80ec8e3700547394717802a3fda38ac0152211004600a8010804b00540124713802a2972388c01524651c2e00a8fca8e1300547764707802a467a382c01522f51c0e00a8e708deb005450e463d802a18f21efc01507bd0f8600a83e08de70054601430d802a0c32367c015204d0cde00a83368d87005447546c1802a4862354c01513611a6e00a91ca8ce300548ac4515802a14522fac0152001178e00a8c728bbf00547d945ad802a24b22bac0151c45089e00a822681af005406b4035802a00d22a1c0151bb502f6318828b017a1b5a28cc3c305f6051c01c4513802a1b7c2aa8d2706f6477a0eac55503a90e46638839089d305847d040478aaa28e4023853488c31b7c46843f1802a0f242aa904d01be1c7c33784ef09da0fc475144218c62108222fcfc50251117600a86af104a10048ef44318c621554210c12903b63be4345842b075e28e21bbc3771465106e00a80d3237e3f0213dc39f078a0c3c114827a882b2b442ea8ad287b32c342ea8b0e817b3d2405e842a86c714ec5a9427b8bc609ec749842c86ab14fc29e8b38865f0f04367432d85161cb4024432b89f20f0c0bb8f67065617cc1db432b802a0f0c0bb85211f6a12742b481af22c10abe09a8360826300541df8177055e3e9409886ea859b0054315914f00690abe0028333077e05dc0d58fd91dad076e2aa868f0d1214c42fa812883ab304c7da85f3181d058600a8f08825315547fa40b98172009a066c01506a9032e00a82212396163431640bd8b1a455a051c09f0bf101b6303854280d7451c34586e307d606c436e83bd06c62fda034c64120ed017e30586bc807700541664027802a303c7d282870c55008e0808edc802f076c6004015802a008c1e480bd0dd207ac35e8017004e04d42ef835c804f005c00a802303d6387401d851310fd005e00a839f1a4200ec1ce889b064e387434f806900460f2437486bd03d6005c72181211f56068a011c06b002a01a400b802300be04e441890d5082a106c06580270d261b2c1da402780be01ac00a8069002e008c09c883121aa1054210841b0aca0c3c06680cb0a161b04298817f08c2009c00b91b080d716b40358015073a1b0c01d805f113600ec424902b1a4101ae00b802300be04e405e8069002a0c3c051883f10e6217444881270252000202fc015073e017c1998fd080bf)) (q (ReplayFast.packedGroup 6 0x52c32c811f0cea07146b6442d81b2183401087230cea1854216442386aa174c211442d885a174c1aa442d9c6e200c6f1842d13d644f44f9442d8a7a14fc5c342df8dca13b416f84ef0042043c1c990e485bf0a4c38c82df0ce90f4e306911f1afa00846bc80350d52150c2ce883b0d120e4c216807f0eaa0f4c0a585208eab0e4c08f839702f2094c06b442d821a043c3aa43ef8c1a447c6be80211af200d435484ed09de166c8c486510d1204341c98d8685ab29c4081c53f134d03fe3728021073a0c7480880ff10a60bc416a83ef020610b23f9cf8b1f1203cc65f4359a23e00841cd8331046216741ac8583060d1fbe7b982c28f9f00842d1859d08bb114c3854259a276096423944018d5e2f7422787ea873326bc29f8a8882771abc200855b0db503661cc813b01b2008428985d90ba61f3c4fd845d0aaa2efc29d8b8c8f9f0e6428985d901b2174c3f7439982761fcc17d813b01b21f3c3f987a51c6e200c3fe85d316920e643fd8b528ffb2e3429d8bbf0ff70ce41e187f5828e0ec23f9c7cf01b21fc42e985b28fe327ec3f7c53f17191f3e09d85190bb2172c06c87b993ae14fc59e45bf964e174c58545218e4609d225bc3bd07ca4752211ca090a7a2f2a081c31d00421aec25b8fe109a2040a07fc021073a0c742df85210846134407f81e501ae0bbc90847b78a821c9a3d2cb670f3f174c5ed417183c20f240b88637835e399c8eb45bf8dce02b433a45218dce12dc212450d8a861a5225cc4f90d2912de35d8d9488e7150c389446786e619da1c9c3f507ee035a1c8cc7110690c1e09b87f285eb0ce447c8391060d082e06b84ef1a9d040e27780d681c701748c240d98276040c07180d90416086617a8a6a841704ec31b80e301b21e7c6f088030f7a1e7425b86990dca095c105821909da19dc179857303a2373a105c6990f3e04ec35888b50c2a18ec4ac83d10f6e0ce43e7921f18e2082c1dd40e38276040c07186370726095c25b8467097218542398218897338dc40187bd1bc6148434c86b112b244f41e884bf0f6e14c42998e0518e23f6a25bc2570a821c9c30a85c109b20862233ce371006148435884670a1a16fc2e090d90d1e381429884be88cf38dc40187bd1bc61a6409d86e50042185431c863b12b244f439083d1097e13bc3db8a7501ad038e09d86370206095c3d280e308ce18542e0821909b211ce27683811a9d119e71b880d0df61a644ac83d108e612dc23389d10bb227a225bc9630bb225f2239c7270a8225641e88e37101a1bec4018de30d320d0c09d86b1116a44f42398467096e17642db89d2896f16dc4f8447388e617642db896488e716dc4c040e388e6448c25b812703ae12e41e8869d1bc2038c23347a5827618dc37286b104ae1e9431c84ed0b7e170433b868f1c0a136417985310ae607446e786990d3a02dc29d8b828f4b04ec31b8219004218ec2ef86b104ae22d437283390f7236a41e183f70d820ec42af85728433095c358850d03821702081c2570d6200841ce831d020647a40cb804f043248ac728823c8c6f095c358863718621e862df85c10b123cba3cfca730bb22a4a3ceca810bb22aba290cb1b0bb22c1a10ec541043912de5d885d916a111ce4c785d912dd119e0938e4d03ae057c192879e87272c442ec8b2c871f13e43d04219805e0cec1c787a5072507fe26681c0827704ec00341639f4e3ea4073854120622faa09dc163027612dc06cc39b01b1058e1c284670276175423985d903fe2c344b58e37101a203c09381d70df61e5c2e28dcf0816058c10c8215059e436a233c13b08ce17542ec8b4c88e72b9443444678276175423982570d6204ec2ea85d90a2607fc71b880302120ce43dc83f521b21fc42908b588733151434e8de30f7a43d42d3846682771e7409d83990fde27fa09dc3850f3a262c594839913fe075c5d68de1101e1e5c20583d1101a1bec358833904ae29141cb839b02762aac093815e8fe704bc01a47f19c0a170426b8f308f3b173c3ce839913f61fbe29f8e128fd71b8419c83f91d9e0e5c2ad8c71029e0eec017909a8fbb27c429d89e08fb70f948e9479d870a176c3ce8b488f9f0ce43e783968f3b1ac434e82570bb62c2c1cc89d503fe259c0eb83390f3a373c1e882f9072e28a43e7cc71212d1f3634785be8f6f1ac4279868f0d2634a41cb8457027614721ccc00707321ac412b87b087db1b842aa8ece87330fb412b8be3175a1ac46f088030f6e2f041cc8fa501ce150481847b797c60ce486c43ed84ae176c01087cd07920e7437481eb084e10b41e883ed07de0c6c06b81ff16921edc5a9854523b11f362ed82570d6207fc585879d07a21ee23e4cbc50f7714ec5ca47b986720b5c81d47b787321ece2a9853101be125c24d8ed48f630ce41e18f2d07f20b5a3d7c3f901cd1eae12c8d288f53014428547a787a2039a325c64d0c96035a3d2c3ef029d1e8e09680348f4343dc78d479f8276487a3cece37101e1e5c4ac87998cbe10221c2c3e5073a291206cce07045e03641df833900421ac412b8393070a033428884431a511e2e69484431afd1dbe4418355108e12ac20ac03f09f20efc0a383331b8231a483586150a8207442998fc71a9e05ec7028ed50066111c31686b3095a472478f42cb8a262d1429f851913bd06fe20a81bf01720b2c25b85d50ede) (ReplayFast.packedGroup 6 0x463c0218f69091b2ed42b9444b83d6298456e837d160214ec57683b1223242fa21ac09d1376184c29583350427176c06c8807101620042d2832719fa390440486b5008a084442c8a0b1346215c4f289451422200c406918f0426048c3be89ed0896411c0a083dd06d609143a386ed0afa116427b848d0869205681e917e90172b9440548138aaa011c25c8811875a2092404c69f0a7e40ac4bc480795ba14fc4e04801951a14fc4d9437d83d607741f5837d0a9a05bc39447ff872a2f8a295c3bd0dd21ab41f5837d00d6451c36c81c70a551e7636180da866b008406d8c4f1c8e114419a8306897f15047d38bc0813b3bcc04e4415809609d21a4cb950a7e280a155c2ab180d07b651d8c5f08fe36fa04ec09d0c1a302c8c586e503da152c31d8f9d046205e6010860d1afa302c22980d90dca462c2a5863914de18ec88f83d30a860dcc1d08349017e05e490883bb001a315c0128d4e86931b94010834887e305f41f843ff935214ec4d542198a7e14f456b41ed97fa027601086cf01b217640f683ff082a008410c81350a4a142c25f809d055e1f2204ec3cd026a1a7c35a880f0f2e45d430a91fd1ba20bcc0e8809d0ced12fe34f86b510061ef4596895f16360e5415784be843307b42ec83ff01b2105434f86b5101e1e5c37282190ffe1e747da9113172a048429d87fd17891ffe06c83a10dca00848ba91fd1ba2185417981d10cea19dc07f84ef09da1c3c0b780d684331a7c372821922263ed40908b150a7612fc3fec4f90321105620a82af09d72b6429d8aea882b2bdc3728a5f1f6a2b6429d8aeb09f205dc1d89119126d0ffe0f6802107fe1b3c2ec80d900421ff434f86b51006203c6f1879709d6272c50184150fb913ae275853f12e6396c5ca44eb8a7e2c521ffc0210d9e07b43fe869f0bb2169435a8803101e378c3be87972206390440083ff14050fc627c85170a6e154c27541ed87e2008418e8e51073e07940f680ff01ae18e427686768dcf1ffc4a143f18bb21b9c404831d0eb22a1c1e883f10a762a6a1f8c3f1100e1e72404c8090dce0c7434f86b510061df43ac83d122fe08fc72091130422048413a8ef51a59202637385d901b20c743ac8ad907a214ec57583f115ee201e8ec85410b6d1b9e2ec87fd22060c7437388070d7643f2403c69f2226048435a88030efa39041088327100227844f489430a76411c0a089f107a20dac7f18429047e3c3413a48018d3e40ac3ffc53f12e51ff62ec80d90ff726f429f8ad88eab0f5c8fe90c1121d1c9e0bb907c8d530efc4708e19038a47222a5c67504ba19cc7a785c087ff0c9c4f489a1109e272c10991751ba231a48fe8e1b099203a42a5909e85d71a6c00240ff8182095490840d98042036407f86af05d61604304840f1afa114c3548695223e150a1cbc3390d290bae07f83f901fe1b841cb83ff0d5e1d2436c825305d61c9c872439781b20e5c11180210466150c1ac439787fe036407f831f07f20e5a39fc0210a1204b408e43ff81b20ffc07f472798e242c2249c68f0aaa124c09443978dc21abc41286d90e920b94129873f0036038c75783968e33030c19146599dfe09d21ffc6e102761abc010830111ca0d261a480d680ab015402c81a2872f167c2d186910d6e1abc1cb82530e910d2639184ef10a50c061ff863f2039058e228830081ff058c07f80d906920a6c084c10906b33b046c0434984620d6214dc1970b9e458a0cbca7d0ba62ac206dc23101b5058e0b185db0b9e0364010819708a611446c08b4b06922dbc59e8e371006378c23986590b0220ec90583d3025a14ec14d8b548cb32dbc5b487ad121e44f41e88718832f058c2ed85cf01b2103c0cb865916962dbc3d689590e4e0f442a2871981ce2d5232cc0d902c6176c084831f1fe2142c10883250242450c2e2869d16a1065e06c81630bb6173c07f81970f710dd629f8974832f103c01086b10afe095c89f81091afe0c7c8528db31b620dd4018801f08d2035c32882e51d763efc0cb44738a7e275a0b1c0ff01b200840b185810c1220ec207920b1afa447c108823310d20c0423986590ba62d042e2853f0a7604844ed829b16b119665cb85c50242049c29d8a0505362f1a239c0ff08e6174c4b5447381fe03640b18021081e18246be911f060226420b1c0ff02c6174c5b88b4d16f2187471b8727100a15042a287e116b23f1c2458fa282c703fc2398599140a2e5c29d8163178d166629f8b9688e703fc06c857f021221a46bf831f08a20844875442d8dd237a2211c6111c190d661ac86bb1ea50fbe29d8b3c87a708cc111803481b700842cf80db0b061614183431f8afe1ac4010918f08a6114412c43018afe114c23942df870215ca07fc6e501b2183407f8ecd01b218346bb80ff1a3613bc0528313098633e20d2c307034903fe06c8d1b0dca183416f867d0ce603fc18f830101a613740f7857286031b943068d771afa008488f80350cfa0c7c75580d707a6052c1c98d6c85bf03643068d7d1a361b9401084ef09da447c6bc83590a861aa401a8d8106920fbc1e982110b320b7c42580d702960e4c0bc811f21ca04846b686750c2a0c0429b84230b8a2ad2211c3550ba617143938a950a8a2a7216fc0d91a3613bc276860d07a635f46bc8021223e150c6c080350d521b9476a82df0ac214c4211842d01a2))) (q (q (ReplayFast.packedGroup 6 0xa1c139436b89a2195219ac1c50d990b860b9803485ab0c4c30783cb1a1a37641148658859705ec29b42bf8a5e14d214dc3410bb9090e0e684268477155c39142378b823ad4298868b0f9908d619983bf1c0e064411a8e1883230ccc1df8e071f3a0eca0bcc3e911c1018e58a853f13950146028819100c6001c0bc8227846200843ce4179832205e4028819100c6001c11880210f3a176c0c885d3046d06460318051044e064411d8d1b0a260b2c16a85390486172c3d285bf0c3a45d2121cd1b00722d7a11dc063047618341df8fdc8477064402887b90b9616ca0c8c06300420644121860d04620f8475f86910475090e0318051044e06441e685d30bb200845c6853b177e04d4292850b02ee4692113c0d90796183c68682290626376420a82c68323174c2ec806300a200843f8860d1afa08c488f83070009018e02882430536089c031869f01b206fc15f82e10b9e2d0429d819116b10b860288227048603640df82bf0536018c34f8b3d0a762d540c8c4f905c2444c090819085c300846be911f1aee0f6c01a42bf8486089c0bcc05102f21cec29f85cf1679090e0288243044e29e42e58a770c1a33cc15f4243857e0bec12142d581b22b342e58ace84870afc68d82bf044e014406c85130596090c2e58b3b0f4a187429d8b530f6e3e9a165c05105c22d8215fc227057e18341aa8d771afa008488f83f100690afe15f85cb044e16ca15fc22700a21ee2121ca2b159e40b45af422780a217642e9822705362a9c68d85d30731089e11382430bb6174c02885d917ae2e5c06c8af90a7639045e3821109f21c9a121c5db0ba6089c11bc0510b322812113c2271a36089c2e985d900a203645788b8d19e633f429d81210ffa2efa109c60f0626130c24a822d04260b1c36f87f2844f014411382370ba600843068d77223e35f401a80510486278c29d83f113e5090e028869f20560dd211bc5d301b226fc29f8ada844f01442ec85d30fe1084e30784c483b31fbc15f417993ae173c4ed409d8d12124a031c0d9159e173c568405180a200a4028806301b23bcc0df405180c603640bc81bf013a0144118822680a302740bc806303b203640df8213074201443568fa911ae08dc811802119fa0b2c09083d119a6142c22983de846f140c8c88e4080a302740ec806301b205e40df857f07860144345869309f644ec22783b3046e0ee2028c09d04860f0c06c81d900c605e40df83a10426008467e8e410596048410883d119a6142c2298705089e0142165c69f19fa390440a8121042208fc3d4421380c6036404e8179037e15fc563853b0afa2b2a04ec1d900c603640bc81bf0afe470c04e836106aa12ac2c9873b05f21d54109427b88a200d20ecc06301b205e40df833503b1089e01086c3231d07660ec837d00c603640bc81bf03b207ac3748227079214ac121c06301b205e40df857f1002235a113c1d900c603640bc8ac70a762b2c1be81bf0afe20020ecc06301b205e40df833500c603640bc81bf0afe0d5416a81d904271d9c35681dd1025076603181790b26027406c81bf06aa1a7c0108e410d6a444c1088805100604848c787e11bc6334c22981d90ce2084c487827d07a216e2109d141043a3f5a0ecc80913b50276031809c82f307648c5823103b2462c605860d04261b942a5863b1f3a05e2109cbfd03b3018c289821301b2076401c8b6704862b320ecc0630a26084c06c81d9108e1a7c35a85b31006203c1658de30f2e1dba109c0d900c6084c01c81eb159a2cec3b6851316ce1a64889853b024242fc5a9421383b20ccc1de8e51073e38541098c1f02d23862109c333077a0c747288783073e1bd407f81e50d8218e433b41d980c616cc04e80d90e4a14fc1b0902d14e1027606c884680c7018c0148063013a176c2ec80d915e60764594821313fe262c5d6822717c63ea432e42279bba200c3de83d723b20e5425f42138a7e2e420ecc0d915e6202c374830f131609ec5558327205627fc0f5875907a22eb4033854d17c5018e113809d0bb6036421a82130afe193c1e1880b00c61ab47d48ddd10061df43de880703b214ec5d3814106d60ccc1188fe886d70e8455083271c820dac108823f00a2463a0ecc6ad16fe2e240a084f50a3614742a08457104a42941e8823f06c9018e32785a510021ffc6ee88030efa1ef440388110a762f4c5d38911179a45d41eb8dd10282188430f903f06ca07640e9806290232dfc5d083951711201e4c289788fff2c5c29d8b208c9f2b7429d8aed0afb3ea440042138bb6027421a857f04261ab40ee88130a2b14544f2853b13e9145629f853d171113962aa88108427084c11880db089714240024435844e03642ed809d0bb200845798b291bba200c3de843513fe0f0c4c58bad08960ccc09a852500e6142c70c817702e608bc5e085150ffd112e06c8af3131605045948ddd10061df4405802115560e841938e41166a411c1b5821117c60f4411f81dd0dc206c432791370e5910d66ee880f0f2e14f45e0898b03ae37442058be307a21b842724227813a00841de89bb0c2610d40f5844b066604d40398cd3033a05cc113444b886a0df406c85db013a10d422589bb0c2615fc2be8a8d100214ec55048019f4e0ec47b385530d1a3dc22bec9bb086a07ac04e8613077a1ba4295ccfd1c82048410881a3217e) (ReplayFast.packedGroup 6 0xc1c1754477826a0012238c47118ca11fc6e44471890a11dc633408f8b1e023a16fcf3523d60b7c23840c79fd6469c28b4037877e00da047c161018e023c3dc4589941e149629f8b9e806f143c01b44b59326186c4cc449981aa478c80a448182ee13fc24e853688df035472f44678d161a24224407d80fa37242408dcc884b08c408541f58182030c32b40c7831205842fb85ed018e07d2206c5890a490b96172832287b32dbc5bd85cb0b7d0e463c485db0bb22bcc8ba8b2881ff1034243847b18e903e602882b517da2cbc6e08afa81971a3c82e854280fb11ec23b8dca806f03fc3b380fb0012350c025807d017e030405d80f9006e461c1998e07183e240c1d9891b044208c4183812f0a0a14240bf82930b1a051c065849d07221acc22484570b5e0d761ae83c5884a0f621aec29f046a072c17185d7096a2cac0eb8a0085c72bfc0a08bb8853f17642ed8b9115e60a7c5d64235973e2e0456f8a3f17462c6417c87c081ff03fc1e28234856714fc4a342359c0e08c407f85a9183e142424c8e07046203fc2d48c1f0a1204bc199822f0442246c3da800908ce0bfc24491bf070e0b3430940ff8666381c110891b00120acc37288d1046a0c2c13c80ff05810ace00482b31a863d7c1998c1f06ba381c118800905c602e45878b4f13ba1d0c56942e38566307c2848333001211bc2b08cbb05fe100c79a82e301fd11be0048d43183e1424199846708de0bfc1dc81c51ed6100a159c333183e0d74703822f0462088448d8009076a1b4c15985ab0cc11b4e60f812f0f6a06ec2b28169059a08d2330c0b9161e2b4c1eb8b7a8b570ccc1d98c1f0a1211bc24cc5610e9511be60f8509025e1ed47038221060e08bc199891b0012119c17f91bf070e3f1c24b82cd17f213c2233cc1f025e1ed47038221060e0ccc48d8009087e110c7e386b30b760e1c1cf8278884b176c2ec898a878b051c0288240873f034405f8322870f05fc481435d9fd63c4c1da435b9a9a35943308d62869f2e8c29f8a128487279c29e8b8a8483251c29f897a83eb16343dc82050cad05265cc853f140d033628482aa815b11e46c6407b8c0e19f201bd22b06b900260a4839f001100b634984fb060e0d6a005c5250bde1702004c3c5001207d43b34009878a090481a834f1c0e09041e2822f044200dc13c8243005a002c1988009025e02440b080cd0d2a0e1c03d402d8dd21092004c279081e002401680bb019211bc27882ab0fdd0026005812f06620f14066833702c2112434a8009070e02b42fe4243806e09e4110822f04820f143da80cd066e05e47028499093a16ac155835482f3161c2248333049500de110822f0482103c1e2825d06120c6c01b80911c0a033419b858d093213c406b82ab0a2605e43b6825d08cd05e628984ad085e05e201bc31b06120974110822f04820f1423387b5019a0cdc2c68243066600dc3fc42438b1a11241e287dd08d2035c36986b703ca090c2b946d39efa0ccc3db44679f0a0f941c6cc7107190d8e2f983b88483381c120834f8a12307a120c363078a1e0c18e8e510fe61ed411080cd0da60d3c2b6827908ce09023f9c36307ca1e0a3f7c8cd11b2172446943d9932e175c4c6436386c608c41ec476d8d6645ca39dce0505550d5e3b6873a866f0cdc1ab45ab83ea13c22d4c1bf12d9169e2d385a90b56370a2d3cd930b4e365a3eec4f1237e1fdc26885c08f6f1edc80c4391837e12c2001c0030bfd0dde1bb83908f9b1ee46fc80030b1a08123dcc5ff0c0202440b0435d9d260d723dbd1390b6a110a3d6c03308d51ea67c681ec8f4b3114623847518851db63d6876c884b09e412084248f3b0d4c28583710d161a3c237825f22751d2e3a584870902316a3c4c7890bae2ebc5e1854517c91e265dc8bd10a8a2fca3b3d01300fe04dc1ae41f58dd207d217fc2ff0ece43ec62f4357860e0d5a3b7c14115e91db65b58b788ed71fdc2b94767a1be11d462d47559b8616ac6cb474b98be12146dc473b8f122dd2393c45302663f8a392c5df035d1c86390853f133d1c864ce853d14691c4635781288e0b13e437ac097087214da361cff30a221c4a297c21105490ffe0bb915a842700a410943d587fe14fc297414387aa050c1b446638d5a197627286948cb30f4c880409789f2025c28b46558e962742327c5631f4d19360a88c0c8c5304cc096870a8c431a2c4124219843226e230fc76b1d791876308871e82db05440a9811702d9168e37086dc834b312c3088d7d1a1e168c22981a4804f418c01345fb8dca17ea0f3c3c703cd118e34e846289cb1a34272432d87820cb22eec2e30c510f6e01883da8b7f144c5b3413b8dc204ea2ccc0850cc507ce28281f2827b04f42ff45938d3e40aa095c12b0e2115f6305922e8a97457c3824539a37e054a297c53d150914361e0850c8a57075c835452588921a2c2e1450d910e439a272c69309ca28e227ec6ad0a221432066c39f078a1a4c27e84fb0199146e1848411219513160f58d2d021e475a21ac2510869130e3f6890e82e302fc0b844bf82ee240a255c1dd0dc2369c326872087e3144425c41bd82a628cc0de842686fb0df41f844958fba14fc5c244938aaa3f1a21ac287041d09ce1398542882b1b8c1f581b087e328142e589fe87c32e4429f89fe86fb173c2ea87f086eb1a2c347916a84e7)) (q (ReplayFast.packedGroup 6 0xdc00581cb00e60ccc3da80f9041a0d4c110822f0ca21acc39b420d801601cc19983bf0f6a0024113823504ea0c2c35980ff041a3fa211acdd905b1089e160843701a214820e5c26d18362144002419b9a9e3f1c1c08fde830b222c79a8fc681774484068819a80fb0ee405d819a80e7002c03e82fb00fa002c00480f906660efc0c2863b01fe3e74039418580120ccc07c83bf046a170403e803708ee0d4c1b8800e80fb002c19987b5030a01f411483130c1e0a0c002804b00a609d4139837280fb00241df83330016061431d80ff04fa18e430a80f900a20b2c11a8f9d052630bc002918b003a00cc89c913b0d2e1b947ee84a11d8a3cac333866904ea3a4c03f85731a86150403e81cb0d8a206c3f091b70b7d072e28a81cb174501f65b282ab00f9061600583bf044e08a4189860f000a0b1c0c28676844f03e40058333077e1ed400482350b82089c7ee860d0492240c1378387033600bc00d875284df3f1c2a985610e4619da124c0d30f5a034606882930175089e2e08eb501f3002c06dc3bf028d002e07c800b0462001419983bf0012092402880db16662fcc57f899717de062415a8be91b8215ec40d87e1044e464c15e42279b82208c3cb881b0fc20f5c5f78a550bce39f413e840903ae0ee414b8299141e064c65e40f981f209ba06dc00b044e036a07cc2270015036e06d824900a20d3a06dc27b001608c400283bf00120924028826f056a036c22890710a0e0bac811869701f20a341eb85d115a50a3636388230ba21e5c18140f980a203e4860828c860725b4569852b13b90a364c98afb0a56281a06dc0db001509be0058231000a0ccc1df82490012463c014805b046a1144838826f0a0e45dc2e080c300fe0a3213dc00b044e00241248051163214fc4e642498012002c2128231000a0efc2c083330492016c918812f04f50af6114800506660efc004850d0772030418282bd03263c0a007c005045e088419983bf0f6a002434d83df02e6350c4818e67001d0b8e199800904520a2c04d83050a190926124829105b3093407f42cb9fd6240c0e483b4855f2f4429d8b9e853f162c21a426f893236c46cd82d904973f1c1c3423584aa113c07f4179828a035a07fc3b3080602ee1d981c5077102e62c38464815f1acc21d400b8016001a037c4cd23a1002e01b800b04da11dc01b800b04da00140048037001609bc136826700de01441cf804b009a3a4c428807f017e350c6d98f110b823ad428480af055602e40e585d705c502e656f8b1907ae2e8a057c3c5097602bc5f08b2b03ae0d6a057c5d70a4901be025806f079602ba037c00500960134749834d06a2214403f80bb017e3c442c382491206066c18386cb093a142418385870892115c2d7806f06ba12c2037c35d0171002e005822902f20012005c00b02f20e44037400b801200dc00583cd02f2414403782af000a08bc12f8ec70b8218543228643234a177c0b781a30abe3a1c07f81bf0e6903fe14f80fe82f304d4005406f8c3e002a00bc1011ec24674191400b802e08a40058004802f01bc00b8613077e1222005c50900de00240058017046a142c2b0824b073e11fc238817905572cac57a83d717c9092e01b812f06a20d340048e05060508d6345868f09f637b41ba84d10b7901be004800b002e0e7c11a822908960aac702823504520f2c0378505026e00dc1a69071001600243da824b0a2209d421a82f3060e11a43a082cb0f1216a42eb8b3315fe43145f945a9a38a2f0a11ac017046a14241c8c03700120efc19980050442097c21b8f8d072110de06a846f21950a3621b80090f6a0bac125851108d6083c146871904e908d601b80090016005c1cf82ab0f3a08d4002439f8b522ddc4ee8b0f16f62b4c5b98619109908d600b8505025e00dc1a98333077e002415585af049609d4309839f0d7a0e1c2b18236802f08d400b803700120efc1998f4f0b76001412f85c1091217c423f83b28b77142400b44c184a209d211ac00b046a12c2147c1c302b22fea11ac03706660efc00b800b00121424002822f04be3b1c2e08235076617c421786bd0ac63f1c07f4235a392315c0e2851701ff1e2407f401780120efc1998235051e005a232c25104910a3e244856108fe46fc1da83b30d9617cc2858531033508d619987b50b0e08a404d8fa105160c444438756802f002c258803706ee0ccc1df858700120aac22b879d1c0a3fa42da85bb0c0a17f413a86eb051e1adc1798dfd0ae6150423282350396005c171815b09c635aa232c99912ba43144b0439199b61aa20bcc5d716662bfc1eb8bf28017002c0048051006e02e43da83bf06660014110822f04be194476385c102f212242b091b50bde0c0e7e385ec82f300dc002825f0b8218541148333077e1194004805102f20ecc18185f10d7a158c7e3829f8bb6176407f839117c505e635a880f0f2e0f448e48c57038a145c260400b8a1200dc1a6800900a204bc09b835101721ed4005825105d6150c0bc824b093a17b4155400b806e0d340048051025e05441a883530b0e09d412482eb053e0404244901700150a7e05c805105561edc7028fa122520a7c1e245eda37e0e1a2dfca0d0b5714fc5cd42e385c6265a28acbbd0b562662260c7210a2a454426045ab82822c0a242c995132e18644cc447f9a8611bc27842eb8f6a) (q (ReplayFast.packedGroup 6 0x175415542df85ba172c54442dd8bb2172c0df805100f60b5c23942d98b960e6216bc6e5057a101c317825d0959092628580591e4204e2070cf2b22d101ee00280d901c2089c0338a8713c22b642c9897280cf001406c853f044e038403d8051135a26f44f4849500ce0d24124843106f9019e11380e1064e0f5c03386e680f701ec11380e100c50b56357867a859b3e7c71e809a81c3036407042cb89f2027432e40e181c2089c14c40e180f6014430380210b96176407082cb167a0e245a242cb8bb2172c02886e5000a2cf466882bd160a2b1c538828b05e6438c50b40e18bb21b9400280510596334415e827d05160bcc081835506c213e407042cb8bb2172c23942c183ae253a15ec60720b50aae0028a8d15120a7e303878680f7036403d822705320a7c2ed81be853f089c1f042998bb206fa146c00507a901ee3748227063a0084028860700da01ec33a84ef09da1854317863501ae0794146829787b217643cf428d92b20f4485a427b8dc23d0213bc58b04ed00ae00e802a8323162c0c8420b811a082a0f9c12d03e509de19f843484e704cc39f403b8d5e1ec2015c02b0075094e2c3846c8493003c24a42358c821bc20dcc0931a5905e682587b302f100fe145857d01f208d400d801f1fc606e4348803f1fb106e60248617093d066e305828b1f42221c3ab8002815336f441781b91d8a02a47f1819a8487411427c871284630f0c5ee422f8dc21b5c7ba857284530ce416b83b484430f0c05f81e302de3da40cf41cb8aa6126c7e341bb82fa1c120d9c68f0c52142a0d2c1eb079218da0cdc6e90919064619d82dc830f0ce41de83e5126a113c0e54185a2b61c1403a417f82e646920b4c3c30e3d04f621683c302ee120438f86d1002a05142ae413783ba190435684db02524222097c6e906423d042ad863c823b18244dd410d851604f207cc57d00ae046206dc5811a8a15f2068c2910752047c01a40bd8a061fe205dc615189902e6385862c814b134426786dc80fb0a2c13980bc807f221c0bf402d8c92191c06b400f89f20274331400b881e0142002c02d077e0ccc002839b0d62095c8348e39021a2eea002c005026a00b400586ad000a003c19987b5005a00fc09783f0801f00b43da83bf0666002c0028137025e13f4110829f00fa0a448958507231e1b3c8d74005805a002c3568333077e1ed460f8005044208a4007825f1c3202940b9869b0e2e110c6fb840c814b00140058c1f005a003c00282310452034460f40739ec21b72016c0730a1e00b201bc1ed0a2500b606d80731c0e0ccc48d80bb077e38640be80a5006e02e407c8c1f0f6a1a6c118802d0012001c1fa86c1030a0f44284819b08ce122c1a785bf21da052206dc3bf028e01cc703802d0462162488e85c9029102be25a8996814b01cc199891b1c0e08c460f83bf045e08843da8337017618ac00486e1014a1c7c04e8555015e0dec16f85090c26144c24b80db07f6082c3608dff05fd036e0c8863f0db902ee03983331c0e088448d8c1f077e02ec1188147000d033e26b86d68157090c29f84de80e701cc09a80cf000a01cc055839b001615540ba83cd20a20884117862b0a621c547f140cd99be433a055c073079a4144002822f1dae05cc34d823106ee0e6c005802d0c3e0dc42898439000e036c28c8b93175e26345ef8bd917860a3422d848f1a5d01ce06680730156001a066c07304520692055c39b05a901ce0558073069a0d441a98187023a0e6c004800b08c21b7c35e84f90aaa28e47e382df0a26033471688510cde3b5413a8033058103360dd87031d260332055c00900e60d4c1a8834d0f6a0e6c03e8dd902d228dc0168187023a02ac0058277017600cc25285131e5606cc4c985cd131906ce12981b3172617345cc41b38366113412485cd140d09260eb8d69196e340c60e80950fa506ce5008a4f051a09220b4c07d070205a41da85e3036609d213bc39b08c2002a039c187023a0e6c005800500e603461df8333000a386411080d1045e1ed413d8276850714ec4c3427b86ee1ed41cd800b1fc609ec21c849284ef1d4c0bf42738d1210aa0c3c39b001604741398351030d04761cd800b04ee0d4414191af005a09dc09b812f06a60a5c822811c852f218408ec50902390a363b78bae850709dc1a9883b000d09ee002829b0d3509de13980068157400c3758e69015202ac13a80c1003a096a139c231000909be2848ca684a7288c4e68ac516622c6458e8b23012a05042478caa849717fc300858d093d092604a81d7193908d62be8053023100b60168231044f20ec028420d8ace33ba0efc6b104ae22d20cdcdf70336077c13741cb871a0ed20d3c0ed0bfd03e61fb88c0805b036401640b986620efc703822101a206441298a98805b00b428783bf0666002c0168e070442002402887b5045e029460f807d0dc204bc18385430e3e13f40b085f3015f142416f8448805b014406d8051000e0ccc1df87b50736002c3568587001e02e40168694814b155476c82cc80e709a4036400f84be10ca005c00f04ee003c1148005077e002c3078313058e014c1718073014a28842fd400f81f201cc19981350c3e02bc00740f980e600240e580f906660efc0d380d3086e135c26e802f0495072e0398333077e1ed400580370012072c10682310c1a20ec88f8226841b) (ReplayFast.packedGroup 6 0x9400340f187420cf2012c06b0aaa1b8402e802501fa01cc1e090dc80e70b9403940258aaa3f1c2aa80250dc21b7403581290d1628e41d78e9f184a05dc1c0402580ba413426b882706fe177c329849d004a03dc07881a7044e41342aa8306834f155482c8ed9000a01ac063904d07a609040d38a23143e286c52182611349009682685550cf200943108a3886ff135c3248c2886f3173c2e9839085531b8c18790b6805b00b42744279842201ea101c00501d9073e37190b6829713e42998fe321ee3882076c957029603b44aa414b80ba25444ab80510baa172c4aa837912a5047e1d280ce81db176c4a6405d80ba13e410185310aa6155c6d186e50e46158442940dd82fa025a065cc3702ae308a02ec60d19e602ac02e8050817b001453f406d8b06168202ec0bd00ba18343728675246219f403685810b3630ac46882030c06367c1d183a70752032c34a811f09de03b403686b30ada073c06e838b06fe09e208fc6e50c1a3b7c02ec20300b902f62c0860d188220ea02ed231189a18cc3918407189a18342c0883b0c060aa40028631107618342c0859b00ba367c9188d7d1fba140c28487070ce20ea408f814b01790fc61f490b482db28dc8d6816c87971d5c6764079833e06bc07a807883e307340f841d5845a036a024c5810092089411c8f33093a00d20cbc0d903aa0f2c0cb8abe879719fc55081d5044e43dc1e589bb079b182402843cb94c2223c536805122ea0f5c30485810c2a47642ff8a9f0a82080476c803483ab19fc55084f9155603645308051019e0aac5368ddd1006378c0ea8abf18d215047d2419780a2065c3048137081d064e029810f032604e21bcc58703be0b5c75f837712a10d8e019801f047908363ea820c85870284161434f87ae430a19bc5df0577155409482f11049029e37190ee80f301e4053404d809a001409c421b871a390205cc1770516086a03ac3cf02ee0ce418a83b907b6456c14380b904721b4403a41d985f243320a4cc5d03b103ce079814884370cbc60740f38796086c19b83d101e62cbc82780e70d262bec8f783d717d9086e19b834305760f341e186e520be2f641bc834f17da2e641b1821b10390aee0798b2f17d20aec52882f908121e3c6f1834f17da2e641b1c53b17920d8c7d3434f973214ec7d48bc885772e64079853b179205dc0988fa71f523d9c5d981210a820cbc5f6848b0d4e2f9c15d834f20e6206c34190bc87c31adc1e7809f244e35521e6c6e50c1e37ac0a443c589ea46f219bc3cd179103ce0a483cb17320e9457d832713260cdc09083470ee21df45d983a515f60c9c82383d1078a03ca19bc131066d0f661ce8930879b14ec5cc43cb800a2aca079c1eb07921d640cf80f3035e3d8a1e2c177066f14ec5e4428f8d461864887424d94b22a02104c24d041203fa106c3371559069e14781a704190efe00e91da8777004426e8572874b0ce491f8186873f2e645cf8d9917450e6e0998542873307342fa439196ee03640df805110760844568869f0d6a20143b98ff90721036e18a80da8723001453e4387a01e2db2084c10916960e1c5a685cf169d0e261168226870f0e1c5a48d1b0ca90e1e0848b4b0b962d3a084c109070e2d345a485d5169d0e1e1c4862f070d04260848b4f15920014113917914e50e261c38389169a101c1018389169a2d3c5a4839106ef0ddc155439187122d340ef838687132d3c1c485d516910e2689f800514e62d3c5648327071220143b98345071b08441134389870e2d3c6268e051b3a1ab471b8b50870f01445a743678d4a130c1b3436f86de0e821bec239044a00d2183ced907a508ee33883ba8407080c048860d0dca214c3398eab09ae4204870859d2112017411d852d060e353a11dc23b0a66088c31542038c1a0e1c41d82230c1a0e1c207883b099642241be851702fa1c5208dc6950406046c38a43879daa46ec5ce437d812216041be86e5109616b21bec4cb081e155c844430ba47a0c2a1bbc05106eb181c67943739fb21a4402441d58dc207521b8c2151e8d0d460e081ff06e107966758c3902b2341a0c3c39d03ca108c0c3433ba44625220f2c3e503ca0e7437487da83cb0794374839d01320dcc3848f8506a20cea1b9c6e9073a44ca1b8c4d90ae50d8e2a0834e83230a1c0c843618d1e35142a1435d88b635c21adc6090859061e4dd8609030d042e108810a80071604001435388ba06ca190cc5d0f990c4e0c98e7e853b15e430c9072834f00042b3829d19e9066e19c83130c1e17e47cf8fd90516027c1fb8353034d028e19c8f9f06423f641fa835303360c4405143538b1a05cc0b084bd014204621a8c1cb094d0d3e20c86c8869b04cc368850a85bb122c16e433b87ca3e640c34337957a1724559433186723e7a191cd891b1611f43d2432186720fe47cf405980b208f217ac6af07f20bd2185c3390d850c1e07e8678853305cc1dc40cf855601441e481470b220a62059c0b3019d059e0b3830c802b05dc7d281af00290c0e75683a503390bae098817709023d9c099867106c50b8e0e3841a82f313e40bc42df83d6153216ec5411f010b661e882348583185467642ab8b22001415582dd00f608442ea82c11c822b72160c5d90b96014416b8b3c85570b741558a6914b626a416c83d5001e2a441608dd085570b7416f85a500a2))))) (q (q (q (ReplayFast.packedGroup 6 0x8cc002820a8467009c06788050eba020c04382a5042208cc123875d010e020c1528211004e033c3b9807b044e0f244538e2f02ee04840f5819c848f009c113890c8467009c29d822711cd082e01380cf100a1d740418087111214bc113802684070e9403b408f823e009a03bc1e5011e22640138083010e080c43380771176063c3af838d0549080e0138051041622ec45980250405082e0138051055622cc05c82038a7622da0f2c0d9004d0216028802680ef020c04391ce804f079410580850ec21e543ad87df00ee22f401388750112021c007893f040624f417c8fd712723c5c1954203810a1d6c1e187df00ba249c7cd814712710216013887500ee22f404180871f5e24f402e8927120a080a013c077010a020c043820b001e05dc05c893f1272009c657859905f624f421786191969009e03b820b017224e411987e5103e003c49f83c1117a0204050809f004e15042a9855718d2035c4578285220908ce1e08089010e3e6c493805d0c2224f47eb871f127d08be1938768843f05bc3a0409b9fb20a2c1a083b707fa00b2047c00510f900ce04f80a1017205bc0b9828b01360f2c019808f0641085e29d886c80ef01dc0f2c1e510bd01de10b8077054224e20b3c60b0516059a03bc21700ee0f44044808707d60f9449f88af0d4a352c86b893c842f21d410b893900ee0f440448083010e0014449821f124e017449e82330eb60a8c1798329073a22bc48486ab1a9608ba119c21f124e017449e8089010e1f7c7eb822f87d624fa10fc083010e240210bc8750106021c1ad8927000a0e9444991cf115d01de1018759061e21d410b893f01321d6417980890106021c1ce831d115e24f41938077054608543ad89270fbe0d6c7eb8938842f003c105c9150a7623d2101c0051125079629f88f481df03bc18b8715023103be145860b065a0dcc19a860080eb01d453f407f9d2601fc077819e819b03340f240338066182c2c7828903b507d601a8671241d02b619187a5090602b20edc5ff098e180a0e2c1e1002506ee3f38463177905662e485cd072105266818c3502b2339a001c581042e000c0fa8148834f0f3c02f4195800a0e820c7ce25031b0e347fc416b82d625a40c7818d07220014076819512b60b5403a4195800a05ac4b4818f009220ec10880ed1c8225b20c7c96d031a0e4406c8376831b080c4b6818d0baa01220c6c96d071a25b406c8e4112b505ae2f0805112d905363eb837082971a7c8c64025a46200920a1c3cf058504e62c587aa8253087c13b402b805e00aa08dc1971579034633880d08227105c28d410d8d5e1faa07ec60b0219023e2c3808e81ef1aac0a140b38eba3a7c13e8dd6813b0e34866407580d6012404e8075016503c61e18cc505c2448203ac33901ee0f0c66280fd168603c429d8b5b02ee1bd4345807481e32d0c19c80f081fb0ce407b83c3198a0d0c1138389044638640b9870681ef12c4113823304460d540dd8451208a00d2059c049016601aa078c53b07622d6a059c09d067202cc2cf859b042208cc11186bb198a042407886a70ca204841a585c50eee1dc45bd8b7301e61f948d440f18d62095c3c540b3813a0ce42c2805d0166089c8548b430a762d6c12384ae816715fc04e818906ae1a2419c822d016603c46d280d904ba03cc173875481e309a412f80d901e605346c740b3872203c41ce80b281e32e3c059c0d9014f2c3c17c8a2e813b017406c8b7b014e0e445a1840f016628bc04e8108816718249188581004a0432053c615227e0e1a04ec3a5161e0be435190c307a214fc29d89dd01ce2d6a035c049009b211c569800b00a22b1c304889d0a7604f456540498b6601241e18b651fba181c0284049809206fc5b2404981b22d92023c57b2091010635680a6804b012406d4023808205ac0c64017864e22e4717400f801e001401180251c5a011c00b806b209a1554026813b0d5e138400882bb013a035c07d84f90a2e3f1c7f184b902360dbc138404d80d600140118017004a38b482685550742013417780b31fc600446f78ca2809b009471680170aaa0134059c0bf0a2e3f1c7f181c523763be484a404d800a01ac1d08023004a38b4023904d0022013468b80d6809b008c00b80251c5a155415d86490d1614c48dd850a8047155437086dd07f6155437086dd0e2201ac094868b14720ebc3448005074214c4445904d004a38b402381c50046169c07980510bfe1aec10b804d002e1cb439580e10295008e01182ed0e3603ec19e404d8aaa1b8436e81290d1628e41d78531004a38b402380171d3e3092023c5550996134422f401789f21b8400b80470aaa14c42f790b9009a0094716904d06f6004432483ed10a2044c28481390296007412d8274802f155403580470842076c27280251c5a2144370871102521b74002868b14720ebc2ff82170d760fec00b80f0808f01340128e2d01ee04a426880b3008d03de71685550d1614c4002874c816700942aa86e10db60aec09481c50416194a026cd27004a38b42aa82bb0252134427c8531147205140ca820b045e17bc38f4025a09a15543708025009a07a40c78a390a6a1a2c15d80b3066d01362aa82cb0d1614c4445802507da0014089804d00d615b41d0850902960bfc01b822702122b4c53f896d13ba0984587402587da0094002874e804b) (ReplayFast.packedGroup 6 0x1d4090853b02622d6a03ac15903560e44053859116860d0c0b380ed0a761e445ad8773001e38bc03a416787a22d0c3a889dd02b22c3c0b387711bc614ec5ad8fa701ce003c2a08ad318d22dea0b3c75113ba16445a183431c5e2b4c03a87af0e650566258800914fe06ac1c88e2b15a60c9c10c83d107d62dec352816b02b22dcc487881d0f02059a0acc00914fe0564517816b04320f447158ad3064e0d6c0248ffb0ee21df40b3d047021105667158ad304321ba40d5803d0092056414a83eb16f61a940d583d1001229fc193839111ba03cc0b38b730c320d9c6a481f705a63a3413f416782ce161c30b42198eb20c6c18781a502ee1cd20d5c1ab0092146425841ab9a3612c2020c0410091026e0d5823c811b0cfc36a402d85160f0c3058219058a17e4188822b005a0dcc048809a805b0a2c1e1860b04320b1411585f90622023401642198786022c04f80a1013600b60b9816f0059085e304816884171dc47fc4203839e07960f58087001e02aa0dcc3d51c820862043c087079a06e20e2c0b519a506e61de871e825f1b6c26e86d8810f06e40f5904b0dc607941f981c50ab604bc04341e5837207561f5809383d6412c37187590026156404941b9874a003c0678494836b142476b40138e52004a0adcc751a66056c6b741a98a12193209ecdc118d213241eb83270f2e1dec37e840908163fe470d80e9035a04f20c8c693120501b6228806c831b13ec785418586c208940c84025804a3c9209ec02521e504960129082821700943764107804a1c7207ecc0d00e103b62048b0e802300442e040af804602b405740dba05a2bb2057c39100ba144a056cb5b0046196c289805106f218245aa80a589b63814906409785e64702033cf950f25008e5ae8023164a2f542ed80510ba62f4c14f8bca804700145528bd5131202dc35a8805101a203c39c87730df61e5c04b89f920aa075c09381251b9e057c20585c5036a0b3c10883e300ce1e14398870d0045025e5ea8097178a346c2ed8bd2812f17645ea40958d0a2082049c6dd002215ca047c3c907d205bc1f8819d033e409462940899f4e0aba043c0df010b1ba40f58013020202942784083801e2f9203bca0f141a1864509407192f60acc0428077020e13e40bb807080ef041c0bb810700ee25841e484f9131a07ac0428083000a067c04b87050a6e14cc21f856102d6012c05685d70676435c4cb4085810a1f643bd808e810b02144c68083132a0844806897b089a25b2042c21100ee258402e8997010e04840478e250112252412081b90109023e00280ed042201dc4b08ff9074a2572043c211000a03b46b3807712c2021c1e3861100ee37d44b0408980ee108c4b0408780ba265c108807712c225244bd8241085a07ac0428093240a05dc141408580ee25840f5881d0ebe020c4ca82a5054e09f41798935039e1d644ae899907a24602041c97b0566020c35d884105d6041a041c07712c214fc216894680ef041c03b800f13310206909821d0d8901de040898d00ee265c2eb896c810301dc1208177132e020417c894903aa08b40c24081848225fc3518077000a03b442080810c12020c4ae813d02164332041c24100ee25fc3518081090205dc2d8858107861afc42080e707a20fd486185df015e06bc1214081932e1afc4ca8485211e25743d390c280ef01744c6897b0a7e14644a34027951e26d404a8a1a804b009c06c8024808333cc15540258082009440280271bc2228a020c025100a37740134025804e036401280270d6a009c34f869d114500960028077004a1d7402080270106021c44088631f5e22346798279054901de01288031bc600141e080850516182c02080271fba1c7c442811b112e1a7412e83d107ae0cc443d40258ee61d740418087004a01dc0408211069604847f182a50111020603b8025004e1d740418087044e01ec0408247120a022610b886a81030f0c04280811fc605dc2408133025a19c436a803480ef009402080270eba021420280810106021c03b822700f60f0c044890510d6172c29d84b310da161c0bb84811f4e1b4433882431976003c25f40898eba02140208083010e21bc7d78375124501de3b9875d04223fe40f2823310c9009604287730082009c1e0860b080a020401280b90d7a01ec10890f7068a0c947ec8f9f02fa13a406c8334804b010440787970ee602140128211059a1a4c1928691068e03f48834025810a1dcc01380250782182c7fc82470baa01dc7ee88ec80ef009c06c853b1149009606d8211068a0c9401281a88083009c03b8203019e01040448de111fd022603b83bd004e0f346fa404180ee2014020818d0416097c3f08089010e435c04783bd206a239c48e85e90bd614fc30a857b109e12cc7b383b11d6a410212fc027048e12dc0674247921a14ec473420b804e047c491418d800a20143b983a517fa009c446818d1155010603b8203100a082c0208027019e091c150891c84bb1b1c69e8615243a12ca001c28b0005091e0138389041501061e38027019e1f8404480871fae45b418c84b30c2a010449586e921b9082e01380cf100a1f84044808704163f5c8b683190966185412380411255091e013822704221f8418c8615010e45b425980891fae091c0208878848f1d74119c083010e0a92105c027019e082c43889ba8417)) (q (ReplayFast.packedGroup 6 0x532030cb1d001703640054051801e0072027c6ab04c9009654b812713dd002e030800b009e018c002800917fe0714111854300a21604304840f004a003c38f81db230e142406840258016002403090132456014420780fb000a018c0e28bff07a600942b98509234e0a6c5da402580120184005826b04da404c9158025009e088c0028063038a350c10886b9025606e2012c6e91f79002e0048051023a00240028063038a0184108800b21ee06e2005c00900c2014491885810c12002c0ca802500ca076c063829b07a5019691886710b02182403380410402150c34a807b02a6034438f84890d6601940f6407b8082034c8df87a880cf19447f1820103b5002e284800a80cb11ac2da84d31899018e031800900a248c403080050016114c0328707025a02ca032c5710011002e005800880c70e240044061844e0022029c05303260db2012c05d001301042ec8009004a0104561805100c60f0c0a385db165100960128061001e13aa030c009008200940318051001e00741e184610a76176c5c84025801200140328063004a2abc67e812102621f22012c0650012018c002806100a20dd402080250bb62932012c1810082176c0cb891f1bba0c9c1eb88051006203c3b98de30efa1e5c09e8dc118d2052c8fe840b0c46189475281b705ee0092032c0510ff60f0c076814715e50186004806100c61fea030c00900a2010403288031bc61ef40308af715c602e400e8817227a0b045784061800a014402085db0ba6019c14b806117c5019e0328803101e378c09e82fb032d00260678087001200743dd8009019e38dc033801d10061ef429d8b7d072a25ca033c0cf09d5019671b8c7a801313e4004806500ce01ec070824880cf26ec1de904505d60142032c2a100a1008e30c82c8803b008c00e805106ea019202fc2570d6208a2011c01d00a20074002809300be2f0455080231492036406d402380be244c03280a3003a017c0498bc10b96019402f801d010a182c1e7871f00462bb45908bc719da18548ba405f803a024c04280d90baa176c58f8aeb015e1a7c1eb805f148e019c8a8405f803a036404985d515d6001454d8085163e176c057869f07ae02b471781210d7e173c5df8021013a01941e7805f07c20f2c2ba80bc813b024c0028085003a08442ea85db163e02bc00e869901b217545758a9b07ae02b47fc4093810a007404980ed1641024e00e809d0126036457640b38786088c669865102fe0f4a04ec01d000a027405785db0166007204ec01d000a0274059c21b154102761eb801d0d3e0e2400280b7013a28648a8834f044e1e4430a8211016502de00e8389000a0be450c818f103a197c6e0408581e202dc00e80650792021408f8bbf0b9e40d45e040f1803a014400e8385019e02dc14f80ed178102de032835b0109024e076801c810b014400e4073889a010200ec065003a2f0c28c8bd1003a2f0c015c5d70081007602e8bd1003a00a4078401d80ba019400e802b07d60794042806504f6024a015c02b15de292c00e8b8b00ba2f4435f80af09c601941e18b2305f21b845d4816d00e206540a08d251a3204042b08072805700740328217224a019200ec05d17a2292c0328023016e2f3c30c801d005638ac59182f921861a8c5d4402b80ba2f4400e8023016e2f3c57786a5121e20743c08071000a2a8c193904717510076032891707a203dc0f5801d0d220cfc37483c322ce167c229845107bd007603280b707a203dc0f580990eb210b41e18113003a3eac0d18509005503de1e8912f00ca0ce481d805d17a21c04078c0f301d3174402040b780ba2f440208075149601745e8800515461824011891700ca44041118211081e058c57781d9085a2c8a052c3c303c236ba034c4e30081019603289410a7e25c4032c041015601941468127016e09e42e2406580ca27dc2ec85db00a227c44fa82d7107501964fb85d313e5018e1af82ab00c603c41af82ab00ca0d2402880e9000a1ab4320920d014a1adc30580690db201ec26c8363071e094c1d581c0814b014405280e986be0aac3f840658dee03c41eb80510bc237748ba91d91ba2200c32f82d1035a1324074877d0c4e1e343e58107024a01941b240f18ba60102076c5db008102f6028828b0c160f041db8119006601ea056c7710ee6378c3c887990d8d029e2c081b30b06161422980f080eb17442ed80f2809b0f5c3bf87911036386c82380f7081231a46e082db01d21524012400387820c540014049828246843f68b3480830124028804d0082012406c81be80d7012c7df81a280830134024860700d60102026c04d00d70364024404d80ba00143048049072201ac0268075044e08440058379014e1afc007813707de02b2053c69f0d6a1014402880f0ee61e5c7fc824d22a101d6024800500d601341c88227042201d41168a151462041432f90cc80eb012411386bf001e02bc116872e80d701240028075100a1dcc2c8806b044e08447fc8a6714e20d6c0814075809216446ee806a809302f45a1873300ea144c5bd80490ea227740ac8b0f03560e440848a2f014e08540ec8ad3078605dc19c80e707720f4413e813f01d9042603a851316f601240d583910ea227740ac81090d4602e47d38f6716e61504245829c80eb01d45a1875113ba14ec5ad864f007901d65a1875113ba) (ReplayFast.packedGroup 6 0x1ba41de904707a201340af81d1031610a4000830f015101361de86e9007e14fc00281db00e2049c05580db016a0efc08880530256016c8c7815f0082002c0e8818b0852327c18e830f0bae087201fc005010202bc05584f901b600fc07b83391fe2025a022c3d10d620ce41cb8701248d00fe0828081015e040c055808501b6013408f86e900e2050483d83bd007e0f441ee80450eee1f9403b80b5077e0444095805b231e025e041804080ef020405780ab1fc601dc020404582060214055807102820c9c35181f701b616941a28347008a04840918fe30082025c3bf87bf009e07e41228747021613dc05c4097809a047c1de86e920f6020405787e100ef01dc041c5d7001501de04081030156003c042845108a618242a5801300ee09f42f385e90d02122c8ae91ec807f0414026811f0dd2040c04280ab06be0204038907b0282031c19380af0d4641148238e290efe1bf42a0877310463f1c28b8345068e243c0bd82110242004c7f181cb007e18242f983170e12070c0d5404d864e0204057810303ee02ac04283d7009a1dcc1a28347042204847f180710092020c00982f901f206aa026c3d70f2201342054081836602ac27c80db1de606ac0028105010203dc193805d0016085437285970ebe01cc3e2801319a2025c15e408181563bcc0d5805d00160014082821501b6021408186a303661ac412b81df002601cc80687d1010218543d085b68103378c3ef808081b7036402e8075015d036607980e7001501d603a8040815f06b429f81b8810b02ac007811d0a7e053203ec00f003a024c0e284f51d4e285c00281db042e0174005807d002615e436f8f1503ca0c0409d810d05ea100476782630d7616b433e407d810a003c03e40858c62181c049800f003a017400580051fba076c0e282d5142e13d40f28215010a239408a83a30495021635680f30aee082a03fc1db042a285a03cc3410531004e042807f002601e4109818480f305e432d808500fe18447e1856300fe021406d8005059218447e180411f8e3814009819b01da063c06c810700e2075c3ba856f02fe01e4079821903120d72009c07f010a346c0c280410ba2004a03fc1c1010a0f0403f81fb030901fe00580ed010a14fc0cd83c10a76007427c83db028a01c40a7813102ee3e9c0998705015e1594020807f032a113447d40af8a7e066c29d801d0cb602ba059cfa70039021607881c102da03b40c78229030a0be406c8107010a10243c987950f1e1e0437c8de31a7a03cc115800b0082138c33280050c2a0b2489f817f0a760c9c8628e1b003a1504059422b845200ac0c24085838203b40c780d9020e0f441eb817f0672413c042422981e2346c28c800a802700a4079400b8016004a012c00b0049089e0058550804f002c01340898016022207ec00b01f901de005807680e3002c03841bb801606ea079c00b01e50896005839e843b002c34340ab801602aa10dc00b0a2902c600580b08433002c15a4217801623da100c00b112907de005885a83e3002c5dc41ed80162b9a0f3c00b152d07960058ade83b7002c54741c580162e020e0c00b173506fe0058b188373002c5cf41b7801623c20d9c00b13cd06b60058a0e8357002c4d2419b801628320cbc00b14c5063e0058b30830b002c5f7417f80162bf20bcc00b176d05d60058a5482e3002c511416d8016294a0b5c00b14ad059e005887682b3002c5f9414d80162e8a0a5c00b177904fe0058b02827b002c56041378016287a092c00b15fd047e00589cc823b002c50941138016290a084c00b1435041e0058bf0820b002c4da4103801627ba07bc00b138503b6076800901e3002c2df40ed801603b450680f100ba146400940f180162e6c042800b01da28342168613077a05dc7d381311ece1c9c03f87050ac21cec02040ed801616aa073c5cd0081038678380d681b7002c6af40d98016003c6af40d58a1234b2068c00b15fa2bfc30c8b028047002c56080230235033e299801c817b05d400e40b988b2147205bc4f9003902be19c80af0d62001a01dc3c30075028e0cd80a2816708fc11b40af87fe12e204ec5310039021e28b801c80771c7c3708bdd07f200ec22785f1210d0026211830f03d6073c0f586e907b200240098041010e035406181791de6007429d85d7173d021e0f586e907b200240098041061e1d6404381e721ae07c42eb8088810f0c3c3ac904b0619004e00985a8810738cc823401583ca0aa2009d11d01062ebc0098b2b0d4600541e883d701ce2bd200ac3c302ee24a40438541181e3e9434983b505d202742d885df00290276609848b181e09f40bb800517be0afc6a58be0810f24a41e1817700262cac0028aad0d92206c41187730fc21e5c205840903a206740cf81211c5e0d1c57a8683064a039c1dc827d010e0e4c2d8854f198e2f7a043c3c300262cac04f8a4f05f21fd45f04013800a10140438b2b013a2ab457a832700e205c40098347024204c2009caf5064e07ac37487710efa13e43d98baf0502004a056c02f0ea5021e202809d15ea1ba4150800517be2ab41938ef3010e2f845f286a50eca0f44487881d0f020da44c68141175d02761d28b2a8127003c042408787d60f040f28b62810b14ec00e407b850e35d203ccc3f067206147f840679b7636dc2938d3a80cb1aec03c4063842a))) (q (q (ReplayFast.packedGroup 6 0x469c0388005032e050400b810d00fa004401380a904de000200bc01f000a005c011805105be0112011c005002e011c1ce8197009e007c038800f03d60f243ac830306b610b4011844103d6076c29d80c90172079c020806522dd005e007804f008e0e7400f807103d60f243ac830306b6005c0e781ed06b615040088e2f0ee2378c0a58013233607c200bc75907a2004400b87590882412c1e481eb030204940f2809301a214ec06480b9061a067c77a80f500d231f469b8d41083e35ca027c01f0406013a029c05109ea0c9c71786ab0ee21df42bb86ef208e03cc2bc805a809f0014023839d0a8201c402783d100a604f40cb809503cd014e007842d0c260ef4023804f08260c0c1e8839d0a82004402981e5029a1a9437f8e2e80a70ef4023839d0a82001403880110a7602e40ce808d00b2014c0b58137012a044a029c1bb001608547d687711bc61b24284807304363442027c01f0221011e00f8329001d007e00f8047001e00140ed8201063602140e387090a760322023c053003e018c18d80710022011c1938e2f0ee2378c3be8541001e02641e88e35208e052a023c00f010a38ac05281e4803f018c029800500221ba41de83a50376013c21383d1003e04f409f821b064e39b200fc04f0dd2018c1de83a5037a0c74023831b00e215cc278806f0996134400f913118c21514040c53b0389018e18e804706361ba41318411083a3b9403180d3010213c42b94081838e0214007406386121ba438480810b8213643b54047808e014e18d831d0dd2003c042805303a9011e031802101e60c74002801101d2046c0ac86a1137618240098219037215ec1d281251c5e0c9c3bb87710dde1f9427985e5008e122c04e80c9018e1c22052c53b0171018e187831d000a002c0798011044e083439e806300e606e204ac141012a38a202dc2d90025015e11a80f28083046c03481da804b13540784011802201740058519001d00460908011001e34b40f583c90096067463880fc8023013c37480410ae60e7429c86e9008215cc0908071000a0044285868b0d1e1a4c05b81ff00b60294058802500ae09b4133859f0b861cf400540a58a161a4c37485730d1607fc3478d2d00123a1c07a84f109a216f42cf80d8812f14ec0a6405b8d16451a008c6e9008200442b94043837218640a64025804a1514021405782b6015c61381571875015e090810702ba0522020c041073a469a020c6e9024201c42b080570a161a2c349835100b6033404b8149020a010461b409782ba055c61080411845016e09080570a161a3c002826d009634b4058859f012d015e0908057009634b4007405782423db40388561019a040c08580ca809f07ac0074043827a049c08e401b8a76285a008c0c5014a010c229805b00ae46fc0058f4f000a00ac0f8811b00e2004411f8257024a006c1938d2d009e06b40aa877e8023008400880e280870354062857f08a2008402186b104b1010e06a80c50052010c228802101fe040407d810f006a039c00d41118eb2003a087c223098103fe05280d5237e031401484510042425427884cd09a217048208c4d04a2113c01a81171bde03fc01a83df0b7208ec0f78195021e03f207fc0c503ba010c23780e7898a003a06ac00b0056031401091991d8e14447b280d5001e002400d40d5814a008479585430372115429f81ad0086031476080d50037065400d40a5801e029402b8133018a00847a780e704aa0f0c09181a281cf170433680e2814b0314088825504ae0944073868d022a10e42038ef300860a4c07f83c9014a1b042dc40ff80fa0f0c07f412389da177a073c0c51e9e0454073843d0b79045668d84548223346c76380c50b82039e3358fb6818b008407980d901d2017422984510372140c2b080e7223e00d429d80c5010d039e30491bb0a76027200fc0b70ac2027200dc5090ada01c46f78c0d01ce03cc088801b003e05443588114822300842b685091bde01c460680e701e63d3c08881170a061154056843d02a21b0c1c18d28822f01740b1853881cf15b42848def00e230346388f4f01d2039c005805d08a607c40028c5501f202c467b41158ada14246f78071181a3d3c2818111022a006c0a78151039248d208ac021006a045c34a857f08a90446017813902a104360ed805d00e6002a020c4750081042e23d8040820f11e4020410589060102081c487008103e622d804081ef147c2af40f18a3e128a076c51f0949007629a801c81bb14dc00e40db893a0072064c5530039031e2ab801c818b05f400e40b982ee007205ac4ff003902be280801c8103034c0404077840e01da055c07d0e91023e0f0808e814730fc051408580120692041c451031901e61e18078810303241dd4077849e0822029c0c505c5000e001803f8126076a001c0031de6046a001c0410106017408d80290c22196c00181db0a7600741168611007e1f3a026c53b03b5011629e8104807f00c406e400f81b602ac27c803f0a7e00140ed800f06723fc4005807100a601340df804503ae102c3c985950b2d014e06d800f0d62001405584f9008200fc29f81db00e2049c1cb858700260ce47f8800b222e085450b8ef30bae02ba026c00f015641140c3400f807e14fc00281db03ca0c9c0e280ab001e021403880c720aa1dd409381410ee21de40df877d0df6) (ReplayFast.packedGroup 6 0x6bc61691f500a9004600480b50941002606480b2800f02d406d80dc80070f0c0088007000608c414283c30d5e0fe400485e10d6e017c055401180461af2001c0070022000c1fd80150ab2014400f85de802b001c008801d07f60ff40018559078648ec06b809f1aaa41bc0cf8133075a036409484fc8007001c0028003003a00441fe83eb00160f0c0ca8153002a0364012856d002d0096255808b012212a410b4017832a01c400b80fb00d5005e60688fb024201cc00b81e4802b065403880151bde46642b681a8802b1b842b98f0d246e12ac90b80368023001c00a8011000e00942d186f101e6376479a81950b4d0096008827d003a002c0048579000a000c30a85e70fc6009405c853b03ca0f140e24025804600441428efb000e0f0c1da868d025e1af42ef82b12409008e37080068023007400580090af2001c002800307860edc1d980b90d1a1b8436d85410a7607940e284f50d561e6c03887c31c3d0026003802d0025001e004800702de05cc00883af004a004c0d380a30c16006490086cd0045009600380b905f60094014c53b0371009600380b90012009429d81be804b001c05c8025002200741e882fb0a7613d40058579052a05340db8043051e1514351802f1046430c81b907303fa1e5c17e8491081606640e98070804b001c04080b88023001c05c801109ea0202008c009000e05cc05c816f00320bec00e800b078600a41d992030d260c9434883390376009400981a70c2e004407790f10ca21d0418940258af21fa440e80248053001c05c82fb003a002c13e828b002615e401e87e5103e14ec0e2814d051e06e2012c53b029a010c0df8dc103c90046305801900660462003c00905f6007400583c30022001c1db9099076a09f41458325002615e401e87e30fca207c0dd87e909ea052c0f88061234207b2003c0250052002400c80070d26383c1438542800f0094014801d00120064020800680530f0c2b281ae800f002401281cd00220bec00e83c301ee11bc1858006804b002400c82fb003a002c1e1802500520d34020804b0026011c039802b805606e2025c019051613a41788f42808f0094004801907860d3400e8041000a00a400885e1008e012c19c836f08de03c428480668097240c18580d8808f00241e1800500520684075804b0ade3f0c15c82b1056e0ee47a1804586de15aa020c12d015900f62f39043008500a61e883c3017e078c1fb81c90aea0f0c0088009003a002c09a806b00e20654022850900e623ea012c693001200641e18e0f050e00940508542804b0e6c0d04011810e002400c83c30022067c01481e303d20324012839303220372014c3c3076e0ed414286930bbe03240674011801200641e180a1013e00a40648011018e0382008c0090032028401480c9013e0f0c0e68025072600442ae4029817a033c05a81f4804b002400c801d05f6002c1e1832f0192465c22081cd1d6a0e4c1cc844701ae240c01282ed0d1a05642e3873c804b0f4400980b907860ee4349868d0d220ce406e80cf09163ad402a8c5721da0bb42e380f28047050c274401d8052009400e802300ba002400c8315002603cc10c81890af614ec0dc814d007a00bc13e807906a6485c273403d829a071407c85451ba900be2f387e5103e0a3c0e24025803a008c02e800900320c54009800500061504012802f09b200f403c802901e615ec29d81c5044a13d440e91bd03ca0d4c0418d4500f6081201ec541003a008c02e831504fa00a4018c01301e608642bd853b0bce393c112402f807a15a4011800900320f0c0238041005e00c40b9807907be067c04f83988083010400e80230012014c027805587860ee41db81cd1fc9014e01180090032011c01e85690c220f0c143803500a6067c156806c80a70074011804f82de03da023c03d0ad218441e180230012006411c80a1035e087c163404187860c1414286111d350076011800900320f0c05c801d21ba031c0648569035e067c04f80d7050a01e41dc870b0d260cfc06e86f309cd009e26b80f080470f0c30e401f8a76085a00ec0b90786007405e80cf01221a3c222861103ea0df436885a0803b02e400e4011816a0372000c00f003e080c000842d003e1d641e880df065207ac03880110186019405c8005073a011a008c6e9011e000406f904b003e1d641f383c900220ca41ce81eb010a0c3438d806b02e60ebc26886050b1e05842c3825b00aa09d2008c01f0406007c3ac804f018602141d781730172000406f84cd0996009c1f3836b00460104044801307a20ca41ce83c903d60c0c8258071000a004404183d3008a123c029816b0436070c0c98cdc80a718641398cfe809f000406f801f0eb226ec1e88329073a07ac002807100ca02e4023c53b008b076c0f2814d045e0712020c0390015009e00f87590002037c82584ef09da0c32000c00100470024007401780a60712000c047073a004400b805d0016000401380130082085488b802300e60792011c011002e0174005800100e201047d687710efa009c0098023003e0c9c82383d102210106023839d002e01c400080270026008c00f80110dd204dc1938e2f0ee21df482383d10aca42d2013c05d053e0362011c001002e01740058047073a00440f681c502260c9c0398546800300140f3801700ba002c28c8047073a)) (q (ReplayFast.packedGroup 5 0x34007853b002a0f0c0e291350a8a1a8c47e81e52186208c19c83d10766002c13e8211063e00c2006c619002600540074007812e00160288005009a003c0138075000e150401380030012008c00c83c3004214ec01281c503d213d40008071007606540a981bf03ca0be40c181410242488468c4007802a000c00480230d6e0f0c003801101e61ab40ee84150362369c2bf801707f6008400e84ab0c96177c1d680fb01ea00340ff810f03e6068a008c02700121adc76780150026000c011853b038a079427a8327002200042918071032a054c830402780fa00a2012c6e10d5a077432580d707f61b62001c003001d007e003800e803b00240ee84ab0ada019200bc02720ee1adc0044015800e182400440118af634fc8364009800605a40088009000e346c00a821100da00742d08453003e00940b98017006a00ac13e8d74805714ec0a681c50cb215140184025800e000c0b48011002a084400e85a108a60f0c0da401f800e0054108806d000605a4008801d0b42114c1e1801f085a08842ae401f8006001c00a821100da05a4008801d0b42114c0048173002e10b40ca80ed006a19c468d83c30cb2062410c8077041e371c13e85230061007634880a6802b0014216800702d2346c0048019078614ec0df81db029a06e40ec81e50672005400581650f8e208c0e285290a8a1a8c147848b0d8a02ec009400b85f21e5c3b18024800f007400f80070786051c0058019000200ac01783d100be00b4079402f8a7600a40df90c7038900b629d85c9037100ae0018005000200741e1801f028e001c00c800b0a7606e40df81db00fe07640f24023817e078c0b7870e803b0014011807d00a200a400183c3003a00040058019000600ec01f8093037e07944bb85c907a2015a011c00b004614640ac402380460534001865b0c2614ec00340259c8a375a011c00b19e600ac29d8008802f00d414887b90c06135c072400780060f0c0038cc5002d001e1e180b9011a001c004814700061a4c1998341019e037404d80c9012217cc01a83b7035e1d140f585df0bba011200fc00b000600e200ec07d235d00660018a170a76000c0b38017000601440b580b90026006407980b7010e0b7406e40198026000c004801900161464309401980060024028816b0002001408481710c1a05d405b811306b204dc0248070802f0f0c05c80b7069a0f0c05c8007011a1e8c76b401585f20ee41da827d07a24082004c0b902d20024008c42d003100261e186bd001200440468007002a1a4c05783b5077200d41748724802b158c0674011802202dc06e4011885a0f0c35e8169000600440678569033e) (q (ReplayFast.packedGroup 1 0x429f811f0a760012003c00f000e001600280b70002002400a80b30172159406e870f240a30b40608054800f007c02e8007003600a417c8005003e) (ReplayFast.packedGroup 0 0x6000400381bf000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31714 : (runProg 6 (evenMask 217) (s31714,get4 s31714 0) p31714).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4_R1.H3 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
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
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h64 h84 h93 h102 h106 h108 h112
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u112 (R u108 (R u106 Z2269 106) 108) 112)
  have u100 := (R u112 (R u108 (R u106 Z2279 106) 108) 112)
  have u124 := (R u112 (R u108 (R u106 Z2280 106) 108) 112)
  have u76 := (R u112 (R u108 (R u106 Z2281 106) 108) 112)
  have u110 := (R u46 Z2348 46)
  have u48 := (R u112 Z2454 112)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s31714 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3854,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z843 65),(R Z5045 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1598,Z6723,Z1598,Z1598⟩,(R Z2769 u125 125)⟩,⟨⟨Z194,(R Z4267 u100 100),Z194,Z194⟩,⟨Z1046,(R Z5362 u100 100),Z1046,Z1046⟩,⟨(R u52 Z1830 52),Z6885,(R u52 Z1830 52),(R u52 Z1830 52)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z370 71),(R Z4602 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1205 u20 20),Z5507,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2128 121),(R Z7192 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3351⟩,⟨⟨Z652,(R Z4877 u76 76),Z652,Z652⟩,⟨Z1378,(R (R (R Z5723 u102 102) u107 107) u124 124),Z1378,Z1378⟩,⟨(R u121 Z2538 121),(R Z7525 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3885,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z892 84),Z5221,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1652,Z6756,Z1652,Z1652⟩,Z2840⟩,⟨⟨Z290,(R Z4334 u107 107),Z290,Z290⟩,⟨(R (R Z1098 u30 30) u54 54),Z5394,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1920 u102 102),Z6905,(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u57 Z3029 57)⟩,⟨⟨Z440,Z4682,Z440,Z440⟩,⟨Z1228,Z5629,Z1228,Z1228⟩,⟨(R u46 Z2296 46),(R Z7250 u28 28),(R u46 Z2296 46),(R u46 Z2296 46)⟩,Z3422⟩,⟨⟨(R Z703 u110 110),Z4931,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R (R Z1443 u76 76) u124 124),(R Z5751 u102 102),(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨(R Z2611 u122 122),(R Z7690 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4044 u76 76) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z935,(R Z5267 u102 102),Z935,Z935⟩,⟨(R u65 Z1700 65),(R Z6796 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2862⟩,⟨⟨(R u71 Z321 71),(R (R Z4472 u100 100) u102 102),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1125,(R Z5417 u124 124),Z1125,Z1125⟩,⟨(R u7 Z1992 7),Z6964,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3230⟩,⟨⟨Z503,(R Z4743 u76 76),Z503,Z503⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5660 u100 100) u102 102),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2401,Z7391,Z2401,Z2401⟩,Z3472⟩,⟨⟨(R u71 Z740 71),Z4963,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5825,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R Z2662 u116 116),(R Z7751 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3719⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4116 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z999 84),Z5324,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1787,(R Z6845 u28 28),Z1787,Z1787⟩,Z2888⟩,⟨⟨(R u7 Z338 7),(R (R Z4518 u102 102) u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1161 71),(R Z5473 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2030,Z7050,Z2030,Z2030⟩,(R u126 (R u112 Z3293 112) 126)⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R Z4836 u76 76) u124 124),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1355,(R Z5694 u100 100),Z1355,Z1355⟩,⟨(R u112 (R u108 Z2485 108) 112),Z7454,(R u112 (R u108 Z2485 108) 112),(R u112 (R u108 Z2485 108) 112)⟩,Z3531⟩,⟨⟨Z787,(R Z5006 u102 102),Z787,Z787⟩,⟨Z1578,(R Z5860 u124 124),Z1578,Z1578⟩,Z2719,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3861,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z851 65),Z5050,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6731,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u126 Z2803 126)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4291,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1056,(R Z5368 u102 102),Z1056,Z1056⟩,⟨(R Z1840 u44 44),Z6889,(R Z1840 u44 44),(R Z1840 u44 44)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u1 Z392 1),(R (R Z4615 u107 107) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1213 84),(R Z5590 u100 100),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z7199,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,Z3357⟩,⟨⟨Z663,(R Z4882 u76 76),Z663,Z663⟩,⟨Z1386,(R Z5729 u102 102),Z1386,Z1386⟩,⟨(R u121 Z2547 121),Z7539,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3927 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z901 84),(R Z5252 u100 100),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1656,Z6763,Z1656,Z1656⟩,Z2849⟩,⟨⟨(R Z297 u102 102),Z4350,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1103,Z5404,Z1103,Z1103⟩,⟨Z1925,Z6910,Z1925,Z1925⟩,(R u57 Z3033 57)⟩,⟨⟨(R Z462 u42 42),(R Z4688 u124 124),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u57 Z1244 57),Z5640,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2321 u61 61),Z7265,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3430⟩,⟨⟨(R u7 Z710 7),(R Z4941 u102 102),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u93 Z1481 93),(R (R Z5794 u107 107) u124 124),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R u52 Z2620 52),Z7713,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4074 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z942 u20 20),Z5289,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1706,(R Z6808 u28 28),Z1706,Z1706⟩,Z2866⟩,⟨⟨(R u71 Z326 71),(R Z4490 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1129,(R (R Z5445 u100 100) u107 107),Z1129,Z1129⟩,⟨(R u7 Z1997 7),(R Z6993 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z519,(R (R Z4782 u76 76) u124 124),Z519,Z519⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5674 u100 100) u107 107),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2418,Z7416,Z2418,Z2418⟩,Z3501⟩,⟨⟨(R u71 Z748 71),Z4983,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u126 Z1542 126),(R Z5830 u124 124),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u52 Z2667 52),Z7769,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3754⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4206 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1007 84),(R Z5341 u102 102),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1803,Z6856,Z1803,Z1803⟩,Z2908⟩,⟨⟨(R u7 Z342 7),(R Z4535 u102 102),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1169 71),(R Z5480 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2054 u48 48),Z7075,(R Z2054 u48 48),(R Z2054 u48 48)⟩,(R u126 (R u112 Z3306 112) 126)⟩,⟨⟨Z621,(R (R Z4845 u76 76) u100 100),Z621,Z621⟩,⟨(R Z1364 u28 28),(R Z5698 u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u112 Z2490 112),Z7462,(R u112 Z2490 112),(R u112 Z2490 112)⟩,Z3547⟩,⟨⟨(R u112 Z799 112),(R Z5023 u107 107),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨(R u93 Z1582 93),(R Z5866 u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R (R Z2743 u54 54) u61 61),Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3866,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z864,Z5055,Z864,Z864⟩,⟨Z1637,Z6741,Z1637,Z1637⟩,(R u126 Z2816 126)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4306 u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u93 Z1067 93),(R Z5372 u102 102),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1885,Z6893,Z1885,Z1885⟩,(R u121 Z2962 121)⟩,⟨⟨(R u65 Z421 65),Z4639,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1220 84),(R Z5597 u100 100),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2206,Z7207,Z2206,Z2206⟩,Z3378⟩,⟨⟨Z680,(R Z4895 u76 76),Z680,Z680⟩,⟨Z1390,(R Z5740 u102 102),Z1390,Z1390⟩,⟨Z2560,(R Z7589 u28 28),Z2560,Z2560⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4002 u76 76) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z905 84),(R Z5257 u100 100),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u1 Z1663 1),Z6780,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2853⟩,⟨⟨(R u7 Z306 7),(R Z4422 u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1112,Z5409,Z1112,Z1112⟩,⟨Z1937,Z6925,Z1937,Z1937⟩,(R u121 Z3059 121)⟩,⟨⟨Z483,Z4699,Z483,Z483⟩,⟨(R u121 Z1265 121),(R Z5648 u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7273,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3443⟩,⟨⟨(R u7 Z719 7),Z4948,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u93 Z1490 93),(R Z5806 u107 107),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2652,(R Z7735 u28 28),Z2652,Z2652⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4100,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z947 84),(R Z5305 u124 124),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u106 Z1746 106),Z6815,(R u106 Z1746 106),(R u106 Z1746 106)⟩,Z2873⟩,⟨⟨(R u71 Z330 71),(R Z4495 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1139 7),(R Z5451 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2013 71),(R Z7000 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3255⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4793 u76 76),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1326,(R (R Z5679 u100 100) u107 107),Z1326,Z1326⟩,⟨Z2427,Z7439,Z2427,Z2427⟩,Z3517⟩,⟨⟨Z758,(R (R Z4993 u100 100) u107 107),Z758,Z758⟩,⟨Z1553,(R Z5835 u124 124),Z1553,Z1553⟩,⟨(R u52 Z2672 52),Z7800,(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3775⟩⟩,⟨⟨⟨Z141,Z4239,Z141,Z141⟩,⟨(R u84 Z1017 84),(R (R Z5352 u100 100) u102 102),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1816 u100 100) u107 107),Z6863,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,Z2924⟩,⟨⟨(R u71 Z362 71),(R (R Z4545 u102 102) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1175 71),Z5494,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2079 u100 100) u102 102),Z7084,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,Z3322⟩,⟨⟨Z629,(R (R Z4851 u76 76) u102 102),Z629,Z629⟩,⟨Z1369,(R Z5702 u100 100),Z1369,Z1369⟩,⟨(R u112 Z2500 112),Z7473,(R u112 Z2500 112),(R u112 Z2500 112)⟩,Z3563⟩,⟨⟨Z811,Z5030,Z811,Z811⟩,⟨Z1588,(R Z5871 u124 124),Z1588,Z1588⟩,Z2749,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3881,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z884,Z5200,Z884,Z884⟩,⟨Z1644,Z6750,Z1644,Z1644⟩,Z2827⟩,⟨⟨Z269,Z4319,Z269,Z269⟩,⟨Z1079,(R Z5389 u107 107),Z1079,Z1079⟩,⟨Z1909,Z6898,Z1909,Z1909⟩,(R u57 Z3019 57)⟩,⟨⟨(R u65 Z428 65),Z4674,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1224,(R (R Z5606 u102 102) u124 124),Z1224,Z1224⟩,⟨(R Z2210 u44 44),(R Z7238 u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3386⟩,⟨⟨Z692,(R (R Z4903 u76 76) u124 124),Z692,Z692⟩,⟨Z1421,(R (R Z5745 u102 102) u124 124),Z1421,Z1421⟩,⟨Z2596,Z7613,Z2596,Z2596⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4026 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z909,(R Z5263 u102 102),Z909,Z909⟩,⟨(R u65 Z1692 65),Z6788,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2857⟩,⟨⟨(R u7 Z317 7),Z4440,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1119,(R Z5413 u124 124),Z1119,Z1119⟩,⟨(R u7 Z1984 7),Z6939,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z3203 126)⟩,⟨⟨(R Z487 u76 76),(R Z4715 u124 124),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z5655 u100 100) u102 102),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R Z2347 u125 125),Z7300,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3452⟩,⟨⟨(R u7 Z725 7),(R Z4955 u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R u93 Z1498 93) u125 125),(R (R Z5814 u107 107) u124 124),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2658,(R Z7743 u28 28),Z2658,Z2658⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4111,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z958,(R Z5315 u100 100),Z958,Z958⟩,⟨Z1767,(R Z6839 u28 28),Z1767,Z1767⟩,Z2877⟩,⟨⟨Z334,(R Z4504 u100 100),Z334,Z334⟩,⟨(R u7 Z1146 7),(R Z5458 u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2021 71),(R Z7043 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R Z3259 u125 125)⟩,⟨⟨Z548,(R Z4798 u76 76),Z548,Z548⟩,⟨(R Z1338 u122 122),(R Z5684 u100 100),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u112 Z2435 112),(R Z7446 u28 28),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3524⟩,⟨⟨Z775,(R Z4998 u100 100),Z775,Z775⟩,⟨Z1562,(R Z5855 u124 124),Z1562,Z1562⟩,(R u52 Z2680 52),Z3783⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4251,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5358 u100 100),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1822,Z6869,Z1822,Z1822⟩,Z2928⟩,⟨⟨(R u71 Z366 71),(R Z4590 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1197,Z5500,Z1197,Z1197⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z7132 u28 28),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3335⟩,⟨⟨(R u93 Z637 93),(R (R Z4856 u76 76) u102 102),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1374,(R Z5706 u100 100),Z1374,Z1374⟩,⟨(R u57 Z2512 57),(R Z7512 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3569⟩,⟨⟨(R u1 Z825 1),Z5035,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u93 Z1592 93),Z6715,(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2761,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3858,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z845 65),Z5046,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1604,Z6724,Z1604,Z1604⟩,(R Z2770 u125 125)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4272 u102 102),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1049 u29 29),(R (R Z5364 u102 102) u107 107),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1831,Z6886,Z1831,Z1831⟩,(R u57 Z2946 57)⟩,⟨⟨Z386,(R Z4603 u107 107),Z386,Z386⟩,⟨(R Z1207 u20 20),(R Z5508 u124 124),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z7194,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,Z3352⟩,⟨⟨Z653,(R Z4878 u76 76),Z653,Z653⟩,⟨Z1381,(R (R Z5724 u102 102) u107 107),Z1381,Z1381⟩,⟨(R u121 Z2541 121),(R Z7526 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3886,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z894 84),(R Z5245 u124 124),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1653,Z6757,Z1653,Z1653⟩,Z2842⟩,⟨⟨Z294,(R Z4335 u107 107),Z294,Z294⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5395 u124 124),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z1921 u102 102),Z6906,(R Z1921 u102 102),(R Z1921 u102 102)⟩,(R u57 Z3030 57)⟩,⟨⟨Z443,Z4683,Z443,Z443⟩,⟨Z1232,(R Z5630 u124 124),Z1232,Z1232⟩,⟨(R u46 Z2297 46),(R Z7251 u28 28),(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3425⟩,⟨⟨(R Z704 u110 110),Z4934,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u93 Z1475 93),(R (R Z5752 u102 102) u124 124),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z7691 u28 28),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4046 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z938 u20 20),(R (R Z5283 u107 107) u124 124),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u65 Z1701 65),Z6798,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2863⟩,⟨⟨(R u71 Z322 71),(R (R Z4478 u100 100) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1126,Z5437,Z1126,Z1126⟩,⟨(R u7 Z1993 7),Z6975,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3231⟩,⟨⟨Z512,(R Z4745 u76 76),Z512,Z512⟩,⟨Z1288,(R (R (R Z5661 u100 100) u102 102) u124 124),Z1288,Z1288⟩,⟨Z2412,(R Z7401 u28 28),Z2412,Z2412⟩,Z3489⟩,⟨⟨(R u71 Z742 71),(R Z4964 u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5826 u124 124),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R Z2663 u116 116),(R Z7753 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3722⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4191,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1001 84),(R Z5325 u124 124),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1788,(R Z6847 u28 28),Z1788,Z1788⟩,(R u52 Z2897 52)⟩,⟨⟨(R u7 Z339 7),(R (R Z4520 u102 102) u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1163 71),(R Z5475 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2042,Z7069,Z2042,Z2042⟩,(R u126 Z3294 126)⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R (R Z4840 u76 76) u100 100) u107 107),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1358,(R Z5695 u100 100),Z1358,Z1358⟩,⟨(R u112 (R u108 Z2486 108) 112),Z7456,(R u112 (R u108 Z2486 108) 112),(R u112 (R u108 Z2486 108) 112)⟩,Z3534⟩,⟨⟨(R u112 Z788 112),(R Z5007 u102 102),(R u112 Z788 112),(R u112 Z788 112)⟩,⟨(R Z1579 u29 29),Z5861,(R Z1579 u29 29),(R Z1579 u29 29)⟩,Z2735,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3862,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z854 65),Z5051,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6735,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u126 Z2807 126)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4295,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u93 Z1058 93),(R Z5369 u102 102),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1871,Z6890,Z1871,Z1871⟩,(R u121 Z2956 121)⟩,⟨⟨(R u1 Z398 1),(R Z4619 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1215 84),(R Z5592 u100 100),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z7203,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3359⟩,⟨⟨(R u46 Z667 46),(R Z4891 u76 76),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1387,(R (R Z5730 u102 102) u124 124),Z1387,Z1387⟩,⟨(R u121 Z2548 121),Z7541,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3939 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z902 84),(R Z5253 u100 100),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1657,Z6771,Z1657,Z1657⟩,Z2850⟩,⟨⟨(R Z298 u102 102),Z4359,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1105,Z5405,Z1105,Z1105⟩,⟨Z1928,Z6911,Z1928,Z1928⟩,(R u57 Z3034 57)⟩,⟨⟨Z472,Z4691,Z472,Z472⟩,⟨(R u57 Z1245 57),(R Z5641 u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2334,Z7266,Z2334,Z2334⟩,Z3433⟩,⟨⟨(R u7 Z713 7),Z4944,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u93 Z1484 93),(R Z5795 u107 107),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u52 Z2623 52),Z7717,(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4080 u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z943,(R Z5290 u124 124),Z943,Z943⟩,⟨Z1712,Z6810,Z1712,Z1712⟩,Z2868⟩,⟨⟨(R u71 Z327 71),(R Z4491 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1132 7),(R Z5446 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2007 71),(R Z6994 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R Z3237 u61 61)⟩,⟨⟨Z531,(R Z4783 u76 76),Z531,Z531⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5675 u100 100) u107 107),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2420,Z7427,Z2420,Z2420⟩,Z3503⟩,⟨⟨(R u71 Z749 71),Z4985,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u126 Z1544 126),Z5831,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u52 Z2668 52),Z7771,(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4211 u102 102),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1008 84),Z5346,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6857,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,Z2912⟩,⟨⟨(R u7 Z343 7),(R Z4539 u102 102),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1171 71),Z5482,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2055 u48 48),Z7077,(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z3318⟩,⟨⟨(R Z625 u29 29),(R (R Z4846 u76 76) u100 100),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R Z1365 u28 28),(R Z5699 u100 100),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u112 (R u108 Z2497 108) 112),Z7463,(R u112 (R u108 Z2497 108) 112),(R u112 (R u108 Z2497 108) 112)⟩,Z3548⟩,⟨⟨(R u112 Z800 112),(R Z5024 u107 107),(R u112 Z800 112),(R u112 Z800 112)⟩,⟨(R u93 Z1583 93),Z5867,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R (R Z2744 u54 54) u61 61),Z3822⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3868,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z869,(R Z5056 u124 124),Z869,Z869⟩,⟨Z1638,Z6743,Z1638,Z1638⟩,(R Z2821 u102 102)⟩,⟨⟨Z247,(R Z4307 u124 124),Z247,Z247⟩,⟨Z1072,(R Z5384 u107 107),Z1072,Z1072⟩,⟨Z1895,Z6894,Z1895,Z1895⟩,(R u121 Z2963 121)⟩,⟨⟨(R u65 Z422 65),Z4640,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1221 84),(R Z5600 u102 102),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2207,(R Z7217 u28 28),Z2207,Z2207⟩,Z3382⟩,⟨⟨Z683,(R (R Z4896 u76 76) u124 124),Z683,Z683⟩,⟨Z1391,(R (R Z5741 u102 102) u124 124),Z1391,Z1391⟩,⟨(R u52 Z2564 52),(R Z7590 u28 28),(R u52 Z2564 52),(R u52 Z2564 52)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4006 u76 76) u102 102),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z906 84),(R (R Z5259 u102 102) u107 107),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u1 Z1672 1),(R Z6783 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2854⟩,⟨⟨(R u7 Z314 7),(R Z4427 u102 102),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1114,(R Z5410 u124 124),Z1114,Z1114⟩,⟨(R Z1947 u54 54),Z6926,(R Z1947 u54 54),(R Z1947 u54 54)⟩,(R (R Z3069 u107 107) u124 124)⟩,⟨⟨(R u106 Z484 106),(R Z4702 u124 124),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z5650 u124 124),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7275,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3445⟩,⟨⟨(R u7 Z720 7),Z4949,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R u93 Z1495 93) u125 125),(R (R Z5809 u107 107) u124 124),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2655,(R Z7740 u28 28),Z2655,Z2655⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4103,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z948 84),(R Z5308 u124 124),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u106 Z1758 106),Z6818,(R u106 Z1758 106),(R u106 Z1758 106)⟩,Z2874⟩,⟨⟨(R u71 Z331 71),(R Z4496 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1141 7),(R (R Z5452 u100 100) u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2016 71),Z7002,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3256⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4794 u76 76),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1328,(R Z5681 u100 100),Z1328,Z1328⟩,⟨(R u112 Z2429 112),Z7443,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3519⟩,⟨⟨Z764,(R Z4994 u100 100),Z764,Z764⟩,⟨Z1558,Z5836,Z1558,Z1558⟩,⟨(R u52 Z2674 52),Z7824,(R u52 Z2674 52),(R u52 Z2674 52)⟩,Z3776⟩⟩,⟨⟨⟨Z156,(R Z4246 u124 124),Z156,Z156⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5354 u100 100) u107 107),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R Z1817 u107 107),Z6864,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R Z2925 u116 116)⟩,⟨⟨(R u71 Z363 71),(R (R Z4546 u102 102) u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1182,Z5496,Z1182,Z1182⟩,⟨Z2083,(R Z7085 u28 28),Z2083,Z2083⟩,Z3326⟩,⟨⟨(R u93 Z631 93),(R (R Z4853 u76 76) u102 102),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1370,(R (R Z5703 u100 100) u124 124),Z1370,Z1370⟩,⟨(R u112 (R Z2504 u110 110) 112),Z7482,(R u112 (R Z2504 u110 110) 112),(R u112 (R Z2504 u110 110) 112)⟩,Z3564⟩,⟨⟨(R u1 Z814 1),Z5031,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1589,(R Z5872 u124 124),Z1589,Z1589⟩,Z2755,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3882,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z887 u20 20),(R Z5206 u124 124),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1646,Z6751,Z1646,Z1646⟩,Z2830⟩,⟨⟨Z270,(R Z4322 u100 100),Z270,Z270⟩,⟨Z1082,Z5391,Z1082,Z1082⟩,⟨Z1911,Z6900,Z1911,Z1911⟩,(R u57 Z3020 57)⟩,⟨⟨(R u65 Z430 65),Z4675,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1225 84),(R Z5619 u107 107),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2212 u44 44),Z7240,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3388⟩,⟨⟨(R Z700 u110 110),(R Z4925 u100 100),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u84 Z1422 84),(R (R Z5748 u102 102) u124 124),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2607 u116 116) u122 122),Z7636,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3629⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4030 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z910,(R Z5264 u102 102),Z910,Z910⟩,⟨(R u65 Z1694 65),Z6790,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2858⟩,⟨⟨(R u71 Z318 71),Z4447,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1121,Z5414,Z1121,Z1121⟩,⟨(R u7 Z1986 7),(R Z6949 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z3208 126)⟩,⟨⟨Z493,(R Z4722 u124 124),Z493,Z493⟩,⟨(R u121 Z1276 121),(R (R Z5657 u100 100) u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z7354 u28 28),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3469⟩,⟨⟨(R u71 Z733 71),Z4958,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5815 u107 107),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2659,(R Z7745 u28 28),Z2659,Z2659⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4113 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z969,(R Z5316 u102 102),Z969,Z969⟩,⟨Z1773,(R Z6840 u28 28),Z1773,Z1773⟩,Z2878⟩,⟨⟨(R u7 Z335 7),(R (R Z4506 u100 100) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1148 7),(R Z5459 u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2022 71),Z7046,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R Z3260 u125 125)⟩,⟨⟨Z551,(R (R Z4801 u76 76) u100 100),Z551,Z551⟩,⟨(R Z1339 u122 122),(R (R Z5685 u100 100) u124 124),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u112 Z2437 112),(R Z7447 u28 28),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3527⟩,⟨⟨(R Z780 u48 48),(R Z4999 u100 100),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1563,Z5856,Z1563,Z1563⟩,(R u52 Z2683 52),Z3799⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4255,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5359 u100 100),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u52 Z1824 52),Z6875,(R u52 Z1824 52),(R u52 Z1824 52)⟩,(R Z2929 u116 116)⟩,⟨⟨(R u71 Z367 71),(R Z4592 u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1198,(R Z5501 u124 124),Z1198,Z1198⟩,⟨(R u121 (R u106 Z2117 106) 121),Z7153,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3337⟩,⟨⟨(R u93 Z641 93),(R (R (R Z4857 u76 76) u102 102) u124 124),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1375,(R (R Z5707 u100 100) u124 124),Z1375,Z1375⟩,⟨(R u57 Z2518 57),(R Z7522 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3570⟩,⟨⟨(R u1 Z827 1),Z5042,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u93 Z1594 93),Z6717,(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2764,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3859,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z847 65),Z5048,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1606,Z6725,Z1606,Z1606⟩,(R Z2771 u125 125)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4279 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u93 Z1051 93),(R Z5365 u102 102),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u52 Z1834 52),Z6887,(R u52 Z1834 52),(R u52 Z1834 52)⟩,(R u57 Z2947 57)⟩,⟨⟨Z387,(R Z4610 u107 107),Z387,Z387⟩,⟨(R u84 Z1209 84),(R (R Z5587 u100 100) u102 102),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z7195,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,Z3353⟩,⟨⟨(R u46 Z656 46),(R Z4880 u76 76),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1384,(R Z5726 u102 102),Z1384,Z1384⟩,⟨(R u121 Z2542 121),(R Z7528 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3608⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3895 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z897,(R (R Z5247 u100 100) u102 102),Z897,Z897⟩,⟨Z1654,Z6759,Z1654,Z1654⟩,Z2843⟩,⟨⟨(R Z295 u102 102),Z4339,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5396,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z1922 u102 102),(R Z6907 u28 28),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u57 Z3031 57)⟩,⟨⟨Z446,(R Z4686 u124 124),Z446,Z446⟩,⟨Z1235,Z5631,Z1235,Z1235⟩,⟨(R u46 Z2304 46),(R Z7252 u28 28),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3427⟩,⟨⟨Z705,(R Z4935 u124 124),Z705,Z705⟩,⟨(R u93 Z1476 93),(R Z5791 u107 107),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2613,(R Z7696 u28 28),Z2613,Z2613⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4062,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z940 u20 20),(R Z5284 u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u65 Z1703 65),Z6799,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2864⟩,⟨⟨(R u71 Z324 71),(R Z4482 u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1127,(R Z5441 u124 124),Z1127,Z1127⟩,⟨(R u7 Z1995 7),Z6983,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z514,(R Z4748 u76 76),Z514,Z514⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5662 u100 100) u102 102),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2413,Z7404,Z2413,Z2413⟩,Z3498⟩,⟨⟨(R u71 Z745 71),(R Z4979 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 Z1539 126),Z5827,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2664 u116 116),(R Z7754 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4195,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1002 84),Z5326,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1790,Z6848,Z1790,Z1790⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨(R u7 Z340 7),(R Z4524 u102 102),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1165 71),(R Z5478 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2052 u48 48),(R Z7072 u28 28),(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u126 (R u112 Z3304 112) 126)⟩,⟨⟨Z599,(R (R Z4841 u76 76) u100 100),Z599,Z599⟩,⟨(R Z1362 u28 28),(R (R Z5696 u100 100) u124 124),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u112 (R u108 Z2487 108) 112),Z7460,(R u112 (R u108 Z2487 108) 112),(R u112 (R u108 Z2487 108) 112)⟩,Z3545⟩,⟨⟨(R u112 Z794 112),(R Z5009 u102 102),(R u112 Z794 112),(R u112 Z794 112)⟩,⟨(R u93 Z1580 93),(R Z5862 u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R (R Z2740 u54 54) u61 61),Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3863,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z856 65),(R Z5052 u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6738 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u126 Z2809 126)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4303,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u93 Z1060 93),(R Z5370 u102 102),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1877,(R Z6891 u28 28),Z1877,Z1877⟩,(R u121 Z2957 121)⟩,⟨⟨(R u65 Z415 65),Z4627,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1217,(R Z5595 u100 100),Z1217,Z1217⟩,⟨Z2200,Z7204,Z2200,Z2200⟩,Z3373⟩,⟨⟨(R Z673 u30 30),(R (R Z4892 u76 76) u124 124),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1388,(R Z5738 u102 102),Z1388,Z1388⟩,⟨(R u121 Z2550 121),Z7547,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3974 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z903 84),(R Z5255 u100 100),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1658,Z6772,Z1658,Z1658⟩,Z2851⟩,⟨⟨(R u7 Z304 7),(R Z4362 u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1108,(R Z5406 u124 124),Z1108,Z1108⟩,⟨(R u46 Z1929 46),Z6912,(R u46 Z1929 46),(R u46 Z1929 46)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u106 Z473 106),Z4695,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u57 Z1250 57),Z5642,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2336,Z7267,Z2336,Z2336⟩,Z3437⟩,⟨⟨(R u7 Z714 7),Z4946,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u93 Z1485 93),(R Z5804 u107 107),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2632,(R Z7733 u28 28),Z2632,Z2632⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4092,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z944 84),Z5300,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1724,Z6811,Z1724,Z1724⟩,Z2869⟩,⟨⟨(R u71 Z328 71),(R Z4492 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1135 7),(R Z5448 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2010 71),(R Z6995 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3246⟩,⟨⟨(R Z540 u76 76),(R (R Z4787 u76 76) u100 100),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1317,(R (R Z5677 u100 100) u107 107),Z1317,Z1317⟩,⟨(R Z2425 u48 48),Z7435,(R Z2425 u48 48),(R Z2425 u48 48)⟩,Z3505⟩,⟨⟨(R u71 Z751 71),(R Z4989 u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u126 Z1545 126),Z5832,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u52 Z2669 52),Z7777,(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4223,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1010 84),Z5349,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1814 u100 100),Z6858,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2914⟩,⟨⟨(R u7 Z344 7),(R Z4543 u102 102),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1172 71),Z5485,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u112 Z2064 112),Z7079,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3319⟩,⟨⟨Z626,(R (R (R Z4847 u76 76) u100 100) u124 124),Z626,Z626⟩,⟨(R Z1366 u28 28),(R (R Z5700 u100 100) u124 124),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u112 (R u108 Z2498 108) 112),Z7469,(R u112 (R u108 Z2498 108) 112),(R u112 (R u108 Z2498 108) 112)⟩,Z3550⟩,⟨⟨(R u112 Z804 112),(R Z5026 u107 107),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨Z1584,(R Z5868 u124 124),Z1584,Z1584⟩,Z2746,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3875,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z882,(R Z5196 u100 100),Z882,Z882⟩,⟨Z1640,Z6745,Z1640,Z1640⟩,Z2825⟩,⟨⟨Z267,(R Z4308 u124 124),Z267,Z267⟩,⟨Z1076,(R Z5385 u107 107),Z1076,Z1076⟩,⟨Z1897,Z6895,Z1897,Z1897⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u65 Z424 65),(R Z4643 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1222,(R Z5602 u102 102),Z1222,Z1222⟩,⟨Z2208,Z7227,Z2208,Z2208⟩,Z3384⟩,⟨⟨Z684,(R (R Z4899 u76 76) u124 124),Z684,Z684⟩,⟨Z1392,(R Z5742 u102 102),Z1392,Z1392⟩,⟨(R u52 Z2576 52),(R Z7591 u28 28),(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4014 u76 76) u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z907,(R Z5260 u102 102),Z907,Z907⟩,⟨Z1680,Z6785,Z1680,Z1680⟩,Z2855⟩,⟨⟨(R u7 Z315 7),(R Z4428 u102 102),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1116,Z5411,Z1116,Z1116⟩,⟨Z1977,Z6931,Z1977,Z1977⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u106 Z485 106),(R Z4703 u124 124),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R u121 Z1270 121),(R Z5652 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7278,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3446⟩,⟨⟨(R u7 Z722 7),(R Z4950 u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5810 u107 107),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2656,(R Z7741 u28 28),Z2656,Z2656⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4104,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z950 84),(R Z5310 u124 124),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1761 u100 100) u102 102),Z6822,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,Z2875⟩,⟨⟨(R u71 Z332 71),(R Z4502 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1143 7),(R Z5453 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2018 71),Z7009,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3257⟩,⟨⟨(R Z545 u107 107),(R Z4796 u76 76),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1336 u122 122),(R Z5682 u100 100),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u112 Z2430 112),(R Z7444 u28 28),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3521⟩,⟨⟨Z769,(R Z4996 u100 100),Z769,Z769⟩,⟨Z1559,(R Z5837 u124 124),Z1559,Z1559⟩,⟨(R u52 Z2677 52),Z7831,(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z3778⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4247 u124 124),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5355 u100 100),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1819,Z6866,Z1819,Z1819⟩,(R Z2926 u116 116)⟩,⟨⟨(R u71 Z364 71),(R (R Z4547 u102 102) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1184,(R Z5497 u124 124),Z1184,Z1184⟩,⟨(R u57 Z2095 57),Z7107,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3328⟩,⟨⟨Z632,(R (R Z4854 u76 76) u102 102),Z632,Z632⟩,⟨Z1372,(R Z5704 u100 100),Z1372,Z1372⟩,⟨Z2507,(R Z7491 u28 28),Z2507,Z2507⟩,Z3566⟩,⟨⟨(R u1 Z817 1),Z5033,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u93 Z1590 93),Z6713,(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2757,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3883,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z888 u20 20),(R Z5211 u102 102),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1649,Z6753,Z1649,Z1649⟩,Z2836⟩,⟨⟨Z284,(R Z4324 u100 100),Z284,Z284⟩,⟨Z1088,Z5392,Z1088,Z1088⟩,⟨Z1914,Z6902,Z1914,Z1914⟩,(R u57 Z3021 57)⟩,⟨⟨(R u65 Z431 65),Z4679,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1226 84),(R (R Z5623 u107 107) u124 124),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2213 u44 44),(R Z7248 u28 28),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3390⟩,⟨⟨(R Z701 u110 110),(R Z4926 u102 102),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u84 Z1425 84),(R Z5749 u102 102),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z7645 u28 28),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4038 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z915,(R Z5265 u102 102),Z915,Z915⟩,⟨(R u65 Z1695 65),Z6794,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2859⟩,⟨⟨(R u71 Z319 71),(R Z4463 u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1123,(R Z5415 u124 124),Z1123,Z1123⟩,⟨(R u7 Z1987 7),Z6958,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩,⟨⟨Z499,(R Z4723 u124 124),Z499,Z499⟩,⟨(R u121 Z1277 121),(R (R Z5658 u100 100) u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z7355 u28 28),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3470⟩,⟨⟨(R u71 Z736 71),Z4960,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z5816 u107 107) u124 124),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R Z2660 u116 116),(R Z7747 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4114 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z997 84),(R Z5318 u107 107),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1779,(R Z6841 u28 28),Z1779,Z1779⟩,(R u52 Z2884 52)⟩,⟨⟨(R u7 Z336 7),(R (R Z4508 u100 100) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1149 7),(R Z5461 u102 102),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2023 71),Z7047,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R Z3261 u125 125)⟩,⟨⟨Z557,(R (R Z4811 u76 76) u124 124),Z557,Z557⟩,⟨(R Z1340 u122 122),(R Z5686 u100 100),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2443,(R Z7450 u28 28),Z2443,Z2443⟩,Z3528⟩,⟨⟨(R Z782 u48 48),(R (R Z5000 u100 100) u124 124),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1571,Z5857,Z1571,Z1571⟩,(R u52 (R Z2689 u20 20) 52),Z3800⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4263,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1023,(R Z5360 u100 100),Z1023,Z1023⟩,⟨Z1825,Z6877,Z1825,Z1825⟩,(R Z2930 u116 116)⟩,⟨⟨(R u71 Z368 71),(R Z4598 u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1202,(R Z5504 u124 124),Z1202,Z1202⟩,⟨(R u121 (R u106 Z2119 106) 121),Z7155,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3339⟩,⟨⟨(R u93 Z644 93),(R (R Z4870 u76 76) u107 107),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1376,(R (R Z5719 u102 102) u107 107),Z1376,Z1376⟩,⟨(R u57 Z2524 57),(R Z7523 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3572⟩,⟨⟨(R u1 Z828 1),Z5043,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u93 Z1595 93),Z6719,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R Z2766 u125 125),Z3840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3860,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z849 65),(R Z5049 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1614,Z6726,Z1614,Z1614⟩,(R u126 Z2800 126)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4284,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u93 Z1054 93),(R Z5367 u102 102),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u52 Z1837 52),Z6888,(R u52 Z1837 52),(R u52 Z1837 52)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u1 Z389 1),(R (R Z4614 u107 107) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1212,(R (R Z5589 u100 100) u107 107),Z1212,Z1212⟩,⟨(R u106 Z2171 106),Z7197,(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3355⟩,⟨⟨Z657,(R (R Z4881 u76 76) u124 124),Z657,Z657⟩,⟨Z1385,(R Z5727 u102 102),Z1385,Z1385⟩,⟨(R u121 Z2544 121),(R Z7530 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3915,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z899,(R Z5250 u100 100),Z899,Z899⟩,⟨Z1655,Z6761,Z1655,Z1655⟩,Z2848⟩,⟨⟨(R Z296 u102 102),Z4347,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5403,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1923,Z6909,Z1923,Z1923⟩,(R u57 Z3032 57)⟩,⟨⟨Z452,(R Z4687 u124 124),Z452,Z452⟩,⟨(R u57 Z1239 57),Z5638,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2310,(R Z7254 u28 28),Z2310,Z2310⟩,Z3428⟩,⟨⟨(R u7 Z707 7),(R Z4940 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u93 Z1478 93),(R Z5793 u107 107),(R u93 Z1478 93),(R u93 Z1478 93)⟩,⟨(R u52 Z2619 52),Z7698,(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4064,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z941 u20 20),Z5286,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u65 Z1704 65),Z6801,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2865⟩,⟨⟨(R u71 Z325 71),(R Z4484 u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1128,(R (R Z5443 u100 100) u102 102),Z1128,Z1128⟩,⟨(R u7 Z1996 7),(R Z6992 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z515,(R (R Z4749 u76 76) u124 124),Z515,Z515⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5672 u100 100) u107 107),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2415,(R Z7413 u28 28),Z2415,Z2415⟩,Z3500⟩,⟨⟨(R u71 Z746 71),(R Z4980 u102 102),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u126 Z1541 126),Z5829,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2665,(R Z7758 u28 28),Z2665,Z2665⟩,Z3741⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4203,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1004 84),(R Z5340 u100 100),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1791,Z6849,Z1791,Z1791⟩,Z2907⟩,⟨⟨(R u7 Z341 7),(R Z4531 u102 102),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1167 71),(R (R Z5479 u107 107) u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2053,Z7074,Z2053,Z2053⟩,(R u126 Z3305 126)⟩,⟨⟨(R Z620 u29 29),(R (R Z4843 u76 76) u100 100),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R Z1363 u28 28),(R Z5697 u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u112 Z2489 112),Z7461,(R u112 Z2489 112),(R u112 Z2489 112)⟩,Z3546⟩,⟨⟨Z798,(R (R Z5010 u102 102) u124 124),Z798,Z798⟩,⟨(R u93 Z1581 93),(R Z5864 u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R (R Z2741 u54 54) u61 61),Z3809⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3864,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z859,(R Z5054 u124 124),Z859,Z859⟩,⟨Z1633,Z6740,Z1633,Z1633⟩,(R u126 Z2813 126)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4304,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u93 Z1064 93),(R (R Z5371 u102 102) u124 124),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1879,Z6892,Z1879,Z1879⟩,(R u121 Z2961 121)⟩,⟨⟨(R u65 Z418 65),Z4631,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1219 84),(R (R Z5596 u100 100) u124 124),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2204,(R Z7205 u28 28),Z2204,Z2204⟩,Z3375⟩,⟨⟨Z679,(R Z4893 u76 76),Z679,Z679⟩,⟨Z1389,(R Z5739 u102 102),Z1389,Z1389⟩,⟨(R u121 Z2551 121),Z7587,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3982 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z904 84),(R (R Z5256 u100 100) u124 124),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1659,Z6774,Z1659,Z1659⟩,Z2852⟩,⟨⟨(R u7 Z305 7),(R Z4363 u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1109,Z5407,Z1109,Z1109⟩,⟨Z1931,Z6920,Z1931,Z1931⟩,(R u121 Z3057 121)⟩,⟨⟨(R u106 Z476 106),Z4698,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u57 Z1251 57),(R Z5645 u124 124),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2339,Z7272,Z2339,Z2339⟩,Z3441⟩,⟨⟨(R u7 Z716 7),Z4947,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u93 Z1487 93),(R (R Z5805 u107 107) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2651,(R Z7734 u28 28),Z2651,Z2651⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4099,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z945 84),(R Z5301 u124 124),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1735,Z6813,Z1735,Z1735⟩,Z2872⟩,⟨⟨(R u71 Z329 71),(R Z4494 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1137 7),(R Z5449 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2012 71),(R Z6996 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3254⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4788 u76 76) u102 102),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1322,(R (R (R Z5678 u100 100) u107 107) u124 124),Z1322,Z1322⟩,⟨(R Z2426 u48 48),Z7437,(R Z2426 u48 48),(R Z2426 u48 48)⟩,Z3506⟩,⟨⟨Z754,(R (R Z4991 u100 100) u102 102),Z754,Z754⟩,⟨(R u126 Z1546 126),(R Z5833 u124 124),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u52 Z2671 52),Z7798,(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4231,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1013 84),(R Z5350 u124 124),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z1815 u100 100) u107 107),Z6860,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,Z2920⟩,⟨⟨(R u71 Z361 71),(R Z4544 u102 102),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1174 71),(R Z5486 u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u112 Z2076 112),Z7083,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3321⟩,⟨⟨(R u93 Z628 93),(R (R Z4848 u76 76) u100 100),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1368,(R Z5701 u100 100),Z1368,Z1368⟩,⟨(R u112 (R u108 Z2499 108) 112),Z7471,(R u112 (R u108 Z2499 108) 112),(R u112 (R u108 Z2499 108) 112)⟩,Z3551⟩,⟨⟨(R Z805 u76 76),(R (R Z5027 u107 107) u124 124),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1585,(R Z5869 u124 124),Z1585,Z1585⟩,Z2748,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3880,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z883,(R Z5197 u102 102),Z883,Z883⟩,⟨Z1643,Z6749,Z1643,Z1643⟩,Z2826⟩,⟨⟨Z268,Z4311,Z268,Z268⟩,⟨Z1077,(R (R Z5388 u107 107) u124 124),Z1077,Z1077⟩,⟨Z1908,Z6896,Z1908,Z1908⟩,Z3018⟩,⟨⟨(R u65 Z427 65),(R Z4644 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1223,(R Z5605 u102 102),Z1223,Z1223⟩,⟨Z2209,Z7230,Z2209,Z2209⟩,Z3385⟩,⟨⟨Z690,(R (R Z4901 u76 76) u124 124),Z690,Z690⟩,⟨Z1393,(R Z5744 u102 102),Z1393,Z1393⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7596 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3619⟩⟩,⟨⟨⟨Z35,(R Z4018 u76 76),Z35,Z35⟩,⟨Z908,(R Z5262 u102 102),Z908,Z908⟩,⟨(R u65 Z1689 65),Z6786,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2856⟩,⟨⟨(R u7 Z316 7),Z4439,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1118,Z5412,Z1118,Z1118⟩,⟨(R u7 Z1981 7),Z6938,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u106 Z486 106),Z4707,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u121 Z1271 121),(R (R (R Z5654 u100 100) u102 102) u107 107),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7286,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3449⟩,⟨⟨(R u7 Z723 7),(R Z4954 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R u93 Z1497 93) u125 125),(R (R Z5812 u107 107) u124 124),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2657,(R Z7742 u28 28),Z2657,Z2657⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4109,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z952 84),(R Z5312 u124 124),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1765,Z6832,Z1765,Z1765⟩,Z2876⟩,⟨⟨(R u71 Z333 71),(R Z4503 u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1145 7),(R Z5456 u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2019 71),Z7017,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R Z3258 u125 125)⟩,⟨⟨Z547,(R (R Z4797 u76 76) u124 124),Z547,Z547⟩,⟨(R Z1337 u122 122),(R Z5683 u100 100),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u112 Z2431 112),(R Z7445 u28 28),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3522⟩,⟨⟨Z770,(R Z4997 u100 100),Z770,Z770⟩,⟨Z1560,Z5854,Z1560,Z1560⟩,(R u52 Z2678 52),Z3780⟩⟩,⟨⟨⟨Z163,(R Z4248 u124 124),Z163,Z163⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5357 u100 100),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u52 Z1821 52),Z6868,(R u52 Z1821 52),(R u52 Z1821 52)⟩,(R Z2927 u116 116)⟩,⟨⟨(R u71 Z365 71),(R (R Z4548 u102 102) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1196,Z5498,Z1196,Z1196⟩,⟨(R u57 Z2097 57),(R Z7130 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3333⟩,⟨⟨(R u93 Z635 93),(R (R Z4855 u76 76) u102 102),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1373,(R (R Z5705 u100 100) u124 124),Z1373,Z1373⟩,⟨(R u57 Z2509 57),(R Z7502 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3568⟩,⟨⟨(R u1 Z823 1),(R Z5034 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u93 Z1591 93),Z6714,(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2758,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3884,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z891 84),(R Z5220 u124 124),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1650,(R Z6754 u28 28),Z1650,Z1650⟩,Z2839⟩,⟨⟨Z287,(R Z4326 u102 102),Z287,Z287⟩,⟨(R Z1097 u30 30),Z5393,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z1919 u102 102),Z6903,(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u57 Z3022 57)⟩,⟨⟨Z436,Z4681,Z436,Z436⟩,⟨(R u84 Z1227 84),Z5626,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2295,(R Z7249 u28 28),Z2295,Z2295⟩,Z3413⟩,⟨⟨(R Z702 u110 110),Z4929,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u84 Z1431 84),(R (R Z5750 u102 102) u124 124),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2610 u116 116) u122 122),Z7668,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4042 u76 76) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z917,(R (R Z5266 u102 102) u124 124),Z917,Z917⟩,⟨(R u65 Z1698 65),Z6795,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2860⟩,⟨⟨(R u71 Z320 71),(R (R Z4470 u100 100) u102 102),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1124,Z5416,Z1124,Z1124⟩,⟨(R u7 Z1990 7),(R Z6961 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3211⟩,⟨⟨Z500,(R Z4731 u124 124),Z500,Z500⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5659 u100 100) u102 102),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z7378,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3471⟩,⟨⟨(R u71 Z739 71),Z4961,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5823,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R Z2661 u116 116),(R Z7749 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3718⟩⟩,⟨⟨⟨Z88,(R Z4115 u124 124),Z88,Z88⟩,⟨(R u84 Z998 84),Z5321,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1782,(R Z6843 u28 28),Z1782,Z1782⟩,(R u52 Z2885 52)⟩,⟨⟨(R u7 Z337 7),(R Z4510 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1158 71),(R (R Z5462 u102 102) u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2024,Z7048,Z2024,Z2024⟩,(R u126 Z3292 126)⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4832 u76 76),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1341,(R Z5693 u100 100),Z1341,Z1341⟩,⟨(R Z2453 u107 107),(R Z7452 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3530⟩,⟨⟨(R Z783 u48 48),(R Z5001 u100 100),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R Z1574 u29 29),(R Z5858 u124 124),(R Z1574 u29 29),(R Z1574 u29 29)⟩,(R u52 (R Z2691 u20 20) 52),Z3801⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4266 u100 100),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1044 u29 29),(R (R Z5361 u100 100) u124 124),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u52 Z1828 52),Z6884,(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z369 71),(R Z4599 u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1203 u20 20),(R Z5506 u124 124),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2126 121),Z7162,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3341⟩,⟨⟨Z647,(R (R (R Z4874 u76 76) u107 107) u124 124),Z647,Z647⟩,⟨Z1377,(R (R Z5722 u102 102) u107 107),Z1377,Z1377⟩,⟨(R u121 Z2535 121),(R Z7524 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3574⟩,⟨⟨(R u65 Z840 65),Z5044,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1597,Z6720,Z1597,Z1597⟩,(R Z2767 u125 125),Z3841⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31714 ok31714)
