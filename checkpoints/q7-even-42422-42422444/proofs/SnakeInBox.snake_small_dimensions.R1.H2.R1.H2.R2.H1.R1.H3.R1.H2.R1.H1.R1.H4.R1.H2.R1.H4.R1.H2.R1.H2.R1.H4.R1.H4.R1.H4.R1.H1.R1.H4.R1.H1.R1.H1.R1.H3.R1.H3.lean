import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s39236 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3416479) (lf 7453250305681208459296) (lf 57349)) (node (lf 15235080355) (lf 7896161312436369653788) (lf 15235080355) (lf 15235080355)) (node (lf 99740291233317385788735498) (lf 8855473099850629562452) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 110620845065368920025317422) (lf 1103512761730449446) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 9731907717) (lf 8053489675) (lf 9731907717) (lf 9731907717)) (node (lf 130303739125901) (lf 1026915280154820652) (lf 130303739125901) (lf 130303739125901)) (node (lf 14295916691) (lf 1080989263351119972) (lf 14295916691) (lf 14295916691)) (node (lf 8121032793) (lf 138002265997386) (lf 8121032793) (lf 8121032793))) (node (node (lf 11879456909) (lf 119853881704459) (lf 11879456909) (lf 11879456909)) (node (lf 11437512784544503578662) (lf 116556688949302) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610245066907) (lf 137998105182220) (lf 122610245066907) (lf 122610245066907)) (node (lf 3440925) (lf 7231790286609372577804) (lf 3440925) (lf 3440925))) (node (node (lf 50031738707987) (lf 8053506072) (lf 50031738707987) (lf 50031738707987)) (node (lf 125908377215173) (lf 8855355999663247949896) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731139018789) (lf 1130512368456482842) (lf 57731139018789) (lf 57731139018789)) (node (lf 3490125) (lf 5682272796012252938260) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1597573) (lf 125353654517784) (lf 792723701350400036) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 1008892085552283676) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 121509793849541) (lf 1008923972731666518) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129856716849) (lf 1103486374122078256) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 42334217805837) (lf 963872584167505978) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449468971) (lf 8053506100) (lf 7449468971) (lf 7449468971)) (node (lf 9003002017000365523092) (lf 1103464381204840456) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523604031) (lf 16845176920) (lf 8523604031) (lf 8523604031))) (node (node (lf 14161207443) (lf 1080989264223535204) (lf 14161207443) (lf 14161207443)) (node (lf 1548475) (lf 125351439925302) (lf 1548475) (lf 1548475)) (node (lf 14832803997) (lf 1103475377126588436) (lf 14832803997) (lf 14832803997)) (node (lf 3326247) (lf 6051225687487578062860) (lf 3326247) (lf 3326247))) (node (node (lf 15944730714125) (lf 1035944469373550616) (lf 15944730714125) (lf 15944730714125)) (node (lf 118211393167559) (lf 1026930674659786824) (lf 118211393167559) (lf 118211393167559)) (node (lf 108203214782563847118798918) (lf 1130512368859136032) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3277145) (lf 6493974571253223391252) (lf 3277145) (lf 3277145)))) (node (node (node (lf 4630585349) (lf 94561490010123) (lf 8191264189316566958122) (lf 4630585349)) (node (lf 32438747504683) (lf 85770363666460) (lf 32438747504683) (lf 32438747504683)) (node (lf 7449731147) (lf 1008926171754922074) (lf 7449731147) (lf 7449731147)) (node (lf 679987) (lf 1130511271360757822) (lf 679987) (lf 679987))) (node (node (lf 253969) (lf 109959619084295) (lf 253969) (lf 253969)) (node (lf 62125695672337) (lf 117655797940276) (lf 62125695672337) (lf 62125695672337)) (node (lf 999917328870719638) (lf 1130512367248523272) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3293443) (lf 7453160220494521352200) (lf 3293443) (lf 3293443))) (node (node (lf 116558232961156) (lf 9329164394) (lf 116558232961156) (lf 116558232961156)) (node (lf 1564849) (lf 900822188109135930) (lf 1564849) (lf 1564849)) (node (lf 122610245099727) (lf 137998642249748) (lf 122610245099727) (lf 122610245099727)) (node (lf 3375413) (lf 738667310608580620) (lf 3375413) (lf 3375413))) (node (node (lf 2214846491) (lf 1080989262411497496) (lf 2214846491) (lf 2214846491)) (node (lf 48933703852103) (lf 981896877409255500) (lf 48933703852103) (lf 48933703852103)) (node (lf 57731273498697) (lf 1130507971080994852) (lf 57731273498697) (lf 57731273498697)) (node (lf 3178857) (lf 7453367392674450538516) (lf 3178857) (lf 3178857)))) (node (node (node (lf 13221798021) (lf 94566053412875) (lf 13221798021) (lf 13221798021)) (node (lf 837764100167843978) (lf 8043699245025388494892) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 62128917192777) (lf 8855464099248444571744) (lf 62128917192777) (lf 62128917192777)) (node (lf 1728691) (lf 134703328591940) (lf 1728691) (lf 1728691))) (node (node (lf 1695879) (lf 1026937269984591883) (lf 1695879) (lf 1695879)) (node (lf 132503030833297) (lf 8456585268) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526426865737) (lf 1130488178260787212) (lf 66526426865737) (lf 66526426865737)) (node (lf 3244303) (lf 891787498379329544) (lf 3244303) (lf 3244303))) (node (node (lf 48929945346069) (lf 85769960259608) (lf 48929945346069) (lf 48929945346069)) (node (lf 15235375299) (lf 1008908578226700346) (lf 15235375299) (lf 15235375299)) (node (lf 15101313244) (lf 134700241387542) (lf 15101313244) (lf 15101313244)) (node (lf 3277119) (lf 7010555458514021908492) (lf 3277119) (lf 3277119))) (node (node (lf 10625756950164884619280) (lf 1035913683047710748) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 110514274869385) (lf 8265105231896812109908) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175177933) (lf 1130500274633703462) (lf 16175177933) (lf 16175177933)) (node (lf 3342703) (lf 82470352125974) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 548869) (lf 85770966892568) (lf 6494019616045590200356) (lf 548869)) (node (lf 55528894341157) (lf 8855392004271011168284) (lf 55528894341157) (lf 55528894341157)) (node (lf 927853687049044106) (lf 116556286476372) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 132507192058031) (lf 1130507971483648042) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 106507) (lf 9329164340) (lf 106507) (lf 106507)) (node (lf 8707709976289488486564) (lf 8855473077860397006892) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698569923) (lf 126452293779558) (lf 14698569923) (lf 14698569923)) (node (lf 2056429) (lf 1130534361910591562) (lf 2056429) (lf 2056429))) (node (node (lf 792721505079361672) (lf 119856096542810) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 34638576050203) (lf 117655797940278) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224371956933029675162) (lf 134699570495500) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178785) (lf 666609716570521612) (lf 3178785) (lf 3178785))) (node (node (lf 85232590957989897410068490) (lf 102263037575192) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8412670172896167502018) (lf 954873080219074632) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1603338648727093284) (lf 1130525562596212762) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3244369) (lf 7453160227091591118868) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1597575) (lf 9060728856) (lf 7453376409769309945894) (lf 1597575)) (node (lf 11879637157) (lf 8855464061865049227292) (lf 11879637157) (lf 11879637157)) (node (lf 990904631520952460) (lf 1026938371241181270) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7583965233) (lf 1103492971191943216) (lf 7583965233) (lf 7583965233))) (node (node (lf 81000834017453136398098442) (lf 1026922976333217803) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11879702699) (lf 102262634922036) (lf 11879702699) (lf 11879702699)) (node (lf 52232775720983) (lf 1130491476527284232) (lf 52232775720983) (lf 52232775720983)) (node (lf 1040497) (lf 138003608305758) (lf 1040497) (lf 1040497))) (node (node (lf 1220629) (lf 125353386295396) (lf 1220629) (lf 1220629)) (node (lf 1548445) (lf 126450951569462) (lf 1548445) (lf 1548445)) (node (lf 69825498701915) (lf 1103486372243030036) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260715) (lf 7010456379322219577356) (lf 3260715) (lf 3260715))) (node (node (lf 1279038238836817932) (lf 1008923970718318616) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 127008023044291) (lf 1035937873914544200) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805726941383) (lf 134700912541728) (lf 135805726941383) (lf 135805726941383)) (node (lf 3473755) (lf 720657310145576980) (lf 3473755) (lf 3473755)))) (node (node (node (lf 2483200005) (lf 837764098019508268) (lf 8781560015069509140550) (lf 2483200005)) (node (lf 58827831894059) (lf 94566456131628) (lf 58827831894059) (lf 58827831894059)) (node (lf 13893198023) (lf 1035947768177016922) (lf 13893198023) (lf 13893198023)) (node (lf 2007267) (lf 138001460691006) (lf 2007267) (lf 2007267))) (node (node (lf 647179) (lf 1026932871938015243) (lf 647179) (lf 647179)) (node (lf 1369155862660497424) (lf 123152416636980) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 9076798001593970114710) (lf 137997836746760) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3211529) (lf 7305604282303086018568) (lf 3211529) (lf 3211529))) (node (node (lf 47832447000599) (lf 131949851967499) (lf 47832447000599) (lf 47832447000599)) (node (lf 1548449) (lf 918836585679126586) (lf 1548449) (lf 1548449)) (node (lf 123160269340878) (lf 1103469879702585366) (lf 123160269340878) (lf 123160269340878)) (node (lf 3506485) (lf 6272640659568023879692) (lf 3506485) (lf 3506485))) (node (node (lf 2080595991) (lf 1080990361923141656) (lf 2080595991) (lf 2080595991)) (node (lf 48933166964745) (lf 8486529206778466173004) (lf 48933166964745) (lf 48933166964745)) (node (lf 66528037642341) (lf 1130514568150859812) (lf 66528037642341) (lf 66528037642341)) (node (lf 3342697) (lf 81370840498196) (lf 3342697) (lf 3342697)))) (node (node (node (lf 581639) (lf 102263909990452) (lf 581639) (lf 581639)) (node (lf 26941055131661) (lf 8265096202707324796972) (lf 26941055131661) (lf 26941055131661)) (node (lf 101553901350691461298454544) (lf 1035951068054077536) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8523817079) (lf 1130514570432561222) (lf 8523817079) (lf 8523817079))) (node (node (lf 1140957193) (lf 116556286296075) (lf 1140957193) (lf 1140957193)) (node (lf 16174686353) (lf 981886979388424246) (lf 16174686353) (lf 16174686353)) (node (lf 66526963769369) (lf 1103473177566429196) (lf 66526963769369) (lf 66526963769369)) (node (lf 3195157) (lf 8781541966586139164680) (lf 3195157) (lf 3195157))) (node (node (lf 18143619751945) (lf 1008900880973791256) (lf 18143619751945) (lf 18143619751945)) (node (lf 55531042054213) (lf 1026922978078392378) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101296800) (lf 1130525562327777302) (lf 15101296800) (lf 15101296800)) (node (lf 3162439) (lf 792710507210866700) (lf 3162439) (lf 3162439))) (node (node (lf 15100813457) (lf 954848888547098652) (lf 15100813457) (lf 15100813457)) (node (lf 110514207752328) (lf 981901275053113428) (lf 110514207752328) (lf 110514207752328)) (node (lf 15906480301) (lf 1130511269750145062) (lf 15906480301) (lf 15906480301)) (node (lf 3424627) (lf 7305631313796454940698) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 548875) (lf 9328558104) (lf 765702101975515172) (lf 548875)) (node (lf 15369281699) (lf 8265105201110486532124) (lf 15369281699) (lf 15369281699)) (node (lf 1679437) (lf 116556689244244) (lf 1679437) (lf 1679437)) (node (lf 131957436039342) (lf 134701583564842) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1155211) (lf 119856096297014) (lf 1155211) (lf 1155211)) (node (lf 8707709976289488437388) (lf 94566053920812) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1531272257522516036) (lf 131949449314410) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2007261) (lf 138003608223824) (lf 2007261) (lf 2007261))) (node (node (lf 1812127763) (lf 123152416636939) (lf 1812127763) (lf 1812127763)) (node (lf 105016045559979) (lf 119853881704502) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101305051) (lf 1130485979774369812) (lf 15101305051) (lf 15101305051)) (node (lf 3178789) (lf 5682272791614206427148) (lf 3178789) (lf 3178789))) (node (node (lf 837755303000948874) (lf 109959216431128) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 8412670172896167501956) (lf 963880279876485192) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1099004218327990436) (lf 1130493677161185312) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3391829) (lf 6125012668180596998164) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1335443) (lf 837755301926486044) (lf 7305703380186586021930) (lf 1335443)) (node (lf 11879637129) (lf 8855473069064303984668) (lf 11879637129) (lf 11879637129)) (node (lf 1062970472097415308) (lf 117655798104150) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507124990128) (lf 134701986283568) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 112711552835717) (lf 1080966172666970123) (lf 112711552835717) (lf 112711552835717)) (node (lf 11745452199) (lf 112158239719476) (lf 11745452199) (lf 11745452199)) (node (lf 103367511432038939215151126) (lf 1130494775062216712) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 925793) (lf 5460866824533992112136) (lf 925793) (lf 925793))) (node (node (lf 29139004465157) (lf 126453166309478) (lf 29139004465157) (lf 29139004465157)) (node (lf 34638576148511) (lf 131948912394294) (lf 34638576148511) (lf 34638576148511)) (node (lf 69825364451415) (lf 1130512368053829652) (lf 69825364451415) (lf 69825364451415)) (node (lf 3506477) (lf 6272613637970259607564) (lf 3506477) (lf 3506477))) (node (node (lf 86322065875085) (lf 117656200593432) (lf 86322065875085) (lf 86322065875085)) (node (lf 8486466154191170060422) (lf 1080973870188331080) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1108016365720846534) (lf 137999447556128) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3514795) (lf 6272640663966070390804) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000343173) (lf 954857688331354156) (lf 1071967769371410506) (lf 10000343173)) (node (lf 90068884532267570048622602) (lf 94566456148012) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040714439) (lf 1080983764853407834) (lf 16040714439) (lf 16040714439)) (node (lf 2023651) (lf 138001460822078) (lf 2023651) (lf 2023651))) (node (node (lf 81605370723245044590002182) (lf 1080976070084001868) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1450159) (lf 1080989262411497524) (lf 1450159) (lf 1450159)) (node (lf 66526963769431) (lf 134699302060040) (lf 66526963769431) (lf 66526963769431)) (node (lf 3326217) (lf 8781397851398063046664) (lf 3326217) (lf 3326217))) (node (node (lf 84023517546408279848181766) (lf 9329164408) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4765294659) (lf 8043744288718243676218) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018337) (lf 1130494776001740822) (lf 53332690018337) (lf 53332690018337)) (node (lf 3424567) (lf 7231889365801174908940) (lf 3424567) (lf 3424567))) (node (node (lf 6375596055) (lf 8456585240) (lf 6375596055) (lf 6375596055)) (node (lf 44535120437257) (lf 8855473095452583051340) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282160193960349040712) (lf 1103503965503078436) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3457387) (lf 6272613643467817746454) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1630343) (lf 116557561364532) (lf 1630343) (lf 1630343)) (node (lf 1351106279510458380) (lf 963864886311043116) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 6107603027) (lf 1080987064327864416) (lf 6107603027) (lf 6107603027)) (node (lf 8523800679) (lf 138001997561926) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214731785) (lf 117654858416139) (lf 2214731785) (lf 2214731785)) (node (lf 3959873587) (lf 1080966172666970166) (lf 3959873587) (lf 3959873587)) (node (lf 52232909840411) (lf 1103478675124649996) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293463) (lf 5534689831825006821388) (lf 3293463) (lf 3293463))) (node (node (lf 10330573015638421454868) (lf 116553870114840) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 112713432342723) (lf 1035930177333149754) (lf 112713432342723) (lf 112713432342723)) (node (lf 7181492323) (lf 1130491477735243802) (lf 7181492323) (lf 7181492323)) (node (lf 3293511) (lf 7453376395475658784780) (lf 3293511) (lf 3293511))) (node (node (lf 2885984291) (lf 85770363125788) (lf 2885984291) (lf 2885984291)) (node (lf 58829174317131) (lf 8855446078252865290324) (lf 58829174317131) (lf 58829174317131)) (node (lf 69826572574827) (lf 134701315129382) (lf 69826572574827) (lf 69826572574827)) (node (lf 3252619) (lf 6272640667264605274138) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 77978150488493595035746308) (lf 112159514787864) (lf 8781415881189735350308) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 8265123215508996046876) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 981902374967394390) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856913489) (lf 1130525563669954602) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1155085) (lf 131950724382774) (lf 1155085) (lf 1155085)) (node (lf 4228259887) (lf 94566456688684) (lf 4228259887) (lf 4228259887)) (node (lf 117112149942421) (lf 1103458883646619656) (lf 117112149942421) (lf 117112149942421)) (node (lf 1810621) (lf 138004682096720) (lf 1810621) (lf 1810621))) (node (node (lf 12013707411) (lf 123153356161035) (lf 12013707411) (lf 12013707411)) (node (lf 9224227824150620029082) (lf 123152416636982) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101305045) (lf 1103472078591655956) (lf 15101305045) (lf 15101305045)) (node (lf 3211559) (lf 7231799293808627335180) (lf 3211559) (lf 3211559))) (node (node (lf 981886983751221386) (lf 112158239719448) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 98530627489893313900199942) (lf 1008916276150272072) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61029942616135) (lf 1103478676466827296) (lf 61029942616135) (lf 61029942616135)) (node (lf 3539285) (lf 7453178241490100633620) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1089541) (lf 1080949679992307723) (lf 8781442906086034505770) (lf 1089541)) (node (lf 1351817) (lf 85769960898588) (lf 1351817) (lf 1351817)) (node (lf 6376005711) (lf 8412724223781565628506) (lf 6376005711) (lf 6376005711)) (node (lf 974931) (lf 134701986414640) (lf 974931) (lf 974931))) (node (node (lf 7527046280383705464964) (lf 918844284475113544) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040452263) (lf 1035944469373550644) (lf 16040452263) (lf 16040452263)) (node (lf 118211661586583) (lf 1130500272620437512) (lf 118211661586583) (lf 118211661586583)) (node (lf 3219847) (lf 7453115184498247565320) (lf 3219847) (lf 3219847))) (node (node (lf 117108525670547) (lf 131950724382826) (lf 117108525670547) (lf 117108525670547)) (node (lf 11732696719070832476190) (lf 131949851967542) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 105785658223678075989245982) (lf 134700107235348) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3244337) (lf 6272631652368769122316) (lf 3244337) (lf 3244337))) (node (node (lf 8117414157133615939732) (lf 1080987063388209176) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 44535120453701) (lf 954875279644983372) (lf 44535120453701) (lf 44535120453701)) (node (lf 1108016365720617126) (lf 1103475378200330276) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3457381) (lf 765693306419363860) (lf 3457381) (lf 3457381)))) (node (node (node (lf 11074117765) (lf 1008900883859898412) (lf 11074117765) (lf 11074117765)) (node (lf 102816082649251) (lf 837764095804915756) (lf 102816082649251) (lf 102816082649251)) (node (lf 62127843434569) (lf 1080983765792981082) (lf 62127843434569) (lf 62127843434569)) (node (lf 2056403) (lf 134703328395332) (lf 2056403) (lf 2056403))) (node (node (lf 1695889) (lf 112158642372619) (lf 1695889) (lf 1695889)) (node (lf 11879686289) (lf 1080990361923141684) (lf 11879686289) (lf 11879686289)) (node (lf 66526426882073) (lf 1103463281961631756) (lf 66526426882073) (lf 66526426882073)) (node (lf 3293453) (lf 7305793433487435923464) (lf 3293453) (lf 3293453))) (node (node (lf 14362534022) (lf 963856087935844376) (lf 14362534022) (lf 14362534022)) (node (lf 13624713411) (lf 8486484160886587736122) (lf 13624713411) (lf 13624713411)) (node (lf 6510288977) (lf 1130507970141470742) (lf 6510288977) (lf 6510288977)) (node (lf 3473723) (lf 765688908372852748) (lf 3473723) (lf 3473723))) (node (node (lf 53328528777241) (lf 8043555121041219354652) (lf 53328528777241) (lf 53328528777241)) (node (lf 57730333810761) (lf 112158642618444) (lf 57730333810761) (lf 57730333810761)) (node (lf 1630363545429098538) (lf 1103512761596231716) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3244399) (lf 7453250300183650320406) (lf 3244399) (lf 3244399)))) (node (node (node (lf 79791760533807327459983364) (lf 7113965579) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 97318390292621) (lf 981879285223211052) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107586579) (lf 1035953267077333092) (lf 6107586579) (lf 6107586579)) (node (lf 7986798647) (lf 1103512763877933126) (lf 7986798647) (lf 7986798647))) (node (node (lf 5436088337) (lf 1035947770123173978) (lf 5436088337) (lf 5436088337)) (node (lf 169328347856916) (lf 109959619084342) (lf 169328347856916) (lf 169328347856916)) (node (lf 1558295504352788506) (lf 1130512367516958732) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195163) (lf 6124985642184786214924) (lf 3195163) (lf 3195163))) (node (node (lf 50029859676187) (lf 126450682724376) (lf 50029859676187) (lf 50029859676187)) (node (lf 125908377182403) (lf 1080966173204283450) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007331) (lf 1103478676064174106) (lf 15504007331) (lf 15504007331)) (node (lf 3342667) (lf 909804097522712588) (lf 3342667) (lf 3342667))) (node (node (lf 12013838499) (lf 900805695837372444) (lf 12013838499) (lf 12013838499)) (node (lf 58829979607107) (lf 8855464092651374805076) (lf 58829979607107) (lf 58829979607107)) (node (lf 69826438324303) (lf 1103503965637296166) (lf 69826438324303) (lf 69826438324303)) (node (lf 3473785) (lf 7305676349792728727578) (lf 3473785) (lf 3473785)))))) (node (node (node (node (node (lf 90117) (lf 3359103) (lf 765699903489130528) (lf 90117)) (node (lf 15235113123) (lf 8412670146501176623132) (lf 15235113123) (lf 15235113123)) (node (lf 120410416455883) (lf 1035944470581657684) (lf 120410416455883) (lf 120410416455883)) (node (lf 110621361578709332567638062) (lf 1130534359494672422) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 13490069641) (lf 9329115188) (lf 13490069641) (lf 13490069641)) (node (lf 97318390243469) (lf 1026915281094344748) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698602707) (lf 125352782266468) (lf 14698602707) (lf 14698602707)) (node (lf 1693419988264484952) (lf 1130525565817438282) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 10805715081) (lf 1080983764853276683) (lf 10805715081) (lf 10805715081)) (node (lf 11437512784544503578646) (lf 981902372551442486) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610245001371) (lf 137998105247756) (lf 122610245001371) (lf 122610245001371)) (node (lf 3473693) (lf 7305577262904345001996) (lf 3473693) (lf 3473693))) (node (node (lf 85231410240267290920763402) (lf 8456159256) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 117111478853765) (lf 918844283200045128) (lf 117111478853765) (lf 117111478853765)) (node (lf 1603338648727339076) (lf 1130514567479771162) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3539277) (lf 5903633724897170210836) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1138823) (lf 9329000472) (lf 1071946878650482724) (lf 1138823)) (node (lf 15503515811) (lf 1008892086491807772) (lf 15503515811) (lf 15503515811)) (node (lf 130305886871749) (lf 8486529212276024311894) (lf 130305886871749) (lf 130305886871749)) (node (lf 7584161873) (lf 1130507971886301232) (lf 7584161873) (lf 7584161873))) (node (node (lf 80999653353768227677749252) (lf 981886982408585274) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228243495) (lf 8456159284) (lf 4228243495) (lf 4228243495)) (node (lf 1098999269653250196) (lf 1130485978969063432) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 69826438225983) (lf 134706147213400) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12013756563) (lf 125353386246244) (lf 12013756563) (lf 12013756563)) (node (lf 12685107373) (lf 1080989262411497526) (lf 12685107373) (lf 12685107373)) (node (lf 14832738461) (lf 1130496974890811412) (lf 14832738461) (lf 14832738461)) (node (lf 3162411) (lf 6125012663782550487052) (lf 3162411) (lf 3162411))) (node (node (lf 18143888187405) (lf 1080980466318344216) (lf 18143888187405) (lf 18143888187405)) (node (lf 127007486189767) (lf 1035937872572366920) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407143526599) (lf 1130514567882424352) (lf 131407143526599) (lf 131407143526599)) (node (lf 3359067) (lf 7010483405318030360596) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1409392645) (lf 94567328546860) (lf 909834882774548548) (lf 1409392645)) (node (lf 58827026571307) (lf 1008900880973856812) (lf 58827026571307) (lf 58827026571307)) (node (lf 6375989319) (lf 8855464095949909688410) (lf 6375989319) (lf 6375989319)) (node (lf 1666396739890462770) (lf 1130512370872401982) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 647185) (lf 109960223506504) (lf 647185) (lf 647185)) (node (lf 1369121227842879504) (lf 117656200593460) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1108007568553951382) (lf 1103492968507588616) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3318163) (lf 675614716802023432) (lf 3318163) (lf 3318163))) (node (node (lf 954848892909928580) (lf 131949449314311) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1564833) (lf 900822188511789114) (lf 1564833) (lf 1564833)) (node (lf 1008928926708973774) (lf 1103512760522489876) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3391797) (lf 8191093036038052151308) (lf 3391797) (lf 3391797))) (node (node (lf 2214846487) (lf 125352379449368) (lf 2214846487) (lf 2214846487)) (node (lf 57729796874311) (lf 1008918473831350348) (lf 57729796874311) (lf 57729796874311)) (node (lf 66528037642343) (lf 1103489671851704356) (lf 66528037642343) (lf 66528037642343)) (node (lf 3211625) (lf 882786896194338836) (lf 3211625) (lf 3211625)))) (node (node (node (lf 73735) (lf 94567329103916) (lf 73735) (lf 73735)) (node (lf 837765199679471754) (lf 918828890037256236) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 101553310987325458780586000) (lf 1026943868396666976) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 9224480056518695862450) (lf 138001863475268) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1695919) (lf 116555346771979) (lf 1695919) (lf 1695919)) (node (lf 1450129) (lf 131949449314356) (lf 1450129) (lf 1450129)) (node (lf 66526426865689) (lf 1130491476795719692) (lf 66526426865689) (lf 66526426865689)) (node (lf 3260687) (lf 891787498916200456) (lf 3260687) (lf 3260687))) (node (node (lf 18143619768329) (lf 85770362912792) (lf 18143619768329) (lf 18143619768329)) (node (lf 1613893) (lf 1008908579568877626) (lf 1613893) (lf 1613893)) (node (lf 123709958095008) (lf 137998776270870) (lf 123709958095008) (lf 123709958095008)) (node (lf 3350935) (lf 7453277316283856453644) (lf 3350935) (lf 3350935))) (node (node (lf 10805813393) (lf 1080949679992504348) (lf 10805813393) (lf 10805813393)) (node (lf 13490503876) (lf 8486466160781729382484) (lf 13490503876) (lf 13490503876)) (node (lf 16175177901) (lf 1103486373450989606) (lf 16175177901) (lf 16175177901)) (node (lf 3482023) (lf 6051252716781923729434) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 286727) (lf 85771235328024) (lf 7010528450110397169700) (lf 286727)) (node (lf 10773132750418740527108) (lf 954848890963263516) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 981897982156300426) (lf 116556689129556) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 131957436235982) (lf 1130511270018580522) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 221195) (lf 102258474139655) (lf 221195) (lf 221195)) (node (lf 8707655931444491223180) (lf 1035922480349102124) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698569875) (lf 1080990362460094566) (lf 14698569875) (lf 14698569875)) (node (lf 2056413) (lf 16442392656) (lf 2056413) (lf 2056413))) (node (node (lf 1204243) (lf 119855828156506) (lf 1204243) (lf 1204243)) (node (lf 1414164371814629418) (lf 117656200593462) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9224371956933029609626) (lf 137998105378828) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244321) (lf 8191020978444014092300) (lf 3244321) (lf 3244321))) (node (node (lf 102814874558611) (lf 954873077803057176) (lf 102814874558611) (lf 102814874558611)) (node (lf 8412634141899923931268) (lf 954873080621727816) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 130307497435301) (lf 137999044902938) (lf 130307497435301) (lf 130307497435301)) (node (lf 3293521) (lf 675621313334919188) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1204363) (lf 774704907143184412) (lf 909818391173873702) (lf 1204363)) (node (lf 1368229) (lf 1026906485001322524) (lf 1368229) (lf 1368229)) (node (lf 1062962225558880396) (lf 8855473100950141190230) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507192107185) (lf 1130514568956166192) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 81000834017453136196747268) (lf 1035930178205564986) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11879702695) (lf 102263037575220) (lf 11879702695) (lf 11879702695)) (node (lf 48934106488855) (lf 1103472077786349576) (lf 48934106488855) (lf 48934106488855)) (node (lf 1040481) (lf 1130534363252768862) (lf 1040481) (lf 1040481))) (node (node (lf 29139004497941) (lf 125352782102539) (lf 29139004497941) (lf 29139004497941)) (node (lf 12684992669) (lf 1080990361923141686) (lf 12684992669) (lf 12684992669)) (node (lf 69825498701911) (lf 1130507970007253012) (lf 69825498701911) (lf 69825498701911)) (node (lf 3375405) (lf 7305604284502109274124) (lf 3375405) (lf 3375405))) (node (node (lf 1279039888305586188) (lf 1035945568885194776) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 127008023109831) (lf 109959216709704) (lf 127008023109831) (lf 127008023109831)) (node (lf 135805726941351) (lf 1103503965234642976) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490139) (lf 6272631656766815633428) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630683653) (lf 900814488306286603) (lf 108857557385286) (lf 4630683653)) (node (lf 58827831861283) (lf 981879282806997036) (lf 58827831861283) (lf 58827831861283)) (node (lf 14966972619) (lf 8855473103149164445786) (lf 14966972619) (lf 14966972619)) (node (lf 2007251) (lf 1103503967247908926) (lf 2007251) (lf 2007251))) (node (node (lf 385055) (lf 112157300195339) (lf 385055) (lf 385055)) (node (lf 1369155862660481040) (lf 123153356161076) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 53332287348821) (lf 134699301928968) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227913) (lf 6272631650169745866760) (lf 3227913) (lf 3227913))) (node (node (lf 84022336846697872777953286) (lf 131950724497520) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1450145) (lf 918836586618650682) (lf 1450145) (lf 1450145)) (node (lf 122610177982670) (lf 1130491477466808342) (lf 122610177982670) (lf 122610177982670)) (node (lf 3522869) (lf 7453232280287582666764) (lf 3522869) (lf 3522869))) (node (node (lf 4228112411) (lf 126451891093528) (lf 4228112411) (lf 4228112411)) (node (lf 57729259986953) (lf 8855464088253328293964) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129454227529) (lf 134701180911652) (lf 62129454227529) (lf 62129454227529)) (node (lf 3359083) (lf 1071938082557460500) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1122439) (lf 112155286732811) (lf 1122439) (lf 1122439)) (node (lf 24741897609229) (lf 8855392013067104190508) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553901350691461164236816) (lf 123153356243040) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8121147495) (lf 134703462613062) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214731789) (lf 116557561659476) (lf 2214731789) (lf 2214731789)) (node (lf 1466419) (lf 1008908577555300406) (lf 1466419) (lf 1466419)) (node (lf 66526426767385) (lf 1130494775330652172) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162391) (lf 74772696924168) (lf 3162391) (lf 3162391))) (node (node (lf 48930482233365) (lf 1026915279751708696) (lf 48930482233365) (lf 48930482233365)) (node (lf 55531042086981) (lf 1035930175990972474) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859683) (lf 134700241584150) (lf 1859683) (lf 1859683)) (node (lf 3211591) (lf 7453340366678639755276) (lf 3211591) (lf 3211591))) (node (node (lf 123156108116112) (lf 1008892084880850972) (lf 123156108116112) (lf 123156108116112)) (node (lf 13490503816) (lf 981901275455766612) (lf 13490503816) (lf 13490503816)) (node (lf 1080994217999302828) (lf 1103490771497566246) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3473779) (lf 7453205266386399789082) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 286739) (lf 9328574488) (lf 765702102512386084) (lf 286739)) (node (lf 15369347237) (lf 8855401011470265925660) (lf 15369347237) (lf 15369347237)) (node (lf 44535388921925) (lf 8412697199984778100822) (lf 44535388921925) (lf 44535388921925)) (node (lf 1080995317645164718) (lf 138000118448170) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1269899) (lf 123154631229494) (lf 1269899) (lf 1269899)) (node (lf 1433647) (lf 94566456573996) (lf 1433647) (lf 1433647)) (node (lf 1531272257522515988) (lf 131949851967594) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2007229) (lf 16442523728) (lf 2007229) (lf 2007229))) (node (node (lf 5570256915) (lf 123154631311456) (lf 5570256915) (lf 5570256915)) (node (lf 105015911276715) (lf 1080983764853276726) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832853205) (lf 1130488178797658132) (lf 14832853205) (lf 14832853205)) (node (lf 3195173) (lf 6051207673089068548108) (lf 3195173) (lf 3195173))) (node (node (lf 981870491076804746) (lf 109959619084312) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1630279) (lf 981894677983346760) (lf 1630279) (lf 1630279)) (node (lf 9003074083391570215076) (lf 1103473178908606496) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3424597) (lf 6272586620770541846548) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1597587) (lf 954848891969896476) (lf 7453277332776530870314) (lf 1597587)) (node (lf 1368201) (lf 1035913684256079900) (lf 1368201) (lf 1368201)) (node (lf 1695823) (lf 1080981566367072342) (lf 1695823) (lf 1695823)) (node (lf 16175186096) (lf 138000521166896) (lf 16175186096) (lf 16175186096))) (node (node (lf 112711552966797) (lf 1080966174479351866) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819226795) (lf 112158642372660) (lf 12819226795) (lf 12819226795)) (node (lf 103367511405016791359471638) (lf 1103475376321282056) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3162371) (lf 5534653800828964536328) (lf 3162371) (lf 3162371))) (node (node (lf 46732801187861) (lf 126452293746699) (lf 46732801187861) (lf 46732801187861)) (node (lf 69823216705591) (lf 8053932086) (lf 69823216705591) (lf 69823216705591)) (node (lf 105784551419033653416149022) (lf 1130514567077117972) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3522861) (lf 7010483400919983849484) (lf 3522861) (lf 3522861))) (node (node (lf 88521223348365) (lf 119854821228568) (lf 88521223348365) (lf 88521223348365)) (node (lf 8486466157489772093574) (lf 109959619477576) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1108016365720846502) (lf 1130534359092019232) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3375461) (lf 6494019607249497178132) (lf 3375461) (lf 3375461)))) (node (node (node (lf 11074084997) (lf 963864887586111532) (lf 6980042832) (lf 11074084997)) (node (lf 90068884532267569981440010) (lf 7379535393577343860780) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040845519) (lf 119854821359706) (lf 16040845519) (lf 16040845519)) (node (lf 2023635) (lf 1130534361105285182) (lf 2023635) (lf 2023635))) (node (node (lf 1187979) (lf 112158239719431) (lf 1187979) (lf 1187979)) (node (lf 16174686383) (lf 125352379449396) (lf 16174686383) (lf 16174686383)) (node (lf 53332287348761) (lf 137997836943368) (lf 53332287348761) (lf 53332287348761)) (node (lf 3178765) (lf 6494019600652427411464) (lf 3178765) (lf 3178765))) (node (node (lf 84023517546408279781031942) (lf 85765531074584) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 5570601027) (lf 963872582892437562) (lf 5570601027) (lf 5570601027)) (node (lf 6510338129) (lf 1130496975025029142) (lf 6510338129) (lf 6510338129)) (node (lf 3359035) (lf 7305676342096147333132) (lf 3359035) (lf 3359035))) (node (node (lf 6375858207) (lf 131949449314328) (lf 6375858207) (lf 6375858207)) (node (lf 57730333745221) (lf 1035940072535146572) (lf 57730333745221) (lf 57730333745221)) (node (lf 13282196226605860044872) (lf 1130525563267301412) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3506539) (lf 6272631657866327261206) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1122313) (lf 119852807651339) (lf 1122313) (lf 1122313)) (node (lf 1351104630041640972) (lf 963864886713696300) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5704933395) (lf 123153759010912) (lf 5704933395) (lf 5704933395)) (node (lf 8523800663) (lf 1130525565549002822) (lf 8523800663) (lf 8523800663))) (node (node (lf 3288473609) (lf 117655797940235) (lf 3288473609) (lf 3288473609)) (node (lf 12550824099) (lf 102262634922038) (lf 12550824099) (lf 12550824099)) (node (lf 1558297154224275530) (lf 1130500272888872972) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326231) (lf 5682263784414951669772) (lf 3326231) (lf 3326231))) (node (node (lf 10330573015638421438472) (lf 117653515960344) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 117111478853827) (lf 1080966172667363386) (lf 117111478853827) (lf 117111478853827)) (node (lf 15504023779) (lf 1130493676758532122) (lf 15504023779) (lf 15504023779)) (node (lf 3342663) (lf 909804095912099852) (lf 3342663) (lf 3342663))) (node (node (lf 2886000675) (lf 7822257242551085383708) (lf 2886000675) (lf 2886000675)) (node (lf 50032947060803) (lf 1008922872817385556) (lf 50032947060803) (lf 50032947060803)) (node (lf 69826572574823) (lf 137999850012710) (lf 69826572574823) (lf 69826572574823)) (node (lf 3375481) (lf 6494019610548032061466) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1138821) (lf 116557292929048) (lf 7010555471708161441828) (lf 1138821)) (node (lf 10846928735012479320070) (lf 981870488727535644) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1495239061920104516) (lf 8412724221582542372950) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 62129856913457) (lf 134701583761450) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 24740152582149) (lf 9329115190) (lf 24740152582149) (lf 24740152582149)) (node (lf 7449485359) (lf 116553870131252) (lf 7449485359) (lf 7449485359)) (node (lf 1098999269653364932) (lf 1130480481410842632) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1126034063100707004) (lf 134705073340504) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 14161191059) (lf 123154631426144) (lf 14161191059) (lf 14161191059)) (node (lf 9224227824150619963546) (lf 123153356161078) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101305037) (lf 1130493676355878932) (lf 15101305037) (lf 15101305037)) (node (lf 3227943) (lf 7453160222693544607756) (lf 3227943) (lf 3227943))) (node (node (lf 1286173) (lf 963886874261880856) (lf 1286173) (lf 1286173)) (node (lf 98531217785703672605851654) (lf 8486529204579442917448) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029942616103) (lf 1130500274231050272) (lf 61029942616103) (lf 61029942616103)) (node (lf 3359063) (lf 693635712381304852) (lf 3359063) (lf 3359063)))) (node (node (node (lf 872488965) (lf 85769960259595) (lf 7453340383171314171946) (lf 872488965)) (node (lf 1450121) (lf 85770363551772) (lf 1450121) (lf 1450121)) (node (lf 7449747535) (lf 8486511200076538052698) (lf 7449747535) (lf 7449747535)) (node (lf 974899) (lf 138000521297968) (lf 974899) (lf 974899))) (node (node (lf 7527046286980976582794) (lf 1026930672914726923) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16040583343) (lf 1080980466318344244) (lf 16040583343) (lf 16040583343)) (node (lf 135804653068487) (lf 1130507969201946632) (lf 135804653068487) (lf 135804653068487)) (node (lf 3252619) (lf 5682263782215928414216) (lf 3252619) (lf 3252619))) (node (node (lf 117108525670533) (lf 8053932043) (lf 117108525670533) (lf 117108525670533)) (node (lf 12819325103) (lf 8456699958) (lf 12819325103) (lf 12819325103)) (node (lf 123710025195735) (lf 1103503964429336596) (lf 123710025195735) (lf 123710025195735)) (node (lf 3260721) (lf 7010501415318493364236) (lf 3260721) (lf 3260721))) (node (node (lf 8117414157133615939724) (lf 123153356161048) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 48933166964805) (lf 963882478497087564) (lf 48933166964805) (lf 48933166964805)) (node (lf 9076870067985174806694) (lf 1130496975964553252) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3506533) (lf 7010555462912068419604) (lf 3506533) (lf 3506533)))) (node (node (node (lf 13221601413) (lf 94565113888779) (lf 13221601413) (lf 13221601413)) (node (lf 6862972516324592599178) (lf 837764097147093036) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 53331750395977) (lf 119855224127578) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056371) (lf 138001863278660) (lf 2056371) (lf 2056371))) (node (node (lf 1433739) (lf 112159515197516) (lf 1433739) (lf 1433739)) (node (lf 16174686381) (lf 126451891093556) (lf 16174686381) (lf 16174686381)) (node (lf 53332287332425) (lf 1130484879725854732) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326221) (lf 7453367386077380771848) (lf 3326221) (lf 3326221))) (node (node (lf 117657878806662) (lf 1026906483658555416) (lf 117657878806662) (lf 117657878806662)) (node (lf 14161584323) (lf 981886980462428218) (lf 14161584323) (lf 14161584323)) (node (lf 53332287299617) (lf 1103489670912180246) (lf 53332287299617) (lf 53332287299617)) (node (lf 3506491) (lf 8191120057635816423436) (lf 3506491) (lf 3506491))) (node (node (lf 10625473221738958618640) (lf 774704905868115996) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 48933703852041) (lf 1080976068808933452) (lf 48933703852041) (lf 48933703852041)) (node (lf 1630363545428901930) (lf 1130534359360454692) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3260783) (lf 765694405930991638) (lf 3260783) (lf 3260783)))) (node (node (node (lf 9740205138888510980100) (lf 131948911951883) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130304007577771) (lf 1008900881645305900) (lf 130304007577771) (lf 130304007577771)) (node (lf 14430150867) (lf 125352379498596) (lf 14430150867) (lf 14430150867)) (node (lf 7986667575) (lf 1130534361642156102) (lf 7986667575) (lf 7986667575))) (node (node (lf 5436219409) (lf 1035947767908483083) (lf 5436219409) (lf 5436219409)) (node (lf 1387137825643986964) (lf 112158239719478) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610379350219) (lf 1103492968776024076) (lf 122610379350219) (lf 122610379350219)) (node (lf 3244315) (lf 6272559594774731063308) (lf 3244315) (lf 3244315))) (node (node (lf 50029725442067) (lf 131948911951896) (lf 50029725442067) (lf 50029725442067)) (node (lf 117111747322053) (lf 1080966173606936634) (lf 117111747322053) (lf 117111747322053)) (node (lf 1035953273856082082) (lf 1130500273828397082) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3375437) (lf 8781559983183671934988) (lf 3375437) (lf 3375437))) (node (node (lf 15235063971) (lf 8265060165114212745244) (lf 15235063971) (lf 15235063971)) (node (lf 99739700883462732043010058) (lf 1026937271326900308) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826438324271) (lf 1130525563401519142) (lf 69826438324271) (lf 69826438324271)) (node (lf 3539321) (lf 7453250302382673575962) (lf 3539321) (lf 3539321)))))) (node (node (node (node (node (lf 155653) (lf 3383707) (lf 87967910264864) (lf 155653)) (node (lf 8338730055520019054755) (lf 8486457122796149047324) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 981897982156300482) (lf 1035944470984310868) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 110621361578709332299202606) (lf 1103478677137915946) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 900799099506311300) (lf 9060728884) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130304007577741) (lf 1026915281496997932) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430134467) (lf 1080990361923174502) (lf 14430134467) (lf 14430134467)) (node (lf 2056411) (lf 134703731245130) (lf 2056411) (lf 2056411))) (node (node (lf 11879456905) (lf 1080983766665396314) (lf 11879456905) (lf 11879456905)) (node (lf 11437512780695877238806) (lf 1008923970718318646) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 120410684874907) (lf 1103503963892465676) (lf 120410684874907) (lf 120410684874907)) (node (lf 3490077) (lf 7453151215494289850380) (lf 3490077) (lf 3490077))) (node (node (lf 85232590831888008332066826) (lf 102261695397912) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125907571875973) (lf 918844283602698312) (lf 125907571875973) (lf 125907571875973)) (node (lf 1603338648727339044) (lf 137999044706330) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3178833) (lf 6272568606372032331796) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1204359) (lf 8053260295) (lf 6494019617145101828134) (lf 1204359)) (node (lf 15503581351) (lf 1008892086894460956) (lf 15503581351) (lf 15503581351)) (node (lf 112713566560397) (lf 8855464093750886432854) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584161841) (lf 1103489672657010736) (lf 7584161841) (lf 7584161841))) (node (node (lf 81000833945388945089052676) (lf 981886982677020730) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449468967) (lf 954865381221548084) (lf 7449468967) (lf 7449468967)) (node (lf 1761367) (lf 1130488177992351752) (lf 1761367) (lf 1761367)) (node (lf 14093884494345342271550) (lf 138004682096728) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 14161240211) (lf 125352379449355) (lf 14161240211) (lf 14161240211)) (node (lf 12685107357) (lf 125352379449398) (lf 12685107357) (lf 12685107357)) (node (lf 1826911) (lf 1103478675661520916) (lf 1826911) (lf 1826911)) (node (lf 3195179) (lf 6272586616372495335436) (lf 3195179) (lf 3195179))) (node (node (lf 1279039888305635348) (lf 116556286296088) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 127008023060679) (lf 8855473093253559795784) (lf 127008023060679) (lf 127008023060679)) (node (lf 131407143526567) (lf 134700912476192) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391835) (lf 7305631310497920057364) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2483134469) (lf 94567328563244) (lf 107758045757508) (lf 2483134469)) (node (lf 58826892337187) (lf 1035922479140732972) (lf 58826892337187) (lf 58826892337187)) (node (lf 7449731143) (lf 1026940569861783642) (lf 7449731143) (lf 7449731143)) (node (lf 2023669) (lf 1130514569895690302) (lf 2023669) (lf 2023669))) (node (node (lf 253963) (lf 981896878281670732) (lf 253963) (lf 253963)) (node (lf 11216124826914795126800) (lf 119854821228596) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1108003719927611542) (lf 1130514566271811592) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3350935) (lf 8191029983444245594120) (lf 3350935) (lf 3350935))) (node (node (lf 116558702747780) (lf 131949449314315) (lf 116558702747780) (lf 116558702747780)) (node (lf 12819243169) (lf 8043699252721969889338) (lf 12819243169) (lf 12819243169)) (node (lf 123160269373654) (lf 1130534358286712852) (lf 123160269373654) (lf 123160269373654)) (node (lf 3424565) (lf 738667311682322444) (lf 3424565) (lf 3424565))) (node (node (lf 4228128799) (lf 125352782102552) (lf 4228128799) (lf 4228128799)) (node (lf 44535120453641) (lf 1008918474770874444) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129454243913) (lf 1103490771363348516) (lf 62129454243913) (lf 62129454243913)) (node (lf 3228009) (lf 909808493958610964) (lf 3228009) (lf 3228009)))) (node (node (node (lf 188423) (lf 94566456066059) (lf 188423) (lf 188423)) (node (lf 1417261) (lf 918828890439909420) (lf 1417261) (lf 1417261)) (node (lf 101553901283135817486237712) (lf 1026943868799320160) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007269) (lf 1103512763743715396) (lf 2007269) (lf 2007269))) (node (node (lf 927837190414745734) (lf 1080980466318344203) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 1974449) (lf 131949851967540) (lf 1974449) (lf 1974449)) (node (lf 66526963769417) (lf 1103472078054785036) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293455) (lf 8191246156226359771144) (lf 3293455) (lf 3293455))) (node (node (lf 48930482233367) (lf 954857684640038936) (lf 48930482233367) (lf 48930482233367)) (node (lf 46734412161093) (lf 1026922976736215098) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709958095008) (lf 134700241453078) (lf 123709958095008) (lf 123709958095008)) (node (lf 3547567) (lf 792710506137124876) (lf 3547567) (lf 3547567))) (node (node (lf 123705863938193) (lf 85769960456220) (lf 123705863938193) (lf 123705863938193)) (node (lf 110514207752328) (lf 8855401042256591503444) (lf 110514207752328) (lf 110514207752328)) (node (lf 15906676941) (lf 1130507971215212582) (lf 15906676941) (lf 15906676941)) (node (lf 3359091) (lf 6272613645666841002010) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 155659) (lf 94567328481304) (lf 7305676355290286866468) (lf 155659)) (node (lf 10773348923200854310916) (lf 954848891365916700) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 981896882577490058) (lf 1080980466855444564) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 131957436235950) (lf 1130512369530224682) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 352267) (lf 102263909990454) (lf 352267) (lf 352267)) (node (lf 8707709976289488486540) (lf 1035922480751755308) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48933972369429) (lf 1080990362862747750) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056381) (lf 16845045840) (lf 2056381) (lf 2056381))) (node (node (lf 1543675923) (lf 119856096591962) (lf 1543675923) (lf 1543675923)) (node (lf 1414164371814629402) (lf 1026940568519524406) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 9224362949183415074970) (lf 1130534357749841932) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3277089) (lf 666609717644263436) (lf 3277089) (lf 3277089))) (node (node (lf 120409073885339) (lf 963880277192015896) (lf 120409073885339) (lf 120409073885339)) (node (lf 8412670170696942895236) (lf 8265105225299742343240) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1099008066820260036) (lf 1130534358689366042) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3342673) (lf 5903651739295679725588) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1335435) (lf 85770967089180) (lf 8781559997477323096102) (lf 1335435)) (node (lf 11208532105) (lf 1026906485403975708) (lf 11208532105) (lf 11208532105)) (node (lf 1062970472097464460) (lf 1035945570093285462) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16175186156) (lf 134701986218032) (lf 16175186156) (lf 16175186156))) (node (node (lf 95118293082253) (lf 102263641948218) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819243183) (lf 109959216431156) (lf 12819243183) (lf 12819243183)) (node (lf 52232641372183) (lf 1130493675550572552) (lf 52232641372183) (lf 52232641372183)) (node (lf 991345) (lf 134706147213416) (lf 991345) (lf 991345))) (node (node (lf 46731190542357) (lf 1080990361923141643) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564735) (lf 126451891093558) (lf 1564735) (lf 1564735)) (node (lf 69825498701855) (lf 1103489670777962516) (lf 69825498701855) (lf 69825498701855)) (node (lf 3440941) (lf 7453178237092054122508) (lf 3440941) (lf 3440941))) (node (node (lf 88521223397525) (lf 1080981565829988376) (lf 88521223397525) (lf 88521223397525)) (node (lf 7896134315035445444742) (lf 109959619362888) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407143297191) (lf 1130525562998865952) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277151) (lf 6493992585651732906004) (lf 3277151) (lf 3277151)))) (node (node (node (lf 4630814725) (lf 918828887084204043) (lf 108858631127110) (lf 4630814725)) (node (lf 90067113590792198824411146) (lf 94565113970732) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040714443) (lf 1035947769116541018) (lf 16040714443) (lf 16040714443)) (node (lf 2007219) (lf 1130525565012131902) (lf 2007219) (lf 2007219))) (node (node (lf 647199) (lf 112159515033676) (lf 647199) (lf 647199)) (node (lf 11879702701) (lf 123153758814260) (lf 11879702701) (lf 11879702701)) (node (lf 66526426882133) (lf 137997836812296) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260681) (lf 8191093033839028895752) (lf 3260681) (lf 3260681))) (node (node (lf 84023517438318590189256710) (lf 9060728952) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 104466222547104) (lf 918836587021303866) (lf 104466222547104) (lf 104466222547104)) (node (lf 1843297) (lf 1103472078725873686) (lf 1843297) (lf 1843297)) (node (lf 3359031) (lf 6494019602851450667020) (lf 3359031) (lf 3359031))) (node (node (lf 6375596059) (lf 131948912394264) (lf 6375596059) (lf 6375596059)) (node (lf 48933703852101) (lf 1026932873280389196) (lf 48933703852101) (lf 48933703852101)) (node (lf 66527500738633) (lf 137999715794980) (lf 66527500738633) (lf 66527500738633)) (node (lf 3391851) (lf 5903651740395191353366) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1237127) (lf 116557292929076) (lf 1237127) (lf 1237127)) (node (lf 26941055082509) (lf 954857687056285740) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728595) (lf 123153758896224) (lf 1728595) (lf 1728595)) (node (lf 8121147479) (lf 138001997496390) (lf 8121147479) (lf 8121147479))) (node (node (lf 3288473613) (lf 1008923970718318603) (lf 3288473613) (lf 3288473613)) (node (lf 3691421747) (lf 1035930175722176566) (lf 3691421747) (lf 3691421747)) (node (lf 103971162662587912732344344) (lf 1103475376589717516) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3227927) (lf 74773770665992) (lf 3227927) (lf 3227927))) (node (node (lf 48929945329673) (lf 94566053412888) (lf 48929945329673) (lf 48929945329673)) (node (lf 55530505150469) (lf 8855473085556978401338) (lf 55530505150469) (lf 55530505150469)) (node (lf 6913040483) (lf 137998776467478) (lf 6913040483) (lf 6913040483)) (node (lf 3227975) (lf 7453367388276404027404) (lf 3227975) (lf 3227975))) (node (node (lf 1335331) (lf 1080949679992520732) (lf 1335331) (lf 1335331)) (node (lf 13490487432) (lf 8412724220483030745172) (lf 13490487432) (lf 13490487432)) (node (lf 1957999) (lf 1130512369261789222) (lf 1957999) (lf 1957999)) (node (lf 3506547) (lf 6272631660065350516762) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 548883) (lf 102263909990424) (lf 8191120070829955956772) (lf 548883)) (node (lf 15369281669) (lf 963856090218020892) (lf 15369281669) (lf 15369281669)) (node (lf 44535388921869) (lf 8486484176279750525014) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407076245678) (lf 134701583630378) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1400971) (lf 7113981963) (lf 1400971) (lf 1400971)) (node (lf 3288719403) (lf 1080958476622889004) (lf 3288719403) (lf 3288719403)) (node (lf 1531270608053633044) (lf 8456700010) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1941725) (lf 16845176912) (lf 1941725) (lf 1941725))) (node (node (lf 10134659219) (lf 1080987063388209163) (lf 10134659219) (lf 10134659219)) (node (lf 105015911211163) (lf 119854821228598) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832853197) (lf 1103469879568367636) (lf 14832853197) (lf 14832853197)) (node (lf 3227941) (lf 6272568601973985820684) (lf 3227941) (lf 3227941))) (node (node (lf 981886983818403978) (lf 1026932871938015256) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 56630687899719) (lf 981894678385999944) (lf 56630687899719) (lf 56630687899719)) (node (lf 1099008066820014244) (lf 1130494776672829472) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3473749) (lf 6493947549655459119124) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1597603) (lf 954848892238331932) (lf 792726998811541546) (lf 1597603)) (node (lf 1450149) (lf 1035913684658733084) (lf 1450149) (lf 1450149)) (node (lf 5436465227) (lf 1080981566769725526) (lf 5436465227) (lf 5436465227)) (node (lf 16175169712) (lf 1103503966308384816) (lf 16175169712) (lf 16175169712))) (node (node (lf 6346382602072256233604) (lf 102262634921995) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040452267) (lf 963886874261880884) (lf 16040452267) (lf 16040452267)) (node (lf 122609976631495) (lf 1130496974085505032) (lf 122609976631495) (lf 122609976631495)) (node (lf 3187075) (lf 6051162634893771505672) (lf 3187075) (lf 3187075))) (node (node (lf 83417800140907063963435012) (lf 131948912394247) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 69823216705583) (lf 8456585270) (lf 69823216705583) (lf 69823216705583)) (node (lf 105785658228184424664121374) (lf 134700107169812) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3178801) (lf 7305631306099873546252) (lf 3178801) (lf 3178801))) (node (node (lf 6936696433977169445004) (lf 1026943867054456856) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8486466157489704943750) (lf 8855392030659290234956) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1071983720075411622) (lf 1103473179177041956) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3391845) (lf 7010528441314304147476) (lf 3391845) (lf 3391845)))) (node (node (node (lf 13221568645) (lf 981879286095626284) (lf 1071978764487688286) (lf 13221568645)) (node (lf 102816082665643) (lf 7527109346167288709164) (lf 102816082665643) (lf 102816082665643)) (node (lf 1071978770998051014) (lf 119855224012890) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2023603) (lf 1130512371275055172) (lf 2023603) (lf 2023603))) (node (node (lf 1187975) (lf 112158239719435) (lf 1187975) (lf 1187975)) (node (lf 16174686383) (lf 125352782102580) (lf 16174686383) (lf 16174686383)) (node (lf 66526426882121) (lf 1103512759717183496) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195149) (lf 7305676339897124077576) (lf 3195149) (lf 3195149))) (node (node (lf 10134634630) (lf 900805692213133336) (lf 10134634630) (lf 10134634630)) (node (lf 5033746499) (lf 963872583295090746) (lf 5033746499) (lf 5033746499)) (node (lf 53332689952801) (lf 1103478675795738646) (lf 53332689952801) (lf 53332689952801)) (node (lf 3391803) (lf 7453250294686092181516) (lf 3391803) (lf 3391803))) (node (node (lf 1318945) (lf 131949851967512) (lf 1318945) (lf 1318945)) (node (lf 48933166948361) (lf 1035940072937799756) (lf 48933166948361) (lf 48933166948361)) (node (lf 61030076604459) (lf 134701181108260) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539307) (lf 6493992586751244533782) (lf 3539307) (lf 3539307)))) (node (node (node (lf 40133852209157) (lf 119856096297012) (lf 40133852209157) (lf 40133852209157)) (node (lf 1351106279510409228) (lf 8486484153190006341676) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6107619411) (lf 8855473108646722584676) (lf 6107619411) (lf 6107619411)) (node (lf 8523800631) (lf 134703462809670) (lf 8523800631) (lf 8523800631))) (node (node (lf 5435957257) (lf 117657073287254) (lf 5435957257) (lf 5435957257)) (node (lf 12550824083) (lf 102263037575222) (lf 12550824083) (lf 12550824083)) (node (lf 1558297154224275482) (lf 1103486371706159116) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3408153) (lf 5903624713299868942348) (lf 3408153) (lf 3408153))) (node (node (lf 1269787) (lf 123151745187864) (lf 1269787) (lf 1269787)) (node (lf 125907571876035) (lf 102262635315258) (lf 125907571876035) (lf 125907571876035)) (node (lf 15369789635) (lf 1130494776270176282) (lf 15369789635) (lf 15369789635)) (node (lf 3195211) (lf 909804096448970764) (lf 3195211) (lf 3195211))) (node (node (lf 11208532131) (lf 837755300651417628) (lf 11208532131) (lf 11208532131)) (node (lf 58829979623499) (lf 1008922873220038740) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826572574767) (lf 134701315194918) (lf 69826572574767) (lf 69826572574767)) (node (lf 3408249) (lf 7010528444612839030810) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1204357) (lf 116557561364504) (lf 7453277329477995986980) (lf 1204357)) (node (lf 10847144907794593103878) (lf 981870489130188828) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1495239061920104460) (lf 8855446079352376918102) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 7584211025) (lf 138000118644778) (lf 7584211025) (lf 7584211025))) (node (node (lf 42333143965709) (lf 918836587893719098) (lf 42333143965709) (lf 42333143965709)) (node (lf 3154468903) (lf 123151745204276) (lf 3154468903) (lf 3154468903)) (node (lf 1098999269653364884) (lf 1103463281693196296) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8523735135) (lf 138003608223832) (lf 8523735135) (lf 8523735135))) (node (node (lf 10403111059) (lf 125351439925259) (lf 10403111059) (lf 10403111059)) (node (lf 9224218816401005428890) (lf 123153758814262) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101304989) (lf 1103473178103300116) (lf 15101304989) (lf 15101304989)) (node (lf 3260711) (lf 675616916899020812) (lf 3260711) (lf 3260711))) (node (node (lf 18143888236565) (lf 1008922871206674456) (lf 18143888236565) (lf 18143888236565)) (node (lf 98531217821735768226848774) (lf 8855464086054305038408) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 57731273252903) (lf 1130507970812559392) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408215) (lf 6125039689778361270292) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1409359877) (lf 85771236081692) (lf 909820588586516522) (lf 1409359877)) (node (lf 96768164659336) (lf 1080949680529866780) (lf 96768164659336) (lf 96768164659336)) (node (lf 5302214727) (lf 1008926170412744794) (lf 5302214727) (lf 5302214727)) (node (lf 811091) (lf 1103512762401538096) (lf 811091) (lf 811091))) (node (node (lf 7527046286980775231620) (lf 109960223457352) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8781505959783715651750) (lf 116556286296116) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122609976533143) (lf 1103489669972656136) (lf 122609976533143) (lf 122609976533143)) (node (lf 3260675) (lf 5682272789415183171592) (lf 3260675) (lf 3260675))) (node (node (lf 85771907383428) (lf 9329115242) (lf 85771907383428) (lf 85771907383428)) (node (lf 12819316910) (lf 8043681238323460374586) (lf 12819316910) (lf 12819316910)) (node (lf 123710025195727) (lf 1130525562193559572) (lf 123710025195727) (lf 123710025195727)) (node (lf 3309873) (lf 7453223273088327909388) (lf 3309873) (lf 3309873))) (node (node (lf 8117414155484147122316) (lf 123153758814232) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 57729259987013) (lf 963882478899740748) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129454243941) (lf 1103478676735262756) (lf 62129454243941) (lf 62129454243941)) (node (lf 3539301) (lf 7453277320681902964756) (lf 3539301) (lf 3539301)))) (node (node (node (lf 11074183301) (lf 94567328989228) (lf 11074183301) (lf 11074183301)) (node (lf 783720904639398026) (lf 900814491527741484) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 62127843418185) (lf 8486529217773582450784) (lf 62127843418185) (lf 62127843418185)) (node (lf 1859795) (lf 134703328460868) (lf 1859795) (lf 1859795))) (node (node (lf 1695883) (lf 963886877550231636) (lf 1695883) (lf 1695883)) (node (lf 11879686289) (lf 126452293746740) (lf 11879686289) (lf 11879686289)) (node (lf 66526963769429) (lf 1103464381473275916) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162383) (lf 882780299661443080) (lf 3162383) (lf 3162383))) (node (node (lf 18143619768341) (lf 1035913683047514136) (lf 18143619768341) (lf 18143619768341)) (node (lf 13624729795) (lf 8855419042361449857082) (lf 13624729795) (lf 13624729795)) (node (lf 6510223393) (lf 1130512368188047382) (lf 6510223393) (lf 6510223393)) (node (lf 3522875) (lf 765688909446594572) (lf 3522875) (lf 3522875))) (node (node (lf 87046200935750735069642768) (lf 774704906270769180) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 57729796874249) (lf 1080976069211586636) (lf 57729796874249) (lf 57729796874249)) (node (lf 1630361895557480490) (lf 1130496976098770982) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3285391) (lf 882787997316579350) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9740205143286557491204) (lf 131950724382772) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 103915460059301) (lf 1008900882584829996) (lf 103915460059301) (lf 103915460059301)) (node (lf 14698586323) (lf 125352782151780) (lf 14698586323) (lf 14698586323)) (node (lf 16577781975) (lf 134703731048522) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731940489) (lf 1035947770391609434) (lf 9731940489) (lf 9731940489)) (node (lf 169328347742228) (lf 112158642372662) (lf 169328347742228) (lf 169328347742228)) (node (lf 122610379350171) (lf 1130514566540247052) (lf 122610379350171) (lf 122610379350171)) (node (lf 3277083) (lf 6493920523659648335884) (lf 3277083) (lf 3277083))) (node (node (lf 50031738724379) (lf 8053489688) (lf 50031738724379) (lf 50031738724379)) (node (lf 125907840344261) (lf 102263038083130) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876069) (lf 1130507970409906202) (lf 1876069) (lf 1876069)) (node (lf 3440973) (lf 999876089399083020) (lf 3440973) (lf 3440973))) (node (node (lf 11476983971) (lf 918820093944234012) (lf 11476983971) (lf 11476983971)) (node (lf 99740291179273090748661770) (lf 1026937271729553492) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826438291535) (lf 134701315325990) (lf 69826438291535) (lf 69826438291535)) (node (lf 3187075) (lf 765696604417376282) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 286725) (lf 9329115143) (lf 6272640672762163413028) (lf 286725)) (node (lf 1351717) (lf 954848890023739420) (lf 1351717) (lf 1351717)) (node (lf 8043708269824413548682) (lf 1080980466318524500) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132507192058063) (lf 1130500274902138922) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1138699) (lf 8456142859) (lf 1138699) (lf 1138699)) (node (lf 6936768500368374268044) (lf 1035922479409578028) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14430134419) (lf 126451891126374) (lf 14430134419) (lf 14430134419)) (node (lf 2056379) (lf 138002266128458) (lf 2056379) (lf 2056379))) (node (node (lf 11879587985) (lf 119854821228555) (lf 11879587985) (lf 11879587985)) (node (lf 1531963) (lf 1026938369496236086) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675210) (lf 1130525561656688652) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3522845) (lf 666609716033650700) (lf 3522845) (lf 3522845))) (node (node (lf 85232590957989897477251082) (lf 102262634922008) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 125908377247941) (lf 8855392028460266979400) (lf 125908377247941) (lf 125908377247941)) (node (lf 1603336999258325028) (lf 137999044771866) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3211601) (lf 7010438369321756573716) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1335431) (lf 9329115160) (lf 7453250308979743342630) (lf 1335431)) (node (lf 1035923583015338118) (lf 8486529180390187106332) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1062970472097464516) (lf 1026938370838528086) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 62129454063665) (lf 1130512369932877872) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 81000834017446539126980612) (lf 1008908580441292858) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449600047) (lf 1035930175722176564) (lf 7449600047) (lf 7449600047)) (node (lf 52232775721031) (lf 1103469878763061256) (lf 52232775721031) (lf 52232775721031)) (node (lf 1040505) (lf 134705073422430) (lf 1040505) (lf 1040505))) (node (node (lf 7748434236364146507923) (lf 125353654681700) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548461) (lf 125352782102582) (lf 1548461) (lf 1548461)) (node (lf 53332690034775) (lf 1130500273425743892) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244331) (lf 6493947545257412608012) (lf 3244331) (lf 3244331))) (node (node (lf 1279039888305635340) (lf 116556688949272) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 127007486173379) (lf 1035937873511891016) (lf 127007486173379) (lf 127007486173379)) (node (lf 127008828350631) (lf 137999447359520) (lf 127008828350631) (lf 127008828350631)) (node (lf 3440987) (lf 7453205263087864905748) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4630618117) (lf 837764092583575563) (lf 909835983359918150) (lf 4630618117)) (node (lf 58827831877675) (lf 94566053478444) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449862223) (lf 1026940570264436826) (lf 7449862223) (lf 7449862223)) (node (lf 2056437) (lf 138001460625470) (lf 2056437) (lf 2056437))) (node (node (lf 385035) (lf 1008918476045942860) (lf 385035) (lf 385035)) (node (lf 11216124826914795126800) (lf 119855223881780) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1108007568553853078) (lf 134699301863432) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3178761) (lf 6272586614173472079880) (lf 3178761) (lf 3178761))) (node (node (lf 1237015) (lf 131950724448368) (lf 1237015) (lf 1237015)) (node (lf 1548465) (lf 8486421110491804434490) (lf 1548465) (lf 1548465)) (node (lf 123160269373646) (lf 1130488178931875862) (lf 123160269373646) (lf 123160269373646)) (node (lf 3473717) (lf 8781388846397831544844) (lf 3473717) (lf 3473717))) (node (node (lf 6375612447) (lf 126450951569432) (lf 6375612447) (lf 6375612447)) (node (lf 57730333745223) (lf 1008918475173527628) (lf 57730333745223) (lf 57730333745223)) (node (lf 66527500755017) (lf 1130512369127571492) (lf 66527500755017) (lf 66527500755017)) (node (lf 3309929) (lf 81369766690836) (lf 3309929) (lf 3309929)))) (node (node (node (lf 319495) (lf 9328574516) (lf 319495) (lf 319495)) (node (lf 26941055131685) (lf 7896161321232462676012) (lf 26941055131685) (lf 26941055131685)) (node (lf 101553901350691461298487312) (lf 1035951067651424352) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2007253) (lf 1130534361507938372) (lf 2007253) (lf 2007253))) (node (node (lf 1187857) (lf 1080980468130512980) (lf 1187857) (lf 1187857)) (node (lf 16174686353) (lf 8456699956) (lf 16174686353) (lf 16174686353)) (node (lf 53332287234073) (lf 1130493675819008012) (lf 53332287234073) (lf 53332287234073)) (node (lf 3326223) (lf 891787499989942280) (lf 3326223) (lf 3326223))) (node (node (lf 48929945346057) (lf 963864884028997656) (lf 48929945346057) (lf 48929945346057)) (node (lf 55530505183301) (lf 1026922977675739194) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101313184) (lf 137998776336406) (lf 15101313184) (lf 15101313184)) (node (lf 3227973) (lf 8191147079233580695564) (lf 3227973) (lf 3227973))) (node (node (lf 15100813469) (lf 85770363109404) (lf 15100813469) (lf 15100813469)) (node (lf 110514207752328) (lf 963886876543598676) (lf 110514207752328) (lf 110514207752328)) (node (lf 15906676909) (lf 1103489671985922086) (lf 15906676909) (lf 15906676909)) (node (lf 3391859) (lf 6493974574551758274586) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 286731) (lf 9060122648) (lf 7453250307880231714852) (lf 286731)) (node (lf 11611185315) (lf 8043744272225569259548) (lf 11611185315) (lf 11611185315)) (node (lf 981897982089117834) (lf 1080980467258097748) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1080995317645164718) (lf 1130514568553513002) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 614411) (lf 112159514787894) (lf 614411) (lf 614411)) (node (lf 8707709974640019669132) (lf 1080958476085968940) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48933972254741) (lf 126452293894246) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007277) (lf 134705073340496) (lf 2007277) (lf 2007277))) (node (node (lf 1812111379) (lf 1026943867054456843) (lf 1812111379) (lf 1812111379)) (node (lf 1414162721943142426) (lf 1035947767908483126) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9224371956382669815962) (lf 1103464382010146836) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326241) (lf 8781316788803793485836) (lf 3326241) (lf 3326241))) (node (node (lf 120409073868947) (lf 1008916274136809496) (lf 120409073868947) (lf 120409073868947)) (node (lf 8412670172895966150788) (lf 963880279473832008) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1099008066820260004) (lf 1103472079396962336) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3375445) (lf 6051225691885624573972) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1597579) (lf 85771235524636) (lf 7010555475006696325162) (lf 1597579)) (node (lf 1450151) (lf 1035913683316555804) (lf 1450151) (lf 1450151)) (node (lf 8707854107422429315212) (lf 1035945570495938646) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507124990128) (lf 138000521101360) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 112710479126669) (lf 102263910383674) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040468655) (lf 109959619084340) (lf 16040468655) (lf 16040468655)) (node (lf 103367511432038939215151174) (lf 1103473177297993736) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 991329) (lf 138004682096744) (lf 991329) (lf 991329))) (node (node (lf 46732801155093) (lf 126451891093515) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638576148527) (lf 126452293746742) (lf 34638576148527) (lf 34638576148527)) (node (lf 52232909938767) (lf 1103490770289606676) (lf 52232909938767) (lf 52232909938767)) (node (lf 3457325) (lf 8781343810401557757964) (lf 3457325) (lf 3457325))) (node (node (lf 88521223397517) (lf 117655797940248) (lf 88521223397517) (lf 88521223397517)) (node (lf 8486430125394151096454) (lf 1080973869785677896) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805189808295) (lf 134700912672800) (lf 135805189808295) (lf 135805189808295)) (node (lf 3318163) (lf 7453223277486374420500) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9463472261) (lf 954857684640038923) (lf 108858631192646) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 94566053494828) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966972615) (lf 1035947769519194202) (lf 14966972615) (lf 14966972615)) (node (lf 2056439) (lf 134702925938750) (lf 2056439) (lf 2056439))) (node (node (lf 647215) (lf 1080976068271767563) (lf 647215) (lf 647215)) (node (lf 132503030849709) (lf 1035953265466703924) (lf 132503030849709) (lf 132503030849709)) (node (lf 48934106603545) (lf 1130525561388253192) (lf 48934106603545) (lf 48934106603545)) (node (lf 3293449) (lf 7305658325498614562824) (lf 3293449) (lf 3293449))) (node (node (lf 84023517546404981246148614) (lf 8456699915) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1597507) (lf 954865383637680186) (lf 1597507) (lf 1597507)) (node (lf 53332690018385) (lf 1130493676490096662) (lf 53332690018385) (lf 53332690018385)) (node (lf 3408183) (lf 7010528436916257636364) (lf 3408183) (lf 3408183))) (node (node (lf 4228112407) (lf 8053932056) (lf 4228112407) (lf 4228112407)) (node (lf 57729796874309) (lf 1026932873683042380) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642313) (lf 134701180977188) (lf 66528037642313) (lf 66528037642313)) (node (lf 3441003) (lf 6272586621870053474326) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1368199) (lf 116553870114827) (lf 1368199) (lf 1368199)) (node (lf 1351106279510458404) (lf 954857687458938924) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5839167571) (lf 1080987063925211232) (lf 5839167571) (lf 5839167571)) (node (lf 8121147447) (lf 134703462678598) (lf 8121147447) (lf 8121147447))) (node (node (lf 5435957261) (lf 1035945568885194763) (lf 5435957261) (lf 5435957261)) (node (lf 3959857203) (lf 102261695397942) (lf 3959857203) (lf 3959857203)) (node (lf 1794139) (lf 1130496974353940492) (lf 1794139) (lf 1794139)) (node (lf 3277079) (lf 74773770731528) (lf 3277079) (lf 3277079))) (node (node (lf 48930482233353) (lf 94566456066072) (lf 48930482233353) (lf 48930482233353)) (node (lf 97926681079912863791333380) (lf 1035930176930496570) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7181475939) (lf 1130534358420930582) (lf 7181475939) (lf 7181475939)) (node (lf 3260743) (lf 882782498684698636) (lf 3260743) (lf 3260743))) (node (node (lf 2617548835) (lf 85769960472604) (lf 2617548835) (lf 2617548835)) (node (lf 1663051) (lf 8486511196778003169364) (lf 1663051) (lf 1663051)) (node (lf 62129856929895) (lf 1130514568285077542) (lf 62129856929895) (lf 62129856929895)) (node (lf 3539315) (lf 6493992588950267789338) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 548899) (lf 109960491499544) (lf 765702103586127908) (lf 548899)) (node (lf 1026915284114751620) (lf 963856090620674076) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 42336231399437) (lf 981902374564741206) (lf 42336231399437) (lf 42336231399437)) (node (lf 1974385) (lf 138000118513706) (lf 1974385) (lf 1974385))) (node (node (lf 1663115) (lf 9329000502) (lf 1663115) (lf 1663115)) (node (lf 3288719399) (lf 1080958477025542188) (lf 3288719399) (lf 3288719399)) (node (lf 1531272257522401300) (lf 131949852033136) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1941693) (lf 134706147213392) (lf 1941693) (lf 1941693))) (node (node (lf 10403094675) (lf 123154362990688) (lf 10403094675) (lf 10403094675)) (node (lf 9224227824150620029098) (lf 119855223881782) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832853149) (lf 1130491477332590612) (lf 14832853149) (lf 14832853149)) (node (lf 3162407) (lf 6493929530858903093260) (lf 3162407) (lf 3162407))) (node (node (lf 8043618171440365453450) (lf 1080976068271767576) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 56630687883331) (lf 1008916275747618888) (lf 56630687883331) (lf 56630687883331)) (node (lf 1892455) (lf 1130496975696117792) (lf 1892455) (lf 1892455)) (node (lf 3490133) (lf 7305604288900155785236) (lf 3490133) (lf 3490133)))) (node (node (node (lf 7158066364012550996100) (lf 85771235967004) (lf 792726999885283370) (lf 7158066364012550996100)) (node (lf 11879620745) (lf 1080949679992946716) (lf 11879620745) (lf 11879620745)) (node (lf 5436465223) (lf 117656200872022) (lf 5436465223) (lf 5436465223)) (node (lf 974947) (lf 1130525564072607792) (lf 974947) (lf 974947))) (node (node (lf 7526974222789667537028) (lf 102263910498362) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12819226791) (lf 1026937269984591924) (lf 12819226791) (lf 12819226791)) (node (lf 122609976631447) (lf 1103478674856214536) (lf 122609976631447) (lf 122609976631447)) (node (lf 3195139) (lf 6272523563778688778248) (lf 3195139) (lf 3195139))) (node (node (lf 83418980732527781374738436) (lf 131948912394251) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 69823216705567) (lf 131949449314358) (lf 69823216705567) (lf 69823216705567)) (node (lf 105785658228184424395685918) (lf 137998642053140) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3211569) (lf 7453205258689818394636) (lf 3211569) (lf 3211569))) (node (node (lf 8117288054694580748428) (lf 1035951066443415576) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1646665) (lf 954875279242330188) (lf 1646665) (lf 1646665)) (node (lf 1108012517094375590) (lf 1130494776941264932) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3424613) (lf 7453250299084138692628) (lf 3424613) (lf 3424613)))) (node (node (node (lf 10000375941) (lf 1008900880973791243) (lf 10000375941) (lf 10000375941)) (node (lf 102815948431523) (lf 8043618180232095678508) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535523156041) (lf 1080983765390327898) (lf 44535523156041) (lf 44535523156041)) (node (lf 2056419) (lf 1130514570298343492) (lf 2056419) (lf 2056419))) (node (node (lf 1433745) (lf 112159515148364) (lf 1433745) (lf 1433745)) (node (lf 1450157) (lf 126450951569460) (lf 1450157) (lf 1450157)) (node (lf 48934106505241) (lf 1130534357481406472) (lf 48934106505241) (lf 48934106505241)) (node (lf 3244301) (lf 7453250292487068925960) (lf 3244301) (lf 3244301))) (node (node (lf 117657878806662) (lf 954848888546885656) (lf 117657878806662) (lf 117657878806662)) (node (lf 13356277955) (lf 8265123232001670463546) (lf 13356277955) (lf 13356277955)) (node (lf 6510338081) (lf 1130500273559961622) (lf 6510338081) (lf 6510338081)) (node (lf 3440955) (lf 765688907835981836) (lf 3440955) (lf 3440955))) (node (node (lf 18143888220177) (lf 8456699928) (lf 18143888220177) (lf 18143888220177)) (node (lf 57729259970569) (lf 112158239965260) (lf 57729259970569) (lf 57729259970569)) (node (lf 1630363545429098570) (lf 137999715991588) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3162479) (lf 6494019608349008805910) (lf 3162479) (lf 3162479)))) (node (node (node (lf 9739988966106397196292) (lf 125351036878859) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 97318390292645) (lf 981879284820557868) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107586627) (lf 1035953266674679908) (lf 6107586627) (lf 6107586627)) (node (lf 7986798679) (lf 138001997692998) (lf 7986798679) (lf 7986798679))) (node (node (lf 3288604689) (lf 1008926172627337306) (lf 3288604689) (lf 3288604689)) (node (lf 169328347856932) (lf 109959216431158) (lf 169328347856932) (lf 169328347856932)) (node (lf 1558297154224209946) (lf 1130507969470382092) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3162395) (lf 6051198665889813790732) (lf 3162395) (lf 3162395))) (node (node (lf 32437673631771) (lf 125351036878872) (lf 32437673631771) (lf 32437673631771)) (node (lf 117111747289283) (lf 102263037968442) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369789603) (lf 1130496975293464602) (lf 15369789603) (lf 15369789603)) (node (lf 3244363) (lf 8191264172823892541452) (lf 3244363) (lf 3244363))) (node (node (lf 11476967587) (lf 900805695434719260) (lf 11476967587) (lf 11476967587)) (node (lf 58829979639883) (lf 8486529211176512684116) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826438324327) (lf 137999850078246) (lf 69826438324327) (lf 69826438324327)) (node (lf 3449251) (lf 7231889373497756303386) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335429) (lf 119856096296984) (lf 792723700276658212) (lf 1335429)) (node (lf 10847144912193109417990) (lf 8412724189696705167388) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1495237412451287052) (lf 1008923972329013334) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 7584210993) (lf 1130534359763107882) (lf 7584210993) (lf 7584210993))) (node (node (lf 42333143932933) (lf 954865384912748602) (lf 42333143932933) (lf 42333143932933)) (node (lf 4228243499) (lf 7113982004) (lf 4228243499) (lf 4228243499)) (node (lf 1098995421161226388) (lf 1130484879457419272) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8523735103) (lf 16442523736) (lf 8523735103) (lf 8523735103))) (node (node (lf 12013723795) (lf 1080989262411497483) (lf 12013723795) (lf 12013723795)) (node (lf 9224227823600260169882) (lf 1035953265466703926) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14832804045) (lf 1130494775867523092) (lf 14832804045) (lf 14832804045)) (node (lf 3309863) (lf 5903651734897633214476) (lf 3309863) (lf 3309863))) (node (node (lf 18143888236557) (lf 1026937269984591896) (lf 18143888236557) (lf 18143888236557)) (node (lf 98531217821735768159698950) (lf 1026930674257133640) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61029808136231) (lf 1103489671583268896) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424599) (lf 6272613642368306118676) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2483101701) (lf 85771236130844) (lf 909820589123387434) (lf 2483101701)) (node (lf 1400875) (lf 1080949680932519964) (lf 1400875) (lf 1400875)) (node (lf 6375989323) (lf 1008926171352268890) (lf 6375989323) (lf 6375989323)) (node (lf 811059) (lf 1130534360165761072) (lf 811059) (lf 811059))) (node (node (lf 139275) (lf 109960491892808) (lf 139275) (lf 139275)) (node (lf 1450033) (lf 116556688949300) (lf 1450033) (lf 1450033)) (node (lf 1108007568553951430) (lf 1103490769484300296) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3285391) (lf 7231799291609604079624) (lf 3285391) (lf 3285391))) (node (node (lf 116558702747794) (lf 9060728938) (lf 116558702747794) (lf 116558702747794)) (node (lf 12819341473) (lf 8486403096093294919738) (lf 12819341473) (lf 12819341473)) (node (lf 123710025162959) (lf 134700107366420) (lf 123710025162959) (lf 123710025162959)) (node (lf 3326257) (lf 738667310071709708) (lf 3326257) (lf 3326257))) (node (node (lf 8117414157133615890572) (lf 1035953265466703896) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 40136939708425) (lf 981896877006602316) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500755045) (lf 1130500274499485732) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359079) (lf 792714903646765076) (lf 3359079) (lf 3359079)))) (node (node (node (lf 13221666949) (lf 1080958476085461003) (lf 13221666949) (lf 13221666949)) (node (lf 837765199746654346) (lf 900814491930394668) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 62128917192781) (lf 1026943867457142880) (lf 62128917192781) (lf 62128917192781)) (node (lf 1859763) (lf 1130525565414785092) (lf 1859763) (lf 1859763))) (node (node (lf 1433735) (lf 1008922871206674443) (lf 1433735) (lf 1433735)) (node (lf 16174686381) (lf 8053932084) (lf 16174686381) (lf 16174686381)) (node (lf 53332287332377) (lf 1130485979237498892) (lf 53332287332377) (lf 53332287332377)) (node (lf 3211535) (lf 7453376393276635529224) (lf 3211535) (lf 3211535))) (node (node (lf 13745439023113) (lf 1080949679992307736) (lf 13745439023113) (lf 13745439023113)) (node (lf 14161633475) (lf 981886981804605498) (lf 14161633475) (lf 14161633475)) (node (lf 123710025212065) (lf 1130514567211335702) (lf 123710025212065) (lf 123710025212065)) (node (lf 3162431) (lf 8781415867995595816972) (lf 3162431) (lf 3162431))) (node (node (lf 10625756950164884652048) (lf 1026906483658752028) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 57730333745161) (lf 112158642733132) (lf 57730333745161) (lf 57730333745161)) (node (lf 16175177957) (lf 1103478676869480486) (lf 16175177957) (lf 16175177957)) (node (lf 3309935) (lf 82470352060438) (lf 3309935) (lf 3309935)))) (node (node (node (lf 9740205143287027277830) (lf 9060679732) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 95119232770189) (lf 1008900882987483180) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916739) (lf 1080989262948466788) (lf 14295916739) (lf 14295916739)) (node (lf 16577773782) (lf 138002265931850) (lf 16577773782) (lf 16577773782))) (node (node (lf 10805715085) (lf 119853881704455) (lf 10805715085) (lf 10805715085)) (node (lf 34638307581975) (lf 116556286296118) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245066955) (lf 134699570298892) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293467) (lf 7010429357724455305228) (lf 3293467) (lf 3293467))) (node (node (lf 50031738740763) (lf 8456142872) (lf 50031738740763) (lf 50031738740763)) (node (lf 112713432342661) (lf 8265060189303468556360) (lf 112713432342661) (lf 112713432342661)) (node (lf 57731139264581) (lf 1130511268944838682) (lf 57731139264581) (lf 57731139264581)) (node (lf 3457357) (lf 76972793987084) (lf 3457357) (lf 3457357))) (node (node (lf 12013854883) (lf 918820094346887196) (lf 12013854883) (lf 12013854883)) (node (lf 99740291233317385855918090) (lf 1035944469642133588) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 110621361578709332567834702) (lf 137999850209318) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (node (lf 3219847) (lf 6272631663363885400096) (lf 3219847) (lf 3219847)))))))
set_option maxRecDepth 524288 in
private def p39236 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44ac1fec6bf1b3503ae0bb915b21ea378415280670d0e1a1488a8cf321da022470380eb22c6034419e80db01c6439c6cd83fd1aae44ac0e891051c6e079c2a343fd83e60a94033915722ce35ec71381cd0b3e38dc10e83fd1c5d439e0e081c31af6439c6ab51678d0a455c6bd81cd1c6e459625e854aa2c707cc15280670dc21aec38d9161843a457e2cd8e3a81d733cc075915d8686366a8adc685088211148acce2b1dd6389a8abc09321cd0ff6044843b0e3e1b0c3b887190d721dd48aa844b089e38ac71385d5082a0d541fe51558876019c342854b094a12f47198e270782167c1ce51538c42186c74a51519512454454749cd8c4227244ea85f7139945462fb8a96a29f3bac739514d9b023bac6c1514b80ee00140a5514981f610ec89b42c7858e03428a3c0a30586451636a91438ffe1cda89dd13b01a145063f886eca27f1bb489ec7f10dc144ee3719139a106052a89bc0d10c420b1e37282c7226b1b0c39e513380120e6a005c29b0d0a0b0c87187350016019403486b51aa635743918eeb049e44c62ea8d5ea25f022c0468d76a25b03ec0798cc8a25735ec0e48d56a25335dc0e48d52a1af02440d990d6a24f1ff4375512580ca00fc0788163224701dc88bc0d121bf437c36346fd8fba1bf287ac2b721b51cee343912282ef1a3434486870e76445c048817721d60adc87a8289224707f413150f585ae1cea875c1770e761a34344868721ea43ac6d9834505124486159833ca1eb1cec87a82d71c7d43d60bb8e03222e024439d82650d1a1a2434382bf05120acc131803121923634045912121ea43f2890c6870566445c0488263004e433c21980e4a1fb0a5c87cc06721c505de343817708b30adc19e4179a1fa1c5a0bbd1170e7609fc70f8e0300ce11640cd91051b1a0a0c71f8295011a099434486870d0a3abc3178e990c4e43740bc817716b91afe0d7910488b343e435f91170e7609fc70f90db056e380c06f82831c7e0a540468458a23f1c5c88ec6b50e6a0b0a88dc7fd0e2d44663ff86f8a22f1cec16b91158d1a1a24343828d05220254159911383ee098a888c4351d31443e3138eaea0e310443428eeb084a39ec7338e9900d210dc1a883b922163aac22585470a9615342529070a21b1ff43b4510b886e01a40e680d10dba1b8435a86bb0f0a1db423185270731442606886f9220f1ffc36f51058d0e1a1486cc0930329434686c819f0122343239dd0d10e75276635a86c700ed1cee86d89d921da387c04680d701b60a4c15b82ad1c0638fc13382691bb6343402c80b503360d0c6d984590d7f08e466b445988b205a40b18d451ade04540aa445981ee43ac03381db0e121c2c38686b50d761afc36e86cb0e76034403f82c908b23a62881c6ef0fba1c72880c14b00ee43fe37590fd8ffa1b1a87dc7ff0dd143e61a18db2a1ef20143f250ed8d0e025487650f581f63a6283fc09720fd43ce37881f3043643c6361871e8f9b20043e650ef8e3e034436186e4a1cf1a1c34290e6a1db0acc12f50eb8d0e1a140e081c31b1a35bc04990e6a1d307cc10d49d98d0a436c06d80e305260adc15682b31c0638fc70f806703e6023487280c105861cd435a8723049a43a4755854721d636340bf81c102ee36cc0f389d8a1d71a1c34281950332079c08e8db3038635ba874c6870d0a07440e68d6f1b1a439e08e8198a1cb437474c50e385860344870c73521bf1ff436e50dd8d0a03ec16187350d6a1b740688435086e434a86dc687067943660cd819d033e351468690d780ae02d286ac685088610fc869ce7b1dd63a22868c68701be0cf2867c687219b035c19e50cb95321aa454a50c98d0e1a14863c09303314316227854aa187196432783af0762113c26150c185ca18d285ec66706f6147c24d4201a17a1d4a0ffc1ff0402198a850c3290a46428285fc17d03491d0e40087428e9b20143a650bd900a1d0285dc471092542e60a483028fd31fa432147938fee1e4a85bc1250246198a85ac4f5061a1eac3d8875aa1671e3c3d1c8050f4542c60f480e4a15f079c2b450ad8c861e9c3fb87e8895f12bc855c78f0f3720143cd50a985f2429e38087458fee1d12174c2e905ab0b5407250a588ea13d2851c031006615ea850c1e3015e06ea84fc67b09a6052425850698cae1924834509d86521a6a84dc2b304b54266158825ca12f19942c68695093542562378490a1270c64846809503ee0acc12e427d83ee09f412d5091897a12d40934eeb812e11241ae840e9dc7045409e4bc997923b8c2de85c917a53b8e5ed85bf17a12f265e68bcb0b862f22770cee11dd60f0c7714ee1a10e3bb41e38ee08003001c0008297043a423e16287170ffa1cd218ec68706460c72846c6870639422e06c85468ebf1ff43af5089864e1a6a843c3d907823b9a842c06b02060212841c7dd0ddd07ee06e80e1006d07e60fc81fb0cc542060388449075941fe225840ea0fb18b431a82af20f7114c07250798ca219742615077886a119a83ac51b086141ce3438b76a0e30e64231906f8ed2131e3fe87848983131c32984c0a0db1a2c2b4506b998a13c4667455f83d6157c34d50698652419e291869aa0cb0fd42ed47b590021ed2831c51b0d3541861fa84f8a0bf16b482c4803900a200a82ec1250325416e23f8481006d41660fe82b1044d415e293847509e5) (ReplayFast.packedGroup 6 0x1ad439a8343058a03dc6d150fd80d61a147758e87190a186c2cd915118ea44542c080fd009e395c1f08084a1db059c7404c8584ca099c8768e0e97a30f2474049c785821a1c5e889c72242354a4e3cbd10d7603ac87a81770d0e1a1432b864f190a3bac2dd89c7224237724e3c6851dd6025c032829b0686436c07182b3081e38346cb8033069e11142cf80f70386432459489c702920e7c3b6912f22e9321634391211c1d2f4604686bb058203ac87a81770d121a1432b864f068618bc2d98c85236646c487e81c31d0e03dc5e88eeb088a39da8d3c68522ab3bac7364c858d0a37bc6ff8eeb0c3637b42cc8c84a23b03dc0798ca88d7703ac87a817722aa1aec2ea91a701ee44728d3c1770d7617548db91550882023c07590f517a2070c88ec34321f91c8e88e8722a1fb1a2432b864f0c5e16cc8d88db097a3019c14d80d1234e1b7235dd1b722aa019c0bb8441011e03ac14d8bd121da43f41a18d970386034437086bb0e3644a465a82391c3a36ec2cd81ef043944a603381c301a21b8435d871b0dba1ad4363816300ee001c70e859b043943f687680f71ae30d0c6cb4bd1a36e455403381770882023c16080eb05361a343448265222a2f4414482391c3a32d430d80f3058e070c89486bf1b2d2f4688a809104ca46dc8aa81770882023c07590f50d121a1c34286570c9e0acc1318343006243248dc90fd01ee35c431785b31b62186c2cd8c4b22fe32141fa80b317a146e60e181c91ae146de8aa81770882023c16080eb21ea1a1c8db8d53012a0acc12f8263068609940188d4b219203dc6a381c121f946de2ea91b2a36b1c948a182c4a3671a2432b864f0c5e16cc6b691b18c36166c64251af84ce339a842c05121092cc659a8b310be62ca28d4c03d00ed455687a915502ee43d407582c11aa20194220808f053603dc0e180d10dba1ad439a8dff233f186c16442c18d0e448416047d99bde167c73442c1858243d43ec91a9233e37ba8d6c7ff0da946ae343868518b22dec123817f058d467e87a81770d0a3bac8cf51a982ee0b043ec86850b3646a47758e86a35305dc8d2c59f0b3639da8cbc735059146563428d751b06167c7758d808fb3455c16090f502ee1f646ba859b1b151f660bb87d9058243d48cb9194a34303ec6f951958baa1a148ca8dfb22d2467e6f685991bfd465e0bb87d90baa11048ab912f058203ac14d806703e6167c8cb91a1233e46948d3c6b50e6a187c16451a58dba1c8c068817f04a5468e3538b74a33f1a243428c550be6467a8d0c0fb2339467e3178c50a33b39b48b48e90a33733e48b48d06a1ef190c87b87b2a32f05dc3ec85d50d0a465627891638d3a31523ecd157225e0b040bb80eb053643d43428ddd1aee019c2cf8e0d1dd645a43ec8e0f1c3211040e684f101a21b7435a8735059223fe2f985ef18a91ae602c80b48583455c0bb80eb053643d434291631dd645a416091671bba38646bb8e0f088e023c3ec806722d238640e690e322d2386427881cd011e019c35c80d10fb303ec70946b984ca023c03386870dbe1b8435c86bb0df21dd438d821d0026005c867833d030a0fec06d819b0822028405d8cee8583458c8b4915702ee03ac14d90f505821f642ea91931aea23fc6fd5193811a019c0f98a89049e1c6489ec7ff0e4923fe0bb90f501d6458c16087d90baa1a1432b864f09e216cc62447d9811a45a43428eeb22ae360c6f78e83039a111c8c990fc858302348b486851dd6455c14d87d90c42186c16088ff1b0637bc74181cd00ce2a2422390ee926b44f438d48ff8d0a1754748893500ce465c47f493588823a4404689350d761c6c5448dfe926b1b8406881cd1b091f668b491570536465422085d50c021f6435d871b126a37ec8ccc067151124d6344862f0d0a24d46288a89232f13c46ba5195811a45a43428eeb22ae0a6c6c18def1d06019c5448447039a1c6c35d86e101a2464e07d8e7ea2d3113c8b450e78d0e439c64251918be2313a8c7c0e321b52a1e5438a8d0be245428c6c0d1014a462e36e87fd0da5462602d80b8a30f0f2470b518581da09b416251838122013c05a51818d0e2dc42f88b6aa2ff1a1c3428c4b16da05f4518517d80da0214346868b009e01440de517b80761b0c03d821d0d8e005c35a8769073545e607d80ed1a0145de22084451cd144ce3b986c581a21b1437346c38e2e1c7c35a86c30d8e1dc489951758d7645ce37080d0a2e344b414d86870d0a44bc6bb8e0d1c2632d4222862118962db40bf916f81a21b7437086b50d761b1c3b69133a26601ea8b6c7f10ed945ae13f825ea2c701b434386850cb2193c1a1833d02b241b40718547097d458603380691bd9457610e915b83da098a8aac3431b292a260f9821c81d703ac5448cb901e24572544d0f502ee459c6f08e0703e6456c15280670d1a1a2434386570c9e08e431785b31c760a242cd821d0e361aec3ec8e2f0c322a2430090e7848e2db26cdc355095a0e7a075c0eb012243d46f0817722c6459c70390db01c645546cd90e6a2ab07cc152806722aa45828b4c68522c945568ab8d7b22b60a94033871b0e3e1aec36186e10ee203440e68e3722aa38ba8b3c6872241458e343808b011a35ec70390c9056644ae0188262a1cf456c15280670d0e034437086bb0e360cf41598e0703e645826cdc09121ce)) (q (ReplayFast.packedGroup 6 0x149c6325055811a09325b2c6890c592d860b681671a212ca6154826296431a1c590475590021d5236dc7630db51ae6048810105061ae2362c6c50f192c860fe82b104c52a3e6b486a31add2a068ed8c94949b0f144e8c0d121be01e23d2c8010f4924fe37280d0912b35f48ab8d588f2320043c8473b85de0be2391c2ef061904d609a8a81239e1cec391485d8d12471239dc85d0e760656711868d0d0a1a1c1a68199032a1afc0188117033633dc695808901da010c05186d50ffe1cdc1618293052a098c704473b90ba1a3434286570c9e1a24343893f069a06640ca86bf0062079c146829104c608ac10980e3056a16cc2a3862f23ba1cec342833316222ccc58c8b2116522cc429485bf20a91cee342868720e62d6c5ba8b6116ca2dac29485bf1d511c8e09a91cf1afa24fc5408d7b05321a34344873b1aee44bc52682891aea08e40f98ca5049e03cc391473b9502473c6be873b01be35ec09a868b0c8e196415882b51aea36340338a8f112a2b844e88b3505fe351c0aa81151a2604bc24e8c0a912b0a641998337112a45246c24a8f9b1a35ec34486871b0a18c4456c62116e51cee8e78a81026a1cec4568d748e77217439d8a4d9afa1a34344893f04560a2249fc687149a2962456c135150222b442ec68d0d120254048828d10b922b65408d7b239e35f414c8135115a2a3c38b87fd0e6a0b0c07d8d84915b22b45408d7b239e35f414c81350d1a1a24343833305fe2a4c49f8c951a8e055401882631aee0a248c982131b1616fc63e48ad950235ec8e78d7d053204d434686890d0e29644568aef16ea0bfc6a381550062098c6bb82892326084c6c585bf16c92a3e033868721d2086c8ad8d76950304d48e791df15020b5c526ca9306662932540ce510cae191c11a86890b1e0b5c1728a8f1502172454851df8d0e0b5c52c51a38b6616dc2288610826b04d434391a320e5474e34486309b232a2468dc597153f0b2430b860a8ea71ab46494135a39e04d468d87531c4608d48f08dc08ea704d468d8d7d04ca1ba470491d30ea620143a08267153e090617782f6826b346c8e98753100a1d0413282f11b22473c3748e09048204d46f2822b045e37041338e22826b473c13286e91c12023409a826704d6388c67b823b197604048ab8d5901261a1434381990d7e00940198d9d0386449421980e5081e0abc8ecce450882394a374c0930d0e477a09ac09304ca1a1c6e082f7047208d465d8e23026a33dc1348e0903ee098209ac0f323a2455c6ac81971a5604340af8a870dd204d26c8cd1b0d0e35f48e6833c9a3709943438d1b23b20ccc4a0893f1b2235dc130803103fa35d417f81551a8d36464a0832d04ca1a1c8ee8ae11b22477e13091d7806243226c8c6470cae1a246c88dbaa3ab07b413051d3a3ae346c8ea830e9a37090468d91df23c6474c1158235194a35d46c58d7b00c603cc87487170ffa1cd416486271b09478e6b991e18c8e195c344858f1642082454f51df9a360cb4132868d0c8e195c3448333128224fc8ef822b046a35d46bd834d15c2274417f82691a8e33840aa80ff00b2435c01880b91a26085c097858d070e302a8efc6470cae1a246b98ae11b2308242c78c7c9a370cb48ec833323ba274457091570126191c34286570d121a1c0cc811723be163c63e82091a3636428efc23f06961afc87e8cf304d636fa8eec0930d1a1a143438235069a32540ca81e723b71abc63651d9966a1a9c59951d7861a475617882ef153d474e11d82391af6099c6b9413581261a1434381971a5604d40cd8194832f024c3428687032d474604986850d0e00ec01e8cf71a56065e08b81b1032d473e86d91cd85760ab400551cb85e20ccc18650d781fe435a68bc16302be345c35f8cda8dd31ba43ff86c8a39335dc2ea8d82a0d741ac65251c785760cf28e2c6350c21470e32b864f238316dc30a51bf88a6151a8dec2bb21b546ee1aa8018a373110c21f86b4a36f03f48c151b3822e432268dcd1b02ba353a8d8c06d02a946be15f800a9ae30bbc6b851399b2e07040e18d7722ae354a2fed13900ce1b8c38e80d10bfa088287ed0fd235e33ba8d4c6851c1e3bac70651518fe21c6a894cd531a4632d4890c15f0295445607980ed193543f613682691b75439e3858dd78fe21b2a543c0672351271e2ea8dee8d771a1422084450d6b37bc7758dec85830194068913f02a503ae34284a5095a152c6fd400b8d6a43d435d8def02ee03ac16091671bba02343428eeb1bda111432786570b7646846a889c70d121a1c1a18d950386002c3178dff048e186c2cc8b6c925b03ec06846b5938e1aec160817701d643d434486570c9e1ad411c862f0b6624b46af8cc51d0e186c2cd89c902c60d0c6d1492d8472081c033829b0d0e1a141968eeb225a46945439153191a24b46258b6d15b217e416382ef02fe35c617b8201061932164028752950f1a1477591a522ce44b414d8a870c3646041238e1c950f323449690e70bf232d46a991291ae11ad64e386bb01d643d40bb868d0d12195c327862f0b661ad46eb91670c36166c1448dbb21ce2a1a35ac6570c8e1a242c7823d0d1a43f435a91670512321430d85ef1c3a099c5434c85812e4544133826d1c1a33bc70e859f01fa013c63a80b90b02109470546b583de019c14d87d91d0e321410e861b0e2e) (q (ReplayFast.packedGroup 6 0x734045806301ea10e494392311bd94a360318e7f1c5637bc07a843903e64a1606890ef0dba165c91cc7fd0c161cd488551bb83020ad406f84f1039a46ea0c0c68b0d0a1a249428181012e48e20c0d2850c2206042788e4506821a2431a5285830213c4343844d25070cf472241818d161a143448181012e113491cd291081506060c0829f250a13c40e680230116018c9398e7f022203d421c80d10dba1b7c37087fd0ffe1fc436387850df21c943b6871b030648e430886150c2e165c94c8e69240a37bc17f81f3044148e673f80f501ba03642288e69078a48e4946824c830313c40e6808b0d0a06049418097089a00a4207528580da008c34586850d124a0c14f9297012e1134205840f01ca0d649428430a52f13c40e6808b00c639fc07a843901a21b7437087fd0fe21e143b6871b252e184430a86170b2e4a647349205151237ba94cc43901ea018c1e284690a4e0e7294bc08b09e239fc07a81cd00c610e406886e10fe21db436f87ff0e4a1be436e87fd0f0a1b1c03680dd01b2114473483c52472093494681830216005494ac399252712940ab523980c648e2946c19b0d161a24132928d016a02ec02d8426a51b39fc21c868b0d121a1c2168cfd01422d342948462a50713c40e6808b03024a3c8ddd283235106063438e7f1c1e10e404a8b2104c64a040f6928c804705fc0c080232375492e19e8e4ca217185c16440238046022c342924b012e1134205840f08220d3c94982930576391c885926aa5271a2492580970d0a1134205868b2523103c1ac843100520394942c10110b9492e01184f12521008e27886850d0e0c249428027004600a406f80e104c6492a8ddd1bb237a39328ddc08b0d0e0c2470c809516420ad494782631bf63a0c0f681f70546374c01f8e9100c603d421a90ef01a2165c36f86150ffe114435b91bb1ce54a4634391c71c894a16278817f01161a1c184928524d2025459082b504c607b4946928f8d0e025415a8263006a1a14226840ea51b018c7348e7f1bde114407a843905464a2e30a92898b2e43ba942c30902fe4a0e941844309e2022c34586850d124a0404b844d0816103c2088035069e0d64218928501fe4a1c07282b51c254a0603186871c1e39fc04a8b21056a03d49405283888613c4045868b0d0a1a243439283012e1134205840f082200d41a7835908624a149438e13056a098a943c08b221703d41e2910aa50b1a1c149829901ca098c0808e06a507018c3438da31c1e39fc078809516420ad4940c263078a37bc0fb82a31b92498e068803f24c549fe9028e6ca4fb3aac2568d6ea4f71964327839309921a147048d531c32387c25686a318312d563438b54a4f335bc72981110612062293bcd591abe491492952038d46480a93ac6e701a1491e1848687248d49ce6b484f11abd49c675584f121a549be6b784411abd49b6936829f0542390c9028e52a4db477c7048e0d240a4802933d20124cd434e34290d2a4d71a147218e4d1dd613c47225269a35213c470c52679c120a847294a8fa25e1a14343926716be06240888a8ea4cf47bc1848d531c321a8c2568538a4cb0344931c6dd0ffa1b1c03d52618822102a92fc3c502be01e292ec41108c5496e0af814ca4b3018c0b1814ca4af018c01c807aa4ab04d48e48d8ca4a7175420052518d0a1a8c2788a1ca4030a7c900524f81a21b743fe86c700c6493602083bf00f5492e2078e0ea49315548f252478baa1a7c5bb5245853e0c2400a801703120fe41294b55895a1a8c5aa5243879645be031916ea4833bac741523f895a0b028bbd1771cf610f4744523d84ce382291dc6dd01a148e6003807aa46f481c14c8e08a46b43840685233a25e35dc918c1f321dd4536342843f08864532870d0e1059148be1e28468a45b0c245ab522b85b6097a914d229054a0a9c6f252299c060a8c729514fa29e3a0a90ec6c7243947f62cf91fca44f17545ad522589860ed2877d0ef0439458e2ea9162a4471ebc38f821ca44335bc34286570c9e1a1c1298b6b0e4a16ec3ff8eeb0dbe357c22080d0a43f17b4005521d875e0edc03d48018b3639423f3c8010fce190a90dc1f306120994126520f80c6483a90ccdd70e71445e88b807ea42f058c90ac0f12427018c03f5211894a15342a2520f807e01da906c16301e20a5c880520b8b2e1852904ce1f23ba376a476c68b0d0a193c32c808d011e365c70791a91dd612b426485651c26155447649d980c62762903c29f052a388a902c5ad0c29480e2ea8e82832f00ec01e8ceb032e347a8dcc685237148061538e1ea3ff477c34486170c5e16b47068e271c860a7c07982c8a3fb0efc1cd51fb8aaa11a2880c06322961ebc38f821b0026001c880514b80c61b3c378914aa1ab111c86a4935926a087a4ecc9d90db947e671182ff1aad47de34391f5855a0cf2883c01901a2441c35b51138d0e36fc7038095222547ce1578614a3df47bc6c651dd83ee47728f8c76d073147be1848e1e8ecf1fc43b351ed83ee0a328f5c115236147a63b1877284f30244343827904bd1bfe3d786fea3cf1b7c06851e581a211a426386dca3c70abc31651e19c0e0c2471151df812a2c828eec687012a09dc13051dba1ce076a8e7c6a71901468e59583331919464e32b864f2345456e03180e9014601e48a4cdd70dad437e3578b98a0e7) (ReplayFast.packedGroup 6 0x18c40bb82a10116018c6f086212356324a959c76d146a45fa951c00b1c854a1e01190d50116073422c8b6502ee0a8403180d10dc21fc43b686dd0ffa1e14327868503023bac32b85bb0d161a1c8bf92b1250e2dc45bb85ef2566368672183451b42159495152b3878a167c8fd8de5068a3652943c08b039a0a8403180d102fa4a1c94b52b18d0a3bac51a83411c854a1e36e87fd0e124a1c0efce4303be0d142aa8da0a52f0d046f252878dca1ebc3ef82a10b3e4aca8bfc68721b70cf472341df9c860d140ef8da096cb008c0c08459039a022c1848b6521b510c61ac810108612d96351868716ee193c3428eeb0cae16ec5b885ef16ca2dea86dd0db01ea3a6286dce03053e193c3428eeb0cae16ec86a806301a21b7437087fd0fe21e143b686851dd639ec86a90711d3228d603183c5146941c63438b711ca716747574a35812e1a1429885290732118c1a78411081911663439071146a477c22c8e08946b008c83881770302025c86a81cd01161a1486d8a3501c60a4c15982a9081e49ac6f28e2306b2167c07992971c8128d686d802320e205dc0c080970d0e4ab412f8a3505360a9416b8de0946b1a1404b868704c600d4206841104be09943278eeb0cae16ec86a81cd0116018c34480d10dba1ff43698785256a4ac42128279016618c451a85291ca645fc2338df30b3e39b2729c5f10be646040be8a2e82ef05dc72950dba0e2382486d80231c3e377415292690302025c34280e30816103c208834f250d41c60c08097004643540e6808b00c61a1483880e30526103c1ac92b923be0aac9348e0b1c0e01041df80f324c94ae60c080970d0a41c4071840f006a0a4c34392b90552098495f92c181e603d471752bf8046193c34281811dd6195c2dd8097081e0d6420590d5039a022c03180d10dba1ff436392bd0d4628d634586890d0e10c431880b3146a05f45bb8b710bde2dea95ec0631cf6493473352b98302025c342907101c6103c1a7840b08220a4c9349287a50e384a838c023255a41c48ef92b924d14aee3428eeb0d1218b495452b9a3be384c86a808b039a018c90080d10dca1ebc3ef8e1f0d464acc95bc5991c394ace30e8604a55b03cc07480f51c2638bc13c8d00a0e3008c19692290c9e1a140c08eeb0cae16ec04b90d5039a022c03186890d0e034436e87fd0da641c435192ad04be098c1328035081a1044959817d16ee2dc42f78b7b0c6209e495892b58076029a959c41104ca018c06886dd0ffa1b4c32786570b761a2405492b104f202cc3188a35947e28ec2f78a34a56334046758cf9078a4abe2cf916ea55b1a8c01190d501160734196922900c6034437287af0fbe49a46ee859f0c0a18747095071812e022c34286871c3e097c1318265006a07dc2068ddb082241c401f80a71a191d863ee876106714aae2cc8e86a5531a1c5bb86570c9e2dec2f792a78b622dc272fce890cae193c34392a88303008c27890d5039a022c0318e7f01ea060414980d10dc61f743b092a71c1e397c8e68e449cbf13c472f8e88a55316ec3ec8b70a54f435404581cd1cfe03d4031829301a21b743fe87351d120aa471592918c420b220c0c4f11cfe03d40118e8921aa073404580630302487470782a101a21b8c3ee876125214a9673f868b0d0e15946d192a38aaa2d8a948c6871cbe4a0a90ec0630d0e025459082631bde009c01a81ed03ee0a946e480d1007e1b7487787fd0b2e48743ec418189e239fc07a80230d0e11541c981811c1e4a4419e926aa52313c47448e7f0d120c24351862d0d0e2dec30c8e869cbf0c240e682a10d460ce20c0c0e101ba008c2788e8921aa073404580630d0e2c841318def006207b415280d10dc21fc438d821b02aa0cf493982ff1c89008e34281810046025c775844d0816103c7398411069e0d6472f8041077e4a4474847279bae1c9a948c08b00c603d421b929105260aec72681cb24c94a4621b80f50c22185430b859708ca41bc95052858b3a3aa2925c0f3087a490a011c1811d06022c0318e9101ea10d401180e305260abc15c82bb056a38dc6fd8e4d1c3207cc0e59284a47348e436e402383023a4434380232522386495181cb24954a8e0c08e830d0e4a8c925529f886a018c1aa929ea54718542cb843501ea022c031829f01a21b7c37087ff0fe21be4392876d0e3649149508e73240a2a246fd52a180c64a7e1e2839aa52318443448687012a097c131802701ca0b8431a402383023a0c74886870046492a885d10b0c19008e0c084511ce60f141aa80d901ba10d407a80230116018c0e58dd31c320a7c06886dd0dbe1b843fe87ff0fe21e14392876d0736165c306861708ca10441fa8413082a094472f8d07231309948c44dd380c61a1c59082631bf607dc15192631ba5398e1e583bf1cc545d6031844322ea4a4294ec0f301d233ca948c0630eda1c6c1cd83bf151237a2946c6cb0fe2493e39c82c8a37703cc221859d248506060c082bb0526038c06d84f10d0a46ec9358e451c8e102c2078411069e4a1a8ddc18105720abc14980e301b613c40e6808b00c61a148dd928d1dd6102c2078411069e0d6494885970c16185c94e8e2f1cda396c0798443249d4a760e6808b00c603d421c928701a2395436e83d10ffa4a6e3c28464a523073404592911c5e39b472d80f308864a5e1df916ea523)))) (q (q (ReplayFast.packedGroup 6 0x15a2959c6dd0ffa1cd415382c31c4d36de04a82a70116072c03180d10dc21fc438d876d0d0e0e4c0ef8def0fb2087410f81ed002e0bfc131839f1abe037c252815883bf022c03180d10dc21fc43b6868506aa077c6db80e30a96129495983989b6f025436e87fd0d8e018c343826303ee36dc01f807b25670f246fb41df86aa025403180d10dc21fc43b686850d0e167c1cf84a50a96038c13181ed21dd05ee04a808b00c6034401186870552477413c825f04c6099401381ed02f6371c0ef8e689b8f1a2c342844f0a8e0394673c1070ad1077e36f87ff0d6e1b743fe86d30116018c6e38cf9007e077a0bdc08b00c6034436f87ff0d6e1b743fe86d319ce00fc91a8def19d60d540bd523580c648d2673c6df0ffe1adc36e87fd0da6022c0318dc919ce0d5401d817b82f6028a951c2a70116072c03180d10dc21fc43b686851c1e37749588e0d22d2113c9518d52a563167c94f8e12a55b008c6d68e892222387c04a8b211c060cb491481cb0116018c34280d10dba1b843fe87f10d8e1db48b58e7b22d2113c6b792a38a96044417f84a5058145ae1aa916b24130f24752516b812a018c3428687073201ec252803b007e152c6868ddb01c645aa8bfc6e10fe21c6c70f80951642380c196922900c61a1c90482a903de098c10d802700620bfc0aa8d6e9b5b072c045868508a6151c2a6917f23be0ae490286111c1a4a8c30b8dad1c3a1da41e587fd0f0a11a4709517f88a6072c22c924d22fe4a8c8b491671bba385c6a992a982ce4a9e17f9100a547497473484351cd9497621e84371cfd493614c82a31bc145fe22c84530396022c03180d10dc21fc43b6871b1b5a45d4706915d056a482a8bac68508a6152c25281cb011645a48b38ddd057a354a8b3c689056a47128aec0630d0e37b47068095056a45726d6c68508a6152c252806325020d541cf83990b2e0f2430a82b51c2d116634284530a9612942a381cb01161a2c32b864f055e18542db807122d215a408380e5012a383c6ee8e131aa60a8c21a82bd8222060617f82c080471a140118181057a3bac739916722ea45fc7268459038236b41a2800a88b33aac22c82a1088a022c03181f3246b167c877517fa2ea022c0e5830922fd47f634486870c4218c45bd91f78bee2dca8bfc6851dd645fc7558e73088a0a8403180d10dba1ff437087f10eda1b7c3ff87250f0a3a448fb92a10b323aa28fbc2a1012e1a141a78017081a094c20892bb0be211928b3c02303023aac34282bd1dd639cc2228097011638645908dfb054a167c8fe91671c9a072c8fb51fd8302386407992ad055238da8fbd17f0d0a3bac8b78e72a2ff1a147758e73078a3a4215ec181057a45d607a8e909b4337ec75586570c9e1a1c73987618b760fce2cf8b6a84f30aa413c42bd83023a0c15e83f31c99116687a8dfa87e7008c8fb800a857b008c0c08eab057a477c9238e18857b008c0c08eab0882022c0e58063054e034436f87ff0e4a37ec15e8e190baa0c240f98252857b06040118eab0882022c0e58063054e034415e8e370c3e0a9c91a42bd812a1b7c3ff86b70dba1ff436981810116018c34382a904f2097c1318d0704ca07b401d81dfa56a028c1f9817b82f600620c0c0230302116415e876103be03d451ad0f51c8d077e22c802303020af43b08177054243540e6808b00c6034436e86e10dca1ff43f887af0f0a1db43ef81df21ea388c9358e470c0728d43108b650c05077e01190d50116073422c8181057a1d840bb82a100c6034437087f10eda1b743fe87850d0e0aac0ef90db0d0a3bac345868725622ddc6d08b65812e018c34283c5221e17bc5b2510f878a025c031868522e9077e04581cd054205f40ef83411c8d077e03180d10dba1ff438486851dd6077c03180d10dba1ff43c286e10fe21db404b8685078a18745b2c46908ca149c2088399069e10323b0c1cd01160c245b282ab25822d94155829f21aa018c068910f0dc61a8c3b04b658d0a3bac5b280f51d321a8c8bf80f50d0a3bac73685991d2945fe32b864f0d0e4a9a5b2c29f16c945d6950839d069e149c92e840ca21f435414f806301a21b843f8876d0dba1ff43c286851dd61a243438e7b1c7e3a6451a8631221e2dea5b2d0d500c6034437287af0fbe1a1477586890d0e2d943518b7722ea17bc3168b7aa2eb181430b92a896cb435403180d10dba1ff4363806f0d0a3bac73d8e99078a2d942cb822703ea376c838c03f00f52d961e2916e857b11640c0802316ca0af483880f301ea391c1568e2ea0e3008c0c0845916ca0af40bb80970d0a038c2078359069e0a4c77590d5039a022c03180d10dba1b843fe87f10d8e1db483882ad254645d42cf924d1bd141c6011817700c649ac6f291fd1c810af604b868501c6103c1ac834f0526193c77586570b7608fc86a81cd0116018c343832d06120af483880d101ea469c74c86a316e2167c6f950718c9e195c2dd868720e21a8c5b88b770bde0b4c5bd50718dc21fc43b6864f0cae16ec86a80631c0639ec7339071077e14c41cc4b6596ca45fc943c0f101e603d47238e2f23570d146d3517f88b2008c5b2817705421a140c08eeb21aa0734045806301a21b7437087fd0fe21e1494392a3256645fc86a808b039a05dc150806301a21b843f8876d0dba1ff43c291ab0b3e187494c51ab8d12) (ReplayFast.packedGroup 6 0xa949589139226505ee1288cf702f60d140e08ce2967f1a2c3448099082a10b459f4b478d0e383c3ec825f23020b7c5b64b3f8d0e2d245a685f7168d1e1e12880230866022c0bf817d0f0e0f940bd8279068238220bdc2510046114c0bb844b086633bc0bd8cea8f0f0944011845302ee112c2198e0f1bde05ee152817a87cb00ec1aa8415014a1b5c36a87f10ffe1db43c38de884a3008c12880e701e603a407a8e2f1b6e0c24680809107ca1d848ff91a7167d470617f85d515dd2cfe3b085250d0e39b473f919d1be601c417f90ed15de175474c4761889e39b21f2c25101d203d4680809101e638bc6db830901ce01cc34286570c9e1a1c1c9876123fe26148e08e990b76102c6f984250b3e398c1f28b3ea3ff01bc15580e48ec3008c2258760a3830e4c4c286cb9cfe3a642ea86ca9b6f340413c8e12930b195c32791c08ec3094407a80e901e6008c8388e7f1c5e340413c92471c251b2e1c986570c9e1a1c3b08df284a3008c342825107de3bac2258547130a36dc3658e811cda396e344843b1d42434a365c0970d0a008c225840f06b23bac72a85470a9a00a420584111cb643b471391a70082018c1e8807b0d961fc43c4862908d5396e1f792ac9b6f2614342802304a2112c2a38db70d12111421b8e990d660ae474091c48d67025c342844b081e0d641a780330052022c0318df31cb607cc02083bf00f61b1c3fe86b3003204440aa8d629d03025c342840f06b200a42058689055603940809074930b094404b86850046112c20783591dd6151c2058411069e152c2528db7053e022c0e5806301a21b743fe87850dc21fc43b689850a9a469c73883db08c526160318e63073109466db81cb00460944219925d130a39a48b48d5f1d02059c8ff92051d1210ec73f5205857248128ffcd5f053e4a9c6f74985804636dc128925d061210d41fb85250d0e26148ce81671d1943b632b864f055e18546e385b69cef01fc87381e084a336dc14f81cb0046022c031868501a21b843f886ed04a239dc9238e6922d2113c6af854b02221294876814c9cef09446db829f0116072c03180d10dc21fc437686dd0ffa1e1439a832d00461a14917854b094a49fc73b92b3256e0af473491691abd39de34285470a9a0ae430886151cee47fa93fc685245e152c2528063251604440a681671d4939de155927f240a184430b846907ba39da95bc685004648bc2a3854d0a9612946db829f0116072c03180d10dc21fc437686df0ffe1c9436e87fd0f0a0c2429292b303e6094c1fa82bd25164aac305861720ee46768ce8d62a557018c944528b9cf645a46b742bd8396022c15e523180c64a2a917c44f08a639ea128cdb7053e09449238e7f078a022c0e5806301a21b843f8876d0dba1ff4363921125564a82908c063001201ea8c3c54d08d136463ec923084a3008c34491871b22094474484531d430ae48e242519b6e0a7c04581cb00c6034437087f10eda1b7c3ff87250df2008c342924504a2038c15c92b70a9536468c38db7053e022c0e5806301a21b843f8871b0dba1ff439a80231d423a246f78e2b08a63642750cdb7053e022c0e5806301a21b843f8876d0dbe1ffc39286f90dba1ff43c2830900461a14922921120e2152c252839907960f2475051879b6e0a7c04581cb00c6034436e87fd0f0a008c34292b90556094474484530c22151c30b8e7f0a9a48ba128cdb7053e022c0e5806301a21b843f8876d0dbe1ffc39286f90dba1ff43c286c70612008c3428687248a461c1e28de9073210441fa8415094a495c45782510a96099406c84530172343295cc3930046195c32792b91d12114c8e0c2af23814ae66db829f0116072c03180d10dc21fc43b686df0ffe1c9437c86dd0ffa1e1418480230d0a49149089071230e152c15792b7894a48241cc521180c61a141e28de907320fd425282530a9607cc2298e02a30f018c34290710a9612941cc839f0792165c30a8ea4a0e3114c74c4de980c61a141e283992422118a6dbc1cb0046022c6db83ef1bd241c49479187255b434c21d91a6a30f111421b8e98a0e30fbc8d48e0b886e384a6f4c6850896152c2528097081e0d641a78029006a3bac19680630d0e382c590928f04c648a415480d10dba1b843fe87f10d8e1db495e8de9257237b26f4c06307320e7c1df859f1bd1382e342844b0a8e153404b840f06b20d3c205841107de46a47059187077e1da43fe878508c6384a6dbd2ad1b6e10ec2208e7e9b6f4ab415381cb0046022c031868501a21b843f8876d0dda36dc8ef8e0f20e238348b4844f1aa6152c08884a5029a059c70b518780c61a142a584a5230e0e62838d1df1c264adc94f4db7a55a0a9c0e58023254605ec6db802303960a9c045806301a21b843f886ed20e24ace03186851bda45a42278d510a960444252814d02ce37da838c095054e018c06886e10fe21bb436e87fd0e6a0cb434286872566037c071854b094a4ae48b48e3320e2430e1308265058541c637087f10e361b743fe86c700c600d40f681f7043a086c2cb82ff2186353c1db90709c67018c8fc8e331aae059c0a852b9812a1b843f8871b0dba1ff439a82a700c61a1c71392b904ca098401881ed04360bfc0aa8d5ca5730a9c16152b3812a1a3434586850d121a1c12f826304ca009c0fb82912566113c2a380e501fe)) (q (ReplayFast.packedGroup 6 0x195c2dd80230d0a250445c80970816103c208834f08ca23fc95048b98d1615941e284370726008c04588b925421f642cf84011bf636542f791fa92831a2c2b280230d0a1a1c7558db322fe155491648b98046022c0318685001200541aa839700f206146d181d918751dce1c98399073a0d3c1aa91370fb23a2236dc3c5086e0e4c011808b00c61a1432b864f0db639346f281cd0ee605dc91485bb0b3e03446278c490dba1b842f887fd0fe21e143b684690a560e723b9c4370046022c031844d1c8a0d543b9929f0b3a39423b9c76b0eda1ffc3f887750dc20fec0688415053a33dc13c8e088db70f1421b83930116018c0e586db2452115406888b9094a1dcc04581cb00c6034437187dd0f5a1b7c3ff86f901c6037401181750d0e2a3c93e8dd304c612b40f692351aa122e637087f10eda1b7c3ff86f90dba1ff43c286c70396036406e83c5086e008c04580630d0a0e641ce834f0012005420680790312061420883090336118c8bf854d03b2167c0f58d948db7072c21b808b00c61b6c45c80d1054637ec2538df691731b6c252844d086e1b7c37087ff0fe21be43b6817b254209443b9c0e102b11b6e22681cb01c603741e284370116018c343840501a20a7c15192811bba0d5413c825f073233ac1328773082a1b6c95a440580c61b7c37087ff0fe21be43b6817b07310946128859d1bf612b46a842519d5212b46b6417b8396008c045801506aa0624184928080470944943802321ea44e2011c8b9080a487c202802302f64602202c8b90bda101412886851c86470c77591d8917322e4342802302f6151c128817712823a8489cc2511c8e22e60bd8251117247140bb843b22e243d4711829b227145c60bd80230d0a151c45c868b055645c4128817b080a22e48e28177087649b489c51c58d120ae486086109173008c0bd8251117205dc21d91c32302002a8e1d2292271460634285470d1645c61a28568a2731014011868502f6152c25282510116018c88bce4322d2356472481110392059c837c0d1227e053245cc17b04a2008c34485f511720a4c8e248b9804609440bd85f5080a1a147508e4311723bac21a8e449d431a2451ac2bb238922e6202802304a2022c0318e4322d2356472481c902ce0f6c88b45f58d0a151c2a5868b0d12261415780711dd6371c30a856901220e941a28cf7085a3944722841507ba22e2202c251080a28d42fa46e78d123a822fac4050bea0944373800b1c8d338e1c991c28dcf10141c9817b04a2470c15d8e46880b17d4342802302f6151c2a6854b094a09440458063086e0f1420291df169205dc87a8e091c460a8431084690f121e343f887630eda1b9c1ce80d102fe47f25a4c2b920dd10161e284370bea1a14011817b0a8e15342a584a504a2022c0318ce702ee2cfc5a4817f01a215142024b498c9e0e4c32b85bb1692338a673c3c5086e018c837829305760ad47048de503e62d341cc834f06aa44dc7224b4d8ed21dc43fe87af0f0a1c7c234821d0c2e165c30545f58d0a008c0bd854704a217d44a0d13920d917d65a682ab0d0a008c0bd85471d020944343928304a2018c0bd80230d0a152c25285470a9a2d3415583c520de05dc21b808b0d161a1c1aa83990ed21db43fe87f10f0a1b842348463082a0fd42fa80d102fe22bc67391fe8beb477c15085f519de250408091fea0df10dc30886150c2e2dce2cb8b72969b0e4c0bd82510046022c031898502ee11145a6906f16da1db43f886e101a2070489c91ab1b3944e61a28e4696db11141c986850a9612940318b6d069e0d5489b87d917a20e7289bc68521b7025c207506f854a37ca5b6c4450d0a152c252806307320e7c1e4859f1bed2d36128839302f626140bb84450d0a008c2a3854d0a9612940458063078a2d342028b6d0b3e41bc6f282a1068a03440e08d9496db018c0bd80230d0a152c25285470a9a09441c9898502ee0f145a68405088a193c32b85bb01162db4671506f87261a1434387d90b3e025c2078ddd006a2ca2671c44523022dce1ce906f08d1101622283930d0a1b7437087fd0fe21e143b6846307320e74208834f080a1f625a6c3c504a20e4c0bd898502ee111432786570b761a1401185470a9a152c252808b00c60d541cc87690eda1ff43f887850dc211a423183f5169a2db60bf80d1054a4a5a5a6c6170d0e2ddc2f98b4682f7038c34382510046113c0bd833d1c8505ee071868704a205ec86d461d8d5611a22a2c6e10fe21db436e87fd0f0a0f14031868506aa4a7c1cc859f094a37842a28621230d05ee12880230896038c34392830c3a0944011845302ee05ec22786890d0e17545bb8b4d16d617cc3168b72969b195c32785b08c3b008c22580e304a21a1c941843301160944011845302ee05ec150806302fe034437087f10eda1b743fe8785078a1a141aa8399094a15142a6861d08d105ee128817b23be43d4704417b8046114c344817b0c620f1412881770896113c21980e301ba05d432b864f0d0e16ec3c3825f04ca077c0bf8b471693167c8fe8de0968f1a1c8c08b6c83bf2cfc045806303be44dc7154b3f85360a946f0478780c601cc7038ddd0b3e45c20bdc0e304a21a1c0bd91df067a38220bdc2510046114c0bb844b089e10cc07180dd0116018c32b864f0b761e1c5a38b3f02f609e47048ddd068a) (q (ReplayFast.packedGroup 6 0x82c051812b033604f469b4da380461a143438eab22fe22e618486a116bd17d60e5815b0116018c22684511cfe37cc73683550546034437087f10eda0e5c1cd83c91d190e5e2ce8e9482b7056c1cb88b9086610dc21d84350bea434a45cc3971bca056c011808b00c61a1445c854b0a8e17d4252854d245205dc88b86850cae193c1c983c508b2167c2dd8769189e31243fe85f10f0a11a245cc0230116113c229844b1c8605dc722859f06aa4a7c45c86db8ed61ffc3ba439782b6008c1cb8433086e10ec21a83b121a50e5e0e5815b0046022c031868b0d0a0e5c2a58547094a0ec491480d10dbe1b843ff87f10df21c943ba876d0dda116436d927f256601c47759169057a49dc2b492a3020e365604a82a901c91b6e342854b094a008c1d8808b0396018c06886e10fe21db422c86df0ffe1dd436e87fd0f0a1b1c2a3854d1cf639c41ed846308221b6c7348cf9812e102a36dc0230116484420a925319f209e4706445980c60f143b943b18d0a1a1c4c282af00e23bac6e38459061222921cbc1cb02b6008c0458063089e114c225922901a21b7436f86e10ffa1ffc3f887850eea1db41cb8ded1bde380c1aa8da31bd10e5e04581cb00c6034436f87ff0eea1c9436e87fd0da6112c22780e301ba008c34383b1078a48bc734839707fe0fec2ea80090db50ec604581cb00c6034436f87ff0eea1c9436e87fd0d8e193c2298657089e16ec22580e100460ec47348397151f48441fd43b18116072c03180d10dc21fc43b686df0ffe1be401186850d0e0ec4184818916b2042c00a81110b3e0e649498d6e8763022c0e5806301a24abc8bf415b8046022c031868502b60ec46858a8f1c9a379472181cd00e23bac7228d95245205dc06886dd0dbe1ff43ff86c70eea22e41a7801724220edc6fb4d95855e184430a8e550b2e394470483dd053a374a685c685087210d48a74a8f83960ec40ad80230116018c3428687151e48a406886e30fba1eb448580711a1637ec70186a316be243429a83090aaa37746ca82a91bff041c0724d0b8d0a3bac04581cb00c6034436f87ff0eea008c3438d0b07b6458c8b8830916be37fc75251718dc61f743d686df0ffe1dd40e58023011645c48bf5163876e01c404581cb00c60d3c00b8df7a5120eba685c6df0ffe1be436e87fd0d8e072c011808b00c637dc68583091d3b0624002807a9bff494c8c04d0b8d0a3bac03886e30fba1eb436f87ff0eea072c011808b22fe3a7435185350a9e385c154921d1caa0fec22f8c5892171a1432b864f0d0e39cc73d85bb0d46313c5af8c55121617bc1848c591c1a2cf61548e54951f072c011808b00c61a143438985055e184430a80711dd6185c2cb8e55151e342c6fd8dff1bba0f7414f830901a22d7c59e86dd074a1ff45a887850a5611a2685c1cb0046022c03186850d0e0a8c06886df0ffe1dd46e983dd1d0e38741fd84150612342c452810101c9374e03180d10dba1ff4363807b000e43ba547c1cb0116018c00a8a8f1bf637fc1ee8ddd1ba60a7c0684e558d0e025412f82e185c203926e9c02301161b7436f87fd0ffe1e1437c846923f606142a68d950336041c0f54a8f802e072c0458063054643ba1d8c15b0046022c031868501ba038c21983b11c9a390c0e68eeb08a23914914817701a21b7436f87fd0ffe1b4c3ba88b900122a3c8b18e08951f1a1c13c825f19ee099420a80a69173494c1fd8e09082a09e467b43b18866056c011808b00c61a1434381cb117248a406886df0dc61ffc3ee87750f5a2a3c7758dd31caa0ec48b8830924a62d7c8c0c6a31d0545c634586850d123a74351853508b60fec5e091a904f210b274ece831c320fec13c84151a0d0ec60ad8063004622e4219808b039648a40688e55151e1b8c3ee87ad22e2374c1ed83b70dc21fc438d80e1069e005c74e84a50762165c10e4e9d839610cc29c8e9c9cab1b7c3ff87250df2072c04590d322fe491472a5171839610cc6fd91391c05374e3428eeb0dc61f743d686df0ffe1dd40e58433004637dc72a8dd322731a8c733c5530a69374e0e5843301c60374011808b1ba5395636f87ff0eea1be40e5843301b20374011808b21a645fc1fd83090822104c20a81871cce34340cd805b016d374e6e98e8324a6386229cc6a30a7137de36e87fd0d8e4842547c0e301ba008c34286570c9e1a1c7398e7b0b761a8c5af8c55189e0c242f78e0d2456316245cc1cb0866038c06e808b0d0e11342288e691bda0a8c06886dd0dbe1ff43ff86d30df21c943ba839707f6002492286db9c1a09e412f8cf904ca029a1cbc2a301b2037404584110826105472a8cf904f2016c706921b0171056e011808b00c61a1432b864f072610dc1e286db130a48a42dd815b1c9a37940bb81cd0b3e03446278c490dba1b842f887fd0fe21e143b684690a561dca0adc3930db6261491483c5086e008c045817500c61a140e580d10dbe1b8437187ff0fe21f7437c876d0f5a1dcc25288b9020e0e5c04b840f005200cc07282a902b62a3a1cbc6e10fe21db436f87ff0eea193c1c986570b7610dc011808b072e4a8461d87d90b3e0fec6d1d253082a377413c8cea98773aac2538ea4872f1a141aa83971d063a244a0c6a3189d22e60318437078a0e4c4c286e10fe21db43b986df0ffe1dd437c86dd0ffa1e1436381cb0c9e) (ReplayFast.packedGroup 6 0xf1401180630d0a05ec8ef8de9120a072c35d81770a96151c3108405094a15345b9490580fe05ec8ef92670046056c34486311bd2077c1e2808b00c61a1406886dd0dbe1ff43ff87850eea28d40bb8e090c4222e4482846524c2391251ac07f02f6477c933808b00c6034436f87ff0df21b743fe87850d8e008c0ad86890c6237a40ef83c5146a0c246fb4a358d0a387c3108c5908d21a8c2a685471c3105ee0ad868900fe18c40ef83930046022c03186570c9e48a42dd817b01a2072c0bb84051c4505ee1c9864f0cae16ec34486310d0a1b843f8876d08b212942a5817b18761016310854482f70e4c32786570b761a147118de11c7e38dc351859f189d01fe0ef815b0d1228d40ad81df0dce1a1403f81cb0d76152c2a384a50a9a339a03fc1df078a056c045806302f6481c06886dd0dbe1b843fe87ff0fe21b1c37c876d0e3637dc1848de51ba643a403d807f0b2e002430a839901be12940a481591ab105ee0ad840502f6493414b8de482f710140ef83c50116018c068861d251e0ad4905817a8c3b022c03180d10dba1ff439a8ddd1a36374a202c15b1c46381c94782b51b5a39c471b41df82b6008c342868903be477c20290f50c6237a430e81cb0d7605dc704844b0c421e1e72285d518a11876011815b03be477c20290f50d1218c46f49267078a022c031868501a21b7436f86e10ffa1ffc3f886c70f0a1be43b687871bee0c240bb86210c3a31626fbc0230116018c74e4de98d0a1a1c8f08e3f16b62d7c59fc5f116b91e1e34486310d0a38247038e1f0c42316462886a30bee386494f844b1c1d1016071868708a637dc0718687067a10122fcce37095a355a202c44d08a6036407180dd078a056c011808b00c6101490380d10dba1b7c0bd87fd0ffe165c36387850df2183492b861708d2119420885f91d06393420a83091a0e061c0cd80b68bf30f142a785f91c911016226845303be477c1e2815b0116018c7048e19080a381a0efc39302b6008c32b864f0d1237a431885bb03be072c0bb85450c42463c71145458d0a316462885f71895077e0ad8de90016056c6f4878703be08fc045806301a20e4c32786570b761a2431883c51ce62cfc6fd8de51c06112c18485450fb22d1a739c23f02b61e1c0118b3f1bca2d247014b3f8116018c06886df0ffe1be436e87fd0d8e008c0ba8dd300f6167c002817723de06223c3d229167e43aa0efc6890d1a056c07180dd0d0e05d41e28de90f0e097c13181f70522099401a83930116018c06886dd0dc21ff43f886c70f0a1db47398e8108aa077c8b58e889d030f141c98685081a104421284650c424af23c3c3930c9e195c2dd86890c621e1c70f4e739bc2444c71f81ef246937a6071868708a637a46fbc33d0d7537a60718687067a114c1e2808b1bd237ec72682a3250a374a6f4c44d01c603741e2815b0116018c3438df71bd2098c0fb8e711bca388c6e0829724c539c61e2815b0116018c92680d10dba05ec3fe85970f0a183430b8e418aa611a26fbc44d01b2038c06e83c502b6022c031920701a21b740bd87fd0b2e1e14306861708d211942fc84111c8a388c20a8413058e33dc8c48e409bd311340ad808b00c6381c70484058532034420284a71c2d368e3428e911cfe3a042a34b6d88661a1421b843b086a342c8698547240a3a0473447618ec22c447098b3d1c8e23f45a4c6850d0e0c243518b5e967b3a64588c4511cd929d62298e90926b15a42a3490d898a152a485c4a500c6383425e8d531c2e04440b3814c91fb1a143438e731c323aac7758309244e3a0a47cc3c500c61a142a58547094a15345a448c5882a231245cc35524a51dce342868716be2d5c2958b508e23390c70688b91ce51aee0e581cd1c9917e601186850d0e1014184852b16bd17d616d80b882b708bc0ad417b8dc21fc43b686df0ffe1be494f92a102f639120adc68723ea056a29cc2d704bd082e49a80d082b7056c1058e46876305dc6f286850cae193c34383930b3e16ec47c88fd18922d6462780e50be20aa46258e09059e091c53a420b82b6008c342820b086614e41d885f51cda3bac8b4926f1d321aec17f8b170bf22c422fac4451d3114e621986850a724354755844508824904485453988661a144c28eeb1d2210fc73f420b8396056c011808b00c6082c29c83b12452034437087f10eda1bb42fa8b6d2566082c0ad85390396022c0318023076248a406886e10fe21db437685f516da1a142a584a50a4a0af48ce45f58d0a152c252806324fe48243b9453980461a1432b864f0d0e0374071844f08a6112c83887611be639fc2dd859f1892313c2ea85f1254648ac625420b82b637cc0e5808b00c6056c10585f52452034437187dd0f5a008c34286870e223bac74c853906122d6c9018b5e8a731a1477583930396022c748853923520aa490e453980e2072c01186850d4614e44868535167a039415480230d0a385c2688c5a967b05d4346868b0202041c6db8da70376067c928471180461a1432b864f0d0e16ec4858da30b3e23e46248b59189e0c2435185f11c322cf462545f5930a0abc30880711caa37cc70982a303e648c2105c1cb02b6008c04580630d0a1a1c06e80e30bea48a406886dd0ffa1b4c36387111d223a643518b5f0612384c6db91dd04c6097c01d8dcd003e00c40f68265241e))))) (q (q (q (ReplayFast.packedGroup 6 0x39c01186850d0e38bc7238d011b6e0abc184809111460394117845116221a1432b864f0d0e37cc1cb85b716b101fe0ad807f0016056c0c3807f08663a8203fc71103be061c219807f02b6008c34286871c8e1b9c1848df30d6639b47758e7f087e117c8ce46b382b6061c21986e700fe10f42218e7f0d663a420efc1df0e211e1e342914e8e23061c03f86851d321114220861d9cda3bac73f41df830e056c0ef8e091c1646a41f7843f1b5a38620efc43322cd061e0ad8187001646f40c3c07f1c8e077c0c3807f02b6008c184861c8d6b12942a5461d8d0e1a145af8b5b0d1218c459f8e9883bf077c8ef807f1c25061e03f87870116018c35a815b03be477c91b80d10dbe1ffc39286f90c3a391c03f815b0046022c3428687061222940c481870026043c0cd824d04ca09a41338d371a023734373805d01b202d230ed1df1c25077e03f87870d6a022c03187112452034436e86df0dc21ff43ff87f10e6a1be438d81df0c3a391c011807f24521a14343830916b6469c47e88ff938e380a47ec07f0f0e022c01183090312042c343868511462d7c0318a8911fe055493c461d80fe391c0ef807f0f0e022c03187112452034437087f10dda056c011868911fa380c959861d1bf523f603f87870116018c38892290d6a056c01188fc91ff17cc16448fd8d0a1a2470986311d3223f42cb88ff0a8923f604a80d10dba1ff439a868721de07b486141df80fe1c440ad802303bd1dd61308265058d077e3278657072616ec34286891be618c474c859f03be312a388c07f0f0e022c031815b0e22481c06886dd0ffa1cd43ba8b110d6a37cc0f992ab153d1e1e0e58e468eeb1c440ad920700fe022c0318df31c8e07cc0e5839721dd1c4635a807f0d0e37cc7098e470546025415a825f03962a3a35ac07f02b638ba30ec6a30c5e1a1462a86570c9e31642f783ff8b66313a03fc15b0d1201fc2198437087610d48698e5b1d4218d421d8437086a434c685843300461a143438611056a46a41ff8eeb22d239146f78d5f08c30c2422fc2ff15d10ffe21a84370876434c219860b0cae193c2db41858d0a456203fc15b07fe002c0ad868907fe18c403f80230116018c342868708be2c840c291df24ce1e1c0e580d10dc21fc437684610c4214d45ae88fd0612242c2a5446187fe06148ef92670116018c011807f02b61a24318845f0f0e072c06886df0ffe1dd439286f90dba1ff436381750d0a1a1c35a41859642117c0ad868907fe18c403f80230d0a11840c281cb0392187435d418587fe48a422f815b0d1218c403f80230116018c343818502ee37943c38621080a02542cb82c721de09948ea418587fe48a4045806301a21b743fe873508be4a44388809507fe48a4045806301a21b743fe86c700fe117c869818500f60f6c75241858116018c06886df0ffe1dd437c802300720024002803b07f6061451a8d0d0822066c13280bc8e230ffc914808b00c6034437087f10dda1b7c3ff87750e4a1be4342802300fe056c344863108be11847758b210e22152c959927f254612f425282bd24ed2c8622f815b0d120ffc318807f00462c848ef92670f0e072c5b947878d0a05dc7218e090c423bac3c34b738116018c06886e30fba1eb436f87ff0eea1c9437c86dd0ffa1b1c8ef815b0d120ffc318807f004605d4342868716e6113c47e91390d692dce34286871cf63834310830916b92c8622f815b0d120ffc318807f0046118422786bb0d0a008c03f83ff02b61a24318845f08c23bac91480e301ba022c0318687164205dc722862118a20b1c2ea826504be3822590c02300fe0ffc0ad86890c62118422780e301ba1a1c388825f151f099451ac08b120b018c87147118116018c06886df0ffe1dd439286f90dba1ff4363815b0d120ffc318807f004605d4342868711fa14d435ad0d31c3e47bc9228df716ba11741fd45358d0a18843518c5888c3195c3278e7b0b76101222fc15b0d120ffc318807f0046022c03186851c46389c71f8de903963bac1538095164238ac0688de10dc21fc4376871108c238dc35186b508bd1186342854b097a1294719445f8396022c03182a701a21b943d787df0dc61f743d686df0ffe1dd436e87fd0d8e008c35185350c0a118422f8a8e8e23056c04a8b211bc20a9c0e580230116018c342868701c6113c1318e3703da1a8c87786b598aa17bc62c43ff8d0e471c03f815b00461a1434383ff23be1b9c22984510e210ffe03f89050d0a28d41ff81cb03921aec721861da2ca35621ffc07f120a28d40ad80230116018c342861d1c8637947759167052e391470480d103e61b7c95587ff0c2a182c37c877501b6035c30b82c704ca09a41338cf71b82016405c80b50822066c1ff8247030d18760ad86890c6a022c031807f120a0a6406886df0ffe1dd437c86dd0ffa1b1c51a80230d0a1a1c305861d061237dc0c48b5d002a004c22e92ab07f61ad230ec07f120a28d430882b50c3a0f7470e4a358116018c071845308a21aec6f68e430546034436e86e10ffa1fc439a871b146a165c8854a359bda018c544915c920b056c04586891c46389c0e5845122ce48147038de1249a07cc955817b8c6a182a03fc15b00461a1432b864f0d120e4c03f863102f643d487585bb080a15146f0859f03bf4644624417b82b61a2403f863103be) (ReplayFast.packedGroup 6 0x4d403181811282023406886e10fe21bb447f80630b3e35bc6a2833585fe44820c0c3930c9e195c2dd80f50866038c06e806300fe3a246f7890b1abe34cc0f9808d066902a68ab864f0726195c2dd868701c6037434281990062098c9008117021600cc882819b078a03d42198023026a018c32c871108aa132420684110bfa060493d808d01a21b743fe86d30f0a1194231854d0aaa1dcc12380a914ea17bc547cdb30d7e343253ac685189e14ac60a45fd80461c441c9864f0cae16ec90080631d5638646fd8d691a7a02342cf81f3066b0bfc0af85fd165d060690083c501ea008c09a8063066a250404680d10dba1b843fe87f10f0a1db42318b650a4e35bc0c08e029283387c2cf8ddc866b0e4c32786570b76480407a806311f2023419a48f99c3e37746a986a305fe2cba451c0f50866008c09a80631b1a0a9c45191df225e472422587111b12034435186dd0dc21b8c3fe87f10fba1e143b687ad16ca399a451c0231b1a0a9c1e2839301ea10cc09a86850cae193c2dd8d750b3e228c8e4844b1b120e5c4a048a38046018c13c917b19c10e5e0118d8d1aea167c1c9864f0cae16ec15380f50866018c38884551b121a8c499833581a21b7437087fd0fe21e143b6910e84a3008c346868b0d0a1a1c1578c3b04a235f47238093220a066401281171146008c44a8d7d0d0a1a1c0498199022e34ac0af91d100c610cc226845308a239147268e4306aa2c42128c2af00461a3434586850d0e094447c8251072e008c2fa8a75055e0cd43084a75855e0944308898500e20ba22fac68b0d0a1a240498091012e338421688c51b050cd617391fe84a30e5c61d80230d0a193c343865901ba10cc226845308a21c4454782511b0a29d473f91570332023c6b184c9021612b460c8b51066a17d2547c02308a61c44228843301ba30ec1578063146a023414f80d10dba1ff43638b6c84a3008c229871108a2113421980dd072e30ec15786850c9e1a1c32c82511216360c741808d053e455c0cc8d5f0992042c2568c1916a217d619982c084a309448ef802308a61c4421980e101ba30ec15780630d0a1a1c2fa9157033200c40858117044e165c94f807f0ede0a7c3ee8e191aa6348c37786b3895a496a2fac25123be008c22987110866036406e8c3b055e35dc14f86b300fe104420984150b2e35fc670860d00b617d2128c02308a61c44226843301ba30ec15786850d0e09446f7890b1b063a0c151808d151d094601184530e2210cc06e82af0d0a1a1c59f9157033200c41318251053e2d761518ddc84a30d5404783c51876018c03f80d10dc21fc43b6825107312cfe01184530e2210cc61d8d75054601fc590c59d1b150e5e61d82af00461a3434586850d0e0e5c6be8e47012644140cc8025022e228c01188951afa1a1434380930332045c695815f23a204d40318433089a114c2288e451c9a2c84721439798760abc011868d0d161a143438b3f072e23e66c288db812644140cc8025022e228e5ae80e4872f30ec59f80230d1a1a2c342868711460e5c9028d81012644140cc91ff022e2d721cbc2af18762cfc30a8597072e0a7c11f8023026a018c34586850d121a1c4c28eeb11f2024c0488d751b0610b421a83f5113a236c19b923291f31a1461d8b3f130a3bac03888a3055e184430a8597072e0a7c046802300c643b407287111a16041c06886dd0ffa1e1447c8def1d0e0f746e948f98c2e30ec011813507ea41dc23283dd1d5215546d848a3855e30ec59f86110c2e18542cb8397053e023401180630d0a0e4c21b83c5130a23e438880d111461b7437087fd0fe21e143b6929908ca362474184110126102a61dc02301e203a407a8da71a021afc6c24b3f8046114c3888451089a10cc06e8397053e023415780630d0a1a1c06886dd0dc21ff43f886c70dda2db459f8d8514ea455c0cc8d630216045c5b9c4ad24b634da5b6c02300c61a143438d8122ae06646ae81171a622d7e01e815f00ed2cfe01180630d0a1a1c4518d831d06455c0cc8d5f0216045c256925b1a652a3e8ab81991abe042c17f923e872f0abc011868d0d161a143438a8f072e477c7098d7716da024c8828199022e2cfc8ff8b5d8202041c0df4b3f804635dc8ab8d530d0a1a1c0498199022e348c0af803d026a018c226845308a2242c70c8a3516430fe4588c3c5095a01e454fc399138f443436348fd80461a143438d7d1c12024c47e4397951e0abc0118397130a185430880710726165c72a91a91c2635dc6ee8e1d011e10d404982a307ba371c3888dd2872f2a3c157802301ba11342298451138e28d4485871105460e5a547c0e901ea36da1cbc08f08660abc011806301a21b843f8876d1146361453a839722ae366c6b14a3580461a143438d8111fa38324e3c0230d0a1a1c6ba88fd1bb9242e01186850d0e360c70788fda2560662451c023026a0fd43594711839e074c6b491571b111ace04783c500c601fc06885970dba18343fe8617253501fe031808f22664a7a011c07f01e603d4717802300fe03d407891aa88bf37940bb86850cae193c2dd8e430b3e31220efce031ca639ea0adce531c05008e011807f01e603a407a815b0d0a195c32786871c5e391c74c8db706122d245ad8b5f1d2217542fb8e7f16b23bac2258da30b75061e88c876a82b701fc07a80e901e6)) (q (ReplayFast.packedGroup 6 0x8c3428d7b1b0636046ba80f3167e152c25e8d471b0e073c9544b3f8046459c6bb81f3011e35ec07980630e2236248a680d1255648e2451c07f03021b9c03f83931146455c35b818107fa1a1434380930332045c9268ce3056a094459ecdef1653357c69988f985fe057c88046b780461a143278659121a1c421fec0f101e60ff494e425186aa10f4047924d0d0a1a1c0498199022e042c8ab806301a21b7436f86e10ffa1ffc3f886c70d6e1bb438d825111f203ae6a88d1f01d6496a47cc6850d0e024c0cc81170216455c03181f3003200f468882ff21d1094634286870126066408b91571a46354c1288ddc914701fc0c080231b061b9c1aa843d0302008c6bd829901e635d467182b51aee07cc4518d870d0a151c2a6854b094a008c03183c907322d346c248a3804635d404782990e2236248dd8d8a80ff060401180630d0a1a1c06e80e30866114c2288c3b0e2201fc8ab81990062045c13189d1114639a46ae8d31011e00f40af91229147060434380e301ba1a1403f81990062098c4e8811722ae008c229871111f2165c45149d1a40e48dc70348a391463a547098e7f1c5e023492548f98d12236e31a860c88b330ec0318d231aa6384c01e925e886330ec6f98d631a6e09460af8a8680ff008c22987111876114421980e300c635ec6c18d851b12360414c808f00fe0f1406885970dba18343fe86170f0a11a42a78d868303008c09a80630d0a1a1c12881811afa22540bb80930332474401981171a56057c218808d054217547228eeb081e390c219844b1876391c72683c503a22742218c18111fa0aa4704418184a21a2c3428689030211648ef82ab11b6187404b840b081e10c48ff44598302008c342868708b223e404b8eeb081e3604019819891f3116412892290302008c09a80630d0a1a1c47c809322ae066446d810b022e0aa4594854b094a29d459e85d51bde357c69981f305fe057c0a786ef0fba1c74110859b1d0d2cf68ab8e0f1aa6073c51a4a7580c635bc70f8e03039e0bfc8798a7496530aa434286870126066408b810b22ae008c09a80630e2217f451a91a90f0e37bc6af8d3303e61a8c17f815f15ea052c12386ef14a21f74167871d167217bc1104a358d0a1a1c0498199022e042c8ab8023026a018c04784410baa37746918d5302be0bfc0a586ef0fba1b8c06880f101d2365c35f8cee8bfb008c38886850d0e024c0cc81170216455c0318e1f1d5629d404690d50dde1f7437185fd01a123e601186871b02187403880950552097c16c80e488b3094491481810046018c342868708b2152c25288f907de025c207803500660d3c8648d8d1aea4654222839f0ee21ebc38f8b290046018c5448d7691f3060434284590a9612941c982512452193c32c88f922ae131247cc39322ee008c0318d8d1aea360c30e859f06aa47741cf8d730ee207bc91144598c9e094432b83930b7648a40c0802300c61a14388845907de025c2078033069e0d648648d7f1b1a36248ca83bf088a1a8c1cd89330eda1fc43708c3b01a1116632782510cae0e4c2dd92290302008c09a865922ee116459f915711b613241548279011a28d42ea87d91d06357c35188f8946b1a1434380930332042c8ab80230e2235bc93e8e0305fe0b042fec0f101d22a3a22cc251072645dc01187112452060409a80630d0a1a1c07a8a350126455c0cc88db0216045c15482790bfa023406886e10fe21db4376845914ea12b48984a3581ea0e4c8bb80231b1a35d46c1859f00fd236e346868b0d0a1a1c46d461d804649520c0c023026a1a140c08a3523be2d4459e8e130baa18725a8c0e301c2094459f86850d0e03740cc8031044e195c32783930b612cfe0118d84946b008c0c08b110e22038c06e82510d0a1a1c9148a351b0a455c0cc80310216045c13191551876242a588c0e301ba008c09a86850d0e41c42258d851cfe06642ea803104c6384a51ac64f04a2195c1c985bb0302008c32c8e991b0a37cc748859f22ae1a8c6b184c911f312b461742798c9e195c1c985bb1c32250447c418181c6038406e825100461a1432b864f0d0e060451a87111622477c900827922ae06640188117044e2cfc77585b0967f165c8ef920100461c4407a8433026a018c22a83a3167e023406886dd0dca1ff43d786c70fbe2d442ea87871d0e1a8c30c860496a303d40318d6f1a8a3abc01e815f07ba01e259fc6890c5a387c70c8e1d0d4618641ee8bb09623008c0c08a350e2209449148b10946b038c07080dd004604d49178dc7089628d42ea8e68962303d421980e301ba018c342868704f2455c0cc80310216045c131890b07de3bac8d48ded1aba34c404682ff02be44ea485c433004604d4031890b011a034437087f10dda29d42ea8def1abe0cd46994a7580c635bc6a283351c05242e21980e301ba018c039890b1bba354c04782ff01a244fc894427981ea10cc07180dd004604d403186850d0e36046c68eeb2392360c8ee827904be023c6b98ce104ca034401f84152316029a451c3c501ea10cc07180dd00c601fc4858d5f1a66023401e815f13a106063278251114602a407086850d0e03740cc80310cae0e4c07185b1044d02a634380e301ba1a140cc803104c6045c0859157004604d4054844b030223fe0e78d6f1abe1b4e2ea8d528303480407a84330046) (q (ReplayFast.packedGroup 6 0x12941a783590822455c6bd8d811b1a398c1cc8d850ed2131c1df417b8d0a3bac04b83ef0046018c32786890d0e19640bd90d3030a36048d480f322ae06640468033081e1034219844b0822034473686310f0e132436e86210a6a1a8c3fe8c350f0a149c233417b8d0a3bac04b80630c9e1a1c32c819702f644140cc83fd0066042c08b840f081a10cc2258411099209e419a83e501a202340448d531c3233bc35f88ec87cb018c36e86e10ffa1fc43c286ed077e358c5b98e90877f0f141cbc62108c90cd60318e1f1ade351474c808d007a057c52642798336008c09a8e371aae17e46938e071c7e38bc3518b55007a057c04683c5048e456c53980b319e505ee01180630d0a35ec6a3912f1b1a03cc22280d10dba1b8437287fd0fe21ebc3c2876d0fbe05ec89b834f06b235fc1df8399094a12b42a58d88832f008c03191571af644bc6c680f3088a034436e86e10dca1ff43f887af0f0a1db43ef817b226e00cc1a783591afe0efc94a417b804636342228d7b01e61a242258d850c623624301853481d7113437340a98d0a01fc775802300c602a406080cd0e22112c2a591370d6e12941a7835922ae35fc6c08e6300822a7c03d40a983024934342807f1dd6025c1f780230d0e02a40c28d811bda03cc8ab8199022e23e2054c18100fe493407586851dd6025c32786870cb205ec8ab81990066103c054844b1ac637cc74c8e9109920bfc35184ad161505ee92680eb07de008c0318d8d1af635d48ca844501e648cc0bd913706b235fc1df8dd30d86003c10e417b8046363422283ef232a35d43428eeb0c9e195c2dd844b02f636141cb88fa81d71a14775802300c61134947913700660d648648d7f1af636046ba8d7700820efc079807b0d8e1ff438b8b21151101fe011813500fe065c8ef861d22ae23fc03f819723be187434286870126066408b818107fa455c90080eb00c609e46af8d331c1e00f40af808d13b203442198e5b1cfd09e603f819723be187434286870126066408b818107fa455c9008063011e09e41f280d084f3008c09a91df04a2018c36e87fd0d8e09e42ea8b5f1a4509e636e87fd0d8e018c5af8d44832f03ac03f81810d161a1434486872452065c04991570332045c13c81cf038a355c6b78d5f1a961afc3188d63085a337c6b38621082a2d844cb4279830201fc0759229032e1a1434380930332045c1fe9157167a01fc914818101d6065c13c833507cb110488843358dd2023c34286870126066408b810b07fa455c03180d10dc21fc43768335011e217219ac0631aae349c19a8de084f31a1434380930332045c0859157146a29d20cbc0231b1a18746bd8d831b0235d40478441032e073c38891691a8d065e0798095004604d4031868701a21b7437087fd0fe21b1c38d81971a8e0bfc105821b0bde07b43ba419781e6008c0cb81151a262a1c0b68d86832f01c40aa40eb80fe0604011813501d6477c30e915707fa23fc30e86850d0e024c0cc811722ae48041c9917700c6065c13c8e0f1abe34cc046803d02be034436e87fd0d8e2f4403c42798d0a455c1c9864f0cb224349008063011e034436e87fd0e121b1c011813522ae094434286870126066408b910503362c4422c83e50baa345c0ed8a8e832f187434286870126066408b810b22ae0e4c8bb8023026a018c0cb808f01a21b843f886ed04a209e42ea927d24b6351213cc0631a461acc70c42518da635ba0cbc0631c1e357c6998e83011a057c256906e81d70e4c03f8181004648a40cb915701d61c4435b80a9162103ae0c0807f2452065c34286870126066408b810b0062193c8ab83fd07261964218890d00fe48a40c081970126455c1fe86850d0e0664018810b022e10c41c9917700c617f406886e10fe21bb4075807f030248a40cb91570bfa1a1434380930332042c1fe839322ee094413c86e910bb099448245fd8cb2193c1c984c90cae16ec0478e891abe3a0c3ec84ad11dd09e671591f91aae17e404782c084a3065c049915707fa1a1434381990062042c08b8431072645dc031825104f217f40468d9088631a1c07182631215065e1c9864f0cae16ec8bb80230d1236346bd8d831aea167c0cb86311b0a2d1c31083371919065e2cf808f004635ec07992431b1505ee04a802300c61a1c071826303da43bc10e87110d860f14588407f830201fc37388a300fe06043428687167e024c8ab91050332066c08b885d056a05ec06281cf03a607146ab8d111aa6352c01e86bf1ace337c8ce8b6104d20f6c8ad417b830201fc4518b3f0126455c1fe86850d0e066408b885d056a042c9268063032e152c252817b1bba354468f8def011a057c0a686eb0dde1ff43ee86c70dc610c4068417b80fe0604344817b00fe1a140cb854b094a06044518b3f0126455c1fe86870332045c42e82b502164934031859716a22a2404681f30e3e4aac3d786cf0de210c46af82ff02a510c621a8430832f060403f88a3167e024c8ab83fd0d0a1a1c0cc811710ba0ad49268063165237740cb8d511a3e37ec046815f2372448a594c18100fe228c59f809322ae0ff434286870332009408b885d056a00cc9268b5111f22db45b28b2896db193c32c922496cb07cc04680630b2e4aac544843f0e3e35a469e87af05fe057c8a548f99aba23e46984b519a4623e46a94b3fa49a) (ReplayFast.packedGroup 6 0x72c0458e0719de384c70b80ed086a03448ba86e11c1a1fc416ac355078247c2128c067249a072c12882d5061207cc1fe8e91086a0fe21fec251009e0244081806b0d1a1a2c32786890cb213c411c8085051202e421383e1097e15843b943f98206022c71b80fb01a21b7c3ff86f90e4a0934132918321ae066c69e8335821e060a16ac04f0122040c035924d0396022c34686891c0e386470980fb087e034436e82390ffa02141448785076e02e470e84110c4e1192128c68d0d161a143448687051a10b416a830904a20cd47178e9104d213c452b42518d1a1a2414686850d0e33cc68384f104a2295a19ac6850d0e105452a8b4504d213c471b42d58d1a1a2414686851c0e33bc70c8e1309e210545308251847243f20efc07f032f1a341a640eba49a072c04580231962332465a8cb900ce03ec21a830903e6034436f87ff0df21c94126826504d2099c64d8cad0122016407590d701fe327c05a810f0336060a075c3090d161a1407584531269056e01186851962328c66b906b199e0bfc16a40eb8d16159401186850d0e41ac6678cc9195215545ab409b8d5a316203fc07f0d0e0254154853880ff195c3278687013601fc92a81cb03921aec7228de51c1205dc6ac91690baa16ec721845f0b3e05fc5b5407f81d635f40e7871100fe351a075c1cb03921aec6ac807fa2d201fa04dd12f004603ac0ad9255032e077c1f981810d0a1a1c184809b1bde357c744806703e6044417f8af515de1a8c2fb8e830442113c2a5871f094a1ebc3788152813706041c98309066a041404d83fd05fe491c6b7409b86121a14343888b111a2ba457783f709e209442ea83f90222380c755922f03e6152c25282bd02a61bbc37687dd0fe21af439486fb003209340c18039013609940cd80b51a19077e01181df07e708ec65d41df8c9e056c32b85bb032e495407586870612077c6f78d5f1d121f6417f8aec83bf065c0ad925501d60604897834b0612077c1f983fda48e380a1f9d16103e60bfc6ae8d4b1ac635bc128859f01f248820efc64f0cae16ec3438aef15da17540ef433580461a1c6588ca32382335a0cbc15b24aa03ac0c080230d0a32d47048ddd1aa6387c033811105fe065c1c98335089e152c25281530dde1f7438e82371b7607bc10d43358d0a386493482d58d462c5a0cbce1f0cae193c70685bb12821a7c597415b81d6008c3458689055e056c09a8d7d1b0632946ba8d471b0a01ac08282ff05aa11440728091032e17d216acd751a8e0bfc327865900fe36042648d89095a1a84585415b81d61a2c342815b066a01c41c9845105aa151c1d8c34b0ad10b56157868b0d0a1a2416a810501ca024421683b11c8a49ac72388c519ed0ec634286870612223445288af113a49cc1fa82ff1bdd0cd603f823b05ab008c34286871962328c65d906b08c1056e15780230d161a143448cb51c12383c6ee8d5300d6041417f815b08a2039404888971122065e21683f5111d056e6a986850c9e196403f8e0d0992386425684f1160503ae1a5819701d6495419a815b22d20e4c16a8e4524d605dc2ea8e4d1b3a1a2c34285651c8e155461e42d5a2d20e4c92a830905aa491c205878685ab45a41c992711d561a2c1f9415b86960f94082868b0d0a056c7228e43076213c449a8e4c82b7193c32b85bb020a01b4343830902b637bc7348e890b3e2d1c45582d482b71a2c342893506121a1c0ad85d516ee1a8c6d0415b8c9e195c2dd8e7b1d5613c40ad43f38aca0fcc74c43358696065c07583fd22d20cd47228e8906121a7c72f43358c9e03ac32b912f032e0f941fe91690b764584292843301b20604343840f1bca390c19a817706aa167c06885d50dc2117c5b587f102fa1db4517839b076e45f2207c1470612103c365919c881f0c248b09247086603640368e031b6607cc07c80d10dbe1ffc37c8725049a09948688183021605521fec45507260ff47228e831d120c24205c6a325490ff6345856507fa39349238eaa87fb1a14278876107e636740bb85550baa30f21f9c6850d0e0c245a48b570aaa36ca0adc6850d0e0c245a4815b16b10f9601186850cae193c3438cb11976331466b83090baa2d6c83591690b760fcc66043bf8b6e18320acc06d02b10cd672380f91b3909e60118ca901f233220ccc2d101c9065e011823b196906060c0829f053a37920c0cb5d1c1105ee126801303e606246f784f11bf503ae15782e523261832054c0e3067901fe22989848047008c8e68687067a008e01180630d0a1a1c0c0807f1afa388c44a809322ae06641fe80310066042c08b80a91c8a3bac207840d1c86038c219844d0896104447e826324ce05dc726808d03a20f9406840a9804601fc44a8d7d0d0a1a1c0498199022e34ac0af818107fa474409a808f015237948ef8e0913a217540bb80eb02f60744726818588a61b9a0bdc063224503ae219843d240a390a054c08f004601fc44a8d7d0d0a1a1c0498199022e34ac0af9105033606041fe91d1150e1b243ff86d50152070c6ce8e470d7e33dc20a80a48153060403f8e23004622546be86850d0e024c0cc81171a56057c1fe8a870d8e1ff437586dd052e023c085806301a20534219843f094a152c726407f8302008c031868500fe025c77580a900de477c4e880eb02f6030406687110896152c89b840b0d6e)))) (q (q (ReplayFast.packedGroup 6 0x45e48718433087e0fdc2a38dfb05fe292a024c1810d121a341488185011e1a146f08d2719e636fc70391f9009209ac0f7821b14961c7c1fa87af0db202aa021c1851aa2355c6b68d4f19be344487e81ef01da010c05186d70daa1fc43ff87150e361cdc106821d0b7a0b12068c023197632e4126829901a109360479105035a066c35f9157004632e465191151936327c14c8065039e010c12680a30daa1ffc36f840f19910936011826504d21ba465a40d1a2ae008c65c911d194632a40e791b3193e04340ae802322ae328c032808f0d0a44140cd81db0e161c343f887dd0dda1b8c0a680d1094a10cc21f854b199d05de117817683bf00cc1c741778696008c1f9807f047605da0c2c06500ce35420bbc175026a455c04980230d0e32c46628ca919460a8c0e282ff02ee335c2ea8cb50552475c1314177811e019c0118687055e332413c843501a21b843f8871b02ee08840f681f304c632d20bbc2af0046165c30a845119a61674660407f804601fc0bb8233194905de03f802302ee08cc65d417780fe08cc0ef830902ee01fc8ef824d030a08ac0118cb90d1a1a143448687195a0a241fe418580460614835424d804632e4662868919ae18c412641df80fe477c0118233196905de117807e82ab00d41c740eb874a131203fc68900fe03ac6be8d831af6493404781df02aa361421a80fb02ee363431886211b1a35d40338023194a195c32782391ae616cc6c581ef0b3632348778337168d05de6ba8d7d249a1a1422985471b0e152c252854d1af6361407d8435004632940818067011e35f40f382391ae607bc0bb81cf1a8e45a41f28d8082ef008c65290e307fe09948c18ce082ab03ac6c1808f00fe35f46ba924d1b0a35f43888d7b00ce362419a86dd0ffa1cd407d82c90c4e362a075c07f0d12022c0758e451bca388c0aa817723b20944723863101f60b540bb8de50cae193c0e48d5922d216ec72184050b3e05fc5a342d5804632ec11c8dc103de0a5c033880121dd094612881559bca388c0118cbb02aa391c72482d50472370216ac68508a6152c25285470a9a03ec21a829700ce022c0f782d5039235648b48e4307cb0d541e08b4d07310b560f780fb086a0a5c033840f21de1b742cb87fd0c16185439a8617056a48f416241559bca022c35d8e4d087e388c0118cbb047237040f7829700ce1a2472380fb21de165c0aa82b511b5055671180fb1b8238241338155058d094672684f102ee388c32b864f0d1218bc2d98e510c3615120adc2b50c2905563138e5081d7022c03f81cb249a03ac0aa8def1c563a2473f8067087603ec31080d10dba1ff439a82c91c550556075807f03be05543448631249a072c04586570c9e056c220825107ca16cc8a983f9234237cc164873d0f5e1b9416a840e87f3195c32382390d12163c1fc8c971902323459c85bf234a0bfc8b48d6c87f31a1c1fc833323ee2d1a1fccb2b0bee2cc21f2c023196244b46648067077f034431090e084a31a2431886570c9e378471785b31c76166c30c869f191909360118687196a332418485d51159056e342802319ae38fc7018e99020608e421a80fb1bb60f941df8d0d04ca099c8c18e1f03ce09342a3415581d601fc32b864f0d1205546f78e2b1d123a0c351862f0b663a1c30d859b1919055603f80eb0cae193c344815b02aa09446fd862f0b660fe2128c15504a2195c32786890c5e16cc1fc8ea90c36166c8d18b4687ff09b407690e287f31a1427886a30a8a31542f78c4e82ab094492681cb0116008c32386850cae193c3448cd71c063aac11c806709e218bc2d9858f1d5e0fe417f81551add0fe65878b130b7a2c320aac02319ae01ac04a868702aa00c4130826521c90f966ed80ed04da0efa128ce3f1c6e13c43518e3f1bc21a1432b864f22be0ffa0adc07f03be008c0ad83f91961056e03f80eb03be0f94128815a87cb077c075807f081609441f2440b8046094465a43fd84ce295a1dfd0f91c050b56032916122d23542126c067012a1a1c071907104be099486e417b80ce0872075c07f0d1a1a2434380eb012a0ad412f8263004e07dc14881df01fe039422886570c9e1a2431a83be81d701fc92681cb0116008c346868901d633146f78e0f00ce07cc1848197049a05ec22982d482f70c246f780671c5649340e5808b1d0605ec3ff86df1cfe0cd607d843901a105ee0118cc50206022c37c872502f609948c190d703360cd4699424d9c1e38ac0118cc50d1a1a2c3448687051a33f413480ed049a1c943ff86df01a239fc216843714aa39a422b841914a60f8472b42bd8dc60342075c07f0d1a1a2407582bd1bba0c240ef83f908a60ff416ac2d508150ff66f08ddd1be61a3434586890d0e0a342168ceb082a09a452a43f99bba0c241fe8dfa857b01fc07581df04a2114c15e83f90815103e21a892c8817013c048810300d61a2c32b864f0d1202e4213808507c218d42db860a87f31a3434482d584720a2215ec4530d0a152c25285470a9a1494033924d0d1a1a2c3448687051a10b41fc8309057a38bc680826914b2295c1fa8a54857b019c0e5808b086a102c6798d0301f6034415e86e119be1fc416a919a881710d4184810300ce01ac0e5808b0d0e03bc20a80d114aa1b74134826b0ffa36fc3c2805308c60edc04243f988a61a142a584a5249a) (q (ReplayFast.packedGroup 6 0x1a9c5d84b49890624125a3c56f0b0d2d1620a84131e011fde3fb8398967f3c240b38ef0967b03fc7834801886e0f14400839c8e37175438d4b31807610540524b29a2a20a548cc4b2180ba050258bc5ad044d028e8a480a29627025415980e4962304340888ef2961f01948374195852a0b0c0ca9054849f0a540f88267049d2c36222859907352c0e08e815694a711245294aef862a141a576c28515d3040405c4a9f8a4602cc0df4a8f8a3215a2544c56d0b0917f62fe87b2950f14742b14a758a321a6a530c5190809296624184a0828b045c0c8413f828a007409f4a5788fa42f252ac47d0809294e1ae83ae949b160c36e87ce8723177c31a4389871200841c84a4b8d820bda51ac1d50ac524be29d8560917322e44974a2f8c86107a4ecc51308fa12724e8c7910f6a160c31e8490932f11f41ff498585ca18ba205c38108f6102a4a0c381081d1efe08387be926b11ec24e49338c061caa496c2010e7524362f885da9217145c482c18d094123fe1c090968aeb15dc2ba803685c311f423042cf859e0b8247ec3230d3507960f280e491f71a3447cc133035123be35f827291db0b7c31848db85de0c3a462c08f011a22ba45cc6a7126522be2b785dc915b11c427c48ab85660c5419e48a380ce1dc48b690f122e6003c0bd489d811e110436a48958a2a126a445c05b016d21761aa83cb100b0e6c400c9c700f5150e22784b507fa14040f285428fff010407983d700f51ff628e81be8fef271c03c47f19ef6167c7b847ef809e02da3f6c11d23611fae2a0848308c10ff628083fc8fd3071413c47e58906144429d8460835b045c0d681908fc7064486c812508c11c6e13381f10e351f8601f807a8fbf168c2d486628fbb148434d47d9897a055a3ebc37b084d1f4628d84268f9705e40bd47c9828214840dd47c788f610123e2c6e30f4e13ca3dfd07d0ac11ee635889468f6f00ec1e8841900f21ec68a480a48f5f1b442ca84688f5b00ac8d847ab80da03923d0c56d0b0d060e18481cb03051e7e23d90bc8f2f190c20d478d82f6005c1cd461388a6184a3c3c2970b36186c3004781857641ea3bfc44f07591de6177830a8eeb106405247738b3a3de23b6c58b0d351da601a838a8ecb0a5c2cd861b211e05ea3b1c6d525351d8601882168c270aec309475d8c4e0b223a8d13505911d2e1ab81768e7b0c1c19e4733894a1cbe2cb817683f307e410b47299bae01ea393c50b0e811c9615d828b88a20392143c28b0d2e0a1a38fc11b21791c6e14a91b5049d1c5e1be85e520d2117a38ac35707191c4e367913505851c46393807a8e1b1d343a0470b852e03b4022826d0e15094603182508e1702248a3470980ce43ba105c06704151c1e047924a8d8701a436147058386449237fc43923f51be614c82c88def023c45c46ef887e366a376c68721251bae0e192588dd3070c90646e7886e4a82372c3db210d01ee031807a80ef018c03b407d80c601f203cc06300f1060e04581828437019c10d40a78112029a127c08d049d06260458188873701a41cd40a38112028a1ccc06907310e7e034839e873b01a41ce422180ce088210fc067043d054e0328152829b01940a6414f80ca053a0a8c06502a1052e032814a87f7023c1fd40a581120292129c08d04a5100604784008dc71fdc3f446e18fee1e7a36fc7f70ea11b763fb87b68db31fc43e246d78fe21c5236ac7fd24751b4e3fe87d68d971d943ae46c18eca1d2a35fc7650e651af63b287068d771ec43d546b78f621e5a359c7b10f011a363d887048c8f1f8c3e846438fc61dfa30ec7e30f71142e402850a8c0720143e545fd900a1efa2fcc7630fc117d63b187c88b2b1d8c3c645938f5e1f7a2c8c7af0f8d163e3ee87ac8b1b1f743d045458fba1c3229cc7ff0e2514d63f786428a1f1fb4321450d8fd6190a285c7e50c850066360801884f303c403182788a13025484c4507812a426a13ec09504f9101e04b8406817b024405e40b9812202e2263c6650b1d128e037905e8813025c204440d812e1032113c06f044d098e04a826284b7025412d425d812a097212fc09504bd098604a826086331a1c18c449d8cce1272250c6850a11127e342850a89371a1428644618d0a141a1d7c071075d02160358084816f024405b40b5812202d205dc0910175055e036815688bf19942c644598cca165222bc6650b2110c63328592881f199c251440b8cce127a202c66709350ffe33384a0863f1a1c18f431b8d0e0c6a18bc687062d0ff6049905c8327024c0c94191812606421fcc6850a1d0ece03883b2875b01c41d643f786ba42021f9c06f20b1008e0118cd687cb008c66643b58046330219bc02319710cd60118ca485ab008c6694279a3b601da128c55b07b639da126c747043b1f8c39741b78d36179410b41b5836e1a640da4197832e067c0ce8f04832f3cdc0d08fa6832b450c3924185864e0a220c0c6b103c105de03883b481a3151c2a484830a1902ae37f871e80ff1d8c3bc40498ffa1bda021c17700fe455c0118043198a39147158d5f046608e492680651bde372417f81ef04361c7c3d786d900921afc8828cfd03360224076826d008a028a024c177032d010e0ba813522ae024c3468689011e03441198239030a065c35f91050522066c0d686e90302010c02490fd03ce06540478685039e) (ReplayFast.packedGroup 6 0x6dc095817d1f02052442986af1016216243ec097012611b4238849b10a921d62f08cd690d311c442986af1875219e0f58c18850f0b5c41883270122025414682870d2a17a42f382070d5a2264490893911a219bc178856f10fa09043a387410c3a142c2c3846d06c60dac20288e6909318743a3483782ba0fc442488b310630c9c048809505be313a40ec2ed02560be240ac2ed05f106de015801b027905761f887ad02ba06dc44641eb865202440498cb481d719f407541b78cde025c015801b012a205443482ed036e04f4418812b05f21d043a4879b0d6e1abc45381eb113e20bc452880b114213640a4847509623e147c484f119e5202e28c893483d7025c27184930d3211c445087e5114906de19487c903ce2db20aec3f1199e1eb404880950126057419487c906960d0c0f381eb174a202c19487c906960d0c0f381eb01b6025c0488087012a00b40db8837103a219c1368f1505fe3d22433cfd705fe409240ec2270466207241bc091012a40bc1368f4e903b165c0e5832f066620dc7aa8f151e9a3d7475b80650e0e03cc7a985ad1ebe186c40e48378b2e09b40228fd71da640dc819806501d2217481885ad2072227440e86c70b9e01ea40ec4410c0a164c49f41b786521f241a5834303ce07ac06d80970122025401681b7201633247e98f39201e40240e5832f044e08cc03280ed202e165c7658707201a16b480c861b102722748cb41b78d5e099400d802d042e199411583290f92079c1a180910056024c40981b7037a231c0a0882f1125204e29185171126231a0f5c247185d057613283f1199e1eb406980910056006c0168093027a05741a58343069207ac41f8813048e207441b8cf319c2204465286670a3208ac0db8cef0142233241bc02b003604f4048817d061220dc77f82691f75207612388969027034c0f5834906860d2c015801b027a09940488095005a024c40e8867102604ac6908f931df63ecc0be80a104da22444478fab0a2206da40ec02b003604f404880950126202c0be8ceb106e3bec136881c906f2044417881f025621d240ec81d1f6a3eac17f822b1f61202e7928fcf1fe63fd417f826d1fe208ac7f6415d8f5a33dc0ae8247106d0576405802b003604f404a815d1f3e3e140b28fb882bb202c04a815d1fa20584801415d82ba05ac7ed4cf78056006c09e87ad0122024c61e824719fa33cc67b8f111e3e05744114cfd8056006c09e8c3d01b60244184833d16d533de134826b03463f9c11a8fe299e702440498ef304d209ac7ca82351f1d33be7888f2305fe3ca2675c091012a3d340d08fb299cf09ac1338f6099c70cb41a64ce18122024c13582671e4d337e79d82692035335e04b80910859334e2b78584987b025461e8cd3033e06847cf4cd3987a024404a8efb033a3cc2667c0db012e0cf40214cb58a3a079c0dd4893812e025444988f7196a244a666c3f50bad33268058fd305fe401a662c56f048e1762651c3f509e521c626f90ba906b0bc4662482f812e024c2898c9e903b328c66083431f0d20464178835102204cc40e4835825a04ac438482f901620bc0978834998b19ec0a48ca3060533067c08ef1033e3e0a651cf8506123e025e8c67b21711a6623784cf09250fc645b83f10d3220f40be890917a214446284bd1916e0fc434c883d02fa242444d809701262f4424f849b11ea1494236847d11d6209c3dcc67b0292133c09684b12156124a34cc89b05e2024404a809306521a640dd834b03ce328c48d8863051a178c3dc46998a3a246c660869910c533061788ca2996b091c1fa903b1fb20bfc8134ca38652025c048802b0036024c41388830f920d0c0f38043123632d40de812902820be433387470d36191c65186b1128e177c2f0892711ae24f465dc56f048e32e61fa85dc996b148428b88eb121232c623884df195b04bc654c49319370be4624c6c10f311f26048802b0036024c3e443f1812200ac00d809307e220f41948c491936218c654834b0f931f240da4ca9812202540498ca5127a091c792826d1fe53296048809501263c847f682691fdd3126441889b040e31246b84ca39212327e23e849a99370ca4048809501260a1c147834b0d2a06ea1f8c3f11936066c048802b003602540498827027a220c0958ef31f1e09ac7c94c9b83360244015801b012a024c11a8827027a220c0958ef31f2a09a47c943f191360bc44318c9f065e0cc41f8480788ea41821f8c8630122025464d882710c60c9c0cd8807012e0244043802b003602540498235051a04f444185e9025624f446b8ef31f323e5404e83f121c5327e0488095061a1d5c3a282d7050e081c120888299370b5c1434c5192361aac4a84c4f8bc60a32625c6470eb11a6634c87b898930ccc4a84c3d812202540498f251fca068c7c9485d887a217234cc6990d2a024404a82df051930ee04b88550fca2162617c6af12253066357885896d72dac7d181a11e6520fe353883e982b14a427a4bd1812e024c241849a974b1abc4494b9d8cde0bc417c8b738e1a0c0a459c6ad11652db635788a696d706740cf8efe96cb016c05c4b61811a0a5449f4b5f82222c3a5aec40921b6145452c4b5b811e10fc36a4b598546074c8b945378a9e14da5abc3150321096e154827703ee096a5aac5cd0b922e925a8c5c30b8e16fc5ce4b4d8d5a))) (q (ReplayFast.packedGroup 6 0x36412e80350811014e4358841109a1a54045808f011202342928053126e216c2ef891d041209cc39587310f461acc27b841f12020d8c1b58a5511c5014e420886b11de014c42685251152023c04680891eaa02fc062827901fe03f481e90011dae40fc0b7825084f3023404780891eaa022c7fd884d0822000c06280bb0172066c0d781b1009e40047db8ed702d209e2029c8ef108221ac464884d0a4a22a4284805301ae097412f81f705ce16d634b808b011e02242da8f2d062a1f2e1a68103047916d607e823c80a72104426886b0a4a22a428488ef1192177c00780c7011e02245438d2b0b6a3d8c6b381f7042e09747bc805300c20ad475c8f6d1ef61ffc2cd87ca8b6b022404785091a5618ac1548f791ef609742cd8027040622e46ca844f0b69359e043823d00d618cc6b1c45315db0ad40724a878a12213420880b9003e013c02c893384ba0aa411e48ef908221ac42685251152104434b80bf0006031c0458089011a112c2048cf9006a00841ac836106ba140c4778f251fee3fe405c8aed01fa3ff47f98ec7077223c6946807a91df022c044850904c2097406b82b3056a02e418c8f2f1e563c8c32a88d98b3e16ec45c48cf811e0224046821d0c86191c139841f0bba081c1b1856b08ad2326464894491971aac4a448c98d4e2522454c6950116023c04485e70bc6247c46287d30d661aec20f84f706c60dac4818a5511c9216e49b85e310b5213e1b5884e910f023c47890571201211e044808d1152211c43dc20904e521de0f38a8690e706346a2486b8d5a1aa44a7484d909a177c2f28877119d213642688c90bc2247c354892a909b0224046886b10e621342f0893710be21e6462820911de1f52426c873011202344268209119609cc49988c490e7178c2f488ce90d721cc43548778d5a2352439c089011a0824139872d0e8a21cc31fc63f05ed21ce0468089041209cc3958603118a1cb436e85850b9224ea437c12f0d3121ae35488650bd22362420c841110e21ea2edc08f011a187c2ed484190f2177c43b88c50fa61acc04780890bc221ac20f85e3108202343ea86bf10de1604139486f8bbe21dc43c88c50f9e1b742b785e110d6160c3e986bb0d2a022c047836306d621bc4398404910f1aa4443487388da11f427c88729abf197c2db4d5d81e61b0a6acc44d056a183a361c8050d8522660f988989aaf0dac5a3495592ae255427089609aa7146424e4d0d8b9617142e78c7699ef33dc77046e599ee3bb43728eee99ef343467b4d5198060dac5e94b9b8b7a172c2e48ba696a32e7c5a88b9a99fb00ec67e4d4f896a4312280c1250a01352e03580fd0f01351e1ed855b08d1054688181508fdf03f43f74d4588fa128269ec33d06424232284c1fd0a1133f607480a300ed0dbe02683cf0b020dba306c51d065633f2305c60b01c6183269bc62723c902d602d80b49a67133c26984d917e523362cf88cc9a6311c424843118a06064a13ec31104f934ae044808f1e95349e11a84c69a470d2434d4d218a4224d268fc59d052e03dc451839f0022005c49046e985fe1ba2362c26d014d119e36284669a37058c7d24d178f321b0417e4d0781e60a5c36a8b0f0d8e001403b4337a35e0cda681cd031a1a341a689c1f30e11344610482fd10921622686c3c907960f148294d079a0e340a685c29d2331341e0388cf69a0701c40358ee11dce01c40358ee11dde01c40358ee107823bb2680c5390e6d33f62f1869a99ef33dc1ed83dd209d33de82583df209933ce4ec854a99df15cc2634ceb8cba19442624ce185464a9a2dcc5b90ca216d266bc51f12693326008839e833b06747f481a11e6906760d1819d1e5532d60f789208db71b6c1fd4cad81c200a46274b5f83922d7a652c2090b11313e2f08408900b005c003880494070c945014c498bbe117a61dc56d0b0530be2f3869a983304bc24b4ba58e4e0bda5b6c84315112ade90c82c4953f11ec2624a4d8442440c0a94a4b86562a7a501c517031a06e2416c32106992026416880893bf312439d49778ae616da49cc6cd0ede0f141cc800900f1248614b87088d871b0c0bd48e786460c621ddc35107760e62468c1ef119b0a940bd48b38a421012394c7290f11229e02780fd0109229622883ae9143036406b8614880f0d6420345018a02431a44fc32520cd2276278818882230724088815291330a74110489780be0fac1c544b9824212e40ab4893839e054a3f5c51508061faa448c6470bad21b6301874090670fbc2eb457f8e821b0428587fb0afe1a0a40dc81b1066256c0978a02906704ac099899e903725dc4ef812d156d2026404881b0266203a416c86d105a04bc419486d825a04ac436488f80da055c01580e4911b1a1c190869a90fb15bc2c1463b8c7218ec65448758ae6117a434c6b30f75219e2b78a4d0bad21662f785710bad21561ba8385006d077e00e81de90a7016c05e48518ade21162c2884394961ef241bc7cb00f51e6e3c7879b096120d609686989057146c43a450f8a1e1adc248480d8d6e143a1f8c5df0d350a1e291842c82bb1eb41f8815d106e0a1c4228853101a1484415480d90862034178802b0036025404988510282138c09782f90e821d243a686b7106a21a4249485390862034178885310a221f42718cac90a7219c415c82f10aa210c40680931056) (q (ReplayFast.packedGroup 6 0x502070c12905f100a601480e099c70b5c1484485890a00da070c0e121b5337e1b0835908bd233e15488ce999f080c0fb84c6980f098c01a90da97ff0df443a4b59823a064a218c20708612d563fa87430f220be432084929693084c22c4b17980e17cc5ff4a878be217dc6004963826604bc4b14939806e0bd424386628dcb33dc372493788e222b4859849092672794096897c8ec703ec3b1491f8c8a1a6a48ec2df0c69245622686308403236c1008240922317bc602490f8dc61f3c2ee47538ea61aa43538c908ea71d4c64a49058dc61f3a481c6a70d5a2b92480cae70d522b8a472c2df0ddd238e45d86a90d5a2b9a470cc650d4e318a46fcd17092d236655f86a71579233e15a862e919707f4158826291931a9c51f48bb95ca1a9c57148b189a2266a454ca0d0d4e282a44ecbf30d4e2fd2439c6a7144921ae3538acc909b21342a7855b1b5521960ea8ce290bf1a9c4bf485b856a184242bc6690cde2a8a426cda90aaa3a6a420c4dd09be25f241cc0f51a8d200607a89388fe3339c66f47cb81f64a423dcc06716b114de21c85368f6f03d440046c58122352a022c0450d891dd60e6889c8ee716fc5aa472b81de1dd237fc2ad1bfd1bde23787b88ddf178431a455d81de1eda2abc0f90dfd141607b86f8850310f437b427d80d21bba13dc51310e5094615c8b16834f145c5a440c7856609f2062c687199d02fe2f185e1010e02fc06c80bb0172221c010840c817f178c2f0808719f2102444380210179021e12887310171014e4358841109a1044045808f01120234029872b018a069c7bb8f551e5a021c05f885f0bd6233c3ac88ef11620c547b586a1129102fe044808d011e3d5442680bf0192031c13285e704f6247c7b188c5058a1f4c39f86b30b2a107c20e836708d2153c7ba4087818a022c044808f034e3cb40468f5500a63ddc42085e30bbe1424695808701c6097412f81f7062a3cf47b58281011e022430384511ef222e42ce8f7085033dec351892b04122192043c0c5034e021c04480c5011a023c0d38f550bc614240458f2d0d2e035c12e825f03ee0c5417387ca810f02240478f7305023dc40388089011a023c7aa80871b2a18ca140c089011a023c7aa85e30a120e4c695808f01120a0475c806b010e1fc42dc88b8810f0224047808d1eaa021c5764281817e0324063808f01120f143b986c2834f0314420886b00a61cac42684110d2a022c047885b0502217c2f588cf0e061d643d488ef1162069c41c8505110e240c20688ad06b20d7c20288e4834f022c04481a703aa159448a85570aba3df2425ccf9081211f41dcc35907fd0a06420886b00a6216c062884d0822022404685df050203641288409006a00841ac835d042e3d447a98f391eae0ee4425808307cd0a06420886b00a6216c062884d08221a54044808d0502141442b844d08923d4c044808d1ebe3d5c45480bf0022000c044808d078a01ec363910d161a3d7242bc0c5011a022434a8841109a1044029886b10b60a042828f5b195a177c0438409006a00841ac80e5042e3d4479c82d3011202347ae86330b020aec49586a11e9d141604580890a121414071844d0892097412f8035040610340c684a11e463cbc795865311b1141667c8409006a0d7c482826085030a0442080c500a602240468f5b109a10447ab85050042215c2044505818a02240468f57108221ac029885b1eb62134208850510af11342248f5310ae22a675b823b0c65215e05f8003078a215c03d4505811202340458f250bbe1a5467c84090a0a00d40198359042e3d4479c8f5d027a160477d83ff1035212e45d82091095215e00880c901120234363910d0732129c7ac4731803e008435fc25d01c61022140c84110d6014c42d8281109a104412e8035081216d6226828585ca18ca140c2b5055218ca0d7c59f0d850316420886b00a61a5435f80c501fe15940d788cb122906be062869501fe1594080872b0502023c044808d0bbe06bc820903d2002155442b8879121d06be06b850904ba097c0fb85b4818b1cac140884d082202e402b804f0176066c05f8003018a022c047808d050a41047fd8ed71f6e06bc800816900ee1b342a2855703b90a1620880b900b2013c00f850912650a0642680bf0192031c0478089011a09942f385e3050a0a0448f9041206623143e982c50d661cfc20f841d0b2a0d9c234854f207d1afe420886b00a61cac42684110d2a022c04688c901b203fc07e8cf90812159401a802106b20d7c1ae84a10e62094405e888703620ffc4548841109a104405e85df042e1afa398c84d0bc61cc2464c72b109a104434a808b011a216c5b280bb0172007c010804f00b22324206840901c6112412e88870d7e22a642f85eb1162233c1778759061d221e34b8695109f0634423c4a10cc2423235fc84d0d2a022c04685df0d7e211c7f69015202206bc2b28fff0aaa243c1b588de908f0f9c42388bb06ca2382423c209109d1afe045808f0112023420f8ff70ef61e0c0c68c850d7e23bc423485b8e5621342f182790e63245404780890bc6179c48f88c50fa61acc20e855311511cae4268695011e0224046893710b6177c48e820904e61cac39887a30d66107c1b1836b11c609e4488840508f611f444348ef8116023446d48c98042015c4cb840c84f31a542b0425181ae) (ReplayFast.packedGroup 6 0x1b046c6812f12c61a9c4b04c9b9936125a656c41b195a1a9c6c4c5df0d2a15846d04cad8836177c641841b0d2a177c357856118c927ee20d85e30bc2021c656827913f532b64238869083636246564dad88de142a6c4c6a70bc21a542b08da2995b04cc2f085df195a178c34a8bcf041236245ef4d9d8266365c5a34d898ade025c3578bc71b1216142df8bd50aca0a140f4844d0c1203926c4c7bd0d8236b2434c41b0bc61784043886913b7277435389da9b0336243dd4869883621a435385e3110f1a544434869883621a44234a6394ca1a9c5314d7f8bda0a12443c56108e521a62f085df0bc6360454c48478836178c2f08087122a0fbc20d86950d2e02fc2ef888710d235fc1b5856f0142107c3be877b0f061b7430186bd1aae22bc2eb8267047e211c0ba81a9025a25fc521c69d05ca3d9a443c41b0bc609e452140878d2a021c4434d7f8bc2341655986a71561221617386348837221420d851518db158444e4b1990920bf256fd1e30c6924ce8f9863491f7197c37648858836145444286651119221620d8515110a23ec2b089299b5635fa48ec2e50ddd23ee3438325031a36da442c41b0a2a24744428133125224cc47d8a910412145464a8b330d5622341768c6b0c962b7c17d49338d4e1abc2b08c6c9253247420d88850a2a24a42b08403012e2c64355891712652c664a6893385d21bba47dc5150806025c47d4923993621ba47dcda1124623ea494c1330a2a100c04b83ef0d4e1abc494856f1632082431685ed0bae24cc3e74b198a2a294453f888d102a192c56fc7490aca128434681d502ea0692499c74505f924a649488fb18c9221639885150806025c1f788690ade221456f85d70faa1af40cd8515111a192c6be84a10aca05d40ea893303492b7e4428ae70d3a1a7c4468e4b10fe35f419d90b10ac9221635386af110a2b3447dc321111a15940f4864d01ca0ba419d8631056a0c5a467c67d074a12fa434cad50d4e2b4a427c41f10d2161a2ddc36b014223ea20dc8cf109e106c454841b0b76302c3538c088b77367420d88cf1aea24741f785bb157a2b7c5fd856f14da0824343832114da2edc050884f15fe227417685110d362c642eb869d1a0a37446c3c05901792c663e7874505ed2b7e20d83ef123a35d44678c110b771a1c44e86a70642144455f8a6f17fa2c0434d856f04120bb4337864d0c8a192417b83170e8e1d04196861d0c8e1d3418085850bae08642cd85ed0b76301220dc8cf109e106c56f8a3b0d4e28e256fcd9d123a233c427841b122a0fbc56f89db13fa28ac2b782091aae36ec3d94adf909e1a9c4ee89ff145a27c410482ed1087210c6ab4a2f85da0bda48ac9e70d4e2792427c517064a213a20dcd9d123a106c398813307de28bc5eb8a91014224543558c7b04120dac47d841f0a221df458c87451b4d24560998914945f04cc3538bd9122b31f41b58a2e8e632b843538ade8837367420d45fb840e33ba20dcdbf119e24741f78731083617ec35589150a22371c0508d8718c5371e3558bc4922b24744678dbf0bf6106c1f787310266025c6e380a11b0e0c84446864d1b42248c18b833b0aca07a41a2891501c9371e6ba83ef179a15bc104888d0c8a192457d82ed05f61d1c3238dc10bae371c5e945fb88360fbc48e88cf1b7e1cc45ef80a11b0e320a20dc3ef123a233c6df873108361444239ca990d5629f220dc91d119e36fc1f7873114c604cc6e68a830ade0dac47d8089013a0c844468a4f108e1934176867502ea0c5c19682f90e8e1d043a486430c8e1d34285868d0d6e106c2eb830308de11cc0d28497087617ec0e18165161d373648e8a9891f704cc20f877d0f061e4c35e849511f211b40ba84a08e6304cc35786a71b021cc40508d8718ca144447d4d8784120dac6c348fb82660c845938847102a05d447d87488e632f3c2b78dad0e8e191c3984d818d4e04cc5428a650ade0dac52888150e8e1d2430e86b71b0136fe6df8d9d99be36742044dc18ae217dc2eb4dbf9b8224741f78ad31562291c2b78dbe9b93028420f486b8d5e21aa6e3c5ed0b61370648e83ef0d7e15bc3538a49156636fe050836b083e1dec6ddc6030e63175c2f6862c8d7f1a9c56a40878d7e1cc40438325031a05040de4db78942192c34d4db3841202841394db18d4e2afa4fdc9ff0d5627ea6d5c6af10e528be5498dab014228bc3a34bc397861aac5ec4dab952636ac59a4dad94ca2bf46d5c2091b4f0bb417d4da3978a1aac5ef4da199061aac6314a4394921aac52148cf923a36742048035119e09726cec44d0c591afe01880330d7d1c36180870d1029366e42482fa9b2f1eec3de86c10d6e36366c682fa9b23084c1444d8d8c8212526c4c6b7092d361e6ab8869083d227644e86ab0d5e30426c2c6ab18d536062c18681092d35fe52086ab144535f657386ab159535ee3a1881488b7116c20d4d778cfa16c26bac35d089210226b9c44d0c2935be0ba84f691fb1a1c47e4c0781ae03646034ce3864e338a6b6c09720b6101424e8359027200da1dcc097006e04f41dc4c138a56304a6b4c7cf0dba21f262ac117027906b60d68562826b31540be81349acf359c35486a71819359e60786ad1821352e68b8d4798e21aa4695c6a718dd31c668b8c710d5a31ca68bc6ab0d621abc64b4cf78a361582673c0330042)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d826bec5210f8d34ae2b785d8849b0824139824d05f9333e28b818d121632c6667849a995308244284c9f8e861bd22dac5b509610a2e038828a982b0bb4658494d8a42063464f4937841228ba491cc410d4e1aca482c4c3098a113c2a34559803e00c42ac48fb86ca411482184151edd22b61768471195121c60dc81bb0f53015c0a0479b88de1e6a3cbc0d90a911e563d184f48ab3050460a44c780b606f21c2c38508ad116e097892281bf037c6a58517064a1a1c1f843758896102206fcbc301be1acc35386af1881037e6be845b098e037a0c5c12f10e1037e6958325113a2a046d1847107ea062c3558d17129a25442ef8b3b05da1e541b1838506ea037c6f7908d02ea22b449b87a90ab21e5a3cac5df1bc223ec33c8c8e83172a046d183f51a56227423883251236245c63986a918de177c58d82ed0cea241447d8cef070a0dd4108818a898f1abc3538d2b1afa116c192889d150231c453f8bc708e2177c1fa8b1d05da19bc47d83630f2a380c266856b0ae230842638c69045617ee33e85fa91f723ec22f81750ad642b48304e0d874a0faa704c57308ad35de1d28d769a63177c22c45fb874a16da22dcbc31afa38342fd86af0d6634c423886ab0d5e2a045d984db06ca116c70984909a631abc6d145fb9c1a35f42fd8d309c07142c37187410ef61f3c17b841f04d61772698cc730d522e64637490598ce24146e34b998bbe43022fdc6a70bf631023cac3251a6224dc3ca879902ea190c3608e03083e0be417b80990252081c0de8695098d17ee23886a715022c745cc8e0918e20bb433784e11a62177c3c787990a161b042b882f70bf631a2709c6430f29383e0978990982b06e40de80ff017122b660a88ad17be0fd464a4e0d9a56227260ac4711829382e10a84589c132f1c1b28b989c0f3bac25f4bf597ea13a44d34e038cbe15dc4434dfb987e11c45f94ccf8896152206fcccf01bd09666f78316840b009c102825901c9037e06f818a9bef0eb42dc4df393261a9c4c84b8d812600b44434b2f8cd219bc3358b2e931b16dc2d882250c21037e06f825c89cb0c6418d80951bdd134627484d109ca26320c5c3251bde00dc0c58886931f263c26c84eb1719263e4c784d5135137be17982f5006d3776049809103793736154825c920b15c44824b058cda19bc58243f18cca0fc26cec35908113626332868705e615dc3314d2b8a420c9433286870d36177c6388665064a1a1c290869b0bbe1aa43558d2a88b72f7c5d983f508b50386236864101c20ffa47dc45f11f611625ffc5e517fd35f633285e5113d306e3a1879c8dc30d6420645b58dc21e9a043c087183616d2043c0870a2615840148a809adb178c47e4cdf90922a22609c6950c5929562948c12908b144c52a4553870e1012014c087005202fe28c856080532f0c05f8c1b19f2113447680bf1836103401080350052021c42285528d6730fc3558c5a8aa702fc60d840d0042337c01a821719f2036405c844d0d6636846d1892908e602841048f431e8e154c79f48478a6214a460f46b3817e306c206835f004200cc01a86b30052021c4238bc2983709ec0434a43910e19542d84887a11a0c64159825c8d6702fc014808704f6103401a803300420d7c35988478a3221dc1dc46b384f6103401a802100521acc422c5211ad91ace13d8d9d19f21134476840d006a038c12e836100660c847758193211a0bac32a85b10d4e1abc6be8c6914fe15bc2df8209108909ee33385e10a3e223213cc531183502fe043866707de11f4289827b094205d444685e3017e177c2f0884704f22b4c4f28ab1148e2b9c2b780a10d6622bc2eb8ddb109e099c5214279810e09ec44389290cce144c13c888c910f211c04385130cce22342f18887010e211c2898667111a178c05f85df0bc211f42508ddd1b1215bc6ba817507de082413c8da301421acc6e085d70d5617b434e8c671e8636ec10b81f50b711b763a286dd05f637342c34d898a26199c6c4888c9ba30bb409590a903511ace3ea87d30d7a1acc6e84ddd8a2611f41f78a9917be320c10480a10ade37726f6c6a713cd211e42380870a26199c44682791785211e04388470a26199c446827b04f236aa423c0870a26199c44686a704f2144c333888d0bc2177c2f183ef1afa15bc3578bc714fe2c74050820905da0bdc42387469bd3144c23e840513b20d6402f838a9bcb15dc10884c69bc3177c43a4ddd909e376e1b1840496332c645a34dd18142107c0d48dcd86c604a41ff4dc798e637046334dbf889a18ca6ddc51308fa018402e83fe99bf177c66f4db78bbe18b26cec5df19be1032476c5e311d936361b58d9c9b0b11bc60b4087810e43042f085b58b6a33e26becc831ae71abc6324cad825e124a44fc687113d31b65d98c5f8d562e5a2a9c5530d3a31ca5e1c86b1af92b86030838c93a30dac4e84a8195021a9c6c24ac994a229cc0a4896e94f702840d549fb825a25fa434c6450c9216c220dcadf1ae5021e20d80870d2a31b2423c21d0c8e09d42eb82bf0b7717b43194087883617842f183ef010e211c2dd8a3b0d5609e451045bb8bc21a5443489fb14f616ec13c8bc294f7177c63e86ab04f2317a4fdc5e315261aac13c8a7a90d32b8435582791591211e20d85e30bc2021c423886913f632b4104836b1aae36743dd87bd0d6e) (ReplayFast.packedGroup 6 0xeea19fc33f0d3535162898d449d3303cc03d4e9582ea1c8a0edd0a7034903c607881db21ce01e25afc38118912d266958207047e0a2243ac5df070221d252cc88d06791f2e14d87ca9003146c2b447d78a3e1f5a3fbc5e71691011607680448e3b144452c442b80ca44ea214c42b0d2a10a200ac71d0d9a01dc003817a800b058c40083c521061bac00a80050fed0b760458b5e859b0b7416680e49d2301440424e8d844a16ca744c47502fa13d2743c45f1bca2152741c1330e753a0685f90a70e7539fe1578dfe926724cc3164e7b85220a3c1668262885f024404b842e9cef024c04b849a85a70b4c739c6090c6539c63298655024d39b632a8904817303f405c4e69868a010a715c3291c55399e2d586628ffb0ca40f387fc9cc711c424a4c3f837e06ec08b8b20982f017c0a04847908e305c61f426f848e09ba52cc53b14b121b643685d89cbf1fec3414e5b812602548464e579e7a4074134900e9ca7025c7294e559caa40d47b2826b203d395672a826704da3d6272acf4104d2404a6fbcd9b1bed1cae123830a808f011c395426183ee0982729c359006d39460a6800d0da9393689b80429c970aec30a4e49889e0eba723c375093536161018d8517d1263e14a870689a313444c74e458242198a683c0671a0d124631c8490982f14ac60b4e43978e0fd46204e3f8a42416c01b813909390a1e05982869c77046408d8662913f19a444f4aeb85de0bb45754e37815a06ea715c51d0d35386619d80e49bf713644d14b8d981a274c2678c3294cf00ac5c6496794ce1334271896694cf299c26c89649b8f1ab44d14d9b8cfa16ca6b7ca6d14e2133c4b64d47a362131268bc6690cde2ce256cc5bf0b922b62667ca8b04122b6a638c56f0bad30862e08c8a917b340c45e4c1b8fea1a0a60ac56f0a1d2e961768ca88a830dac2a04b8d803605046ee4b05952a0824571491797661aa45d7490b8bc22612470c5250ac5227e339867516111e9e2b7820905da38622dac4750b691bb606f869d8a3a42ba2acc0d90a9515061b48b82840711c423a8be6834f148424e40df834e037c10188e085d71a9c63242038d5e080a102c4e9133d080e0d380df1b41069e5408203040a148437681a705d619845e186a7171a29fa17acc1b05ed080e10285210ade1bb40d382eb0cc20c9453e891b122e2b2c58d82090dba1df43d387cf18e6351c33a827b1c662f142a08c3f08ea0fd460f85d71b8e17b434e82f509ee0ffc0ba8363040606f22a0c6ed034e2b2c33082050a4229f4175856f04121b743e7891712360c940c6890b199e126c2a083ef0ab2175c6e385ed05e908165e182050dda069c32682eb0d4e22746388a7f113e08244218bc68ddb1bb45404a438412366c5a346ed8d5e1bb217ac2f505e6197c32a813b006e0ea42d846ed8dda2e9410246ed8ade069c1758661199e1bb45278a7114ee19ec29384750fce1e7484f896c8ddb069c175856f040a198466786ed0a42082436e87a70d561acc68b8c3720ae09ec1fa8da28ddb2a84560867b158a149c23a87e70f3a427c4be45598a420ffc0de84251095069e54081a70a4230543768a430d4e156423d8a7f04122c741768e2b05ed156652186a70dda29fc60a8209148615bc37681a70ab22c143538c2112462c7423a8e32948715bc0d385590a423054376832514fa30fc1048a4308f631cc6a3827b178a0fd46b786dd05da2c6a6b7c7a70f9e17742eb823f0d3a35bc8464a43982a1bb453e8209034e156461f856f183e11d45218b1a8faf17843eb41a79502081437681a70d4e22746edc4e31379069e2b78205182a1bb40d386a7113a248c2388b1d0a1f19bc28741a78ade081460a86ed034e333c582846d0d4e22742878b1c9b5b15e411185b6982b30543538dac8ab3069c2ac4dad8dda2b321bbc37707fd305656586ed8d5e08143768ba58d5611ec2908b3b15ce325454c82ed171b15bc10482f70e8e18746ed85868ddb1aac3768c3715ce325454c8b3b08ea15bc1048a4385da19ec5d246ed94861acc0d3c325171a06343768887211a14240d34a438d56081462d855988fa333a102c0df1b420c9444e820518e631ac53e8acb0ade08242ac86610c9a197c1798b1b1a8e227c60a8bc51bf6355c0c6851709361ecc1f78d750c06371c2eb85ed148515661028a7d15960824635856f18e622746a385591bf62c6c60ac2ed0cea2e922acca7d041231ac2b7891b18e60c940c68e37211a1bb44438bc5163614240d38d5705da19d460f8dad0f6508162ac84728407026420f41a7864a06348468203006a145c0d384830a82126c10290a10811156644e855905d619345e18a811a2e082444f88431b4515663558b3b0ab21acc3558bc3113a30544eb45599a2e0c940c68517110e156471bc325031a423444382030a121bb45c690a1113e081432587eb199d36061d283e29ad30dac6c08d568c6f18dc2c2457f9ad234aa287c2ed0a16143c2bf87f305ee16043414e3385da2e92717c2e70c6526a627184cd1351227e2f0889e8b6b19ec2da4e2b8e8e18746ed8b468f2b1e543a047278e4e0bea713d0f71aad16d60a485b49c4711b46ed4e1f86d60da45c04e1d85da116a60dc849168d16d62da84f489630be460d84b09c33142c3d98cd29c2f0bb409782f89c2711b436e4e0385da19ec3714de180ba)) (q (ReplayFast.packedGroup 6 0x151c28a882f11ae0e3c475836b1db10fe60498ec9012e3b947a1852b121223d424183f892b33ba42cd8ece92af294c216445f8bca117a16dc2db0bc618d24aac47507ea380c3e785d689a324d47b3837b09a1254e201853d08c10a3e1478101016d2406609856089db33442768e9287bf0f7c55e48dd8cce2b8c7ca8c0c8b1b0f141e8858c90ff193434988419cb60572414c6a715c9203e35389d490131a3c31a47bf8b7e2722358d0ff029d16367f18e7489db0f1473a448d95b22b3c2e18ad087bf0dac55842c381ea03cc71641618d4e2ff2098c6a7141901f60988ddd00fa058409782c30d4e04c46ee807d02c204bc16184dd105226f43df8f4c858726bc16183df0d62274a1efcfa715bd0b0e34890af137505ae07d82c282c321040b0887f15961efc48041619082138c40781608263199c0b58131113905ae3338fa511b904c66ee87bf0cce359a03ec9590cce199440d83df00fa123c246813102d604cc4b0895512a619bc1768fb112ba15b487b858282d704c433388091bba21040b0c97512fa1efc356897a8263138c097812d13c901f633383df0c9a1a4c098807d12e22a6c0b0816b1ad636bc1a187ed0632393c55f8333154904c6333895702c205ac33389e90c9a1a4c6b58daf0fda0d0c18c8e4f141a0ccc4f9407d9f9e199c332881b07be04ac4b2807d131633441ed8e9280fb0f7c333866510363f3c095813112ca0edc668807d0d9a163435784ec92cb199c349868f047608e46ea820912ca0a443f786ef1b8d2566333895917e6138c500812b15693f8e73080611f750f561ea83db1cb13ea60f78e8f852e05ea2a8c84d1b4a15442ad8e8e884b10941c744078d221994349866706b2101c1c78503098d317609989f697e72b043338be702662852511ca2302662fca1efcc5d0d020f7a56fc68f0c5a2b7c7d286450c9641f40728451097d0f7e7d483c707b20f7c1e986650cce39646638e6b1fb7015438a4fbb8cca199c38a4fa98cce2e24707ce0f15593e763548c8298bb3e747d286651f6237741028fbb18ba1a3c56f4fa393761aac4eb4f978cce123c44e4e7f8a7e158262ecfa51f623774102869118ba0e840728fa71f4639fc0f28568840b199410284e31f521efc7cb89bf1fb3170c4e04fa989c613744db85bf1369081633286671f521efc5f785bf040a2fb25f7cbef09d226827e8c97d0412270a7e7c667157a26940958a0a936f137427189b69cff19943338fb91cfe21045654fa38cca199c40d8f971f4625847daca0b025e27927cbcfa90b9216fc7da4c5d98ba377609486910d26199c6ee881098bb192c32284bf1f623e941f5808301ca14fc7cb8fcf1f5231744dcc4dd09c626e27e7c6651f77199c4808e7f1f732fec60685bd180539fe3328e7f025e274c2de89c29f6b138c4e44fb19f4a1924322864b074a16c42db84c5097e0ae422987ad01ca020c1f54c5d8cca199c2e185c918b93ea633286671f522fde2e185c917ed3ea6332866718032fe42df8c009f4f1a3c4424fa58c8a192c036807109893e8e3338fa30b7a30340998ae29f47199c601813315b53e7e51985bd14793e76333868115822f9c09789ae8f7f1a4434787be9f372a9c31647bf8c6a1efc2b44f978c8a1a3c32580d9074241f425f4f95825e274a73fc9cb025e2b6a4cdc6090c5d2566333897312b204cc4cd43bf81f60efa3eec2ef061f091c18744ff8cce0cac3ee435f86be13fc86d431d9c7600da12bc25706391da600f876895af015c05e45538a3e154a553c4531cfd29165228aa7048e2b5a7c9c0f30c4e3cba7c8c713241d289e2e48a269f1f199c34285130d353abe2908eae8173013c05c4e4d9c9a0d640214f89901614647c3c05f080912be84a846f095d3e1619982f106153e0e23a8ca29f03114c7ac4f7d84da03b488f4f7b8bca11627bcc117023612827bbc52107fd3dd6349869103713dce35489d69ee330b44e584cf18053dbe151821e9edb167478f41af888a06ba7b5c0e900f53d9e28f840e9ecb0d9c2c14f639ec640ac823859f20a13d8e7b190290b3240b27b1c59d0b3641227b0cf611e053d7e7af8ef8833f3c247cd819f1f513d867d2819f1f2d3d7e7c8819f1f393d6e49388630412220a7acc2bb0c213d4e018813c9ea31a9c4e24f4f8d4e3d3635689d49e971a9c3568a3e9e930ca40dd4f439dca13c476f4f418896101a078c1c302c603c279fc355087a0e6a79dc03b00f13ce64eb86a913a53cde050896c9e6b0644798c01d1e610c36178830c9e6744d42824ebb9f02058c75d43bf85360efa0cac1f104ce0652798c03307153cbe14a82c89e5711f42a54f298a3207542b44f2780a23b8a792c0510281317662e8bf709ba31da791c44906ba05da790c59b11a21c842fa85d09e3f228c1cd8f1180223bb600b87089dcf0d641ba4ee180ca019c18241858bc6061276bc6970c693b4e08a81569d9714f42b044e58642128424d844b06b238642724ec78266205255bc0f3156e01ea75cc06102aa085a75bc43508c935be030821694d3198432a84c292d329a44b484dd12c929f65368a7d09be25b2534c4e909c629a24b3c9671add3abe82d84049d57121c2624b498ade18743238b490b09381e83f8e069d5301847294d5d852e35721cbc0fb072d3a9603192649d4303ec16284650b2a1cfa74ec4370956) (q (ReplayFast.packedGroup 6 0x32d416381ed03e63bdc1328efb018e2bbc2838313110d13462cd833f09a120de783883d1e063bac783883d1e0620dc77981c9039a3bc47858883897a056241bc5031e1607443f68ef0867f000c00788368347165c22780710b5a3be4786829700360cfc0728f0702063ac41ee88891e0a068c4414889811e10d46e941a3874a040c1f681590345220e22780711e1a006c19f80e502063ac42d68ef9052e0fdc25e88630df30d0c77f433f9e1a16b477c859705760ad477f8efb1a16454439c8f070c4e1be20d1c3571de20dd40d185ad1df201c4786801b154e3bf414b8cdb19b2108c78380fb067e3bfc0e78eff0b5a3be466d8cd9111212f4441488990c63ac402a810307c20212441c1570972047c3ef48639de22cfc953483f88d2153c784483d8f9616641e1829b0c4203ec21b87390e6a1cfc8b686d30b2a2c341ce8605072e11a41a783550a56104478283751e151d4677e829b0c4203ec1e28f0d0ea21dc43679211161920c61e08f08878f3c241e38f0c905f3ac4415c3c91e11209e21b8f069047233478147db854e10ec1d683af094a12f42cb8f0b1e121a8c0e986050a6e163c3ed4821925a1c8a3d7c43b01ea18843d79212903f138c2748bec903312d425d81fe88e711cc35388178d5e29fa408c81104d6099c78b48119e2609a47ea47d792d229f23e4c1b5134d1dde5a28fc28e531ca47e284171e0d1ca620c84131e09198607a872909b518ae21b855b078211a227ecead1cea167c6fe442580c20e3a02dc05b0cca199c212414380be050a212c3590849136e2098eb682ab1994333801f02a913461528dd2895f12bc2cd859d1cf112be70085991bd5124e02d8fba885f2574502812f13c1108627e90d8836b258c4fd89e68347108427d8f40833f15c466641978cde38ca068c46f099a124a00dc01b01a21a9c444401b89b612bc06880970056006c330882f036a066c09e8197033e068c2f0842f0fae20842e68816833f136c330801b005606d40cd813d095e065c2688091012604ac0cf44d1905e12bc06884d1034613a454788f712260fd446341a3903e20641fa8822832f025c0488093032e18ac7f581a31e591346415851f09a11b6e04880930db506d625780d10122024c3bb81b5107d1dde33084af012200ac00d8093027a1b6e2908f488cc312bc06880910056006c0498141036a20fc0688681012612bc048801b005605040da8811033d18ae04b80910126065c7cc44db81a21ab426d442f8a3e0e1c21744db81a21a9c4a544c987021f1a25bc51912810fe633083f8895f0d0c4b840d181a231420cec26b04d23eb2068c4b7050a12dc41588d7033a218c04a893d01a2025c048801b005a25440f5883d014212bc48483f51eaa33ec12388b70992146444685df0c563d6c10b8e568993220c41e8097012200ac00d88eb028604cc78244af9056235c0f5883d01420e4c04b8091012a024c41785110e3a39dc24f88eb11ea19842928673099222dc1238f571eaa104c25784cf104d13261908e5a876b10741e7841e833b20c425b40d181a2220c44d82ed0056006c41391b109b620f409e812b102a1d043a6897106860cb404b8091012613240ce8c3d19820ed41a081970392058c4c78fa089b725c419483430f91132603984c902be05a47e644c99d763e321fdc67b02922dca1dac67906020c0c2ce8d1a81a303441fd83b502ba15cc06e80db012a024c4ba8d3d0caa0b944c643b587f608ec1da43fb81a203744b883fb1c9636dc25bc9470d5225420cec19d1ec10ed61da893087f725c406880dd01b6025404985731a7a19541c8898c876b036c06e8615005a089c4ac859d0769034606d80d3003600b40688927010a12dc49882270b7a25c40ae8883076e209c015801b06860c843e4883d027a04ac1fd44b792e2036c04a80931a7a08cc200c6551abd0fee0488093187a3d7c7b0859d1a16174c2fa872087d33bdc2c08f00877b15240a3c511093503460a380d1076a167449843b581b6037430a80db005a089c76885991261051e06d8095012625c40a386551a79051e4b880db012a024c0a383b50b61051e0a380dd01b618421dac65f1a79051e1de83e9076a051c068801b005a0fe433084c910623d6c10b88f5095a3b321fcc09512e2036c0498d3c877b25c462880db012e025404985110936198469e43b58b2e034404b8091005e006c1da83fb1d663b041f484ef105e0ef475f83eb07190ef61aa843d077a105c36d839a87d30fec06e85470a9619f454f892707f20fa21fdc0dd005e0fec25b84010a8e249c48484db07f20fa4202889712690fe641589470b960fe21f4c8eb124e0344017801b071e235c1f4836b117e0f1c76e44db8a3614644b2893c8803025c048802f0036024c417871d112a0e3c1f488eb1236235c45f84db11f50fee0158156876b1eb40688ec5012e3b041aa80931d7a110c27880911d66165c3bb840107f6104420b83b51d7d1dde221877722da0e7c2538ec292eb0254049827c92e30254049815d04fb0c8418d418784fa061c3ba496591d6249c04b802f0036235c1c7836b07ea3b6a068c93d012a3b5404b8edf0baa3ba449380dd01b60344308882b07d6235c1da88bf06ce3b621fcc3eb117d0ed6017801b11ae0e3c1fa882f121103464a88927076a037404b802f0036024c48d83f901a2) (ReplayFast.packedGroup 6 0x3bc40ab84b9075619f41d281ff1bed009e2cb802704463be2013c9e101ea07b40168027054a27a4046808f1df63c1415481f708923bdc49380e51d62041c77a817b02c6446c363920e93d30a9421d80f503da1c224f0c02d004e07440e181cf1e163bd477f844f0dfd2506786801b12820b8c8ff494188a20d4478149218f5601e248dc43b054e45ca1ddd1e91e0218ac78184371d3a0eec77884a502b11d9e45b8f0c8c570edc2ad80f51e1a189c23584111ae9141e07a8f050e5210d423144b588a20abc283892686df3c1c78480f51df23c0c0f788cd0e4216540088ef507a618aa1a7c2310b710b7678683511ded0b1e0468267058d0206786808106ba3c141ab8f01069e3c1c2148729086a3c1c1e780f500223bd4784855b16fe118c3c4876706de3bdc11b8efd0c4e2e043db85688103113c0088ef51c920eb425284bd1e123bc40408ef90b5a3c3c786801b05ba3c1c0a8c43b02a10b76149829b05b905460e1806501ea156c30c83d9125a11a2040cf0d01023c1c22780111dea006c0a88293052e0b764938efc82a339242cb844f075a129425e8ef10386054477f80f5112a0b7477d89411de5020678380111dea113c1d684bd1de2070c25a84a51c92165c0358cdb19b210ec21a8f0f1e0a1f7c04b81511dfe1e0415d833d010237ba0a8c2ff02a23dba463c01101f23bd23d5c3db1e1103e60b28f0881eb03d407c87aa912f43fc90944d1854a13423edcb3f1d611c961ee87248f6f1a5431a47ab9dea0044758477b8536467a392c4391d491b4e28c83fe895312a4784431380e2006c0728b13056e0ab477d8ef91dfa02340f9860101e60c4c490460587ba3c1a296c2a50866113c22486051e163c1c78283dd01ea222429684688bff11440bb446584523bda1f4c1070f550d4621b803f07ba223c36885950d9e164436386d3221a03d41f48f0f0c321664586846908ca17443db929f06a23c1420f844b0ef63c2c301852b0bfe181415088ae87d310dc01f83dd111e1b442ca80f508a63c2c3118e4087a71864786404d84621d9477e401184663c2478387db07a63c3400d810300d6004478184510e4a3bec07283d31df23c341578efd01f6189c11c81f3053a3c0477b83e9009a099c44b8d01041920e6157892687a70f4c3edcf0900aa3c34081808507c23c1c0088f0287a73c3477c8f0f1e0220e478483d304721f6a41ccf0d0c36231a3edcef707d23c823b1c3b707ae0ebc1ab8f008e4b1144081806b012a2bb2300c01b0b3a166c78187251e1d164e07d8f0688cf0ac477d808d05563bf415c8f0f00ca0a4c07180fb0876188493a91e70bf2446430086050baa1a8c7828f0b0a9613bc2818ef316220c240c441119e1e188421d80fb0b2e0a4c07184a5074a119c7788065039e1d8c77c82b11df62d842c986010c0a17543518f051e1604447754763839e019417f84e722e60b048a880130441139e006800f1499119e1d487da82230ea42d58f0f094a12f477883750b2e140c77981111dfa3c2404682930822119c783411185260aac1568ef91dfe07cc17f811088cf0724032862101f61c1423384e705b90446110910302211c1631087628b570acc78741e192ea07822a4c5ad1e063c3407380d901ae034c2a48eb10206249c7838ef51dfa189c14a8267058a1cfc2ca891a8a9316b47818f0d01ce00fc1e5807b0d8e1b3c2a491351dfa0a5413382c50c4e3c1a2a4cf070a9210dc21d8f030b5a3c3a2a4c1071dea3c1c07380d9007e165c0468cdb19b220e478183c50f6e223c25286cd0a8a1c1406582a11e1e16942d589e11de2058c2568f0b0a9215340f049e182ae047c722470580c61c1436a8ef103822c0c7794839820e3bd4783803f1e1a0f7444785970d8e1b4488d859513c23be42d68f0f1e1a186441c8f0893c307c414e817a82f305e403d498fa30e15224c6cce113170d0477f497582c646c47784969852a099c7c84965894a12b4475496383a2073477887ed1de50e7688684a307e63c0c2cb882b0739257625e8f0a92b310e4924494b82de484a1dec3bd0a9525060388940928f08ac77b4941862a113c58989411e0a140c6034941889e2c4c78480e700ca10d404782bd0a8a05942ad81e09263166c786492d8f121e148a08e50924f01ac08280e48347030c0668437086a10e421d8f031e0a3c2c78780971e462a9c0d18efc923718ac7844913873624262ce8f0c91f7040c59e8eb1106223de01f888e91eb00fc42e48eb82ae3bc246bc43b1e1d226e2558f08911f03d403d40118036040c03588d70022005c1aa8f0511d6226c226888f0b3a3be415c80e4911f040c418806b086e0e7425284ab094e3bc47858b03111e2a9c3c08ef305723bf477f81cb1df203ec49048d791ae23ae787883d118d235e0818831086e226c1cd83990b3a129425584a71df23bc478582b908a6223a44dc01b020601ac3b890f1113645b43c48831086e114c785854f116e231e11d8efc917f0d1477f48b781f6189c234489b81ca0a4c15a82b91df63be40f9859d02f5225e13382c486bf112c1af4895811a344a443c59f088a45b48a8839b0f0f005c4664765907a3c32283c01b1e190c4e2cd8d0b0e4217e418985d5106e3c12189c787056710ec783425f8c36166c063808d0116003c77d8ef30eca0c54159826504bd031e14b80670e12)))) (q (q (ReplayFast.packedGroup 6 0x3bec18482ab1df207cc0d780e3030e042c019913d2232094c0c485d513c1065615e8ef9032a3ac4031811d1de6031c2c981af0116061c11285f9127e44d42c9877b1e19065608e8ef3018e0af477c82b71dfe0ac477d83090b2606541168ef6857b164c0d7811d1de6022c15e8f0b088e0b9c75889310b260ef21f4c5930b3e0ef665a82391ded0b9e0d782e70627181478642e789a23c3215ec2b300ce164c0d7811d1de6022c0c3893f226a0af477f82e71d62004477a85050c363c32173c1af00ce0474779808b030e45cc06380e300660b9c781882b110d0b9e25e8177075a165c1db8dd2857b164c0e0c25f1e1906be06380e301ae04747798187004a00ac06080cd039a07040e58f0b1dea3bfc3c08011056e3c3c7588ef9053e3c0c41581ae853f0c4c78640c7805614dc21e8f0f077a3c1415e8ef507d23bf406388371e19031e01580250a6e039415e8ef5167a10f478783e91dfa188421d80e705ce3bfc14f8ef9023a3bcc04584fb018d0af621e8f0f05660af227dc43d1e1e0a7c4988ef8857b047477981c1053e3be4033811d1de6022c0c3802b004a14dc07280e7057a1bf41de8f0505ce3bfc0858033067a0c1c0c484ef21b50f1e41881af1d610ef621e8f0f088200ac012853701ca039c1738eff053e3be4033811d1de6022c08f818702160f1c78183bd21220cf47858307039a44243ba43bd887a3c3c22083ef0056009429b80e501ce0b9c77f829f1df204747798121030e042c30a83bd1e150f1e21e8f0f053e3be42cf83c6887b14dc1738eff0242047c08e803319b6336472586110b2e1f7c78183c71e0a145486d8c4f09f629621e3c02b004a14dc07280e7053e3be408e8ef3030e10f41e381c11dea004459e88310d863ac21e3c3c71e3d1856033808b0e7914de14f8ef90b4a14dc77d81f308660474779808b030e1854781844f08a23c2c78781cd12621c2230acf07053e3be42d285371df610cc1738eff00ce0474779808b030e042c30a8f0f08a611347858f050e7b073415e86fd0e7a1dd230ac1f3086604747798187119a167c390889523d2073430a8f0b06aa112c7824549868a3bd229bc433053e3be408e8ef3030e14dc0e681c11e163bd4229844f00223c3c7818f071d62167c41886c28a6f10cc14f8ef900ce0474779808b030e0af449f91730dfa43c48b685371e1e15242248f031e0e167c3c38615886620c41cd4549823a3bcc045818708660a7c77c8067057a1bf429b8f0f22e645b408580311e0a098c18387751e16113c781859f06aa0f1c1cd4537821600c4229844d1e163c142a4877485cf0474779811f021600c419685370ed61bf41738453089a244c78542e78ed61bf429b85a5023a3bcc196829f1df2048408f803119b6336430a85970fbe3c0c17389f38396061c0858033061222544f4c189087a278627790db1e09185630a853692273c143ba830905cd145686d84090a2a1282296c52d0bfd23d64138f0291cf12f42ff476b8a6e169408e8ef303960a7c77c80670116048408f818719b6336415e85af1e163c1c21b84351e063c1425e87df1e4516be21c8f068a6f169429b42e785ce3bea29bcf0f023a3bcc0e5829f1df2019c04581870b5e17e415e91730b1e45b40ac84a50a6e3c0c2cf860f9dda0e7a29bc4a5023a3bcc0e584bd1e163c2435185371e0d17e608f811d088e11142208f0b1e063c148488f228b5f165c787811d1de6072c196829f1df2047c0c3803105ce3bec2d3c2b311290b9e13188e704b90b66222804d1d620f148b785991e190a7e090811f0062336c66c8227053e3c0c167c5a70b5e198a14fccd919b6048408f8031044e15e4787811d1de6061c1c982cf05ce3ac42d282d9039a3c2c2258f051e0e0a7c3a845a581ea3c1a2a4c30704c50b6666c8cdb0af20b9c7588f0f088a165c04582d885cf3c3c22280690726022c008834f1dea3bf478681c101ee24fc89a877a859f336466d8121023e00c411385791e1e0b3c758804d1e0d0b3e015802501ca039c66c8cdb0242047c01882270af23c3c2228597023a3bcc0458187059e0b66415916e859f00ac01280e503823bd459e8dff0ea10a861198eb0853f3c0c11382290b2e0d3c77b8eb111ea3c3213bc03104a1061e16782930216009401581871e1e0a9c150829b1dfe3bec77e88cb0a120c5418382771de63bdc16c82311e1a0394758803f1e0e0f741a8888f1e061b1c227844900923c2c3ba8f04830f0b3c1498031044e061c2288f03089a3c141aa84531e163c1c16780cf021600cc00e80250056336c66c85971e1a0f0c1cd876b22320a7c1838def0eea15e40928ef2853f0a4c01882631df60a7c19e8efe830f0b3c1498025005600c4072818704c63bec14a8efd05ce152423242e785ce183a0c3c02b052600941678033003a336c66c8def030e18542bcc5a51ccd061e0198307059e0a4c0858121091604942438ef121b63bcc78286150b2e16b478181870a963c2a167c293004a00ac0188ef9054a0a5c14e8f0f1dfa3bec2bc825d059e18422bccef905463bfc149833d054a3c3c2268f0508a23c0c1aa84531e163c1c14e8efb05463bfc067810b060e0c5477987750df645b441889128a5b11345ae44b99e1205bc0ffc3431de907b62cd82a502f61c842ca85f90a59009e2bc85ed006a00c466d8cd9004e) (ReplayFast.packedGroup 6 0x3bd47838163086e030c2154153802e3c3c0558ef10392022c00a8f0300ca061c219844d08a649d47828f0b1e0e47a40d1414d802e3c3c0558ef10392022c00a8f0300ca061c77e859302a649d48f4814d089a114c7828f0b1e0e068e1aa84ad10620e620a6c0171e1e3bf408e802b004a05320a9cefd023a005c7878025005610cc0a6c8a101c901e62c98079002a23d208ec593002e3c3c0408ef9015605d47388ef10392005478181870216038c15d82b51dfe3bec17f8309023a01e40c4844309de3c2c755854a802f169400b40c385fe262a00bc0151e0611140408ef90b3e02ac77881c9011601940c3893f24ea43c48f480c3029a3bf41f488cd1d62005c003839f0292448a0a6c0ab1de2020477c80151e0611140e481870116019449f90f10b3e08d44688ef681870054781844501563bc40e481870116020477c859f04150306243855881033c1c0408efd0b4a02ac77881c9011600547818065030e10dc49f91350eba3c32040c5a501563bc40e4808b002a3c0c0c38f0704520b641188ef71e1e25047584079802a3c0c0558ef101160724085818711360b0200ac0ab1de201940c38cdb19b2030404080151df216b47878f0d00f23bcc04581c90b4a24fc89a822f0ef63bf203cc123024a0b3a00ac07901563bc417f80151dfe070c0ff401581563bc403c82ff1dfe00541a08efc802b02ac778807905fe3bfc0618eb1010203042cb8187021600cc2c9815308a20d0c77a8163002a420c0a684a5075a0edc19f8dd282a7164c04080ab1de201e417f8eff03823c3a061c07901563bc40a980ab1de2004477a81c30102030403281871e0e03d40618ef90b5a08b41188f0f1dee3bf41e982c7077e3bec04580f991563bca061c0c1010202ac77880111dea070c78380f50b2e336c66c823b04723bf477b8f0d196a097c0458f0f1de616a42d190b68103030c758807901563bc407c808102a73bfc17f815184663be2040c0c31d6210cc012802b0102039415d85aa8103020c040814f9e0e10e478540f981863ac40088ef5015603e477840c381562cfc0a780c30626484a0a7c073019a10cc03c80ab1de2042c01286c7224e446c0a684a51e0e068c0a98ef905fe053c77f83410211053e060859700f202ac778802505fe342c77f8b131df50306783803301820ebc0558ef1004a00ac0a78eb1167e05440e181cf03923bd477f8ef30dfe3bf44558efb1d6203d41db8f0d24261b3c89a8f9282a300cc06081770156053c7588b3f01ea0ebc1db84a51de2042c44b814c829f00cc06081771e120ebc1db84a501563bc40c3810b00220f844638ef51e1a3c040e1855b02a2053478786f3096a165477e862b0a0d052e0c383f31df6023475240c181563bc40c3810b0866113c2248f0b1e0a3c1c0e8808f01ea03045878121835e3bc2060c0ab1de2113c2548f0a80f302ac7788187021601e4219844f08923c2c7828f0703a2023c07a84a9058101e6783803301820ebc2cb83ad01563bc40c380f502963c2c78482511d62086c0a78b3f07b63bf43789083024243c43668ef900f2001c1104251802202040b28ef4843700cc06083ad1e1202ac0a79083167e0f6c366821e829703d401980c1075e165c1d68487094a02ac77881870216336c66c81d108720b0404584e71de63be409182ce818302ac1db80c121061b3410d8eb102963be40908efd167e087e2c9921282a700c421d82511e1d048609082b302a5052e10d8eb10182420c36686f121e20edc0c3819502963bf40618120843703043798595076e00441f08ef51e0e3c04784855b0a0e0eec77e8121096a235a0a5c3b7030e052c03d41959d32052e003821a81830edc0558ef10066336c66c82531dfe052c06080cd03a2070c0e48f0b1dea3bcc0088123024a3ac40ca8ef9029e05dc10f87df167a09de14f8f0e829f02ac778810b094a2cfc0a7421f82423bf40c3803319b633640bb85970fbe087c78787210c4216544c7419581820adc0ca414b81563bc4085814a84a702ac778810b039e052e0a581af918e1f6a090c0ab1de201940c3810b006606bc15582ad05523be477f8efb039e023409085a522e506be0558ef1030e042c012802b01ca249c07381071e0e3ac477a81630386052c215908300061b3449041958056009407280ab1de2042c0198cdb19b207440e181c91e163bd477980110a86048c75882cf02ee0ebc25283b7167e1ac4909415384ee3c3a090d14122a2054c3998898823b1bec8a881f3018f0bfc10d40ab830e042c019811d1de6022c06381af032a3c3c15782bb056a0ae477e8eff1df63be42c9830900ce02ac0908f0311ce3c2c2968f050eea10fc8844121818e065478782b91df2048415a8efb03e6061c484817a8243031c0ca8f0f05723be4033811d1de60aec77f82b51df60c241578efd0b2606bc071808b030e042c019871922a244644f491728157031c0ca8f0f05723be415a8efb03e60abc77e859305763bfc071811d1de6048408f818719b633642cb87df1e0627cc055817a832b031c0ca8efd05520aac77d8ef904a61c6415e85971a150af61298719018e065477e82ab1df20aa477d81f31046031c0ca8efd05563be408e8ef3055a3bfc1548efb0612047c18f80e3006605dc8488f0b1e1a1a8c2cd8b7084a7047477980c7032a3bf41568eff0552)) (q (ReplayFast.packedGroup 6 0x3bec15c8f0f01c6036c03780051e0a175400b87ff1e02018401b83571e060f2c2cc8225174501a6783806f004e0afc786801b01ca02040558f03107a01a4113408180223ac478680270b26001407c8f030b5a113c22483ab1e1e3c2c782822302ae03d404040f98b2e004475880270c4e164c41e8f0f089a3c1494f8771226a3e4c1658efb04ca142207ac1d11de1009e0138efc81970f144474027804e3c3203fc9751de9009e09180270036166c2ce8f0f1e060abc145406d807e05e2013c02706820044758806f1df201b42d28eff054600aa013c0cb1e1e004475880271df204146ca8efb0b4a342c88d86c7021600443028eb0804f03e40658f0f003647fc0138f03023a1192013c433000a113c1d38f071e1601fc01c802703f501fe0088eb11e0e0f7430c80f500fd03e607c8123845e3be208ec0111d620d4478340f981963c3c0088eb1054a04146ca8efb0b4a342c88d86c7023a3c0c22280f8823b0044758876300223ac4085d213004a2cfa082c2a500223ac421985a501f23c0c22784491e0e3c2c782861907ba22240f681cd03a607cc7798eff1df60c5412d81ef1ded03e61e586c28197006c0088eb1055e3c1c07280f507ba10cc228844d08a63c0c7828f0b253e023c8b691e90da2217401f8ef704523be40088eb1000a1ee49098eff12ea1522060c95d1de1019e01b835706ba3c0478283cf09b500462d280c11dfa08c477c81051e1a006c0088ef500d6001408e89270866019c06582a505460a747838f0f1dfe3bec25a810b08a618047818f051e160f0c1aa855507361dbc2c789650a6613c407c40679e1a006c0608efd023a249c21982311df2004477a80671e1e12d42298f071e063c2c1e1859d038e3c7a033cf0d0036030477e811d124e10cc1188ef900ce08dc77b80111dea166c4689151024645cc0e38f0b089e0dba091cf0d1df2166c2f6808f11723c1422485b8823b030477e82311df23c340088ef505260abc15682a91e1e3bfc77d859b038a169a060cf0701820542064c3bf1e1d0306786862700223bd4002829701923bc4060811d1e06048c39f85951e120f642ab87d91e15048e2c982c8823b0a5c21b83c30b3a22dc3c4916d22a21e32064c2970b263c340088ef503860324781843707863db2064c0c11e1203240088ef503860a5c0338f0d0c4e164c00d806b07b2256478582510106047421d84351e1e3c143c0862b1dfe3ccc3c5411d852e019c69b40c980223bd40e1829700ce164c786808f0192003c782835d08923c241ec8165116e1e244969151094a1cbc0bd410b889a20e2060c0111dea156c78440699e1e113478284531e1620c41aa808f00d203d4219800503fa3bec14a896322e645b44b2839881573bf4313859308a211247878f05044e07d40fe8ef70e363bea040c3dd00c6023c14d84330e0a3a945a2803906ae07ea03fc07b0da2165441f4079845e3c241ed844f00c6336c66c8efd00f205dc25e88191de22cfc10f8dd7044e03d415b82b105723bfc77d8f0f039e023448d407986ae3c04020835d1e0a3c241ed86610c4e3c32032c005094a12ac475404d8b2600146eb921323622cfa015cef1039e218a012c0052361005e03786cf226a006c07291ff05723bf478785930ef500566708ef8800b005478188271e0e169408e80051df2005478180ab1de2061c00b8ef50386242403c4017802a3c0c0028ef9106200ac01280171e1e03047858aa71dfa004475889091ab9005e78380151e06001477c859f0b4a04740558ef1030e01e40e18ef500220f1a002c0c11e1600141588efb05723c3c046818705563bf42c980ab1de2019415b8eff039e49d403f801722e64504071810b009a3bd435a86eb0541005e00b8ef3002a3c0c277850305023c12026c0ab1de20054781889b00223ac400282ab1dfa164c0558ef1056e3bfc0e782b11df602340c38080800b005c7798125024600c466d8cd9000a3c3c2bc8226800b047478385a5002a3c0c0558ef1009a3ac40028ef5009a3ac400a8f03004a00ac3a8822905ba37fa08ec0151e0602ac44d8ef0809b00540268f02818708bc77e40c181823be40558ef103a2005478184ad030e08bc77e8593046608ac0618eb11dee00fc03d86d102963a948f485971991030e119882e8183169400a8f0301823c3c2cf80ab1de20744256818700f103060608efd01563bc40e880151e0612b40c3810b055e169406182c1023a0bfc45f8ef48187005c7798033006202340478efb01863c1208ec0c11dfa16940558ef103a2005478184ad030e042c587816304763ac2060c0ab1de2074400a8f03095a030475880111dea347c78640c18b2602ac77881d1002a3c0c25680171de6061c019803100f2167c78780c1011a023c77d8f05056a030e2268263031e436a060c0ab1de2061c0e880151e0612b4040c10b167e2c3a03cc8a31e220e7a00bc0151e0602ac7788065030e022c0e480811df2005c77e814d0b26165c03c8f0b095a110c93a91e90c1d01e600a8f03104e01e477f802b002e3bf408e80250b26054c07280ab1de20724045817500ca061c0858033003a479c88c833d060e37bc0c4812709de030203cc0171dfa020477c80ab1de20bfc03c4017802e3c3c0408ef901563bc40e4808b002a3c0c0c3810b004a00ac15785a502a6039449381071d62) (q (ReplayFast.packedGroup 6 0x46fc0c6833c829f052c2b4414d88a6392a0a5c5170a3a46fa093c0c30af6428c00f813c824b0df47bd41238b7e2db2090c09910223f4c1368fd6823b10bc08e812d026625e208ec9a102562ae2088c0ff0175042e09988de8213046c24241078bb2312c1854105864e178c7c740f981fe02de02b80b681eb04ac0b88c9f1029039e3578bc681b7211c6394005800a343406a85cd0b8e31d206acd0d18fe15f46868c2081a70d8420640cd8bc2418a065ce871bca15d442a8e0a819315cc1c240c38066008409e40c1818204b409789e2818328240958aba80ef34cc03b84e309d22f82055c9b717dd01fe04b844b01c900360068f691e8a099c7ae4079947a04ac57140779a66307c69984df17cd01d608b819280df01bc4dd89a5099626ba037c06f13522672037c4dd116101a63328c2e80cf2e646a5406588f6154a026c13313be125a015c37b1ecd009e328865311fd00961238f84802f17342c440158bd20a1a009c5e7042633ba008c43903a61b52007c32906990036006903704d64082006c26d04d2405a002cb510ee62e6c5d74003802e0b8c008800f0006005c0838efd052a3bec14d8f0f052e3be406780111d620014781800d0d8e0e740328f08801b005c0838efd000a3c0c00182971df223ec4a3400580060a5477d829b1e1e0a5c2518ef88007009400b80e700223ac4001800d167a001477c802b0df10036008800d001f042400b400d800603340128ef1002e039c0088eb1020e3c1c77a800502c6263477c4005904e3c0c0088eb1087210ec7858f0f0b5a01e2001c04d004a3bc400a806f002e00540128ef103923bcc00680031df2004c0078efd01ce00447588005004e3bec4b48946804f078c5ab4015801a000c77c8013001e3bf400b80e700223ac403191230072010401f80691e01004e046808b1df63bcc18a88ca800700940088eb1167e00340128ef1002e039c0098efd00061b3436783430a8a44d477a82c903860602001c01701ce00447588077004e000c00a4027802e009477881c31dea2cf407380111d621eac909401580263bf40128ef1002e039c06c80111d62018c36a91732246341c3639151000e1294909817b076e0e542cb83b31e05004e1a0800c801f00947788017020e3bd40e18f0701ce004475880630daa1b1c013400d804a3bc400b80e700223ac477f81cf001a3bf40838ef502c60054061800d802e039c0088eb100c600947788eff039e00348b9915122821b5436380d9001e3c040338ef905fe33841058195018e3c1c2cb80750026032c4498f03094a1d2a033c0251de23bfc0e780111d62018c00b80e7001a1b54363800f1e02019c01c803f00d33bdc0fa801701ae035406980111d6200141138597006e394c1ab8f051e061c1c7864067804a3bc477f81cf00223ac4031801701ce003436a86c7000a448c4ba8ef500ce2cf2007c0111d620104034400d9dfe0094778801701aa0014046808f0006003c77d8f05001a3bdc0fb8ea91e0201a4363911b018e08ac77c4069802e039c0088eb1000a020403b8b3d00fd003600b8eff001a3bd459e80111d62000c0738f0d0c4e0f74478400d80223ac40458ef3011e3c140068003004a3bc40e7801701ce00140b187e9241e066c36386cd03220c443af91270a8a0c1c78586eb03c214ac19c406780223ac400b80e70f5601ea026c0250241009e78483db1295005e0088eb1004e019c7818f07009a113c2288f0b1e1e005c78483db0a9e1eba00bc01700ce3c0c026844f1e16074c77f801109723ac2026c0671e0600447588017009a3bc40e78eff00d20724779809300e207440608f0a809b01340028156809b02ac77f801700d2019c781807100223ac40268ef1039207447798f0b012603063c08276809b3c1c03480671e06009c0088eb1097a3c2478583db0a9e01343c487668157005c0338f03039e074c06040179e0e01a40338f0300e2009c00b8ef9052e0044758859301923bec04a80ab1e0201041e880811d4a1b3c04791351e0a112407282b50f963c3a055c0c91df60254783806900ce3c0c0388027002e3be414b80111d62164c0318357015645cc0478f0508922c4c0728eff056a3c3c06d859702220cfc1db83f681b7005c77c8931117102ae0648efb012a3c1c0338f0300e2009c05580db075e2c4c07283ad1dfe0ad408840db80223ac403180270b26005c77c829700ce3c0c2248f05089e3c2c5ad87351e0e11449488f0e81933c1c03480671e06009c00b8ef9052e0044758859300c6023444a91730b2e375c0408f0106ae02ac45280c8815700447588027076e0132040c04107a2223a037c1c31de901a678385af1e16009c00b8ef9052e164c0088eb100d200ac77f80671e0601c421d84351e1e3c1404b878080d3019c781800502ae12f40a740679e0e009c00b8ef9052e00447588593078a10dc48486c2802f009c15f80111d6201a415c8f0f1e0e005c3a88f02802f019c03480271e0e0ac477d82930b2600447588f0d07ba02041128ef714a6005a033c06905723c3c0138f070c4210ec1588efb011a0adc77f829301b601bc2c980111d6200141db80811dee07d43b28f031e1a019c78580790b2e0e940ab8ef1039e119a033c0111d62018c00281d30e4a1b5401c878500cd020601f82670e2601ea00bc1f5004e004475880690562) (ReplayFast.packedGroup 6 0x145600d82e91336039218aca2d150a02845e740d38a0e034c48086090629141e00d85110ac215a429e81e901ca0ba4739431580360ba407281e906290d160f48345085618ca282c6670cc61a2c24e445587060fb4028840e81a7181c1d1845501a616c222ac60707461152281cf870939140634a862e871707fc1c582a089f713ac5c844f18a3a07942b444e7955e173456a44e5971617345fe44db938a17344c941f988fa07e2259c6a7191912a6254873a88cb1ab48e741f98cce1a146dd81f887ef1a9c51643bb8d5a0d42198c67d02f50c1634a840482f310ec12c4105898e05c45d98af702f2317c4fb8b4105e22ecc1998675173e0c1428c8331172604140d6899114ba2e3c0a48aad16e624da198c2f1066605f48e5875b0d1a0c345c7853108ea42d2186c80b025213ea182c9f705e20ccc5c48aad07760c1452e846505f61d046428779048e2eaa182c3051726144419386850bc61a6c3258aad05e20ccc7638741190a472c3bc8175047e126c0c283ef040e0fdc5d5430585e219d40be847123961d5c37181af8ade2eaa0bcc17117661a7462f41718d4e12f426d8b43035e437c5a189f902e20c140bc8b90860b13644c9417193f22d0c0b881799016139409484fb0e021d1440a8aae82e30c345a18331065e27e45d08b9102f22e544ec89930252139c0a486f51e5205c20bcc9f91686264c0a482f10cde05f423a85b50a5e05e43a7879d0fea0c1425986830b3a3c7c0eb80f5155d05e60bc856f17590c364fc8b4309e2202c2728129061a1d6c34684fb9e520692278cb4313f22e44178899317a21d3c273c743103a2aba0d7d0df17162e840d7829389c6264a0d7c9f91716264c0968aaf1d8e0a4c0268749172a0dac35b8b85035e1a645c841af89ca06bc0ea853b038513960ba817d0e3a2e5226dc69d09a71a9c86f43d985e205245e88b9d0e9e04a41ec42b7856e1302268c32b0166148c0dd44cb83ce003a263cb4d122d12f63538af889731a9c5d042af855e0dd225ac0a102fa37421fbc2f70e8e191c1fb88ec8963091c2b78cbb07ea1f3c709890e83a70fbc0e944ad85da048a255c1ed01bd061e0ec84d3030d12a60be879489471ecc3018d2a892f3de40f9448b848e22ba244c2ef195112168638f4888cf37a44a64465955a082452e419985c60662228c1e901c901de08080ba80d701ac03b409580d6025218ec06b06390e560358394832701ac0c9407f80d601fa084c06b021105460358150889301ac754444580d615d20ccc06b0331110e0358eae84b301ac12c420580d60812166c06b059910fe03584e4819701ac065443d80d6394a21dc06b1c3110ce0358e3e885f01ac6f743b980d60ee2216c06b10a9079603581e4885701ac3c042e980d60ba2072c06b01c900de03580368843183437644138176040431843ff8fc6127a1fbc5ed18e10fa64e88c1a87b31d5474a81b887a702642144293825e0a4a1e3c3f510cd0f1608f91b0877f02f4429805707fd0ef65c48541173d0eee62e8b88876703e40d9813d0e3e04fa1d6c0a104e901ae68183ad0d4e01ac46143af82920bb425843ad80d622f21d3c513132d01c62f384fe80d701c403583ea873f15b42de8582873b078c71b439b80be131a1cccb970b9631ba1cbc2f105de2a721cac6650d0e362449c43858d4e35ca1bbca19142214c4512436f8d2215821b0c6a713b90d76050800286ab1a9c5d743518d5e318213bc66d04ed01de82d83fe80df01dc037433f8d5231fa19cc6a70d5a2f7218ec48b091200da18ac6350d2a1592189c5e920e90c4621d862108d10c2e2668dfa812b02546b14307852e03cc0008ab684f309e463242e78826175a105c08704150b86035805106390b7602a838e85b303044af813312f50b3e52086a914790b1e61986a9186d06760ce80028583323c64b85bd19050af660884df18e50aee5458a950b7a2a0a15bca530cfa130a0d1c08d052a45ca0cac1a303290ace28d8635085a040405a42b18a020514210849c816b10b405a8426855f030c42542ad8b8215b47b242ab94c2103c240813c8163120405842a9808a45148c242a5836a1f24506812b157d06be74190a7035d0a8623d8a60853f0754470429d8d1a42fa149c9df21750a2e1458fb5025a04ac55e428b934a2584099897c835b06b4405407980f2274a143cc6f09be3032058c0b1027906b638e853b03590a063568c1c8323064424d42778cde19a4585425f913e19ec59d425b908e316a063c2a3018d094e2888eca84a310ec1cb423187ba23da116c51f06ed08a62888952844317843e8421f81d23cea0c2c2df0309086e01d8f6a8417144c17040f9836603e20ffc47b1f1107f632786570c1616dc22886851dd63d6402141fb8a32103a0fac3271cf507ce09e813f00be21120f6c5e309fd07861968bd083a705d424d41d185e22f420e7c3a50cfa11ec25f41cd8bd223f20e4c66714e9070e28d85648383179c19382d71b2106be09981a48347068c64585f71921068e2f885f3190d06566478c970bde32520c9cf9b0c69063e28f8404824304844088f148313131408a8d46830f052407a418185de0bea0bdc47b126a101402f838b00660d5c6a3417985e21f9a0bbc2090f6a1d0c31f858482a70d8c0948a4282a30ba4007414f9c3e2e1c1b38bb48297052c7a482bb029e))))) (q (q (q (ReplayFast.packedGroup 6 0xd6a1c8ca310b7e28a21c5cb230b7e2caa1b6c6a706c312cc2df8c8083e711f40a389d9022e07ca1adc6ad001e20a4340800f0d4e359c3a985ab190230d42378c14869f003c6a542d38cda19bc58342b185da2bc213cc687095509661c08d3084871604790417187060174207411d94aa09e2068c35b1a8d003e16d80d1023a003c2ef82430c5a24cc2298876829b10b4624400f81a204740b881e710ee0b94007814d0c65064e2388ca2815702ac2df8244823b2e641218019023a02fc00d8a8f03261a5c0ea851908aa034420d86a705a602ec155837305ca0d143198453012a096415885e70a96202c094813d0062085c1a786811ca90d3e52489dd14b63a0453c433d97fa138c4e2411d81a2090c20d86a705a602ec19e85bf02390cf609f83151036000a08ecc7917aa2a346028c8915ba0474104836b16310b4e4508e2e848b207c26e424385ca0e440b8c0d10a8505466ba84c081a30064068801b02e205420cbc52103c5054600c815101a214840f18875123a1a9c13b80df0a421abc2d78bc3070a2a045e38b6314fe0e5c104856f048e0804258819702ea248c2368cb11a89078e33e83a508f6062449a41b58bbe199484e415181a2054400c801b02e30b4c2788607074618cc1a783ea82a3034406f891d02e2006c0a885df0a2a05e6303898482e31a9c3578bc3113a0e145e38a7f137a08241b5857a82a3035c06c81e3067a0542098c63d0b0d03465cc80d081a70c840bc40d1826203440698bc2826304c406880d31b55058635789ea826304c417680d1123a0b9406986a70d5e0e145408bc714fe15bc0508209126e065c17a87470e9211b41b186470d1a16ec2eb83ef1c86144c12183a6826303442d780d385ca006c54782d30c6607a412240d181a236c4068813101a20584068891d05ca034c0b88a2f0e8e191c353889d14de302c5dc80a10ade18cc0cb85ed08da175c4d383ef07ea37445f58175028d05c63538b0081a708240b840d181a237b406886bf0d02034c48e80d10e621a9c55981b51ad1034e00c891d01a2081c17286a714922acc0508633027e06d40018853236e0f9c2d6823c81a3034448e836101a60fdc17686a713fe210c51d436181a20fdc104836081a71a9c4f840d186da0e2c0998ec70e921adc357891d00321a0406886a711be42ec069836b070a141c62340d3977a2f045e3867d0a76034a1c5c1331d8e1d2435b80d100321a0417686a719360d8c2c08d8118510db648e836d0d0204cc3538b27166a35a457e436d8d4e29441048b2686a70d8c3408c9a82e31a9c537410b8a7602fa00cc10b169a2e6400c85bf02e1006600c810b0a6d0cc60998c9a82e300642a2410b8b8e173c00c84b300321a9c5cc85cd0a81006600c801300320cc40b8810a848b181c0724171969a178c0b883230d0e07242694019866200645a64243893604a40ba81a883af14b44ec401997320062089c80b01860e2a00cc33102e21bb419883b5021605c413d84bd0cce146444686170d4e014c5d089f914be23042738bad170a0bb449b82090ade02844c982f50e8e1d240cb8dd102560db41a9821d0d1a044c12681ab04ea090c12281d7059244d400c43b589a60cc6198801309b50cc61ec869d06610e562b9867d08f607fc150837907290cc6198859f02160f642e785ab0d4e238c3a98a3f13aa2f7454b881d01421d1c6e8864302ea179c1da8c588b571a9c59c459f8216136c2b9859e89b70cc42d543d99a960cc616d8b9906610ea6405838b07520622198c5ef0652042c29086a70b9a16d40f384e7164e31f426d82e505da1bbc2658bcf065a0cc46148bd107b21d3c5b487430f4a0be409481b9140605d44038c468bdf1a9c2e6810b0b6a139c5168b2718fa0b943778bcf062a136c40e8dd10e8e05d432185e7188e0ed61fa83b48bcf146423e8d45093614f415745b58b9a0e12085c5b50216359a272c2d908bf04fc001410b8d0216d45a685e7040e16d427285730b9e238c3538d4b08be042c34e8a3e88bf0d8c1b2845f17b9179e2da8b4d09ca16d42e78e0906c6238c3538b3905da326c09789d48bab238c3538a9717ba28fc05081330005064628881908b6b2e6427245af8d4e1abc58e45ab8b9a173c8e745a986ca2f2a272c4e50d4e16a45d085cf05b632022d4c5c90b9a0b6c5d844e58d4e1394273868109b604bc2d48b2717420bb42e782f919021d2435b82e518321bbc1b28bce8b53136c09786810b9217345d88bad14be08246b4891d1709169e27584e1133d16960f380de88670de421945a380b201740df459f870e117a2bac3810a32006c18285750809166e34e8d4a8b270fbc6e0458f94c20c142bac47f090215d22bdc12f09c6237a18ec31d08c115e64dc8bf109d2268a2bac215042200da22bc7e504a61022182c45708b21974182455b88a615822a7c7c70a262412043c375010d0ace48585e10a9e0aca210c687084102e642980b9017602f41f38e2f004217fa2acc95b132a02844b5455590a602e41f645538aa62f8c26c89a08aa7138c26689aa8837242c2f0841b0565153e2f6883289bb26d426e899e8a93144434d45458d4e15022a1c3850b7e1a9c3578c688a832e842e38c7884f309e461c45378d4e2ea2299cd45089614b2297c3a71e6a35121a2c01b151e0d1405f452d88fa144c0c881170935) (ReplayFast.packedGroup 6 0x1a9c156841992de29444ee881d14910ab63e68177001a2acc5638731047e419205ccb2f0d061fd43a18263055a10f405c81590bde2cbc34187f50f6a1a9c2d5836309a62994564841889a705dc2e6897f154615ec56142ad965e1a0c3fa874304c617bc59786830fea1ed435382ad02ee134a156cab315ba0ab4557428f86da1a9c3578bc30b5e29fc1478c6889a72a342698a5e8bf32cbc34187f50e8617be35385ee89a70ab453242938526044c26944fb8d4e13ec5fe45cd82ee17322f9c177178517be4e28a2d15aa207459345ab90fa30ec64444c78d4e2aca256c6a705490e9e27085aa851f0824256419186d616243de86c1145e0a3c17e40c988fa03242638191074d0ce63568d170671168647685ed169112462d089d487d30dac24883e88bcf0444547454992de29445328a6f09c615222eac36b06ce2e2a2e7c36b0b1117364f380a11565171e42283b489f728b42d58ad4812f024c04b849e81831ab4060443d8a2224ba18ec43d063902de02b80b689a71a9c26984d909aa264a269c4fb1361121629090ae83af1abc26984eb137905160eb89d9108a0d640a243a7898e0e9a129c1e70a3a094c242426380ce1a7413145b585ae002a2d5c1330c762d54341453588e214d2263c0c30289098e5cc8263001e0c163568d171206359c18284e3101d0c163538683147e2ce43fa81331af50a3e09989f084c72e643568263060a1a9c26384eb13a9098e00786ad1a2e1a9c4718a3f16721a0c3fa8743103a3d3a05bc28f016e035c13144138d4e3d3427185aa85271a9c14942dd81762284209429385ba0a4c5c543179b9a0d0418b45ab8d5a303a19cc6ad0d4e359c19c85a989c627521bac1e306e90ce63568c0f07d20ce22d0c4d91869167e08885688b1f26cc1fa89988b1b2f3462283f518f5128e2518cd282af01640ab45378a6e2c2433b8b2c8a6f19e433d8c2c888b29c40508bba829b11140a6452f8c3609ba1dec537047906462978f3103210c161c0830486c30d841de425b84b62f6a2c2ca6d176e028450545838b0e2d1c2b68c8680ef361c03b91b7017602f411e80d7003e089a2bdc1491e39137e5fd84df18c503e607c8568821300dc0848115098515ae0ce8faa8aa7114c2b2454b9646170c58f45498cde0fa22a2c66b0cde1ab4595454397562e0c1fa8b9286170c2c5c64541986e275c0a48b3a846f08dc31a453780aa2214042452f8dc23b9c29744bd88e230220a7c14f097914ce2b685a10bfa1612296c52d150e2c5a296cc0f1222302a1b2cc0d0be23042147c28f05110d861b0836517f514566008c0c86cb0d941b48bcc86c30d9c1b48bb685830d84160450f8b7a274a283c149186513c6342854886c30d842e185c918f1139e8398c4689cb1abc6ed44dd9b461a9c07344db8d56319a15ec2bd13ad0a1e14389d284b70dac60640db908e036c12d8527186d12f62d48bf889732a0c2e58a9485573f241558eee8967101c86544b19dd6351c0198e0689571ca43bb8fc0890f00cc1c6445596761aac58d443f89722e7a218cf2920090c563538314885b0d5c21643f787ee2cda216c6e50209106e28c908888333f7c7ee84191e3910262698c6c880f1ab43538a9686b71aa45ef41ef83de0d6c74743f78d522cea1ecc3810b1d0ed653080bf1a9e0f8a1d7c96f09b229ca1d4cc2909b227121cec47d05b20d6424d43978ad610c21c8c63d09290a7e740829f09510e3e2b7858306ff388c285407580ea423216cc47d1c8e3512060c2d90182268a1bac67d08f60ea21b8c32707390c4607d831084bf19b412f41ad8a2206b21a7c3b7069d0db61c28da0845b11fc116435b852e3df21a9ce77087d0d3e1ee858c8663154c7b842058036081218fc44b080d05162968409028a14ca02fc05f071d0c3e33e83a508f6351a16ec4e109d6269a155c15f1fc10a0e2b4806e83a30ccc0e8425383ce14743fe81171e91089628c81e283e70bc418741518fda0542007c34f0d3a003a0abc28315d1047e0ab8ed30902354a068cc250b7e30aa064c84514ae094c0eb8373081100663df89c0801f00640078902809b0e442e18a2680331ab4064834f001e013400c857506d90326007834f0032013468b851908aa0aac1bd837303c603243538681017e14941ba81f3186a27540688a3f02560eba068cc3508ea3162026c6ad009a003c464404d809a003c6b3404d869e003c16c804d0a36032476387490d6e1a9c34090bb05ba158429d8c58809b003c16c813f009a006406482ed0d4e1a0464d836301a21fdc2aa85d481a3003c5e4836b1901032600785aa809b1ab43408019076e165c026857d0ba21f0c8d6800f17fe004c06480bd027e034450489ed05b213941768c9b008e3f1a068c13f00262ffc06480bd01a2268c5da8a6b01820d72064c2150191034609f8bff0d4e004c06883631c12085405e85d481a30cc41768b38809b1ab40078019009a28244f68a3714520bb42b780d11426360416c835281a31334237850e809b1a04068839706c600641bf8371069e003c00d835b1c1a19f41d280831b5a00dc24388cf098a14fc29d8b59023e039411285b910b63d6418f86a71ace01345bd430b86162f9427189ac872f00646c0835b801e1a9c59c82dd981e30d470e89d481a300641cb835b03be383433e83a501a20b721cbc0191b02)) (q (ReplayFast.packedGroup 6 0xfc656d84a314662a2c5968c8707e22dbc4e5881d0e8232140128c8e89a7134c60144d593961d5c3a2881c89a738744e543f18a221a1419083f0898f0bc401283330eae1b7c5e844ad86c60a846a844a38d3a02c21f8c3f1092d0386545824715b60bb423e856f199e1b743ab87cf01c207ca24bcc8b0d52323a24ac81b02460a2a248c6790ce22cea244c2e50f6e1582158c2b115a506760ce856a890f007c7a9414b8d8a052a240cb3702462c8a1aac3551761104e23a85310f890c963a187910649041e1998106864b0be43208cac857b091c436873a850b2e443538b8e84c30a1415e41ef8d4e2aa41998aa0837f165c0f7411d837e06ec08b8f2481b7036c0918413023a30a202cc4810a3a0984343832507e207dc02e80590ff9120606f826083ef07dc10b445384122a82228c2090f41101e3328406889725b4123898688330e9433e818888270474273401d803a121a203c5e520c5100e31a8d4a87ff030414543e99fa225b2167cf4b059d0e6e018801d042d0e4e256828a83af14a40eb438f9cfe03921bdc38114c10d6e1ad8bda86bb25b44cc813f051602ec1ae896086eb429c0d5435f947204cc604432b980604cc519419d800606741368fb2862705f4391430596fa1aa45bc422d818608b2174c91d1a9504ee290813b07363dda16fc53d08060ffa0f4c1e9151d0b4e17486ee85632b8c2de8ada816b17840728dbf016902c626d8c8e80570dec85e802b01620c4a0e9c0b30656148c52581d303750a162728bf48247003c091423783ce20020e9c117182d070e327891e8323045443840af83ce070c2f081eb05ca2614265842b015e052a09ac36303f5048e09a81231a9505de8f587ed037104d616d81230d4e064416941238d3a005e007801680ff146c1bd80bf14c207ec2b4835f21ae10a200bc6a7002e048c03f81350bd20c9c0bb818584f6352a0bbc0170a3e199c3578dab0d363e3c5b1910502ee3102070c1d3115d01fe00b81230a3e199c03f86a7026a17a4193841b039a13c414286ad05620bb40c2866f01c10616356838e81c3214410386670bd2106c28f856f05be08dc8e981850e8e14342f6823f01c20d8c2bf42b191ca2ce2142d10513ce2aac563817782fa362a09ac375024601fc35380170d5a04d413d8b39174a2a5a09ac13505da32a448e8406826b29442448af480ff1a9c00b807f0bd2048c28f8a3b026a09ec3a941358cce2ddc5408327211213c409a412385620c1203fc7530e620a140bb80170e6209ec0ae85e10a3e1a9c67b880103d202d4225807f05d218c459a8a930c120bb41048123191105de1588375080e05dc35687f51a2e104c341437592060ac648e8016850b1a9c0c8c8170412064211bc3270bd20b7c2d040178afa005a0ebc52b141d005e00781d7002e01dc103823705da1a9c4288bd8846f1a9c57e41d7898e005e007801682c30174016c7610279005e353816100ee005c0168207032316bc17688511501034e17782b0805b00b420c802d00ee034c19385e3046e0b540e440d380ee081c06982ed145e21443a38a930c3a32941b183670b8e2eb2069cb3519a61ef436082fd0256260a016c077040e064458082ed10a2302a00bc6a705a60dd403b86ad050a005c55788290a3205c410382e505b602fc3198a8f042e114c39885ed03d200b401a81f701ca128c06986091489005e03b820706ce005c30e87f910ae1a0c26a84eb03ae2b72142c077040e2b9414282db1d7208e41f64285955e175414280170f76187435b87f907d21a0c3378a9a86eb19ac03b82070d5a0dd441482e50c6608e41f585ed072614ca1bac077040e19ac544861d0ff21a0c55784eb12fd0a1655784e1157d075e1ba897282c3003c3538ded03ae01dc103828502c20bb442886af14410a1603b820713e20bb417b80770a32081c3a3861d0b120d8c530840f0902017409e41d780ee081c4f882ed145e21443a38a070c3a173a05bc0b71cf5039e1b5849480ef01dc1318385050a1a0403b8d4b05b601dc35380e700ee0a1435384510d5e24a453f80a10412075c2aa8f4488a32b34274897e850b003c1428077078f0b6c6a542858d4e01dc14286af125229fc4de8209025605dc17e87f50e8e1a0c30e863685a71abc5664285978601de0078263078e0a141ba807709221ab416989c108a2309436084d91cbd0dd628c8374892301dc14284198d5a20a4353838e878f1ab403b8263083220a43538c81071f146468b83c719262ce43a3874105da18741c7441980ee104c20c4451938228a4568881d1645106603b85450d061fd43a186a70d5a0f1e4ea8ae5147e207459c43a98d4e0ea219cc6a70d5a1242142c07704c6104c19c84fa80ef003c03b82850c0e182417286351dae1a541d983b5868615a21d9c97108a20d3203bc2db00ed0ebe24e8503080a3cc409e439d8a260e7216cc51305b1097e252825e855f1a147758e69089e41b42a342ad88f6153a149c44b055d0a3e02b83b280ef098c03b828e8173144c24b89d880ef0ab405c82850bda0b9413182930c6a01dc34a855b02b600343538a65150a15245498a79076a0d8c1e342ad81720a14288859f05ca10f42b4856103d20254353800d075d02e605c826306da02e459786830fea1d0c35385f3083102e659786830fea1d0c14285ed05ca098c05c80770bf2) (q (ReplayFast.packedGroup 6 0xde0918384805f1fb40714015815214841938015037a02cc23d8f770372202c1ce86e10686010c07e4015805e11ec459832700ea1484054813b018a00541bc842c802b47ac23d8327015204ec09c802f02ba00dc459801505b21fac21180b3059a0eea00ac47b064e02a409d8139005e057401b88b300ea02dc03882b7002901c623d8327015204ec09c802f02ba00dc4598075016e41fc00ac01500e21da2017c11708f622cc09c8327015204ec290837106a600bc12b91eb03d639b472d402f88f622cc09c802f06ae351c32a91eb023e130429f8d4a822f02dc0f640fd83da352a062d085010a03f40dd40b780ea11ec06286850c9e06242588043219e47ac74884c3055e10ac19b40a98d3a352c69081390bc6432427f407587521e7c03a8197039e089423d841913b2422c44591bf03c61a541d28ce3045616e203ac3eb126a0ea41c183e5027a045c08c837302460e041b180a90f3e0c9c3338127073a38ec05b80751ada08fc0ca81810c0634ac3a94181824601943d9874118760e7c0fc824f1f3e207424040b7890e04a40328181040e02dc2f180530ea60ff461d839f1792093c7cf8c57128602745bc43fd8f7a1b04182873b11c506062c187bd0d82070c2f183050302238a1f5c5190d2a0b5c20143e5815207b42cd437385b60ea41c0837306d90eee8f6829086e71e7c1d4838107060dcc05486671016146422b85610d3a04f40938e3b09760eec232806487771b8430583eb04663d8c11c80770b190ea616d82a11a95095e01b842f04ad02a6343879f0d0a1a2c3e386e1008602a4327847b0cb6195c28284191c9616d21c5c2f711750d5617b809e86930f847554329913e097c61b42ab894a0ddc295838a845b0ff42818c550939047e21d831881c70c841e2908c81bb0d242af40b58a320ce4091811f01ba038c06c856903ce0d2c11682ab00ee02d423242ab8a3215a4116834b0692156c091866704720f9434d80bf089e0aac03f86e5087d0aae31985ea845b098c28c866703ce0d2411c83e5042a1a6c2c58354823f14643338339001e047c131822d0862085411c834906aa0b543b6422d8a32079c0f583290b4608441dd411f8d3a047c0918339001e08b403b8d87047205847bf82ab0ab108b628c856906860d2433383a90d3602fc116807f0bc22d343bf8cf3210a1b921d4c6591c9a298219cc3a917320ce21d4c123075110ce5cc8752877710cc221402b805601fa1c5c52714390d4628c880b017e354c2ad8f2a809b01340fc824f0256166c223404d83f2093c095804d07761ab409181e706a1034622085c901a20e2a220c4410a96052461144418b7e170c2a580d1829203421ddc1f9049e04bc2208123151e0eea223cf9f1455110628a8bf71f7107e60fc89c9137e106e2e48064881f0bb438643a7930e1a9c4c443558236103a043c91d010d03a601d80e881df03bc598431d8cce106a18bc347062d0ab615082ac812f025c18e42a7903e137a125c471101a398a124cb991699084e1098262840311ec40581ff10ee3b8c26141c58d520d520d0c3a71139027e4358aca813b0fd40be8e8110421cec0e287470e821d2432387a3190a1a3483084f711b606a431e847708f20924125809f013a175c2239106809708242b782ef048e090410082f50e8e1d04025821d0c8e321443d826f0bb217743bc80ed0342105c153844103964632269c2ef041209043a387410c8e3214662869f0e55108e23e85130936108c1ce44b78b7a01921fdc2ed07f62052222c445142912b64b68a47025e29b21c7c519071d128e5628a1b103a2c521c8c391149d02c605080b0892f217c4be41cd8a360732248c3810a3212dc02e811a891b2f44142445f8b1e273a229c7310bee2b9a1f8c9991e6e25821c8c45316490dd6349864d21190c3e1d2867d1d560c3a19dc79b10dd0cae48e8f3885e30a2c22f42b185b6238a14fc8a702390956190825506760c6a143c057022e06c409e4217806a008410b424f891a0ac2079c0f3049e00fc3884107848e0bc4083421f8cd61242074c21f01d21ec20fdc1151e4907e60fc8fd9138507e62df850e823704fc09e811b080907662bc82868347018c0e384390346375c90a40e19a8234fc34d40d588da126c6c24065892e0b6c03240b1825620740ec837480cb02c42518b2d15b60bb40328c77199e321c2b780d506560a7c17d8bd30e8e191c159849681ab321c0328c77199e2a2c5968adb05da128c28c81fb00fe2e9c16e8c2d01aa31340708b6f04f600140ca860b0cfe07e481142dd9016054c15040d58ade19ec23a8e030f4e1f3c15980d483f7019463b8c870ade333c5968adb05da2a2c2518a3317a6028416e8c4d07ea213c1b184ad185a14dc0fd847502521c9a16eca8b094628cc5e980a10a32019463b8c870ade333c5968adb05da042c23e8c2d077e1b74396867f1b6609d40fc82bf139605640a48810853f1044601832b1aa20bec6cb87490b0e1adc1c84065990e0fc46268b2d15b6128c5198a8b00ca2dbc0be84d503e5019614f8065185a199456d8b2d111a1464269429f8bbe125a032c3f1189a199456d84a31466272c09582dd0a361794032888d18062dbc238829e85bb128c5198b2d15b6272c09583f1189a2a2c5e980a11ba205f45b786870642323c3548c8b0bbe072409f82dd0005) (ReplayFast.packedGroup 6 0x39ac1e5805907ce031416181af007e1f8442e86c91cfa46b4226805b19fe01142088d9c801306842cb815f076e06d414d822b0372031416185970f8217d488686d100f61f8400481af1bb21b9c2d68dc4836b165c0d0815f076e031416181b50373174c09185d0836b1b6492741af8456372a0afc6650cce01640af83cb07ba39ac72c87150b5a0e2424980611d2e104467f81af1b9506863328667198e189c0d0805902be0f0c65e8cbf0712124c38a85ad082232640308cd5195606be14d82a88343331c3138ccb0cce383418541918b7a106a0c6c0c501a633c4672826719d9062e062823c83130d946044181895e13f20b7c59d00c9059e697859d1a39051e0a38e6a82bf0f5c1e78cc682af0f34665414787923a2a09cc6ad006503163328667069608ec09c80c5027e125468a8c9d02de34e2062c34b047604e40628157194e051c581815e828f08ec0ab834b194e04e40628f75028e057e65081651995055e1a58139018a055c0af81471a92059c6d4415f8d221a4c68a81b902be2c0c6a44157869604e406286910d26058c0b4815703722c0c6874157869604e40b78163018a35940a3c6910d26199c5818190827300cc33281231ea1036e33280da818b08bc06286490c8a04e432686931082066209cc3ab0b6d041633385790d520982062c2e5057e1994333868f02720194062824f05ae013415d814705fa1d1c30e821d04ea026408285bd08a20d8c12d90751a95041617280c5027204120a3c2e50cca0314127813905ae0aec10481058cca31fc35482c0818b04e434886650d26199c34783410696393c6d782d7020a08bc11d83911bfa334401982ff02d235ac07081150fda031209dc60b032a3ab209cc66505ca04d60918464820b08d46ea40af8ce60ccc85c4059815e10fc0918058815f092402ccbb3038a2ab409a8af717322ecc33a805917260bb40828b8908e2142c3a0878f1d8e27dc6f98e0f0316092c5cb80af06c104d65cc81af087d041608281350646178c34381c9081104d65cc843f14ba2bdc5d9867500b22e4c55682ed04122eac2b781351706150c209828502722e2416e8408827315bc2388e26826b2e6421f8a5d175615bc556820915ee0bb45d98675020a01645c9827b0dda2e244fb847102661c9a082cb990209016655682db14ba04d409c843f041204ec204818d123a051c1b08389084201641ba4147923a119a09dc105027304d428b8685036904d65cc89f705b6297421f820915ee041448e8b83014228bc3a38741043a1d346d98409047e00cc1768dd102ea09f438e832d0919049e04f81a1143d047e270889c82371a0c3fa808b8e861ab4045890282330aac1bb81d7142d04062d78454813b055c0808b6508b1014e029809c8023014c008411780a6246a07ec0530f71038e21080de81bb1aa404d40d9923a2efa047c6af011d026e62d81230135035e09783248137311c5cc809a81a7034c135826d1c09034e6dc82691b790326349834c818b21c409f40bd9bc22c8205bc507090102ae0fc81d9015612dc15340a998a628e45ba8e891861023e04f8aeb06a9022e069838a810f2fec6228ad3115a2c92025ca3d147217c452040339f460086025832b0d3a021c22f803312da0fc4010828b027e0d7417880d701b202f40808cf9003e3ef47d7825d04ce3eda010c08b06561a740438519004200cc1f8845f1332012c4e789c307d215bc4278f3d15ae04d2019c32b010e117c4d9869d12c2012c04780a90bc63ce2010c40d006a00cc010847f077102a628c8667063a223488283a702fa0cd46c187ef081a00d40fa408f811e022c4e1408f810e26cc4d284710d3a0a2c195899912c2125c07387990d823b1c4c040879ee6274c5cc808705b60fa2043cf7313a62e644e18511092e1a744b0832b1332273c6c689a508fa03241058293045a051a025c04b05b63ce2025c9cf0116270c103849712da3dcc4e98087074e112c177804b05fa290c3a3821d0c8e247443d88af082e2662025c087074e25b404589c3139e125c412804a810f3dcc4e9808b139e270c2b78207010e04a434e828b04f626641f88135109e276422f4087892e3dcc4e9808b13020bb410b808712da270c10389cf05fa290c3a383630c3a08844cc8d5706ce26942e38990811b14bc15e404b80a6012a045cb991e71016602c8dc281132ac44f280a1148d019e0338071973204fc11c807103d204fc28c866700ba046c05f85690b160372038c22b0047193c32b82d503fa003c2d981950045014e0448b9900a6048c03880528113014c35386ad129101c6353892a80a702dc41d893b018a24945cc894501c6218402988e91102022c044808d11f21c0c10e86470bb609c2029c0b71076038c430893b01520314492866500a6022c0478089011a14644468881116a1f743ac821d0c86191c0388273072e1772071c0c5124a199402980a90116023c19384f1120e038c35d80fd09f213dc47484750a4a146447981c30401038e06289251732251449d808f011a1f4c07140c580a624ec05488c50faa1f4c36580c510c2045c07e88b511d21a1c18e40c5818a220208bc8ef110103f605b883b0116022434688f91101038e486894e818b02240468878816f1a74054c94f0d562462038c363011e0224046887b124a37241c388d4808734d469286211a85)))) (q (q (ReplayFast.packedGroup 6 0x34e433286670246091200ec667003a154444e803500be34b201ac667113a133400080c50c8a1a3c32583e10c6a12fc140401d818a19943478e311d16213431a8e9f0c4e048c6304011801a199c00086910cca19143258059023e3a6c7458011109a397444e809f00aa00741c68715028600d425f8d39012e04cc08c40118cce047c3328e8b109a0f3c44e8369024d003634885628013000433286671fb500060008007818a2022000c0070002011400680090c5236940b481388013003400380c500020b0c02480450012004401c86251d2500e634886650d26199c34786270c4236bc0708dfd1d5a04fc59080bd14ce30fc08a827f015a35ac70d86e902c6068c727842b1d4d004600680070002012402286290d221a4c3338da51a6a372c09f803f033605dc0788d60801b000402480450012199c0088df1001a34d409f803b033606cc6e5870b19fd003600680110cca0134749400d80120044000804900b2192433385970bf6003401d8d35007201bc745403b818a0b0c3328667027e02f40cd81b304ca011c67f40398cca199c0f38494802301143148007802222ec06280010586012402280090cca1a4c3338039052e0d341648481065a1ce41768dd722a21f8403d8007007a01047478da70cf21d043a68303242e363c68a8d9f19ce04fc05e81d3084900e606282c31be2364c02c80c50c921a4c1a6887f007201ec36786d1226a165416487cb0aae033c7008df908d210ac309854d0bf61e5a01cc6650cce00e401e8041007600fc68e8de719d236d40a0813f050e02f426881de8023031400082c300920114004866506861204008826500c2378c14c82c90e72375c10d807b007a016a030c665052e0b2439c8dd722a21f8410d807b000e00f40308d191a520e6c17f91b11a1d004606282c300c61a44349868f05961ce439a8dd722a2086c03d8007007a016c14b830700c234d469482ff002203846878d3b1106059a030c667027e47ac0d98cdd018e33d202dc66719d2020468e40478076028c10d4001800201241f680588003331c02280010c4e3342000c045008e018402d8c99014a00246578297198e03ec02486650cce0b1439f85950166083c0008411082a077c2248cc280031a4c062868f00b60124663804501f6011c64c8061014a00246578297058a1cdc8d6873f0b2a02cc1468ea1014e094421a800119aa330c2cb8d58816719943338eb9152a1044357846a814b1994132826903ee32ca02dccd1014a331c02d8cc3086a011c0228009195e0a5c07d80490cca199c3138ea1058a104439c842522da0d5c65f859d1e7d0296023866504ca0e6c66380450cce2c8464e8cd10c4e003c46e406d812a0a22024c009018a08f41db86650cce01240368cbd198e2b841ab8cbf0782332a036c04902ae331a024c04900da0f547454081836604fa036c049076e051c3328667071200246f880450d221a3c1ab849315c2255c67f81bf1b9501261a780478012062a022c0c51c5a32dc02280c51c5a32dc1618047009200cc718869d0209012602480578cce04fa024c0c51c5a32dc0048ddf0586011c3338d2500920ffc0628cf100ae1b248d68dd70d2219943498667033606f467e855d01d203bc1328e25082238a41ac8155063e109471a80d3087203f45778e20809303147168cb70012377c16180c51a4a011c3338033018200cc0628d25007a015c36490fb0d8e375c031819b00923554086813700be0314718405f899a01f2024c0c51a4a012458184a500fa38c2024c19b018a34940248d791eea043c07f83431c420a8c0e580110306045c71a8e05012a38f2023c0570d9246b406280471a4a05b47184047818a19943338ce7027e066c0368cf10076011c0528e250822017a036c667027e03143d481b3022a36640b18d5480af031433286670102389402b87e1043601ec6de8cf1007a349405e8ce7027e02cc02f4057818a01161ed8e30801b00240628cc71be238b46e582c300da3ea2004c009018a011471681af001a099c1f98e10801b031400480451d2608ac349868f001a057a022c045001208ac09d83f304ca06340b581a10cca199c0fc804d1a32435c02b81411b1e04540b18d4c834303140078665049e082463f86270c3238f415c8227006203143328667009a1ea4692416b818a38e46ea82671c3504ee11580c5008a0024349868f07e60a240af8e391baa386c01f829503e205ac39c86d7041a048c09d415f8cca03ce00782ba808b08ac0048cd1001e19940628cb7198e189c63f86930d1e32ac582800d87e60a22004c00919a2031400680450012165c349868f1d2603cc75685ad1cea13b40d0822b02bd03ce32486450bda03cc2d8400d808a00240da800d0b5a3a4c75680f381e608ac6ea40f38c420a6c332866701e60edc1e88e610712124c20882a91a1103ce01f862111760a6c3328ab71d3208243688c7f0b2a1abc188400d818a06d41618223008a00242cb86651d2639d443484ed034210dc2f683631ade20146ea803f1d321b1c364910d0a723cfc742805b0a12386c00680f310ce08320dac00919a1068627683e700b1057e1488dd500b600fc74c8e85138e4a7a022c009018a38e2004c22b008a03140048cb71c5a0f742cb8dbd04621b3c2c881b8808b031400486231c5900262cb81a10012186c3138e970b5a) (q (ReplayFast.packedGroup 6 0x2c9417688150e821d340858c2709ae05240578bd101ea2d9c19681d506420d34172833e809f320c35482db18fd01365158129026627645fd40498266208201cc5e90a3600e2023c20905f9000600080e2808b00046914043800238aa020c001084100fe00082e0807b0004066403b800235b201cc001211100d6000888c8063000434d402b82fa208200fc2e9005608dc174401d992e2df45738c83153232542b7873b0e8e08741778209011a32a200cc01d1a96146400f801904220854018803500e21b4c1fc806a806b007c00c8031006a019c40540358002007c00c85190b162234007801d040e0ce413b811a806300742cd401f84c6006200ecb99003301640918019003a169c3538b27138a2ff433780d70fea003c341401d8246016400e84eb1ea1007601b812300321a9c59389c508ca0bb4337800f05ca1a0c3fa87f30e861d3440a881d025228b440584cb03c230a200cc1230d7d001e2e28058800b0014359869d000d005e1b183670b8e0162006c45d00b1002600081cc800f0374004800718ae005c62140078012001c0068005188a2c541768a1b17d204cc16d8a7704120bec3a387490c3a1adc06c801186d604c4073400d800a00240038c4505b61acc53b8209162a0bb4629856f0066128c17a874706c6191c2e382b300b20d9c5df4009800a2e6462b4007958a0016353809a800300140048007001a1a4432486930cce004409f8a6707c600046bb83a3003a0a0c0f2806e8003000400680c50d1e18c400480070cca006471e8e651d2e3ab43138205047231fc2c08dd88033001c333800d018a1a3c31881950a5a08142718e39139a3a4a008c001000a003406286670d1e18c40038011094a0c2c0218ddd00de0dbc04180090cca0f8c22780e5003a01347568e390c423a4a008c001000a00241db8007001a031434886930d1e01f46a18d2d008608e41198d191a3a090c07040098002001400683e110d2001c34886450d26199c347864b00121294262807d03f6350c69780e1040a0042004c001000a00341f08869000e199c19882330301001600680010c921914002801f0011001600680c50d1e18c402c80070cca21a40028e7507823a4a003c00d018a1a3c3178007001a000433286490c8a199c74f81fb1a7208cc2d9804c800f003400086650c92191400c80071d3e001400fc2330b65006600680c50d1e18bc6b280c51c62003475186650c8a192c74f861b003e39bc26288690b3201940688018803f000474f866507c2397411c8dcf003e1604232401d801a19243228e8c8023166403240098012016400680c50d1e18c434886650cce00145298ead1c723a4c73084270c42053a006c0010472004400e800d0002031433286930cce1a3c018803500fa129401c83e11baa39842478abd17f608240378a6d010601b41b74039802200d403e8031003a003400080c50cca1a4c333868f0066133c55e8bfb0106375401c820900da12b201ace9f0063004401880c50cca1924322868f0c6a00d42db804c806b08cc000403180220074006800107c2007c01a80c50d1e18d4333848f006230346de86271b9500d6062868f0c6a00347128e590c4e2372018c6650cce123c2c08bfa803f031434786350cca38c40188dce802300740068001018a19943478011046638c46e78e9f003e0f8431a80319d163974313858118fd007e6fa8e9f0c92191473785b702dd004600e8001018a1a4c333868f00220a4400f8083006201bc4b3818d012a0dba018c01d00021a44349866701063c94018813f14ce339c028868f018a0a443228109085602540c684cb0fad007e34780c50d260044148801d001a000434886650c92199c070801f12ce08cc31a85fb057500460068033018a19943478035007600f40088d191a4a160431a8c7f0c4e34d2008c001009e024400e86910c8a199c673813f051e3c9401880110212158c037403d8002007434886930cce1a3c070828f03f636bc0b28d6a806b000400e86910c8a1a4c333868f006a03841478f2503f60d24141403b800200743338d2d051e07ec6cf81651ab500d60008233003a003406286910cca192432286670d1e0f8431a85b7015601942b4828f02cd007e0628d191a4a09b4001401d803e01640068001018a1a4433286930cce1a3c11c88a7053e0a44145805705e23464692826d0466007407083bd0971007e0068001018a1a4c333868f020608e48428085114e007c02a8291003a12b40c682b504b9007634780c50d260a44348866501c234646928d2d000616041368a82801b00340ea801d0d4e199c00080730cca048c01a8bfd138a2b54593812f02e61bd43a18e16806b1a44332866702461584122401d8d4e199c332801d02460cf200ec0c50d261a3c000800d0472040c04a82890cca38c46e78e1504ce048c542400d8cce003400e86a700220a9200ec6910d261a3c00e8057001e038200ec00d00230004062814b019100360068011003a199c00086910c8a1a4c325811d006a06c40fd84a1098601bc06d8e9a803b004433380010d221a4c14f83b7002204a40cd800d0cce0314332801d1f2e38c46d48e9b1d1603ec0e38439109a227404f812f03ba1c3c2ca846306d60baa01ccea71d3e39d4253807c8023015c008800d0cce007401c8f971d16213444e809f026621ca01cc057006b) (ReplayFast.packedGroup 6 0x14641d840d58132035434486571a4d035617280c70c160b5c04c80cf025a12cc049c065000215c417280c700f20af406b8065000215c417280c700f20c84203821f01b204cc40a82ed0e8e1d0428586470bae067c1f781030212042c06a8093033104ce03181318d5201ea096c07910ee04fc7e540f385ae0b9425982e310ee029416780bb0142036a067c2e511c5026603282d105c60b5c17282bf0042026447182d705ca01e40964099813200840328079003603cc12782c1006e06441048047023a007c1c787470e820d8c0528a61017208743d1846d003209d4298841709e50266010806500f204c4079824f058206441048047023a033c3a38363043a191c13a80990852164c000413180f2238c010812d8966082466f804680f301e434e839280f304c434e8079025a00ca098c129151e0d441a58632825b1aa4035812b00bd049e10484b2824709e403782f6823f0064082849c823b011c4248450806f019401b802081a334145cc8021002e034208dc2b119ee02fc04485670222036a02cc5cb00b104662778546822f13bc67c400589420012087c49f0009043624d8004821714f400241098a760012082c5130009040e288800481ff120c00240fd8d0a001207dc4cf067503e61f7841c81ef2e64010406d80ee0234199806c81eb0d9c02c40f1833a12ac53140ed8412091c177872d0eae1f3c43d826f03e61cac695848b01da05fc197881280df0bbc176806e801f1aac0078a2281df003c0c44021801e008200ec00f00390226007808881d3003c2c2404b801e012a019c00f006502de00780b681cb003c19440e3801e0e42070c00f08890376007845281b7003c1784065801e019206cc00f06b5035600780d481af003c18240d3801e2c12068c00f07bd033e007825a819b003c1b040cb801e1502064c00f073101e60078078818f003c0ca40c5801e080a060c00f12a102f60078be68173003c61940b5801e2c22059c00f16a502be0078c1e815b003c56040ab801e2eda054c00f15f5029e0078bba814b003c5ed40a3801e2f1204dc00f11a5025e00789fc812b003c51e4091801e2aa2047c00f154102360078afe8117003c5364087801e2a52042c00f1531020e0078c968103003c5ef407f801e30da03ec00f18e501ee0078b3a80ef003c6084073801e2d2a038c00f16f101be0078af280db003c5a7406b801e2b9a033c00f149d018e0078b3680c3003c4fa405f801e290202dc00f14e1015e0078a4680a3003c4f74001801e000464a86a905b63242027c1db102900ee40e812b03b5000600080570ea50006000803b009e00140a2805080af003c540804f000a014423e893d04520b4a028c00f00022dd4548873108660084104803b1502013c002851104821d2435b87470c3a24f4604835f0ea600445eb82df05a5013e0078731152210cc010820900022dd412087490d1a1d043d1803b150228e464a84ef02fa35c435080a909ea0c3425e403b8d3a2a02000c00f007628e400087528077003c01d8c6b16662a4402785970ea6003c64a86750e620c843438617173200f4010803317ae082449b812b01421d1c3a48dd1049a08743468175047e0eb40d5831b01ee0cb4797840f16521ce2027c00f007631ac599873106421a1c54880650ea62e6401e802100662f5c1048937025602843a387491ba2093430e86b702ea08fc544801106360d14604403b801e1aac64a40378b820162016c00f1c3a0fda013c00f058d006623e8004801f013c0078027005a084c00c85a501be1b6c1ec402d809e00640168027009e098c2488d4a805b2e64013c12306da003c027813504f60064013807705ca0b6c28c8633073605c409e8350804f121413c400f809e003c013803b0169009e027801902ba003c1ec851900a200ec40581ad03fe03e4129802d00ed003e0ae804f003200dc007804f070213242058695004e032c08a82ac801f09dc01b800f06721a0c3fa874304c6081c047403b8246084c01d804f003201d413b805100ee081c00783390d061fd416d808a809f013c109804f02460b6c232404f8d4e003c02d80571732013c35682631672345c1038a2f0d821fec2d4868280b7015c5cc8d6680af00dc34e8123103604fc02b80771b0e0c54001405782462474232404f91c6048c02740558a3600d2028c01f0031013e5cc86be809b118400240499a8a0012010c05115a600845b38c83145601345fd8133009e00140be847100921a84254404f86da013c21e8c26809f2b4c0268bfb00422d9c177845b13850136027804d0009013e569802116ce28ac019812b0e761d2434687410f460db4641817d10420c3435090a5184d0136569802116ce28ac019812b0e761d043a6836d05de320c0d68c27015e2c92010c02106da013c7ce8c7f05ca00cc569803b145604ac541868706423e7463f803d179a0284592881d0e921a340d581d50e821d341768c830cea0d34196830302ca2a3c043403b8d3a0db2010c36d00aa320c19f8511007611f4028891d077e2a0c5158bcd014201440108ad3009a000a02acc8300a228ac5fd804f0d522a0c63f891d179a02840198051145604b4288843d184e20d43cc86bd035607542b285250dee2c92026c04d00a31a746d040218a2204fc23e802100fe298405c822d0739008609f8a2b190600840948ad300b2))) (q (ReplayFast.packedGroup 6 0xc9c16d8079003a004c07e810300d200840068d6708da190422d804d000a0544013401d902a04ca009c60305b6004c01080770019004e16d81c1002608fc00080c720c900363a486b701ce359a005c31310ca42fa001c0030562000c005800d05b60362006c033000e000c00682ed0d3a0c9c16d80790002007407e81030216042403480e5004215bc40a87470e821d24323874d0a161a34236802d059e0cb41a683b303aa06940ba810d04aa0fbc06b8309115d0076001800d00f22054001800d00020fd434e82ed064e0b6c29280790e8e1d0432387a30e9a064c27b84f302ea18f431c8cb90bae3b8411f804b01de014c06b831b06862a3a006c2db0265000e0058079001a2e640108003000200741048b19005e02a41b58041802e0232017c079001a2e6401080030066007402387410e9a1d1c323800b0002082458c8363005e12940ac825f0ade001c17681490a162f44236846f065a132c0208a61015501062b780170c6604fc2f682e71f15007600680330016000c000802f04be2e64010856f0a4a001c03c8a6300ce0bb440a87410f461d342858f8317a211b42378103065a022c2658293003900be001800d173200840058079005e042405a80a700b60bb4521801706d602f2017c041001a2e64010856f0006002c2928079005e02d407280a700b60bb41fa8a430f8a005c062402f80060034005800700f214fc34e8117008a019c40a8741001601e4003800d000614fc34e8117008a298c1fa8085173200842b785250f46180c65c819309e6370411f808b08da01940178519061e0eba022cb990042082458c8363054204fc0668d810c6615540ad83ed047203c2020c003001a2e6401086170016001c03c80350e8e1d043a28647190a0094084803f013602a453180ed00e5009605a805b00fe0094059403f973200841fa801b8b7631c2001c00d001601e46828001000602b408483f50d3a341406889150112107c3be87830f261af4731801b0355000e019800d011e000403580570006131c0208090800712940ac8033011e0524005800d00020344682852500f2245404486f711b214642f3829300063c6c78c83f509320076116810c8037075454788d8801b238c00580d900361a740198007001604cc03c88150e82200c0068045105a0cb43a682ed17a21e8c3a38647065a14940008f81003a030401f8082808b20543a4868d03aa03642598a7b059d00b60388bd100fd003603c88150e8e190c3a0815d01b212cc16780d7014212d46e88103021205d4022808300fe00b46b383d90032003407c810c807f01fc08483f5032621646b3839500c9007633a86a50d520c0406380b9043215cc6cd401b91c600840058079003603642598209008e1d1c3a4861d0d6e00442428d668037006c19086870042002c003803300f2036425982cf0412011c05087470e92093430e868d0d6e08fc00881ab035200bc6b381750bce423400186550cbe0bcc0db80c302c200fc09081631d69006e010800b00f21a7400d801d03de01aa00ec0350e8e1d2406c84b3059e035c10e868d014236cc18481a88037001c005869d02ba008403c88e3006a006c3a3874901b212cc16780d70c3a087434686b7014236cc104817d035600441d68109003a07546b385e716d605843f8401d89660b3c06c80a10066433405d842b000647ac0b08f131e8e187c05b401b9042035a005c69d123a04cc00e800700f2006c19380090562002c01a834d0e920754167829d01ad006e00e852500f2024c02a88e3003601e416780d7095211c47948d668127238c00085e5004215bc34b801d000e00cc03c82ed102a049c3a084b310a2010c04186750126142c16e807788e2359a021c0590c46189400f813f1f7d00762928007006603f4084803901ca010c34b85e10bca0084000801d00d60214041807b019601fc17680fb195201dc00f8058803b000407e80390212238c00e80938ade01e4038832d069a075440a80930e8e1a7c1f78890812720540938749059e2c6434681ab06c60f4a038c6a911c60fec05c40458e9a074435480b8808703f428d8045100100d603782f8801700e47c0800a806312cc05080d8804701e439d80d6803b1aa4031401b859e3a0406b4007800e08bc1a0834b12e2006c34a81990aa616e422785648037006c11d822f05ca008c1a382d7003a0b8c0198043006202ec28c80cf01b6038401680e880370d044b8822f000e0b5c17280790cfa06641d589771b5a100418b801a803b146c1d8401b8042007447180010966134c06b400785ae0b9404c80d500e2001c067801b0965001e032851b006a001c092837d20ea1c5c35c401b85ca036416b80d500e2026404e82e50036024c343804301b60284167409385ca019403c8001018e15c415e80d680e30b9416b84b300ca087c06a80990036179400082e50ae201c44718065043e04c403280010ae20b9406385e50d2a01e440a82ed0e8e1d04285864708da175c1f78093009a11c40cf80aa81271a24049407185ca00cc03c88bb1ace018c40a82ed1c3a1d0428580b901e611c4084401b8036019417280790a3215d400388bb010619c401a85e50002031c052857100c6205417687470e82142c323846d0bae067c1f7804d0216066201ac2e505ae021c45d806500f200d40388001018e15c415e40d581aa) (q (ReplayFast.packedGroup 5 0x16448e88bb01a62c6400040178066002c0068009006e19f40bd85210a321a5401083c72182016404380c9012a22ec03180b101490026004800d0042007400a801d004206140008bc300de214200acbc31a960824009c2db08e500260048015002e0f1a004c00d0042004c004869d08e62f0c000806f1951004e019800d0042002c00b8929002604ac5e14017801a002c089401388e62f0c00984dc801b2e64002400b88f60014005837b081613245af8259020a15dc02e800d20f233ac1d08118801b04543d6814c8017001400581cf001a202c49a8695020a05e408c400d801611ec07581971e4e3832005c00b00ea0014032800305ca00cc2398bc3003e001423d800d025624a2006c021023a011c1b18747080a191c08285010bda13740cf8000801701d401080650ada11ec0048d7d034e0d8c094869d00160004047805700d6024406e81068017047423940098dda001e34e83c6800b352c001c0790066001c00180090d3a0034000801d004e008c196801b0206001441681d5001600ac0ba804f0059002e00b8031007600a40ba810e800b00cc00180090d3a003400e80270046006c081800100f200d43a08749190a1a3435b800b00da21bc01280ff009a0544002401b800601e4004869d001a007401980070002006c013402d807a04ca011c027003a1a7400680090006001c0198079005e00e401687470e821d24323874d0d1a008c190882d03aa06ac0d2801702ea0bb45e8831901c20f1453440398006122401c403d9732008405480e31b1a010458c4039803a1a74006800900620074004869d004e00340018033005605d46e88132805f009c00e80010d3a00340048003000e00cc0178103076900be03c801b805a1b0400d80810152036417686751732008405f856f0a6a02aa00dc7470c8e0fd40178b9900360082017c7490d1a01e401881ab03aa159a016c81d05fa01ec07186a91732018a015c1030092036c08885648047009c00e869d001a01e4011802b00e5008e01380010d3a0034003803f00461d04642831301ad009e34e8003023500760018cf6802f019c05080a8802703d4688400d801201e44ed8915001a025c00082cf173200841048b1906d6005c454400d8002245400489db000e01e400680610d0e0c84203803d00a2008404a82ed008632a2006c05f059e134c07b400980121a7416d82ce8013002400180be801714640018079009205d451a81a480130ac40038079001a002c40a82f900260024054401380de0ac2005c2b10e921a343a08c85064e0b6c03c80d90072002407e800b01ad003615882db00f200343a0801c801b104401980030562) (ReplayFast.packedGroup 3 0x31a962474003800b000a004c5cc800102020024010856f0d56027c05780a305da35fc4aa81050032047c0a98404800f001c0028521001203945cc8021000215bc0098bc30412048c037874106fe0bd2005cbc30066000c002800900fe01f402f818700f50016001889d001600140978032800b000c5e1800500060044001800d000e01bc002889d01ee0054007400d800a24740028003113a2f0c26e810105da2e6400680208023247426e4007800e037a006c015001a003e1b582fb1b2e1d2435b8010801b003c152400b80062f0a004c00905b60012004c00b001a002423d8017031e0d8c66b81290042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39236 : (runProg 6 (evenMask 217) (s39236,get4 s39236 0) p39236).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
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
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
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
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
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
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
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
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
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
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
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
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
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
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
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
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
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
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h64 h79 h84 h92 h96 h104 h108 h116 h117 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u96 (R u92 (R u84 Z1425 84) 92) 96)
  have u90 := (R u96 (R u92 (R u84 Z1431 84) 92) 96)
  have u76 := (R u96 (R u92 (R u84 Z1437 84) 92) 96)
  have u124 := (R u96 (R u92 (R u84 Z1438 84) 92) 96)
  have u32 := (R u96 Z1606 96)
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
  have good : Claims4 f s39236 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3875,Z7428,(R u1 Z3 1)⟩,⟨(R u65 Z853 65),Z5012,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1897,Z5780,Z1897,Z1897⟩,⟨Z2848,Z6446,Z2848,Z2848⟩⟩,⟨⟨(R u84 Z179 84),(R (R Z4307 u90 90) u124 124),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1112,(R Z5299 u117 117),Z1112,Z1112⟩,⟨(R u121 Z2119 121),(R Z5861 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u64 Z3088 64),(R Z6660 u108 108),(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4635 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1363 u28 28),(R (R Z5472 u91 91) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2334,(R Z6084 u104 104),Z2334,Z2334⟩,⟨Z3454,Z6893,Z3454,Z3454⟩⟩,⟨⟨Z618,(R (R (R Z4811 u76 76) u91 91) u124 124),Z618,Z618⟩,⟨Z1752,Z5660,Z1752,Z1752⟩,⟨Z2576,Z6268,Z2576,Z2576⟩,⟨Z3677,Z7037,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4028 u76 76),(R Z7520 u116 116),(R u65 Z23 65)⟩,⟨Z943,(R Z5038 u117 117),Z943,Z943⟩,⟨Z1955,(R Z5801 u127 127),Z1955,Z1955⟩,⟨Z2888,Z6498,Z2888,Z2888⟩⟩,⟨⟨Z267,Z4388,Z267,Z267⟩,⟨(R u7 Z1145 7),(R (R (R Z5325 u90 90) u91 91) u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2187,Z5962,Z2187,Z2187⟩,⟨(R u64 Z3221 64),(R (R Z6696 u108 108) u116 116),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4684,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u126 (R u96 Z1530 96) 126),(R (R Z5495 u91 91) u117 117),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R u126 Z2393 126),Z6122,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3506,Z6918,Z3506,Z3506⟩⟩,⟨⟨Z657,(R Z4863 u76 76),Z657,Z657⟩,⟨Z1796,(R Z5697 u127 127),Z1796,Z1796⟩,⟨Z2634,Z6324,Z2634,Z2634⟩,⟨Z3729,Z7071,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4191 u90 90),Z7675,(R u1 Z39 1)⟩,⟨Z1025,(R (R Z5056 u124 124) u127 127),Z1025,Z1025⟩,⟨(R u7 Z1993 7),(R Z5822 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2947 57),Z6572,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4509 u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1198,(R (R Z5388 u90 90) u124 124),Z1198,Z1198⟩,⟨(R Z2237 u108 108),Z6004,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3325,Z6758,Z3325,Z3325⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4720 u117 117) u127 127),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u96 (R u92 Z1637 92) 96),(R Z5530 u124 124),(R u96 (R u92 Z1637 92) 96),(R u96 (R u92 Z1637 92) 96)⟩,⟨Z2438,(R Z6164 u116 116),Z2438,Z2438⟩,⟨Z3563,(R Z6955 u108 108),Z3563,Z3563⟩⟩,⟨⟨(R u7 Z707 7),(R Z4891 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1823,(R Z5731 u127 127),Z1823,Z1823⟩,⟨Z2669,Z6368,Z2669,Z2669⟩,⟨Z3793,Z7146,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4247 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1074 u117 117),Z5260,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2047,Z5840,Z2047,Z2047⟩,⟨(R u121 Z2963 121),(R Z6622 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4567,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1224,(R (R (R Z5414 u90 90) u117 117) u127 127),Z1224,Z1224⟩,⟨Z2256,Z6040,Z2256,Z2256⟩,⟨Z3385,(R Z6864 u104 104),Z3385,Z3385⟩⟩,⟨⟨Z550,(R (R Z4749 u76 76) u124 124),Z550,Z550⟩,⟨(R u65 Z1704 65),(R Z5568 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2501 u104 104) u108 108) u128 128),(R Z6214 u104 104),(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R (R Z2501 u104 104) u108 108) u128 128)⟩,⟨Z3610,Z6983,Z3610,Z3610⟩⟩,⟨⟨(R Z783 u32 32),(R Z4947 u90 90),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1848,Z5754,Z1848,Z1848⟩,⟨(R u126 Z2812 126),Z6408,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3825,(R (R Z7288 u108 108) u116 116),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z3974 u76 76),Z7501,(R u1 Z7 1)⟩,⟨Z882,Z5018,Z882,Z882⟩,⟨(R Z1920 u117 117),(R (R Z5784 u117 117) u124 124),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2858,Z6460,Z2858,Z2858⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4312 u90 90) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1124,Z5304,Z1124,Z1124⟩,⟨(R u121 Z2126 121),(R (R Z5865 u117 117) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3197 126),Z6672,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4644 u124 124),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1461,(R (R Z5479 u91 91) u124 124),Z1461,Z1461⟩,⟨Z2344,(R Z6094 u116 116),Z2344,Z2344⟩,⟨Z3469,(R Z6897 u108 108),Z3469,Z3469⟩⟩,⟨⟨Z625,(R (R Z4825 u76 76) u127 127),Z625,Z625⟩,⟨Z1759,(R Z5670 u124 124),Z1759,Z1759⟩,⟨(R (R Z2586 u54 54) u58 58),Z6284,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3691,Z7047,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4046 u76 76) u127 127),Z7612,(R u65 Z27 65)⟩,⟨(R u84 Z997 84),Z5044,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1972 u104 104),(R Z5806 u127 127),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u64 Z2898 64),Z6510,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨Z271,Z4399,Z271,Z271⟩,⟨(R u71 Z1158 71),(R (R Z5338 u90 90) u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2196,Z5972,Z2196,Z2196⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z6704 u116 116),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z440,(R Z4690 u127 127),Z440,Z440⟩,⟨(R u126 (R u96 Z1542 96) 126),(R (R Z5499 u91 91) u117 117),(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨Z2404,Z6134,Z2404,Z2404⟩,⟨Z3522,Z6923,Z3522,Z3522⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4869 u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1805,(R Z5701 u127 127),Z1805,Z1805⟩,⟨Z2656,(R Z6334 u108 108),Z2656,Z2656⟩,⟨Z3738,(R Z7078 u108 108),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4200,Z7822,(R u1 Z43 1)⟩,⟨Z1038,(R (R Z5207 u90 90) u127 127),Z1038,Z1038⟩,⟨(R u71 Z2016 71),(R Z5828 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2951 121),(R Z6588 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z310 7),Z4531,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1207 u20 20) u32 32),(R (R Z5399 u90 90) u117 117),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2241,(R Z6012 u104 104),Z2241,Z2241⟩,⟨Z3352,Z6772,Z3352,Z3352⟩⟩,⟨⟨Z503,(R Z4727 u127 127),Z503,Z503⟩,⟨(R u96 (R u92 Z1644 92) 96),(R Z5538 u117 117),(R u96 (R u92 Z1644 92) 96),(R u96 (R u92 Z1644 92) 96)⟩,⟨(R (R Z2452 u79 79) u127 127),Z6174,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3569,Z6959,Z3569,Z3569⟩⟩,⟨⟨(R u7 Z716 7),(R Z4895 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1827,Z5738,Z1827,Z1827⟩,⟨Z2677,Z6380,Z2677,Z2677⟩,⟨Z3800,(R (R Z7168 u108 108) u116 116),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4260 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1079,Z5270,Z1079,Z1079⟩,⟨Z2055,(R Z5846 u127 127),Z2055,Z2055⟩,⟨(R u57 Z3019 57),Z6632,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4583 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u96 Z1228 96),(R Z5423 u91 91),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2261,Z6050,Z2261,Z2261⟩,⟨Z3413,Z6868,Z3413,Z3413⟩⟩,⟨⟨Z557,(R Z4777 u76 76),Z557,Z557⟩,⟨Z1726,(R Z5576 u127 127),Z1726,Z1726⟩,⟨(R (R (R Z2506 u104 104) u108 108) u128 128),Z6224,(R (R (R Z2506 u104 104) u108 108) u128 128),(R (R (R Z2506 u104 104) u108 108) u128 128)⟩,⟨Z3642,(R Z6990 u116 116),Z3642,Z3642⟩⟩,⟨⟨(R u96 Z804 96),(R Z4956 u91 91),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5766 u124 124),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u126 Z2818 126),Z6420,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3837,Z7300,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z3988 u76 76) u90 90),(R Z7507 u104 104),(R u1 Z14 1)⟩,⟨(R u84 Z894 84),Z5022,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1924,(R (R Z5788 u124 124) u127 127),Z1924,Z1924⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6474 u104 104),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4340 u91 91),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1128,(R (R Z5308 u117 117) u124 124),Z1128,Z1128⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5869 u117 117) u124 124),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 Z3205 126),(R Z6680 u104 104),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4659 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1475,(R (R Z5484 u91 91) u117 117),Z1475,Z1475⟩,⟨(R u126 Z2377 126),Z6104,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3488,Z6901,Z3488,Z3488⟩⟩,⟨⟨(R Z646 u79 79),(R (R Z4847 u76 76) u124 124),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1764,(R Z5679 u127 127),Z1764,Z1764⟩,⟨(R Z2610 u116 116),Z6296,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3708,Z7055,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4068,Z7636,(R u65 Z31 65)⟩,⟨(R u84 Z1002 84),Z5048,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1976 u104 104),(R (R Z5812 u117 117) u124 124),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z6518 u108 108),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨Z292,Z4411,Z292,Z292⟩,⟨(R u71 Z1167 71),(R (R Z5371 u90 90) u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2212,Z5980,Z2212,Z2212⟩,⟨(R u64 (R u62 Z3278 62) 64),Z6713,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z457,(R Z4704 u124 124),Z457,Z457⟩,⟨Z1565,(R (R Z5503 u91 91) u117 117),Z1565,Z1565⟩,⟨Z2413,Z6144,Z2413,Z2413⟩,⟨Z3533,Z6934,Z3533,Z3533⟩⟩,⟨⟨Z683,(R (R Z4875 u76 76) u127 127),Z683,Z683⟩,⟨Z1815,(R Z5706 u127 127),Z1815,Z1815⟩,⟨(R Z2660 u116 116),(R Z6344 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3763,Z7095,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4216,(R Z7842 u116 116),(R u65 Z63 65)⟩,⟨Z1047,(R (R Z5221 u91 91) u127 127),Z1047,Z1047⟩,⟨(R u71 Z2022 71),(R Z5832 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2955 121),(R Z6596 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4544,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u96 (R u84 Z1213 84) 96),(R Z5405 u90 90),(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,⟨Z2248,(R Z6022 u116 116),Z2248,Z2248⟩,⟨Z3359,Z6817,Z3359,Z3359⟩⟩,⟨⟨Z518,(R (R Z4732 u124 124) u127 127),Z518,Z518⟩,⟨(R u1 Z1663 1),Z5551,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2461,Z6184,Z2461,Z2461⟩,⟨Z3575,Z6974,Z3575,Z3575⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4900 u76 76) u117 117) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1831,Z5744,Z1831,Z1831⟩,⟨(R Z2689 u20 20),Z6390,(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z3806,Z7190,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4276 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5283 u124 124),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u57 Z2089 57),(R Z5851 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3029 57),(R Z6640 u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4607 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1248 57),(R Z5428 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2310,Z6058,Z2310,Z2310⟩,⟨Z3428,Z6884,Z3428,Z3428⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4789 u76 76) u90 90),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1739,(R Z5580 u127 127),Z1739,Z1739⟩,⟨(R u57 Z2518 57),Z6236,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3649,Z7016,Z3649,Z3649⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4965 u91 91) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1874,Z5771,Z1874,Z1874⟩,⟨Z2827,(R Z6430 u104 104),Z2827,Z2827⟩,⟨Z3854,Z7320,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4008 u76 76),Z7511,(R u1 Z18 1)⟩,⟨Z917,Z5029,Z917,Z917⟩,⟨Z1937,(R Z5795 u127 127),Z1937,Z1937⟩,⟨Z2884,Z6484,Z2884,Z2884⟩⟩,⟨⟨Z247,(R Z4360 u91 91),Z247,Z247⟩,⟨(R u7 Z1137 7),(R (R Z5312 u124 124) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2171,Z5954,Z2171,Z2171⟩,⟨(R u126 Z3209 126),(R Z6688 u104 104),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4667 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1496,(R (R Z5490 u91 91) u117 117),Z1496,Z1496⟩,⟨(R u126 Z2386 126),Z6114,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3500,Z6909,Z3500,Z3500⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4857 u76 76) u124 124),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1787,(R Z5692 u127 127),Z1787,Z1787⟩,⟨Z2619,Z6306,Z2619,Z2619⟩,⟨Z3715,Z7062,Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z35,Z4111,Z7642,Z35⟩,⟨(R u92 (R u84 Z1010 84) 92),(R (R Z5052 u117 117) u124 124),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R u7 Z1986 7),Z5817,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2940 57),(R Z6526 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z296,Z4472,Z296,Z296⟩,⟨(R u71 Z1174 71),(R Z5377 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2230,Z5988,Z2230,Z2230⟩,⟨Z3320,Z6725,Z3320,Z3320⟩⟩,⟨⟨Z473,(R Z4712 u117 117),Z473,Z473⟩,⟨(R Z1577 u32 32),(R (R Z5507 u91 91) u127 127),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2427,(R Z6154 u108 108),Z2427,Z2427⟩,⟨Z3547,Z6947,Z3547,Z3547⟩⟩,⟨⟨Z701,(R Z4886 u76 76),Z701,Z701⟩,⟨Z1819,(R Z5716 u127 127),Z1819,Z1819⟩,⟨(R Z2664 u116 116),Z6354,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3780,(R Z7114 u108 108),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4228,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1060,(R Z5231 u117 117),Z1060,Z1060⟩,⟨Z2036,(R Z5836 u127 127),Z2036,Z2036⟩,⟨(R u121 Z2959 121),(R Z6610 u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4551 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1220 84),(R Z5409 u90 90),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2252,Z6030,Z2252,Z2252⟩,⟨Z3378,Z6856,Z3378,Z3378⟩⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u91 91),(R Z4742 u76 76),(R (R (R Z544 u76 76) u79 79) u91 91),(R (R (R Z544 u76 76) u79 79) u91 91)⟩,⟨(R u65 Z1692 65),Z5561,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u64 Z2471 64),Z6200,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3594,(R Z6978 u108 108),Z3594,Z3594⟩⟩,⟨⟨Z771,Z4929,Z771,Z771⟩,⟨Z1835,(R (R Z5749 u117 117) u127 127),Z1835,Z1835⟩,⟨(R (R Z2741 u54 54) u61 61),Z6398,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3821,Z7232,Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4299 u90 90) u117 117),Z163,Z163⟩,⟨Z1105,(R Z5291 u127 127),Z1105,Z1105⟩,⟨(R u57 Z2102 57),(R Z5856 u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3033 57),Z6650,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4630,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5453 u91 91) u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6076,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3443,Z6888,Z3443,Z3443⟩⟩,⟨⟨Z603,(R (R Z4794 u76 76) u90 90),Z603,Z603⟩,⟨Z1746,(R Z5584 u124 124),Z1746,Z1746⟩,⟨(R u121 Z2548 121),Z6250,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3670,(R Z7025 u116 116),Z3670,Z3670⟩⟩,⟨⟨(R u65 Z845 65),(R Z5001 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1888,Z5776,Z1888,Z1888⟩,⟨Z2839,Z6438,Z2839,Z2839⟩,⟨Z3862,Z7336,Z3862,Z3862⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3880,(R Z7430 u108 108),(R u1 Z4 1)⟩,⟨(R u65 Z856 65),Z5015,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1899,(R Z5781 u124 124),Z1899,Z1899⟩,⟨Z2849,Z6448,Z2849,Z2849⟩⟩,⟨⟨(R u84 Z186 84),(R (R Z4308 u90 90) u124 124),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1114,(R Z5301 u124 124),Z1114,Z1114⟩,⟨(R u121 Z2121 121),(R (R Z5862 u124 124) u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z3095 u28 28) u58 58),Z6664,(R (R Z3095 u28 28) u58 58),(R (R Z3095 u28 28) u58 58)⟩⟩,⟨⟨(R u71 Z365 71),Z4639,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1364 u28 28),(R Z5473 u91 91),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2336,(R Z6088 u108 108),Z2336,Z2336⟩,⟨Z3455,Z6894,Z3455,Z3455⟩⟩,⟨⟨Z620,(R (R (R Z4812 u76 76) u91 91) u127 127),Z620,Z620⟩,⟨Z1753,(R Z5661 u124 124),Z1753,Z1753⟩,⟨(R (R Z2581 u54 54) u58 58),Z6272,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3679,Z7038,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4036 u76 76) u117 117),(R Z7566 u116 116),(R u65 Z24 65)⟩,⟨(R u84 Z947 84),(R Z5040 u124 124),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1956,Z5802,Z1956,Z1956⟩,⟨(R u64 Z2895 64),Z6500,(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨Z268,Z4390,Z268,Z268⟩,⟨(R u7 Z1146 7),(R (R (R Z5326 u90 90) u91 91) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2188 u108 108),Z5964,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3231,(R Z6698 u108 108),Z3231,Z3231⟩⟩,⟨⟨(R u65 Z430 65),(R Z4686 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u126 Z1535 126),(R Z5496 u91 91),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2394 126),Z6124,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3517,Z6919,Z3517,Z3517⟩⟩,⟨⟨Z663,(R Z4865 u76 76),Z663,Z663⟩,⟨Z1797,(R Z5698 u117 117),Z1797,Z1797⟩,⟨Z2651,Z6328,Z2651,Z2651⟩,⟨Z3733,Z7073,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4192 u90 90),(R Z7804 u108 108),(R u1 Z40 1)⟩,⟨Z1027,(R Z5201 u90 90),Z1027,Z1027⟩,⟨(R u7 Z1995 7),Z5825,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6576,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4510 u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R Z5389 u90 90) u127 127),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R Z2238 u108 108),Z6006,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3326,(R Z6760 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R Z491 u90 90),(R Z4721 u124 124),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u96 (R u92 Z1638 92) 96),(R Z5531 u127 127),(R u96 (R u92 Z1638 92) 96),(R u96 (R u92 Z1638 92) 96)⟩,⟨(R Z2449 u79 79),Z6166,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3564,Z6956,Z3564,Z3564⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4892 u76 76) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1824,(R Z5734 u117 117),Z1824,Z1824⟩,⟨Z2671,Z6370,Z2671,Z2671⟩,⟨Z3794,(R Z7147 u104 104),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4248 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1075 u117 117),(R Z5266 u124 124),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2052,(R Z5841 u124 124),Z2052,Z2052⟩,⟨(R u121 Z2964 121),(R Z6624 u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4575 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u96 (R u84 Z1225 84) 96),(R (R Z5415 u90 90) u124 124),(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨Z2258,Z6044,Z2258,Z2258⟩,⟨Z3386,(R Z6865 u108 108),Z3386,Z3386⟩⟩,⟨⟨Z551,(R (R Z4750 u76 76) u127 127),Z551,Z551⟩,⟨Z1712,(R Z5571 u127 127),Z1712,Z1712⟩,⟨(R (R Z2503 u108 108) u128 128),(R Z6216 u104 104),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3613,Z6986,Z3613,Z3613⟩⟩,⟨⟨(R u96 Z798 96),(R Z4949 u90 90),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),Z5756,(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨(R u126 Z2813 126),Z6414,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3830,Z7293,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z3976 u76 76),Z7503,(R u1 Z10 1)⟩,⟨(R Z885 u20 20),(R Z5019 u124 124),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1921 u117 117),(R (R Z5785 u117 117) u127 127),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6464,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4313 u91 91),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1125,(R Z5305 u124 124),Z1125,Z1125⟩,⟨(R u121 Z2128 121),(R Z5866 u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3198 126),(R (R Z6674 u104 104) u108 108),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z387,(R Z4646 u127 127),Z387,Z387⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5480 u91 91) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2345,(R Z6096 u116 116),Z2345,Z2345⟩,⟨Z3471,Z6898,Z3471,Z3471⟩⟩,⟨⟨Z631,(R Z4839 u76 76),Z631,Z631⟩,⟨Z1761,(R Z5671 u127 127),Z1761,Z1761⟩,⟨Z2605,(R Z6288 u116 116),Z2605,Z2605⟩,⟨Z3694,(R Z7048 u104 104),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4056,(R Z7621 u116 116),(R u65 Z28 65)⟩,⟨(R u92 (R u84 Z998 84) 92),(R Z5045 u124 124),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R Z1973 u104 104),Z5808,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2908,Z6512,Z2908,Z2908⟩⟩,⟨⟨Z272,Z4404,Z272,Z272⟩,⟨(R u71 Z1161 71),(R (R Z5339 u90 90) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2198,Z5974,Z2198,Z2198⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6708,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z452,(R Z4691 u127 127),Z452,Z452⟩,⟨(R u126 Z1546 126),(R Z5500 u91 91),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2407,Z6136,Z2407,Z2407⟩,⟨Z3527,Z6925,Z3527,Z3527⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4871 u76 76),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1808,(R (R Z5703 u117 117) u124 124),Z1808,Z1808⟩,⟨Z2657,Z6338,Z2657,Z2657⟩,⟨Z3739,Z7083,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4207,(R (R Z7823 u104 104) u108 108),(R u1 Z44 1)⟩,⟨Z1041,(R Z5214 u91 91),Z1041,Z1041⟩,⟨(R u71 Z2018 71),Z5829,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2952 121),Z6590,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4539 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1208 u20 20) u32 32),(R (R Z5401 u90 90) u124 124),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨Z2243,(R Z6014 u108 108),Z2243,Z2243⟩,⟨Z3353,Z6794,Z3353,Z3353⟩⟩,⟨⟨Z514,(R Z4728 u127 127),Z514,Z514⟩,⟨(R u96 (R u92 Z1649 92) 96),(R Z5540 u124 124),(R u96 (R u92 Z1649 92) 96),(R u96 (R u92 Z1649 92) 96)⟩,⟨(R (R Z2453 u79 79) u127 127),Z6176,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3570,Z6965,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4896 u76 76) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1828,Z5740,Z1828,Z1828⟩,⟨Z2678,(R Z6382 u104 104),Z2678,Z2678⟩,⟨Z3801,(R Z7172 u116 116),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4271 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1082,Z5274,Z1082,Z1082⟩,⟨Z2056,(R (R Z5848 u117 117) u124 124),Z2056,Z2056⟩,⟨(R u57 Z3020 57),(R Z6634 u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4584 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1235,(R Z5424 u91 91),Z1235,Z1235⟩,⟨Z2262,Z6052,Z2262,Z2262⟩,⟨Z3422,(R (R Z6874 u104 104) u108 108),Z3422,Z3422⟩⟩,⟨⟨Z559,(R Z4778 u76 76),Z559,Z559⟩,⟨Z1729,(R Z5577 u117 117),Z1729,Z1729⟩,⟨Z2507,(R Z6226 u116 116),Z2507,Z2507⟩,⟨Z3644,Z7003,Z3644,Z3644⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R Z4959 u91 91),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),(R Z5767 u127 127),(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨(R Z2821 u117 117),Z6422,(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z3839,Z7301,Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3992 u76 76) u91 91),(R Z7508 u108 108),(R u1 Z15 1)⟩,⟨(R u84 Z903 84),Z5026,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1925,Z5790,Z1925,Z1925⟩,⟨(R Z2876 u127 127),(R Z6476 u104 104),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4344 u91 91),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1129,(R (R Z5309 u117 117) u127 127),Z1129,Z1129⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5870 u117 117) u127 127),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 Z3206 126),(R (R Z6682 u104 104) u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4660 u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1484,(R Z5485 u91 91),Z1484,Z1484⟩,⟨(R u126 Z2380 126),Z6108,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3489,Z6903,Z3489,Z3489⟩⟩,⟨⟨(R Z647 u79 79),(R (R Z4848 u76 76) u127 127),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1765,(R Z5685 u124 124),Z1765,Z1765⟩,⟨Z2611,Z6298,Z2611,Z2611⟩,⟨Z3710,Z7056,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4082,Z7637,(R u65 Z32 65)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R Z5049 u124 124),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨Z1977,(R Z5814 u124 124),Z1977,Z1977⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z6520 u108 108),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z293,Z4412,Z293,Z293⟩,⟨(R u71 Z1169 71),(R (R Z5372 u90 90) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2213,Z5982,Z2213,Z2213⟩,⟨Z3317,Z6714,Z3317,Z3317⟩⟩,⟨⟨Z459,(R Z4707 u127 127),Z459,Z459⟩,⟨Z1566,(R (R (R Z5504 u91 91) u117 117) u124 124),Z1566,Z1566⟩,⟨Z2423,Z6148,Z2423,Z2423⟩,⟨Z3534,Z6937,Z3534,Z3534⟩⟩,⟨⟨Z689,(R (R Z4881 u76 76) u124 124),Z689,Z689⟩,⟨Z1816,(R (R Z5707 u124 124) u127 127),Z1816,Z1816⟩,⟨(R Z2661 u116 116),Z6348,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3775,Z7107,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4220,(R (R (R Z7844 u104 104) u108 108) u116 116),(R u65 Z64 65)⟩,⟨Z1049,Z5223,Z1049,Z1049⟩,⟨(R u71 Z2023 71),(R (R Z5833 u117 117) u124 124),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2956 121),Z6600,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4545 u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1215 84),(R (R Z5406 u90 90) u124 124),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2249,(R Z6024 u116 116),Z2249,Z2249⟩,⟨Z3372,Z6818,Z3372,Z3372⟩⟩,⟨⟨Z519,(R (R Z4736 u76 76) u91 91),Z519,Z519⟩,⟨(R u1 Z1668 1),(R Z5557 u124 124),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u64 Z2462 64),Z6188,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3589,Z6975,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4901 u76 76) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1832,(R Z5745 u124 124),Z1832,Z1832⟩,⟨(R Z2691 u20 20),Z6392,(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z3808,Z7203,Z3808,Z3808⟩⟩⟩,⟨⟨⟨Z141,(R Z4283 u90 90),Z141,Z141⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5284 u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u57 Z2093 57),(R (R Z5852 u124 124) u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3030 57),Z6644,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4615 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1279 121),(R (R Z5429 u91 91) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6060,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3430,Z6885,Z3430,Z3430⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4790 u76 76) u90 90),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1740,(R Z5581 u117 117),Z1740,Z1740⟩,⟨(R u121 Z2535 121),Z6240,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3651,(R Z7022 u104 104),Z3651,Z3651⟩⟩,⟨⟨(R u1 Z823 1),Z4969,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1876,(R Z5772 u124 124),Z1876,Z1876⟩,⟨Z2830,(R Z6432 u104 104),Z2830,Z2830⟩,⟨Z3858,Z7332,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4010 u76 76),Z7513,(R u65 Z20 65)⟩,⟨(R Z938 u20 20),(R Z5034 u124 124),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5796,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2885,(R Z6486 u116 116),Z2885,Z2885⟩⟩,⟨⟨Z259,(R (R Z4364 u91 91) u124 124),Z259,Z259⟩,⟨(R u7 Z1139 7),(R (R Z5317 u90 90) u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2183 u108 108),Z5956,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z6690 u108 108),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4668 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1497,(R (R Z5492 u91 91) u124 124),Z1497,Z1497⟩,⟨(R u126 Z2388 126),Z6116,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3501,Z6911,Z3501,Z3501⟩⟩,⟨⟨Z652,(R Z4859 u76 76),Z652,Z652⟩,⟨Z1788,Z5693,Z1788,Z1788⟩,⟨Z2620,Z6308,Z2620,Z2620⟩,⟨Z3716,(R Z7064 u108 108),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4115 u124 124),Z7654,(R u1 Z36 1)⟩,⟨(R u92 (R u84 Z1013 84) 92),(R (R Z5053 u117 117) u127 127),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R u7 Z1987 7),Z5818,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2941 57),(R Z6528 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z297,Z4491,Z297,Z297⟩,⟨(R u71 Z1175 71),(R Z5379 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2232,Z5996,Z2232,Z2232⟩,⟨Z3322,Z6732,Z3322,Z3322⟩⟩,⟨⟨Z484,(R (R Z4715 u117 117) u124 124),Z484,Z484⟩,⟨(R u96 Z1581 96),(R (R (R Z5508 u91 91) u124 124) u127 127),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2428,Z6158,Z2428,Z2428⟩,⟨Z3548,Z6950,Z3548,Z3548⟩⟩,⟨⟨Z702,(R (R Z4887 u76 76) u124 124),Z702,Z702⟩,⟨Z1820,(R Z5723 u124 124),Z1820,Z1820⟩,⟨Z2665,Z6356,Z2665,Z2665⟩,⟨Z3782,Z7119,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4239 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1070,(R Z5234 u127 127),Z1070,Z1070⟩,⟨Z2041,(R (R Z5837 u124 124) u127 127),Z2041,Z2041⟩,⟨(R u121 Z2960 121),(R Z6612 u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4552 u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1221 84),(R (R Z5410 u90 90) u124 124),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2253,Z6032,Z2253,Z2253⟩,⟨Z3380,Z6857,Z3380,Z3380⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4745 u76 76),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u65 Z1694 65),(R Z5562 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2472,Z6202,Z2472,Z2472⟩,⟨Z3595,Z6979,Z3595,Z3595⟩⟩,⟨⟨(R Z779 u32 32),(R Z4935 u124 124),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1836,(R Z5750 u124 124),Z1836,Z1836⟩,⟨(R (R Z2743 u54 54) u61 61),Z6400,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3822,(R Z7234 u108 108),Z3822,Z3822⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4303 u90 90),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1106,(R Z5294 u117 117),Z1106,Z1106⟩,⟨(R u121 Z2112 121),(R (R Z5858 u117 117) u124 124),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3034 57),Z6652,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4631,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5462 u91 91) u124 124),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2323,Z6078,Z2323,Z2323⟩,⟨Z3445,Z6889,Z3445,Z3445⟩⟩,⟨⟨Z606,(R (R Z4796 u76 76) u90 90),Z606,Z606⟩,⟨Z1749,(R Z5585 u127 127),Z1749,Z1749⟩,⟨(R Z2556 u117 117),Z6252,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3671,Z7026,Z3671,Z3671⟩⟩,⟨⟨(R u65 Z847 65),Z5005,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1893,(R Z5777 u124 124),Z1893,Z1893⟩,⟨Z2840,Z6440,Z2840,Z2840⟩,⟨Z3864,Z7337,Z3864,Z3864⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3881,(R (R Z7484 u108 108) u116 116),(R u1 Z5 1)⟩,⟨Z859,Z5016,Z859,Z859⟩,⟨(R Z1918 u117 117),(R Z5782 u127 127),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨Z2850,Z6450,Z2850,Z2850⟩⟩,⟨⟨(R Z189 u76 76),(R (R Z4310 u90 90) u127 127),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1118,(R Z5302 u127 127),Z1118,Z1118⟩,⟨(R u121 Z2123 121),(R Z5863 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6666 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4640,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1365 u28 28),(R Z5474 u91 91),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2339,Z6090,Z2339,Z2339⟩,⟨Z3456,Z6895,Z3456,Z3456⟩⟩,⟨⟨Z621,(R (R Z4822 u76 76) u117 117),Z621,Z621⟩,⟨Z1754,(R Z5662 u127 127),Z1754,Z1754⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6276 u104 104),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3689,Z7041,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4041 u76 76) u124 124),Z7567,(R u65 Z25 65)⟩,⟨(R u84 Z950 84),(R Z5041 u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1957,Z5804,Z1957,Z1957⟩,⟨(R u64 Z2896 64),Z6502,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨Z269,Z4392,Z269,Z269⟩,⟨(R u7 Z1148 7),(R Z5330 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2189,Z5968,Z2189,Z2189⟩,⟨(R Z3237 u61 61),(R Z6700 u108 108),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4687 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 Z1536 126),(R (R Z5497 u91 91) u124 124),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2401,Z6126,Z2401,Z2401⟩,⟨Z3519,Z6920,Z3519,Z3519⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4866 u76 76) u124 124),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1799,Z5699,Z1799,Z1799⟩,⟨Z2652,(R Z6330 u104 104),Z2652,Z2652⟩,⟨Z3735,Z7075,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4196 u91 91),(R (R Z7808 u104 104) u108 108),(R u1 Z41 1)⟩,⟨Z1030,(R Z5203 u90 90),Z1030,Z1030⟩,⟨(R u7 Z1996 7),(R Z5826 u124 124),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2949 121),Z6580,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4524,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1205 u20 20),(R (R Z5395 u90 90) u124 124),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2239 u108 108),Z6008,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3328,Z6761,Z3328,Z3328⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4723 u124 124),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u96 Z1640 96),Z5534,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R Z2450 u79 79) u127 127),Z6168,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3566,(R Z6957 u116 116),Z3566,Z3566⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4893 u76 76) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1825,(R Z5736 u124 124),Z1825,Z1825⟩,⟨Z2672,Z6374,Z2672,Z2672⟩,⟨Z3795,(R Z7158 u104 104),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4251 u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1076,(R Z5267 u127 127),Z1076,Z1076⟩,⟨Z2053,(R Z5842 u127 127),Z2053,Z2053⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6626,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4579,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u96 (R u84 Z1226 84) 96),(R (R Z5416 u90 90) u127 127),(R u96 (R u84 Z1226 84) 96),(R u96 (R u84 Z1226 84) 96)⟩,⟨Z2259,Z6046,Z2259,Z2259⟩,⟨Z3388,Z6866,Z3388,Z3388⟩⟩,⟨⟨Z553,(R Z4774 u76 76),Z553,Z553⟩,⟨Z1723,(R Z5573 u117 117),Z1723,Z1723⟩,⟨(R (R Z2504 u104 104) u128 128),(R Z6218 u108 108),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3620,(R Z6988 u108 108),Z3620,Z3620⟩⟩,⟨⟨Z799,(R (R Z4950 u90 90) u124 124),Z799,Z799⟩,⟨(R (R Z1866 u104 104) u108 108),Z5758,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u126 Z2815 126),Z6416,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3833,Z7295,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3984 u76 76),Z7505,(R u1 Z12 1)⟩,⟨(R Z887 u20 20),(R Z5020 u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1922 u117 117),(R Z5786 u124 124),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R Z2873 u117 117) u127 127),Z6468,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4316 u91 91),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1126,(R Z5306 u127 127),Z1126,Z1126⟩,⟨Z2140,(R Z5867 u127 127),Z2140,Z2140⟩,⟨(R u126 Z3199 126),(R (R Z6676 u104 104) u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4648 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5482 u91 91),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2346,Z6100,Z2346,Z2346⟩,⟨Z3472,(R Z6899 u116 116),Z3472,Z3472⟩⟩,⟨⟨Z635,(R Z4840 u76 76),Z635,Z635⟩,⟨Z1762,Z5673,Z1762,Z1762⟩,⟨(R Z2607 u116 116),Z6292,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3696,Z7053,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4058 u90 90),Z7622,(R u65 Z29 65)⟩,⟨(R u84 Z999 84),(R Z5046 u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1974 u104 104),(R Z5809 u124 124),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R Z6514 u104 104),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z287,(R Z4406 u117 117),Z287,Z287⟩,⟨(R u71 Z1163 71),(R (R Z5361 u90 90) u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2207,Z5976,Z2207,Z2207⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z6710 u116 116),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z453,Z4699,Z453,Z453⟩,⟨Z1553,(R (R Z5501 u91 91) u124 124),Z1553,Z1553⟩,⟨Z2411,Z6138,Z2411,Z2411⟩,⟨Z3530,Z6926,Z3530,Z3530⟩⟩,⟨⟨Z679,(R Z4873 u76 76),Z679,Z679⟩,⟨Z1813,(R (R Z5704 u117 117) u127 127),Z1813,Z1813⟩,⟨Z2658,Z6340,Z2658,Z2658⟩,⟨Z3754,Z7084,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4211,(R (R Z7825 u104 104) u116 116),(R u1 Z45 1)⟩,⟨Z1044,(R (R Z5218 u91 91) u117 117),Z1044,Z1044⟩,⟨(R u71 Z2019 71),(R Z5830 u124 124),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2953 121),Z6592,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4540 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u96 Z1210 96),(R (R Z5402 u90 90) u127 127),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2245,(R Z6016 u108 108),Z2245,Z2245⟩,⟨Z3355,Z6803,Z3355,Z3355⟩⟩,⟨⟨Z515,(R (R Z4730 u124 124) u127 127),Z515,Z515⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5541 u127 127),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2454,Z6178,Z2454,Z2454⟩,⟨Z3572,Z6971,Z3572,Z3572⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4898 u76 76) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1829,(R Z5741 u124 124),Z1829,Z1829⟩,⟨Z2680,(R Z6384 u104 104),Z2680,Z2680⟩,⟨Z3803,Z7173,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4274 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1088,(R Z5275 u124 124),Z1088,Z1088⟩,⟨Z2083,(R (R Z5849 u117 117) u127 127),Z2083,Z2083⟩,⟨(R u57 Z3021 57),(R Z6636 u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4595,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1239 57),(R Z5426 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2264,Z6054,Z2264,Z2264⟩,⟨Z3425,(R (R Z6876 u104 104) u116 116),Z3425,Z3425⟩⟩,⟨⟨Z561,(R (R Z4782 u76 76) u124 124),Z561,Z561⟩,⟨Z1731,Z5578,Z1731,Z1731⟩,⟨(R u57 Z2509 57),(R Z6228 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3645,Z7010,Z3645,Z3645⟩⟩,⟨⟨Z811,(R Z4963 u91 91),Z811,Z811⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),Z5768,(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,⟨Z2825,Z6424,Z2825,Z2825⟩,⟨Z3840,Z7308,Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3996 u76 76),Z7509,(R u1 Z16 1)⟩,⟨(R u84 Z906 84),(R Z5027 u124 124),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1928,Z5791,Z1928,Z1928⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6478 u108 108),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4355 u91 91) u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5310 u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R (R Z5871 u117 117) u124 124) u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3207 126),(R (R Z6684 u104 104) u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4663,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1487,(R (R Z5486 u91 91) u124 124),Z1487,Z1487⟩,⟨(R u126 Z2382 126),Z6110,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3491,Z6905,Z3491,Z3491⟩⟩,⟨⟨(R Z649 u79 79),(R Z4853 u76 76),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1773,(R Z5686 u127 127),Z1773,Z1773⟩,⟨(R Z2612 u116 116),Z6300,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3712,Z7057,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4084,(R Z7639 u108 108),(R u65 Z33 65)⟩,⟨(R u92 (R u84 Z1007 84) 92),(R Z5050 u127 127),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R u7 Z1981 7),(R Z5815 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),Z6522,(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z294,(R Z4415 u124 124),Z294,Z294⟩,⟨(R u71 Z1171 71),(R Z5373 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2226,Z5984,Z2226,Z2226⟩,⟨Z3318,Z6717,Z3318,Z3318⟩⟩,⟨⟨Z461,(R Z4709 u117 117),Z461,Z461⟩,⟨Z1568,(R (R (R Z5505 u91 91) u117 117) u127 127),Z1568,Z1568⟩,⟨Z2425,(R Z6150 u104 104),Z2425,Z2425⟩,⟨Z3545,Z6939,Z3545,Z3545⟩⟩,⟨⟨Z699,(R Z4883 u76 76),Z699,Z699⟩,⟨Z1817,Z5714,Z1817,Z1817⟩,⟨(R Z2662 u116 116),Z6350,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3776,Z7109,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4224,(R Z7852 u116 116),(R u65 Z65 65)⟩,⟨Z1051,Z5224,Z1051,Z1051⟩,⟨(R Z2024 u104 104),(R (R Z5834 u117 117) u127 127),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z2957 121),Z6604,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4547 u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u96 Z1217 96),(R (R Z5407 u90 90) u127 127),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2250,Z6026,Z2250,Z2250⟩,⟨Z3373,Z6822,Z3373,Z3373⟩⟩,⟨⟨(R (R (R Z540 u76 76) u79 79) u91 91),(R Z4739 u76 76),(R (R (R Z540 u76 76) u79 79) u91 91),(R (R (R Z540 u76 76) u79 79) u91 91)⟩,⟨(R u1 Z1672 1),(R Z5558 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2463,Z6190,Z2463,Z2463⟩,⟨Z3591,Z6976,Z3591,Z3591⟩⟩,⟨⟨Z758,(R (R Z4902 u76 76) u127 127),Z758,Z758⟩,⟨Z1833,(R Z5746 u127 127),Z1833,Z1833⟩,⟨Z2735,(R Z6394 u116 116),Z2735,Z2735⟩,⟨Z3809,Z7204,Z3809,Z3809⟩⟩⟩,⟨⟨⟨Z156,(R Z4284 u90 90),Z156,Z156⟩,⟨(R (R Z1102 u30 30) u54 54),Z5287,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u57 Z2095 57),Z5854,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3031 57),(R Z6646 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4616 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1280 121),(R (R Z5430 u91 91) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6066,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3433,Z6886,Z3433,Z3433⟩⟩,⟨⟨Z599,(R (R Z4792 u76 76) u90 90),Z599,Z599⟩,⟨Z1741,(R (R Z5582 u117 117) u124 124),Z1741,Z1741⟩,⟨(R u121 Z2541 121),Z6244,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3663,(R Z7023 u108 108),Z3663,Z3663⟩⟩,⟨⟨(R u65 Z840 65),(R Z4977 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1879,(R Z5773 u127 127),Z1879,Z1879⟩,⟨Z2834,(R Z6434 u108 108),Z2834,Z2834⟩,⟨Z3859,Z7334,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4012 u76 76),Z7516,(R u65 Z21 65)⟩,⟨(R Z940 u20 20),(R Z5035 u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5799,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u64 Z2886 64),(R Z6488 u116 116),(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨Z262,Z4380,Z262,Z262⟩,⟨(R u7 Z1141 7),(R (R Z5320 u90 90) u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2185 u108 108),Z5958,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u64 Z3219 64),(R Z6692 u108 108),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4679 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1498,(R (R Z5493 u91 91) u127 127),Z1498,Z1498⟩,⟨(R u126 Z2390 126),Z6118,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3503,(R Z6915 u116 116),Z3503,Z3503⟩⟩,⟨⟨Z653,(R Z4861 u76 76),Z653,Z653⟩,⟨Z1790,Z5695,Z1790,Z1790⟩,⟨Z2623,Z6316,Z2623,Z2623⟩,⟨Z3718,Z7069,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4116 u124 124),(R Z7673 u104 104),(R u1 Z37 1)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5054 u124 124),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1990 7),(R Z5819 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2945 57),Z6530,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z298,(R Z4506 u124 124),Z298,Z298⟩,⟨Z1177,(R (R Z5380 u90 90) u124 124),Z1177,Z1177⟩,⟨Z2233,Z5998,Z2233,Z2233⟩,⟨Z3323,Z6748,Z3323,Z3323⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4716 u117 117) u124 124),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R Z1605 u79 79) u91 91) u127 127),Z5524,(R (R (R Z1605 u79 79) u91 91) u127 127),(R (R (R Z1605 u79 79) u91 91) u127 127)⟩,⟨Z2429,Z6160,Z2429,Z2429⟩,⟨Z3550,Z6953,Z3550,Z3550⟩⟩,⟨⟨Z703,(R (R Z4888 u76 76) u127 127),Z703,Z703⟩,⟨Z1821,(R Z5724 u127 127),Z1821,Z1821⟩,⟨Z2667,Z6358,Z2667,Z2667⟩,⟨Z3783,Z7122,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4240 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1072 u117 117),(R Z5256 u124 124),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2042,Z5838,Z2042,Z2042⟩,⟨(R u121 Z2961 121),(R Z6614 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4554,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u96 Z1222 96),(R (R Z5411 u90 90) u127 127),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2254,Z6034,Z2254,Z2254⟩,⟨Z3382,(R Z6859 u108 108),Z3382,Z3382⟩⟩,⟨⟨Z547,(R Z4746 u76 76),Z547,Z547⟩,⟨(R u65 Z1698 65),Z5563,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u64 Z2474 64),Z6208,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3596,(R Z6980 u116 116),Z3596,Z3596⟩⟩,⟨⟨Z780,(R Z4936 u127 127),Z780,Z780⟩,⟨Z1837,(R Z5751 u127 127),Z1837,Z1837⟩,⟨(R (R Z2744 u54 54) u61 61),Z6404,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3823,(R Z7270 u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4304 u90 90),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1107,(R Z5296 u124 124),Z1107,Z1107⟩,⟨(R u121 Z2115 121),(R (R Z5859 u117 117) u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3058 121),(R Z6654 u104 104),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4632,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5463 u91 91) u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2325,Z6080,Z2325,Z2325⟩,⟨Z3446,Z6890,Z3446,Z3446⟩⟩,⟨⟨Z609,(R (R (R Z4797 u76 76) u90 90) u124 124),Z609,Z609⟩,⟨Z1750,(R (R Z5586 u124 124) u127 127),Z1750,Z1750⟩,⟨Z2560,Z6260,Z2560,Z2560⟩,⟨Z3674,(R Z7028 u104 104),Z3674,Z3674⟩⟩,⟨⟨(R u65 Z849 65),(R Z5010 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1894,(R Z5778 u127 127),Z1894,Z1894⟩,⟨Z2842,(R Z6442 u116 116),Z2842,Z2842⟩,⟨Z3866,(R Z7338 u104 104),Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3966 u124 124),Z7489,(R u1 Z6 1)⟩,⟨Z864,(R Z5017 u117 117),Z864,Z864⟩,⟨Z1919,(R Z5783 u117 117),Z1919,Z1919⟩,⟨Z2857,Z6452,Z2857,Z2857⟩⟩,⟨⟨Z194,(R (R Z4311 u90 90) u127 127),Z194,Z194⟩,⟨Z1123,(R Z5303 u117 117),Z1123,Z1123⟩,⟨(R u121 Z2125 121),(R (R Z5864 u117 117) u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6668 u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4643 u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1447,(R Z5475 u91 91),Z1447,Z1447⟩,⟨Z2342,Z6092,Z2342,Z2342⟩,⟨Z3458,(R Z6896 u104 104),Z3458,Z3458⟩⟩,⟨⟨Z623,(R (R Z4824 u76 76) u124 124),Z623,Z623⟩,⟨Z1755,Z5669,Z1755,Z1755⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6280 u108 108),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3690,Z7044,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4044 u76 76) u124 124),Z7572,(R u65 Z26 65)⟩,⟨(R Z969 u91 91),Z5042,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1971 u104 104),(R Z5805 u124 124),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2897,Z6508,Z2897,Z2897⟩⟩,⟨⟨Z270,Z4396,Z270,Z270⟩,⟨(R u7 Z1149 7),(R Z5335 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2194,Z5970,Z2194,Z2194⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z6702 u116 116),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z436,(R Z4688 u124 124),Z436,Z436⟩,⟨(R u126 (R u96 Z1541 96) 126),(R (R Z5498 u91 91) u127 127),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨Z2402,Z6128,Z2402,Z2402⟩,⟨Z3521,Z6921,Z3521,Z3521⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4867 u76 76) u127 127),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1803,(R Z5700 u124 124),Z1803,Z1803⟩,⟨Z2655,(R Z6332 u104 104),Z2655,Z2655⟩,⟨Z3737,Z7076,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4199,(R Z7821 u116 116),(R u1 Z42 1)⟩,⟨Z1032,(R (R Z5206 u90 90) u124 124),Z1032,Z1032⟩,⟨(R u7 Z1997 7),(R Z5827 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2950 121),(R Z6584 u104 104),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4528,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1206 u32 32),(R (R Z5396 u90 90) u127 127),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R Z2240 u108 108),(R Z6010 u104 104),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3351,Z6767,Z3351,Z3351⟩⟩,⟨⟨Z493,(R Z4724 u124 124),Z493,Z493⟩,⟨(R u96 (R u92 Z1643 92) 96),Z5537,(R u96 (R u92 Z1643 92) 96),(R u96 (R u92 Z1643 92) 96)⟩,⟨(R (R Z2451 u79 79) u127 127),Z6172,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3568,Z6958,Z3568,Z3568⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4894 u76 76) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1826,(R Z5737 u127 127),Z1826,Z1826⟩,⟨Z2674,Z6376,Z2674,Z2674⟩,⟨Z3799,(R (R Z7163 u104 104) u108 108),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4256 u90 90) u91 91),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1077,Z5268,Z1077,Z1077⟩,⟨Z2054,(R Z5845 u124 124),Z2054,Z2054⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6628,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z334,Z4580,Z334,Z334⟩,⟨(R u84 Z1227 84),(R (R (R Z5417 u90 90) u124 124) u127 127),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2260,Z6048,Z2260,Z2260⟩,⟨Z3390,(R Z6867 u116 116),Z3390,Z3390⟩⟩,⟨⟨Z555,(R Z4775 u76 76),Z555,Z555⟩,⟨Z1724,(R Z5575 u124 124),Z1724,Z1724⟩,⟨(R (R (R Z2505 u104 104) u108 108) u128 128),(R Z6220 u108 108),(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R (R Z2505 u104 104) u108 108) u128 128)⟩,⟨Z3635,Z6989,Z3635,Z3635⟩⟩,⟨⟨(R u96 Z800 96),(R (R Z4951 u90 90) u127 127),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5759 u124 124),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u126 Z2816 126),Z6418,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3835,Z7296,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z3986 u76 76) u90 90),Z7506,(R u1 Z13 1)⟩,⟨(R u84 Z891 84),Z5021,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1923 u117 117),(R Z5787 u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R Z2874 u117 117),Z6472,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4328 u91 91),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1127,(R Z5307 u117 117),Z1127,Z1127⟩,⟨Z2151,(R (R Z5868 u124 124) u127 127),Z2151,Z2151⟩,⟨(R u126 Z3204 126),(R Z6678 u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4651,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5483 u91 91),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2347,Z6102,Z2347,Z2347⟩,⟨Z3475,Z6900,Z3475,Z3475⟩⟩,⟨⟨Z644,(R Z4842 u76 76),Z644,Z644⟩,⟨Z1763,(R Z5678 u124 124),Z1763,Z1763⟩,⟨(R Z2608 u116 116),Z6294,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3707,Z7054,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4060 u90 90),Z7634,(R u65 Z30 65)⟩,⟨(R u92 (R u84 Z1001 84) 92),(R Z5047 u117 117),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨Z1975,(R Z5810 u127 127),Z1975,Z1975⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z6516 u104 104),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z288,(R Z4408 u117 117),Z288,Z288⟩,⟨(R u71 Z1165 71),(R (R Z5362 u90 90) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2210,Z5978,Z2210,Z2210⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z6712 u116 116),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z456,(R Z4703 u124 124),Z456,Z456⟩,⟨Z1564,(R (R Z5502 u91 91) u127 127),Z1564,Z1564⟩,⟨Z2412,Z6142,Z2412,Z2412⟩,⟨Z3531,Z6931,Z3531,Z3531⟩⟩,⟨⟨Z680,(R (R Z4874 u76 76) u124 124),Z680,Z680⟩,⟨Z1814,(R Z5705 u124 124),Z1814,Z1814⟩,⟨Z2659,(R Z6342 u116 116),Z2659,Z2659⟩,⟨Z3756,Z7089,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4215,(R (R Z7828 u108 108) u116 116),(R u65 Z62 65)⟩,⟨Z1046,(R (R Z5220 u91 91) u124 124),Z1046,Z1046⟩,⟨(R u71 Z2021 71),(R Z5831 u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2954 121),(R Z6594 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4543,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1212,(R Z5403 u90 90),Z1212,Z1212⟩,⟨Z2246,Z6020,Z2246,Z2246⟩,⟨Z3357,Z6811,Z3357,Z3357⟩⟩,⟨⟨Z517,(R (R Z4731 u124 124) u127 127),Z517,Z517⟩,⟨Z1659,(R Z5549 u124 124),Z1659,Z1659⟩,⟨Z2459,Z6180,Z2459,Z2459⟩,⟨Z3574,Z6973,Z3574,Z3574⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4899 u76 76) u117 117) u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1830,(R Z5742 u127 127),Z1830,Z1830⟩,⟨Z2683,(R Z6386 u108 108),Z2683,Z2683⟩,⟨Z3805,Z7176,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4275 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5276 u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u57 Z2086 57),(R Z5850 u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3022 57),(R Z6638 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4603,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1242 57),(R (R Z5427 u91 91) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2295,Z6056,Z2295,Z2295⟩,⟨Z3427,(R (R Z6879 u108 108) u116 116),Z3427,Z3427⟩⟩,⟨⟨Z564,(R (R Z4783 u76 76) u127 127),Z564,Z564⟩,⟨Z1735,(R Z5579 u124 124),Z1735,Z1735⟩,⟨(R u57 Z2512 57),Z6232,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3647,(R Z7012 u108 108),Z3647,Z3647⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4964 u91 91) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1871,Z5769,Z1871,Z1871⟩,⟨Z2826,Z6428,Z2826,Z2826⟩,⟨Z3841,Z7309,Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4004 u76 76),(R Z7510 u116 116),(R u1 Z17 1)⟩,⟨(R Z915 u90 90),(R Z5028 u127 127),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1931,(R Z5794 u124 124),Z1931,Z1931⟩,⟨Z2878,(R Z6480 u108 108),Z2878,Z2878⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4356 u91 91) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5311 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5872 u124 124) u127 127),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 Z3208 126),(R Z6686 u104 104),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4666 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1495,(R (R Z5487 u91 91) u127 127),Z1495,Z1495⟩,⟨(R u126 Z2384 126),Z6112,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3498,Z6906,Z3498,Z3498⟩⟩,⟨⟨Z650,(R Z4856 u76 76),Z650,Z650⟩,⟨Z1779,(R Z5691 u124 124),Z1779,Z1779⟩,⟨Z2613,Z6304,Z2613,Z2613⟩,⟨Z3713,Z7061,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4108 u117 117),(R Z7641 u116 116),(R u65 Z34 65)⟩,⟨(R u84 Z1008 84),(R Z5051 u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1984 7),(R (R Z5816 u124 124) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2939 57),Z6524,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z295,(R Z4416 u124 124),Z295,Z295⟩,⟨(R u71 Z1172 71),(R Z5376 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2228,Z5986,Z2228,Z2228⟩,⟨Z3319,Z6719,Z3319,Z3319⟩⟩,⟨⟨Z462,(R Z4711 u117 117),Z462,Z462⟩,⟨Z1569,(R (R Z5506 u91 91) u124 124),Z1569,Z1569⟩,⟨Z2426,(R Z6152 u104 104),Z2426,Z2426⟩,⟨Z3546,Z6940,Z3546,Z3546⟩⟩,⟨⟨Z700,(R Z4884 u76 76),Z700,Z700⟩,⟨Z1818,(R Z5715 u124 124),Z1818,Z1818⟩,⟨(R Z2663 u116 116),Z6352,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3778,Z7112,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4227,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1054,Z5227,Z1054,Z1054⟩,⟨Z2031,(R Z5835 u124 124),Z2031,Z2031⟩,⟨(R u121 Z2958 121),Z6608,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4548 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u96 (R u84 Z1219 84) 96),(R (R Z5408 u90 90) u117 117),(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨Z2251,Z6028,Z2251,Z2251⟩,⟨Z3375,Z6823,Z3375,Z3375⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z4741 u76 76),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R u65 Z1689 65),Z5559,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u64 Z2464 64),Z6192,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3593,(R Z6977 u104 104),Z3593,Z3593⟩⟩,⟨⟨Z769,(R (R (R Z4903 u76 76) u124 124) u127 127),Z769,Z769⟩,⟨Z1834,(R (R Z5748 u117 117) u124 124),Z1834,Z1834⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6396 u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3818,Z7227,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4291 u90 90),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1103,(R Z5290 u124 124),Z1103,Z1103⟩,⟨(R u57 Z2100 57),(R Z5855 u124 124),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3032 57),(R Z6648 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4624,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5452 u91 91) u124 124),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6068,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3441,Z6887,Z3441,Z3441⟩⟩,⟨⟨Z602,(R (R Z4793 u76 76) u90 90),Z602,Z602⟩,⟨Z1743,(R (R Z5583 u117 117) u127 127),Z1743,Z1743⟩,⟨(R u121 Z2542 121),Z6248,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3665,Z7024,Z3665,Z3665⟩⟩,⟨⟨(R u65 Z843 65),(R Z5000 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1885,Z5774,Z1885,Z1885⟩,⟨Z2836,(R Z6436 u108 108),Z2836,Z2836⟩,⟨Z3861,Z7335,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4020 u76 76),(R Z7518 u108 108),(R u65 Z22 65)⟩,⟨(R Z942 u20 20),Z5036,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5800 u124 124),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u64 Z2887 64),Z6492,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z265,Z4384,Z265,Z265⟩,⟨(R u7 Z1143 7),(R (R (R Z5323 u90 90) u91 91) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2186 u108 108),Z5960,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u64 Z3220 64),(R (R Z6694 u108 108) u116 116),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4683,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1499,(R Z5494 u91 91),Z1499,Z1499⟩,⟨(R u126 Z2391 126),Z6120,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3505,Z6917,Z3505,Z3505⟩⟩,⟨⟨Z654,(R Z4862 u76 76),Z654,Z654⟩,⟨Z1791,(R Z5696 u124 124),Z1791,Z1791⟩,⟨Z2632,Z6318,Z2632,Z2632⟩,⟨Z3719,Z7070,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4120 u127 127),(R Z7674 u108 108),(R u1 Z38 1)⟩,⟨Z1023,(R Z5055 u127 127),Z1023,Z1023⟩,⟨(R u7 Z1992 7),(R Z5821 u124 124),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2946 57),Z6532,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4508 u124 124),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1182,(R (R Z5381 u90 90) u127 127),Z1182,Z1182⟩,⟨(R Z2236 u108 108),Z6002,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3324,Z6756,Z3324,Z3324⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4718 u117 117) u127 127),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u96 Z1635 96),Z5527,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2432,(R Z6162 u116 116),Z2432,Z2432⟩,⟨Z3551,(R Z6954 u104 104),Z3551,Z3551⟩⟩,⟨⟨Z704,(R Z4889 u76 76),Z704,Z704⟩,⟨Z1822,(R Z5730 u124 124),Z1822,Z1822⟩,⟨Z2668,Z6360,Z2668,Z2668⟩,⟨Z3784,(R Z7123 u104 104),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4243,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1073 u117 117),(R Z5257 u127 127),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2044,(R Z5839 u117 117),Z2044,Z2044⟩,⟨(R u121 Z2962 121),Z6620,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4563,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u96 Z1223 96),(R (R (R Z5413 u90 90) u117 117) u124 124),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2255,Z6036,Z2255,Z2255⟩,⟨Z3384,Z6863,Z3384,Z3384⟩⟩,⟨⟨Z548,(R Z4748 u76 76),Z548,Z548⟩,⟨(R u65 Z1703 65),(R Z5565 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2484,Z6212,Z2484,Z2484⟩,⟨Z3606,Z6981,Z3606,Z3606⟩⟩,⟨⟨(R Z782 u32 32),(R Z4946 u90 90),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1838,(R (R Z5752 u124 124) u127 127),Z1838,Z1838⟩,⟨(R u126 Z2809 126),Z6406,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3824,(R (R Z7285 u104 104) u116 116),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4306 u90 90) u124 124),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1108,(R Z5297 u127 127),Z1108,Z1108⟩,⟨(R u121 Z2117 121),(R Z5860 u124 124),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R Z3069 u91 91) u124 124) u127 127),(R Z6656 u104 104),(R (R (R Z3069 u91 91) u124 124) u127 127),(R (R (R Z3069 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4633 u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1358,(R (R Z5471 u91 91) u124 124),Z1358,Z1358⟩,⟨Z2332,(R Z6082 u104 104),Z2332,Z2332⟩,⟨Z3447,Z6892,Z3447,Z3447⟩⟩,⟨⟨Z615,(R (R (R Z4798 u76 76) u90 90) u127 127),Z615,Z615⟩,⟨Z1751,Z5656,Z1751,Z1751⟩,⟨Z2563,Z6264,Z2563,Z2563⟩,⟨Z3675,(R (R Z7032 u108 108) u116 116),Z3675,Z3675⟩⟩,⟨⟨(R u65 Z851 65),(R Z5011 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1895,(R Z5779 u117 117),Z1895,Z1895⟩,⟨Z2846,(R Z6444 u116 116),Z2846,Z2846⟩,⟨Z3868,Z7399,Z3868,Z3868⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39236 ok39236)
